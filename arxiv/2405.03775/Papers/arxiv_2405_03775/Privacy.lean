module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuangyi Chen, Yue Ju, Zhongwen Zhu, Ashish
   Khisti, "Secure Inference for Vertically Partitioned Data Using Multiparty Homomorphic
   Encryption", arXiv:2405.03775, https://arxiv.org/abs/2405.03775. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_03775/README.md.
-/

public import Papers.arxiv_2405_03775.SetupAndEval
public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Abel

/-!
# Concrete Ring-LWE Privacy Analysis for `(N - 1)`-Client Collusion (`arXiv:2405.03775`, §IV-C)

This module proves the concrete finite-instance Ring-LWE reduction underlying **Theorem 4.1**
(, `main.tex:451-453`) and target-key-switched output confidentiality
(`main.tex:458-465`) in `arXiv:2405.03775`.

For any `N ≥ 1` clients, any colluding subset `C : Finset (Fin N)` of size `|C| ≤ N - 1`
(guaranteeing at least one honest client `h ∉ C`), any key/encryption secret and error
distributions over `CiphertextRing n q`, and any two plaintext polynomials `m₁, m₂`, the
adversary's complete passive view `CollusionView N n q C` comprises:

* the common random polynomial `a`,
* every client's public key share `pk_i = a * sk_i + e_i`,
* the collective public key `cpk = dKeyGen a pk`,
* every colluding client's secret key `sk_i` and key-generation error `e_i` for `i ∈ C`, and
* the challenge ciphertext `ct = encrypt cpk r e1 e2 m`.

We construct exact hybrid distributions `hybrid1View` (replacing the honest client `h`'s public
key share with uniform via a `1 × 1` Ring-LWE hop) and `idealUniformView` (replacing the
challenge ciphertext with uniform via a `2 × 1` Ring-LWE hop, independent of `m`), proving exact
PMF identities and yielding concrete `Game.advantage` and `Game.guessingAdvantage` (`|Pr[win] -
1/2|`) bounds in terms of `Cslib.Crypto.ModuleLWE.sampleLaw`. The full asymptotic uniform strict
PPT security theorem is proved on top of these exact PMF identities in `AsymptoticPrivacy.lean`.

## Main definitions

* `Papers.arxiv_2405_03775.CollusionView`: passive adversary transcript for coalition `C`.
* `Papers.arxiv_2405_03775.collusionEncView`: real distribution of the setup and encryption
  view for plaintext `m`.
* `Papers.arxiv_2405_03775.keyHopKernel`, `Papers.arxiv_2405_03775.hybrid1View`,
  `Papers.arxiv_2405_03775.ctHopKernel`, `Papers.arxiv_2405_03775.idealUniformView`: exact
  hybrid distributions and Ring-LWE reduction kernels.
* `Papers.arxiv_2405_03775.collusionHiddenBitGame`: hidden-bit guessing game for distinguishing
  `MPHE.Enc(cpk, m₁)` and `MPHE.Enc(cpk, m₂)`.

## Main results

* `Papers.arxiv_2405_03775.collusionEncView_eq_keyHop`,
  `Papers.arxiv_2405_03775.hybrid1View_eq_ctHop`,
  `Papers.arxiv_2405_03775.idealUniformView_eq_ctHop_uniform`: exact PMF hybrid identities.
* `mphe_collusion_advantage_le`: concrete Theorem 4.1 bounding the `(N - 1)`-collusion advantage
  by four Ring-LWE advantages.
* `Papers.arxiv_2405_03775.mphe_collusion_guessingAdvantage_le`: concrete Theorem 4.1 in the
  hidden-bit `|Pr[win] - 1/2|` form matching `main.tex:452`.
* `Papers.arxiv_2405_03775.pubKeySwitch_eavesdropper_advantage_le`: concrete Ring-LWE
  confidentiality of the aggregated target-key-switched output `ct' = ∑ h_i` (`main.tex:458-465`).
-/

public section

namespace Papers.arxiv_2405_03775

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Internal PMF and Matrix Equivalence Helpers -/

section Helpers

variable {n q : ℕ}

/-- Splitting a finite product PMF `PMF.pi` at a coordinate `h` when the continuation `g x a`
ignores `x h`. -/
private theorem pi_bind_update_self {N : ℕ} {α β : Type*} [Finite α]
    (p : PMF α) (h : Fin N) (g : (Fin N → α) → α → PMF β)
    (hg : ∀ x y a, (∀ i ≠ h, x i = y i) → g x a = g y a) :
    (PMF.pi (fun _ : Fin N => p)).bind (fun x => g x (x h)) =
      p.bind (fun a => (PMF.pi (fun _ : Fin N => p)).bind (fun x => g x a)) := by
  classical
  let Rest := { i : Fin N // i ≠ h }
  let splitEquiv : (Fin N → α) ≃ α × (Rest → α) :=
    { toFun := fun x => (x h, fun i => x i.1)
      invFun := fun pair i => if hi : i = h then pair.1 else pair.2 ⟨i, hi⟩
      left_inv := fun x => by
        funext i
        by_cases hi : i = h
        · subst hi; simp
        · simp [hi]
      right_inv := fun ⟨a, r⟩ => by
        refine Prod.ext ?_ ?_
        · simp
        · funext ⟨i, hi⟩; simp [hi] }
  have hpi : (PMF.pi (fun _ : Fin N => p)).map splitEquiv =
      p.bind (fun a => (PMF.pi (fun _ : Rest => p)).map (fun r => (a, r))) := by
    ext ⟨a, r⟩
    rw [PMF.map_apply, tsum_eq_single (splitEquiv.symm (a, r))]
    · rw [ite_eq_left (splitEquiv.apply_symm_apply (a, r)).symm, PMF.pi_apply, PMF.bind_apply,
        tsum_eq_single a]
      · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h)]
        congr 1
        · simp [splitEquiv]
        · rw [PMF.map_apply, tsum_eq_single r]
          · simp only [↓reduceIte, PMF.pi_apply]
            rw [Finset.prod_subtype (Finset.univ.erase h) (p := fun i => i ≠ h)
              (fun i => by simp)]
            refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
            simp [splitEquiv, hi]
          · intro r' hr'; simp [Ne.symm hr']
      · intro a' ha'
        have hzero : ((PMF.pi (fun _ : Rest => p)).map (fun r' => (a', r'))) (a, r) = 0 := by
          rw [PMF.map_apply]
          simp [Ne.symm ha']
        simp [hzero]
    · intro x hx
      have hne : (a, r) ≠ splitEquiv x := fun heq =>
        hx (by rw [← splitEquiv.symm_apply_apply x, ← heq])
      simp [hne]
  have hlhs : (PMF.pi (fun _ : Fin N => p)).bind (fun x => g x (x h)) =
      ((PMF.pi (fun _ : Fin N => p)).map splitEquiv).bind
        (fun pair => g (splitEquiv.symm pair) pair.1) := by
    rw [PMF.bind_map]
    congr 1
    funext x
    change g x (x h) = g (splitEquiv.symm (splitEquiv x)) (splitEquiv x).1
    rw [splitEquiv.symm_apply_apply]
    rfl
  have hinner (a : α) : (PMF.pi (fun _ : Fin N => p)).bind (fun x => g x a) =
      (PMF.pi (fun _ : Rest => p)).bind (fun r => g (splitEquiv.symm (a, r)) a) := by
    have h1 : (PMF.pi (fun _ : Fin N => p)).bind (fun x => g x a) =
        ((PMF.pi (fun _ : Fin N => p)).map splitEquiv).bind
          (fun pair => g (splitEquiv.symm pair) a) := by
      rw [PMF.bind_map]
      congr 1
      funext x
      change g x a = g (splitEquiv.symm (splitEquiv x)) a
      rw [splitEquiv.symm_apply_apply]
    rw [h1, hpi, PMF.bind_bind]
    have hind : ∀ a' : α,
        ((PMF.pi (fun _ : Rest => p)).map (fun r => (a', r))).bind
          (fun pair => g (splitEquiv.symm pair) a) =
        (PMF.pi (fun _ : Rest => p)).bind (fun r => g (splitEquiv.symm (a, r)) a) := by
      intro a'
      rw [PMF.bind_map]
      congr 1
      funext r
      exact hg _ _ a fun i hi => by simp [splitEquiv, hi]
    simp_rw [hind]
    exact PMF.bind_const p _
  rw [hlhs, hpi, PMF.bind_bind]
  congr 1
  funext a
  rw [PMF.bind_map, hinner a]
  rfl

/-- `PMF.pi` over `Fin 1` is pushing forward a single draw to the constant function on `Fin 1`. -/
private theorem pmf_pi_fin1 {α : Type*} [Finite α] (p : PMF α) :
    PMF.pi (fun _ : Fin 1 => p) = p.map (fun x (_ : Fin 1) => x) := by
  ext f
  rw [PMF.pi_apply, PMF.map_apply, Fin.prod_univ_one]
  rw [tsum_eq_single (f 0)]
  · have hfun : f = (fun _ : Fin 1 => f 0) := by
      funext i; fin_cases i; rfl
    simp [← hfun]
  · intro a ha
    have hne : f ≠ (fun _ : Fin 1 => a) := fun heq => ha (congrFun heq 0).symm
    simp [hne]

/-- `PMF.pi` over `Fin 2` is drawing two independent coordinates and forming `![x, y]`. -/
private theorem pmf_pi_fin2 {α : Type*} [Finite α] (p : PMF α) :
    PMF.pi (fun _ : Fin 2 => p) =
      p.bind (fun x => p.map (fun y => ![x, y])) := by
  ext f
  rw [PMF.pi_apply, PMF.bind_apply, Fin.prod_univ_two]
  rw [tsum_eq_single (f 0)]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single (f 1)]
    · have hfun : f = ![f 0, f 1] := by
        funext i; fin_cases i <;> rfl
      simp [← hfun]
    · intro y hy
      have hne : f ≠ ![f 0, y] := fun heq => hy (congrFun heq 1).symm
      simp [hne]
  · intro x hx
    have hzero : (p.map (fun y => ![x, y])) f = 0 := by
      rw [PMF.map_apply]
      have hne : ∀ y, f ≠ ![x, y] := fun y heq => hx (congrFun heq 0).symm
      simp [hne]
    simp [hzero]

/-- Equivalence between `CiphertextRing n q` and `1 × 1` polynomial matrices. -/
private def mat11Equiv (n q : ℕ) :
    CiphertextRing n q ≃ Matrix (Fin 1) (Fin 1) (Fin n → ZMod q) where
  toFun a := Matrix.of fun _ _ => a.coeffs
  invFun A := Negacyclic.ofCoeffs (A 0 0)
  left_inv _ := rfl
  right_inv A := by ext i j; fin_cases i; fin_cases j; rfl

/-- Equivalence between `CiphertextRing n q` and length-`1` polynomial vectors. -/
private def vec1Equiv (n q : ℕ) :
    CiphertextRing n q ≃ (Fin 1 → Fin n → ZMod q) where
  toFun a _ := a.coeffs
  invFun v := Negacyclic.ofCoeffs (v 0)
  left_inv _ := rfl
  right_inv v := by funext i; fin_cases i; rfl

/-- Equivalence between `CiphertextRing n q × CiphertextRing n q` and `2 × 1` polynomial
matrices. -/
private def mat21Equiv (n q : ℕ) :
    CiphertextRing n q × CiphertextRing n q ≃ Matrix (Fin 2) (Fin 1) (Fin n → ZMod q) where
  toFun p := Matrix.of fun i _ => if i = 0 then p.1.coeffs else p.2.coeffs
  invFun M := (Negacyclic.ofCoeffs (M 0 0), Negacyclic.ofCoeffs (M 1 0))
  left_inv p := by cases p; rfl
  right_inv M := by ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Equivalence between `CiphertextRing n q × CiphertextRing n q` and length-`2` polynomial
vectors. -/
private def vec2Equiv (n q : ℕ) :
    CiphertextRing n q × CiphertextRing n q ≃ (Fin 2 → Fin n → ZMod q) where
  toFun p := ![p.1.coeffs, p.2.coeffs]
  invFun w := (Negacyclic.ofCoeffs (w 0), Negacyclic.ofCoeffs (w 1))
  left_inv p := by cases p; rfl
  right_inv w := by funext i; fin_cases i <;> rfl

/-- Rank-`1`, `1 × 1` `ModuleLWE.sample` computes `keyGenShare`. -/
private theorem sample_1x1_apply (a s e : CiphertextRing n q) :
    Negacyclic.ofCoeffs
        (ModuleLWE.sample (mat11Equiv n q a) (fun _ => s.coeffs) (fun _ => e.coeffs) 0) =
      keyGenShare a s e := by
  ext k
  rw [coeffs_keyGenShare]
  simp only [ModuleLWE.sample, moduleSISMap, Pi.add_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton]
  rfl

/-- Rank-`1`, `2 × 1` `ModuleLWE.sample` computes `(a * r + e1, b * r + e2)`. -/
private theorem sample_2x1_apply0 (a b r e1 e2 : CiphertextRing n q) :
    Negacyclic.ofCoeffs
        (ModuleLWE.sample (mat21Equiv n q (a, b)) (fun _ => r.coeffs) ![e1.coeffs, e2.coeffs] 0) =
      a * r + e1 := by
  ext k
  simp [ModuleLWE.sample, mat21Equiv, moduleSISMap]

/-- Second row of rank-`1`, `2 × 1` `ModuleLWE.sample`. -/
private theorem sample_2x1_apply1 (a b r e1 e2 : CiphertextRing n q) :
    Negacyclic.ofCoeffs
        (ModuleLWE.sample (mat21Equiv n q (a, b)) (fun _ => r.coeffs) ![e1.coeffs, e2.coeffs] 1) =
      b * r + e2 := by
  ext k
  simp [ModuleLWE.sample, mat21Equiv, moduleSISMap]

end Helpers

/-! ### Passive `(N - 1)`-Collusion Adversary View and Hybrid Kernels -/

/-- Complete passive adversary view when corrupting coalition `C : Finset (Fin N)`: common random
polynomial `a`, all clients' public key shares `{pk_i}`, collective public key `cpk`, colluding
clients' secret keys and key-generation errors `{(sk_i, e_i)}_{i ∈ C}`, and challenge ciphertext
`ct`. -/
@[ext]
structure CollusionView (N n q : ℕ) (C : Finset (Fin N)) where
  /-- Common random polynomial `a ∈ R_q`. -/
  crs : CiphertextRing n q
  /-- All `N` clients' public key shares `pk_i = a * sk_i + e_i`. -/
  pkShares : Fin N → CiphertextRing n q
  /-- Collective public key `cpk = dKeyGen crs pkShares`. -/
  cpk : PublicKey n q
  /-- Colluding clients' secret keys `sk_i` for `i ∈ C`. -/
  corruptSecrets : C → CiphertextRing n q
  /-- Colluding clients' key-generation errors `e_i` for `i ∈ C`. -/
  corruptErrors : C → CiphertextRing n q
  /-- Challenge ciphertext `ct = encrypt cpk r e1 e2 m`. -/
  ciphertext : Ciphertext n q

section ConcreteSecurity

variable {N n q : ℕ} [NeZero q]

/-- **Real passive `(N - 1)`-collusion setup and encryption distribution** for plaintext `m`:
draws uniform `a`, independent client key pairs `(sk_i, e_i)` from `secretLaw` and `keyNoise`,
aggregates `cpk = dKeyGen a pkShares`, and encrypts `m` under `cpk` with `ephemeralLaw` and
`encNoise`. -/
noncomputable def collusionEncView (C : Finset (Fin N))
    (secretLaw keyNoise ephemeralLaw encNoise : PMF (CiphertextRing n q))
    (m : CiphertextRing n q) : PMF (CollusionView N n q C) := do
  let a ← PMF.uniformOfFintype (CiphertextRing n q)
  let sks ← PMF.pi (fun _ : Fin N => secretLaw)
  let errs ← PMF.pi (fun _ : Fin N => keyNoise)
  let pkShares := fun i => keyGenShare a (sks i) (errs i)
  let cpk := dKeyGen a pkShares
  let r ← ephemeralLaw
  let e1 ← encNoise
  let e2 ← encNoise
  pure ⟨a, pkShares, cpk, fun i => sks i.1, fun i => errs i.1, encrypt cpk r e1 e2 m⟩

/-- **Key-hop reduction kernel**: embeds a `1 × 1` Ring-LWE challenge `(A, bVec)` as honest client
`h`'s public key share `(a, b_h)`, samples all other clients' keys honestly, aggregates `cpk`, and
encrypts `m`. -/
noncomputable def keyHopKernel (C : Finset (Fin N)) (h : Fin N)
    (secretLaw keyNoise ephemeralLaw encNoise : PMF (CiphertextRing n q))
    (m : CiphertextRing n q)
    (sample : Matrix (Fin 1) (Fin 1) (Fin n → ZMod q) × (Fin 1 → Fin n → ZMod q)) :
    PMF (CollusionView N n q C) := do
  let a := Negacyclic.ofCoeffs (sample.1 0 0)
  let bh := Negacyclic.ofCoeffs (sample.2 0)
  let sks ← PMF.pi (fun _ : Fin N => secretLaw)
  let errs ← PMF.pi (fun _ : Fin N => keyNoise)
  let pkShares := Function.update (fun i => keyGenShare a (sks i) (errs i)) h bh
  let cpk := dKeyGen a pkShares
  let r ← ephemeralLaw
  let e1 ← encNoise
  let e2 ← encNoise
  pure ⟨a, pkShares, cpk, fun i => sks i.1, fun i => errs i.1, encrypt cpk r e1 e2 m⟩

/-- **Hybrid 1 view**: honest client `h`'s public key share is replaced by an independent uniform
ring element `bh`, making the aggregated collective public key `cpk = (a, b_agg)` uniform and
independent of all colluding secrets. -/
noncomputable def hybrid1View (C : Finset (Fin N)) (h : Fin N)
    (secretLaw keyNoise ephemeralLaw encNoise : PMF (CiphertextRing n q))
    (m : CiphertextRing n q) : PMF (CollusionView N n q C) :=
  (PMF.uniformOfFintype
    (Matrix (Fin 1) (Fin 1) (Fin n → ZMod q) × (Fin 1 → Fin n → ZMod q))).bind
      (keyHopKernel C h secretLaw keyNoise ephemeralLaw encNoise m)

/-- **Ciphertext-hop reduction kernel**: embeds a `2 × 1` Ring-LWE challenge `(M, w)` as
`(cpk = (M 0 0, M 1 0), ct = (w 0, w 1 + m))`, sampling all other clients' keys and back-solving
honest client `h`'s public key share as `b_agg - ∑_{i ≠ h} pk_i`. -/
noncomputable def ctHopKernel (C : Finset (Fin N)) (h : Fin N)
    (secretLaw keyNoise : PMF (CiphertextRing n q))
    (m : CiphertextRing n q)
    (sample : Matrix (Fin 2) (Fin 1) (Fin n → ZMod q) × (Fin 2 → Fin n → ZMod q)) :
    PMF (CollusionView N n q C) := do
  let a := Negacyclic.ofCoeffs (sample.1 0 0)
  let bAgg := Negacyclic.ofCoeffs (sample.1 1 0)
  let ct : Ciphertext n q :=
    ⟨Negacyclic.ofCoeffs (sample.2 0), Negacyclic.ofCoeffs (sample.2 1) + m⟩
  let sks ← PMF.pi (fun _ : Fin N => secretLaw)
  let errs ← PMF.pi (fun _ : Fin N => keyNoise)
  let otherSum := ∑ i ∈ Finset.univ.erase h, keyGenShare a (sks i) (errs i)
  let pkShares := Function.update (fun i => keyGenShare a (sks i) (errs i)) h (bAgg - otherSum)
  let cpk := dKeyGen a pkShares
  pure ⟨a, pkShares, cpk, fun i => sks i.1, fun i => errs i.1, ct⟩

/-- **Ideal uniform view** (completely independent of the encrypted message `m`): `(a, b_agg)` and
`ct = (c₁, c₀)` are drawn uniformly and independently of all colluding keys. -/
noncomputable def idealUniformView (C : Finset (Fin N)) (h : Fin N)
    (secretLaw keyNoise : PMF (CiphertextRing n q)) : PMF (CollusionView N n q C) :=
  (PMF.uniformOfFintype
    (Matrix (Fin 2) (Fin 1) (Fin n → ZMod q) × (Fin 2 → Fin n → ZMod q))).bind
      (ctHopKernel C h secretLaw keyNoise 0)

/-- Semantic map formula for `keyHopKernel`, enabling downstream modules to transport views without
unfolding `keyHopKernel`. -/
theorem map_keyHopKernel {β : Type*} (C : Finset (Fin N)) (f : CollusionView N n q C → β)
    (h : Fin N) (secretLaw keyNoise ephemeralLaw encNoise : PMF (CiphertextRing n q))
    (m : CiphertextRing n q)
    (A : Matrix (Fin 1) (Fin 1) (Fin n → ZMod q)) (bVec : Fin 1 → Fin n → ZMod q) :
    (keyHopKernel C h secretLaw keyNoise ephemeralLaw encNoise m (A, bVec)).map f =
      (PMF.pi (fun _ : Fin N => secretLaw)).bind fun sks =>
        (PMF.pi (fun _ : Fin N => keyNoise)).bind fun errs =>
          ephemeralLaw.bind fun r =>
            encNoise.bind fun e1 =>
              encNoise.bind fun e2 =>
                PMF.pure (f (let a := Negacyclic.ofCoeffs (A 0 0)
                  let bh := Negacyclic.ofCoeffs (bVec 0)
                  let pkShares := Function.update (fun i => keyGenShare a (sks i) (errs i)) h bh
                  let cpk := dKeyGen a pkShares
                  CollusionView.mk (C := C) a pkShares cpk (fun i => sks i.1) (fun i => errs i.1)
                    (encrypt cpk r e1 e2 m))) := by
  simp only [keyHopKernel, pmf_norm]

/-- Semantic map formula for `ctHopKernel`, enabling downstream modules to transport views without
unfolding `ctHopKernel`. -/
theorem map_ctHopKernel {β : Type*} (C : Finset (Fin N)) (f : CollusionView N n q C → β)
    (h : Fin N) (secretLaw keyNoise : PMF (CiphertextRing n q)) (m : CiphertextRing n q)
    (M : Matrix (Fin 2) (Fin 1) (Fin n → ZMod q)) (w : Fin 2 → Fin n → ZMod q) :
    (ctHopKernel C h secretLaw keyNoise m (M, w)).map f =
      (PMF.pi (fun _ : Fin N => secretLaw)).bind fun sks =>
        (PMF.pi (fun _ : Fin N => keyNoise)).bind fun errs =>
          PMF.pure (f (let a := Negacyclic.ofCoeffs (M 0 0)
            let bAgg := Negacyclic.ofCoeffs (M 1 0)
            let ct : Ciphertext n q := ⟨Negacyclic.ofCoeffs (w 0), Negacyclic.ofCoeffs (w 1) + m⟩
            let otherSum := ∑ i ∈ Finset.univ.erase h, keyGenShare a (sks i) (errs i)
            let pkShares := Function.update (fun i => keyGenShare a (sks i) (errs i)) h
              (bAgg - otherSum)
            let cpk := dKeyGen a pkShares
            CollusionView.mk (C := C) a pkShares cpk (fun i => sks i.1)
              (fun i => errs i.1) ct)) := by
  simp only [ctHopKernel, pmf_norm]

/-- Semantic bind formula for `hybrid1View`. -/
theorem hybrid1View_eq_uniform_bind (C : Finset (Fin N)) (h : Fin N)
    (secretLaw keyNoise ephemeralLaw encNoise : PMF (CiphertextRing n q))
    (m : CiphertextRing n q) :
    hybrid1View C h secretLaw keyNoise ephemeralLaw encNoise m =
      (PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin n → ZMod q) × (Fin 1 → Fin n → ZMod q))).bind
          (keyHopKernel C h secretLaw keyNoise ephemeralLaw encNoise m) := by
  rfl

/-- The `1 × 1` Ring-LWE secret law induced by `secretLaw`. -/
@[expose] noncomputable def ringLWESecretLaw (secretLaw : PMF (CiphertextRing n q)) :
    PMF (Fin 1 → Fin n → ZMod q) :=
  PMF.pi (fun _ : Fin 1 => secretLaw.map Negacyclic.coeffs)

/-- The `1 × 1` Ring-LWE error law induced by `keyNoise`. -/
@[expose] noncomputable def ringLWEErrorLaw1 (keyNoise : PMF (CiphertextRing n q)) :
    PMF (Fin 1 → Fin n → ZMod q) :=
  PMF.pi (fun _ : Fin 1 => keyNoise.map Negacyclic.coeffs)

/-- The `2 × 1` Ring-LWE error law induced by `encNoise`. -/
@[expose] noncomputable def ringLWEErrorLaw2 (encNoise : PMF (CiphertextRing n q)) :
    PMF (Fin 2 → Fin n → ZMod q) :=
  PMF.pi (fun _ : Fin 2 => encNoise.map Negacyclic.coeffs)

/-- Encryption tail shared by `collusionEncView` and `keyHopKernel`. -/
private noncomputable def viewTail (C : Finset (Fin N))
    (ephemeralLaw encNoise : PMF (CiphertextRing n q)) (m : CiphertextRing n q)
    (a : CiphertextRing n q) (pkShares : Fin N → CiphertextRing n q)
    (corruptSecrets corruptErrors : C → CiphertextRing n q) : PMF (CollusionView N n q C) :=
  ephemeralLaw.bind fun r =>
    encNoise.bind fun e1 =>
      encNoise.bind fun e2 =>
        PMF.pure ⟨a, pkShares, dKeyGen a pkShares, corruptSecrets, corruptErrors,
          encrypt (dKeyGen a pkShares) r e1 e2 m⟩

/-- **Exact Hybrid 0 identity (`collusionEncView = keyHop(real 1×1 Ring-LWE)`)**: whenever
`h ∉ C`, embedding a real `1 × 1` Ring-LWE sample into `keyHopKernel` produces the exact
distribution `collusionEncView C ... m`. -/
theorem collusionEncView_eq_keyHop (C : Finset (Fin N)) {h : Fin N} (hh : h ∉ C)
    (secretLaw keyNoise ephemeralLaw encNoise : PMF (CiphertextRing n q))
    (m : CiphertextRing n q) :
    collusionEncView C secretLaw keyNoise ephemeralLaw encNoise m =
      (ModuleLWE.sampleLaw (ringLWESecretLaw secretLaw) (ringLWEErrorLaw1 keyNoise)).bind
        (keyHopKernel C h secretLaw keyNoise ephemeralLaw encNoise m) := by
  have hLHS : collusionEncView C secretLaw keyNoise ephemeralLaw encNoise m =
      (PMF.uniformOfFintype (CiphertextRing n q)).bind fun a =>
        (PMF.pi (fun _ : Fin N => secretLaw)).bind fun sks =>
          (PMF.pi (fun _ : Fin N => keyNoise)).bind fun errs =>
            viewTail C ephemeralLaw encNoise m a
              (fun i => keyGenShare a (sks i) (errs i))
              (fun i => sks i.1) (fun i => errs i.1) := rfl
  have hRHS : (ModuleLWE.sampleLaw (ringLWESecretLaw secretLaw) (ringLWEErrorLaw1 keyNoise)).bind
        (keyHopKernel C h secretLaw keyNoise ephemeralLaw encNoise m) =
      (PMF.uniformOfFintype (CiphertextRing n q)).bind fun a =>
        secretLaw.bind fun sh =>
          keyNoise.bind fun eh =>
            (PMF.pi (fun _ : Fin N => secretLaw)).bind fun sks =>
              (PMF.pi (fun _ : Fin N => keyNoise)).bind fun errs =>
                viewTail C ephemeralLaw encNoise m a
                  (Function.update (fun i => keyGenShare a (sks i) (errs i)) h
                    (keyGenShare a sh eh))
                  (fun i => sks i.1) (fun i => errs i.1) := by
    rw [ModuleLWE.sampleLaw, ringLWESecretLaw, ringLWEErrorLaw1, pmf_pi_fin1, pmf_pi_fin1,
      ← PMF.uniformOfFintype_map_equiv (mat11Equiv n q)]
    simp only [pmf_norm, keyHopKernel]
    rw [PMF.bind_comm secretLaw (PMF.uniformOfFintype (CiphertextRing n q))]
    refine congrArg _ (funext fun a => ?_)
    refine congrArg _ (funext fun sh => ?_)
    refine congrArg _ (funext fun eh => ?_)
    have h0 : Negacyclic.ofCoeffs (mat11Equiv n q a 0 0) = a := rfl
    rw [h0, sample_1x1_apply]
    rfl
  rw [hLHS, hRHS]
  refine congrArg _ (funext fun a => ?_)
  have hstep1 :
      (PMF.pi (fun _ : Fin N => secretLaw)).bind (fun sks =>
        (PMF.pi (fun _ : Fin N => keyNoise)).bind fun errs =>
          viewTail C ephemeralLaw encNoise m a
            (fun i => keyGenShare a (sks i) (errs i))
            (fun i => sks i.1) (fun i => errs i.1)) =
      secretLaw.bind (fun sh =>
        (PMF.pi (fun _ : Fin N => secretLaw)).bind fun sks =>
          (PMF.pi (fun _ : Fin N => keyNoise)).bind fun errs =>
            viewTail C ephemeralLaw encNoise m a
              (Function.update (fun i => keyGenShare a (sks i) (errs i)) h
                (keyGenShare a sh (errs h)))
              (fun i => sks i.1) (fun i => errs i.1)) := by
    have hrew : (fun sks : Fin N → CiphertextRing n q =>
        (PMF.pi (fun _ : Fin N => keyNoise)).bind fun errs =>
          viewTail C ephemeralLaw encNoise m a
            (fun i => keyGenShare a (sks i) (errs i))
            (fun i => sks i.1) (fun i => errs i.1)) =
        (fun sks =>
          (PMF.pi (fun _ : Fin N => keyNoise)).bind fun errs =>
            viewTail C ephemeralLaw encNoise m a
              (Function.update (fun i => keyGenShare a (sks i) (errs i)) h
                (keyGenShare a (sks h) (errs h)))
              (fun i => sks i.1) (fun i => errs i.1)) := by
      funext sks; congr 1; funext errs
      have hupd : (fun i => keyGenShare a (sks i) (errs i)) =
          Function.update (fun i => keyGenShare a (sks i) (errs i)) h
            (keyGenShare a (sks h) (errs h)) := by
        funext i
        by_cases hi : i = h
        · subst hi; simp
        · simp [Function.update_of_ne hi]
      rw [← hupd]
    rw [hrew]
    refine pi_bind_update_self secretLaw h
      (fun sks sh =>
        (PMF.pi (fun _ : Fin N => keyNoise)).bind fun errs =>
          viewTail C ephemeralLaw encNoise m a
            (Function.update (fun i => keyGenShare a (sks i) (errs i)) h
              (keyGenShare a sh (errs h)))
            (fun i => sks i.1) (fun i => errs i.1)) ?_
    intro x y sh hxy
    congr 1; funext errs
    have hpk : Function.update (fun i => keyGenShare a (x i) (errs i)) h
        (keyGenShare a sh (errs h)) =
        Function.update (fun i => keyGenShare a (y i) (errs i)) h
        (keyGenShare a sh (errs h)) := by
      funext i
      by_cases hi : i = h
      · subst hi; simp
      · simp [Function.update_of_ne hi, hxy i hi]
    have hcor : (fun i : C => x i.1) = (fun i : C => y i.1) := by
      funext i; exact hxy i.1 (fun heq => hh (heq ▸ i.2))
    rw [hpk, hcor]
  rw [hstep1]
  refine congrArg _ (funext fun sh => ?_)
  rw [PMF.bind_comm keyNoise (PMF.pi fun _ : Fin N => secretLaw)]
  refine congrArg _ (funext fun sks => ?_)
  refine pi_bind_update_self keyNoise h
    (fun errs eh =>
      viewTail C ephemeralLaw encNoise m a
        (Function.update (fun i => keyGenShare a (sks i) (errs i)) h (keyGenShare a sh eh))
        (fun i => sks i.1) (fun i => errs i.1)) ?_
  intro x y eh hxy
  have hpk : Function.update (fun i => keyGenShare a (sks i) (x i)) h (keyGenShare a sh eh) =
      Function.update (fun i => keyGenShare a (sks i) (y i)) h (keyGenShare a sh eh) := by
    funext i
    by_cases hi : i = h
    · subst hi; simp
    · simp [Function.update_of_ne hi, hxy i hi]
  have hcor : (fun i : C => x i.1) = (fun i : C => y i.1) := by
    funext i; exact hxy i.1 (fun heq => hh (heq ▸ i.2))
  rw [hpk, hcor]

/-- **Exact Hybrid 1 identity (`hybrid1View = ctHop(real 2×1 Ring-LWE)`)**: replacing honest
client `h`'s public key share with uniform makes the aggregated public key `(a, b_agg)` uniform
and independent of all other clients' keys, so `hybrid1View` is identically the pushforward of a
real `2 × 1` Ring-LWE sample under `ctHopKernel`. -/
theorem hybrid1View_eq_ctHop (C : Finset (Fin N)) (h : Fin N)
    (secretLaw keyNoise ephemeralLaw encNoise : PMF (CiphertextRing n q))
    (m : CiphertextRing n q) :
    hybrid1View C h secretLaw keyNoise ephemeralLaw encNoise m =
      (ModuleLWE.sampleLaw (ringLWESecretLaw ephemeralLaw) (ringLWEErrorLaw2 encNoise)).bind
        (ctHopKernel C h secretLaw keyNoise m) := by
  -- Express `hybrid1View` with `a` and `bh` drawn independently from uniform `CiphertextRing n q`.
  have hLHS : hybrid1View C h secretLaw keyNoise ephemeralLaw encNoise m =
      (PMF.uniformOfFintype (CiphertextRing n q)).bind fun a =>
        (PMF.pi (fun _ : Fin N => secretLaw)).bind fun sks =>
          (PMF.pi (fun _ : Fin N => keyNoise)).bind fun errs =>
            (PMF.uniformOfFintype (CiphertextRing n q)).bind fun bh =>
              let pkShares := Function.update (fun i => keyGenShare a (sks i) (errs i)) h bh
              let cpk := dKeyGen a pkShares
              ephemeralLaw.bind fun r =>
                encNoise.bind fun e1 =>
                  encNoise.bind fun e2 =>
                    PMF.pure ⟨a, pkShares, cpk, fun i => sks i.1, fun i => errs i.1,
                      encrypt cpk r e1 e2 m⟩ := by
    unfold hybrid1View
    rw [← Cslib.Probability.PMF.uniformOfFintype_prod,
      ← PMF.uniformOfFintype_map_equiv (mat11Equiv n q),
      ← PMF.uniformOfFintype_map_equiv (vec1Equiv n q)]
    simp only [pmf_norm, keyHopKernel, mat11Equiv, vec1Equiv, Equiv.coe_fn_mk,
      Negacyclic.ofCoeffs_coeffs]
    refine congrArg _ (funext fun a => ?_)
    rw [PMF.bind_comm (PMF.uniformOfFintype (CiphertextRing n q))
      (PMF.pi fun _ : Fin N => secretLaw)]
    refine congrArg _ (funext fun sks => ?_)
    exact PMF.bind_comm (PMF.uniformOfFintype (CiphertextRing n q))
      (PMF.pi fun _ : Fin N => keyNoise) _
  -- Express the RHS by unpacking `ModuleLWE.sampleLaw` for `2 × 1`.
  have hRHS : (ModuleLWE.sampleLaw (ringLWESecretLaw ephemeralLaw)
        (ringLWEErrorLaw2 encNoise)).bind (ctHopKernel C h secretLaw keyNoise m) =
      (PMF.uniformOfFintype (CiphertextRing n q)).bind fun a =>
        (PMF.pi (fun _ : Fin N => secretLaw)).bind fun sks =>
          (PMF.pi (fun _ : Fin N => keyNoise)).bind fun errs =>
            (PMF.uniformOfFintype (CiphertextRing n q)).bind fun bAgg =>
              let otherSum := ∑ i ∈ Finset.univ.erase h, keyGenShare a (sks i) (errs i)
              let pkShares := Function.update (fun i => keyGenShare a (sks i) (errs i)) h
                (bAgg - otherSum)
              let cpk := dKeyGen a pkShares
              ephemeralLaw.bind fun r =>
                encNoise.bind fun e1 =>
                  encNoise.bind fun e2 =>
                    PMF.pure (CollusionView.mk a pkShares cpk (fun i => sks i.1) (fun i => errs i.1)
                      (encrypt ⟨a, bAgg⟩ r e1 e2 m)) := by
    rw [ModuleLWE.sampleLaw, ringLWESecretLaw, ringLWEErrorLaw2, pmf_pi_fin1, pmf_pi_fin2,
      ← PMF.uniformOfFintype_map_equiv (mat21Equiv n q),
      ← Cslib.Probability.PMF.uniformOfFintype_prod]
    simp only [pmf_norm, ctHopKernel]
    rw [PMF.bind_comm ephemeralLaw (PMF.uniformOfFintype (CiphertextRing n q))]
    refine congrArg _ (funext fun a => ?_)
    rw [PMF.bind_comm ephemeralLaw (PMF.uniformOfFintype (CiphertextRing n q))]
    have hswap1 : ∀ bAgg : CiphertextRing n q,
        ephemeralLaw.bind (fun r =>
          encNoise.bind fun e1 =>
            encNoise.bind fun e2 =>
              (PMF.pi fun _ : Fin N => secretLaw).bind fun sks =>
                (PMF.pi fun _ : Fin N => keyNoise).bind fun errs =>
                  PMF.pure (CollusionView.mk (C := C)
                    (Negacyclic.ofCoeffs (mat21Equiv n q (a, bAgg) 0 0))
                    (Function.update
                      (fun i => keyGenShare (Negacyclic.ofCoeffs (mat21Equiv n q (a, bAgg) 0 0))
                        (sks i) (errs i))
                      h
                      (Negacyclic.ofCoeffs (mat21Equiv n q (a, bAgg) 1 0) -
                        ∑ i ∈ Finset.univ.erase h,
                          keyGenShare (Negacyclic.ofCoeffs (mat21Equiv n q (a, bAgg) 0 0))
                            (sks i) (errs i)))
                    (dKeyGen (Negacyclic.ofCoeffs (mat21Equiv n q (a, bAgg) 0 0))
                      (Function.update
                        (fun i => keyGenShare (Negacyclic.ofCoeffs (mat21Equiv n q (a, bAgg) 0 0))
                          (sks i) (errs i))
                        h
                        (Negacyclic.ofCoeffs (mat21Equiv n q (a, bAgg) 1 0) -
                          ∑ i ∈ Finset.univ.erase h,
                            keyGenShare (Negacyclic.ofCoeffs (mat21Equiv n q (a, bAgg) 0 0))
                              (sks i) (errs i))))
                    (fun i => sks i.1) (fun i => errs i.1)
                    ⟨Negacyclic.ofCoeffs
                        (ModuleLWE.sample (mat21Equiv n q (a, bAgg)) (fun _ => r.coeffs)
                          ![e1.coeffs, e2.coeffs] 0),
                     Negacyclic.ofCoeffs
                        (ModuleLWE.sample (mat21Equiv n q (a, bAgg)) (fun _ => r.coeffs)
                          ![e1.coeffs, e2.coeffs] 1) + m⟩)) =
        (PMF.pi fun _ : Fin N => secretLaw).bind fun sks =>
          (PMF.pi fun _ : Fin N => keyNoise).bind fun errs =>
            let otherSum := ∑ i ∈ Finset.univ.erase h, keyGenShare a (sks i) (errs i)
            let pkShares := Function.update (fun i => keyGenShare a (sks i) (errs i)) h
              (bAgg - otherSum)
            let cpk := dKeyGen a pkShares
            ephemeralLaw.bind fun r =>
              encNoise.bind fun e1 =>
                encNoise.bind fun e2 =>
                  PMF.pure (CollusionView.mk (C := C) a pkShares cpk (fun i => sks i.1)
                    (fun i => errs i.1) (encrypt ⟨a, bAgg⟩ r e1 e2 m)) := by
      intro bAgg
      have h0 : Negacyclic.ofCoeffs (mat21Equiv n q (a, bAgg) 0 0) = a := by simp [mat21Equiv]
      have h1 : Negacyclic.ofCoeffs (mat21Equiv n q (a, bAgg) 1 0) = bAgg := by simp [mat21Equiv]
      simp_rw [h0, h1, sample_2x1_apply0, sample_2x1_apply1]
      have hswap (p : PMF (CiphertextRing n q))
          (f : CiphertextRing n q → (Fin N → CiphertextRing n q) → (Fin N → CiphertextRing n q) →
            PMF (CollusionView N n q C)) :
          p.bind (fun x => (PMF.pi fun _ : Fin N => secretLaw).bind fun sks =>
            (PMF.pi fun _ : Fin N => keyNoise).bind fun errs => f x sks errs) =
          (PMF.pi fun _ : Fin N => secretLaw).bind fun sks =>
            (PMF.pi fun _ : Fin N => keyNoise).bind fun errs =>
              p.bind fun x => f x sks errs := by
        rw [PMF.bind_comm p (PMF.pi fun _ : Fin N => secretLaw)]
        refine congrArg _ (funext fun sks => ?_)
        exact PMF.bind_comm p (PMF.pi fun _ : Fin N => keyNoise) _
      simp_rw [hswap encNoise]
      exact hswap ephemeralLaw _
    simp_rw [hswap1]
    rw [PMF.bind_comm (PMF.uniformOfFintype (CiphertextRing n q))]
    refine congrArg _ (funext fun sks => ?_)
    exact PMF.bind_comm (PMF.uniformOfFintype (CiphertextRing n q))
      (PMF.pi fun _ : Fin N => keyNoise) _
  rw [hLHS, hRHS]
  refine congrArg _ (funext fun a => ?_)
  refine congrArg _ (funext fun sks => ?_)
  refine congrArg _ (funext fun errs => ?_)
  -- Change of variables `bAgg = bh + otherSum` via `Equiv.addRight otherSum`.
  let otherSum := ∑ i ∈ Finset.univ.erase h, keyGenShare a (sks i) (errs i)
  calc (PMF.uniformOfFintype (CiphertextRing n q)).bind (fun bh =>
        let pkShares := Function.update (fun i => keyGenShare a (sks i) (errs i)) h bh
        let cpk := dKeyGen a pkShares
        ephemeralLaw.bind fun r =>
          encNoise.bind fun e1 =>
            encNoise.bind fun e2 =>
              PMF.pure ⟨a, pkShares, cpk, fun i => sks i.1, fun i => errs i.1,
                encrypt cpk r e1 e2 m⟩)
      = (PMF.uniformOfFintype (CiphertextRing n q)).bind (fun bh =>
          let bAgg := bh + otherSum
          let pkShares := Function.update (fun i => keyGenShare a (sks i) (errs i)) h
            (bAgg - otherSum)
          let cpk := dKeyGen a pkShares
          ephemeralLaw.bind fun r =>
            encNoise.bind fun e1 =>
              encNoise.bind fun e2 =>
                PMF.pure (CollusionView.mk a pkShares cpk (fun i => sks i.1) (fun i => errs i.1)
                  (encrypt ⟨a, bAgg⟩ r e1 e2 m))) := by
        refine congrArg _ (funext fun bh => ?_)
        have hsub : bh + otherSum - otherSum = bh := add_sub_cancel_right bh otherSum
        have hcpk : dKeyGen a (Function.update (fun i => keyGenShare a (sks i) (errs i)) h bh) =
            ⟨a, bh + otherSum⟩ := by
          refine PublicKey.ext rfl ?_
          simp only [dKeyGen_pub]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h), Function.update_self]
          exact congrArg (bh + ·) (Finset.sum_congr rfl fun i hi =>
            Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _)
        simp only [hsub, hcpk]
    _ = ((PMF.uniformOfFintype (CiphertextRing n q)).map (Equiv.addRight otherSum)).bind
          (fun bAgg =>
            let pkShares := Function.update (fun i => keyGenShare a (sks i) (errs i)) h
              (bAgg - otherSum)
            let cpk := dKeyGen a pkShares
            ephemeralLaw.bind fun r =>
              encNoise.bind fun e1 =>
                encNoise.bind fun e2 =>
                  PMF.pure (CollusionView.mk a pkShares cpk (fun i => sks i.1) (fun i => errs i.1)
                    (encrypt ⟨a, bAgg⟩ r e1 e2 m))) := by
        rw [PMF.bind_map]
        rfl
    _ = _ := by rw [PMF.uniformOfFintype_map_equiv (Equiv.addRight otherSum)]

/-- **Exact Hybrid 2 identity (`ctHop(uniform 2×1) = idealUniformView`, independent of `m`)**:
pushing a uniform `2 × 1` pair through `ctHopKernel` produces a message-independent ideal view
because adding `m` to the uniform second ciphertext coordinate is a bijection. -/
theorem idealUniformView_eq_ctHop_uniform (C : Finset (Fin N)) (h : Fin N)
    (secretLaw keyNoise : PMF (CiphertextRing n q)) (m : CiphertextRing n q) :
    (PMF.uniformOfFintype
      (Matrix (Fin 2) (Fin 1) (Fin n → ZMod q) × (Fin 2 → Fin n → ZMod q))).bind
        (ctHopKernel C h secretLaw keyNoise m) =
      idealUniformView C h secretLaw keyNoise := by
  unfold idealUniformView
  let shiftVec : (Fin 2 → Fin n → ZMod q) ≃ (Fin 2 → Fin n → ZMod q) :=
    (vec2Equiv n q).symm.trans
      (((Equiv.refl _).prodCongr (Equiv.addRight m)).trans (vec2Equiv n q))
  let shiftPair :
      (Matrix (Fin 2) (Fin 1) (Fin n → ZMod q) × (Fin 2 → Fin n → ZMod q)) ≃
      (Matrix (Fin 2) (Fin 1) (Fin n → ZMod q) × (Fin 2 → Fin n → ZMod q)) :=
    (Equiv.refl _).prodCongr shiftVec
  calc (PMF.uniformOfFintype _).bind (ctHopKernel C h secretLaw keyNoise m)
      = (PMF.uniformOfFintype _).bind (ctHopKernel C h secretLaw keyNoise 0 ∘ shiftPair) := by
        refine congrArg _ (funext fun ⟨M, w⟩ => ?_)
        have hw0 : Negacyclic.ofCoeffs (shiftVec w 0) = Negacyclic.ofCoeffs (w 0) := by
          simp [shiftVec, vec2Equiv]
        have hw1 : Negacyclic.ofCoeffs (shiftVec w 1) + 0 = Negacyclic.ofCoeffs (w 1) + m := by
          change Negacyclic.ofCoeffs (w 1 + m.coeffs) + 0 = Negacyclic.ofCoeffs (w 1) + m
          rw [add_zero]
          rfl
        simp only [Function.comp_apply, ctHopKernel, shiftPair, Equiv.prodCongr_apply,
          Equiv.refl_apply, Prod.map_apply, hw0, hw1]
    _ = ((PMF.uniformOfFintype _).map shiftPair).bind (ctHopKernel C h secretLaw keyNoise 0) := by
        rw [PMF.bind_map]
    _ = (PMF.uniformOfFintype _).bind (ctHopKernel C h secretLaw keyNoise 0) := by
        rw [PMF.uniformOfFintype_map_equiv shiftPair]

/-- **Hidden-bit distinguishing game** for `MPHE.Enc(cpk, m₁)` vs. `MPHE.Enc(cpk, m₂)` under
passive collusion of coalition `C` (`Theorem 4.1`, `main.tex:451-453`): draw a uniform bit `b`,
generate the view for `m₁` (if `b = false`) or `m₂` (if `b = true`), run distinguisher `D`, and
return `guess == b`. -/
noncomputable def collusionHiddenBitGame (C : Finset (Fin N))
    (secretLaw keyNoise ephemeralLaw encNoise : PMF (CiphertextRing n q))
    (m1 m2 : CiphertextRing n q) (D : CollusionView N n q C → Game) : Game :=
  (PMF.uniformOfFintype Bool).bind fun b =>
    ((collusionEncView C secretLaw keyNoise ephemeralLaw encNoise
        (if b then m2 else m1)).bind D).map (fun guess => guess == b)

/-- **Theorem 4.1 — Concrete Finite-Instance Ring-LWE Bound (,
`main.tex:451-453`)**: for any `N ≥ 1` clients, any colluding subset `C : Finset (Fin N)` of size
`|C| ≤ N - 1`, any secret/noise distributions, any two plaintext polynomials `m₁, m₂`, and any
distinguisher `D`, there exists an honest client `h ∉ C` such that the distinguishing advantage
between `collusionEncView C ... m₁` and `collusionEncView C ... m₂` is bounded by the sum of two
`1 × 1` Ring-LWE advantages (key hops) and two `2 × 1` Ring-LWE advantages (ciphertext hops). -/
theorem mphe_collusion_advantage_le (hN : 0 < N) (C : Finset (Fin N)) (hC : C.card ≤ N - 1)
    (secretLaw keyNoise ephemeralLaw encNoise : PMF (CiphertextRing n q))
    (m1 m2 : CiphertextRing n q) (D : CollusionView N n q C → Game) :
    ∃ h : Fin N, h ∉ C ∧
      Game.advantage
          ((collusionEncView C secretLaw keyNoise ephemeralLaw encNoise m1).bind D)
          ((collusionEncView C secretLaw keyNoise ephemeralLaw encNoise m2).bind D) ≤
        Game.advantage
          ((ModuleLWE.sampleLaw (ringLWESecretLaw secretLaw) (ringLWEErrorLaw1 keyNoise)).bind
            fun p => (keyHopKernel C h secretLaw keyNoise ephemeralLaw encNoise m1 p).bind D)
          ((PMF.uniformOfFintype _).bind
            fun p => (keyHopKernel C h secretLaw keyNoise ephemeralLaw encNoise m1 p).bind D) +
        Game.advantage
          ((ModuleLWE.sampleLaw (ringLWESecretLaw ephemeralLaw) (ringLWEErrorLaw2 encNoise)).bind
            fun p => (ctHopKernel C h secretLaw keyNoise m1 p).bind D)
          ((PMF.uniformOfFintype _).bind
            fun p => (ctHopKernel C h secretLaw keyNoise m1 p).bind D) +
        Game.advantage
          ((ModuleLWE.sampleLaw (ringLWESecretLaw ephemeralLaw) (ringLWEErrorLaw2 encNoise)).bind
            fun p => (ctHopKernel C h secretLaw keyNoise m2 p).bind D)
          ((PMF.uniformOfFintype _).bind
            fun p => (ctHopKernel C h secretLaw keyNoise m2 p).bind D) +
        Game.advantage
          ((ModuleLWE.sampleLaw (ringLWESecretLaw secretLaw) (ringLWEErrorLaw1 keyNoise)).bind
            fun p => (keyHopKernel C h secretLaw keyNoise ephemeralLaw encNoise m2 p).bind D)
          ((PMF.uniformOfFintype _).bind
            fun p => (keyHopKernel C h secretLaw keyNoise ephemeralLaw encNoise m2 p).bind D) := by
  have hlt : C.card < (Finset.univ : Finset (Fin N)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨h, -, hh⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨h, hh, ?_⟩
  have hRealToIdeal (m : CiphertextRing n q) :
      Game.advantage
          ((collusionEncView C secretLaw keyNoise ephemeralLaw encNoise m).bind D)
          ((idealUniformView C h secretLaw keyNoise).bind D) ≤
        Game.advantage
          ((ModuleLWE.sampleLaw (ringLWESecretLaw secretLaw) (ringLWEErrorLaw1 keyNoise)).bind
            fun p => (keyHopKernel C h secretLaw keyNoise ephemeralLaw encNoise m p).bind D)
          ((PMF.uniformOfFintype _).bind
            fun p => (keyHopKernel C h secretLaw keyNoise ephemeralLaw encNoise m p).bind D) +
        Game.advantage
          ((ModuleLWE.sampleLaw (ringLWESecretLaw ephemeralLaw) (ringLWEErrorLaw2 encNoise)).bind
            fun p => (ctHopKernel C h secretLaw keyNoise m p).bind D)
          ((PMF.uniformOfFintype _).bind
            fun p => (ctHopKernel C h secretLaw keyNoise m p).bind D) := by
    have h1 : (collusionEncView C secretLaw keyNoise ephemeralLaw encNoise m).bind D =
        (ModuleLWE.sampleLaw (ringLWESecretLaw secretLaw) (ringLWEErrorLaw1 keyNoise)).bind
          fun p => (keyHopKernel C h secretLaw keyNoise ephemeralLaw encNoise m p).bind D := by
      rw [collusionEncView_eq_keyHop C hh, PMF.bind_bind]
    have h2 : (hybrid1View C h secretLaw keyNoise ephemeralLaw encNoise m).bind D =
        (PMF.uniformOfFintype _).bind
          fun p => (keyHopKernel C h secretLaw keyNoise ephemeralLaw encNoise m p).bind D := by
      rw [hybrid1View, PMF.bind_bind]
    have h3 : (hybrid1View C h secretLaw keyNoise ephemeralLaw encNoise m).bind D =
        (ModuleLWE.sampleLaw (ringLWESecretLaw ephemeralLaw) (ringLWEErrorLaw2 encNoise)).bind
          fun p => (ctHopKernel C h secretLaw keyNoise m p).bind D := by
      rw [hybrid1View_eq_ctHop C h, PMF.bind_bind]
    have h4 : (idealUniformView C h secretLaw keyNoise).bind D =
        (PMF.uniformOfFintype _).bind
          fun p => (ctHopKernel C h secretLaw keyNoise m p).bind D := by
      rw [← idealUniformView_eq_ctHop_uniform C h secretLaw keyNoise m, PMF.bind_bind]
    calc Game.advantage
            ((collusionEncView C secretLaw keyNoise ephemeralLaw encNoise m).bind D)
            ((idealUniformView C h secretLaw keyNoise).bind D)
        ≤ Game.advantage
            ((collusionEncView C secretLaw keyNoise ephemeralLaw encNoise m).bind D)
            ((hybrid1View C h secretLaw keyNoise ephemeralLaw encNoise m).bind D) +
          Game.advantage
            ((hybrid1View C h secretLaw keyNoise ephemeralLaw encNoise m).bind D)
            ((idealUniformView C h secretLaw keyNoise).bind D) :=
          Game.advantage_triangle _ _ _
      _ = _ := by rw [h1, h2, ← h2, h3, h4]
  calc Game.advantage
          ((collusionEncView C secretLaw keyNoise ephemeralLaw encNoise m1).bind D)
          ((collusionEncView C secretLaw keyNoise ephemeralLaw encNoise m2).bind D)
      ≤ Game.advantage
          ((collusionEncView C secretLaw keyNoise ephemeralLaw encNoise m1).bind D)
          ((idealUniformView C h secretLaw keyNoise).bind D) +
        Game.advantage
          ((idealUniformView C h secretLaw keyNoise).bind D)
          ((collusionEncView C secretLaw keyNoise ephemeralLaw encNoise m2).bind D) :=
        Game.advantage_triangle _ _ _
    _ = Game.advantage
          ((collusionEncView C secretLaw keyNoise ephemeralLaw encNoise m1).bind D)
          ((idealUniformView C h secretLaw keyNoise).bind D) +
        Game.advantage
          ((collusionEncView C secretLaw keyNoise ephemeralLaw encNoise m2).bind D)
          ((idealUniformView C h secretLaw keyNoise).bind D) := by
        rw [Game.advantage_comm ((idealUniformView _ _ _ _).bind D)]
    _ ≤ _ := by
        have hm1 := hRealToIdeal m1
        have hm2 := hRealToIdeal m2
        calc Game.advantage
                ((collusionEncView C secretLaw keyNoise ephemeralLaw encNoise m1).bind D)
                ((idealUniformView C h secretLaw keyNoise).bind D) +
              Game.advantage
                ((collusionEncView C secretLaw keyNoise ephemeralLaw encNoise m2).bind D)
                ((idealUniformView C h secretLaw keyNoise).bind D)
            ≤ (_ + _) + (_ + _) := add_le_add hm1 hm2
          _ = _ := by abel

/-- **Theorem 4.1 — Hidden-Bit `1/2`-Chance Form (, `main.tex:451-453`)**:
twice the adversary's guessing advantage `|Pr[win] - 1/2|` in distinguishing `MPHE.Enc(cpk, m₁)`
and `MPHE.Enc(cpk, m₂)` under at most `N - 1` colluding clients is bounded by the same four
concrete Ring-LWE advantages. -/
theorem mphe_collusion_guessingAdvantage_le (hN : 0 < N) (C : Finset (Fin N)) (hC : C.card ≤ N - 1)
    (secretLaw keyNoise ephemeralLaw encNoise : PMF (CiphertextRing n q))
    (m1 m2 : CiphertextRing n q) (D : CollusionView N n q C → Game) :
    ∃ h : Fin N, h ∉ C ∧
      2 * Game.guessingAdvantage
            (collusionHiddenBitGame C secretLaw keyNoise ephemeralLaw encNoise m1 m2 D) ≤
        Game.advantage
          ((ModuleLWE.sampleLaw (ringLWESecretLaw secretLaw) (ringLWEErrorLaw1 keyNoise)).bind
            fun p => (keyHopKernel C h secretLaw keyNoise ephemeralLaw encNoise m1 p).bind D)
          ((PMF.uniformOfFintype _).bind
            fun p => (keyHopKernel C h secretLaw keyNoise ephemeralLaw encNoise m1 p).bind D) +
        Game.advantage
          ((ModuleLWE.sampleLaw (ringLWESecretLaw ephemeralLaw) (ringLWEErrorLaw2 encNoise)).bind
            fun p => (ctHopKernel C h secretLaw keyNoise m1 p).bind D)
          ((PMF.uniformOfFintype _).bind
            fun p => (ctHopKernel C h secretLaw keyNoise m1 p).bind D) +
        Game.advantage
          ((ModuleLWE.sampleLaw (ringLWESecretLaw ephemeralLaw) (ringLWEErrorLaw2 encNoise)).bind
            fun p => (ctHopKernel C h secretLaw keyNoise m2 p).bind D)
          ((PMF.uniformOfFintype _).bind
            fun p => (ctHopKernel C h secretLaw keyNoise m2 p).bind D) +
        Game.advantage
          ((ModuleLWE.sampleLaw (ringLWESecretLaw secretLaw) (ringLWEErrorLaw1 keyNoise)).bind
            fun p => (keyHopKernel C h secretLaw keyNoise ephemeralLaw encNoise m2 p).bind D)
          ((PMF.uniformOfFintype _).bind
            fun p => (keyHopKernel C h secretLaw keyNoise ephemeralLaw encNoise m2 p).bind D) := by
  have hEq : Game.advantage
        ((collusionEncView C secretLaw keyNoise ephemeralLaw encNoise m1).bind D)
        ((collusionEncView C secretLaw keyNoise ephemeralLaw encNoise m2).bind D) =
      2 * Game.guessingAdvantage
        (collusionHiddenBitGame C secretLaw keyNoise ephemeralLaw encNoise m1 m2 D) := by
    simpa only [collusionHiddenBitGame, Bool.false_eq_true, ↓reduceIte] using
      Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq
        (fun b => (collusionEncView C secretLaw keyNoise ephemeralLaw encNoise
          (if b then m2 else m1)).bind D)
  rw [← hEq]
  exact mphe_collusion_advantage_le hN C hC secretLaw keyNoise ephemeralLaw encNoise m1 m2 D

/-- **Eavesdropper confidentiality of target-key-switched output (`Section IV-C`,
`main.tex:458-465`)**: because `pubKeySwitchAgg` equals `encrypt tpk rAgg e1Agg e2Agg y` where
`y = decPhase csk ct` (`pubKeySwitchAgg_eq_encrypt`), the view `(tpk, ct')` observed by an
eavesdropper on the client-to-coordinator channel is a `1`-party (`C = ∅`) instance of
`collusionEncView` under `(tpk, tsk)`. Hence distinguishing two switched prediction outputs
`y₁, y₂` reduces directly to `1 × 1` and `2 × 1` Ring-LWE under the coordinator's target key. -/
theorem pubKeySwitch_eavesdropper_advantage_le
    (tskLaw tKeyNoise rAggLaw eAggLaw : PMF (CiphertextRing n q))
    (y1 y2 : CiphertextRing n q) (D : PublicKey n q × Ciphertext n q → Game) :
    let D' : CollusionView 1 n q ∅ → Game := fun v => D (v.cpk, v.ciphertext)
    Game.advantage
        ((collusionEncView (N := 1) ∅ tskLaw tKeyNoise rAggLaw eAggLaw y1).bind D')
        ((collusionEncView (N := 1) ∅ tskLaw tKeyNoise rAggLaw eAggLaw y2).bind D') ≤
      Game.advantage
        ((ModuleLWE.sampleLaw (ringLWESecretLaw tskLaw) (ringLWEErrorLaw1 tKeyNoise)).bind
          fun p => (keyHopKernel (N := 1) ∅ 0 tskLaw tKeyNoise rAggLaw eAggLaw y1 p).bind D')
        ((PMF.uniformOfFintype _).bind
          fun p => (keyHopKernel (N := 1) ∅ 0 tskLaw tKeyNoise rAggLaw eAggLaw y1 p).bind D') +
      Game.advantage
        ((ModuleLWE.sampleLaw (ringLWESecretLaw rAggLaw) (ringLWEErrorLaw2 eAggLaw)).bind
          fun p => (ctHopKernel (N := 1) ∅ 0 tskLaw tKeyNoise y1 p).bind D')
        ((PMF.uniformOfFintype _).bind
          fun p => (ctHopKernel (N := 1) ∅ 0 tskLaw tKeyNoise y1 p).bind D') +
      Game.advantage
        ((ModuleLWE.sampleLaw (ringLWESecretLaw rAggLaw) (ringLWEErrorLaw2 eAggLaw)).bind
          fun p => (ctHopKernel (N := 1) ∅ 0 tskLaw tKeyNoise y2 p).bind D')
        ((PMF.uniformOfFintype _).bind
          fun p => (ctHopKernel (N := 1) ∅ 0 tskLaw tKeyNoise y2 p).bind D') +
      Game.advantage
        ((ModuleLWE.sampleLaw (ringLWESecretLaw tskLaw) (ringLWEErrorLaw1 tKeyNoise)).bind
          fun p => (keyHopKernel (N := 1) ∅ 0 tskLaw tKeyNoise rAggLaw eAggLaw y2 p).bind D')
        ((PMF.uniformOfFintype _).bind
          fun p => (keyHopKernel (N := 1) ∅ 0 tskLaw tKeyNoise rAggLaw eAggLaw y2 p).bind D') := by
  intro D'
  obtain ⟨h, -, hbound⟩ :=
    mphe_collusion_advantage_le (N := 1) (by omega) ∅ (by simp)
      tskLaw tKeyNoise rAggLaw eAggLaw y1 y2 D'
  have hh0 : h = 0 := Subsingleton.elim h 0
  subst hh0
  exact hbound

end ConcreteSecurity

end Papers.arxiv_2405_03775
