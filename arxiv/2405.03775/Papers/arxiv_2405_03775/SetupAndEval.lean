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

public import Papers.arxiv_2405_03775.Defs
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Additive
public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Languages.Probabilistic.Norm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Setup Phase (Proposition 4.1), Homomorphism, Secure Aggregation, and Distributed Decryption

This module formalizes the algebraic and cryptographic correctness results of `arXiv:2405.03775`
across Sections II-A, II-B, IV-A, IV-B-2, and IV-C:

* **Proposition 4.1 (`prop1`, `main.tex:318-320`)**: the collective public key `cpk = ∑ i, pk_i`
  aggregated in the setup phase is an RLWE public key corresponding to the collective secret key
  `csk = ∑ i, sk_i`, and encryption under `cpk` decrypts correctly under `csk` (both in CKKS
  approximate decryption phase and in exact bit-encoded decryption under centered-lift noise
  bounds).
* **Collective secret-key secrecy (`main.tex:321`)**: any coalition of at most `N - 1` clients has
  zero statistical information about `csk = ∑ i, sk_i`, bridged directly to
  `Cslib.Crypto.Protocols.SecretSharing.additiveUniformAccessScheme` and proved directly for
  independent client key generation.
* **Homomorphism (`main.tex:190`)**: exact decryption-phase homomorphism for `Add`, finite sums,
  plaintext multiplication, relinearized `Mul` (plain and gadget-decomposed), `Rot` (including
  Galois automorphisms `X ↦ X^g` for odd `g`), and plaintext-weight linear layers.
* **Secure aggregation (`main.tex:192-199`)**: end-to-end correctness of collective encryption,
  ciphertext summation `ct = ∑ ct_i`, and distributed decryption.
* **Collective public-key switching vs. direct partial decryption (`main.tex:182-185, 418,
  458-465`)**: exact aggregation identity `pubKeySwitchAgg = encrypt tpk ...`, coordinator
  decryption correctness under `tsk`, and the eavesdropper plaintext-recovery theorem for
  unswitched `MPHE.Reconstruct`/`MPHE.Dec`.

## Main results

* `Papers.arxiv_2405_03775.prop1_dKeyGen_eq_rlwePublicKey`: Proposition 4.1.
* `Papers.arxiv_2405_03775.decPhase_encrypt_dKeyGen`,
  `Papers.arxiv_2405_03775.decryptBits_encrypt_dKeyGen_of_bounds`: approximate and exact
  decryption under `cpk` and `csk`.
* `Papers.arxiv_2405_03775.collectiveSecretKey_accessStructure_privacy`,
  `Papers.arxiv_2405_03775.collectiveSecretKey_indep_of_coalition`: `(N - 1)`-collusion secrecy
  of `csk`.
* `Papers.arxiv_2405_03775.decPhase_evalAdd`, `Papers.arxiv_2405_03775.decPhase_evalSum`,
  `Papers.arxiv_2405_03775.decPhase_evalPlainMul`, `Papers.arxiv_2405_03775.decPhase_evalMul`,
  `Papers.arxiv_2405_03775.decPhase_evalMulDecomposed`,
  `Papers.arxiv_2405_03775.decPhase_evalRot`: MPHE homomorphism properties.
* `Papers.arxiv_2405_03775.pubKeySwitchAgg_eq_encrypt`,
  `Papers.arxiv_2405_03775.aggDecPhase_pubKeySwitch`,
  `Papers.arxiv_2405_03775.aggDecBits_pubKeySwitch_of_bounds`,
  `Papers.arxiv_2405_03775.reconstruct_eavesdropper_recovers`: distributed decryption via
  target-key switching versus eavesdropper vulnerability of raw partial decryptions.
-/

public section

namespace Papers.arxiv_2405_03775

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing Cslib.Probability

/-! ### Proposition 4.1: Setup Phase Collective Public Key (`main.tex:318-320`) -/

section SetupPhase

variable {n q : ℕ}

/-- **Proposition 4.1** (, `main.tex:318-320`):
When each of the `N` clients generates an RLWE key share `pk_i = a * sk_i + e_i` under the common
random polynomial `a`, the aggregated collective public key `cpk = dKeyGen a pk` output by the
setup phase is the RLWE public key corresponding to the collective secret key
`csk = ∑ i, sk_i` (with aggregated key-generation error `∑ i, e_i`). -/
theorem prop1_dKeyGen_eq_rlwePublicKey {N : ℕ} (a : CiphertextRing n q)
    (sks errs : Fin N → CiphertextRing n q) :
    dKeyGen a (fun i => keyGenShare a (sks i) (errs i)) =
      rlwePublicKey a (collectiveSecretKey sks) (∑ i : Fin N, errs i) := by
  ext
  · rfl
  · simp only [dKeyGen_pub, rlwePublicKey_pub, sum_keyGenShare]
    rfl

/-- Exact decryption phase for a single RLWE ciphertext encrypted under `rlwePublicKey a sk err`. -/
theorem decPhase_encrypt_rlwePublicKey (a sk err r e1 e2 m : CiphertextRing n q) :
    decPhase sk (encrypt (rlwePublicKey a sk err) r e1 e2 m) =
      m + (err * r - e1 * sk + e2) := by
  rw [decPhase_encrypt_gen, rlwePublicKey_pub, rlwePublicKey_crs, keyGenShare_sub_mul]

/-- **Decryption phase under the setup-phase collective key**: encrypting `m` under the collective
public key `cpk = dKeyGen a (fun i => keyGenShare a (sks i) (errs i))` yields decryption phase
`m + ((∑ i, errs i) * r - e1 * csk + e2)` under `csk = ∑ i, sks i`. -/
theorem decPhase_encrypt_dKeyGen {N : ℕ} (a : CiphertextRing n q)
    (sks errs : Fin N → CiphertextRing n q) (r e1 e2 m : CiphertextRing n q) :
    decPhase (collectiveSecretKey sks)
        (encrypt (dKeyGen a (fun i => keyGenShare a (sks i) (errs i))) r e1 e2 m) =
      m + ((∑ i : Fin N, errs i) * r - e1 * collectiveSecretKey sks + e2) := by
  rw [prop1_dKeyGen_eq_rlwePublicKey, decPhase_encrypt_rlwePublicKey]

/-- Centered infinity-norm bound on a sum of `N` ring elements in `CiphertextRing n q`: if each
`f j` has centered lift bounded by `B`, then `∑ j, f j` has an integer lift bounded by `N * B`. -/
private theorem exists_intLift_sum_le {N B : ℕ} {f : Fin N → CiphertextRing n q}
    (hf : ∀ j, SIS.inInfNormBound B (f j).coeffs) :
    ∃ z : Fin n → ℤ,
      (∀ i, |z i| ≤ N * B) ∧
      (∑ j : Fin N, f j).coeffs = fun i => (z i : ZMod q) := by
  refine ⟨fun i => ∑ j : Fin N, SIS.liftCentered (f j).coeffs i, fun i => ?_, ?_⟩
  · calc |∑ j : Fin N, SIS.liftCentered (f j).coeffs i|
        ≤ ∑ j : Fin N, |SIS.liftCentered (f j).coeffs i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin N, (B : ℤ) := Finset.sum_le_sum fun j _ => hf j i
      _ = (N * B : ℕ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_mul]
  · funext i
    simp only [Negacyclic.coeffs_sum, Finset.sum_apply, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [SIS.liftCentered, ZMod.coe_valMinAbs]

/-- Helper bounding the centered lift of a product `x * y` in `CiphertextRing n q` given integer
lifts of `x` and `y` bounded by `Bx` and `By`. -/
private theorem exists_intLift_mul_le {Bx By : ℕ} {x y : CiphertextRing n q}
    {zx zy : Fin n → ℤ} (hx : ∀ i, |zx i| ≤ Bx) (hy : ∀ i, |zy i| ≤ By)
    (hxEq : x.coeffs = fun i => (zx i : ZMod q))
    (hyEq : y.coeffs = fun i => (zy i : ZMod q)) :
    ∃ z : Fin n → ℤ,
      (∀ i, |z i| ≤ n * Bx * By) ∧
      (x * y).coeffs = fun i => (z i : ZMod q) := by
  refine ⟨negacyclicMul zx zy, fun i => ?_, ?_⟩
  · simpa [Nat.cast_mul, mul_assoc] using abs_negacyclicMul_le hx hy i
  · funext i
    rw [Negacyclic.coeffs_mul, hxEq, hyEq]
    have hmap := congrFun (map_negacyclicMul (Int.castRingHom (ZMod q)) zx zy) i
    simpa only [Function.comp_def, Int.coe_castRingHom] using hmap.symm

/-- **Exact bit-decryption correctness under collective public key `cpk`**: when every client's
secret share has centered `ℓ_∞` norm `≤ B_s`, every error polynomial (`errs i`, `e1`, `e2`) has
centered `ℓ_∞` norm `≤ B_e`, ephemeral randomness `r` has centered `ℓ_∞` norm `≤ B_r`, and the
modulus satisfies `4 * (N * n * B_e * B_r + N * n * B_e * B_s + B_e) + 2 < q`, decrypting
`encrypt cpk r e1 e2 (encodeBits m)` with `csk = ∑ i, sks i` recovers `m` identically. -/
theorem decryptBits_encrypt_dKeyGen_of_bounds {N B_s B_r B_e : ℕ}
    (hq : 4 * (N * n * B_e * B_r + N * n * B_e * B_s + B_e) + 2 < q)
    (a : CiphertextRing n q) {sks errs : Fin N → CiphertextRing n q}
    {r e1 e2 : CiphertextRing n q}
    (hsk : ∀ j, SIS.inInfNormBound B_s (sks j).coeffs)
    (herr : ∀ j, SIS.inInfNormBound B_e (errs j).coeffs)
    (hr : SIS.inInfNormBound B_r r.coeffs)
    (he1 : SIS.inInfNormBound B_e e1.coeffs)
    (he2 : SIS.inInfNormBound B_e e2.coeffs)
    (m : Fin n → Bool) :
    decryptBits (collectiveSecretKey sks)
      (encrypt (dKeyGen a (fun i => keyGenShare a (sks i) (errs i))) r e1 e2 (encodeBits m)) =
      m := by
  obtain ⟨zErr, hzErrB, hzErrEq⟩ := exists_intLift_sum_le herr
  obtain ⟨zSk, hzSkB, hzSkEq⟩ := exists_intLift_sum_le hsk
  have hrEq : r.coeffs = fun i => (SIS.liftCentered r.coeffs i : ZMod q) := by
    funext i; simp [SIS.liftCentered, ZMod.coe_valMinAbs]
  have he1Eq : e1.coeffs = fun i => (SIS.liftCentered e1.coeffs i : ZMod q) := by
    funext i; simp [SIS.liftCentered, ZMod.coe_valMinAbs]
  have he2Eq : e2.coeffs = fun i => (SIS.liftCentered e2.coeffs i : ZMod q) := by
    funext i; simp [SIS.liftCentered, ZMod.coe_valMinAbs]
  obtain ⟨z1, hz1B, hz1Eq⟩ := exists_intLift_mul_le hzErrB hr hzErrEq hrEq
  obtain ⟨z2, hz2B, hz2Eq⟩ := exists_intLift_mul_le he1 hzSkB he1Eq hzSkEq
  let totalErr : Fin n → ℤ := fun i => z1 i - z2 i + SIS.liftCentered e2.coeffs i
  have hbound : ∀ i, |totalErr i| ≤ (N * n * B_e * B_r + N * n * B_e * B_s + B_e : ℕ) := by
    intro i
    have h1 := hz1B i
    have h2 := hz2B i
    have h3 : |SIS.liftCentered e2.coeffs i| ≤ (B_e : ℤ) := he2 i
    have htri : |totalErr i| ≤ |z1 i| + |z2 i| + |SIS.liftCentered e2.coeffs i| := by
      dsimp only [totalErr]
      calc |z1 i - z2 i + SIS.liftCentered e2.coeffs i|
          ≤ |z1 i - z2 i| + |SIS.liftCentered e2.coeffs i| := abs_add_le _ _
        _ ≤ |z1 i| + |z2 i| + |SIS.liftCentered e2.coeffs i| := by
            gcongr; exact abs_sub _ _
    push_cast at h1 h2 ⊢
    linarith
  have hcoeffs : (decPhase (collectiveSecretKey sks)
      (encrypt (dKeyGen a (fun i => keyGenShare a (sks i) (errs i))) r e1 e2
        (encodeBits m))).coeffs =
      encodePolyMsg q m + fun i => (totalErr i : ZMod q) := by
    rw [decPhase_encrypt_dKeyGen]
    funext i
    have h1i := congrFun hz1Eq i
    have h2i := congrFun hz2Eq i
    have h3i := congrFun he2Eq i
    simp only [coeffs_encodeBits, Negacyclic.coeffs_add, Negacyclic.coeffs_sub,
      Pi.add_apply, Pi.sub_apply, totalErr, Int.cast_add, Int.cast_sub]
    rw [mul_collectiveSecretKey, ← Finset.mul_sum, h1i, h2i, ← h3i]
  exact decryptBits_of_phase_coeffs_eq hq hcoeffs hbound

/-! ### Additive Secrecy of the Collective Secret Key (`main.tex:321`) -/

/-- **Additive `(N, N)` secret-sharing privacy of `csk`** via `CslibFrontier`'s canonical
`additiveUniformAccessScheme`: for `N = m + 1` clients, no coalition `C` of at most `m = N - 1`
clients is authorized, and its share view is uniform independent of `csk`. -/
theorem collectiveSecretKey_accessStructure_privacy (m : ℕ) [NeZero q]
    {C : Finset (Fin (m + 1))} (hC : C.card ≤ m) (csk : CiphertextRing n q) :
    ¬ (additiveAccessStructure m).authorized C ∧
    (additiveUniformAccessScheme m (CiphertextRing n q)).viewDist
        (PMF.uniformOfFintype (Fin m → CiphertextRing n q)) C csk =
      PMF.uniformOfFintype (C → CiphertextRing n q) := by
  have hne : C ≠ Finset.univ := by
    intro huniv
    have hcard : C.card = m + 1 := by simp [huniv]
    omega
  have hunauth : ¬ (additiveAccessStructure m).authorized C := by
    rw [additiveAccessStructure_authorized_iff]
    exact hne
  exact ⟨hunauth, additiveUniform_viewDist_eq m (CiphertextRing n q) hunauth csk⟩

/-- **Direct independent-key secrecy of `csk`**: when `N ≥ 1` clients independently draw secret
keys `sk_i` uniformly from `CiphertextRing n q`, for any coalition `C` of at most `N - 1` clients,
the joint distribution of `(colluding keys {sk_i}_{i ∈ C}, csk = ∑ i, sk_i)` equals the product of
independent uniform distributions — so `csk` is statistically independent of every `(N - 1)`-client
coalition (`main.tex:321`). -/
theorem collectiveSecretKey_indep_of_coalition {N : ℕ} [NeZero q] (hN : 0 < N)
    (C : Finset (Fin N)) (hC : C.card ≤ N - 1) :
    (PMF.uniformOfFintype (Fin N → CiphertextRing n q)).map
        (fun sks => (fun i : C => sks i.1, collectiveSecretKey sks)) =
      PMF.uniformOfFintype ((C → CiphertextRing n q) × CiphertextRing n q) := by
  have hlt : C.card < (Finset.univ : Finset (Fin N)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨h, -, hhC⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let e : (Fin N → CiphertextRing n q) ≃ (Fin N → CiphertextRing n q) :=
    { toFun := fun sks => Function.update sks h (∑ i : Fin N, sks i)
      invFun := fun sks => Function.update sks h (sks h - ∑ i ∈ Finset.univ.erase h, sks i)
      left_inv := fun sks => by
        funext j
        by_cases hj : j = h
        · subst hj
          simp only [Function.update_self]
          have hsum : ∑ i ∈ Finset.univ.erase j,
              Function.update sks j (∑ k : Fin N, sks k) i =
              ∑ i ∈ Finset.univ.erase j, sks i :=
            Finset.sum_congr rfl fun i hi =>
              Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
          rw [hsum, ← Finset.add_sum_erase Finset.univ sks (Finset.mem_univ j)]
          abel
        · simp [Function.update_of_ne hj]
      right_inv := fun sks => by
        funext j
        by_cases hj : j = h
        · subst hj
          simp only [Function.update_self]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
          have hsum : ∑ i ∈ Finset.univ.erase j,
              Function.update sks j (sks j - ∑ k ∈ Finset.univ.erase j, sks k) i =
              ∑ i ∈ Finset.univ.erase j, sks i :=
            Finset.sum_congr rfl fun i hi =>
              Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
          rw [hsum]
          abel
        · simp [Function.update_of_ne hj] }
  let proj : (Fin N → CiphertextRing n q) → (C → CiphertextRing n q) × CiphertextRing n q :=
    fun sks => (fun i : C => sks i.1, sks h)
  have hcomp : (fun sks => (fun i : C => sks i.1, collectiveSecretKey sks)) = proj ∘ e := by
    funext sks
    refine Prod.ext ?_ ?_
    · funext ⟨i, hi⟩
      have hne : i ≠ h := fun heq => hhC (heq ▸ hi)
      simp [proj, e, Function.update_of_ne hne]
    · simp only [proj, e, Function.comp_apply, Equiv.coe_fn_mk, Function.update_self]
      rfl
  rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv e]
  -- Now split `Fin N → R` into `(C → R) × (R × ({i ∉ C, i ≠ h} → R))` via an equivalence.
  let Rest := { i : Fin N // i ∉ C ∧ i ≠ h }
  let splitEquiv : (Fin N → CiphertextRing n q) ≃
      ((C → CiphertextRing n q) × CiphertextRing n q) × (Rest → CiphertextRing n q) :=
    { toFun := fun f => ((fun i : C => f i.1, f h), fun i : Rest => f i.1)
      invFun := fun p i =>
        if hiC : i ∈ C then p.1.1 ⟨i, hiC⟩
        else if hih : i = h then p.1.2
        else p.2 ⟨i, hiC, hih⟩
      left_inv := fun f => by
        funext i
        by_cases hiC : i ∈ C
        · simp [hiC]
        · by_cases hih : i = h
          · subst hih; simp [hiC]
          · simp [hiC, hih]
      right_inv := fun ⟨⟨g, x⟩, r⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · funext ⟨i, hi⟩; simp [hi]
        · simp [hhC]
        · funext ⟨i, hiC, hih⟩; simp [hiC, hih] }
  have hproj : proj = Prod.fst ∘ splitEquiv := rfl
  rw [hproj, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv splitEquiv,
    ← Cslib.Probability.PMF.uniformOfFintype_prod]
  simp [pmf_norm]

end SetupPhase

/-! ### Homomorphism Properties (`Section II-A`, `main.tex:190`) -/

section Homomorphism

variable {n q : ℕ}

/-- **Additive homomorphism (`MPHE.Eval(Add)`)**: `decPhase` is additive on ciphertexts. -/
theorem decPhase_evalAdd (sk : CiphertextRing n q) (ct1 ct2 : Ciphertext n q) :
    decPhase sk (evalAdd ct1 ct2) = decPhase sk ct1 + decPhase sk ct2 := by
  rcases ct1 with ⟨c11, c10⟩
  rcases ct2 with ⟨c21, c20⟩
  change decPhase sk ⟨c11 + c21, c10 + c20⟩ = decPhase sk ⟨c11, c10⟩ + decPhase sk ⟨c21, c20⟩
  simp only [decPhase_mk]
  ring

/-- **Finite-sum additive homomorphism**: `decPhase` commutes with finite sums of ciphertexts. -/
theorem decPhase_evalSum {ι : Type*} (s : Finset ι) (sk : CiphertextRing n q)
    (cts : ι → Ciphertext n q) :
    decPhase sk (evalSum s cts) = ∑ i ∈ s, decPhase sk (cts i) := by
  have h1 : evalSum s cts = ⟨∑ i ∈ s, (cts i).c1, ∑ i ∈ s, (cts i).c0⟩ := by
    refine Ciphertext.ext (evalSum_c1 s cts) (evalSum_c0 s cts)
  rw [h1, decPhase_mk, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases cts i with ⟨c1, c0⟩
  exact (decPhase_mk sk c1 c0).symm

/-- **Plaintext-ciphertext multiplicative homomorphism**: multiplying a ciphertext by a plaintext
polynomial `pt` scales its decryption phase by `pt`. -/
theorem decPhase_evalPlainMul (sk pt : CiphertextRing n q) (ct : Ciphertext n q) :
    decPhase sk (evalPlainMul pt ct) = pt * decPhase sk ct := by
  rcases ct with ⟨c1, c0⟩
  have h : evalPlainMul pt ⟨c1, c0⟩ = ⟨pt * c1, pt * c0⟩ := rfl
  rw [h, decPhase_mk, decPhase_mk]
  ring

/-- **Ciphertext-ciphertext multiplicative homomorphism (`MPHE.Eval(Mul)`)**: when the
relinearization key `rlk` satisfies `decPhase sk rlk = sk * sk + e_rlk`, `evalMul rlk ct1 ct2`
decrypts to the product of the decryption phases plus the relinearization error term
`ct1.c1 * ct2.c1 * e_rlk`. -/
theorem decPhase_evalMul (sk : CiphertextRing n q) (rlk ct1 ct2 : Ciphertext n q)
    (eRlk : CiphertextRing n q) (hrlk : decPhase sk rlk = sk * sk + eRlk) :
    decPhase sk (evalMul rlk ct1 ct2) =
      decPhase sk ct1 * decPhase sk ct2 + ct1.c1 * ct2.c1 * eRlk := by
  rcases rlk with ⟨rc1, rc0⟩
  rcases ct1 with ⟨c11, c10⟩
  rcases ct2 with ⟨c21, c20⟩
  rw [decPhase_mk] at hrlk
  have hmul : evalMul ⟨rc1, rc0⟩ ⟨c11, c10⟩ ⟨c21, c20⟩ =
      ⟨c11 * c20 + c10 * c21 + c11 * c21 * rc1, c10 * c20 + c11 * c21 * rc0⟩ := rfl
  rw [hmul, decPhase_mk, decPhase_mk, decPhase_mk]
  linear_combination c11 * c21 * hrlk

/-- **Gadget-decomposed ciphertext-ciphertext multiplicative homomorphism**: given a gadget
decomposition `∑ ℓ, digits ℓ * gadget ℓ = ct1.c1 * ct2.c1` and relinearization keys `rlk ℓ`
satisfying `decPhase sk (rlk ℓ) = gadget ℓ * (sk * sk) + eRlk ℓ`, `evalMulDecomposed` decrypts to
the product of the decryption phases plus `∑ ℓ, digits ℓ * eRlk ℓ`. -/
theorem decPhase_evalMulDecomposed {d : ℕ} (sk : CiphertextRing n q)
    (rlk : Fin d → Ciphertext n q) (digits gadget eRlk : Fin d → CiphertextRing n q)
    (ct1 ct2 : Ciphertext n q)
    (hdecomp : ∑ ℓ : Fin d, digits ℓ * gadget ℓ = ct1.c1 * ct2.c1)
    (hrlk : ∀ ℓ : Fin d, decPhase sk (rlk ℓ) = gadget ℓ * (sk * sk) + eRlk ℓ) :
    decPhase sk (evalMulDecomposed rlk digits ct1 ct2) =
      decPhase sk ct1 * decPhase sk ct2 + ∑ ℓ : Fin d, digits ℓ * eRlk ℓ := by
  have hsum : ∑ ℓ : Fin d, digits ℓ * ((rlk ℓ).c0 - (rlk ℓ).c1 * sk) =
      ct1.c1 * ct2.c1 * (sk * sk) + ∑ ℓ : Fin d, digits ℓ * eRlk ℓ := by
    calc ∑ ℓ : Fin d, digits ℓ * ((rlk ℓ).c0 - (rlk ℓ).c1 * sk)
        = ∑ ℓ : Fin d, digits ℓ * (gadget ℓ * (sk * sk) + eRlk ℓ) :=
          Finset.sum_congr rfl fun ℓ _ => by
            have hℓ : (rlk ℓ).c0 - (rlk ℓ).c1 * sk = decPhase sk (rlk ℓ) := by
              rcases rlk ℓ with ⟨r1, r0⟩; exact (decPhase_mk sk r1 r0).symm
            rw [hℓ, hrlk ℓ]
      _ = (∑ ℓ : Fin d, digits ℓ * gadget ℓ) * (sk * sk) + ∑ ℓ : Fin d, digits ℓ * eRlk ℓ := by
          simp_rw [mul_add, ← mul_assoc, Finset.sum_add_distrib, Finset.sum_mul]
      _ = ct1.c1 * ct2.c1 * (sk * sk) + ∑ ℓ : Fin d, digits ℓ * eRlk ℓ := by rw [hdecomp]
  rcases ct1 with ⟨c11, c10⟩
  rcases ct2 with ⟨c21, c20⟩
  have hdecEq : evalMulDecomposed rlk digits ⟨c11, c10⟩ ⟨c21, c20⟩ =
      ⟨c11 * c20 + c10 * c21 + ∑ ℓ : Fin d, digits ℓ * (rlk ℓ).c1,
       c10 * c20 + ∑ ℓ : Fin d, digits ℓ * (rlk ℓ).c0⟩ := rfl
  rw [hdecEq, decPhase_mk, decPhase_mk, decPhase_mk]
  have hlin : (c10 * c20 + ∑ ℓ : Fin d, digits ℓ * (rlk ℓ).c0) -
      (c11 * c20 + c10 * c21 + ∑ ℓ : Fin d, digits ℓ * (rlk ℓ).c1) * sk =
      (c10 * c20 - (c11 * c20 + c10 * c21) * sk) +
        ∑ ℓ : Fin d, digits ℓ * ((rlk ℓ).c0 - (rlk ℓ).c1 * sk) := by
    have hmul : (∑ ℓ : Fin d, digits ℓ * (rlk ℓ).c1) * sk =
        ∑ ℓ : Fin d, digits ℓ * ((rlk ℓ).c1 * sk) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun ℓ _ => mul_assoc _ _ _
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [add_mul, hmul]
    ring
  rw [hlin, hsum]
  ring

/-- **Homomorphic rotation (`MPHE.Eval(Rot)`)**: for any ring endomorphism `σ` of
`CiphertextRing n q` (such as `galoisAut hn g hg` for odd `g`) and rotation key `rtk` satisfying
`decPhase sk rtk = σ sk + eRtk`, `evalRot σ rtk ct` decrypts to `σ (decPhase sk ct) - σ ct.c1 *
eRtk`. -/
theorem decPhase_evalRot (σ : CiphertextRing n q →+* CiphertextRing n q)
    (sk : CiphertextRing n q) (rtk ct : Ciphertext n q) (eRtk : CiphertextRing n q)
    (hrtk : decPhase sk rtk = σ sk + eRtk) :
    decPhase sk (evalRot σ rtk ct) = σ (decPhase sk ct) - σ ct.c1 * eRtk := by
  rcases rtk with ⟨r1, r0⟩
  rcases ct with ⟨c1, c0⟩
  rw [decPhase_mk] at hrtk
  have hrot : evalRot σ ⟨r1, r0⟩ ⟨c1, c0⟩ = ⟨-(σ c1 * r1), σ c0 - σ c1 * r0⟩ := rfl
  rw [hrot, decPhase_mk, decPhase_mk, map_sub, map_mul]
  linear_combination -(σ c1 * hrtk)

/-- Specialization of `decPhase_evalRot` to the Galois automorphism `X ↦ X^g` (`galoisAut`) on
`CiphertextRing n q` for any odd `g` and `n ≠ 0`. -/
theorem decPhase_evalRot_galoisAut [Nontrivial (ZMod q)] (hn : n ≠ 0) (g : ℕ) (hg : Odd g)
    (sk : CiphertextRing n q) (rtk ct : Ciphertext n q) (eRtk : CiphertextRing n q)
    (hrtk : decPhase sk rtk = galoisAut hn g hg sk + eRtk) :
    decPhase sk (evalRot (galoisAut hn g hg).toRingHom rtk ct) =
      galoisAut hn g hg (decPhase sk ct) - galoisAut hn g hg ct.c1 * eRtk :=
  decPhase_evalRot (galoisAut hn g hg).toRingHom sk rtk ct eRtk hrtk

/-- **Homomorphic plaintext-weight linear combination**: evaluating a weighted sum of ciphertexts
with plaintext weights `w` computes the exact weighted sum of their decryption phases. -/
theorem decPhase_evalLinearComb {d : ℕ} (sk : CiphertextRing n q)
    (w : Fin d → CiphertextRing n q) (cts : Fin d → Ciphertext n q) :
    decPhase sk (evalSum Finset.univ fun j => evalPlainMul (w j) (cts j)) =
      ∑ j : Fin d, w j * decPhase sk (cts j) := by
  rw [decPhase_evalSum]
  refine Finset.sum_congr rfl fun j _ => decPhase_evalPlainMul sk (w j) (cts j)

end Homomorphism

/-! ### Secure Aggregation (`Section II-B`) and Distributed Decryption (`Section IV-B-2, IV-C`) -/

section DistributedDecryption

variable {n q : ℕ}

/-- **Secure aggregation homomorphism (`Section II-B`, `main.tex:192-199`)**: when `N` clients
encrypt inputs `g_i` under the collective public key `cpk`, summing their ciphertexts produces a
ciphertext whose decryption phase under `csk = ∑ i, sk_i` is `∑ i, g_i` plus the aggregated
noise. -/
theorem decPhase_secureAggregation {N : ℕ} (a : CiphertextRing n q)
    (sks errs r e1 e2 g : Fin N → CiphertextRing n q) :
    decPhase (collectiveSecretKey sks)
        (evalSum Finset.univ fun i =>
          encrypt (dKeyGen a (fun j => keyGenShare a (sks j) (errs j)))
            (r i) (e1 i) (e2 i) (g i)) =
      (∑ i : Fin N, g i) +
        ∑ i : Fin N, ((∑ j : Fin N, errs j) * r i - e1 i * collectiveSecretKey sks + e2 i) := by
  rw [decPhase_evalSum]
  calc ∑ i : Fin N, decPhase (collectiveSecretKey sks)
          (encrypt (dKeyGen a (fun j => keyGenShare a (sks j) (errs j)))
            (r i) (e1 i) (e2 i) (g i))
      = ∑ i : Fin N, (g i + ((∑ j : Fin N, errs j) * r i -
          e1 i * collectiveSecretKey sks + e2 i)) :=
        Finset.sum_congr rfl fun i _ =>
          decPhase_encrypt_dKeyGen a sks errs (r i) (e1 i) (e2 i) (g i)
    _ = (∑ i : Fin N, g i) +
          ∑ i : Fin N, ((∑ j : Fin N, errs j) * r i - e1 i * collectiveSecretKey sks + e2 i) :=
        Finset.sum_add_distrib

/-- **Direct partial decryption (`MPHE.Reconstruct` + `MPHE.Dec`, `main.tex:184-185, 198`)**:
aggregating client partial decryptions `pd_i = ct.c1 * sk_i + e_dec_i` recovers
`decPhase csk ct - ∑ i, e_dec_i`. -/
theorem distributedDecPhase_reconstruct {N : ℕ} (ct : Ciphertext n q)
    (sks eDec : Fin N → CiphertextRing n q) :
    distributedDecPhase ct (fun i => reconstructShare ct (sks i) (eDec i)) =
      decPhase (collectiveSecretKey sks) ct - ∑ i : Fin N, eDec i := by
  rw [distributedDecPhase_of_sum_eq ct (sum_reconstructShare ct sks eDec)]
  rcases ct with ⟨c1, c0⟩
  rw [decPhase_mk]
  ring

/-- **End-to-end Secure Aggregation (`Section II-B`, `main.tex:192-199`)**: composing setup
(`dKeyGen`), client encryption, server aggregation (`evalSum`), and distributed decryption
(`reconstructShare` + `distributedDecPhase`) recovers `∑ i, g_i` plus the explicit encryption and
partial-decryption noise. -/
theorem secureAggregation_endToEnd {N : ℕ} (a : CiphertextRing n q)
    (sks errs r e1 e2 g eDec : Fin N → CiphertextRing n q) :
    let cpk := dKeyGen a (fun j => keyGenShare a (sks j) (errs j))
    let ctAgg := evalSum Finset.univ fun i => encrypt cpk (r i) (e1 i) (e2 i) (g i)
    distributedDecPhase ctAgg (fun i => reconstructShare ctAgg (sks i) (eDec i)) =
      (∑ i : Fin N, g i) +
        (∑ i : Fin N, ((∑ j : Fin N, errs j) * r i - e1 i * collectiveSecretKey sks + e2 i)) -
        ∑ i : Fin N, eDec i := by
  intro cpk ctAgg
  rw [distributedDecPhase_reconstruct, decPhase_secureAggregation]

/-- **Eavesdropper plaintext recovery on unswitched partial decryptions (`Section IV-C`,
`main.tex:462-465`)**: because `distributedDecPhase` takes only the publicly transmitted ciphertext
`ct` and partial decryptions `{pd_i}` (with zero secret keys), any eavesdropper observing the
client-to-coordinator channel directly recovers `decPhase csk ct - ∑ i, eDec i` (and exact `m`
whenever the total noise is below threshold). -/
theorem reconstruct_eavesdropper_recovers {N : ℕ} (ct : Ciphertext n q)
    (sks eDec : Fin N → CiphertextRing n q) (m err : CiphertextRing n q)
    (hct : decPhase (collectiveSecretKey sks) ct = m + err) :
    distributedDecPhase ct (fun i => reconstructShare ct (sks i) (eDec i)) =
      m + (err - ∑ i : Fin N, eDec i) := by
  rw [distributedDecPhase_reconstruct, hct]
  ring

/-- **Exact encryption identity for collective Public-Key Switching (`main.tex:182-183, 418`)**:
for `N ≥ 1` clients, aggregating the shares `h_i = pubKeySwitchShare ct (sks i) tpk ... i`
produces the exact RLWE ciphertext under target public key `tpk` encrypting
`decPhase (collectiveSecretKey sks) ct` with fresh aggregated randomness `∑ i, r' i` and fresh
errors `(∑ i, e1' i, ∑ i, e2' i)`. -/
theorem pubKeySwitchAgg_eq_encrypt {N : ℕ} (hN : 0 < N) (ct : Ciphertext n q)
    (sks r' e1' e2' : Fin N → CiphertextRing n q) (tpk : PublicKey n q) :
    pubKeySwitchAgg (fun i => pubKeySwitchShare ct (sks i) tpk (r' i) (e1' i) (e2' i) i) =
      encrypt tpk (∑ i : Fin N, r' i) (∑ i : Fin N, e1' i) (∑ i : Fin N, e2' i)
        (decPhase (collectiveSecretKey sks) ct) := by
  have hzero : ∑ i : Fin N, (if i.val = 0 then ct.c0 else 0) = ct.c0 := by
    rw [Finset.sum_eq_single (⟨0, hN⟩ : Fin N)]
    · simp
    · intro i _ hi
      have hne : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  refine Ciphertext.ext ?_ ?_
  · simp only [pubKeySwitchAgg_c1, pubKeySwitchShare_c1, encrypt_c1,
      Finset.sum_add_distrib, Finset.mul_sum]
  · simp only [pubKeySwitchAgg_c0, pubKeySwitchShare_c0, encrypt_c0,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, hzero]
    rw [← mul_collectiveSecretKey ct.c1 sks, ← Finset.mul_sum]
    rcases ct with ⟨c1, c0⟩
    rw [decPhase_mk]
    ring

/-- **Correctness of `MPHE.PubKeySwitch` + `MPHE.Agg-Dec` (`main.tex:182-183, 418, 458-460`)**:
for `N ≥ 1` clients and target key pair `tpk = rlwePublicKey aT tsk eT`, the coordinator decrypts
the aggregated switched shares with `tsk` to recover `decPhase csk ct` plus the switching noise
`eT * (∑ i, r' i) - (∑ i, e1' i) * tsk + ∑ i, e2' i`. -/
theorem aggDecPhase_pubKeySwitch {N : ℕ} (hN : 0 < N) (ct : Ciphertext n q)
    (sks r' e1' e2' : Fin N → CiphertextRing n q)
    (aT tsk eT : CiphertextRing n q) :
    aggDecPhase tsk
        (fun i =>
          pubKeySwitchShare ct (sks i) (rlwePublicKey aT tsk eT) (r' i) (e1' i) (e2' i) i) =
      decPhase (collectiveSecretKey sks) ct +
        (eT * (∑ i : Fin N, r' i) - (∑ i : Fin N, e1' i) * tsk + ∑ i : Fin N, e2' i) := by
  rw [aggDecPhase_of_agg_eq tsk (pubKeySwitchAgg_eq_encrypt hN ct sks r' e1' e2'
    (rlwePublicKey aT tsk eT)), decPhase_encrypt_rlwePublicKey]

/-- **Exact coordinator bit-decryption after `MPHE.PubKeySwitch` + `MPHE.Agg-Dec`**: if `ct`
encrypts `encodeBits m` under `csk` with centered error bound `B_orig`, target secret/error and
switching randomness/errors satisfy centered bounds `B_t`, `B_r'`, `B_e'`, and
`4 * (B_orig + N * n * B_e' * B_r' + N * n * B_e' * B_t + N * B_e') + 2 < q`, then the
coordinator recovers `m` identically. -/
theorem aggDecBits_pubKeySwitch_of_bounds {N B_orig B_t B_r' B_e' : ℕ} (hN : 0 < N)
    (hq : 4 * (B_orig + N * n * B_e' * B_r' + N * n * B_e' * B_t + N * B_e') + 2 < q)
    (ct : Ciphertext n q) (sks : Fin N → CiphertextRing n q)
    {r' e1' e2' : Fin N → CiphertextRing n q} {aT tsk eT origErr : CiphertextRing n q}
    {m : Fin n → Bool}
    (hct : decPhase (collectiveSecretKey sks) ct = encodeBits m + origErr)
    (horig : SIS.inInfNormBound B_orig origErr.coeffs)
    (htsk : SIS.inInfNormBound B_t tsk.coeffs)
    (heT : SIS.inInfNormBound B_e' eT.coeffs)
    (hr' : ∀ i, SIS.inInfNormBound B_r' (r' i).coeffs)
    (he1' : ∀ i, SIS.inInfNormBound B_e' (e1' i).coeffs)
    (he2' : ∀ i, SIS.inInfNormBound B_e' (e2' i).coeffs) :
    aggDecBits tsk
      (fun i =>
        pubKeySwitchShare ct (sks i) (rlwePublicKey aT tsk eT) (r' i) (e1' i) (e2' i) i) =
      m := by
  obtain ⟨zR, hzRB, hzREq⟩ := exists_intLift_sum_le hr'
  obtain ⟨zE1, hzE1B, hzE1Eq⟩ := exists_intLift_sum_le he1'
  obtain ⟨zE2, hzE2B, hzE2Eq⟩ := exists_intLift_sum_le he2'
  have heTEq : eT.coeffs = fun i => (SIS.liftCentered eT.coeffs i : ZMod q) := by
    funext i; simp [SIS.liftCentered, ZMod.coe_valMinAbs]
  have htskEq : tsk.coeffs = fun i => (SIS.liftCentered tsk.coeffs i : ZMod q) := by
    funext i; simp [SIS.liftCentered, ZMod.coe_valMinAbs]
  have horigEq : origErr.coeffs = fun i => (SIS.liftCentered origErr.coeffs i : ZMod q) := by
    funext i; simp [SIS.liftCentered, ZMod.coe_valMinAbs]
  obtain ⟨z1, hz1B, hz1Eq⟩ := exists_intLift_mul_le heT hzRB heTEq hzREq
  obtain ⟨z2, hz2B, hz2Eq⟩ := exists_intLift_mul_le hzE1B htsk hzE1Eq htskEq
  let totalErr : Fin n → ℤ :=
    fun i => SIS.liftCentered origErr.coeffs i + z1 i - z2 i + zE2 i
  have hbound : ∀ i,
      |totalErr i| ≤ (B_orig + N * n * B_e' * B_r' + N * n * B_e' * B_t + N * B_e' : ℕ) := by
    intro i
    have h0 : |SIS.liftCentered origErr.coeffs i| ≤ (B_orig : ℤ) := horig i
    have h1 := hz1B i
    have h2 := hz2B i
    have h3 := hzE2B i
    have htri : |totalErr i| ≤
        |SIS.liftCentered origErr.coeffs i| + |z1 i| + |z2 i| + |zE2 i| := by
      dsimp only [totalErr]
      calc |SIS.liftCentered origErr.coeffs i + z1 i - z2 i + zE2 i|
          ≤ |SIS.liftCentered origErr.coeffs i + z1 i - z2 i| + |zE2 i| := abs_add_le _ _
        _ ≤ |SIS.liftCentered origErr.coeffs i + z1 i| + |z2 i| + |zE2 i| := by
            gcongr; exact abs_sub _ _
        _ ≤ |SIS.liftCentered origErr.coeffs i| + |z1 i| + |z2 i| + |zE2 i| := by
            gcongr; exact abs_add_le _ _
    push_cast at h1 h2 h3 ⊢
    linarith
  have hcoeffs : (aggDecPhase tsk
      (fun i =>
        pubKeySwitchShare ct (sks i) (rlwePublicKey aT tsk eT) (r' i) (e1' i) (e2' i) i)).coeffs =
      encodePolyMsg q m + fun i => (totalErr i : ZMod q) := by
    rw [aggDecPhase_pubKeySwitch hN, hct]
    funext i
    have h0i := congrFun horigEq i
    have h1i := congrFun hz1Eq i
    have h2i := congrFun hz2Eq i
    have h3i := congrFun hzE2Eq i
    simp only [coeffs_encodeBits, Negacyclic.coeffs_add, Negacyclic.coeffs_sub,
      Pi.add_apply, Pi.sub_apply, totalErr, Int.cast_add, Int.cast_sub]
    rw [← h0i, h1i, h2i, h3i]
    ring
  exact aggDecBits_of_phase_coeffs_eq hq hcoeffs hbound

end DistributedDecryption

end Papers.arxiv_2405_03775
