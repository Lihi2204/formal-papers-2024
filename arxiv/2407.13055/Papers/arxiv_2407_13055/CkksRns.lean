module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wonseok Choi, Jongmin Kim, Jung Ho Ahn,
   "Cheddar: A Swift Fully Homomorphic Encryption Library Designed for GPU Architectures",
   arXiv:2407.13055, https://arxiv.org/abs/2407.13055, DOI:
   https://doi.org/10.1145/3760250.3762223. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.SIS.Polynomial
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CKKS Ring Arithmetic, RNS Decomposition, and Basis Conversion

This module formalizes the algebraic foundations of RNS-CKKS from Section 2.1--2.3 of
Wonseok Choi, Jongmin Kim, and Jung Ho Ahn,
*Cheddar: A Swift Fully Homomorphic Encryption Library Designed for GPU Architectures*
(`arXiv:2407.13055`, `main.tex`).

## Main definitions

* `Papers.arxiv_2407_13055.CkksRing`: the cyclotomic quotient ring `ℤ_Q[X]/(X^N + 1)`
  realized via `Cslib.Negacyclic (ZMod Q) N` (Table 1, `main.tex:257, 316`).
* `Papers.arxiv_2407_13055.CkksCiphertext`: ciphertext pair `(b, a) ∈ R_Q^2` together with
  encryption (Eq. (1), `main.tex:263`), decryption, `HAdd`, `PAdd`, `PMult`, and tensor `HMult`
  (`main.tex:272-275`).
* `Papers.arxiv_2407_13055.zmodRnsEquiv` and `Papers.arxiv_2407_13055.rnsEquiv`:
  Chinese Remainder Theorem ring isomorphisms decomposing `ZMod (∏ j, q j)` and `CkksRing Q N`
  into `L` independent limbs (`main.tex:284-300`).
* `Papers.arxiv_2407_13055.bconvLift`, `Papers.arxiv_2407_13055.bconv`,
  `Papers.arxiv_2407_13055.bconvCenteredLift`, `Papers.arxiv_2407_13055.bconvCentered`:
  standard and centered RNS basis conversion (Eq. (2), `main.tex:361` and Section 4.2,
  `main.tex:665`).
* `Papers.arxiv_2407_13055.rescaledScale`: post-rescaling scale `Δ' = Δ^2 / (Q / Q')`
  (`main.tex:336`).

## Main results

* `Papers.arxiv_2407_13055.CkksCiphertext.decrypt_encrypt`, `decrypt_hadd`, `decrypt_padd`,
  `decrypt_pmult`, `decrypt_hmultTensor`, `decrypt_relinearized`: algebraic homomorphic
  correctness of Eq. (1) and basic CKKS operations.
* `Papers.arxiv_2407_13055.rnsEquiv`: limb-wise RNS polynomial ring isomorphism.
* `Papers.arxiv_2407_13055.bconvLift_modEq`, `bconvLift_lt_mul_prod`,
  `bconv_eq_cast_bconvLift`: exact CRT congruence, overflow bound `< L * Q`, and Eq. (2) identity.
* `Papers.arxiv_2407_13055.bconvCenteredLift_modEq`,
  `two_mul_abs_bconvCenteredLift_lt`: centered BConv congruence and half-width overflow bound.
* `Papers.arxiv_2407_13055.alg1_truncated_bconv_const_counterexample`: compiling counterexample
  to the printed `j = 0 .. α - 1` loop bound in Algorithm 1 (`main.tex:403`) when `α < L`.
-/

public section

namespace Papers.arxiv_2407_13055

open Cslib

/-! ### Cyclotomic ring `R_Q = Z_Q[X]/(X^N + 1)` and CKKS homomorphic operations -/

/-- The CKKS cyclotomic polynomial ring `R_Q = Z_Q[X]/(X^N + 1)` (`main.tex:257`, Table 1),
represented on degree-`< N` coefficient vectors via `Cslib.Negacyclic`. -/
abbrev CkksRing (Q N : ℕ) : Type :=
  Cslib.Negacyclic (ZMod Q) N

/-- Identification of `CkksRing Q N` with Mathlib's `AdjoinRoot (X^N + 1)` over `ZMod Q`
for `N ≠ 0` and nontrivial `ZMod Q` (recalling `Cslib.Crypto.negacyclicEquiv`). -/
noncomputable def ckksRingEquivAdjoinRoot {Q N : ℕ} [Nontrivial (ZMod Q)] (hN : N ≠ 0) :
    CkksRing Q N ≃ₐ[ZMod Q] AdjoinRoot ((Polynomial.X : Polynomial (ZMod Q)) ^ N + 1) :=
  Cslib.Crypto.negacyclicEquiv hN

/-- A CKKS ciphertext `(b, a) ∈ R_Q^2` (`main.tex:263`, Table 1). -/
@[ext]
structure CkksCiphertext (Q N : ℕ) where
  /-- First polynomial component `b = -a * s + m + e`. -/
  b : CkksRing Q N
  /-- Second polynomial component `a` (random mask). -/
  a : CkksRing Q N

namespace CkksCiphertext

/-- CKKS encryption `(-a * s + m + e, a)` (Eq. (1), `main.tex:263`). -/
def encrypt {Q N : ℕ} (a s m e : CkksRing Q N) : CkksCiphertext Q N :=
  ⟨-a * s + m + e, a⟩

/-- Linear CKKS decryption `b + a * s` in `R_Q`. -/
def decrypt {Q N : ℕ} (ct : CkksCiphertext Q N) (s : CkksRing Q N) : CkksRing Q N :=
  ct.b + ct.a * s

/-- Homomorphic ciphertext-ciphertext addition `HAdd` (`main.tex:272`). -/
def hadd {Q N : ℕ} (ct₁ ct₂ : CkksCiphertext Q N) : CkksCiphertext Q N :=
  ⟨ct₁.b + ct₂.b, ct₁.a + ct₂.a⟩

/-- Homomorphic ciphertext-plaintext addition `PAdd` (`main.tex:273`). -/
def padd {Q N : ℕ} (ct : CkksCiphertext Q N) (pt : CkksRing Q N) : CkksCiphertext Q N :=
  ⟨ct.b + pt, ct.a⟩

/-- Homomorphic ciphertext-plaintext multiplication `PMult` (`main.tex:275`). -/
def pmult {Q N : ℕ} (ct : CkksCiphertext Q N) (pt : CkksRing Q N) : CkksCiphertext Q N :=
  ⟨ct.b * pt, ct.a * pt⟩

/-- Tensor product `(d₀, d₁, d₂)` prior to relinearization in `HMult` (`main.tex:274`). -/
def hmultTensor {Q N : ℕ} (ct₁ ct₂ : CkksCiphertext Q N) :
    CkksRing Q N × CkksRing Q N × CkksRing Q N :=
  (ct₁.b * ct₂.b, ct₁.b * ct₂.a + ct₁.a * ct₂.b, ct₁.a * ct₂.a)

/-- Decryption of Eq. (1) recovers the encoded message plus error (`main.tex:263`). -/
@[simp]
theorem decrypt_encrypt {Q N : ℕ} (a s m e : CkksRing Q N) :
    (encrypt a s m e).decrypt s = m + e := by
  simp only [encrypt, decrypt]
  ring

/-- `HAdd` is homomorphic with respect to decryption (`main.tex:272`). -/
theorem decrypt_hadd {Q N : ℕ} (ct₁ ct₂ : CkksCiphertext Q N) (s : CkksRing Q N) :
    (hadd ct₁ ct₂).decrypt s = ct₁.decrypt s + ct₂.decrypt s := by
  simp only [hadd, decrypt]
  ring

/-- `PAdd` is homomorphic with respect to decryption (`main.tex:273`). -/
theorem decrypt_padd {Q N : ℕ} (ct : CkksCiphertext Q N) (pt s : CkksRing Q N) :
    (padd ct pt).decrypt s = ct.decrypt s + pt := by
  simp only [padd, decrypt]
  ring

/-- `PMult` is homomorphic with respect to decryption (`main.tex:275`). -/
theorem decrypt_pmult {Q N : ℕ} (ct : CkksCiphertext Q N) (pt s : CkksRing Q N) :
    (pmult ct pt).decrypt s = ct.decrypt s * pt := by
  simp only [pmult, decrypt]
  ring

/-- The un-relinearized `HMult` tensor evaluates under `(1, s, s^2)` to the exact product
of the decrypted plaintexts (`main.tex:274`). -/
theorem decrypt_hmultTensor {Q N : ℕ} (ct₁ ct₂ : CkksCiphertext Q N) (s : CkksRing Q N) :
    let d := hmultTensor ct₁ ct₂
    d.1 + d.2.1 * s + d.2.2 * s ^ 2 = ct₁.decrypt s * ct₂.decrypt s := by
  simp only [hmultTensor, decrypt]
  ring

/-- Relinearizing the degree-2 term `d₂ * s^2` using an evaluation key `(evk_b, evk_a)`
satisfying `evk_b + evk_a * s = s^2 + e_k` yields a degree-1 ciphertext decrypting to
`ct₁.decrypt s * ct₂.decrypt s + d₂ * e_k` (`main.tex:268, 274`). -/
theorem decrypt_relinearized {Q N : ℕ} (ct₁ ct₂ : CkksCiphertext Q N)
    (evk : CkksCiphertext Q N) (s e_k : CkksRing Q N)
    (hevk : evk.decrypt s = s ^ 2 + e_k) :
    let d := hmultTensor ct₁ ct₂
    let ct_out : CkksCiphertext Q N := ⟨d.1 + d.2.2 * evk.b, d.2.1 + d.2.2 * evk.a⟩
    ct_out.decrypt s = ct₁.decrypt s * ct₂.decrypt s + d.2.2 * e_k := by
  intro d ct_out
  have h1 : ct_out.decrypt s = d.1 + d.2.1 * s + d.2.2 * evk.decrypt s := by
    simp only [ct_out, decrypt]
    ring
  rw [h1, hevk]
  have h2 := decrypt_hmultTensor ct₁ ct₂ s
  dsimp only at h2
  calc
    d.1 + d.2.1 * s + d.2.2 * (s ^ 2 + e_k)
        = (d.1 + d.2.1 * s + d.2.2 * s ^ 2) + d.2.2 * e_k := by ring
    _ = ct₁.decrypt s * ct₂.decrypt s + d.2.2 * e_k := by rw [h2]

end CkksCiphertext

/-! ### Rescaling scale formula -/

/-- Exact post-rescaling scale `Δ' = Δ^2 / (Q / Q')` when transitioning from modulus `Q` to `Q'`
(`main.tex:336`). -/
noncomputable def rescaledScale (Δ Q Q' : ℝ) : ℝ :=
  Δ ^ 2 / (Q / Q')

/-- Rewriting the post-rescaling scale as `Δ^2 * Q' / Q` (`main.tex:336`). -/
theorem rescaledScale_eq_mul_div (Δ Q Q' : ℝ) :
    rescaledScale Δ Q Q' = Δ ^ 2 * Q' / Q := by
  simp only [rescaledScale, div_div_eq_mul_div]

/-- Exact scale preservation when the modulus ratio `Q / Q'` equals `Δ`. -/
theorem rescaledScale_eq_self {Δ Q Q' : ℝ} (hΔ : Δ ≠ 0) (hQ : Q / Q' = Δ) :
    rescaledScale Δ Q Q' = Δ := by
  simp only [rescaledScale, hQ, sq, mul_div_cancel_right₀ _ hΔ]

/-! ### Residue Number System (RNS) ring isomorphism -/

/-- Product of RNS moduli `Q = ∏ j, q j` (`main.tex:286`). -/
def rnsModulus {L : ℕ} (q : Fin L → ℕ) : ℕ :=
  ∏ j : Fin L, q j

/-- `rnsModulus q` is positive whenever every limb modulus `q j` is positive. -/
theorem rnsModulus_pos {L : ℕ} {q : Fin L → ℕ} (hpos : ∀ j, 0 < q j) :
    0 < rnsModulus q :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ ↦ (hpos j).ne')

/-- Each limb modulus divides the total RNS modulus `rnsModulus q`. -/
theorem dvd_rnsModulus {L : ℕ} (q : Fin L → ℕ) (j : Fin L) :
    q j ∣ rnsModulus q :=
  Finset.dvd_prod_of_mem q (Finset.mem_univ j)

/-- Pairwise coprimality of an RNS modulus tuple `q : Fin L → ℕ`. -/
def PairwiseCoprime {L : ℕ} (q : Fin L → ℕ) : Prop :=
  Pairwise fun i j ↦ Nat.Coprime (q i) (q j)

/-- Distinct primes are pairwise coprime. -/
theorem pairwiseCoprime_of_prime_injective {L : ℕ} {q : Fin L → ℕ}
    (hprime : ∀ j, Nat.Prime (q j)) (hinj : Function.Injective q) :
    PairwiseCoprime q := by
  intro i j hij
  exact (Nat.coprime_primes (hprime i) (hprime j)).2 fun h ↦ hij (hinj h)

/-- Auxiliary product `Q_j = ∏_{k ≠ j} q_k` (`Q / q_j` in `main.tex:361`). -/
def rnsHat {L : ℕ} (q : Fin L → ℕ) (j : Fin L) : ℕ :=
  ∏ k ∈ Finset.univ.erase j, q k

/-- `q j * rnsHat q j = rnsModulus q`. -/
theorem mul_rnsHat {L : ℕ} (q : Fin L → ℕ) (j : Fin L) :
    q j * rnsHat q j = rnsModulus q := by
  simpa only [rnsHat, rnsModulus] using
    Finset.mul_prod_erase Finset.univ q (Finset.mem_univ j)

/-- For nonzero moduli, `rnsHat q j` equals the exact quotient `rnsModulus q / q j`. -/
theorem rnsHat_eq_div {L : ℕ} {q : Fin L → ℕ} (j : Fin L) (hq : 0 < q j) :
    rnsHat q j = rnsModulus q / q j := by
  rw [← mul_rnsHat q j, Nat.mul_div_cancel_left _ hq]

/-- `rnsHat q j` is coprime to `q j` when `q` is pairwise coprime. -/
theorem coprime_rnsHat {L : ℕ} {q : Fin L → ℕ} (hcop : PairwiseCoprime q) (j : Fin L) :
    Nat.Coprime (rnsHat q j) (q j) := by
  rw [rnsHat]
  refine Nat.Coprime.prod_left fun k hk ↦ ?_
  exact hcop (Finset.ne_of_mem_erase hk)

/-- `q i` divides `rnsHat q j` whenever `i ≠ j`. -/
theorem dvd_rnsHat_of_ne {L : ℕ} (q : Fin L → ℕ) {i j : Fin L} (hij : i ≠ j) :
    q i ∣ rnsHat q j := by
  rw [rnsHat]
  exact Finset.dvd_prod_of_mem q (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)

/-- Canonical RNS reduction ring homomorphism `ZMod (∏ j, q j) →+* ∀ j, ZMod (q j)`. -/
def zmodRnsHom {L : ℕ} (q : Fin L → ℕ) :
    ZMod (rnsModulus q) →+* ∀ j : Fin L, ZMod (q j) :=
  RingHom.pi fun j ↦ ZMod.castHom (dvd_rnsModulus q j) (ZMod (q j))

/-- Coordinate evaluation of `zmodRnsHom`. -/
@[simp]
theorem zmodRnsHom_apply {L : ℕ} (q : Fin L → ℕ) (x : ZMod (rnsModulus q)) (j : Fin L) :
    zmodRnsHom q x j = ZMod.castHom (dvd_rnsModulus q j) (ZMod (q j)) x := by
  rfl

/-- Applying `zmodRnsHom` to a natural cast reduces modulo each limb `q j`. -/
theorem zmodRnsHom_natCast {L : ℕ} (q : Fin L → ℕ) (n : ℕ) (j : Fin L) :
    zmodRnsHom q (n : ZMod (rnsModulus q)) j = (n : ZMod (q j)) := by
  simp only [zmodRnsHom_apply, map_natCast]

/-- Applying `zmodRnsHom` to an integer cast reduces modulo each limb `q j`. -/
theorem zmodRnsHom_intCast {L : ℕ} (q : Fin L → ℕ) (n : ℤ) (j : Fin L) :
    zmodRnsHom q (n : ZMod (rnsModulus q)) j = (n : ZMod (q j)) := by
  simp only [zmodRnsHom_apply, map_intCast]

private theorem zmod_intCast_surjective (n : ℕ) : Function.Surjective (Int.cast : ℤ → ZMod n) := by
  cases n with
  | zero => exact fun x ↦ ⟨x, rfl⟩
  | succ m => exact fun x ↦ ⟨(x.val : ℤ), by simp⟩

private theorem zmodRnsHom_bijective :
    ∀ {L : ℕ} (q : Fin L → ℕ), PairwiseCoprime q → Function.Bijective (zmodRnsHom q)
  | 0, q, _ => by
    have : Subsingleton (ZMod (rnsModulus q)) := by
      have h1 : rnsModulus q = 1 := by simp [rnsModulus]
      rw [h1]
      infer_instance
    refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, funext fun j ↦ Fin.elim0 j⟩⟩
  | L + 1, q, hcop => by
    let qTail : Fin L → ℕ := fun k ↦ q k.succ
    have hcopTail : PairwiseCoprime qTail := fun i j hij ↦
      hcop ((Fin.succ_injective L).ne hij)
    have hcopHead : Nat.Coprime (q 0) (rnsModulus qTail) := by
      rw [rnsModulus]
      exact Nat.Coprime.prod_right fun k _ ↦ hcop (Fin.succ_ne_zero k).symm
    have hprod : rnsModulus q = q 0 * rnsModulus qTail := by
      simpa only [rnsModulus, qTail] using Fin.prod_univ_succ q
    have htailBij := zmodRnsHom_bijective qTail hcopTail
    let hcast : ZMod (rnsModulus q) ≃+* ZMod (q 0 * rnsModulus qTail) :=
      ZMod.ringEquivCongr hprod
    let eCRT : ZMod (q 0 * rnsModulus qTail) ≃+* ZMod (q 0) × ZMod (rnsModulus qTail) :=
      ZMod.chineseRemainder hcopHead
    let eTail : ZMod (rnsModulus qTail) ≃+* ∀ k : Fin L, ZMod (qTail k) :=
      RingEquiv.ofBijective (zmodRnsHom qTail) htailBij
    let eCons : ZMod (q 0) × (∀ k : Fin L, ZMod (qTail k)) ≃ ∀ j : Fin (L + 1), ZMod (q j) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, fun k ↦ f k.succ)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun f ↦ by
          funext j
          refine Fin.cases rfl (fun _ ↦ rfl) j }
    have hcomp :
        (zmodRnsHom q : ZMod (rnsModulus q) → ∀ j, ZMod (q j)) =
          eCons ∘ (Prod.map id eTail) ∘ eCRT ∘ hcast := by
      funext x
      obtain ⟨n, rfl⟩ := zmod_intCast_surjective (rnsModulus q) x
      funext j
      refine Fin.cases ?_ ?_ j
      · simp [eCons, eTail, eCRT, hcast]
      · intro k
        simp [eCons, eTail, eCRT, hcast, qTail]
    rw [hcomp]
    exact eCons.bijective.comp
      ((Function.bijective_id.prodMap eTail.bijective).comp
        (eCRT.bijective.comp hcast.bijective))

/-- Chinese Remainder Theorem ring isomorphism `ZMod (∏ j, q j) ≃+* ∀ j, ZMod (q j)`
for pairwise coprime RNS moduli `q` (`main.tex:284-298`). -/
noncomputable def zmodRnsEquiv {L : ℕ} {q : Fin L → ℕ} (hcop : PairwiseCoprime q) :
    ZMod (rnsModulus q) ≃+* ∀ j : Fin L, ZMod (q j) :=
  RingEquiv.ofBijective (zmodRnsHom q) (zmodRnsHom_bijective q hcop)

/-- Coordinate evaluation of `zmodRnsEquiv` agrees with `zmodRnsHom`. -/
@[simp]
theorem zmodRnsEquiv_apply {L : ℕ} {q : Fin L → ℕ} (hcop : PairwiseCoprime q)
    (x : ZMod (rnsModulus q)) (j : Fin L) :
    zmodRnsEquiv hcop x j = zmodRnsHom q x j := by
  rfl

/-- Coefficient-wise ring map induced on `Negacyclic R N` by a ring homomorphism `f : R →+* S`. -/
def mapNegacyclic {N : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    Negacyclic R N →+* Negacyclic S N where
  toFun p := Negacyclic.ofCoeffs (f ∘ p.coeffs)
  map_one' := by
    apply Negacyclic.ext
    funext i
    simp only [Function.comp_apply, Negacyclic.coeffs_one]
    split_ifs <;> simp
  map_mul' a b := by
    apply Negacyclic.ext
    funext i
    simp only [Negacyclic.coeffs_mul]
    exact congrFun (Cslib.map_negacyclicMul f a.coeffs b.coeffs) i
  map_zero' := by
    apply Negacyclic.ext
    funext i
    simp only [Function.comp_apply, Negacyclic.coeffs_zero, Pi.zero_apply, map_zero]
  map_add' a b := by
    apply Negacyclic.ext
    funext i
    simp only [Function.comp_apply, Negacyclic.coeffs_add, Pi.add_apply, map_add]

/-- Coefficient evaluation of `mapNegacyclic`. -/
@[simp]
theorem coeffs_mapNegacyclic {N : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : Negacyclic R N) (i : Fin N) :
    (mapNegacyclic f p).coeffs i = f (p.coeffs i) := by
  rfl

/-- Canonical RNS decomposition ring homomorphism on cyclotomic polynomials
`R_Q →+* ∀ j, R_{q_j}` (`main.tex:287-297`). -/
def rnsHom {L N : ℕ} (q : Fin L → ℕ) :
    CkksRing (rnsModulus q) N →+* ∀ j : Fin L, CkksRing (q j) N :=
  RingHom.pi fun j ↦
    mapNegacyclic (ZMod.castHom (dvd_rnsModulus q j) (ZMod (q j)))

/-- Coefficient evaluation of `rnsHom`. -/
@[simp]
theorem coeffs_rnsHom {L N : ℕ} (q : Fin L → ℕ) (a : CkksRing (rnsModulus q) N)
    (j : Fin L) (i : Fin N) :
    (rnsHom q a j).coeffs i = zmodRnsHom q (a.coeffs i) j := by
  rfl

/-- RNS ring isomorphism `R_Q ≃+* ∀ j, R_{q_j}` for pairwise coprime moduli `q`
(`main.tex:287-297`), proving that polynomial addition and multiplication proceed limb-wise. -/
noncomputable def rnsEquiv {L N : ℕ} {q : Fin L → ℕ} (hcop : PairwiseCoprime q) :
    CkksRing (rnsModulus q) N ≃+* ∀ j : Fin L, CkksRing (q j) N :=
  RingEquiv.ofBijective (rnsHom q) <| by
    let e := zmodRnsEquiv hcop
    refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
    · apply Negacyclic.ext
      funext i
      apply e.injective
      funext j
      have h := congrFun (congrArg Negacyclic.coeffs (congrFun hab j)) i
      simpa only [coeffs_rnsHom, e, zmodRnsEquiv, RingEquiv.ofBijective_apply] using h
    · refine ⟨Negacyclic.ofCoeffs (fun i ↦ e.symm (fun j ↦ (y j).coeffs i)), ?_⟩
      funext j
      apply Negacyclic.ext
      funext i
      have h := congrFun (e.apply_symm_apply (fun k ↦ (y k).coeffs i)) j
      simpa only [coeffs_rnsHom, Negacyclic.coeffs_ofCoeffs, e, zmodRnsEquiv,
        RingEquiv.ofBijective_apply] using h

/-! ### Basis Conversion (BConv) — Eq. (2) and centered signed BConv -/

/-- Standard (unsigned) integer CRT lift used in BConv (Eq. (2), `main.tex:361`):
`∑ j, ((a j * (Q/q_j)⁻¹ : ZMod (q j)).val : ℤ) * (Q/q_j)`. -/
def bconvLift {L : ℕ} (q : Fin L → ℕ) (a : ∀ j : Fin L, ZMod (q j)) : ℤ :=
  ∑ j : Fin L, (((a j * ((rnsHat q j : ZMod (q j))⁻¹)).val : ℕ) : ℤ) * (rnsHat q j : ℤ)

/-- Basis conversion (BConv) from RNS base `q` to target base `p` (Eq. (2), `main.tex:361`):
`â[i] = ∑ j, (a[j] * (Q/q_j)⁻¹ mod q_j) * (Q/q_j) mod p_i`. -/
def bconv {L α : ℕ} (q : Fin L → ℕ) (p : Fin α → ℕ) (a : ∀ j : Fin L, ZMod (q j)) :
    ∀ i : Fin α, ZMod (p i) :=
  fun i ↦ ∑ j : Fin L,
    (((a j * ((rnsHat q j : ZMod (q j))⁻¹)).val : ℕ) : ZMod (p i)) * (rnsHat q j : ZMod (p i))

/-- Eq. (2) BConv output equals the modular reduction of the CRT integer lift `bconvLift`
(`main.tex:361`). -/
theorem bconv_eq_cast_bconvLift {L α : ℕ} (q : Fin L → ℕ) (p : Fin α → ℕ)
    (a : ∀ j : Fin L, ZMod (q j)) (i : Fin α) :
    bconv q p a i = (bconvLift q a : ZMod (p i)) := by
  simp only [bconv, bconvLift, Int.cast_sum, Int.cast_mul, Int.cast_natCast]

/-- Exact CRT congruence of `bconvLift`: for every source modulus `q j`, `bconvLift q a`
reduces modulo `q j` back to `a j` (`main.tex:361`). -/
theorem bconvLift_modEq {L : ℕ} {q : Fin L → ℕ} (hcop : PairwiseCoprime q)
    (hpos : ∀ j, 0 < q j) (a : ∀ j : Fin L, ZMod (q j)) (j : Fin L) :
    (bconvLift q a : ZMod (q j)) = a j := by
  simp only [bconvLift, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [Finset.sum_eq_single j]
  · have : NeZero (q j) := ⟨(hpos j).ne'⟩
    rw [ZMod.natCast_zmod_val, mul_assoc]
    have hunit : ((rnsHat q j : ZMod (q j))⁻¹) * (rnsHat q j : ZMod (q j)) = 1 := by
      rw [mul_comm]
      exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime (rnsHat q j) (q j)).2
        (coprime_rnsHat hcop j))
    rw [hunit, mul_one]
  · intro k _ hkj
    have hdvd : q j ∣ rnsHat q k := dvd_rnsHat_of_ne q hkj.symm
    have hzero : (rnsHat q k : ZMod (q j)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    rw [hzero, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Nonnegativity of the standard unsigned BConv lift. -/
theorem bconvLift_nonneg {L : ℕ} (q : Fin L → ℕ) (a : ∀ j : Fin L, ZMod (q j)) :
    0 ≤ bconvLift q a := by
  unfold bconvLift
  refine Finset.sum_nonneg fun j _ ↦ ?_
  positivity

/-- Overflow bound for standard BConv: `bconvLift q a < L * Q` whenever `L > 0` and `q j > 0`. -/
theorem bconvLift_lt_mul_prod {L : ℕ} (hL : 0 < L) {q : Fin L → ℕ} (hpos : ∀ j, 0 < q j)
    (a : ∀ j : Fin L, ZMod (q j)) :
    bconvLift q a < (L : ℤ) * (rnsModulus q : ℤ) := by
  have hQpos : ∀ j : Fin L, 0 < rnsHat q j := fun j ↦
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ ↦ (hpos k).ne')
  have hterm : ∀ j : Fin L,
      (((a j * ((rnsHat q j : ZMod (q j))⁻¹)).val : ℕ) : ℤ) * (rnsHat q j : ℤ) <
        (rnsModulus q : ℤ) := by
    intro j
    have : NeZero (q j) := ⟨(hpos j).ne'⟩
    have hv : (a j * ((rnsHat q j : ZMod (q j))⁻¹)).val < q j := ZMod.val_lt _
    have h1 : (((a j * ((rnsHat q j : ZMod (q j))⁻¹)).val : ℕ) : ℤ) < (q j : ℤ) :=
      Int.ofNat_lt.2 hv
    have h2 : (0 : ℤ) < (rnsHat q j : ℤ) := Int.natCast_pos.2 (hQpos j)
    calc
      (((a j * ((rnsHat q j : ZMod (q j))⁻¹)).val : ℕ) : ℤ) * (rnsHat q j : ℤ)
          < (q j : ℤ) * (rnsHat q j : ℤ) := mul_lt_mul_of_pos_right h1 h2
      _ = (rnsModulus q : ℤ) := by exact_mod_cast mul_rnsHat q j
  have hne : (Finset.univ : Finset (Fin L)).Nonempty :=
    ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  calc
    bconvLift q a
        = ∑ j : Fin L,
            (((a j * ((rnsHat q j : ZMod (q j))⁻¹)).val : ℕ) : ℤ) * (rnsHat q j : ℤ) := rfl
    _ < ∑ _j : Fin L, (rnsModulus q : ℤ) :=
        Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ hterm j
    _ = (L : ℤ) * (rnsModulus q : ℤ) := by simp

/-- Centered (signed) integer CRT lift used in Section 4.2 (`main.tex:665`), keeping each
scaled limb `temp[j]` in `(-q_j / 2, q_j / 2)` via `ZMod.valMinAbs`. -/
def bconvCenteredLift {L : ℕ} (q : Fin L → ℕ) (a : ∀ j : Fin L, ZMod (q j)) : ℤ :=
  ∑ j : Fin L, (a j * ((rnsHat q j : ZMod (q j))⁻¹)).valMinAbs * (rnsHat q j : ℤ)

/-- Centered (signed) BConv into target base `p` (`main.tex:665`). -/
def bconvCentered {L α : ℕ} (q : Fin L → ℕ) (p : Fin α → ℕ) (a : ∀ j : Fin L, ZMod (q j)) :
    ∀ i : Fin α, ZMod (p i) :=
  fun i ↦ ∑ j : Fin L,
    ((a j * ((rnsHat q j : ZMod (q j))⁻¹)).valMinAbs : ZMod (p i)) * (rnsHat q j : ZMod (p i))

/-- Centered BConv equals the modular reduction of `bconvCenteredLift`. -/
theorem bconvCentered_eq_cast {L α : ℕ} (q : Fin L → ℕ) (p : Fin α → ℕ)
    (a : ∀ j : Fin L, ZMod (q j)) (i : Fin α) :
    bconvCentered q p a i = (bconvCenteredLift q a : ZMod (p i)) := by
  simp only [bconvCentered, bconvCenteredLift, Int.cast_sum, Int.cast_mul, Int.cast_natCast]

/-- Exact CRT congruence of `bconvCenteredLift`: modulo every `q j`, the centered lift
reduces back to `a j`. -/
theorem bconvCenteredLift_modEq {L : ℕ} {q : Fin L → ℕ} (hcop : PairwiseCoprime q)
    (hpos : ∀ j, 0 < q j) (a : ∀ j : Fin L, ZMod (q j)) (j : Fin L) :
    (bconvCenteredLift q a : ZMod (q j)) = a j := by
  simp only [bconvCenteredLift, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [Finset.sum_eq_single j]
  · have : NeZero (q j) := ⟨(hpos j).ne'⟩
    rw [ZMod.coe_valMinAbs, mul_assoc]
    have hunit : ((rnsHat q j : ZMod (q j))⁻¹) * (rnsHat q j : ZMod (q j)) = 1 := by
      rw [mul_comm]
      exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime (rnsHat q j) (q j)).2
        (coprime_rnsHat hcop j))
    rw [hunit, mul_one]
  · intro k _ hkj
    have hdvd : q j ∣ rnsHat q k := dvd_rnsHat_of_ne q hkj.symm
    have hzero : (rnsHat q k : ZMod (q j)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    rw [hzero, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- For odd moduli `q`, `ZMod.valMinAbs` lies strictly in `(-q/2, q/2)`, i.e.
`2 * |x.valMinAbs| < q`. -/
theorem two_mul_abs_valMinAbs_lt_of_odd {m : ℕ} (hm : Odd m) (x : ZMod m) :
    2 * |x.valMinAbs| < (m : ℤ) := by
  have hpos : 0 < m := by
    obtain ⟨k, rfl⟩ := hm
    omega
  have : NeZero m := ⟨hpos.ne'⟩
  have hle : x.valMinAbs.natAbs ≤ m / 2 := ZMod.natAbs_valMinAbs_le x
  obtain ⟨k, hk⟩ := hm
  have hdiv : m / 2 = k := by omega
  rw [hdiv] at hle
  have habs : |x.valMinAbs| = (x.valMinAbs.natAbs : ℤ) := Int.abs_eq_natAbs _
  rw [habs]
  omega

/-- Centered BConv overflow bound for odd RNS moduli: `2 * |bconvCenteredLift q a| < L * Q`,
strictly halving the unsigned overflow bound `L * Q` (`main.tex:665`). -/
theorem two_mul_abs_bconvCenteredLift_lt {L : ℕ} (hL : 0 < L) {q : Fin L → ℕ}
    (hodd : ∀ j, Odd (q j)) (a : ∀ j : Fin L, ZMod (q j)) :
    2 * |bconvCenteredLift q a| < (L : ℤ) * (rnsModulus q : ℤ) := by
  have hpos : ∀ j, 0 < q j := fun j ↦ by
    obtain ⟨k, hk⟩ := hodd j
    omega
  have hQpos : ∀ j : Fin L, (0 : ℤ) < (rnsHat q j : ℤ) := fun j ↦
    Int.natCast_pos.2 (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ ↦ (hpos k).ne'))
  have hterm : ∀ j : Fin L,
      2 * |(a j * ((rnsHat q j : ZMod (q j))⁻¹)).valMinAbs * (rnsHat q j : ℤ)| <
        (rnsModulus q : ℤ) := by
    intro j
    rw [abs_mul, abs_of_pos (hQpos j), ← mul_assoc]
    calc
      2 * |(a j * ((rnsHat q j : ZMod (q j))⁻¹)).valMinAbs| * (rnsHat q j : ℤ)
          < (q j : ℤ) * (rnsHat q j : ℤ) :=
          mul_lt_mul_of_pos_right (two_mul_abs_valMinAbs_lt_of_odd (hodd j) _) (hQpos j)
      _ = (rnsModulus q : ℤ) := by exact_mod_cast mul_rnsHat q j
  have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  calc
    2 * |bconvCenteredLift q a|
        ≤ 2 * ∑ j : Fin L,
            |(a j * ((rnsHat q j : ZMod (q j))⁻¹)).valMinAbs * (rnsHat q j : ℤ)| := by
          unfold bconvCenteredLift
          have htri := Finset.abs_sum_le_sum_abs
            (fun j : Fin L ↦ (a j * ((rnsHat q j : ZMod (q j))⁻¹)).valMinAbs * (rnsHat q j : ℤ))
            Finset.univ
          linarith
    _ = ∑ j : Fin L,
          2 * |(a j * ((rnsHat q j : ZMod (q j))⁻¹)).valMinAbs * (rnsHat q j : ℤ)| := by
        rw [Finset.mul_sum]
    _ < ∑ _j : Fin L, (rnsModulus q : ℤ) :=
        Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ hterm j
    _ = (L : ℤ) * (rnsModulus q : ℤ) := by simp

/-- Coefficient-wise polynomial basis conversion from `L` source limbs to `α` target limbs. -/
def polyBConv {L α N : ℕ} (q : Fin L → ℕ) (p : Fin α → ℕ)
    (a : ∀ j : Fin L, CkksRing (q j) N) : ∀ i : Fin α, CkksRing (p i) N :=
  fun i ↦ Negacyclic.ofCoeffs fun k ↦ bconv q p (fun j ↦ (a j).coeffs k) i

/-- Coefficient-wise evaluation of `polyBConv`. -/
@[simp]
theorem coeffs_polyBConv {L α N : ℕ} (q : Fin L → ℕ) (p : Fin α → ℕ)
    (a : ∀ j : Fin L, CkksRing (q j) N) (i : Fin α) (k : Fin N) :
    (polyBConv q p a i).coeffs k = bconv q p (fun j ↦ (a j).coeffs k) i := by
  rfl

/-! ### Formalization note: Algorithm 1 (`main.tex:403`) loop bound counterexample -/

/-- Counterexample showing that the printed loop bound `for j := 0 to α - 1` in Algorithm 1
line 3 (`main.tex:403`) fails CRT congruence and disagrees with Eq. (2) (`main.tex:361`) when
`α < L`. Take `L = 2`, `α = 1`, pairwise distinct primes `q = ![3, 5]`, `p = ![7]`, and
`a = ![1, 1]` (representing `1 ∈ ZMod 15`): scaling only `j < α = 1` omits `(Q/q₁)⁻¹ = 3⁻¹ ≡ 2`
mod `5`, yielding lift `2 * 5 + 1 * 3 = 13` which is `3 ≠ 1 (mod 5)` and `6 ≠ 2 (mod 7)`,
whereas full BConv (Eq. (2)) yields lift `2 * 5 + 2 * 3 = 16 ≡ 1 (mod 15)` and `2 (mod 7)`. -/
theorem alg1_truncated_bconv_const_counterexample :
    let q : Fin 2 → ℕ := ![3, 5]
    let p : Fin 1 → ℕ := ![7]
    let a : ∀ j : Fin 2, ZMod (q j) := fun j ↦ (1 : ZMod (q j))
    let truncatedLift : ℤ :=
      ∑ j : Fin 2,
        (if j.val < 1 then
          (((a j * ((rnsHat q j : ZMod (q j))⁻¹)).val : ℕ) : ℤ)
        else
          (((a j).val : ℕ) : ℤ)) * (rnsHat q j : ℤ)
    PairwiseCoprime q ∧
      (∀ j, Nat.Prime (q j)) ∧
      (∀ i, Nat.Prime (p i)) ∧
      (truncatedLift : ZMod (q 1)) ≠ a 1 ∧
      (truncatedLift : ZMod (p 0)) ≠ bconv q p a 0 := by
  intro q p a truncatedLift
  have hcop : PairwiseCoprime q := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · decide
    · decide
    · exact absurd rfl hij
  have hqPrime : ∀ j, Nat.Prime (q j) := by
    intro j
    fin_cases j <;> norm_num [q]
  have hpPrime : ∀ i, Nat.Prime (p i) := by
    intro i
    fin_cases i
    norm_num [p]
  have hhat0 : rnsHat q 0 = 5 := by decide
  have hhat1 : rnsHat q 1 = 3 := by decide
  have hinv5 : (((5 : ℕ) : ZMod 3)⁻¹) = (2 : ZMod 3) := by
    have h : ((5 : ℕ) : ZMod 3) * (2 : ZMod 3) = 1 := by decide
    have hu : IsUnit ((5 : ℕ) : ZMod 3) := isUnit_iff_exists_inv.2 ⟨2, h⟩
    calc
      ((5 : ℕ) : ZMod 3)⁻¹ = ((5 : ℕ) : ZMod 3)⁻¹ * (((5 : ℕ) : ZMod 3) * 2) := by rw [h, mul_one]
      _ = (((5 : ℕ) : ZMod 3)⁻¹ * ((5 : ℕ) : ZMod 3)) * 2 := by ring
      _ = 1 * 2 := by rw [mul_comm _ ((5 : ℕ) : ZMod 3), ZMod.mul_inv_of_unit _ hu]
      _ = 2 := one_mul 2
  have hinv3 : (((3 : ℕ) : ZMod 5)⁻¹) = (2 : ZMod 5) := by
    have h : ((3 : ℕ) : ZMod 5) * (2 : ZMod 5) = 1 := by decide
    have hu : IsUnit ((3 : ℕ) : ZMod 5) := isUnit_iff_exists_inv.2 ⟨2, h⟩
    calc
      ((3 : ℕ) : ZMod 5)⁻¹ = ((3 : ℕ) : ZMod 5)⁻¹ * (((3 : ℕ) : ZMod 5) * 2) := by rw [h, mul_one]
      _ = (((3 : ℕ) : ZMod 5)⁻¹ * ((3 : ℕ) : ZMod 5)) * 2 := by ring
      _ = 1 * 2 := by rw [mul_comm _ ((3 : ℕ) : ZMod 5), ZMod.mul_inv_of_unit _ hu]
      _ = 2 := one_mul 2
  have htrunc : truncatedLift = 13 := by
    simp only [truncatedLift, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.zero_lt_one,
      ↓reduceIte, lt_self_iff_false, hhat0, hhat1, a, q]
    change (((1 * ((5 : ℕ) : ZMod 3)⁻¹).val : ℕ) : ℤ) * 5 + (((1 : ZMod 5).val : ℕ) : ℤ) * 3 = 13
    rw [hinv5]
    decide
  have hbconv : bconv q p a 0 = (2 : ZMod 7) := by
    simp only [bconv, Fin.sum_univ_two, hhat0, hhat1, a, q, p]
    change (((1 * ((5 : ℕ) : ZMod 3)⁻¹).val : ℕ) : ZMod 7) * 5 +
      (((1 * ((3 : ℕ) : ZMod 5)⁻¹).val : ℕ) : ZMod 7) * 3 = 2
    rw [hinv5, hinv3]
    decide
  refine ⟨hcop, hqPrime, hpPrime, ?_, ?_⟩
  · rw [htrunc]
    change ((13 : ℤ) : ZMod 5) ≠ 1
    decide
  · rw [htrunc, hbconv]
    change ((13 : ℤ) : ZMod 7) ≠ 2
    decide

end Papers.arxiv_2407_13055
