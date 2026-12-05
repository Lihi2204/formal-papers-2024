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

public import CslibFrontier.Foundations.Algebra.DFT
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Foundations.RingTheory.RootsOfUnity.Principal
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2407_13055.CkksRns
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Negacyclic NTT, ModSwitch Routine, Automorphism `φ_r`, and EOT Twiddle Generation

This module formalizes Sections 2.2--2.3 (Eq. (3), Eq. (4), Algorithm 1) and the EOT twiddle
factor identities of Section 4.2 (`main.tex:365-425, 705-727`) of
Wonseok Choi, Jongmin Kim, and Jung Ho Ahn,
*Cheddar: A Swift Fully Homomorphic Encryption Library Designed for GPU Architectures*
(`arXiv:2407.13055`, `main.tex`).

## Main definitions

* `Papers.arxiv_2407_13055.negacyclicNTT`, `negacyclicINTT`, `negacyclicNTTEquiv`:
  negacyclic Number-Theoretic Transform and its inverse on `Cslib.Negacyclic R N`,
  defined via `Cslib.dft` (`main.tex:365-374`).
* `Papers.arxiv_2407_13055.modSwitch`: ModSwitch routine `INTT → BConv → NTT`
  (Algorithm 1, `main.tex:393-413`, using the full `0 ≤ j < L` limb loop matching Eq. (2)).
* `Papers.arxiv_2407_13055.automorphismIdx`, `automorphismPerm`, `galoisAut`:
  the NTT-slot automorphism permutation `φ_r(i) = (((2i + 1) * 5^{-r} mod 2N) - 1) / 2`
  (Eq. (4), `main.tex:381`) and its algebraic counterpart `X ↦ X^{5^r}` on `Negacyclic R N`.
* `Papers.arxiv_2407_13055.bitRev`: fixed-width `m`-bit reversal built on
  `Cslib.BitString.binaryValue` and `Cslib.BitString.lowBits` (`main.tex:718-726`).

## Main results

* `Papers.arxiv_2407_13055.exists_primitive_root_of_nttPrime`:
  NTT prime condition `q ≡ 1 (mod 2N)` (Eq. (3), `main.tex:371`) yields a primitive `2N`-th root
  `ψ ∈ ZMod q` with `ψ^N = -1`, principal `N`-th root `ψ^2`, and invertible `N`.
* `Papers.arxiv_2407_13055.negacyclicNTT_mul`, `negacyclicINTT_negacyclicNTT`,
  `negacyclicNTT_negacyclicINTT`: negacyclic convolution theorem and exact two-sided NTT inversion.
* `Papers.arxiv_2407_13055.modSwitch_correct`: Algorithm 1 computes exact polynomial BConv in
  the NTT domain.
* `Papers.arxiv_2407_13055.automorphismIdx_zero`, `automorphismIdx_add`,
  `automorphismPerm_symm`, `five_pow_half_modEq_one`, `negacyclicNTT_galoisAut`:
  bijectivity, group action, inverse `φ_r⁻¹ = φ_{-r}`, power-of-two period `N/2`, and exact
  intertwining with `X ↦ X^{5^r}` in the NTT domain.
* `Papers.arxiv_2407_13055.ot_factorization`, `bitRev_two_mul`, `eot_squaring_step`,
  `eot_three_stage`, `eot_iterated_sq`:
  OT factorization (`main.tex:712`) and EOT squaring identities (`main.tex:724-725`).
-/

public section

namespace Papers.arxiv_2407_13055

open Cslib

/-! ### Eq. (3): Existence of primitive `2N`-th roots for NTT-friendly primes -/

/-- For any prime `q` and positive `N` satisfying the NTT prime condition `q ≡ 1 [MOD 2 * N]`
(Eq. (3), `main.tex:371`), `ZMod q` admits a primitive `2N`-th root of unity `ψ` with `ψ^N = -1`,
`IsPrincipalRoot (ψ^2) N`, and `(N : ZMod q) ≠ 0`. -/
theorem exists_primitive_root_of_nttPrime {q N : ℕ} (hq : Nat.Prime q) (hN : 0 < N)
    (hmod : q ≡ 1 [MOD 2 * N]) :
    ∃ ψ : ZMod q,
      IsPrimitiveRoot ψ (2 * N) ∧
      ψ ^ N = -1 ∧
      IsPrincipalRoot (ψ ^ 2) N ∧
      (N : ZMod q) ≠ 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have h2N_gt1 : 1 < 2 * N := by omega
  have hq_mod : q % (2 * N) = 1 := by
    have h1 : 1 % (2 * N) = 1 := Nat.mod_eq_of_lt h2N_gt1
    simpa [Nat.ModEq, h1] using hmod
  have hdvd : 2 * N ∣ q - 1 := (Nat.modEq_iff_dvd' hq.one_le).1 hmod.symm
  obtain ⟨k, hk⟩ := hdvd
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
  have hord_g : orderOf g = q - 1 := by
    rw [← hcard, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  have hkpos : 0 < k := by
    have hqm1 : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp at hk
      omega
    · exact hkpos
  let u : (ZMod q)ˣ := g ^ k
  have hord_u : orderOf u = 2 * N := by
    rw [orderOf_pow, hord_g, hk, Nat.gcd_eq_right (dvd_mul_left k (2 * N)),
      Nat.mul_div_cancel _ hkpos]
  let ψ : ZMod q := (u : ZMod q)
  have hord_ψ : orderOf ψ = 2 * N := by
    simpa [ψ] using (orderOf_injective (Units.coeHom (ZMod q)) Units.val_injective u).trans hord_u
  have hprim : IsPrimitiveRoot ψ (2 * N) :=
    IsPrimitiveRoot.iff_orderOf.2 hord_ψ
  have hpowN : ψ ^ N = -1 := by
    have hsq : (ψ ^ N) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, hprim.pow_eq_one]
    rcases sq_eq_one_iff.1 hsq with h1 | hm1
    · exfalso
      have hd := hprim.dvd_of_pow_eq_one N h1
      have hle := Nat.le_of_dvd hN hd
      omega
    · exact hm1
  have hprim2 : IsPrimitiveRoot (ψ ^ 2) N := by
    have h := hprim.pow_of_dvd (p := 2) (by decide) (dvd_mul_right 2 N)
    rwa [Nat.mul_div_cancel_left N (by decide)] at h
  have hNne : (N : ZMod q) ≠ 0 := by
    intro h0
    have hq_dvd_N : q ∣ N := (ZMod.natCast_eq_zero_iff N q).1 h0
    have hq_le_N : q ≤ N := Nat.le_of_dvd hN hq_dvd_N
    have h2N_le : 2 * N ≤ q - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) ⟨k, hk⟩
    omega
  exact ⟨ψ, hprim, hpowN, hprim2.isPrincipalRoot, hNne⟩

/-! ### Negacyclic NTT and Inverse NTT via `Cslib.dft` -/

/-- Evaluation of a negacyclic polynomial `a ∈ R[X]/(X^N + 1)` at a point `r : R`. -/
def negacyclicEval {N : ℕ} {R : Type*} [CommRing R] (r : R) (a : Negacyclic R N) : R :=
  ∑ k : Fin N, a.coeffs k * r ^ (k : ℕ)

private theorem negacyclicEval_column {N : ℕ} {R : Type*} [CommRing R] {r : R}
    (hr : r ^ N = -1) (a : Fin N → R) (j : Fin N) :
    ∑ i : Fin N, Cslib.rotMatrix a i j * r ^ (i : ℕ) =
      (∑ i : Fin N, a i * r ^ (i : ℕ)) * r ^ (j : ℕ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact j.elim0
  have : NeZero N := ⟨hN.ne'⟩
  rw [← (Equiv.addRight j).sum_comp, Finset.sum_mul]
  rotate_left
  · simp
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change Cslib.rotMatrix a (i + j) j * r ^ (i + j).val = a i * r ^ (i : ℕ) * r ^ (j : ℕ)
  by_cases h : N ≤ i.val + j.val
  · have hv : (i + j).val = i.val + j.val - N := by
      simp only [Fin.val_add_eq_ite, ite_eq_left h]
    have hi : (⟨N + (i + j).val - j.val, by omega⟩ : Fin N) = i := by
      ext
      dsimp
      omega
    simp only [Cslib.rotMatrix, Matrix.of_apply,
      dite_eq_right (show ¬j.val ≤ (i + j).val by omega), hi]
    rw [mul_assoc, ← pow_add, show i.val + j.val = N + (i + j).val by omega, pow_add, hr]
    ring
  · have hv : (i + j).val = i.val + j.val := by
      simp only [Fin.val_add_eq_ite, ite_eq_right h]
    have hi : (⟨(i + j).val - j.val, by omega⟩ : Fin N) = i := by
      ext
      dsimp
      omega
    simp only [Cslib.rotMatrix, Matrix.of_apply,
      dite_eq_left (show j.val ≤ (i + j).val by omega), hi]
    rw [mul_assoc, ← pow_add, hv]

/-- Evaluation at any root `r` of `X^N + 1` (`r^N = -1`) is a ring homomorphism
`Negacyclic R N →+* R` (for `0 < N`). -/
def negacyclicEvalHom {N : ℕ} (hN : 0 < N) {R : Type*} [CommRing R] {r : R} (hr : r ^ N = -1) :
    Negacyclic R N →+* R where
  toFun := negacyclicEval r
  map_one' := by
    have : NeZero N := ⟨hN.ne'⟩
    unfold negacyclicEval
    rw [Fintype.sum_eq_single (0 : Fin N) fun i hi ↦ by
      simp [Negacyclic.coeffs_one, Fin.val_eq_zero_iff, hi]]
    simp [Negacyclic.coeffs_one]
  map_mul' a b := by
    simp only [negacyclicEval, Negacyclic.coeffs_mul, Cslib.negacyclicMul, Matrix.mulVec,
      dotProduct]
    conv_lhs =>
      arg 2
      ext i
      rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hstep : ∀ j : Fin N,
        ∑ i : Fin N, Cslib.rotMatrix a.coeffs i j * b.coeffs j * r ^ (i : ℕ) =
          (∑ i : Fin N, Cslib.rotMatrix a.coeffs i j * r ^ (i : ℕ)) * b.coeffs j := by
      intro j
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hstep, negacyclicEval_column hr]
    symm
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_zero' := by
    simp [negacyclicEval]
  map_add' a b := by
    simp only [negacyclicEval, Negacyclic.coeffs_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Negacyclic Number-Theoretic Transform (NTT) on `Negacyclic R N` (`main.tex:365-374`),
defined via `Cslib.dft` on `ψ`-twisted coefficients:
`(negacyclicNTT ψ a) j = dft (ψ^2) (fun k ↦ ψ^k * a_k) j`. -/
def negacyclicNTT {N : ℕ} {R : Type*} [CommRing R] (ψ : R) (a : Negacyclic R N) : Fin N → R :=
  Cslib.dft (ψ ^ 2) (fun k : Fin N ↦ ψ ^ (k : ℕ) * a.coeffs k)

/-- Each NTT slot `j` evaluates the polynomial `a` at the odd power `ψ^(2j + 1)`. -/
theorem negacyclicNTT_eq_eval {N : ℕ} {R : Type*} [CommRing R] (ψ : R) (a : Negacyclic R N)
    (j : Fin N) :
    negacyclicNTT ψ a j = negacyclicEval (ψ ^ (2 * (j : ℕ) + 1)) a := by
  simp only [negacyclicNTT, Cslib.dft, negacyclicEval]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← pow_mul, ← pow_mul]
  calc
    ψ ^ (k : ℕ) * a.coeffs k * ψ ^ (2 * ((k : ℕ) * (j : ℕ)))
        = a.coeffs k * (ψ ^ (k : ℕ) * ψ ^ (2 * ((k : ℕ) * (j : ℕ)))) := by ring
    _ = a.coeffs k * ψ ^ ((k : ℕ) + 2 * ((k : ℕ) * (j : ℕ))) := by rw [← pow_add]
    _ = a.coeffs k * ψ ^ ((2 * (j : ℕ) + 1) * (k : ℕ)) := by
          congr 2
          ring

/-- Negacyclic NTT convolution theorem (`main.tex:373`):
for `ψ^N = -1`, polynomial multiplication in `R[X]/(X^N + 1)` becomes element-wise
multiplication in the NTT domain. -/
theorem negacyclicNTT_mul {N : ℕ} {R : Type*} [CommRing R] {ψ : R} (hψ : ψ ^ N = -1)
    (a b : Negacyclic R N) (j : Fin N) :
    negacyclicNTT ψ (a * b) j = negacyclicNTT ψ a j * negacyclicNTT ψ b j := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact j.elim0
  have hr : (ψ ^ (2 * (j : ℕ) + 1)) ^ N = -1 := by
    rw [← pow_mul, mul_comm, pow_mul, hψ]
    exact Odd.neg_one_pow ⟨(j : ℕ), rfl⟩
  rw [negacyclicNTT_eq_eval, negacyclicNTT_eq_eval, negacyclicNTT_eq_eval]
  exact (negacyclicEvalHom hN hr).map_mul a b

/-- Negacyclic NTT ring homomorphism `Negacyclic R N →+* (Fin N → R)` when `0 < N` and
`ψ^N = -1`. -/
def negacyclicNTTHom {N : ℕ} (hN : 0 < N) {R : Type*} [CommRing R] {ψ : R} (hψ : ψ ^ N = -1) :
    Negacyclic R N →+* (Fin N → R) :=
  RingHom.pi fun j ↦ negacyclicEvalHom hN (r := ψ ^ (2 * (j : ℕ) + 1)) <| by
    rw [← pow_mul, mul_comm, pow_mul, hψ]
    exact Odd.neg_one_pow ⟨(j : ℕ), rfl⟩

/-- `negacyclicNTTHom` agrees pointwise with `negacyclicNTT`. -/
@[simp]
theorem negacyclicNTTHom_apply {N : ℕ} (hN : 0 < N) {R : Type*} [CommRing R] {ψ : R}
    (hψ : ψ ^ N = -1) (a : Negacyclic R N) (j : Fin N) :
    negacyclicNTTHom hN hψ a j = negacyclicNTT ψ a j := by
  rw [negacyclicNTT_eq_eval]
  rfl

/-- Inverse negacyclic NTT (`INTT`, `main.tex:402, 417, 783`):
given `invN` with `invN * N = 1`, recovers the coefficient vector of `a ∈ Negacyclic R N`
using `Cslib.dft (ψ^2)` and the untwisting factor `(-ψ^(N-1))^k = ψ^{-k}`. -/
def negacyclicINTT {N : ℕ} {R : Type*} [CommRing R] (ψ invN : R) (v : Fin N → R) :
    Negacyclic R N :=
  Negacyclic.ofCoeffs fun k : Fin N ↦
    invN * (-ψ ^ (N - 1)) ^ (k : ℕ) * Cslib.dft (ψ ^ 2) v (-k)

/-- Scaling the final INTT multiplier scales all output coefficients by the same constant. -/
theorem coeffs_negacyclicINTT_mul_scale {N : ℕ} {R : Type*} [CommRing R]
    (ψ invN c : R) (v : Fin N → R) (k : Fin N) :
    (negacyclicINTT ψ (invN * c) v).coeffs k = c * (negacyclicINTT ψ invN v).coeffs k := by
  simp only [negacyclicINTT, Negacyclic.coeffs_ofCoeffs]
  ring

/-- Multiplying the NTT input vector by a constant factors out of `negacyclicINTT`. -/
theorem coeffs_negacyclicINTT_const_mul {N : ℕ} {R : Type*} [CommRing R]
    (ψ invN c : R) (v : Fin N → R) (k : Fin N) :
    (negacyclicINTT ψ invN (fun idx ↦ c * v idx)).coeffs k =
      c * (negacyclicINTT ψ invN v).coeffs k := by
  have hdft : Cslib.dft (ψ ^ 2) (fun idx ↦ c * v idx) (-k) = c * Cslib.dft (ψ ^ 2) v (-k) := by
    simp only [Cslib.dft, Finset.mul_sum]
    exact Finset.sum_congr rfl fun idx _ ↦ by ring
  simp only [negacyclicINTT, Negacyclic.coeffs_ofCoeffs, hdft]
  ring

/-- Left inversion `INTT(NTT(a)) = a` (`main.tex:417`). -/
theorem negacyclicINTT_negacyclicNTT {N : ℕ} [NeZero N] {R : Type*} [CommRing R] {ψ invN : R}
    (hψ : ψ ^ N = -1) (hprin : IsPrincipalRoot (ψ ^ 2) N) (hinvN : invN * (N : R) = 1)
    (a : Negacyclic R N) :
    negacyclicINTT ψ invN (negacyclicNTT ψ a) = a := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hψinv : (-ψ ^ (N - 1)) * ψ = 1 := by
    have hmul : ψ ^ (N - 1) * ψ = ψ ^ N := by
      rw [← pow_succ, Nat.sub_add_cancel hNpos]
    rw [neg_mul, hmul, hψ, neg_neg]
  apply Negacyclic.ext
  funext k
  simp only [negacyclicINTT, negacyclicNTT]
  rw [Cslib.dft_dft_neg hprin]
  calc
    invN * (-ψ ^ (N - 1)) ^ (k : ℕ) * ((N : R) * (ψ ^ (k : ℕ) * a.coeffs k))
        = (invN * (N : R)) * (((-ψ ^ (N - 1)) * ψ) ^ (k : ℕ)) * a.coeffs k := by
          rw [mul_pow]
          ring
    _ = 1 * (1 ^ (k : ℕ)) * a.coeffs k := by rw [hinvN, hψinv]
    _ = a.coeffs k := by simp

private theorem dft_dft_comp_neg {N : ℕ} [NeZero N] {R : Type*} [CommRing R] {ω : R}
    (hω : IsPrincipalRoot ω N) (v : Fin N → R) (j : Fin N) :
    Cslib.dft ω (fun k : Fin N ↦ Cslib.dft ω v (-k)) j = (N : R) * v j := by
  have hnegCast : ∀ x : Fin N, (((-x : Fin N) : ℕ) : ZMod N) = -((x : ℕ) : ZMod N) := by
    intro x
    rw [Fin.val_neg']
    by_cases hx : x.val = 0
    · simp [hx]
    · have hlt : N - x.val < N := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.cast_sub x.isLt.le, ZMod.natCast_self, zero_sub]
  have hpow : ∀ k : Fin N, ω ^ (((-k : Fin N) : ℕ) * (j : ℕ)) =
      ω ^ ((k : ℕ) * ((-j : Fin N) : ℕ)) := by
    intro k
    have hmod : (((-k : Fin N) : ℕ) * (j : ℕ)) % N = ((k : ℕ) * ((-j : Fin N) : ℕ)) % N := by
      have hZ : (((((-k : Fin N) : ℕ) * (j : ℕ)) : ℕ) : ZMod N) =
          ((((k : ℕ) * ((-j : Fin N) : ℕ)) : ℕ) : ZMod N) := by
        rw [Nat.cast_mul, Nat.cast_mul, hnegCast k, hnegCast j]
        ring
      exact (ZMod.natCast_eq_natCast_iff _ _ N).1 hZ
    calc
      ω ^ (((-k : Fin N) : ℕ) * (j : ℕ))
          = ω ^ ((((-k : Fin N) : ℕ) * (j : ℕ)) % N) := pow_eq_pow_mod _ hω.pow_eq_one
      _ = ω ^ (((k : ℕ) * ((-j : Fin N) : ℕ)) % N) := by rw [hmod]
      _ = ω ^ ((k : ℕ) * ((-j : Fin N) : ℕ)) := (pow_eq_pow_mod _ hω.pow_eq_one).symm
  have heq : Cslib.dft ω (fun k : Fin N ↦ Cslib.dft ω v (-k)) j =
      Cslib.dft ω (Cslib.dft ω v) (-j) := by
    unfold Cslib.dft
    rw [← (Equiv.neg (Fin N)).sum_comp]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Equiv.neg_apply, neg_neg, hpow k]
    · simp
  rw [heq, Cslib.dft_dft_neg hω]

/-- Right inversion `NTT(INTT(v)) = v` (`main.tex:417`). -/
theorem negacyclicNTT_negacyclicINTT {N : ℕ} [NeZero N] {R : Type*} [CommRing R] {ψ invN : R}
    (hψ : ψ ^ N = -1) (hprin : IsPrincipalRoot (ψ ^ 2) N) (hinvN : invN * (N : R) = 1)
    (v : Fin N → R) :
    negacyclicNTT ψ (negacyclicINTT ψ invN v) = v := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hψinv : ψ * (-ψ ^ (N - 1)) = 1 := by
    have hmul : ψ * ψ ^ (N - 1) = ψ ^ N := by
      rw [← pow_succ', Nat.sub_add_cancel hNpos]
    rw [mul_neg, hmul, hψ, neg_neg]
  funext j
  unfold negacyclicNTT
  rw [Cslib.dft]
  simp only [negacyclicINTT, Negacyclic.coeffs_ofCoeffs]
  have hterm : ∀ k : Fin N,
      ψ ^ (k : ℕ) * (invN * (-ψ ^ (N - 1)) ^ (k : ℕ) * Cslib.dft (ψ ^ 2) v (-k)) *
        (ψ ^ 2) ^ ((k : ℕ) * (j : ℕ)) =
      invN * (Cslib.dft (ψ ^ 2) v (-k) * (ψ ^ 2) ^ ((k : ℕ) * (j : ℕ))) := by
    intro k
    calc
      ψ ^ (k : ℕ) * (invN * (-ψ ^ (N - 1)) ^ (k : ℕ) * Cslib.dft (ψ ^ 2) v (-k)) *
          (ψ ^ 2) ^ ((k : ℕ) * (j : ℕ))
          = invN * ((ψ * (-ψ ^ (N - 1))) ^ (k : ℕ)) *
              (Cslib.dft (ψ ^ 2) v (-k) * (ψ ^ 2) ^ ((k : ℕ) * (j : ℕ))) := by
            rw [mul_pow]
            ring
      _ = invN * (1 ^ (k : ℕ)) *
            (Cslib.dft (ψ ^ 2) v (-k) * (ψ ^ 2) ^ ((k : ℕ) * (j : ℕ))) := by rw [hψinv]
      _ = invN * (Cslib.dft (ψ ^ 2) v (-k) * (ψ ^ 2) ^ ((k : ℕ) * (j : ℕ))) := by
            rw [one_pow, mul_one]
  have hsum :
      (∑ k : Fin N,
        ψ ^ (k : ℕ) * (invN * (-ψ ^ (N - 1)) ^ (k : ℕ) * Cslib.dft (ψ ^ 2) v (-k)) *
          (ψ ^ 2) ^ ((k : ℕ) * (j : ℕ))) =
      ∑ k : Fin N, invN * (Cslib.dft (ψ ^ 2) v (-k) * (ψ ^ 2) ^ ((k : ℕ) * (j : ℕ))) :=
    Finset.sum_congr rfl fun k _ ↦ hterm k
  rw [hsum, ← Finset.mul_sum]
  change invN * Cslib.dft (ψ ^ 2) (fun k : Fin N ↦ Cslib.dft (ψ ^ 2) v (-k)) j = v j
  rw [dft_dft_comp_neg hprin, ← mul_assoc, hinvN, one_mul]

/-- The negacyclic NTT is a ring isomorphism `Negacyclic R N ≃+* (Fin N → R)`
(`main.tex:365-374`). -/
def negacyclicNTTEquiv {N : ℕ} [NeZero N] {R : Type*} [CommRing R] {ψ invN : R}
    (hψ : ψ ^ N = -1) (hprin : IsPrincipalRoot (ψ ^ 2) N) (hinvN : invN * (N : R) = 1) :
    Negacyclic R N ≃+* (Fin N → R) :=
  let hN := Nat.pos_of_ne_zero (NeZero.ne N)
  { toFun := negacyclicNTTHom hN hψ
    invFun := negacyclicINTT ψ invN
    left_inv := fun a ↦ by
      have hfun : negacyclicNTTHom hN hψ a = negacyclicNTT ψ a :=
        funext fun j ↦ negacyclicNTTHom_apply hN hψ a j
      rw [hfun]
      exact negacyclicINTT_negacyclicNTT hψ hprin hinvN a
    right_inv := fun v ↦ by
      funext j
      rw [negacyclicNTTHom_apply]
      exact congrFun (negacyclicNTT_negacyclicINTT hψ hprin hinvN v) j
    map_mul' := (negacyclicNTTHom hN hψ).map_mul
    map_add' := (negacyclicNTTHom hN hψ).map_add }

/-! ### Algorithm 1: ModSwitch Routine (`INTT → BConv → NTT`, `main.tex:393-413`) -/

/-- ModSwitch routine (Algorithm 1, `main.tex:393-413`, with full `0 ≤ j < L` limb scaling
matching Eq. (2)): transforms an NTT-form polynomial from base `q` to base `p` via
`INTT → BConv → NTT`. -/
def modSwitch {L α N : ℕ} (q : Fin L → ℕ) (p : Fin α → ℕ)
    (ψq : ∀ j : Fin L, ZMod (q j)) (invNq : ∀ j : Fin L, ZMod (q j))
    (ψp : ∀ i : Fin α, ZMod (p i))
    (aNTT : ∀ j : Fin L, Fin N → ZMod (q j)) :
    ∀ i : Fin α, Fin N → ZMod (p i) :=
  let coeffQ : ∀ j : Fin L, CkksRing (q j) N := fun j ↦ negacyclicINTT (ψq j) (invNq j) (aNTT j)
  let coeffP : ∀ i : Fin α, CkksRing (p i) N := polyBConv q p coeffQ
  fun i ↦ negacyclicNTT (ψp i) (coeffP i)

/-- Correctness of Algorithm 1 (ModSwitch, `main.tex:393-413`):
applying `modSwitch` to the NTT representation of `a` and then inverting with `INTT_P`
yields `polyBConv q p a`, whose coefficients agree modulo `p i` with the CRT integer lift
congruent to `a` modulo every source prime `q j`. -/
theorem modSwitch_correct {L α N : ℕ} [NeZero N] {q : Fin L → ℕ} {p : Fin α → ℕ}
    {ψq : ∀ j : Fin L, ZMod (q j)} {invNq : ∀ j : Fin L, ZMod (q j)}
    {ψp : ∀ i : Fin α, ZMod (p i)} {invNp : ∀ i : Fin α, ZMod (p i)}
    (hψq : ∀ j, ψq j ^ N = -1) (hprinq : ∀ j, IsPrincipalRoot (ψq j ^ 2) N)
    (hinvNq : ∀ j, invNq j * (N : ZMod (q j)) = 1)
    (hψp : ∀ i, ψp i ^ N = -1) (hprinp : ∀ i, IsPrincipalRoot (ψp i ^ 2) N)
    (hinvNp : ∀ i, invNp i * (N : ZMod (p i)) = 1)
    (a : ∀ j : Fin L, CkksRing (q j) N) (i : Fin α) :
    negacyclicINTT (ψp i) (invNp i)
      (modSwitch q p ψq invNq ψp (fun j ↦ negacyclicNTT (ψq j) (a j)) i) =
    polyBConv q p a i := by
  simp only [modSwitch]
  have hQ : (fun j : Fin L ↦ negacyclicINTT (ψq j) (invNq j) (negacyclicNTT (ψq j) (a j))) = a :=
    funext fun j ↦ negacyclicINTT_negacyclicNTT (hψq j) (hprinq j) (hinvNq j) (a j)
  rw [hQ, negacyclicINTT_negacyclicNTT (hψp i) (hprinp i) (hinvNp i)]

/-! ### Eq. (4): Automorphism `φ_r` and Galois Automorphism Intertwining -/

/-- Unit `5 ∈ (ZMod (2 * N))ˣ` whenever `Nat.Coprime 5 (2 * N)` (holds for all `N = 2^m`). -/
def unitFive (N : ℕ) (h5 : Nat.Coprime 5 (2 * N)) : (ZMod (2 * N))ˣ :=
  ZMod.unitOfCoprime 5 h5

private theorem unit_val_odd_two_mul {N : ℕ} (hN : 0 < N) (u : (ZMod (2 * N))ˣ) :
    (u : ZMod (2 * N)).val % 2 = 1 := by
  have h2N : 0 < 2 * N := by omega
  have : NeZero (2 * N) := ⟨h2N.ne'⟩
  have hcop : Nat.Coprime (u : ZMod (2 * N)).val (2 * N) := by
    have hunit : IsUnit ((u : ZMod (2 * N)).val : ZMod (2 * N)) := by
      rw [ZMod.natCast_zmod_val]
      exact u.isUnit
    exact (ZMod.isUnit_iff_coprime _ _).1 hunit
  have hcop2 : Nat.Coprime (u : ZMod (2 * N)).val 2 :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 N) hcop
  have hodd : Odd (u : ZMod (2 * N)).val := Nat.coprime_two_right.1 hcop2
  exact Nat.odd_iff.1 hodd

private theorem odd_mul_unit_val_odd {N : ℕ} (hN : 0 < N) (i : Fin N) (u : (ZMod (2 * N))ˣ) :
    (((2 * i.val + 1 : ℕ) : ZMod (2 * N)) * (u : ZMod (2 * N))).val % 2 = 1 := by
  have h2N : 0 < 2 * N := by omega
  have : NeZero (2 * N) := ⟨h2N.ne'⟩
  have hval : (((2 * i.val + 1 : ℕ) : ZMod (2 * N)) * (u : ZMod (2 * N))).val =
      ((2 * i.val + 1) * (u : ZMod (2 * N)).val) % (2 * N) := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  rw [hval]
  have hmod2 : ((2 * i.val + 1) * (u : ZMod (2 * N)).val) % (2 * N) % 2 =
      ((2 * i.val + 1) * (u : ZMod (2 * N)).val) % 2 :=
    Nat.mod_mod_of_dvd _ (dvd_mul_right 2 N)
  rw [hmod2, Nat.mul_mod, unit_val_odd_two_mul hN u]
  omega

/-- Automorphism column permutation `φ_r(i) = (((2i + 1) * 5^{-r} mod 2N) - 1) / 2`
(Eq. (4), `main.tex:381`). -/
def automorphismIdx (N : ℕ) (hN : 0 < N) (h5 : Nat.Coprime 5 (2 * N)) (r : ℤ) (i : Fin N) :
    Fin N :=
  let v := (((2 * i.val + 1 : ℕ) : ZMod (2 * N)) * ((unitFive N h5 ^ (-r) : (ZMod (2 * N))ˣ) :
    ZMod (2 * N))).val
  have hvlt : v < 2 * N := by
    have : NeZero (2 * N) := ⟨by omega⟩
    exact ZMod.val_lt _
  ⟨(v - 1) / 2, by omega⟩

/-- Fundamental odd-residue characterization of Eq. (4) (`main.tex:381`):
`2 * φ_r(i) + 1 ≡ (2i + 1) * 5^{-r} (mod 2N)` and the division by 2 in Eq. (4) is exact. -/
theorem automorphismIdx_two_mul_add_one (N : ℕ) (hN : 0 < N) (h5 : Nat.Coprime 5 (2 * N))
    (r : ℤ) (i : Fin N) :
    ((2 * (automorphismIdx N hN h5 r i).val + 1 : ℕ) : ZMod (2 * N)) =
      ((2 * i.val + 1 : ℕ) : ZMod (2 * N)) *
        ((unitFive N h5 ^ (-r) : (ZMod (2 * N))ˣ) : ZMod (2 * N)) := by
  have : NeZero (2 * N) := ⟨by omega⟩
  set u : (ZMod (2 * N))ˣ := unitFive N h5 ^ (-r)
  set v : ℕ := (((2 * i.val + 1 : ℕ) : ZMod (2 * N)) * (u : ZMod (2 * N))).val
  have hodd : v % 2 = 1 := odd_mul_unit_val_odd hN i u
  have hexact : 2 * ((v - 1) / 2) + 1 = v := by omega
  change ((2 * ((v - 1) / 2) + 1 : ℕ) : ZMod (2 * N)) = _
  rw [hexact]
  exact ZMod.natCast_zmod_val _

/-- `φ_0 = id` (`main.tex:381`). -/
theorem automorphismIdx_zero (N : ℕ) (hN : 0 < N) (h5 : Nat.Coprime 5 (2 * N)) (i : Fin N) :
    automorphismIdx N hN h5 0 i = i := by
  have h := automorphismIdx_two_mul_add_one N hN h5 0 i
  simp only [neg_zero, zpow_zero, Units.val_one, mul_one] at h
  have : NeZero (2 * N) := ⟨by omega⟩
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  ext
  omega

/-- Group action law `φ_{r₁} (φ_{r₂} i) = φ_{r₁ + r₂} i` (`main.tex:381`). -/
theorem automorphismIdx_add (N : ℕ) (hN : 0 < N) (h5 : Nat.Coprime 5 (2 * N))
    (r₁ r₂ : ℤ) (i : Fin N) :
    automorphismIdx N hN h5 r₁ (automorphismIdx N hN h5 r₂ i) =
      automorphismIdx N hN h5 (r₁ + r₂) i := by
  have : NeZero (2 * N) := ⟨by omega⟩
  have h1 := automorphismIdx_two_mul_add_one N hN h5 r₁ (automorphismIdx N hN h5 r₂ i)
  have h2 := automorphismIdx_two_mul_add_one N hN h5 r₂ i
  have h3 := automorphismIdx_two_mul_add_one N hN h5 (r₁ + r₂) i
  have hEq :
      ((2 * (automorphismIdx N hN h5 r₁ (automorphismIdx N hN h5 r₂ i)).val + 1 : ℕ) :
        ZMod (2 * N)) =
      ((2 * (automorphismIdx N hN h5 (r₁ + r₂) i).val + 1 : ℕ) : ZMod (2 * N)) := by
    rw [h1, h2, h3, mul_assoc]
    congr 1
    rw [← Units.val_mul, ← zpow_add]
    congr 2
    ring
  have hval := congrArg ZMod.val hEq
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  ext
  omega

/-- `φ_r` is a bijection on `Fin N` (`main.tex:378, 808`) with explicit inverse `φ_{-r}`. -/
def automorphismPerm (N : ℕ) (hN : 0 < N) (h5 : Nat.Coprime 5 (2 * N)) (r : ℤ) :
    Equiv.Perm (Fin N) where
  toFun := automorphismIdx N hN h5 r
  invFun := automorphismIdx N hN h5 (-r)
  left_inv i := by
    rw [automorphismIdx_add, neg_add_cancel, automorphismIdx_zero]
  right_inv i := by
    rw [automorphismIdx_add, add_neg_cancel, automorphismIdx_zero]

/-- Applying `automorphismPerm` evaluates `automorphismIdx`. -/
@[simp]
theorem automorphismPerm_apply (N : ℕ) (hN : 0 < N) (h5 : Nat.Coprime 5 (2 * N)) (r : ℤ)
    (i : Fin N) :
    automorphismPerm N hN h5 r i = automorphismIdx N hN h5 r i := by
  rfl

/-- The inverse of `φ_r` is `φ_{-r}` (used in Eq. (5), `main.tex:808-812`). -/
@[simp]
theorem automorphismPerm_symm (N : ℕ) (hN : 0 < N) (h5 : Nat.Coprime 5 (2 * N)) (r : ℤ) :
    (automorphismPerm N hN h5 r).symm = automorphismPerm N hN h5 (-r) := by
  ext i
  rfl

/-- Power-of-two multiplicative order bound: `5^(2^(m - 1)) ≡ 1 [MOD 2^(m + 1)]` for `m ≥ 2`,
explaining why `φ_r` has period dividing `N / 2` for `N = 2^m`. -/
theorem five_pow_half_modEq_one :
    ∀ {m : ℕ}, 2 ≤ m → 5 ^ (2 ^ (m - 1)) ≡ 1 [MOD 2 ^ (m + 1)]
  | 2, _ => by decide
  | m + 3, _ => by
    have ih : 5 ^ (2 ^ (m + 1)) ≡ 1 [MOD 2 ^ (m + 3)] := five_pow_half_modEq_one (m := m + 2)
      (by omega)
    have h1 : 2 ^ (m + 3) ∣ 5 ^ (2 ^ (m + 1)) - 1 := by
      have hge : 1 ≤ 5 ^ (2 ^ (m + 1)) := Nat.one_le_pow _ _ (by decide)
      exact (Nat.modEq_iff_dvd' hge).1 ih.symm
    obtain ⟨k, hk⟩ := h1
    have hge : 1 ≤ 5 ^ (2 ^ (m + 1)) := Nat.one_le_pow _ _ (by decide)
    have hval : 5 ^ (2 ^ (m + 1)) = 1 + 2 ^ (m + 3) * k := by omega
    have hpow : 5 ^ (2 ^ (m + 2)) = (5 ^ (2 ^ (m + 1))) ^ 2 := by
      rw [← pow_mul, ← pow_succ]
    have hsq : 5 ^ (2 ^ (m + 2)) = 1 + 2 ^ (m + 4) * (k + 2 ^ (m + 2) * k ^ 2) := by
      rw [hpow, hval]
      ring
    have hge2 : 1 ≤ 5 ^ (2 ^ (m + 2)) := Nat.one_le_pow _ _ (by decide)
    have hdvd : 2 ^ (m + 4) ∣ 5 ^ (2 ^ (m + 2)) - 1 := ⟨k + 2 ^ (m + 2) * k ^ 2, by omega⟩
    exact ((Nat.modEq_iff_dvd' hge2).2 hdvd).symm

/-- Algebraic Galois automorphism `a(X) ↦ a(X^u) mod (X^N + 1)` on `Negacyclic R N` for any
odd exponent `u` (`main.tex:376-383`). -/
def galoisAut {N : ℕ} {R : Type*} [CommRing R] (u : ℕ) (a : Negacyclic R N) :
    Negacyclic R N :=
  Negacyclic.ofCoeffs fun j : Fin N ↦
    ∑ k : Fin N, if (k.val * u) % N = j.val then (-1 : R) ^ ((k.val * u) / N) * a.coeffs k else 0

/-- Evaluation of `galoisAut u a` at any root `r` of `X^N + 1` equals evaluation of `a` at `r^u`. -/
theorem negacyclicEval_galoisAut {N : ℕ} [NeZero N] {R : Type*} [CommRing R] {r : R}
    (hr : r ^ N = -1) (u : ℕ) (a : Negacyclic R N) :
    negacyclicEval r (galoisAut u a) = negacyclicEval (r ^ u) a := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  simp only [negacyclicEval, galoisAut, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let j₀ : Fin N := ⟨(k.val * u) % N, Nat.mod_lt _ hNpos⟩
  have hsum : (∑ j : Fin N,
      (if (k.val * u) % N = j.val then (-1 : R) ^ ((k.val * u) / N) * a.coeffs k else 0) *
        r ^ (j : ℕ)) =
      ((-1 : R) ^ ((k.val * u) / N) * a.coeffs k) * r ^ j₀.val := by
    rw [Finset.sum_eq_single j₀]
    · simp [j₀]
    · intro j _ hne
      have hvalne : (k.val * u) % N ≠ j.val := fun h ↦ hne (Fin.ext h.symm)
      simp [hvalne]
    · intro hj
      exact absurd (Finset.mem_univ j₀) hj
  rw [hsum]
  have hdiv : k.val * u = N * ((k.val * u) / N) + (k.val * u) % N :=
    (Nat.div_add_mod (k.val * u) N).symm
  calc
    ((-1 : R) ^ ((k.val * u) / N) * a.coeffs k) * r ^ j₀.val
        = a.coeffs k * ((r ^ N) ^ ((k.val * u) / N) * r ^ ((k.val * u) % N)) := by
          rw [hr]
          ring
    _ = a.coeffs k * r ^ (N * ((k.val * u) / N) + (k.val * u) % N) := by
          rw [pow_add, pow_mul]
    _ = a.coeffs k * r ^ (k.val * u) := by rw [← hdiv]
    _ = a.coeffs k * (r ^ u) ^ k.val := by rw [← pow_mul, mul_comm u k.val]

/-- Exact NTT-domain intertwining of Eq. (4) (`main.tex:378-383`):
applying the algebraic Galois automorphism `X ↦ X^{5^r}` in `R[X]/(X^N + 1)` moves NTT slot `i`
to slot `j = φ_r(i)`. -/
theorem negacyclicNTT_galoisAut {N : ℕ} [NeZero N] (h5 : Nat.Coprime 5 (2 * N))
    {R : Type*} [CommRing R] {ψ : R} (hψ : ψ ^ N = -1) (r : ℤ) (a : Negacyclic R N)
    (i : Fin N) :
    let hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    let u : ℕ := ((unitFive N h5 ^ r : (ZMod (2 * N))ˣ) : ZMod (2 * N)).val
    negacyclicNTT ψ (galoisAut u a) (automorphismIdx N hN h5 r i) = negacyclicNTT ψ a i := by
  intro hN u
  have : NeZero (2 * N) := ⟨by omega⟩
  have hψ2N : ψ ^ (2 * N) = 1 := by
    rw [mul_comm, pow_mul, hψ]
    norm_num
  have hr : (ψ ^ (2 * (automorphismIdx N hN h5 r i).val + 1)) ^ N = -1 := by
    rw [← pow_mul, mul_comm, pow_mul, hψ]
    exact Odd.neg_one_pow ⟨_, rfl⟩
  rw [negacyclicNTT_eq_eval, negacyclicNTT_eq_eval, negacyclicEval_galoisAut hr]
  have hmod : ((2 * (automorphismIdx N hN h5 r i).val + 1) * u) ≡ 2 * i.val + 1 [MOD 2 * N] := by
    have h1 := automorphismIdx_two_mul_add_one N hN h5 r i
    have h2 : (((2 * (automorphismIdx N hN h5 r i).val + 1) * u : ℕ) : ZMod (2 * N)) =
        ((2 * i.val + 1 : ℕ) : ZMod (2 * N)) := by
      rw [Nat.cast_mul, h1, mul_assoc]
      have hu : (u : ZMod (2 * N)) = ((unitFive N h5 ^ r : (ZMod (2 * N))ˣ) : ZMod (2 * N)) :=
        ZMod.natCast_zmod_val _
      rw [hu, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, mul_one]
    exact (ZMod.natCast_eq_natCast_iff _ _ (2 * N)).1 h2
  have hpow : (ψ ^ (2 * (automorphismIdx N hN h5 r i).val + 1)) ^ u = ψ ^ (2 * i.val + 1) := by
    rw [← pow_mul, pow_eq_pow_mod _ hψ2N, hmod, ← pow_eq_pow_mod _ hψ2N]
  rw [hpow]

/-! ### Section 4.2: OT and Extended On-the-Fly Twiddle Factor Generation (EOT) -/

/-- Fixed-width `m`-bit reversal (`brev`, `main.tex:718-726`), built directly on
`Cslib.BitString.lowBits` and `Cslib.BitString.binaryValue`. -/
def bitRev (m x : ℕ) : ℕ :=
  Cslib.BitString.binaryValue (Cslib.BitString.lowBits m x)

/-- On-the-fly twiddle factor factorization (OT, `main.tex:712`):
`W^(lsb_b(k)) * W^(k - lsb_b(k)) = W^k` where `lsb_b(k) = k % 2^b`. -/
theorem ot_factorization {M : Type*} [Monoid M] (W : M) (k b : ℕ) :
    W ^ (k % 2 ^ b) * W ^ (k - k % 2 ^ b) = W ^ k := by
  rw [← pow_add, Nat.add_sub_of_le (Nat.mod_le k (2 ^ b))]

private theorem lowBits_succ_two_mul (m x : ℕ) :
    Cslib.BitString.lowBits (m + 1) (2 * x) = false :: Cslib.BitString.lowBits m x := by
  apply List.ext_getElem
  · simp [Cslib.BitString.length_lowBits]
  · intro i hi₁ hi₂
    simp only [Cslib.BitString.lowBits, List.getElem_map, List.getElem_range]
    cases i with
    | zero =>
      simp [Nat.testBit_zero]
    | succ k =>
      simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      rw [Nat.testBit_succ, Nat.mul_div_cancel_left x (by decide)]

private theorem lowBits_succ_of_lt {m x : ℕ} (hx : x < 2 ^ m) :
    Cslib.BitString.lowBits (m + 1) x = Cslib.BitString.lowBits m x ++ [false] := by
  apply List.ext_getElem
  · simp [Cslib.BitString.length_lowBits]
  · intro i hi₁ hi₂
    simp only [Cslib.BitString.lowBits, List.getElem_map, List.getElem_range]
    by_cases hlt : i < m
    · rw [List.getElem_append_left (by simp [hlt])]
      simp
    · have heq : i = m := by
        simp only [Cslib.BitString.length_lowBits] at hi₁
        omega
      subst heq
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_singleton]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx]
      rfl

/-- Fundamental bit-reversal halving/doubling identity:
for `2 * x < 2^m`, `2 * bitRev m (2 * x) = bitRev m x`. -/
theorem bitRev_two_mul {m x : ℕ} (hx : 2 * x < 2 ^ m) :
    2 * bitRev m (2 * x) = bitRev m x := by
  cases m with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0
    rfl
  | succ m' =>
    have hx' : x < 2 ^ m' := by
      rw [Nat.pow_succ'] at hx
      omega
    unfold bitRev
    rw [lowBits_succ_two_mul, lowBits_succ_of_lt hx', Cslib.BitString.binaryValue_snoc]
    have hcons : Cslib.BitString.binaryValue (false :: Cslib.BitString.lowBits m' x) =
        Cslib.BitString.binaryValue (Cslib.BitString.lowBits m' x) := by
      simpa using Cslib.BitString.binaryValue_replicate_false_append 1
        (Cslib.BitString.lowBits m' x)
    rw [hcons]
    simp

/-- Single-stage EOT squaring step (`main.tex:724-725`):
`(W ^ bitRev m (2 * x))^2 = W ^ bitRev m x` whenever `2 * x < 2^m`. -/
theorem eot_squaring_step {M : Type*} [Monoid M] (W : M) {m x : ℕ} (hx : 2 * x < 2 ^ m) :
    (W ^ bitRev m (2 * x)) ^ 2 = W ^ bitRev m x := by
  rw [← pow_mul, mul_comm, bitRev_two_mul hx]

/-- Exact 3-stage EOT twiddle factor generation identities (`main.tex:724-725`):
for any thread index `i` with `4 * i + 3 < 2^m`, squaring the last stage's twiddles
generates all twiddles for the two preceding stages. -/
theorem eot_three_stage {M : Type*} [Monoid M] (W : M) {m i : ℕ} (hi : 4 * i + 3 < 2 ^ m) :
    (W ^ bitRev m (4 * i)) ^ 2 = W ^ bitRev m (2 * i) ∧
    (W ^ bitRev m (4 * i + 2)) ^ 2 = W ^ bitRev m (2 * i + 1) ∧
    (W ^ bitRev m (2 * i)) ^ 2 = W ^ bitRev m i := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [show 2 * (2 * i) = 4 * i by ring] using
      eot_squaring_step W (m := m) (x := 2 * i) (by omega)
  · simpa [show 2 * (2 * i + 1) = 4 * i + 2 by ring] using
      eot_squaring_step W (m := m) (x := 2 * i + 1) (by omega)
  · exact eot_squaring_step W (m := m) (x := i) (by omega)

/-- General `d`-stage EOT iterated squaring theorem (`main.tex:715-726`):
whenever `2^d * x < 2^m`, raising `W ^ bitRev m (2^d * x)` to the `2^d`-th power
(i.e. `d` repeated squarings) produces `W ^ bitRev m x`. -/
theorem eot_iterated_sq {M : Type*} [Monoid M] (W : M) (m : ℕ) :
    ∀ (d x : ℕ), 2 ^ d * x < 2 ^ m → (W ^ bitRev m (2 ^ d * x)) ^ (2 ^ d) = W ^ bitRev m x
  | 0, x, _ => by simp
  | d + 1, x, hx => by
    have hx1 : 2 ^ d * (2 * x) < 2 ^ m := by
      rw [Nat.pow_succ] at hx
      linarith
    have hx2 : 2 * x < 2 ^ m := by
      have hge : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      nlinarith
    have hih := eot_iterated_sq W m d (2 * x) hx1
    have heq : 2 ^ (d + 1) * x = 2 ^ d * (2 * x) := by
      rw [Nat.pow_succ]
      ring
    rw [heq, Nat.pow_succ, pow_mul, hih, eot_squaring_step W hx2]

end Papers.arxiv_2407_13055
