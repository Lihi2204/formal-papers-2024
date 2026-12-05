module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew N. Glaudell, Neil J. Ross, John van
   de Wetering, Lia Yeh, "Exact Synthesis of Multiqutrit Clifford-Cyclotomic Circuits",
   arXiv:2405.08136, https://arxiv.org/abs/2405.08136, DOI: https://doi.org/10.4204/EPTCS.406.2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Ideal.Quotient.Defs

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rings and Groups for Multiqutrit Clifford-Cyclotomic Synthesis

This module formalizes Section 2 (`sec:ringsandgroups`) of Glaudell, Ross, van de Wetering, and
Yeh, *Exact Synthesis of Multiqutrit Clifford-Cyclotomic Circuits* (`arXiv:2405.08136`).

## Main definitions

* `omega`: the primitive `3^k`-th root of unity `ω_k = exp(2πi / 3^k)` (`def:zeta`).
* `cyclotomicInt`: the subring `ℤ[ω_k] ⊆ ℂ` (`def:cyclotk`).
* `lam` and `lamInt`: `λ = 1 - ω` in `ℂ` and `ℤ[ω]` (`def:lambda`).
* `localizedCyclotomic`: the localized subring `ℤ[1/3, ω_k] ⊆ ℂ` (`def:localized`).
* `IsDenomExp`, `lde`, `IsVecDenomExp`, `vecLde`, `IsMatDenomExp`, `matLde`: `λ`-denominator
  exponents and least `λ`-denominator exponents (`def:lde`).
* `unitaryCyclotomic` and `AllUnitaryCyclotomic`: the unitary group `U_n(ℤ[1/3, ω_k])` and the
  collection `U(ℤ[1/3, ω_k])` of all unitary matrices over `ℤ[1/3, ω_k]` (`def:unitarygroup`).

## Main results

* `omega_pow_eq_one_iff`: `ω_k ^ m = 1 ↔ 3 ^ k ∣ m` (primitivity of `ω_k`).
* `existsUnique_decomp_cyclotomicInt_one` and `existsUnique_decomp_cyclotomicInt_succ`: unique
  integral basis decompositions `a + b ω` (`k = 1`) and `a + b ω_k + c ω_k^2` (`k ≥ 2`).
* `quotThreeAddEquiv` and `quotLamRingEquiv`: `ℤ[ω]/(3) ≃+ ℤ/3 × ℤ/3` and `ℤ[ω]/(λ) ≃+* ℤ/3`
  (`prop:zzetamod`).
* `conj_mul_mod_lam`: `u† u ≡_λ 0` or `1` for `u ∈ ℤ[ω]` (`prop:residues`).
* `not_mod_lam_zero_iff_mod_three`: `u ≢_λ 0 ↔ u ≡_3 ±ω^x` (`prop:residuesquares`).
* `existsUnique_decomp_localizedCyclotomic`: unique decomposition over `ℤ[1/3, ω_{k-1}]` for
  `k ≥ 2`, plus integrality preservation `decomp_mem_cyclotomicInt`.
-/

public section

namespace Papers.arxiv_2405_08136

open Matrix Polynomial
open scoped BigOperators

/-! ### Section 2.1: The Ring `ℤ[ω_k]` (`ssec:zzk`) -/

/-- Definition 2.1 (`def:zeta`): for `k ≥ 1`, the primitive `3^k`-th root of unity
`ω_k = exp(2πi / 3^k) ∈ ℂ`. -/
noncomputable def omega (k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (3 ^ k : ℕ))

/-- `(omega k) ^ (3 ^ k) = 1`. -/
@[simp]
theorem omega_pow_three_pow (k : ℕ) : omega k ^ (3 ^ k) = 1 := by
  rw [omega, ← Complex.exp_nat_mul]
  have hne : ((3 ^ k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  rw [mul_div_cancel₀ _ hne]
  exact Complex.exp_two_pi_mul_I

/-- `omega k ≠ 0`. -/
@[simp]
theorem omega_ne_zero (k : ℕ) : omega k ≠ 0 :=
  Complex.exp_ne_zero _

/-- `omega k ^ m = 1 ↔ 3 ^ k ∣ m` (primitivity of `ω_k`). -/
theorem omega_pow_eq_one_iff (k m : ℕ) : omega k ^ m = 1 ↔ 3 ^ k ∣ m := by
  rw [omega, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have h3ne : ((3 ^ k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  constructor
  · rintro ⟨n, hn⟩
    have hq : (m : ℂ) / ((3 ^ k : ℕ) : ℂ) = (n : ℂ) := by
      apply mul_right_cancel₀ hpi
      have h1 : (m : ℂ) * (2 * Real.pi * Complex.I / (3 ^ k : ℕ)) =
          (m : ℂ) / (3 ^ k : ℕ) * (2 * Real.pi * Complex.I) := by ring
      rw [← h1, hn]
    have hm : (m : ℂ) = (n : ℂ) * ((3 ^ k : ℕ) : ℂ) := (div_eq_iff h3ne).mp hq
    have hm' : (m : ℤ) = n * (3 ^ k : ℤ) := by exact_mod_cast hm
    have hnn : 0 ≤ n := by
      have hpos : (0 : ℤ) < 3 ^ k := by positivity
      have hm0 : (0 : ℤ) ≤ m := Nat.cast_nonneg m
      nlinarith
    refine ⟨n.toNat, ?_⟩
    have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hnn
    have : (m : ℤ) = (3 ^ k : ℤ) * (n.toNat : ℤ) := by rw [hcast, mul_comm]; exact hm'
    exact_mod_cast this
  · rintro ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    push_cast; field_simp [h3ne]

/-- For `k ≥ 1`, `omega k ≠ 1`. -/
theorem omega_ne_one {k : ℕ} (hk : 1 ≤ k) : omega k ≠ 1 := by
  intro h
  have hdvd : 3 ^ k ∣ 1 := (omega_pow_eq_one_iff k 1).mp (by simpa using h)
  have hle : 3 ^ k ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
  have hge : 3 ≤ 3 ^ k := calc
    3 = 3 ^ 1 := (pow_one 3).symm
    _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  omega

/-- For `k ≥ 0`, `(omega (k + 1)) ^ 3 = omega k`. -/
theorem omega_succ_pow_three (k : ℕ) : omega (k + 1) ^ 3 = omega k := by
  rw [omega, omega, ← Complex.exp_nat_mul]
  congr 1; push_cast
  have hne : (3 : ℂ) ≠ 0 := by norm_num
  have hp : (3 : ℂ) ^ k ≠ 0 := pow_ne_zero k hne
  field_simp [hne, hp]; ring

/-- For `k ≥ 2`, `ω_k ^ 3 = ω_{k - 1}`. -/
theorem omega_pow_three {k : ℕ} (hk : 2 ≤ k) : omega k ^ 3 = omega (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simpa using omega_succ_pow_three m

/-- For `k ≥ 1`, `omega k ^ (3 ^ (k - 1)) = omega 1`. -/
theorem omega_pow_pred (k : ℕ) (hk : 1 ≤ k) : omega k ^ (3 ^ (k - 1)) = omega 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', pow_mul, omega_succ_pow_three, ih]

/-- Complex conjugation sends `omega k` to `(omega k)⁻¹`. -/
theorem conj_omega (k : ℕ) : starRingEnd ℂ (omega k) = (omega k)⁻¹ := by
  rw [omega, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Complex conjugation sends `omega k` to `omega k ^ (3 ^ k - 1)`. -/
theorem conj_omega_eq_pow (k : ℕ) : starRingEnd ℂ (omega k) = omega k ^ (3 ^ k - 1) := by
  rw [conj_omega]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow k 3 (by norm_num))]
  exact omega_pow_three_pow k

/-- For `k ≥ 1`, `∑ j ∈ Finset.range (3 ^ k), omega k ^ j = 0`. -/
theorem sum_omega_pow_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (3 ^ k), omega k ^ j = 0 := by
  have hne : omega k - 1 ≠ 0 := sub_ne_zero.mpr (omega_ne_one hk)
  apply mul_right_cancel₀ hne
  rw [geom_sum_mul, omega_pow_three_pow, sub_self, zero_mul]

/-- `1 + ω + ω^2 = 0` for `ω = omega 1`. -/
theorem one_add_omega_add_omega_sq : 1 + omega 1 + omega 1 ^ 2 = 0 := by
  have h := sum_omega_pow_eq_zero (k := 1) le_rfl
  simpa [Finset.sum_range_succ, add_assoc] using h

/-- `ω^3 = 1` for `ω = omega 1`. -/
@[simp]
theorem omega_one_pow_three : omega 1 ^ 3 = 1 := by
  simpa using omega_pow_three_pow 1

/-- `starRingEnd ℂ (omega 1) = omega 1 ^ 2`. -/
@[simp]
theorem conj_omega_one : starRingEnd ℂ (omega 1) = omega 1 ^ 2 := by
  simpa using conj_omega_eq_pow 1

/-- For `k ≥ 2`, `starRingEnd ℂ (omega k) = starRingEnd ℂ (omega (k - 1)) * omega k ^ 2`. -/
theorem conj_omega_eq_conj_pred_mul_sq {k : ℕ} (hk : 2 ≤ k) :
    starRingEnd ℂ (omega k) = starRingEnd ℂ (omega (k - 1)) * omega k ^ 2 := by
  rw [conj_omega, conj_omega, ← omega_pow_three hk]
  have hne := omega_ne_zero k
  field_simp [hne]

/-- Definition 2.2 (`def:cyclotk`): the ring `ℤ[ω_k]` of cyclotomic integers of degree `3^k`,
defined as the smallest subring of `ℂ` containing `ω_k`. -/
noncomputable def cyclotomicInt (k : ℕ) : Subring ℂ :=
  Subring.closure {omega k}

/-- `omega k ∈ cyclotomicInt k`. -/
theorem omega_mem_cyclotomicInt (k : ℕ) : omega k ∈ cyclotomicInt k :=
  Subring.subset_closure (Set.mem_singleton (omega k))

/-- `cyclotomicInt k` is closed under complex conjugation. -/
theorem conj_mem_cyclotomicInt {k : ℕ} {z : ℂ} (hz : z ∈ cyclotomicInt k) :
    starRingEnd ℂ z ∈ cyclotomicInt k := by
  refine Subring.closure_induction (p := fun x _ ↦ starRingEnd ℂ x ∈ cyclotomicInt k)
    ?_ (by simp) (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun _ _ hx ↦ by rw [map_neg]; exact neg_mem hx)
    (fun _ _ _ _ hx hy ↦ by rw [map_mul]; exact mul_mem hx hy) hz
  rintro x rfl
  rw [conj_omega_eq_pow]
  exact pow_mem (omega_mem_cyclotomicInt k) _

/-- For `k ≤ m`, `cyclotomicInt k ≤ cyclotomicInt m`. -/
theorem cyclotomicInt_mono {k m : ℕ} (hkm : k ≤ m) :
    cyclotomicInt k ≤ cyclotomicInt m := by
  induction hkm with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans (Subring.closure_le.mpr ?_)
    rintro x rfl
    rw [← omega_succ_pow_three m]
    exact pow_mem (omega_mem_cyclotomicInt (m + 1)) 3

/-! #### Minimal polynomial `Φ_{3^k}(X) = X^{2·3^{k-1}} + X^{3^{k-1}} + 1` and integral bases -/

private noncomputable def phi3 (k : ℕ) : ℤ[X] :=
  X ^ (2 * 3 ^ (k - 1)) + X ^ (3 ^ (k - 1)) + 1

private theorem phi3_monic (k : ℕ) : (phi3 k).Monic := by
  let m := 3 ^ (k - 1)
  have hm : 0 < m := by positivity
  have hdeg : (X ^ m + 1 : ℤ[X]).degree < (X ^ (2 * m) : ℤ[X]).degree :=
    lt_of_le_of_lt (degree_add_le _ _) (max_lt
      (by rw [degree_X_pow, degree_X_pow]; exact_mod_cast (by omega : m < 2 * m))
      (by rw [degree_one, degree_X_pow]; exact_mod_cast (by omega : 0 < 2 * m)))
  simpa [phi3, add_assoc] using (monic_X_pow (2 * m)).add_of_left hdeg

private theorem phi3_natDegree (k : ℕ) : (phi3 k).natDegree = 2 * 3 ^ (k - 1) := by
  let m := 3 ^ (k - 1)
  have hm : 0 < m := by positivity
  have hdeg : (X ^ m + 1 : ℤ[X]).natDegree < (X ^ (2 * m) : ℤ[X]).natDegree := by
    rw [natDegree_X_pow]
    exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt
      (by rw [natDegree_X_pow]; omega) (by rw [natDegree_one]; omega))
  simpa [phi3, add_assoc, natDegree_X_pow] using natDegree_add_eq_left_of_natDegree_lt hdeg

private theorem aeval_phi3_omega (k : ℕ) (hk : 1 ≤ k) :
    Polynomial.aeval (omega k) (phi3 k) = 0 := by
  simp only [phi3, map_add, map_pow, map_one, aeval_X]
  rw [pow_mul', omega_pow_pred k hk]
  linear_combination one_add_omega_add_omega_sq

private theorem zmod3_three_poly_eq_zero : (3 : (ZMod 3)[X]) = 0 := by
  have h : C (3 : ZMod 3) = 0 := by rw [show (3 : ZMod 3) = 0 by decide, map_zero]
  rwa [map_ofNat] at h

private theorem zmod3_poly_add_one_pow_three_pow (r : ℕ) :
    ((X + 1 : (ZMod 3)[X]) ^ (3 ^ r)) = X ^ (3 ^ r) + 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, ih]
    linear_combination ((X ^ (3 ^ r)) ^ 2 + X ^ (3 ^ r)) * zmod3_three_poly_eq_zero

private theorem zmod3_eval_zero_of_mul_eq_X_pow {f g : (ZMod 3)[X]} {n : ℕ}
    (h : f * g = X ^ n) (hf : f.eval 0 ≠ 0) : g.natDegree ≥ n := by
  have : NoZeroDivisors (ZMod 3) := ⟨by decide⟩
  have : IsDomain (ZMod 3) := NoZeroDivisors.to_isDomain _
  induction n generalizing g with
  | zero => omega
  | succ n ih =>
    have h0 : (f * g).eval 0 = 0 := by rw [h, eval_pow, eval_X, zero_pow (Nat.succ_ne_zero n)]
    rw [eval_mul] at h0
    have hg0 : g.eval 0 = 0 := (mul_eq_zero.mp h0).resolve_left hf
    obtain ⟨g', rfl⟩ : X ∣ g := by simpa [IsRoot] using dvd_iff_isRoot.mpr hg0
    have hfg' : f * g' = X ^ n := mul_left_cancel₀ Polynomial.X_ne_zero
      (by calc X * (f * g') = f * (X * g') := by ring
        _ = X ^ (n + 1) := h
        _ = X * X ^ n := by rw [pow_succ'])
    have hg'_ne : g' ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hfg'; exact pow_ne_zero n Polynomial.X_ne_zero hfg'.symm
    rw [natDegree_mul Polynomial.X_ne_zero hg'_ne, natDegree_X]
    have := ih hfg'; omega

private theorem phi3_irreducible_int (k : ℕ) : Irreducible (phi3 k) := by
  have : NoZeroDivisors (ZMod 3) := ⟨by decide⟩
  have : IsDomain (ZMod 3) := NoZeroDivisors.to_isDomain _
  have hmon := phi3_monic k
  have hdeg := phi3_natDegree k
  have hdeg_pos : 0 < (phi3 k).natDegree := by rw [hdeg]; positivity
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun A B hAB ↦ ?_⟩
  have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hAB, hmon.leadingCoeff]
  have hAu : IsUnit A.leadingCoeff := IsUnit.of_mul_eq_one B.leadingCoeff hlc
  have hBu : IsUnit B.leadingCoeff :=
    IsUnit.of_mul_eq_one A.leadingCoeff (mul_comm A.leadingCoeff B.leadingCoeff ▸ hlc)
  by_contra hnot
  push Not at hnot
  have hpos_deg : ∀ P : ℤ[X], IsUnit P.leadingCoeff → ¬ IsUnit P → 0 < P.natDegree := by
    intro P hPu hPn
    by_contra h0
    have h0' : P.natDegree = 0 := by omega
    apply hPn
    rw [eq_C_of_natDegree_eq_zero h0', show P.coeff 0 = P.leadingCoeff by rw [leadingCoeff, h0']]
    exact isUnit_C.mpr hPu
  have hAd := hpos_deg A hAu hnot.1
  have hBd := hpos_deg B hBu hnot.2
  let Q := (phi3 k).comp (X + 1)
  let A₁ := A.comp (X + 1)
  let B₁ := B.comp (X + 1)
  have hQ : Q = A₁ * B₁ := by simp [Q, A₁, B₁, hAB, mul_comp]
  have hQ0 : Q.coeff 0 = 3 := by
    calc Q.coeff 0 = Q.eval 0 := coeff_zero_eq_eval_zero Q
      _ = (phi3 k).eval 1 := by simp [Q]
      _ = 3 := by simp [phi3]
  let φ : ℤ[X] →+* (ZMod 3)[X] := Polynomial.mapRingHom (Int.castRingHom (ZMod 3))
  have hφQ : φ Q = X ^ (2 * 3 ^ (k - 1)) := by
    change ((phi3 k).comp (X + 1)).map (Int.castRingHom (ZMod 3)) = _
    simp only [phi3, add_comp, pow_comp, X_comp, one_comp, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    rw [pow_mul', zmod3_poly_add_one_pow_three_pow]
    linear_combination (X ^ (3 ^ (k - 1)) + 1) * zmod3_three_poly_eq_zero
  have hφmul : φ A₁ * φ B₁ = X ^ (2 * 3 ^ (k - 1)) := by rw [← map_mul, ← hQ, hφQ]
  have hX1_deg : (X + 1 : ℤ[X]).natDegree = 1 := by simp
  have hcomp_deg : ∀ P : ℤ[X], (P.comp (X + 1)).natDegree = P.natDegree := fun P ↦ by
    rw [natDegree_comp, hX1_deg, mul_one]
  have hcomp_lc : ∀ P : ℤ[X], IsUnit P.leadingCoeff → IsUnit (P.comp (X + 1)).leadingCoeff := by
    intro P hPu
    have hm : (X + 1 : ℤ[X]).Monic := by simpa using monic_X_add_C (1 : ℤ)
    have hlc_eq : (P.comp (X + 1)).leadingCoeff = P.leadingCoeff := by
      rw [leadingCoeff_comp (by omega), hm.leadingCoeff, one_pow, mul_one]
    rwa [hlc_eq]
  have hmap_deg : ∀ P : ℤ[X], IsUnit P.leadingCoeff → (φ P).natDegree = P.natDegree := by
    intro P hPu
    refine le_antisymm natDegree_map_le (le_natDegree_of_ne_zero ?_)
    have hcm : (φ P).coeff P.natDegree = ((P.coeff P.natDegree : ℤ) : ZMod 3) :=
      coeff_map (Int.castRingHom (ZMod 3)) P.natDegree
    rw [hcm, ← leadingCoeff]
    rcases Int.isUnit_iff.mp hPu with h1 | h1 <;> rw [h1] <;> decide
  have hφA₁_deg : (φ A₁).natDegree = A.natDegree :=
    (hmap_deg A₁ (hcomp_lc A hAu)).trans (hcomp_deg A)
  have hφB₁_deg : (φ B₁).natDegree = B.natDegree :=
    (hmap_deg B₁ (hcomp_lc B hBu)).trans (hcomp_deg B)
  have hφA₁_ne : φ A₁ ≠ 0 := by
    intro h0
    have : (φ A₁).natDegree = 0 := by rw [h0, natDegree_zero]
    omega
  have hφB₁_ne : φ B₁ ≠ 0 := by
    intro h0
    have : (φ B₁).natDegree = 0 := by rw [h0, natDegree_zero]
    omega
  have hdeg_sum : (φ A₁).natDegree + (φ B₁).natDegree = 2 * 3 ^ (k - 1) := by
    rw [← natDegree_mul hφA₁_ne hφB₁_ne, hφmul, natDegree_X_pow]
  have hA₁_0 : (φ A₁).eval 0 = 0 := by
    by_contra hne; have := zmod3_eval_zero_of_mul_eq_X_pow hφmul hne; omega
  have hB₁_0 : (φ B₁).eval 0 = 0 := by
    by_contra hne
    have hmul' : φ B₁ * φ A₁ = X ^ (2 * 3 ^ (k - 1)) := by rw [mul_comm]; exact hφmul
    have := zmod3_eval_zero_of_mul_eq_X_pow hmul' hne
    omega
  have hdvd3 : ∀ P : ℤ[X], (φ P).eval 0 = 0 → (3 : ℤ) ∣ P.coeff 0 := by
    intro P hP
    have h0 : ((P.coeff 0 : ℤ) : ZMod 3) = 0 := by
      have h1 : (φ P).coeff 0 = 0 := (coeff_zero_eq_eval_zero (φ P)).trans hP
      have h2 : (φ P).coeff 0 = ((P.coeff 0 : ℤ) : ZMod 3) :=
        coeff_map (Int.castRingHom (ZMod 3)) 0
      rwa [← h2]
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (P.coeff 0) 3).mp h0
    simpa using h
  obtain ⟨a0, ha0⟩ := hdvd3 A₁ hA₁_0
  obtain ⟨b0, hb0⟩ := hdvd3 B₁ hB₁_0
  have hprod : (3 : ℤ) = 9 * (a0 * b0) := by
    have : Q.coeff 0 = A₁.coeff 0 * B₁.coeff 0 := by rw [hQ, mul_coeff_zero]
    rw [hQ0, ha0, hb0] at this; linarith
  generalize a0 * b0 = t at hprod
  omega

private theorem aeval_int_poly_omega_ne_zero {k : ℕ} (hk : 1 ≤ k) {f : ℤ[X]}
    (hf0 : f ≠ 0) (hdeg : f.natDegree < 2 * 3 ^ (k - 1)) :
    Polynomial.aeval (omega k) f ≠ 0 := by
  intro heval
  have hirr_q : Irreducible ((phi3 k).map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (phi3_monic k).isPrimitive).mp (phi3_irreducible_int k)
  have hmon_q : ((phi3 k).map (Int.castRingHom ℚ)).Monic := (phi3_monic k).map _
  have haeval_map : ∀ p : ℤ[X],
      Polynomial.aeval (omega k) (p.map (Int.castRingHom ℚ)) = Polynomial.aeval (omega k) p := by
    intro p
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
    rfl
  have hmin : minpoly ℚ (omega k) = (phi3 k).map (Int.castRingHom ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirr_q
      (by rw [haeval_map]; exact aeval_phi3_omega k hk) hmon_q).symm
  have hdvd : (phi3 k).map (Int.castRingHom ℚ) ∣ f.map (Int.castRingHom ℚ) := by
    rw [← hmin]; exact minpoly.dvd ℚ (omega k) (by rw [haeval_map]; exact heval)
  have hf_map_ne : f.map (Int.castRingHom ℚ) ≠ 0 := fun h0 ↦ hf0 <|
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h0)
  have hle := Polynomial.natDegree_le_of_dvd hdvd hf_map_ne
  rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective, phi3_natDegree k] at hle
  omega

private theorem sum_int_mul_omega_pow_eq_zero_iff {k : ℕ} (hk : 1 ≤ k)
    (c : Fin (2 * 3 ^ (k - 1)) → ℤ) :
    (∑ j : Fin (2 * 3 ^ (k - 1)), (c j : ℂ) * omega k ^ (j : ℕ)) = 0 ↔ ∀ j, c j = 0 := by
  constructor
  · intro hsum
    let f : ℤ[X] := ∑ j : Fin (2 * 3 ^ (k - 1)), C (c j) * X ^ (j : ℕ)
    have hcoeff : ∀ n : ℕ, f.coeff n =
        if h : n < 2 * 3 ^ (k - 1) then c ⟨n, h⟩ else 0 := by
      intro n
      rw [← Polynomial.lcoeff_apply, map_sum]
      by_cases hn : n < 2 * 3 ^ (k - 1)
      · simp only [hn, dite_true]
        rw [Finset.sum_eq_single ⟨n, hn⟩]
        · simp [Polynomial.lcoeff_apply]
        · intro i _ hi
          have hne : n ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h.symm)
          simp [Polynomial.lcoeff_apply, coeff_X_pow, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hn, dite_false]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : n ≠ (i : ℕ) := by omega
        simp [Polynomial.lcoeff_apply, coeff_X_pow, hne]
    have hdeg_lt : f.natDegree < 2 * 3 ^ (k - 1) := by
      by_contra hge
      have hge' : 2 * 3 ^ (k - 1) ≤ f.natDegree := by omega
      have hne0 : f ≠ 0 := by
        intro h0
        rw [h0, natDegree_zero] at hge'
        have hpos : 0 < 2 * 3 ^ (k - 1) := by positivity
        omega
      have hlc : f.coeff f.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hne0
      have hnot : ¬ f.natDegree < 2 * 3 ^ (k - 1) := by omega
      simp only [hcoeff, hnot, dite_false] at hlc
      exact hlc rfl
    have heval : Polynomial.aeval (omega k) f = 0 := by
      simpa [f, map_sum, map_mul, map_pow] using hsum
    have hf0 : f = 0 := by
      by_contra hne
      exact aeval_int_poly_omega_ne_zero hk hne hdeg_lt heval
    intro j
    have hj := hcoeff (j : ℕ)
    simp only [hf0, coeff_zero, j.2, dite_true] at hj
    exact hj.symm
  · intro h0; simp [h0]

private theorem mem_cyclotomicInt_iff_sum {k : ℕ} (hk : 1 ≤ k) {z : ℂ} :
    z ∈ cyclotomicInt k ↔
      ∃ c : Fin (2 * 3 ^ (k - 1)) → ℤ,
        z = ∑ j : Fin (2 * 3 ^ (k - 1)), (c j : ℂ) * omega k ^ (j : ℕ) := by
  let N := 2 * 3 ^ (k - 1)
  let S : Set ℂ := { w | ∃ c : Fin N → ℤ, w = ∑ j : Fin N, (c j : ℂ) * omega k ^ (j : ℕ) }
  have hS_add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S := by
    rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩
    exact ⟨fun j ↦ c₁ j + c₂ j, by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring⟩
  have hS_neg : ∀ x ∈ S, -x ∈ S := by
    rintro _ ⟨c, rfl⟩
    exact ⟨fun j ↦ -c j, by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring⟩
  have hS_zero : (0 : ℂ) ∈ S := ⟨0, by simp⟩
  have hS_one : (1 : ℂ) ∈ S := by
    refine ⟨fun j ↦ if (j : ℕ) = 0 then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single ⟨0, by positivity⟩]
    · simp
    · intro j _ hj; simp [show (j : ℕ) ≠ 0 from fun h ↦ hj (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hS_mul_omega : ∀ x ∈ S, x * omega k ∈ S := by
    rintro _ ⟨c, rfl⟩
    rw [Finset.sum_mul]
    have hterm : ∀ j : Fin N, (c j : ℂ) * omega k ^ (j : ℕ) * omega k ∈ S := by
      intro j
      by_cases hlt : (j : ℕ) + 1 < N
      · refine ⟨fun i ↦ if (i : ℕ) = (j : ℕ) + 1 then c j else 0, ?_⟩
        rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, hlt⟩]
        · simp [pow_succ, mul_assoc]
        · intro i _ hi; simp [show (i : ℕ) ≠ (j : ℕ) + 1 from fun h ↦ hi (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hj : (j : ℕ) + 1 = N := by omega
        have hrel : omega k ^ N = -(omega k ^ (3 ^ (k - 1))) - 1 := by
          have h := aeval_phi3_omega k hk
          simp only [phi3, map_add, map_pow, map_one, aeval_X] at h
          linear_combination h
        have hm_lt : 3 ^ (k - 1) < N := by omega
        refine ⟨fun i ↦ if (i : ℕ) = 3 ^ (k - 1) then -c j else
            if (i : ℕ) = 0 then -c j else 0, ?_⟩
        have hne0 : (⟨3 ^ (k - 1), hm_lt⟩ : Fin N) ≠ ⟨0, by positivity⟩ := fun heq ↦
          absurd (congrArg Fin.val heq) (by positivity)
        have hsum :
            (∑ i : Fin N, ((if (i : ℕ) = 3 ^ (k - 1) then -c j else
                if (i : ℕ) = 0 then -c j else 0 : ℤ) : ℂ) * omega k ^ (i : ℕ)) =
              ((-c j : ℤ) : ℂ) * omega k ^ (3 ^ (k - 1)) + ((-c j : ℤ) : ℂ) * omega k ^ 0 := by
          rw [← Finset.sum_subset (s₁ := {⟨3 ^ (k - 1), hm_lt⟩, ⟨0, by positivity⟩})
            (Finset.subset_univ _), Finset.sum_pair hne0]
          · simp [show (0 : ℕ) ≠ 3 ^ (k - 1) by positivity]
          · intro i _ hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [show (i : ℕ) ≠ 3 ^ (k - 1) from fun h ↦ hi.1 (Fin.ext h),
              show (i : ℕ) ≠ 0 from fun h ↦ hi.2 (Fin.ext h)]
        rw [hsum, pow_zero, mul_one, mul_assoc, ← pow_succ, hj, hrel]; push_cast; ring
    classical
    have hfin : ∀ s : Finset (Fin N),
        (∑ j ∈ s, (c j : ℂ) * omega k ^ (j : ℕ) * omega k) ∈ S := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hS_zero
      | @insert a s ha ih => rw [Finset.sum_insert ha]; exact hS_add _ (hterm a) _ ih
    exact hfin Finset.univ
  have hS_mul_pow : ∀ (x : ℂ), x ∈ S → ∀ m : ℕ, x * omega k ^ m ∈ S := by
    intro x hx m
    induction m with
    | zero => simpa using hx
    | succ m ih => rw [pow_succ, ← mul_assoc]; exact hS_mul_omega _ ih
  have hS_mul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := by
    rintro x hx _ ⟨c, rfl⟩
    rw [Finset.mul_sum]
    classical
    have hfin : ∀ s : Finset (Fin N),
        (∑ j ∈ s, x * ((c j : ℂ) * omega k ^ (j : ℕ))) ∈ S := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hS_zero
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        refine hS_add _ ?_ _ ih
        obtain ⟨d, hd⟩ := hS_mul_pow x hx (a : ℕ)
        refine ⟨fun j ↦ c a * d j, ?_⟩
        calc x * ((c a : ℂ) * omega k ^ (a : ℕ)) = (c a : ℂ) * (x * omega k ^ (a : ℕ)) := by ring
          _ = (c a : ℂ) * ∑ j : Fin N, (d j : ℂ) * omega k ^ (j : ℕ) := by rw [hd]
          _ = ∑ j : Fin N, ((c a * d j : ℤ) : ℂ) * omega k ^ (j : ℕ) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
    exact hfin Finset.univ
  let sub : Subring ℂ :=
    { carrier := S, mul_mem' := fun hx hy ↦ hS_mul _ hx _ hy, one_mem' := hS_one,
      add_mem' := fun hx hy ↦ hS_add _ hx _ hy, zero_mem' := hS_zero,
      neg_mem' := fun hx ↦ hS_neg _ hx }
  constructor
  · intro hz
    have hle : cyclotomicInt k ≤ sub := by
      rw [cyclotomicInt, Subring.closure_le]
      rintro w rfl
      change omega k ∈ S
      simpa using hS_mul_omega 1 hS_one
    exact hle hz
  · rintro ⟨c, rfl⟩
    exact sum_mem fun j _ ↦ mul_mem (intCast_mem (cyclotomicInt k) (c j))
      (pow_mem (omega_mem_cyclotomicInt k) (j : ℕ))

private theorem sum_range_three_mul_omega (m : ℕ) (f : ℕ → ℂ) (K : ℕ) :
    (∑ j ∈ Finset.range (3 * K), f j * omega (m + 2) ^ j) =
      (∑ q ∈ Finset.range K, f (3 * q) * omega (m + 1) ^ q) +
      (∑ q ∈ Finset.range K, f (3 * q + 1) * omega (m + 1) ^ q) * omega (m + 2) +
      (∑ q ∈ Finset.range K, f (3 * q + 2) * omega (m + 1) ^ q) * omega (m + 2) ^ 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hr : 3 * (K + 1) = 3 * K + 3 := by ring
    rw [hr, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ]
    have hp0 : omega (m + 2) ^ (3 * K) = omega (m + 1) ^ K := by
      rw [pow_mul, omega_succ_pow_three]
    have hp1 : omega (m + 2) ^ (3 * K + 1) = omega (m + 1) ^ K * omega (m + 2) := by
      rw [pow_succ, hp0]
    have hp2 : omega (m + 2) ^ (3 * K + 2) = omega (m + 1) ^ K * omega (m + 2) ^ 2 := by
      rw [pow_add, hp0]
    rw [hp0, hp1, hp2]; ring

/-- Every element of `ℤ[ω]` is uniquely of the form `a + b * ω` with `a, b ∈ ℤ`. -/
theorem existsUnique_decomp_cyclotomicInt_one {z : ℂ} (hz : z ∈ cyclotomicInt 1) :
    ∃! p : ℤ × ℤ, z = (p.1 : ℂ) + (p.2 : ℂ) * omega 1 := by
  obtain ⟨c, rfl⟩ := (mem_cyclotomicInt_iff_sum (k := 1) le_rfl).mp hz
  have hsum : (∑ j : Fin (2 * 3 ^ (1 - 1)), (c j : ℂ) * omega 1 ^ (j : ℕ)) =
      (c ⟨0, by norm_num⟩ : ℂ) + (c ⟨1, by norm_num⟩ : ℂ) * omega 1 := by
    change (∑ j : Fin 2, (c j : ℂ) * omega 1 ^ (j : ℕ)) = _
    rw [Fin.sum_univ_two]; simp
  refine ⟨(c ⟨0, by norm_num⟩, c ⟨1, by norm_num⟩), hsum, ?_⟩
  rintro ⟨a, b⟩ hab
  have hd : (∑ j : Fin (2 * 3 ^ (1 - 1)),
      ((if (j : ℕ) = 0 then c ⟨0, by norm_num⟩ - a else c ⟨1, by norm_num⟩ - b : ℤ) : ℂ) *
        omega 1 ^ (j : ℕ)) = 0 := by
    change (∑ j : Fin 2,
      ((if (j : ℕ) = 0 then c ⟨0, by norm_num⟩ - a else c ⟨1, by norm_num⟩ - b : ℤ) : ℂ) *
        omega 1 ^ (j : ℕ)) = 0
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, ite_true, pow_zero, mul_one, Fin.val_one, Nat.one_ne_zero, ite_false,
      pow_one, Int.cast_sub]
    linear_combination hsum.symm + hab
  have hzero := (sum_int_mul_omega_pow_eq_zero_iff (k := 1) le_rfl _).mp hd
  have h0 := hzero ⟨0, by norm_num⟩
  have h1 := hzero ⟨1, by norm_num⟩
  simp only [ite_true, Nat.one_ne_zero, ite_false, sub_eq_zero] at h0 h1
  exact Prod.ext h0.symm h1.symm

/-- Membership in `ℤ[ω]` is equivalent to being of the form `a + b * ω` with `a, b ∈ ℤ`. -/
theorem mem_cyclotomicInt_one_iff {z : ℂ} :
    z ∈ cyclotomicInt 1 ↔ ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * omega 1 := by
  constructor
  · intro hz; obtain ⟨⟨a, b⟩, hab, _⟩ := existsUnique_decomp_cyclotomicInt_one hz; exact ⟨a, b, hab⟩
  · rintro ⟨a, b, rfl⟩
    exact add_mem (intCast_mem (cyclotomicInt 1) a)
      (mul_mem (intCast_mem (cyclotomicInt 1) b) (omega_mem_cyclotomicInt 1))

/-- For `k ≥ 2`, linear combinations `a + b ω_k + c ω_k^2 = 0` with `a, b, c ∈ ℤ[ω_{k-1}]`
force `a = 0`, `b = 0`, `c = 0`. -/
theorem linear_indep_cyclotomicInt {k : ℕ} (hk : 2 ≤ k) {a b c : ℂ}
    (ha : a ∈ cyclotomicInt (k - 1)) (hb : b ∈ cyclotomicInt (k - 1))
    (hc : c ∈ cyclotomicInt (k - 1))
    (hsum : a + b * omega k + c * omega k ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega] at ha hb hc
  obtain ⟨ca, rfl⟩ := (mem_cyclotomicInt_iff_sum (k := m + 1) (by omega)).mp ha
  obtain ⟨cb, rfl⟩ := (mem_cyclotomicInt_iff_sum (k := m + 1) (by omega)).mp hb
  obtain ⟨cc, rfl⟩ := (mem_cyclotomicInt_iff_sum (k := m + 1) (by omega)).mp hc
  let N₁ := 2 * 3 ^ m
  have hN : 2 * 3 ^ (m + 2 - 1) = 3 * N₁ := by
    rw [show m + 2 - 1 = m + 1 by omega, pow_succ]; ring
  let coeffFn : Fin (2 * 3 ^ (m + 2 - 1)) → ℤ := fun j ↦
    have hq : (j : ℕ) / 3 < N₁ := by have := j.2; omega
    match (j : ℕ) % 3 with
    | 0 => ca ⟨(j : ℕ) / 3, hq⟩
    | 1 => cb ⟨(j : ℕ) / 3, hq⟩
    | _ => cc ⟨(j : ℕ) / 3, hq⟩
  let get3 (n : ℕ) : ℂ :=
    if h : n / 3 < N₁ then
      match n % 3 with
      | 0 => (ca ⟨n / 3, h⟩ : ℂ)
      | 1 => (cb ⟨n / 3, h⟩ : ℂ)
      | _ => (cc ⟨n / 3, h⟩ : ℂ)
    else 0
  have htot :
      (∑ j : Fin (2 * 3 ^ (m + 2 - 1)), (coeffFn j : ℂ) * omega (m + 2) ^ (j : ℕ)) = 0 := by
    have hrew : (∑ j : Fin (2 * 3 ^ (m + 2 - 1)), (coeffFn j : ℂ) * omega (m + 2) ^ (j : ℕ)) =
        ∑ j ∈ Finset.range (3 * N₁), get3 j * omega (m + 2) ^ j := by
      rw [← hN, ← Fin.sum_univ_eq_sum_range (fun j ↦ get3 j * omega (m + 2) ^ j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hq : (j : ℕ) / 3 < N₁ := by have := j.2; omega
      simp only [coeffFn, get3, hq, dite_true]
      cases (j : ℕ) % 3 with
      | zero => rfl
      | succ n => cases n <;> rfl
    rw [hrew, sum_range_three_mul_omega]
    have hproj : ∀ (r : Fin 3) (f : Fin N₁ → ℤ),
        (∀ q (hq : q < N₁), get3 (3 * q + r.1) = (f ⟨q, hq⟩ : ℂ)) →
        (∑ q ∈ Finset.range N₁, get3 (3 * q + r.1) * omega (m + 1) ^ q) =
          ∑ q : Fin N₁, (f q : ℂ) * omega (m + 1) ^ (q : ℕ) := by
      intro r f hf
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [hf q.1 q.2]
    have h0 := hproj ⟨0, by norm_num⟩ ca fun q hq ↦ by
      simp [get3, hq]
    have h1 := hproj ⟨1, by norm_num⟩ cb fun q hq ↦ by
      simp [get3, show (3 * q + 1) / 3 = q by omega, show (3 * q + 1) % 3 = 1 by omega, hq]
    have h2 := hproj ⟨2, by norm_num⟩ cc fun q hq ↦ by
      simp [get3, show (3 * q + 2) / 3 = q by omega, show (3 * q + 2) % 3 = 2 by omega, hq]
    simp only [add_zero] at h0
    rw [h0, h1, h2]
    simpa [N₁] using hsum
  have hzero := (sum_int_mul_omega_pow_eq_zero_iff (k := m + 2) (by omega) coeffFn).mp htot
  have hca : ∀ q : Fin N₁, ca q = 0 := fun q ↦ by
    have h := hzero ⟨3 * q.1, by rw [hN]; omega⟩
    simpa [coeffFn, show (3 * q.1) % 3 = 0 by omega, show (3 * q.1) / 3 = q.1 by omega] using h
  have hcb : ∀ q : Fin N₁, cb q = 0 := fun q ↦ by
    have h := hzero ⟨3 * q.1 + 1, by rw [hN]; omega⟩
    simpa [coeffFn, show (3 * q.1 + 1) % 3 = 1 by omega,
      show (3 * q.1 + 1) / 3 = q.1 by omega] using h
  have hcc : ∀ q : Fin N₁, cc q = 0 := fun q ↦ by
    have h := hzero ⟨3 * q.1 + 2, by rw [hN]; omega⟩
    simpa [coeffFn, show (3 * q.1 + 2) % 3 = 2 by omega,
      show (3 * q.1 + 2) / 3 = q.1 by omega] using h
  exact ⟨by simp [hca], by simp [hcb], by simp [hcc]⟩

/-- For `k ≥ 2`, every element of `ℤ[ω_k]` can be written uniquely as
`a + b ω_k + c ω_k^2` with `a, b, c ∈ ℤ[ω_{k-1}]`. -/
theorem existsUnique_decomp_cyclotomicInt_succ {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : z ∈ cyclotomicInt k) :
    ∃! p : cyclotomicInt (k - 1) × cyclotomicInt (k - 1) × cyclotomicInt (k - 1),
      z = (p.1 : ℂ) + (p.2.1 : ℂ) * omega k + (p.2.2 : ℂ) * omega k ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega]
  obtain ⟨c, rfl⟩ := (mem_cyclotomicInt_iff_sum (k := m + 2) (by omega)).mp hz
  let N₁ := 2 * 3 ^ m
  have hN : 2 * 3 ^ (m + 2 - 1) = 3 * N₁ := by
    rw [show m + 2 - 1 = m + 1 by omega, pow_succ]; ring
  let extC (j : ℕ) : ℂ := if h : j < 2 * 3 ^ (m + 2 - 1) then (c ⟨j, h⟩ : ℂ) else 0
  have hextMem : ∀ j, extC j ∈ cyclotomicInt (m + 1) := fun j ↦ by
    dsimp only [extC]
    split_ifs with h
    · exact intCast_mem (cyclotomicInt (m + 1)) (c ⟨j, h⟩)
    · exact zero_mem _
  let a : cyclotomicInt (m + 1) :=
    ⟨∑ q ∈ Finset.range N₁, extC (3 * q) * omega (m + 1) ^ q,
      sum_mem fun q _ ↦ mul_mem (hextMem _) (pow_mem (omega_mem_cyclotomicInt _) _)⟩
  let b : cyclotomicInt (m + 1) :=
    ⟨∑ q ∈ Finset.range N₁, extC (3 * q + 1) * omega (m + 1) ^ q,
      sum_mem fun q _ ↦ mul_mem (hextMem _) (pow_mem (omega_mem_cyclotomicInt _) _)⟩
  let c' : cyclotomicInt (m + 1) :=
    ⟨∑ q ∈ Finset.range N₁, extC (3 * q + 2) * omega (m + 1) ^ q,
      sum_mem fun q _ ↦ mul_mem (hextMem _) (pow_mem (omega_mem_cyclotomicInt _) _)⟩
  have hdeq : (∑ j : Fin (2 * 3 ^ (m + 2 - 1)), (c j : ℂ) * omega (m + 2) ^ (j : ℕ)) =
      (a : ℂ) + (b : ℂ) * omega (m + 2) + (c' : ℂ) * omega (m + 2) ^ 2 := by
    have hrew : (∑ j : Fin (2 * 3 ^ (m + 2 - 1)), (c j : ℂ) * omega (m + 2) ^ (j : ℕ)) =
        ∑ j ∈ Finset.range (3 * N₁), extC j * omega (m + 2) ^ j := by
      rw [← hN, ← Fin.sum_univ_eq_sum_range (fun j ↦ extC j * omega (m + 2) ^ j)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [extC]
    rw [hrew]
    exact sum_range_three_mul_omega m extC N₁
  refine ⟨(a, b, c'), hdeq, ?_⟩
  rintro ⟨a', b', c''⟩ h'
  have hdiff : ((a' : ℂ) - (a : ℂ)) + ((b' : ℂ) - (b : ℂ)) * omega (m + 2) +
      ((c'' : ℂ) - (c' : ℂ)) * omega (m + 2) ^ 2 = 0 := by
    linear_combination hdeq - h'
  have ⟨h1, h2, h3⟩ := linear_indep_cyclotomicInt (k := m + 2) (by omega)
    (sub_mem a'.2 a.2) (sub_mem b'.2 b.2) (sub_mem c''.2 c'.2) hdiff
  exact Prod.ext (Subtype.ext (sub_eq_zero.mp h1))
    (Prod.ext (Subtype.ext (sub_eq_zero.mp h2)) (Subtype.ext (sub_eq_zero.mp h3)))

/-! ### Section 2.2: Properties of `ℤ[ω]` (`ssec:propszz`) -/

/-- Equation (`eq:norm`): for `u = a + b ω` with `a, b ∈ ℤ`,
`u† u = a^2 - a b + b^2`. -/
theorem norm_cyclotomicInt_one (a b : ℤ) :
    starRingEnd ℂ ((a : ℂ) + (b : ℂ) * omega 1) * ((a : ℂ) + (b : ℂ) * omega 1) =
      ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℂ) := by
  have h1 := one_add_omega_add_omega_sq
  have h3 := omega_one_pow_three
  simp only [map_add, map_mul, map_intCast, conj_omega_one, Int.cast_add, Int.cast_sub,
    Int.cast_pow, Int.cast_mul]
  linear_combination (a : ℂ) * (b : ℂ) * h1 + (b : ℂ) ^ 2 * h3

/-- Definition 2.3 (`def:lambda`): `λ = 1 - ω ∈ ℂ`. -/
noncomputable def lam : ℂ :=
  1 - omega 1

/-- Unfolding identity `λ = 1 - ω`. -/
theorem lam_eq_one_sub_omega : lam = 1 - omega 1 := by
  rw [lam]

/-- `lam` belongs to `ℤ[ω]`. -/
theorem lam_mem_cyclotomicInt_one : lam ∈ cyclotomicInt 1 :=
  sub_mem (one_mem _) (omega_mem_cyclotomicInt 1)

/-- `lam` belongs to `ℤ[ω_k]` for all `k ≥ 1`. -/
theorem lam_mem_cyclotomicInt {k : ℕ} (hk : 1 ≤ k) : lam ∈ cyclotomicInt k :=
  cyclotomicInt_mono hk lam_mem_cyclotomicInt_one

/-- `lamInt` is `λ = 1 - ω` as an element of the subring `ℤ[ω]`. -/
noncomputable def lamInt : cyclotomicInt 1 :=
  ⟨lam, lam_mem_cyclotomicInt_one⟩

/-- Coercion of `lamInt` to `ℂ` is `lam`. -/
@[simp]
theorem coe_lamInt : (lamInt : ℂ) = lam := by
  rw [lamInt]

/-- `λ† λ = 3`. -/
theorem conj_lam_mul_lam : starRingEnd ℂ lam * lam = 3 := by
  simpa [lam, sub_eq_add_neg] using norm_cyclotomicInt_one 1 (-1)

/-- `λ^2 = -3 ω`. -/
theorem lam_sq : lam ^ 2 = -3 * omega 1 := by
  have h1 := one_add_omega_add_omega_sq
  unfold lam; linear_combination h1

/-- `3 = -λ^2 ω^2`. -/
theorem three_eq_neg_lam_sq_mul_omega_sq : (3 : ℂ) = -(lam ^ 2 * omega 1 ^ 2) := by
  have hsq := lam_sq
  have h3 := omega_one_pow_three
  linear_combination omega 1 ^ 2 * hsq - 3 * h3

/-- `λ ≠ 0`. -/
@[simp]
theorem lam_ne_zero : lam ≠ 0 := by
  intro h
  have h3 := conj_lam_mul_lam
  rw [h, mul_zero] at h3; norm_num at h3

/-- Ring congruence modulo `v` in a commutative ring `R`: `u ≡_v u'` iff `∃ r, u - u' = r * v`. -/
def RingModEq {R : Type*} [CommRing R] (v u u' : R) : Prop :=
  ∃ r : R, u - u' = r * v

/-- Characterization of `RingModEq v u u'`. -/
theorem ringModEq_iff {R : Type*} [CommRing R] {v u u' : R} :
    RingModEq v u u' ↔ ∃ r : R, u - u' = r * v :=
  Iff.rfl

/-- `RingModEq v u u'` holds iff `u` and `u'` have the same image in `R ⧸ Ideal.span {v}`. -/
theorem ringModEq_iff_mk_eq {R : Type*} [CommRing R] (v u u' : R) :
    RingModEq v u u' ↔
      Ideal.Quotient.mk (Ideal.span {v}) u = Ideal.Quotient.mk (Ideal.span {v}) u' := by
  rw [RingModEq, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, by rw [hr, mul_comm]⟩, fun ⟨r, hr⟩ ↦ ⟨r, by rw [hr, mul_comm]⟩⟩

/-- Coordinate extraction `ℤ[ω] → ℤ × ℤ` returning the unique `(a, b)` with `u = a + b ω`. -/
noncomputable def coordsOne (u : cyclotomicInt 1) : ℤ × ℤ :=
  (existsUnique_decomp_cyclotomicInt_one u.2).choose

/-- Specification of `coordsOne`: `(u : ℂ) = (coordsOne u).1 + (coordsOne u).2 * ω`. -/
theorem coordsOne_spec (u : cyclotomicInt 1) :
    (u : ℂ) = ((coordsOne u).1 : ℂ) + ((coordsOne u).2 : ℂ) * omega 1 :=
  (existsUnique_decomp_cyclotomicInt_one u.2).choose_spec.1

/-- Uniqueness of `coordsOne`: if `(u : ℂ) = a + b ω`, then `coordsOne u = (a, b)`. -/
theorem coordsOne_eq {u : cyclotomicInt 1} {a b : ℤ}
    (h : (u : ℂ) = (a : ℂ) + (b : ℂ) * omega 1) :
    coordsOne u = (a, b) :=
  ((existsUnique_decomp_cyclotomicInt_one u.2).choose_spec.2 (a, b) h).symm

/-- Construct an element of `ℤ[ω]` from `(a, b) : ℤ × ℤ` as `a + b ω`. -/
noncomputable def mkOne (a b : ℤ) : cyclotomicInt 1 :=
  ⟨(a : ℂ) + (b : ℂ) * omega 1, mem_cyclotomicInt_one_iff.mpr ⟨a, b, rfl⟩⟩

/-- `coordsOne (mkOne a b) = (a, b)`. -/
@[simp]
theorem coordsOne_mkOne (a b : ℤ) : coordsOne (mkOne a b) = (a, b) :=
  coordsOne_eq rfl

/-- `mkOne (coordsOne u).1 (coordsOne u).2 = u`. -/
@[simp]
theorem mkOne_coordsOne (u : cyclotomicInt 1) :
    mkOne (coordsOne u).1 (coordsOne u).2 = u :=
  Subtype.ext (coordsOne_spec u).symm

/-- `mkOne` is additive. -/
theorem mkOne_add (a₁ b₁ a₂ b₂ : ℤ) :
    mkOne a₁ b₁ + mkOne a₂ b₂ = mkOne (a₁ + a₂) (b₁ + b₂) := by
  apply Subtype.ext
  change ((a₁ : ℂ) + (b₁ : ℂ) * omega 1) + ((a₂ : ℂ) + (b₂ : ℂ) * omega 1) =
    (((a₁ + a₂ : ℤ) : ℂ) + ((b₁ + b₂ : ℤ) : ℂ) * omega 1)
  push_cast; ring

/-- `mkOne` multiplication formula using `ω^2 = -1 - ω`. -/
theorem mkOne_mul (a₁ b₁ a₂ b₂ : ℤ) :
    mkOne a₁ b₁ * mkOne a₂ b₂ = mkOne (a₁ * a₂ - b₁ * b₂) (a₁ * b₂ + b₁ * a₂ - b₁ * b₂) := by
  apply Subtype.ext
  change ((a₁ : ℂ) + (b₁ : ℂ) * omega 1) * ((a₂ : ℂ) + (b₂ : ℂ) * omega 1) =
    (((a₁ * a₂ - b₁ * b₂ : ℤ) : ℂ) + ((a₁ * b₂ + b₁ * a₂ - b₁ * b₂ : ℤ) : ℂ) * omega 1)
  have h1 := one_add_omega_add_omega_sq
  push_cast
  linear_combination (b₁ : ℂ) * (b₂ : ℂ) * h1

/-- Reduction homomorphism `ℤ[ω] →+* ZMod 3` sending `a + b ω ↦ a + b (mod 3)`. -/
noncomputable def modLamHom : cyclotomicInt 1 →+* ZMod 3 where
  toFun u := ((coordsOne u).1 + (coordsOne u).2 : ℤ)
  map_one' := by simp [coordsOne_eq (u := 1) (a := 1) (b := 0) (by simp)]
  map_mul' u v := by
    obtain ⟨a₁, b₁, rfl⟩ : ∃ a b, u = mkOne a b := ⟨_, _, (mkOne_coordsOne u).symm⟩
    obtain ⟨a₂, b₂, rfl⟩ : ∃ a b, v = mkOne a b := ⟨_, _, (mkOne_coordsOne v).symm⟩
    rw [mkOne_mul, coordsOne_mkOne, coordsOne_mkOne, coordsOne_mkOne]
    have h3 : (3 : ZMod 3) = 0 := by decide
    push_cast; linear_combination -(b₁ : ZMod 3) * (b₂ : ZMod 3) * h3
  map_zero' := by simp [coordsOne_eq (u := 0) (a := 0) (b := 0) (by simp)]
  map_add' u v := by
    obtain ⟨a₁, b₁, rfl⟩ : ∃ a b, u = mkOne a b := ⟨_, _, (mkOne_coordsOne u).symm⟩
    obtain ⟨a₂, b₂, rfl⟩ : ∃ a b, v = mkOne a b := ⟨_, _, (mkOne_coordsOne v).symm⟩
    rw [mkOne_add, coordsOne_mkOne, coordsOne_mkOne, coordsOne_mkOne]
    push_cast; ring

/-- Explicit characterization of `RingModEq lamInt u 0`: `3 ∣ a + b` where `u = a + b ω`. -/
theorem modLamHom_eq_zero_iff (u : cyclotomicInt 1) :
    modLamHom u = 0 ↔ u ∈ Ideal.span ({lamInt} : Set (cyclotomicInt 1)) := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, u = mkOne a b := ⟨_, _, (mkOne_coordsOne u).symm⟩
  rw [Ideal.mem_span_singleton]
  have hmod : modLamHom (mkOne a b) = ((a + b : ℤ) : ZMod 3) := by simp [modLamHom]
  rw [hmod, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hlam : lamInt = mkOne 1 (-1) := Subtype.ext (by simp [lamInt, lam, mkOne, sub_eq_add_neg])
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨mkOne (2 * q - b) q, ?_⟩
    rw [hlam, mkOne_mul]; congr 1 <;> omega
  · rintro ⟨r, hr⟩
    obtain ⟨c, d, rfl⟩ : ∃ c d, r = mkOne c d := ⟨_, _, (mkOne_coordsOne r).symm⟩
    rw [hlam, mkOne_mul] at hr
    have hcd := congrArg coordsOne hr
    simp only [coordsOne_mkOne, Prod.mk.injEq] at hcd
    exact ⟨d, by omega⟩

/-- Proposition 2.4 (`prop:zzetamod`), second item: `ℤ[ω] / (λ) ≃+* ℤ/(3)`. -/
noncomputable def quotLamRingEquiv :
    (cyclotomicInt 1 ⧸ Ideal.span ({lamInt} : Set (cyclotomicInt 1))) ≃+* ZMod 3 := by
  have hker : RingHom.ker modLamHom = Ideal.span ({lamInt} : Set (cyclotomicInt 1)) := by
    ext u; exact modLamHom_eq_zero_iff u
  have hsurj : Function.Surjective modLamHom := fun x ↦ ⟨mkOne x.val 0, by simp [modLamHom]⟩
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

/-- Additive map `ℤ[ω] →+ ZMod 3 × ZMod 3` sending `a + b ω ↦ (a mod 3, b mod 3)`. -/
noncomputable def modThreeAddHom : cyclotomicInt 1 →+ ZMod 3 × ZMod 3 where
  toFun u := (((coordsOne u).1 : ZMod 3), ((coordsOne u).2 : ZMod 3))
  map_zero' := by simp [coordsOne_eq (u := 0) (a := 0) (b := 0) (by simp)]
  map_add' u v := by
    obtain ⟨a₁, b₁, rfl⟩ : ∃ a b, u = mkOne a b := ⟨_, _, (mkOne_coordsOne u).symm⟩
    obtain ⟨a₂, b₂, rfl⟩ : ∃ a b, v = mkOne a b := ⟨_, _, (mkOne_coordsOne v).symm⟩
    rw [mkOne_add, coordsOne_mkOne, coordsOne_mkOne, coordsOne_mkOne]; ext <;> simp

/-- Kernel characterization of `modThreeAddHom`: `u ∈ (3)` iff `3 ∣ a` and `3 ∣ b`. -/
theorem modThreeAddHom_eq_zero_iff (u : cyclotomicInt 1) :
    modThreeAddHom u = 0 ↔ u ∈ Ideal.span ({(3 : cyclotomicInt 1)} : Set (cyclotomicInt 1)) := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, u = mkOne a b := ⟨_, _, (mkOne_coordsOne u).symm⟩
  rw [Ideal.mem_span_singleton]
  have hmod : modThreeAddHom (mkOne a b) = ((a : ZMod 3), (b : ZMod 3)) := by simp [modThreeAddHom]
  rw [hmod, Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h3 : (3 : cyclotomicInt 1) = mkOne 3 0 :=
    Subtype.ext (by change (3 : ℂ) = ((3 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * omega 1; push_cast; ring)
  constructor
  · rintro ⟨⟨qa, rfl⟩, ⟨qb, rfl⟩⟩
    refine ⟨mkOne qa qb, ?_⟩
    rw [h3, mkOne_mul]
    congr 1 <;> (change (3 : ℤ) * _ = _; ring)
  · rintro ⟨r, hr⟩
    obtain ⟨c, d, rfl⟩ : ∃ c d, r = mkOne c d := ⟨_, _, (mkOne_coordsOne r).symm⟩
    rw [h3, mkOne_mul] at hr
    have hcd := congrArg coordsOne hr
    simp only [coordsOne_mkOne, Prod.mk.injEq] at hcd
    exact ⟨⟨c, by change a = 3 * c; omega⟩, ⟨d, by change b = 3 * d; omega⟩⟩

/-- Proposition 2.4 (`prop:zzetamod`), first item:
`ℤ[ω] / (3) ≃+ ℤ/(3) × ℤ/(3)` (identifying `(a, b)` with `a + b ω mod 3`). -/
noncomputable def quotThreeAddEquiv :
    (cyclotomicInt 1 ⧸ Ideal.span ({(3 : cyclotomicInt 1)} : Set (cyclotomicInt 1))) ≃+
      ZMod 3 × ZMod 3 := by
  let f : (cyclotomicInt 1 ⧸ Ideal.span ({(3 : cyclotomicInt 1)} : Set (cyclotomicInt 1))) →+
      ZMod 3 × ZMod 3 :=
    QuotientAddGroup.lift
      (Ideal.span ({(3 : cyclotomicInt 1)} : Set (cyclotomicInt 1))).toAddSubgroup
      modThreeAddHom (fun u hu ↦ (modThreeAddHom_eq_zero_iff u).mpr hu)
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr ((modThreeAddHom_eq_zero_iff u).mp hq)
  · rintro ⟨x, y⟩
    refine ⟨Ideal.Quotient.mk _ (mkOne x.val y.val), ?_⟩
    change modThreeAddHom (mkOne x.val y.val) = (x, y)
    ext <;> simp [modThreeAddHom]

/-- Complex conjugation as a ring endomorphism of `ℤ[ω_k]`. -/
noncomputable def conjSubring (k : ℕ) : cyclotomicInt k →+* cyclotomicInt k where
  toFun u := ⟨starRingEnd ℂ (u : ℂ), conj_mem_cyclotomicInt u.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- Coercion of `conjSubring k u` to `ℂ` is `starRingEnd ℂ u`. -/
@[simp]
theorem coe_conjSubring (k : ℕ) (u : cyclotomicInt k) :
    ((conjSubring k u : cyclotomicInt k) : ℂ) = starRingEnd ℂ (u : ℂ) := by
  rw [conjSubring]; rfl

/-- Proposition 2.5 (`prop:residues`): for any `u ∈ ℤ[ω]`, either `u† u ≡_λ 0` or
`u† u ≡_λ 1`. -/
theorem conj_mul_mod_lam (u : cyclotomicInt 1) :
    RingModEq lamInt (conjSubring 1 u * u) 0 ∨ RingModEq lamInt (conjSubring 1 u * u) 1 := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, u = mkOne a b := ⟨_, _, (mkOne_coordsOne u).symm⟩
  have hnorm : conjSubring 1 (mkOne a b) * mkOne a b = mkOne (a ^ 2 - a * b + b ^ 2) 0 :=
    Subtype.ext (by simpa [conjSubring, mkOne] using norm_cyclotomicInt_one a b)
  have hiff : ∀ c : cyclotomicInt 1, RingModEq lamInt (conjSubring 1 (mkOne a b) * mkOne a b) c ↔
      modLamHom (conjSubring 1 (mkOne a b) * mkOne a b - c) = 0 := fun c ↦ by
    rw [ringModEq_iff_mk_eq, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
      ← modLamHom_eq_zero_iff]
  rw [hiff 0, hiff 1, sub_zero, map_sub, map_one, hnorm]
  have hval : modLamHom (mkOne (a ^ 2 - a * b + b ^ 2) 0) = (((a + b : ℤ) : ZMod 3) ^ 2) := by
    simp only [modLamHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, coordsOne_mkOne,
      add_zero]
    have h3 : (3 : ZMod 3) = 0 := by decide
    push_cast; linear_combination -(a : ZMod 3) * (b : ZMod 3) * h3
  rw [hval, sub_eq_zero]
  generalize ((a + b : ℤ) : ZMod 3) = r
  fin_cases r <;> decide

/-- `omegaInt` is `ω = omega 1` as an element of `ℤ[ω]`. -/
noncomputable def omegaInt : cyclotomicInt 1 :=
  ⟨omega 1, omega_mem_cyclotomicInt 1⟩

/-- Coercion of `omegaInt` to `ℂ` is `omega 1`. -/
@[simp]
theorem coe_omegaInt : (omegaInt : ℂ) = omega 1 := by
  rw [omegaInt]

/-- Proposition 2.6 (`prop:residuesquares`): for `u ∈ ℤ[ω]`, `u ≢_λ 0` if and only if
`u ≡_3 ±ω^x` for some `x ∈ {0, 1, 2}`. -/
theorem not_mod_lam_zero_iff_mod_three (u : cyclotomicInt 1) :
    ¬ RingModEq lamInt u 0 ↔
      ∃ (s : Bool) (x : Fin 3),
        RingModEq (3 : cyclotomicInt 1) u
          ((if s then (1 : cyclotomicInt 1) else -1) * omegaInt ^ (x : ℕ)) := by
  have hlam : RingModEq lamInt u 0 ↔ modLamHom u = 0 := by
    rw [ringModEq_iff_mk_eq, map_zero, Ideal.Quotient.eq_zero_iff_mem, ← modLamHom_eq_zero_iff]
  have hthree : ∀ v : cyclotomicInt 1,
      RingModEq (3 : cyclotomicInt 1) u v ↔ modThreeAddHom u = modThreeAddHom v := fun v ↦ by
    rw [ringModEq_iff_mk_eq, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
      ← modThreeAddHom_eq_zero_iff, map_sub, sub_eq_zero]
  rw [hlam]; simp_rw [hthree]
  obtain ⟨a, b, rfl⟩ : ∃ a b, u = mkOne a b := ⟨_, _, (mkOne_coordsOne u).symm⟩
  have hml : modLamHom (mkOne a b) = (a : ZMod 3) + (b : ZMod 3) := by simp [modLamHom]
  have hm3 : modThreeAddHom (mkOne a b) = ((a : ZMod 3), (b : ZMod 3)) := by simp [modThreeAddHom]
  rw [hml, hm3]
  have h1 : (1 : cyclotomicInt 1) = mkOne 1 0 := Subtype.ext (by simp [mkOne])
  have hm1 : (-1 : cyclotomicInt 1) = mkOne (-1) 0 := Subtype.ext (by simp [mkOne])
  have hom1 : (omegaInt : cyclotomicInt 1) = mkOne 0 1 := Subtype.ext (by simp [omegaInt, mkOne])
  have hom2 : (omegaInt ^ 2 : cyclotomicInt 1) = mkOne (-1) (-1) := Subtype.ext (by
    have hsq := one_add_omega_add_omega_sq
    simp only [omegaInt, mkOne, Subring.coe_pow, Int.cast_neg, Int.cast_one]
    linear_combination hsq)
  have hneg : ∀ c d : ℤ, (-mkOne c d : cyclotomicInt 1) = mkOne (-c) (-d) := fun c d ↦
    Subtype.ext (by simp [mkOne]; ring)
  have heval : ∀ (s : Bool) (x : Fin 3),
      modThreeAddHom ((if s then (1 : cyclotomicInt 1) else -1) * omegaInt ^ (x : ℕ)) =
        match s, x with
        | true, ⟨0, _⟩ => (1, 0)
        | true, ⟨1, _⟩ => (0, 1)
        | true, ⟨2, _⟩ => (2, 2)
        | false, ⟨0, _⟩ => (2, 0)
        | false, ⟨1, _⟩ => (0, 2)
        | false, ⟨2, _⟩ => (1, 1) := by
    intro s x
    cases s <;> fin_cases x
    · simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one,
        hm1, modThreeAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coordsOne_mkOne]
      decide
    · simp only [Bool.false_eq_true, ↓reduceIte, pow_one, neg_one_mul,
        hom1, hneg, modThreeAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coordsOne_mkOne]
      decide
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul,
        hom2, hneg, modThreeAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coordsOne_mkOne]
      decide
    · simp only [↓reduceIte, pow_zero, mul_one]
      rw [h1]
      simp only [modThreeAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coordsOne_mkOne]
      decide
    · simp only [↓reduceIte, pow_one, one_mul,
        hom1, modThreeAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coordsOne_mkOne]
      decide
    · simp only [↓reduceIte, one_mul,
        hom2, modThreeAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coordsOne_mkOne]
      decide
  simp_rw [heval]
  generalize (a : ZMod 3) = ra
  generalize (b : ZMod 3) = rb
  fin_cases ra <;> fin_cases rb <;> decide

/-! ### Section 2.3: Denominators (`ssec:denoms`) -/

/-- Definition 2.7 (`def:localized`): the localized ring
`ℤ[1/3, ω_k] = { u / 3^ℓ | u ∈ ℤ[ω_k], ℓ ∈ ℕ }`, realized as a `Subring ℂ`. -/
noncomputable def localizedCyclotomic (k : ℕ) : Subring ℂ where
  carrier := { z : ℂ | ∃ u ∈ cyclotomicInt k, ∃ ℓ : ℕ, z = u / (3 : ℂ) ^ ℓ }
  zero_mem' := ⟨0, zero_mem _, 0, by simp⟩
  one_mem' := ⟨1, one_mem _, 0, by simp⟩
  neg_mem' := by rintro z ⟨u, hu, ℓ, rfl⟩; exact ⟨-u, neg_mem hu, ℓ, by rw [neg_div]⟩
  add_mem' := by
    rintro z₁ z₂ ⟨u₁, hu₁, ℓ₁, rfl⟩ ⟨u₂, hu₂, ℓ₂, rfl⟩
    have h3m : (3 : ℂ) ∈ cyclotomicInt k := by
      simp
    refine ⟨u₁ * (3 : ℂ) ^ ℓ₂ + u₂ * (3 : ℂ) ^ ℓ₁,
      add_mem (mul_mem hu₁ (pow_mem h3m _)) (mul_mem hu₂ (pow_mem h3m _)), ℓ₁ + ℓ₂, ?_⟩
    have h1 : (3 : ℂ) ^ ℓ₁ ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2 : (3 : ℂ) ^ ℓ₂ ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [pow_add]; field_simp [h1, h2]
  mul_mem' := by
    rintro z₁ z₂ ⟨u₁, hu₁, ℓ₁, rfl⟩ ⟨u₂, hu₂, ℓ₂, rfl⟩
    exact ⟨u₁ * u₂, mul_mem hu₁ hu₂, ℓ₁ + ℓ₂, by rw [pow_add, div_mul_div_comm]⟩

/-- Membership in `localizedCyclotomic k` matches Definition 2.7 verbatim. -/
theorem mem_localizedCyclotomic_iff {k : ℕ} {z : ℂ} :
    z ∈ localizedCyclotomic k ↔ ∃ u ∈ cyclotomicInt k, ∃ ℓ : ℕ, z = u / (3 : ℂ) ^ ℓ :=
  Iff.rfl

/-- `cyclotomicInt k ≤ localizedCyclotomic k`. -/
theorem cyclotomicInt_le_localizedCyclotomic (k : ℕ) :
    cyclotomicInt k ≤ localizedCyclotomic k :=
  fun u hu ↦ ⟨u, hu, 0, by simp⟩

/-- `1 / 3 ∈ localizedCyclotomic k`. -/
theorem one_div_three_mem_localizedCyclotomic (k : ℕ) :
    (1 / 3 : ℂ) ∈ localizedCyclotomic k :=
  ⟨1, one_mem _, 1, by simp⟩

/-- `omega k ∈ localizedCyclotomic k`. -/
theorem omega_mem_localizedCyclotomic (k : ℕ) :
    omega k ∈ localizedCyclotomic k :=
  cyclotomicInt_le_localizedCyclotomic k (omega_mem_cyclotomicInt k)

/-- `localizedCyclotomic k` is the smallest unital subring of `ℂ` containing `1/3` and `ω_k`. -/
theorem localizedCyclotomic_eq_closure (k : ℕ) :
    localizedCyclotomic k = Subring.closure {(1 / 3 : ℂ), omega k} := by
  apply le_antisymm
  · rintro z ⟨u, hu, ℓ, rfl⟩
    have hsub : cyclotomicInt k ≤ Subring.closure {(1 / 3 : ℂ), omega k} :=
      Subring.closure_le.mpr (by rintro x rfl; exact Subring.subset_closure (by simp))
    have h13 : (1 / 3 : ℂ) ∈ Subring.closure {(1 / 3 : ℂ), omega k} :=
      Subring.subset_closure (by simp)
    have hrew : u / (3 : ℂ) ^ ℓ = u * (1 / 3 : ℂ) ^ ℓ := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    rw [hrew]
    exact mul_mem (hsub hu) (pow_mem h13 ℓ)
  · rw [Subring.closure_le]
    rintro x (rfl | rfl)
    · exact one_div_three_mem_localizedCyclotomic k
    · exact omega_mem_localizedCyclotomic k

/-- `localizedCyclotomic k` is closed under complex conjugation. -/
theorem conj_mem_localizedCyclotomic {k : ℕ} {z : ℂ} (hz : z ∈ localizedCyclotomic k) :
    starRingEnd ℂ z ∈ localizedCyclotomic k := by
  obtain ⟨u, hu, ℓ, rfl⟩ := hz
  refine ⟨starRingEnd ℂ u, conj_mem_cyclotomicInt hu, ℓ, ?_⟩
  simp [map_div₀, map_pow, map_ofNat]

/-- For `k ≤ m`, `localizedCyclotomic k ≤ localizedCyclotomic m`. -/
theorem localizedCyclotomic_mono {k m : ℕ} (hkm : k ≤ m) :
    localizedCyclotomic k ≤ localizedCyclotomic m := by
  rintro z ⟨u, hu, ℓ, rfl⟩
  exact ⟨u, cyclotomicInt_mono hkm hu, ℓ, rfl⟩

/-- `1 / λ ∈ ℤ[1/3, ω_k]` for `k ≥ 1`. -/
theorem inv_lam_mem_localizedCyclotomic {k : ℕ} (hk : 1 ≤ k) :
    lam⁻¹ ∈ localizedCyclotomic k := by
  have h1 : lam⁻¹ = starRingEnd ℂ lam / (3 : ℂ) ^ 1 := by
    have h3 := conj_lam_mul_lam
    rw [pow_one]; field_simp [lam_ne_zero]; linear_combination h3.symm
  rw [h1]
  exact ⟨starRingEnd ℂ lam, conj_mem_cyclotomicInt (lam_mem_cyclotomicInt hk), 1, rfl⟩

/-- Localization by powers of `3` equals localization by powers of `λ` (for `k ≥ 1`). -/
theorem mem_localizedCyclotomic_iff_lam {k : ℕ} (hk : 1 ≤ k) {z : ℂ} :
    z ∈ localizedCyclotomic k ↔ ∃ u ∈ cyclotomicInt k, ∃ ℓ : ℕ, z = u / lam ^ ℓ := by
  constructor
  · rintro ⟨u, hu, ℓ, rfl⟩
    refine ⟨u * (-omega 1) ^ ℓ,
      mul_mem hu (pow_mem (neg_mem (cyclotomicInt_mono hk (omega_mem_cyclotomicInt 1))) ℓ),
      2 * ℓ, ?_⟩
    have h3 := three_eq_neg_lam_sq_mul_omega_sq
    have hw3 := omega_one_pow_three
    have h3ne : (3 : ℂ) ^ ℓ ≠ 0 := pow_ne_zero _ (by norm_num)
    have hlne : lam ^ (2 * ℓ) ≠ 0 := pow_ne_zero _ lam_ne_zero
    rw [div_eq_div_iff h3ne hlne]
    calc u * lam ^ (2 * ℓ)
        = u * (lam ^ 2 * omega 1 ^ 3) ^ ℓ := by rw [hw3, mul_one, ← pow_mul]
      _ = u * (-omega 1 * -(lam ^ 2 * omega 1 ^ 2)) ^ ℓ := by congr 1; congr 1; ring
      _ = u * (-omega 1) ^ ℓ * (3 : ℂ) ^ ℓ := by rw [mul_pow, mul_assoc, ← h3]
  · rintro ⟨u, hu, ℓ, rfl⟩
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_mem (cyclotomicInt_le_localizedCyclotomic k hu)
      (pow_mem (inv_lam_mem_localizedCyclotomic hk) ℓ)

/-- For `k ≥ 2`, linear combinations `a + b ω_k + c ω_k^2 = 0` with `a, b, c ∈ ℤ[1/3, ω_{k-1}]`
force `a = 0`, `b = 0`, `c = 0`. -/
theorem linear_indep_localizedCyclotomic {k : ℕ} (hk : 2 ≤ k) {a b c : ℂ}
    (ha : a ∈ localizedCyclotomic (k - 1)) (hb : b ∈ localizedCyclotomic (k - 1))
    (hc : c ∈ localizedCyclotomic (k - 1))
    (hsum : a + b * omega k + c * omega k ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨ua, hua, ℓa, rfl⟩ := ha
  obtain ⟨ub, hub, ℓb, rfl⟩ := hb
  obtain ⟨uc, huc, ℓc, rfl⟩ := hc
  let L := max ℓa (max ℓb ℓc)
  have h3ne : ∀ m : ℕ, (3 : ℂ) ^ m ≠ 0 := fun m ↦ pow_ne_zero m (by norm_num)
  have hdiv : ∀ (u : ℂ) (ℓ : ℕ), ℓ ≤ L →
      (3 : ℂ) ^ L * (u / (3 : ℂ) ^ ℓ) = u * (3 : ℂ) ^ (L - ℓ) := fun u ℓ hle ↦ by
    rw [show (3 : ℂ) ^ L = (3 : ℂ) ^ ℓ * (3 : ℂ) ^ (L - ℓ) by
      rw [← pow_add, Nat.add_sub_of_le hle]]
    field_simp [h3ne ℓ]
  have hmul : (ua * (3 : ℂ) ^ (L - ℓa)) + (ub * (3 : ℂ) ^ (L - ℓb)) * omega k +
      (uc * (3 : ℂ) ^ (L - ℓc)) * omega k ^ 2 = 0 := by
    have hscale : (3 : ℂ) ^ L * (ua / 3 ^ ℓa + ub / 3 ^ ℓb * omega k +
        uc / 3 ^ ℓc * omega k ^ 2) = 0 := by rw [hsum, mul_zero]
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, hdiv ua ℓa (le_max_left _ _),
      hdiv ub ℓb (le_trans (le_max_left _ _) (le_max_right _ _)),
      hdiv uc ℓc (le_trans (le_max_right _ _) (le_max_right _ _))] at hscale
    exact hscale
  have h3m : (3 : ℂ) ∈ cyclotomicInt (k - 1) := by
    simp
  have ⟨h1, h2, h3⟩ := linear_indep_cyclotomicInt hk (mul_mem hua (pow_mem h3m _))
    (mul_mem hub (pow_mem h3m _)) (mul_mem huc (pow_mem h3m _)) hmul
  exact ⟨by simp [(mul_eq_zero.mp h1).resolve_right (h3ne _)],
    by simp [(mul_eq_zero.mp h2).resolve_right (h3ne _)],
    by simp [(mul_eq_zero.mp h3).resolve_right (h3ne _)]⟩

/-- For `k ≥ 2`, every element of `ℤ[1/3, ω_k]` can be uniquely written as
`a + b ω_k + c ω_k^2` with `a, b, c ∈ ℤ[1/3, ω_{k-1}]`. -/
theorem existsUnique_decomp_localizedCyclotomic {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : z ∈ localizedCyclotomic k) :
    ∃! p : localizedCyclotomic (k - 1) × localizedCyclotomic (k - 1) ×
        localizedCyclotomic (k - 1),
      z = (p.1 : ℂ) + (p.2.1 : ℂ) * omega k + (p.2.2 : ℂ) * omega k ^ 2 := by
  obtain ⟨u, hu, ℓ, rfl⟩ := hz
  obtain ⟨⟨a, b, c⟩, hu_eq, _⟩ := existsUnique_decomp_cyclotomicInt_succ hk hu
  let a' : localizedCyclotomic (k - 1) := ⟨(a : ℂ) / (3 : ℂ) ^ ℓ, ⟨a, a.2, ℓ, rfl⟩⟩
  let b' : localizedCyclotomic (k - 1) := ⟨(b : ℂ) / (3 : ℂ) ^ ℓ, ⟨b, b.2, ℓ, rfl⟩⟩
  let c' : localizedCyclotomic (k - 1) := ⟨(c : ℂ) / (3 : ℂ) ^ ℓ, ⟨c, c.2, ℓ, rfl⟩⟩
  have h1 : u / (3 : ℂ) ^ ℓ = (a' : ℂ) + (b' : ℂ) * omega k + (c' : ℂ) * omega k ^ 2 := by
    change u / (3 : ℂ) ^ ℓ = (a : ℂ) / 3 ^ ℓ + (b : ℂ) / 3 ^ ℓ * omega k +
      (c : ℂ) / 3 ^ ℓ * omega k ^ 2
    rw [hu_eq]; ring
  refine ⟨(a', b', c'), h1, ?_⟩
  rintro ⟨a₂, b₂, c₂⟩ h₂
  have hdiff : ((a₂ : ℂ) - (a' : ℂ)) + ((b₂ : ℂ) - (b' : ℂ)) * omega k +
      ((c₂ : ℂ) - (c' : ℂ)) * omega k ^ 2 = 0 := by linear_combination h1 - h₂
  have ⟨hA, hB, hC⟩ := linear_indep_localizedCyclotomic hk
    (sub_mem a₂.2 a'.2) (sub_mem b₂.2 b'.2) (sub_mem c₂.2 c'.2) hdiff
  exact Prod.ext (Subtype.ext (sub_eq_zero.mp hA))
    (Prod.ext (Subtype.ext (sub_eq_zero.mp hB)) (Subtype.ext (sub_eq_zero.mp hC)))

/-- If `a, b, c ∈ ℤ[1/3, ω_{k-1}]` and `a + b ω_k + c ω_k^2 ∈ ℤ[ω_k]` (`k ≥ 2`), then
`a, b, c ∈ ℤ[ω_{k-1}]`. -/
theorem decomp_mem_cyclotomicInt {k : ℕ} (hk : 2 ≤ k) {a b c : ℂ}
    (ha : a ∈ localizedCyclotomic (k - 1)) (hb : b ∈ localizedCyclotomic (k - 1))
    (hc : c ∈ localizedCyclotomic (k - 1))
    (hsum : a + b * omega k + c * omega k ^ 2 ∈ cyclotomicInt k) :
    a ∈ cyclotomicInt (k - 1) ∧ b ∈ cyclotomicInt (k - 1) ∧ c ∈ cyclotomicInt (k - 1) := by
  obtain ⟨⟨a', b', c'⟩, heq, _⟩ := existsUnique_decomp_cyclotomicInt_succ hk hsum
  have hdiff : (a - (a' : ℂ)) + (b - (b' : ℂ)) * omega k +
      (c - (c' : ℂ)) * omega k ^ 2 = 0 := by linear_combination heq
  have ⟨h1, h2, h3⟩ := linear_indep_localizedCyclotomic hk
    (sub_mem ha (cyclotomicInt_le_localizedCyclotomic _ a'.2))
    (sub_mem hb (cyclotomicInt_le_localizedCyclotomic _ b'.2))
    (sub_mem hc (cyclotomicInt_le_localizedCyclotomic _ c'.2)) hdiff
  rw [sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3]
  exact ⟨a'.2, b'.2, c'.2⟩

/-- Definition 2.8 (`def:lde`): `ℓ` is a `λ`-denominator exponent of `v` over `ℤ[ω_k]` iff
`v = u / λ^ℓ` for some `u ∈ ℤ[ω_k]`. -/
def IsDenomExp (k : ℕ) (v : ℂ) (ℓ : ℕ) : Prop :=
  ∃ u ∈ cyclotomicInt k, v = u / lam ^ ℓ

/-- Characterization of `IsDenomExp`. -/
theorem isDenomExp_iff {k : ℕ} {v : ℂ} {ℓ : ℕ} :
    IsDenomExp k v ℓ ↔ ∃ u ∈ cyclotomicInt k, v = u / lam ^ ℓ :=
  Iff.rfl

/-- Equivalent characterization of `IsDenomExp`: `λ^ℓ * v ∈ ℤ[ω_k]`. -/
theorem isDenomExp_iff_mul_mem {k : ℕ} {v : ℂ} {ℓ : ℕ} :
    IsDenomExp k v ℓ ↔ lam ^ ℓ * v ∈ cyclotomicInt k := by
  have hl : lam ^ ℓ ≠ 0 := pow_ne_zero ℓ lam_ne_zero
  exact ⟨fun ⟨u, hu, h⟩ ↦ by rwa [h, mul_div_cancel₀ _ hl],
    fun h ↦ ⟨lam ^ ℓ * v, h, by rw [mul_div_cancel_left₀ _ hl]⟩⟩

/-- Monotonicity of `λ`-denominator exponents: if `ℓ ≤ ℓ'` and `k ≥ 1`, then
`IsDenomExp k v ℓ → IsDenomExp k v ℓ'`. -/
theorem IsDenomExp.mono {k : ℕ} (hk : 1 ≤ k) {v : ℂ} {ℓ ℓ' : ℕ}
    (h : IsDenomExp k v ℓ) (hle : ℓ ≤ ℓ') : IsDenomExp k v ℓ' := by
  rw [isDenomExp_iff_mul_mem] at h ⊢
  rw [show lam ^ ℓ' = lam ^ (ℓ' - ℓ) * lam ^ ℓ by rw [← pow_add, Nat.sub_add_cancel hle], mul_assoc]
  exact mul_mem (pow_mem (lam_mem_cyclotomicInt hk) _) h

/-- Every element of `ℤ[1/3, ω_k]` (`k ≥ 1`) has some `λ`-denominator exponent. -/
theorem exists_isDenomExp {k : ℕ} (hk : 1 ≤ k) {v : ℂ} (hv : v ∈ localizedCyclotomic k) :
    ∃ ℓ : ℕ, IsDenomExp k v ℓ := by
  obtain ⟨u, hu, ℓ, h⟩ := (mem_localizedCyclotomic_iff_lam hk).mp hv
  exact ⟨ℓ, u, hu, h⟩

/-- Definition 2.8 (`def:lde`): the least `λ`-denominator exponent `lde(v)` of `v ∈ ℂ` over
`ℤ[ω_k]`. -/
noncomputable def lde (k : ℕ) (v : ℂ) : ℕ :=
  sInf { ℓ : ℕ | IsDenomExp k v ℓ }

/-- `lde k v` is a `λ`-denominator exponent of `v ∈ ℤ[1/3, ω_k]` (`k ≥ 1`). -/
theorem isDenomExp_lde {k : ℕ} (hk : 1 ≤ k) {v : ℂ} (hv : v ∈ localizedCyclotomic k) :
    IsDenomExp k v (lde k v) :=
  let ⟨ℓ, hℓ⟩ := exists_isDenomExp hk hv
  Nat.sInf_mem (s := { ℓ : ℕ | IsDenomExp k v ℓ }) ⟨ℓ, hℓ⟩

/-- Minimality of `lde k v`: `lde k v ≤ ℓ` for every `λ`-denominator exponent `ℓ` of `v`. -/
theorem lde_le {k : ℕ} {v : ℂ} {ℓ : ℕ} (h : IsDenomExp k v ℓ) : lde k v ≤ ℓ :=
  Nat.sInf_le h

/-- `lde k v = 0` iff `v ∈ ℤ[ω_k]` (for `v ∈ ℤ[1/3, ω_k]`, `k ≥ 1`). -/
theorem lde_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) {v : ℂ} (hv : v ∈ localizedCyclotomic k) :
    lde k v = 0 ↔ v ∈ cyclotomicInt k := by
  constructor
  · intro h0
    have h := isDenomExp_lde hk hv
    rw [h0, isDenomExp_iff_mul_mem, pow_zero, one_mul] at h; exact h
  · intro hv0
    exact Nat.eq_zero_of_le_zero (lde_le (isDenomExp_iff_mul_mem.mpr (by simpa using hv0)))

/-- `IsVecDenomExp k v ℓ`: `ℓ` is a `λ`-denominator exponent of every entry of `v : ι → ℂ`. -/
def IsVecDenomExp {ι : Type*} (k : ℕ) (v : ι → ℂ) (ℓ : ℕ) : Prop :=
  ∀ i, IsDenomExp k (v i) ℓ

/-- Characterization of `IsVecDenomExp`. -/
theorem isVecDenomExp_iff {ι : Type*} {k : ℕ} {v : ι → ℂ} {ℓ : ℕ} :
    IsVecDenomExp k v ℓ ↔ ∀ i, IsDenomExp k (v i) ℓ :=
  Iff.rfl

/-- Least `λ`-denominator exponent `lde(v)` of a vector `v : ι → ℂ`. -/
noncomputable def vecLde {ι : Type*} (k : ℕ) (v : ι → ℂ) : ℕ :=
  sInf { ℓ : ℕ | IsVecDenomExp k v ℓ }

/-- Every finite vector with entries in `ℤ[1/3, ω_k]` (`k ≥ 1`) has a `λ`-denominator exponent. -/
theorem exists_isVecDenomExp {ι : Type*} [Finite ι] {k : ℕ} (hk : 1 ≤ k) {v : ι → ℂ}
    (hv : ∀ i, v i ∈ localizedCyclotomic k) :
    ∃ ℓ : ℕ, IsVecDenomExp k v ℓ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  exact ⟨Finset.univ.sup (fun i ↦ lde k (v i)), fun i ↦
    (isDenomExp_lde hk (hv i)).mono hk
      (Finset.le_sup (f := fun j ↦ lde k (v j)) (Finset.mem_univ i))⟩

/-- `vecLde k v` is a `λ`-denominator exponent of `v`. -/
theorem isVecDenomExp_vecLde {ι : Type*} [Finite ι] {k : ℕ} (hk : 1 ≤ k) {v : ι → ℂ}
    (hv : ∀ i, v i ∈ localizedCyclotomic k) :
    IsVecDenomExp k v (vecLde k v) :=
  let ⟨ℓ, hℓ⟩ := exists_isVecDenomExp hk hv
  Nat.sInf_mem (s := { ℓ : ℕ | IsVecDenomExp k v ℓ }) ⟨ℓ, hℓ⟩

/-- Minimality of `vecLde k v`. -/
theorem vecLde_le {ι : Type*} {k : ℕ} {v : ι → ℂ} {ℓ : ℕ} (h : IsVecDenomExp k v ℓ) :
    vecLde k v ≤ ℓ :=
  Nat.sInf_le h

/-- `IsMatDenomExp k M ℓ`: `ℓ` is a `λ`-denominator exponent of every entry of `M`. -/
def IsMatDenomExp {m n : Type*} (k : ℕ) (M : Matrix m n ℂ) (ℓ : ℕ) : Prop :=
  ∀ i j, IsDenomExp k (M i j) ℓ

/-- Characterization of `IsMatDenomExp`. -/
theorem isMatDenomExp_iff {m n : Type*} {k : ℕ} {M : Matrix m n ℂ} {ℓ : ℕ} :
    IsMatDenomExp k M ℓ ↔ ∀ i j, IsDenomExp k (M i j) ℓ :=
  Iff.rfl

/-- Least `λ`-denominator exponent `lde(M)` of a matrix `M`. -/
noncomputable def matLde {m n : Type*} (k : ℕ) (M : Matrix m n ℂ) : ℕ :=
  sInf { ℓ : ℕ | IsMatDenomExp k M ℓ }

/-- Every finite matrix with entries in `ℤ[1/3, ω_k]` (`k ≥ 1`) has a `λ`-denominator exponent. -/
theorem exists_isMatDenomExp {m n : Type*} [Finite m] [Finite n] {k : ℕ} (hk : 1 ≤ k)
    {M : Matrix m n ℂ} (hM : ∀ i j, M i j ∈ localizedCyclotomic k) :
    ∃ ℓ : ℕ, IsMatDenomExp k M ℓ := by
  classical
  have : Fintype m := Fintype.ofFinite m
  have : Fintype n := Fintype.ofFinite n
  exact ⟨Finset.univ.sup (fun p : m × n ↦ lde k (M p.1 p.2)), fun i j ↦
    (isDenomExp_lde hk (hM i j)).mono hk
      (Finset.le_sup (f := fun p : m × n ↦ lde k (M p.1 p.2)) (Finset.mem_univ (i, j)))⟩

/-- `matLde k M` is a `λ`-denominator exponent of `M`. -/
theorem isMatDenomExp_matLde {m n : Type*} [Finite m] [Finite n] {k : ℕ} (hk : 1 ≤ k)
    {M : Matrix m n ℂ} (hM : ∀ i j, M i j ∈ localizedCyclotomic k) :
    IsMatDenomExp k M (matLde k M) :=
  let ⟨ℓ, hℓ⟩ := exists_isMatDenomExp hk hM
  Nat.sInf_mem (s := { ℓ : ℕ | IsMatDenomExp k M ℓ }) ⟨ℓ, hℓ⟩

/-- Minimality of `matLde k M`. -/
theorem matLde_le {m n : Type*} {k : ℕ} {M : Matrix m n ℂ} {ℓ : ℕ} (h : IsMatDenomExp k M ℓ) :
    matLde k M ≤ ℓ :=
  Nat.sInf_le h

/-- `IsDenomExp` is closed under addition with a shared exponent. -/
theorem IsDenomExp.add {k : ℕ} {u v : ℂ} {ℓ : ℕ}
    (hu : IsDenomExp k u ℓ) (hv : IsDenomExp k v ℓ) : IsDenomExp k (u + v) ℓ := by
  rw [isDenomExp_iff_mul_mem] at hu hv ⊢; rw [mul_add]; exact add_mem hu hv

/-- `IsDenomExp` is closed under finite sums with a shared exponent. -/
theorem isDenomExp_sum {ι : Type*} {k : ℕ} (s : Finset ι) {f : ι → ℂ} {ℓ : ℕ}
    (hf : ∀ i ∈ s, IsDenomExp k (f i) ℓ) : IsDenomExp k (∑ i ∈ s, f i) ℓ := by
  rw [isDenomExp_iff_mul_mem, Finset.mul_sum]
  exact sum_mem fun i hi ↦ isDenomExp_iff_mul_mem.mp (hf i hi)

/-- `IsDenomExp` under multiplication adds exponents. -/
theorem IsDenomExp.mul {k : ℕ} {u v : ℂ} {ℓ₁ ℓ₂ : ℕ}
    (hu : IsDenomExp k u ℓ₁) (hv : IsDenomExp k v ℓ₂) : IsDenomExp k (u * v) (ℓ₁ + ℓ₂) := by
  rw [isDenomExp_iff_mul_mem] at hu hv ⊢
  rw [show lam ^ (ℓ₁ + ℓ₂) * (u * v) = (lam ^ ℓ₁ * u) * (lam ^ ℓ₂ * v) by rw [pow_add]; ring]
  exact mul_mem hu hv

/-- `IsDenomExp` is preserved under complex conjugation for `k ≥ 1`. -/
theorem IsDenomExp.conj {k : ℕ} (hk : 1 ≤ k) {v : ℂ} {ℓ : ℕ}
    (hv : IsDenomExp k v ℓ) : IsDenomExp k (starRingEnd ℂ v) ℓ := by
  rw [isDenomExp_iff_mul_mem] at hv ⊢
  have hrel : lam = -omega 1 * starRingEnd ℂ lam := by
    have h3 := omega_one_pow_three
    simp only [lam, map_sub, map_one, conj_omega_one]
    linear_combination -h3
  have hpow : lam ^ ℓ * starRingEnd ℂ v = (-omega 1) ^ ℓ * starRingEnd ℂ (lam ^ ℓ * v) := by
    rw [map_mul, map_pow, ← mul_assoc, ← mul_pow, ← hrel]
  rw [hpow]
  exact mul_mem (pow_mem (neg_mem (cyclotomicInt_mono hk (omega_mem_cyclotomicInt 1))) ℓ)
    (conj_mem_cyclotomicInt hv)

/-- Conjugating a matrix preserves `matLde` for `k ≥ 1`. -/
theorem matLde_conjTranspose {m n : Type*} [Finite m] [Finite n] {k : ℕ} (hk : 1 ≤ k)
    {M : Matrix m n ℂ} (hM : ∀ i j, M i j ∈ localizedCyclotomic k) :
    matLde k Mᴴ = matLde k M := by
  have hMh : ∀ i j, Mᴴ i j ∈ localizedCyclotomic k :=
    fun i j ↦ conj_mem_localizedCyclotomic (hM j i)
  apply le_antisymm
  · exact matLde_le fun i j ↦ (isMatDenomExp_matLde hk hM j i).conj hk
  · exact matLde_le fun i j ↦ by simpa using (isMatDenomExp_matLde hk hMh j i).conj hk

/-! ### Section 2.4: The Group `U_n(ℤ[1/3, ω_k])` (`ssec:unzk`) -/

/-- Definition 2.9 (`def:unitarygroup`): the group `U_n(ℤ[1/3, ω_k])` of `n × n` unitary matrices
with entries in `ℤ[1/3, ω_k]`, realized as a `Subgroup` of `Matrix.unitaryGroup (Fin n) ℂ`. -/
noncomputable def unitaryCyclotomic (n k : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n) ℂ) where
  carrier := { U | ∀ i j, (U : Matrix (Fin n) (Fin n) ℂ) i j ∈ localizedCyclotomic k }
  one_mem' i j := by
    change (1 : Matrix (Fin n) (Fin n) ℂ) i j ∈ localizedCyclotomic k
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  mul_mem' {U V} hU hV i j := by
    change ((U : Matrix (Fin n) (Fin n) ℂ) * (V : Matrix (Fin n) (Fin n) ℂ)) i j ∈
      localizedCyclotomic k
    rw [Matrix.mul_apply]
    exact sum_mem fun r _ ↦ mul_mem (hU i r) (hV r j)
  inv_mem' {U} hU i j := by
    have hinv : ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := rfl
    rw [hinv, Matrix.conjTranspose_apply]
    exact conj_mem_localizedCyclotomic (hU j i)

/-- Membership characterization for `unitaryCyclotomic`. -/
theorem mem_unitaryCyclotomic_iff {n k : ℕ} {U : Matrix.unitaryGroup (Fin n) ℂ} :
    U ∈ unitaryCyclotomic n k ↔
      ∀ i j, (U : Matrix (Fin n) (Fin n) ℂ) i j ∈ localizedCyclotomic k :=
  Iff.rfl

/-- Membership predicate for an unbundled `n × n` matrix to belong to `U_n(ℤ[1/3, ω_k])`. -/
def MemUnitaryCyclotomic (n k : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ ∀ i j, U i j ∈ localizedCyclotomic k

/-- Characterization of `MemUnitaryCyclotomic`. -/
theorem memUnitaryCyclotomic_iff_and {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} :
    MemUnitaryCyclotomic n k U ↔
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ ∀ i j, U i j ∈ localizedCyclotomic k :=
  Iff.rfl

/-- Equivalence between `MemUnitaryCyclotomic` and membership in `unitaryCyclotomic`. -/
theorem memUnitaryCyclotomic_iff {n k : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} :
    MemUnitaryCyclotomic n k U ↔
      ∃ hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ, (⟨U, hU⟩ : Matrix.unitaryGroup (Fin n) ℂ) ∈
        unitaryCyclotomic n k :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Definition 2.9 (`def:unitarygroup`): the collection `U(ℤ[1/3, ω_k])` of all unitary matrices
of any finite dimension `n` with entries in `ℤ[1/3, ω_k]`. -/
def AllUnitaryCyclotomic (k : ℕ) : Set (Σ n : ℕ, Matrix.unitaryGroup (Fin n) ℂ) :=
  { p | p.2 ∈ unitaryCyclotomic p.1 k }

/-- Membership characterization for `AllUnitaryCyclotomic`. -/
theorem mem_allUnitaryCyclotomic_iff {k : ℕ} {p : Σ n : ℕ, Matrix.unitaryGroup (Fin n) ℂ} :
    p ∈ AllUnitaryCyclotomic k ↔ p.2 ∈ unitaryCyclotomic p.1 k :=
  Iff.rfl

end Papers.arxiv_2405_08136
