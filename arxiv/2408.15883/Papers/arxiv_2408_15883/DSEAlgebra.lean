module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Gerald V. Dunne, Karen
   Yeats, "Tree-tubings and the combinatorics of resurgent Dyson-Schwinger equations",
   arXiv:2408.15883, https://arxiv.org/abs/2408.15883, DOI: https://doi.org/10.4171/AIHPD/215.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Rat.Init
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mellin Transform Laurent Series and Bivariate Dyson--Schwinger Algebra

Formalizes Sections 1--2 (and the linearity remark of Section 3.2) of `arXiv:2408.15883v3`
(`resurgent_tubings.tex`, Eq. (1), Remark 2.1, polynomiality, and operator linearity) under
standard Lean axioms:

1. **Mellin-transform Laurent series & Remark 2.1**: `mellinLaurent`, `yukawaMellinLaurent`,
   $F(\rho) \rho (2 - \rho) = 1$, conformal symmetry (`yukawaMellin_conformal_symm`,
   `yukawaMellin_conformal_ratFunc`), and `R`-linearity (`mellinLaurent_add`, `mellinLaurent_smul`).
2. **Bivariate DSE Eq. (1), uniqueness & polynomiality**: `IsXPowDivisible`, `dseApply` paired
   with $(e^{L\rho} - 1) F(\rho)$ (`coeff_dseApply_eq_laurent`), `R`-linearity of `dseApply`
   (`dseApply_add`, `dseApply_smul`, `dseApply_sum`), unique solution `dseSolution` of
   `IsDSESolution`, polynomiality in `c` (`MvPolynomial ℕ ℚ`), low-order coefficients, and
   non-additivity of `dseSolution` in `c` (`dseSolution_not_additive_in_c`).

## Source correspondence

- `resurgent_tubings.tex` (`arXiv:2408.15883v3`):
  - Eq. (1) `\label{DSE k=1 s=-2}` & Laurent pairing: `mellinLaurent`, `dseApply`,
    `coeff_dseApply_eq_laurent`, `IsDSESolution`, `existsUnique_dseSolution`,
    `coeff_dseSolution_eq_eval_mvPoly`.
  - Remark 2.1: `yukawaMellinLaurent`, `yukawaMellinLaurent_mul_denom`,
    `yukawaMellin_conformal_symm`, `yukawaMellin_conformal_ratFunc`.
  - Section 3.2 (finite sums & linearity of the DSE operator): `mellinLaurent_add`,
    `mellinLaurent_smul`, `dseApply_add`, `dseApply_smul`, `dseApply_sum`, and
    `dseSolution_not_additive_in_c`.
-/

public section

namespace Papers.arxiv_2408_15883

open Finset PowerSeries
open scoped BigOperators

/-! ### 1. Mellin Transform Laurent Series and Remark 2.1 -/

section MellinLaurent

variable {R : Type*} [CommRing R]

/-- Formal Laurent series $F(\rho) = \sum_{i \ge 0} c_i \rho^{i - 1}$ with a simple pole at the
origin associated to a coefficient sequence `c : ℕ → R`. -/
noncomputable def mellinLaurent (c : ℕ → R) : LaurentSeries R :=
  HahnSeries.single (-1 : ℤ) (1 : R) * HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk c)

/-- Definitional characterization of `mellinLaurent`. -/
theorem mellinLaurent_def (c : ℕ → R) :
    mellinLaurent c =
      HahnSeries.single (-1 : ℤ) (1 : R) * HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk c) := by
  rfl

private theorem coeff_ofPowerSeries_int (f : PowerSeries R) (z : ℤ) :
    (HahnSeries.ofPowerSeries ℤ R f).coeff z =
      if 0 ≤ z then PowerSeries.coeff z.toNat f else 0 := by
  split_ifs with hz
  · conv_lhs => rw [← Int.toNat_of_nonneg hz]
    exact HahnSeries.ofPowerSeries_apply_coeff f z.toNat
  · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
    rintro ⟨n, _, hne⟩; have : (n : ℤ) = z := hne; omega

/-- Exact Laurent coefficients `[ρ^k] F(ρ)` of `mellinLaurent c`. -/
@[simp]
theorem coeff_mellinLaurent (c : ℕ → R) (k : ℤ) :
    (mellinLaurent c).coeff k = if (-1 : ℤ) ≤ k then c (k + 1).toNat else 0 := by
  rw [mellinLaurent_def, HahnSeries.coeff_single_mul, one_mul,
    show k - (-1 : ℤ) = k + 1 by ring, coeff_ofPowerSeries_int]
  split_ifs with h1 h2 h2
  · exact PowerSeries.coeff_mk _ _
  · omega
  · omega
  · rfl

/-- Coefficient `[ρ^{i - 1}] F(ρ) = c i` for `i : ℕ`. -/
theorem coeff_mellinLaurent_sub_one (c : ℕ → R) (i : ℕ) :
    (mellinLaurent c).coeff ((i : ℤ) - 1) = c i := by
  rw [coeff_mellinLaurent, ite_eq_left_iff.mpr (by omega),
    show ((i : ℤ) - 1 + 1).toNat = i by omega]

/-- Coefficient `[ρ^k] F(ρ) = 0` for `k < -1`. -/
theorem coeff_mellinLaurent_lt_neg_one (c : ℕ → R) {k : ℤ} (hk : k < -1) :
    (mellinLaurent c).coeff k = 0 := by
  rw [coeff_mellinLaurent, ite_eq_right_iff.mpr (by omega)]

/-- Section 3.2: `mellinLaurent` is additive in the coefficient sequence `c`. -/
theorem mellinLaurent_add (c₁ c₂ : ℕ → R) :
    mellinLaurent (c₁ + c₂) = mellinLaurent c₁ + mellinLaurent c₂ := by
  ext k
  rw [HahnSeries.coeff_add, coeff_mellinLaurent, coeff_mellinLaurent, coeff_mellinLaurent]
  split_ifs <;> simp

/-- Section 3.2: `mellinLaurent` is `R`-homogeneous in the coefficient sequence `c`. -/
theorem mellinLaurent_smul (r : R) (c : ℕ → R) :
    mellinLaurent (r • c) = r • mellinLaurent c := by
  ext k
  rw [HahnSeries.coeff_smul, coeff_mellinLaurent, coeff_mellinLaurent]
  split_ifs <;> simp

/-- Coefficients $c_i = 2^{-(i+1)}$ of the Yukawa Mellin transform
$F(\rho) = \frac{1}{\rho(2 - \rho)}$. -/
def yukawaMellinCoeff : ℕ → ℚ := fun i ↦ (1 / 2 : ℚ) ^ (i + 1)

/-- Definitional formula for `yukawaMellinCoeff`. -/
@[simp]
theorem yukawaMellinCoeff_apply (i : ℕ) : yukawaMellinCoeff i = (1 / 2 : ℚ) ^ (i + 1) := by rfl

/-- The Yukawa Mellin transform Laurent series
$F(\rho) = \sum_{i \ge 0} 2^{-(i+1)} \rho^{i - 1}$. -/
noncomputable def yukawaMellinLaurent : LaurentSeries ℚ := mellinLaurent yukawaMellinCoeff

/-- Definitional characterization of `yukawaMellinLaurent`. -/
theorem yukawaMellinLaurent_def :
    yukawaMellinLaurent = mellinLaurent yukawaMellinCoeff := by rfl

/-- Remark 2.1 / Example 3.1: `yukawaMellinLaurent` is the multiplicative inverse of
$\rho (2 - \rho)$ in `LaurentSeries ℚ`. -/
theorem yukawaMellinLaurent_mul_denom :
    yukawaMellinLaurent *
      (HahnSeries.single (1 : ℤ) (1 : ℚ) * (2 - HahnSeries.single (1 : ℤ) (1 : ℚ))) = 1 := by
  have hP : HahnSeries.single (1 : ℤ) (1 : ℚ) * (2 - HahnSeries.single (1 : ℤ) (1 : ℚ)) =
      HahnSeries.single (1 : ℤ) (2 : ℚ) - HahnSeries.single (2 : ℤ) (1 : ℚ) := by
    have h2 : (2 : LaurentSeries ℚ) = HahnSeries.single 0 2 := rfl
    rw [mul_sub, h2, HahnSeries.single_mul_single, HahnSeries.single_mul_single]; norm_num
  rw [hP, mul_sub, mul_comm yukawaMellinLaurent (HahnSeries.single 1 2),
    mul_comm yukawaMellinLaurent (HahnSeries.single 2 1)]
  ext k
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
    HahnSeries.coeff_one, yukawaMellinLaurent_def, coeff_mellinLaurent, coeff_mellinLaurent]
  by_cases hk0 : k = 0
  · subst hk0; simp [yukawaMellinCoeff]
  · simp only [hk0, ↓reduceIte]
    rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
    · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; ring
    · exact absurd rfl hk0
    · rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
        show (k - 1 + 1).toNat = (k - 2 + 1).toNat + 1 by omega,
        yukawaMellinCoeff_apply, yukawaMellinCoeff_apply, pow_succ]
      ring

private theorem yukawaMellin_conformal_poly {S : Type*} [CommRing S] (ρ : S) :
    ρ * (2 - ρ) = (2 - ρ) * (2 - (2 - ρ)) := by ring

/-- Remark 2.1: conformal symmetry $F(\rho) = F(2 - \rho)$ of the Yukawa Mellin transform
over `ℚ`. -/
theorem yukawaMellin_conformal_symm (ρ : ℚ) (h0 : ρ ≠ 0) (h2 : ρ ≠ 2) :
    (ρ * (2 - ρ))⁻¹ = ((2 - ρ) * (2 - (2 - ρ)))⁻¹ := by
  have h2' : 2 - ρ ≠ 0 := sub_ne_zero.mpr h2.symm
  have h22 : 2 - (2 - ρ) ≠ 0 := by
    rw [sub_sub_cancel]
    exact h0
  field_simp
  ring

/-- Remark 2.1: conformal symmetry $F(\rho) = F(2 - \rho)$ in `RatFunc ℚ`. -/
theorem yukawaMellin_conformal_ratFunc :
    ((RatFunc.X : RatFunc ℚ) * (2 - RatFunc.X))⁻¹ =
      ((2 - RatFunc.X) * (2 - (2 - RatFunc.X)))⁻¹ := by rw [yukawaMellin_conformal_poly]

end MellinLaurent

/-! ### 2. Bivariate DSE Eq. (1), Divisibility, Uniqueness, and Polynomiality -/

section BivariateDSE

variable {R : Type*} [CommRing R]

/-- The $x^m$-divisibility condition `[x^n L^m] G = 0` whenever `n < m`, satisfied by all
perturbative solutions $G(x, L)$ of Eq. (1) and their multiplicative inverses. -/
def IsXPowDivisible (G : PowerSeries (PowerSeries R)) : Prop :=
  ∀ m n : ℕ, n < m → coeff n (coeff m G) = 0

/-- Definitional characterization of `IsXPowDivisible`. -/
theorem isXPowDivisible_def (G : PowerSeries (PowerSeries R)) :
    IsXPowDivisible G ↔ ∀ m n : ℕ, n < m → coeff n (coeff m G) = 0 := by rfl

/-- The constant series `1` satisfies `IsXPowDivisible`. -/
theorem isXPowDivisible_one : IsXPowDivisible (1 : PowerSeries (PowerSeries R)) := by
  intro m n hnm; rcases m with _ | m <;> simp_all [coeff_one]

/-- Recursive formula for the outer coefficients `[L^k] (Ring.inverse G)` when
`constantCoeff G = 1`. -/
theorem coeff_ringInverse_of_const_one {G : PowerSeries (PowerSeries R)}
    (hG0 : constantCoeff G = 1) (k : ℕ) :
    coeff k (Ring.inverse G) =
      if k = 0 then 1
      else - ∑ p ∈ antidiagonal k with p.2 < k, coeff p.1 G * coeff p.2 (Ring.inverse G) := by
  have hmul : G * Ring.inverse G = 1 :=
    Ring.mul_inverse_cancel G (isUnit_iff_constantCoeff.mpr (hG0.symm ▸ isUnit_one))
  rcases k with _ | k
  · have h0 := congrArg constantCoeff hmul
    rw [map_mul, hG0, one_mul, map_one] at h0
    simpa [coeff_zero_eq_constantCoeff] using h0
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k))]
    have hk := congrArg (coeff (k + 1)) hmul
    rw [coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), coeff_mul] at hk
    have hmem : (0, k + 1) ∈ antidiagonal (k + 1) :=
      HasAntidiagonal.mem_antidiagonal.mpr (zero_add (k + 1))
    rw [← insert_erase hmem, sum_insert (notMem_erase _ _),
      coeff_zero_eq_constantCoeff, hG0, one_mul] at hk
    have herase : (antidiagonal (k + 1)).erase (0, k + 1) =
        (antidiagonal (k + 1)).filter (fun p ↦ p.2 < k + 1) := by
      ext p; rw [mem_erase, mem_filter, HasAntidiagonal.mem_antidiagonal]
      exact ⟨fun ⟨hne, h⟩ ↦ ⟨h, by by_contra hge; exact hne (Prod.ext (by omega) (by omega))⟩,
        fun ⟨h, hlt⟩ ↦ ⟨fun heq ↦ by rw [heq] at hlt; omega, h⟩⟩
    rw [herase] at hk; exact eq_neg_of_add_eq_zero_left hk

/-- If `constantCoeff G = 1` and `IsXPowDivisible G`, then
`IsXPowDivisible (Ring.inverse G)`. -/
theorem isXPowDivisible_ringInverse {G : PowerSeries (PowerSeries R)}
    (hG0 : constantCoeff G = 1) (hG : IsXPowDivisible G) :
    IsXPowDivisible (Ring.inverse G) := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro n hnm; rcases m with _ | m
    · omega
    · rw [coeff_ringInverse_of_const_one hG0 (m + 1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), map_neg, neg_eq_zero,
        map_sum]
      refine sum_eq_zero fun p hp ↦ ?_
      obtain ⟨hsum, hlt⟩ := mem_filter.mp hp
      have hp_sum : p.1 + p.2 = m + 1 := HasAntidiagonal.mem_antidiagonal.mp hsum
      rw [coeff_mul]; refine sum_eq_zero fun q hq ↦ ?_
      have hq_sum : q.1 + q.2 = n := HasAntidiagonal.mem_antidiagonal.mp hq
      rcases show q.1 < p.1 ∨ q.2 < p.2 by omega with hq1 | hq2
      · rw [hG p.1 q.1 hq1, zero_mul]
      · rw [ih p.2 hlt q.2 hq2, mul_zero]

private theorem coeff_ringInverse_agree_up_to {G G' : PowerSeries (PowerSeries R)}
    (hG0 : constantCoeff G = 1) (hG'0 : constantCoeff G' = 1) (N : ℕ)
    (hagree : ∀ k i : ℕ, i ≤ N → coeff i (coeff k G) = coeff i (coeff k G')) :
    ∀ k i : ℕ, i ≤ N →
      coeff i (coeff k (Ring.inverse G)) = coeff i (coeff k (Ring.inverse G')) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i hi; rcases k with _ | k
    · simp [coeff_ringInverse_of_const_one hG0 0, coeff_ringInverse_of_const_one hG'0 0]
    · rw [coeff_ringInverse_of_const_one hG0 (k + 1),
        coeff_ringInverse_of_const_one hG'0 (k + 1)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, map_neg, map_sum]
      congr 1; refine sum_congr rfl fun p hp ↦ ?_
      have hlt : p.2 < k + 1 := (mem_filter.mp hp).2
      rw [coeff_mul, coeff_mul]; refine sum_congr rfl fun q hq ↦ ?_
      have hq_sum : q.1 + q.2 = i := HasAntidiagonal.mem_antidiagonal.mp hq
      rw [hagree p.1 q.1 (by omega), ih p.2 hlt q.2 (by omega)]

/-- Mapping `PowerSeries.map φ` commutes with `Ring.inverse` whenever `constantCoeff G = 1`. -/
theorem map_ringInverse_of_const_one {S : Type*} [CommRing S]
    (φ : PowerSeries R →+* PowerSeries S) {G : PowerSeries (PowerSeries R)}
    (hG0 : constantCoeff G = 1) :
    PowerSeries.map φ (Ring.inverse G) = Ring.inverse (PowerSeries.map φ G) := by
  have hG'0 : constantCoeff (PowerSeries.map φ G) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, hG0, map_one]
  have hunit' : IsUnit (PowerSeries.map φ G) :=
    isUnit_iff_constantCoeff.mpr (hG'0.symm ▸ isUnit_one)
  have hmul : PowerSeries.map φ G * PowerSeries.map φ (Ring.inverse G) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel G
      (isUnit_iff_constantCoeff.mpr (hG0.symm ▸ isUnit_one)), map_one]
  calc PowerSeries.map φ (Ring.inverse G)
      = (Ring.inverse (PowerSeries.map φ G) * PowerSeries.map φ G) *
          PowerSeries.map φ (Ring.inverse G) := by
        rw [Ring.inverse_mul_cancel _ hunit', one_mul]
    _ = Ring.inverse (PowerSeries.map φ G) *
          (PowerSeries.map φ G * PowerSeries.map φ (Ring.inverse G)) := mul_assoc _ _ _
    _ = Ring.inverse (PowerSeries.map φ G) := by rw [hmul, mul_one]

section DSEAlgebra

variable [Algebra ℚ R]

/-- The formal DSE pairing $H(x, \partial_\rho) \big((e^{L\rho} - 1) F(\rho)\big)\big|_{\rho=0}$
acting on `H : PowerSeries (PowerSeries R)` with $x$-divisibility truncation. -/
noncomputable def dseApply (c : ℕ → R) (H : PowerSeries (PowerSeries R)) :
    PowerSeries (PowerSeries R) :=
  PowerSeries.mk fun k ↦ if k = 0 then 0 else PowerSeries.mk fun n ↦
    algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
      ∑ m ∈ Finset.Icc (k - 1) n,
        ((m.factorial : ℕ) : R) * coeff n (coeff m H) * c (m + 1 - k)

/-- Constant coefficient `[L^0] (dseApply c H) = 0`. -/
@[simp]
theorem coeff_zero_dseApply (c : ℕ → R) (H : PowerSeries (PowerSeries R)) :
    coeff 0 (dseApply c H) = 0 := by simp [dseApply]

/-- Constant coefficient `constantCoeff (dseApply c H) = 0`. -/
@[simp]
theorem constantCoeff_dseApply (c : ℕ → R) (H : PowerSeries (PowerSeries R)) :
    constantCoeff (dseApply c H) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_zero_dseApply]

/-- Formula for `[L^k] (dseApply c H)` when `k ≠ 0`. -/
theorem coeff_dseApply_of_pos (c : ℕ → R) (H : PowerSeries (PowerSeries R)) {k : ℕ}
    (hk : k ≠ 0) :
    coeff k (dseApply c H) = PowerSeries.mk fun n ↦
      algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
        ∑ m ∈ Finset.Icc (k - 1) n,
          ((m.factorial : ℕ) : R) * coeff n (coeff m H) * c (m + 1 - k) := by
  rw [dseApply, coeff_mk, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]

/-- Explicit coefficient `[x^n L^k] (dseApply c H)` for `1 ≤ k`. -/
@[simp]
theorem coeff_coeff_dseApply (c : ℕ → R) (H : PowerSeries (PowerSeries R)) {k : ℕ}
    (hk : 1 ≤ k) (n : ℕ) :
    coeff n (coeff k (dseApply c H)) =
      algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
        ∑ m ∈ Finset.Icc (k - 1) n,
          ((m.factorial : ℕ) : R) * coeff n (coeff m H) * c (m + 1 - k) := by
  rw [coeff_dseApply_of_pos c H (by omega), coeff_mk]

/-- Section 3.2: `dseApply` is additive in the Mellin coefficient sequence `c`. -/
theorem dseApply_add (c₁ c₂ : ℕ → R) (H : PowerSeries (PowerSeries R)) :
    dseApply (c₁ + c₂) H = dseApply c₁ H + dseApply c₂ H := by
  ext k n
  rcases k with _ | k
  · simp
  · rw [map_add, map_add, coeff_coeff_dseApply _ _ (Nat.le_add_left 1 k) n,
      coeff_coeff_dseApply _ _ (Nat.le_add_left 1 k) n,
      coeff_coeff_dseApply _ _ (Nat.le_add_left 1 k) n]
    simp only [Pi.add_apply, mul_add, sum_add_distrib]

/-- Section 3.2: `dseApply` is `R`-homogeneous in the Mellin coefficient sequence `c`. -/
theorem dseApply_smul (r : R) (c : ℕ → R) (H : PowerSeries (PowerSeries R)) :
    dseApply (r • c) H = C (C r) * dseApply c H := by
  ext k n
  rcases k with _ | k
  · simp
  · rw [coeff_C_mul, coeff_C_mul, coeff_coeff_dseApply _ _ (Nat.le_add_left 1 k) n,
      coeff_coeff_dseApply _ _ (Nat.le_add_left 1 k) n]
    simp only [mul_sum, Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun m _ ↦ by ring

/-- Section 3.2: `dseApply` distributes over finite sums of Mellin coefficient sequences. -/
theorem dseApply_sum {K : ℕ} (c : Fin K → ℕ → R) (H : PowerSeries (PowerSeries R)) :
    dseApply (fun i ↦ ∑ s : Fin K, c s i) H = ∑ s : Fin K, dseApply (c s) H := by
  ext k n
  rcases k with _ | k
  · simp [map_sum]
  · rw [map_sum, map_sum, coeff_coeff_dseApply _ _ (Nat.le_add_left 1 k) n, mul_sum]
    simp_rw [coeff_coeff_dseApply _ _ (Nat.le_add_left 1 k) n, mul_sum]
    rw [Finset.sum_comm]

/-- The formal power series $e^{L\rho} - 1 = \sum_{k \ge 1} \frac{L^k}{k!} \rho^k$ in
`PowerSeries (PowerSeries R)` (outer variable `ρ`, inner variable `L`). -/
noncomputable def expMinusOneSeries : PowerSeries (PowerSeries R) :=
  PowerSeries.mk fun k ↦ if k = 0 then 0
    else PowerSeries.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * (PowerSeries.X : PowerSeries R) ^ k

/-- The formal product $(e^{L\rho} - 1) F(\rho)$ in `LaurentSeries (PowerSeries R)`. -/
noncomputable def expMinusOneMulMellin (c : ℕ → R) : LaurentSeries (PowerSeries R) :=
  HahnSeries.ofPowerSeries ℤ (PowerSeries R) (expMinusOneSeries (R := R)) *
    mellinLaurent (fun i ↦ PowerSeries.C (c i))

private theorem coeff_expMinusOneSeries (k : ℕ) :
    coeff k (expMinusOneSeries (R := R)) = if k = 0 then 0
      else PowerSeries.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) *
        (PowerSeries.X : PowerSeries R) ^ k :=
  coeff_mk k _

/-- Multiplying $F(\rho)$ by $e^{L\rho} - 1$ cancels the simple pole at $\rho = 0$. -/
theorem coeff_expMinusOneMulMellin_neg (c : ℕ → R) {z : ℤ} (hz : z < 0) :
    (expMinusOneMulMellin c).coeff z = 0 := by
  rw [expMinusOneMulMellin, HahnSeries.coeff_mul]
  refine sum_eq_zero fun p hp ↦ ?_
  obtain ⟨hp1_supp, hp2_supp, hsum⟩ := Finset.mem_antidiagonal.mp hp
  have hp1_c : (HahnSeries.ofPowerSeries ℤ (PowerSeries R) expMinusOneSeries).coeff p.1 ≠ 0 :=
    hp1_supp
  have hp2_c : (mellinLaurent (fun i ↦ PowerSeries.C (c i))).coeff p.2 ≠ 0 := hp2_supp
  rw [coeff_ofPowerSeries_int] at hp1_c; rw [coeff_mellinLaurent] at hp2_c
  have hp1_nn : 0 ≤ p.1 := by
    by_contra h; exact hp1_c (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h)
  have hp1_pos : 1 ≤ p.1 := by
    by_contra h; have h0 : p.1 = 0 := by omega
    rw [h0] at hp1_c; simp [coeff_expMinusOneSeries] at hp1_c
  have hp2_ge : (-1 : ℤ) ≤ p.2 := by
    by_contra h; exact hp2_c (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h)
  omega

/-- Exact Laurent coefficients $[\rho^m] \big((e^{L\rho} - 1) F(\rho)\big)$ for $m \in \mathbb{N}$:
$\sum_{k=1}^{m+1} c_{m+1-k} \frac{L^k}{k!}$. -/
theorem coeff_expMinusOneMulMellin_nat (c : ℕ → R) (m : ℕ) :
    (expMinusOneMulMellin c).coeff (m : ℤ) =
      ∑ k ∈ Finset.Icc 1 (m + 1),
        PowerSeries.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * c (m + 1 - k)) *
          (PowerSeries.X : PowerSeries R) ^ k := by
  let E : LaurentSeries (PowerSeries R) :=
    HahnSeries.ofPowerSeries ℤ (PowerSeries R) (expMinusOneSeries (R := R))
  let F : LaurentSeries (PowerSeries R) := mellinLaurent (fun i ↦ PowerSeries.C (c i))
  change (E * F).coeff (m : ℤ) = _; rw [HahnSeries.coeff_mul]
  let S : Finset (ℤ × ℤ) := (Finset.Icc 1 (m + 1)).image (fun k : ℕ ↦ ((k : ℤ), (m : ℤ) - k))
  have hsub : Finset.antidiagonal E.isPWO_support F.isPWO_support (m : ℤ) ⊆ S := by
    intro ij hij; obtain ⟨hij1, hij2, hsum⟩ := Finset.mem_antidiagonal.mp hij
    have hE : E.coeff ij.1 ≠ 0 := hij1; have hF : F.coeff ij.2 ≠ 0 := hij2
    have h1 : (1 : ℤ) ≤ ij.1 := by
      change (HahnSeries.ofPowerSeries ℤ (PowerSeries R) expMinusOneSeries).coeff ij.1 ≠ 0 at hE
      rw [coeff_ofPowerSeries_int] at hE
      by_cases h0 : 0 ≤ ij.1
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h0 hn), coeff_expMinusOneSeries] at hE
        by_cases hz : ij.1.toNat = 0
        · simp [hz] at hE
        · omega
      · exact absurd (ite_eq_right_iff.mpr (fun hn ↦ absurd hn h0)) hE
    have h2 : (-1 : ℤ) ≤ ij.2 := by
      change (mellinLaurent (fun i ↦ PowerSeries.C (c i))).coeff ij.2 ≠ 0 at hF
      rw [coeff_mellinLaurent] at hF
      by_contra hlt; exact hF (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hlt)
    rw [mem_image]
    exact ⟨ij.1.toNat, mem_Icc.mpr ⟨by omega, by omega⟩, by ext <;> dsimp <;> omega⟩
  have hzero : ∀ ij ∈ S, ij ∉ Finset.antidiagonal E.isPWO_support F.isPWO_support (m : ℤ) →
      E.coeff ij.1 * F.coeff ij.2 = 0 := by
    intro ij hij hnot; obtain ⟨k, _, rfl⟩ := mem_image.mp hij
    rw [Finset.mem_antidiagonal] at hnot
    by_cases hE0 : E.coeff (k : ℤ) = 0
    · rw [hE0, zero_mul]
    · by_cases hF0 : F.coeff ((m : ℤ) - k) = 0
      · rw [hF0, mul_zero]
      · exact absurd ⟨hE0, hF0, by ring⟩ hnot
  rw [sum_subset hsub hzero,
    sum_image (fun k₁ _ k₂ _ heq ↦ by have h1 := congrArg Prod.fst heq; omega)]
  refine sum_congr rfl fun k hk ↦ ?_; obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
  have hE_val : E.coeff (k : ℤ) = PowerSeries.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) *
      (PowerSeries.X : PowerSeries R) ^ k := by
    change (HahnSeries.ofPowerSeries ℤ (PowerSeries R) expMinusOneSeries).coeff (k : ℤ) = _
    rw [HahnSeries.ofPowerSeries_apply_coeff, coeff_expMinusOneSeries,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  have hF_val : F.coeff ((m : ℤ) - k) = PowerSeries.C (c (m + 1 - k)) := by
    change (mellinLaurent (fun i ↦ PowerSeries.C (c i))).coeff ((m : ℤ) - k) = _
    rw [coeff_mellinLaurent, ite_eq_left_iff.mpr (by omega),
      show ((m : ℤ) - (k : ℤ) + 1).toNat = m + 1 - k by omega]
  rw [hE_val, hF_val, mul_right_comm, ← map_mul]

/-- Exact correspondence linking `dseApply c H` to the formal $\rho$-derivatives at $\rho = 0$
of $(e^{L\rho} - 1) F(\rho)$ (`expMinusOneMulMellin c`). -/
theorem coeff_dseApply_eq_laurent (c : ℕ → R) (H : PowerSeries (PowerSeries R)) {k : ℕ}
    (hk : 1 ≤ k) (n : ℕ) :
    coeff n (coeff k (dseApply c H)) =
      ∑ m ∈ Finset.Icc (k - 1) n, ((m.factorial : ℕ) : R) * coeff n (coeff m H) *
        PowerSeries.coeff k ((expMinusOneMulMellin c).coeff (m : ℤ)) := by
  rw [coeff_coeff_dseApply c H hk n, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_; obtain ⟨hm1, _⟩ := mem_Icc.mp hm
  rw [coeff_expMinusOneMulMellin_nat, map_sum]
  have hsingle : ∀ j ∈ Finset.Icc 1 (m + 1), PowerSeries.coeff k (PowerSeries.C
      (algebraMap ℚ R ((j.factorial : ℚ)⁻¹) * c (m + 1 - j)) *
        (PowerSeries.X : PowerSeries R) ^ j) =
      if k = j then algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * c (m + 1 - k) else 0 := fun j _ ↦ by
    rw [PowerSeries.coeff_C_mul_X_pow]; split_ifs with hkj
    · subst hkj; rfl
    · rfl
  have hmem : k ∈ Finset.Icc 1 (m + 1) := mem_Icc.mpr ⟨hk, by omega⟩
  rw [sum_congr rfl hsingle, sum_ite_eq, ite_eq_left_iff.mpr (fun hn ↦ absurd hmem hn)]; ring

/-- Predicate stating that $G(x, L)$ solves the bivariate Dyson--Schwinger equation
$G(x, L) = 1 + s x \, G(x, \partial_\rho)^{-1} \big((e^{L\rho} - 1) F(\rho)\big)\big|_{\rho=0}$
with normalization $[L^0] G = 1$ and $x^m \mid [L^m] G$ (`s = 1` is Eq. (1) of `arXiv:2408.15883v3`;
`s = -1` is the sign-corrected form matching $1 - S_{\mathrm{tube}}(x, L)$). -/
def IsDSESolution (c : ℕ → R) (s : R) (G : PowerSeries (PowerSeries R)) : Prop :=
  constantCoeff G = 1 ∧ IsXPowDivisible G ∧ G = 1 + C (C s * X) * dseApply c (Ring.inverse G)

/-- Definitional characterization of `IsDSESolution`. -/
theorem isDSESolution_def (c : ℕ → R) (s : R) (G : PowerSeries (PowerSeries R)) :
    IsDSESolution c s G ↔
      constantCoeff G = 1 ∧ IsXPowDivisible G ∧
        G = 1 + C (C s * X) * dseApply c (Ring.inverse G) := by rfl

private noncomputable def dseApprox (c : ℕ → R) (s : R) : ℕ → PowerSeries (PowerSeries R)
  | 0 => 1
  | N + 1 => 1 + C (C s * X) * dseApply c (Ring.inverse (dseApprox c s N))

private theorem constantCoeff_dseApprox (c : ℕ → R) (s : R) (N : ℕ) :
    constantCoeff (dseApprox c s N) = 1 := by
  cases N <;> simp [dseApprox]

private theorem coeff_zero_outer_dseApprox (c : ℕ → R) (s : R) (N : ℕ) :
    coeff 0 (dseApprox c s N) = 1 := by
  rw [coeff_zero_eq_constantCoeff, constantCoeff_dseApprox]

private theorem coeff_succ_outer_dseApprox (c : ℕ → R) (s : R) (N k : ℕ) :
    coeff (k + 1) (dseApprox c s (N + 1)) =
      (C s * X) * coeff (k + 1) (dseApply c (Ring.inverse (dseApprox c s N))) := by
  rw [dseApprox, map_add, coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)),
    zero_add, coeff_C_mul]

private theorem isXPowDivisible_dseApprox (c : ℕ → R) (s : R) (N : ℕ) :
    IsXPowDivisible (dseApprox c s N) := by
  induction N with
  | zero => exact isXPowDivisible_one
  | succ N _ =>
    intro m n hnm; rcases m with _ | m
    · omega
    · rw [coeff_succ_outer_dseApprox, mul_assoc, coeff_C_mul]
      rcases n with _ | n
      · simp
      · rw [coeff_succ_X_mul, coeff_coeff_dseApply c _ (by omega) n,
          Finset.Icc_eq_empty (by omega), sum_empty, mul_zero, mul_zero]

private theorem coeff_dseApply_agree_up_to {c : ℕ → R} {H H' : PowerSeries (PowerSeries R)}
    {N : ℕ} (hagree : ∀ m i : ℕ, i ≤ N → coeff i (coeff m H) = coeff i (coeff m H'))
    {k i : ℕ} (hi : i ≤ N) :
    coeff i (coeff k (dseApply c H)) = coeff i (coeff k (dseApply c H')) := by
  rcases k with _ | k
  · simp
  · rw [coeff_coeff_dseApply c H (by omega) i, coeff_coeff_dseApply c H' (by omega) i]
    congr 1; exact sum_congr rfl fun m _ ↦ by rw [hagree m i hi]

private theorem dseApprox_agree (c : ℕ → R) (s : R) (N : ℕ) :
    ∀ k i : ℕ, i ≤ N → coeff i (coeff k (dseApprox c s (N + 1))) =
      coeff i (coeff k (dseApprox c s N)) := by
  induction N with
  | zero =>
    intro k i hi; obtain rfl : i = 0 := by omega
    rcases k with _ | k
    · rw [coeff_zero_outer_dseApprox, coeff_zero_outer_dseApprox]
    · rw [coeff_succ_outer_dseApprox, mul_assoc, coeff_C_mul, coeff_zero_X_mul, mul_zero,
        dseApprox, coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)),
        map_zero]
  | succ N ih =>
    intro k i hi; rcases k with _ | k
    · rw [coeff_zero_outer_dseApprox, coeff_zero_outer_dseApprox]
    · rcases i with _ | i
      · simp [coeff_succ_outer_dseApprox, mul_assoc, coeff_C_mul]
      · rw [coeff_succ_outer_dseApprox, coeff_succ_outer_dseApprox, mul_assoc, mul_assoc,
          coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul]
        congr 1
        refine coeff_dseApply_agree_up_to (N := N) ?_ (by omega)
        exact coeff_ringInverse_agree_up_to (constantCoeff_dseApprox c s (N + 1))
          (constantCoeff_dseApprox c s N) N ih

private theorem dseApprox_agree_le (c : ℕ → R) (s : R) {M N : ℕ} (hMN : M ≤ N) :
    ∀ k i : ℕ, i ≤ M → coeff i (coeff k (dseApprox c s N)) =
      coeff i (coeff k (dseApprox c s M)) := by
  induction N with
  | zero =>
    obtain rfl : M = 0 := by omega
    intro k i _; rfl
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le hMN with rfl | hlt
    · intro k i _; rfl
    · intro k i hi; exact (dseApprox_agree c s N k i (by omega)).trans (ih (by omega) k i hi)

/-- The unique bivariate formal power series solution $G(x, L)$ to the Dyson--Schwinger equation
`IsDSESolution c s G`. -/
noncomputable def dseSolution (c : ℕ → R) (s : R) : PowerSeries (PowerSeries R) :=
  PowerSeries.mk fun k ↦ PowerSeries.mk fun n ↦ coeff n (coeff k (dseApprox c s n))

private theorem coeff_dseSolution_agree_dseApprox (c : ℕ → R) (s : R) {N i : ℕ} (hi : i ≤ N)
    (k : ℕ) : coeff i (coeff k (dseSolution c s)) = coeff i (coeff k (dseApprox c s N)) := by
  rw [dseSolution, coeff_mk, coeff_mk]; exact (dseApprox_agree_le c s hi k i le_rfl).symm

/-- `dseSolution c s` satisfies `IsDSESolution c s`. -/
theorem isDSESolution_dseSolution (c : ℕ → R) (s : R) :
    IsDSESolution c s (dseSolution c s) := by
  have hconst : constantCoeff (dseSolution c s) = 1 := by
    ext n
    rw [← coeff_zero_eq_constantCoeff, coeff_dseSolution_agree_dseApprox c s (N := n) le_rfl 0,
      coeff_zero_outer_dseApprox]
  refine ⟨hconst, ?_, ?_⟩
  · intro m n hnm; rw [dseSolution, coeff_mk, coeff_mk]
    exact isXPowDivisible_dseApprox c s n m n hnm
  · refine PowerSeries.ext fun k ↦ ?_; rcases k with _ | k
    · rw [coeff_zero_eq_constantCoeff, hconst]; simp
    · ext n; rcases n with _ | n
      · rw [coeff_dseSolution_agree_dseApprox c s le_rfl (k + 1), dseApprox, coeff_one,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), map_zero, map_add,
          coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), zero_add,
          coeff_C_mul, mul_assoc, coeff_C_mul, coeff_zero_X_mul, mul_zero]
      · rw [dseSolution, coeff_mk, coeff_mk, coeff_succ_outer_dseApprox,
          map_add, coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)),
          zero_add, coeff_C_mul, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul,
          coeff_succ_X_mul, coeff_succ_X_mul]
        congr 1; refine coeff_dseApply_agree_up_to (N := n) ?_ le_rfl
        exact coeff_ringInverse_agree_up_to (constantCoeff_dseApprox c s n) hconst n
          fun m j hj ↦ (coeff_dseSolution_agree_dseApprox c s hj m).symm

/-- Uniqueness of solutions to `IsDSESolution c s G`. -/
theorem eq_dseSolution_of_isDSESolution {c : ℕ → R} {s : R} {G : PowerSeries (PowerSeries R)}
    (hG : IsDSESolution c s G) : G = dseSolution c s := by
  obtain ⟨hG0, hGdiv, hGeq⟩ := hG; obtain ⟨hS0, hSdiv, hSeq⟩ := isDSESolution_dseSolution c s
  have hmain : ∀ n k : ℕ, coeff n (coeff k G) = coeff n (coeff k (dseSolution c s)) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro k; rcases k with _ | k
      · rw [coeff_zero_eq_constantCoeff, hG0, hS0]
      · rcases n with _ | n
        · rw [hGdiv (k + 1) 0 (Nat.succ_pos k), hSdiv (k + 1) 0 (Nat.succ_pos k)]
        · have h1 := congrArg (coeff (n + 1)) (congrArg (coeff (k + 1)) hGeq)
          have h2 := congrArg (coeff (n + 1)) (congrArg (coeff (k + 1)) hSeq)
          rw [h1, h2]
          simp only [map_add, coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceIte, zero_add]
          rw [coeff_C_mul, coeff_C_mul, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul,
            coeff_succ_X_mul, coeff_succ_X_mul]
          congr 1; refine coeff_dseApply_agree_up_to (N := n) ?_ le_rfl
          exact coeff_ringInverse_agree_up_to hG0 hS0 n fun m j hj ↦ ih j (by omega) m
  ext k n; exact hmain n k

/-- Existence and uniqueness of the formal power series solution to Eq. (1). -/
theorem existsUnique_dseSolution (c : ℕ → R) (s : R) :
    ∃! G : PowerSeries (PowerSeries R), IsDSESolution c s G :=
  ⟨dseSolution c s, isDSESolution_dseSolution c s, fun _ hG ↦ eq_dseSolution_of_isDSESolution hG⟩

/-- Ring-homomorphism naturality of `dseSolution c s`. -/
theorem map_dseSolution {S : Type*} [CommRing S] [Algebra ℚ S] (φ : R →+* S)
    (c : ℕ → R) (s : R) :
    PowerSeries.map (PowerSeries.map φ) (dseSolution c s) =
      dseSolution (fun i ↦ φ (c i)) (φ s) := by
  refine eq_dseSolution_of_isDSESolution ⟨?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff,
      (isDSESolution_dseSolution c s).1, map_one]
  · intro m n hnm
    rw [coeff_map, coeff_map, (isDSESolution_dseSolution c s).2.1 m n hnm, map_zero]
  · have hφ_rat : ∀ q : ℚ, φ (algebraMap ℚ R q) = algebraMap ℚ S q := fun q ↦ by
      have hq_rat : q * (q.den : ℚ) = (q.num : ℚ) := by
        conv_lhs => arg 1; rw [← Rat.num_div_den q]
        exact div_mul_cancel₀ (q.num : ℚ) (Nat.cast_ne_zero.mpr q.den_nz)
      have hq : algebraMap ℚ R q * (q.den : R) = (q.num : R) := by
        rw [← map_natCast (algebraMap ℚ R), ← map_mul, hq_rat, map_intCast]
      have hqS : algebraMap ℚ S q * (q.den : S) = (q.num : S) := by
        rw [← map_natCast (algebraMap ℚ S), ← map_mul, hq_rat, map_intCast]
      have hden_inv : (q.den : S) * algebraMap ℚ S ((q.den : ℚ)⁻¹) = 1 := by
        rw [← map_natCast (algebraMap ℚ S), ← map_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr q.den_nz), map_one]
      have hφ_eq : φ (algebraMap ℚ R q) * (q.den : S) = algebraMap ℚ S q * (q.den : S) := by
        calc φ (algebraMap ℚ R q) * (q.den : S)
            = φ (algebraMap ℚ R q * (q.den : R)) := by rw [map_mul, map_natCast]
          _ = (q.num : S) := by rw [hq, map_intCast]
          _ = algebraMap ℚ S q * (q.den : S) := hqS.symm
      calc φ (algebraMap ℚ R q)
          = φ (algebraMap ℚ R q) * ((q.den : S) * algebraMap ℚ S ((q.den : ℚ)⁻¹)) := by
            rw [hden_inv, mul_one]
        _ = (φ (algebraMap ℚ R q) * (q.den : S)) * algebraMap ℚ S ((q.den : ℚ)⁻¹) := by ring
        _ = algebraMap ℚ S q * ((q.den : S) * algebraMap ℚ S ((q.den : ℚ)⁻¹)) := by
            rw [hφ_eq]; ring
        _ = algebraMap ℚ S q := by rw [hden_inv, mul_one]
    have hmap := congrArg (PowerSeries.map (PowerSeries.map φ)) (isDSESolution_dseSolution c s).2.2
    rw [map_add, map_one, map_mul, PowerSeries.map_C, map_mul, PowerSeries.map_C,
      PowerSeries.map_X] at hmap
    have hdse_map : PowerSeries.map (PowerSeries.map φ)
          (dseApply c (Ring.inverse (dseSolution c s))) =
        dseApply (fun i ↦ φ (c i))
          (Ring.inverse (PowerSeries.map (PowerSeries.map φ) (dseSolution c s))) := by
      rw [← map_ringInverse_of_const_one _ (isDSESolution_dseSolution c s).1]
      ext k n; rcases k with _ | k
      · simp
      · rw [coeff_map, coeff_map, coeff_coeff_dseApply _ _ (by omega) n,
          coeff_coeff_dseApply _ _ (by omega) n, map_mul, hφ_rat, map_sum]
        congr 1; refine sum_congr rfl fun m _ ↦ ?_
        rw [map_mul, map_mul, map_natCast, coeff_map, coeff_map]
    rw [hdse_map] at hmap
    exact hmap

/-- Universal polynomiality in `c`: every coefficient `[x^n L^k] (dseSolution c s)` is the
evaluation at `c` of a universal polynomial in `MvPolynomial ℕ ℚ` when
`s = algebraMap ℚ R s₀`. -/
theorem coeff_dseSolution_eq_eval_mvPoly (c : ℕ → R) (s₀ : ℚ) (n k : ℕ) :
    coeff n (coeff k (dseSolution c (algebraMap ℚ R s₀))) =
      MvPolynomial.eval₂Hom (algebraMap ℚ R) c
        (coeff n (coeff k (dseSolution (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ)
          (algebraMap ℚ (MvPolynomial ℕ ℚ) s₀)))) := by
  let φ : MvPolynomial ℕ ℚ →+* R := MvPolynomial.eval₂Hom (algebraMap ℚ R) c
  have h := congrArg (coeff n) (congrArg (coeff k)
    (map_dseSolution φ (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ)
      (algebraMap ℚ (MvPolynomial ℕ ℚ) s₀)))
  have hc : (fun i ↦ φ (MvPolynomial.X i)) = c := funext fun i ↦ MvPolynomial.eval₂Hom_X' _ _ i
  have hs : φ (algebraMap ℚ (MvPolynomial ℕ ℚ) s₀) = algebraMap ℚ R s₀ := by
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C]
  rw [hc, hs] at h; rw [← h, coeff_map, coeff_map]

/-- Low-order coefficient `[x^1 L^1] (dseSolution c s) = s * c 0`. -/
theorem coeff_one_one_dseSolution (c : ℕ → R) (s : R) :
    coeff 1 (coeff 1 (dseSolution c s)) = s * c 0 := by
  have hsol := isDSESolution_dseSolution c s
  have h1 := congrArg (coeff 1) (congrArg (coeff 1) hsol.2.2)
  rw [map_add, coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero), zero_add,
    coeff_C_mul, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_coeff_dseApply c _ le_rfl 0,
    Icc_self, sum_singleton, coeff_ringInverse_of_const_one hsol.1 0,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at h1
  simpa using h1

private theorem coeff_one_one_ringInverse_dseSolution (c : ℕ → R) (s : R) :
    coeff 1 (coeff 1 (Ring.inverse (dseSolution c s))) = - s * c 0 := by
  have hsol := isDSESolution_dseSolution c s
  rw [coeff_ringInverse_of_const_one hsol.1 1,
    ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero), map_neg]
  have hfilt : (antidiagonal 1).filter (fun p : ℕ × ℕ ↦ p.2 < 1) = {(1, 0)} := by decide
  rw [hfilt, sum_singleton, coeff_ringInverse_of_const_one hsol.1 0,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, coeff_one_one_dseSolution]; ring

/-- Low-order coefficient `[x^2 L^1] (dseSolution c s) = - s ^ 2 * c 0 * c 1`. -/
theorem coeff_two_one_dseSolution (c : ℕ → R) (s : R) :
    coeff 2 (coeff 1 (dseSolution c s)) = - s ^ 2 * c 0 * c 1 := by
  have hsol := isDSESolution_dseSolution c s
  have h1 := congrArg (coeff 2) (congrArg (coeff 1) hsol.2.2)
  rw [map_add, coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero), zero_add,
    coeff_C_mul, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_coeff_dseApply c _ le_rfl 1,
    show Icc (1 - 1) 1 = {0, 1} from rfl, sum_insert (by decide), sum_singleton] at h1
  have hH0 : coeff 1 (coeff 0 (Ring.inverse (dseSolution c s))) = 0 := by
    rw [coeff_ringInverse_of_const_one hsol.1 0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero)]
  rw [hH0, coeff_one_one_ringInverse_dseSolution] at h1
  rw [h1]; simp [Nat.factorial_zero, Nat.factorial_one]; ring

/-- Low-order coefficient `[x^2 L^2] (dseSolution c s) = - (1 / 2) * s ^ 2 * c 0 ^ 2`. -/
theorem coeff_two_two_dseSolution (c : ℕ → R) (s : R) :
    coeff 2 (coeff 2 (dseSolution c s)) = - algebraMap ℚ R (1 / 2) * s ^ 2 * c 0 ^ 2 := by
  have hsol := isDSESolution_dseSolution c s
  have h1 := congrArg (coeff 2) (congrArg (coeff 2) hsol.2.2)
  rw [map_add, coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), zero_add,
    coeff_C_mul, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_coeff_dseApply c _ (by omega) 1,
    Icc_self, sum_singleton, coeff_one_one_ringInverse_dseSolution] at h1
  rw [h1]; norm_num [Nat.factorial_one, Nat.factorial_two]; ring

/-- Section 3.2 non-linearity remark: although `mellinLaurent` and `dseApply` are `R`-linear in
`c`, the DSE solution `dseSolution c s - 1` is nonlinear in `c` whenever `s ^ 2 * c 0 ^ 2 ≠ 0`. -/
theorem dseSolution_not_additive_in_c (c : ℕ → R) (s : R) (hne : s ^ 2 * c 0 ^ 2 ≠ 0) :
    dseSolution (c + c) s - 1 ≠ (dseSolution c s - 1) + (dseSolution c s - 1) := by
  intro heq
  have h22 := congrArg (coeff 2) (congrArg (coeff 2) heq)
  have h1 : coeff 2 (coeff 2 (1 : PowerSeries (PowerSeries R))) = 0 := by
    rw [coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), map_zero]
  simp only [map_sub, map_add, h1, sub_zero] at h22
  rw [coeff_two_two_dseSolution, coeff_two_two_dseSolution, Pi.add_apply] at h22
  have hzero : s ^ 2 * c 0 ^ 2 = 0 := by
    have hdiff : (- algebraMap ℚ R (1 / 2) * s ^ 2 * c 0 ^ 2 +
          - algebraMap ℚ R (1 / 2) * s ^ 2 * c 0 ^ 2) -
        (- algebraMap ℚ R (1 / 2) * s ^ 2 * (c 0 + c 0) ^ 2) = 0 :=
      sub_eq_zero.mpr h22.symm
    have hsimp : (- algebraMap ℚ R (1 / 2) * s ^ 2 * c 0 ^ 2 +
          - algebraMap ℚ R (1 / 2) * s ^ 2 * c 0 ^ 2) -
        (- algebraMap ℚ R (1 / 2) * s ^ 2 * (c 0 + c 0) ^ 2) =
        algebraMap ℚ R (1 / 2 + 1 / 2) * (s ^ 2 * c 0 ^ 2) := by
      rw [map_add]; ring
    rw [hsimp, show (1 / 2 + 1 / 2 : ℚ) = 1 by norm_num, map_one, one_mul] at hdiff
    exact hdiff
  exact hne hzero

/-- Concrete `ℚ` instance of `dseSolution_not_additive_in_c` at constant Mellin sequence `1`
and `s = 1`. -/
theorem dseSolution_nonlinear_rat :
    dseSolution ((fun _ ↦ (1 : ℚ)) + (fun _ ↦ (1 : ℚ))) 1 - 1 ≠
      (dseSolution (fun _ ↦ (1 : ℚ)) 1 - 1) + (dseSolution (fun _ ↦ (1 : ℚ)) 1 - 1) :=
  dseSolution_not_additive_in_c (fun _ ↦ (1 : ℚ)) 1 (by norm_num)

end DSEAlgebra

end BivariateDSE

end Papers.arxiv_2408_15883
