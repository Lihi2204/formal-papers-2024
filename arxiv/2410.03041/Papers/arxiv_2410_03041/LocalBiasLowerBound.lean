module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabyasachi Chatterjee, "Minmax Trend
   Filtering: Generalizations of Total Variation Denoising via a Local Minmax/Maxmin Formula",
   arXiv:2410.03041 (v4), https://arxiv.org/abs/2410.03041. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03041.Defs
public import Papers.arxiv_2410_03041.DiscretePolyProjection
public import PaperLib.NumericalAnalysis.Approximation.BSplineHolder
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Local Bias Lower Bound and Nonvanishing Limiting Bias Constant (`arXiv:2410.03041v4`)

Formalization of Lemma `lem:biastight` and the full resolution (for every integer degree `r ≥ 0`)
of the nonvanishing conjecture for the limiting local polynomial bias constant
`κ_r = e₁ᵀ M⁻¹ d ≠ 0`, proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Moment matrix and limiting bias vector**: `momentMatrix`, `absMomentVec`, `momentMatrix_symm`,
  `momentMatrix_posDef`, `momentMatrix_det_ne_zero`, `tightBiasCoeff`,
  `momentMatrix_mulVec_tightBiasCoeff`, `eq_tightBiasCoeff_of_mulVec_eq`.
- **Nonvanishing for all `r : ℕ`**: `tightBias_moment_nonvanishing`.
- **Smoothness of `|x - x₀|^{r + 1}`**: `hasHolderSmoothDerivOn_abs_sub_pow`.
- **Local bias lower bound (`lem:biastight`)**: `lem_biastight`.

## Source correspondence

- `tightbias.tex` (`\label{lem:biastight}` and the nonvanishing conjecture for `κ_r`) of
  `arXiv:2410.03041v4`.

## Formalization notes

- Resolves the nonvanishing `Conjecture` in `tightbias.tex` (`κ_r = e₁ᵀ M⁻¹ d ≠ 0`) unconditionally
  for all integer degrees `r : ℕ` (`tightBias_moment_nonvanishing`), so `lem_biastight` requires no
  unproved conjecture hypothesis.
-/

public section

namespace Papers.arxiv_2410_03041

open Finset Real
open scoped BigOperators Polynomial Matrix

/-! ### 1. Continuous Moment Matrix and Limiting Bias Coefficients -/

section ContinuousMomentMatrix

/-- The `(r + 1) × (r + 1)` moment matrix `M_{k, ℓ} = ∫_{-1/2}^{1/2} u^{k + ℓ} du` for
`U ~ Unif[-1/2, 1/2]`. -/
noncomputable def momentMatrix (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  fun k ℓ ↦ ∫ u in (-1 / 2 : ℝ)..(1 / 2), u ^ (k.val + ℓ.val)

theorem momentMatrix_def (r : ℕ) :
    momentMatrix r = fun k ℓ ↦ ∫ u in (-1 / 2 : ℝ)..(1 / 2), u ^ (k.val + ℓ.val) := by
  rfl

@[simp]
theorem momentMatrix_apply (r : ℕ) (k ℓ : Fin (r + 1)) :
    momentMatrix r k ℓ = ∫ u in (-1 / 2 : ℝ)..(1 / 2), u ^ (k.val + ℓ.val) := by
  rfl

/-- The `(r + 1)`-dimensional right-hand vector `d_k = ∫_{-1/2}^{1/2} u^k |u|^{r + 1} du`. -/
noncomputable def absMomentVec (r : ℕ) : Fin (r + 1) → ℝ :=
  fun k ↦ ∫ u in (-1 / 2 : ℝ)..(1 / 2), u ^ k.val * |u| ^ (r + 1)

theorem absMomentVec_def (r : ℕ) :
    absMomentVec r = fun k ↦ ∫ u in (-1 / 2 : ℝ)..(1 / 2), u ^ k.val * |u| ^ (r + 1) := by
  rfl

@[simp]
theorem absMomentVec_apply (r : ℕ) (k : Fin (r + 1)) :
    absMomentVec r k = ∫ u in (-1 / 2 : ℝ)..(1 / 2), u ^ k.val * |u| ^ (r + 1) := by
  rfl

/-- Symmetry of the moment matrix `momentMatrix r`. -/
theorem momentMatrix_symm (r : ℕ) : (momentMatrix r).IsSymm := by
  ext k ℓ
  simp [Matrix.transpose_apply, add_comm]

private theorem momentMatrix_quadForm_eq (r : ℕ) (x : Fin (r + 1) → ℝ) :
    ∑ k : Fin (r + 1), ∑ ℓ : Fin (r + 1), x k * momentMatrix r k ℓ * x ℓ =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2), (∑ k : Fin (r + 1), x k * u ^ k.val) ^ 2 := by
  have hexp : ∀ u : ℝ, (∑ k : Fin (r + 1), x k * u ^ k.val) ^ 2 =
      ∑ k : Fin (r + 1), ∑ ℓ : Fin (r + 1), (x k * x ℓ) * u ^ (k.val + ℓ.val) := fun u ↦ by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ by rw [pow_add]; ring
  simp_rw [hexp]
  have hint1 : ∀ k : Fin (r + 1), IntervalIntegrable
      (fun u : ℝ ↦ ∑ ℓ : Fin (r + 1), (x k * x ℓ) * u ^ (k.val + ℓ.val))
      MeasureTheory.volume (-1 / 2) (1 / 2) := fun k ↦
    (continuous_finsetSum _ fun ℓ _ ↦
      continuous_const.mul (continuous_pow (k.val + ℓ.val))).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ hint1 k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hint2 : ∀ ℓ : Fin (r + 1), IntervalIntegrable
      (fun u : ℝ ↦ (x k * x ℓ) * u ^ (k.val + ℓ.val))
      MeasureTheory.volume (-1 / 2) (1 / 2) := fun ℓ ↦
    (continuous_const.mul (continuous_pow (k.val + ℓ.val))).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum fun ℓ _ ↦ hint2 ℓ]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, momentMatrix_apply]
  ring

/-- Positive definiteness of the moment matrix `momentMatrix r`. -/
theorem momentMatrix_posDef (r : ℕ) :
    ∀ x : Fin (r + 1) → ℝ, x ≠ 0 →
      0 < ∑ k : Fin (r + 1), ∑ ℓ : Fin (r + 1), x k * momentMatrix r k ℓ * x ℓ := by
  intro x hx
  rw [momentMatrix_quadForm_eq]
  have hcont : Continuous fun u : ℝ ↦ (∑ k : Fin (r + 1), x k * u ^ k.val) ^ 2 :=
    (continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_pow k.val)).pow 2
  refine intervalIntegral.integral_pos (by norm_num : (-1 / 2 : ℝ) < 1 / 2) hcont.continuousOn
    (fun _ _ ↦ sq_nonneg _) ?_
  by_contra hle
  push Not at hle
  let P : ℝ[X] := ∑ k : Fin (r + 1), Polynomial.C (x k) * Polynomial.X ^ k.val
  have hdeg : P.degree ≤ (r : WithBot ℕ) :=
    (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k _ ↦ by
      by_cases hxk : x k = 0
      · simp [hxk]
      · rw [Polynomial.degree_C_mul_X_pow _ hxk]
        exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ k.isLt))
  let nodes : Fin (r + 1) → ℝ := fun k ↦ (k.val : ℝ) / (2 * (r + 1 : ℝ))
  have hnodes_inj : Set.InjOn nodes (Finset.univ : Finset (Fin (r + 1))) := fun k₁ _ k₂ _ h ↦ by
    have hden : (2 * (r + 1 : ℝ)) ≠ 0 := by positivity
    exact Fin.ext (Nat.cast_injective ((div_left_inj₀ hden).mp h))
  have hP0 : P = 0 := Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ
    hnodes_inj (lt_of_le_of_lt hdeg (WithBot.coe_lt_coe.mpr (by simp))) fun k _ ↦ by
      have hmem : nodes k ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
        have hnonneg : (0 : ℝ) ≤ (k.val : ℝ) / (2 * (r + 1 : ℝ)) := by positivity
        refine ⟨by dsimp only [nodes]; linarith, ?_⟩
        dsimp only [nodes]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hk : (k.val : ℝ) ≤ r + 1 := by exact_mod_cast k.isLt.le
        linarith
      have hsq : (∑ j : Fin (r + 1), x j * (nodes k) ^ j.val) ^ 2 = 0 :=
        le_antisymm (hle (nodes k) hmem) (sq_nonneg _)
      simpa [P, Polynomial.eval_finsetSum] using sq_eq_zero_iff.mp hsq
  apply hx
  ext j
  have hcoeff : P.coeff j.val = 0 := by rw [hP0, Polynomial.coeff_zero]
  have hmap := map_sum (Polynomial.lcoeff ℝ j.val)
    (fun k : Fin (r + 1) ↦ Polynomial.C (x k) * Polynomial.X ^ k.val) Finset.univ
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hmap
  rw [show P = ∑ k : Fin (r + 1), Polynomial.C (x k) * Polynomial.X ^ k.val from rfl, hmap,
    Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Fin.val_injective.ne hkj.symm])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)] at hcoeff
  simpa using hcoeff

private theorem momentMatrix_mulVec_eq_zero_imp (r : ℕ) {x : Fin (r + 1) → ℝ}
    (hx : momentMatrix r *ᵥ x = 0) : x = 0 := by
  by_contra hne
  have hpos := momentMatrix_posDef r x hne
  have hzero : ∑ k : Fin (r + 1), ∑ ℓ : Fin (r + 1), x k * momentMatrix r k ℓ * x ℓ = 0 := by
    calc ∑ k : Fin (r + 1), ∑ ℓ : Fin (r + 1), x k * momentMatrix r k ℓ * x ℓ
        = ∑ k : Fin (r + 1), x k * (momentMatrix r *ᵥ x) k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
      _ = 0 := by simp [hx]
  linarith

/-- Nonvanishing of the determinant of `momentMatrix r`. -/
theorem momentMatrix_det_ne_zero (r : ℕ) : (momentMatrix r).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv_ne (momentMatrix_mulVec_eq_zero_imp r hv_zero)

/-- Unique solution `a = M⁻¹ d` to the normal equations `momentMatrix r *ᵥ a = absMomentVec r`. -/
noncomputable def tightBiasCoeff (r : ℕ) : Fin (r + 1) → ℝ :=
  (momentMatrix r)⁻¹ *ᵥ absMomentVec r

theorem tightBiasCoeff_def (r : ℕ) :
    tightBiasCoeff r = (momentMatrix r)⁻¹ *ᵥ absMomentVec r := by
  rw [tightBiasCoeff]

/-- The vector `tightBiasCoeff r` satisfies the normal equations `M a = d`. -/
theorem momentMatrix_mulVec_tightBiasCoeff (r : ℕ) :
    momentMatrix r *ᵥ tightBiasCoeff r = absMomentVec r := by
  rw [tightBiasCoeff_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (momentMatrix_det_ne_zero r)),
    Matrix.one_mulVec]

/-- Uniqueness of the solution to `momentMatrix r *ᵥ a = absMomentVec r`. -/
theorem eq_tightBiasCoeff_of_mulVec_eq {r : ℕ} {a : Fin (r + 1) → ℝ}
    (ha : momentMatrix r *ᵥ a = absMomentVec r) : a = tightBiasCoeff r := by
  have hsub : momentMatrix r *ᵥ (a - tightBiasCoeff r) = 0 := by
    rw [Matrix.mulVec_sub, ha, momentMatrix_mulVec_tightBiasCoeff, sub_self]
  exact sub_eq_zero.mp (momentMatrix_mulVec_eq_zero_imp r hsub)

end ContinuousMomentMatrix

/-! ### 2. Exact Moments and Nonvanishing of `κ_r = (M⁻¹ d)_0` for All `r ≥ 0` -/

section NonvanishingBiasConstant

private theorem integral_pow_symm_half (m : ℕ) :
    ∫ u in (-1 / 2 : ℝ)..(1 / 2), u ^ m =
      if Even m then (2 : ℝ)⁻¹ ^ m / (m + 1 : ℝ) else 0 := by
  rw [integral_pow]
  by_cases hm : Even m
  · obtain ⟨t, rfl⟩ := hm
    have hev : Even (t + t) := ⟨t, rfl⟩
    have hneg : (-1 / 2 : ℝ) ^ (t + t + 1) = -((1 / 2 : ℝ) ^ (t + t + 1)) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Odd.neg_pow ⟨t, by omega⟩]
    simp only [hev, ↓reduceIte]
    rw [hneg]
    have hpow : (1 / 2 : ℝ) ^ (t + t + 1) = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (t + t) := by
      rw [pow_succ', one_div]
    rw [hpow]
    ring
  · have hodd : Odd m := Nat.not_even_iff_odd.mp hm
    obtain ⟨t, rfl⟩ := hodd
    have hneg : (-1 / 2 : ℝ) ^ (2 * t + 1 + 1) = (1 / 2 : ℝ) ^ (2 * t + 1 + 1) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Even.neg_pow ⟨t + 1, by omega⟩]
    simp only [hm, ↓reduceIte]
    rw [hneg, sub_self, zero_div]

private theorem integral_pow_mul_abs_pow_symm_half (k m : ℕ) :
    ∫ u in (-1 / 2 : ℝ)..(1 / 2), u ^ k * |u| ^ m =
      if Even k then (2 : ℝ)⁻¹ ^ (k + m) / (k + m + 1 : ℝ) else 0 := by
  have hcont : Continuous fun u : ℝ ↦ u ^ k * |u| ^ m :=
    (continuous_pow k).mul (continuous_abs.pow m)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-1 / 2) 0) (hcont.intervalIntegrable 0 (1 / 2))]
  have hright : ∫ u in (0 : ℝ)..(1 / 2), u ^ k * |u| ^ m =
      (1 / 2 : ℝ) ^ (k + m + 1) / (k + m + 1 : ℝ) := by
    have hcongr : ∫ u in (0 : ℝ)..(1 / 2), u ^ k * |u| ^ m =
        ∫ u in (0 : ℝ)..(1 / 2), u ^ (k + m) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hu
      rw [abs_of_nonneg hu.1, ← pow_add]
    rw [hcongr, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    rfl
  have hleft : ∫ u in (-1 / 2 : ℝ)..(0 : ℝ), u ^ k * |u| ^ m =
      (-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k + m + 1) / (k + m + 1 : ℝ) := by
    have hcongr : ∫ u in (-1 / 2 : ℝ)..(0 : ℝ), u ^ k * |u| ^ m =
        ∫ u in (-1 / 2 : ℝ)..(0 : ℝ), (-1 : ℝ) ^ m * u ^ (k + m) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 0)] at hu
      rw [abs_of_nonpos hu.2, neg_eq_neg_one_mul, mul_pow, pow_add]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
      zero_sub]
    have hneg : (-1 / 2 : ℝ) ^ (k + m + 1) =
        (-1 : ℝ) ^ (k + m + 1) * (1 / 2 : ℝ) ^ (k + m + 1) := by
      rw [← mul_pow]; congr 1; ring
    rw [hneg]
    have hsign : (-1 : ℝ) ^ m * -((-1 : ℝ) ^ (k + m + 1)) = (-1 : ℝ) ^ k := by
      rw [show -((-1 : ℝ) ^ (k + m + 1)) = (-1 : ℝ) ^ (k + m + 1) * (-1 : ℝ) ^ 1 by ring,
        ← pow_add, ← pow_add, show m + (k + m + 1 + 1) = k + (2 * (m + 1)) by omega,
        pow_add, (even_two_mul (m + 1)).neg_one_pow, mul_one]
    push_cast
    calc (-1 : ℝ) ^ m * (-((-1 : ℝ) ^ (k + m + 1) * (1 / 2 : ℝ) ^ (k + m + 1)) /
            ((k : ℝ) + (m : ℝ) + 1))
        = ((-1 : ℝ) ^ m * -((-1 : ℝ) ^ (k + m + 1))) * (1 / 2 : ℝ) ^ (k + m + 1) /
            ((k : ℝ) + (m : ℝ) + 1) := by ring
      _ = (-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k + m + 1) / ((k : ℝ) + (m : ℝ) + 1) := by rw [hsign]
  rw [hleft, hright]
  by_cases hk : Even k
  · simp only [hk, ↓reduceIte]
    rw [hk.neg_one_pow, one_mul]
    have hpow : (1 / 2 : ℝ) ^ (k + m + 1) = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (k + m) := by
      rw [pow_succ', one_div]
    rw [hpow]
    ring
  · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
    simp only [hk, ↓reduceIte]
    rw [hodd.neg_one_pow]
    ring

private theorem tightBiasCoeff_odd_eq_zero (r : ℕ) {ℓ : Fin (r + 1)} (hodd : ¬ Even ℓ.val) :
    tightBiasCoeff r ℓ = 0 := by
  let a := tightBiasCoeff r
  let a' : Fin (r + 1) → ℝ := fun j ↦ (-1 : ℝ) ^ j.val * a j
  have ha' : momentMatrix r *ᵥ a' = absMomentVec r := by
    ext k
    have hterm : ∀ j : Fin (r + 1),
        momentMatrix r k j * a' j = (-1 : ℝ) ^ k.val * (momentMatrix r k j * a j) := fun j ↦ by
      dsimp only [a']
      by_cases hkj : Even (k.val + j.val)
      · have hsign : (-1 : ℝ) ^ j.val = (-1 : ℝ) ^ k.val := by
          have h1 : (-1 : ℝ) ^ k.val * (-1 : ℝ) ^ j.val = 1 := by
            rw [← pow_add, hkj.neg_one_pow]
          have hk2 : (-1 : ℝ) ^ k.val * (-1 : ℝ) ^ k.val = 1 := by
            rw [← pow_add, Even.neg_one_pow ⟨k.val, rfl⟩]
          exact mul_left_cancel₀ (pow_ne_zero k.val (by norm_num)) (h1.trans hk2.symm)
        rw [hsign]; ring
      · have hM0 : momentMatrix r k j = 0 := by
          rw [momentMatrix_apply, integral_pow_symm_half]
          simp only [hkj, ↓reduceIte]
        rw [hM0]
        ring
    have hmul : (momentMatrix r *ᵥ a') k = (-1 : ℝ) ^ k.val * (momentMatrix r *ᵥ a) k := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hterm j
    rw [hmul, show momentMatrix r *ᵥ a = absMomentVec r from momentMatrix_mulVec_tightBiasCoeff r]
    by_cases hk : Even k.val
    · rw [hk.neg_one_pow, one_mul]
    · have hd0 : absMomentVec r k = 0 := by
        rw [absMomentVec_apply, integral_pow_mul_abs_pow_symm_half]
        simp only [hk, ↓reduceIte]
      rw [hd0, mul_zero]
  have heq : a' = a := eq_tightBiasCoeff_of_mulVec_eq ha'
  have hℓ := congr_fun heq ℓ
  dsimp only [a'] at hℓ
  rw [(Nat.not_even_iff_odd.mp hodd).neg_one_pow] at hℓ
  linarith

private theorem tightBiasCoeff_cauchy_eq (r : ℕ) :
    let s := r / 2
    let b : Fin (s + 1) → ℝ :=
      fun j ↦ (2 : ℝ) ^ (r + 1 - 2 * j.val) * tightBiasCoeff r ⟨2 * j.val, by omega⟩
    ∀ k : Fin (s + 1),
      ∑ j : Fin (s + 1), b j / ((2 * k.val : ℝ) + (2 * j.val + 1 : ℝ)) =
        1 / ((2 * k.val : ℝ) + (r + 2 : ℝ)) := by
  intro s b k
  let k' : Fin (r + 1) := ⟨2 * k.val, by omega⟩
  have hrow := congr_fun (momentMatrix_mulVec_tightBiasCoeff r) k'
  simp only [Matrix.mulVec, dotProduct] at hrow
  have hrhs : absMomentVec r k' =
      (2 : ℝ)⁻¹ ^ (2 * k.val + (r + 1)) / ((2 * k.val : ℝ) + (r + 2 : ℝ)) := by
    have hk'ev : Even k'.val := ⟨k.val, by dsimp [k']; omega⟩
    rw [absMomentVec_apply, integral_pow_mul_abs_pow_symm_half]
    simp only [hk'ev, ↓reduceIte]
    dsimp only [k']
    push_cast
    ring
  have hlhs : ∑ ℓ : Fin (r + 1), momentMatrix r k' ℓ * tightBiasCoeff r ℓ =
      ∑ j : Fin (s + 1),
        (2 : ℝ)⁻¹ ^ (2 * k.val + 2 * j.val) / ((2 * k.val : ℝ) + (2 * j.val + 1 : ℝ)) *
          tightBiasCoeff r ⟨2 * j.val, by omega⟩ := by
    let f : Fin (r + 1) → ℝ := fun ℓ ↦ momentMatrix r k' ℓ * tightBiasCoeff r ℓ
    have hfilt : ∑ ℓ : Fin (r + 1), f ℓ =
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (r + 1) ↦ Even ℓ.val), f ℓ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ℓ : Fin (r + 1) ↦ Even ℓ.val)]
      have hzero : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (r + 1) ↦ ¬ Even ℓ.val), f ℓ = 0 :=
        Finset.sum_eq_zero fun ℓ hℓ ↦ by
          simp only [f, tightBiasCoeff_odd_eq_zero r (Finset.mem_filter.mp hℓ).2, mul_zero]
      rw [hzero, add_zero]
    rw [show (∑ ℓ : Fin (r + 1), momentMatrix r k' ℓ * tightBiasCoeff r ℓ) =
      ∑ ℓ : Fin (r + 1), f ℓ from rfl, hfilt]
    symm
    refine Finset.sum_bij (fun (j : Fin (s + 1)) _ ↦ (⟨2 * j.val, by omega⟩ : Fin (r + 1)))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j.val, by dsimp only; omega⟩⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by have := Fin.ext_iff.mp h; dsimp at this; omega))
      (fun ℓ hℓ ↦ by
        obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hℓ).2
        exact ⟨⟨t, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      fun j _ ↦ ?_
    dsimp only [f, k']
    have hev : Even (2 * k.val + 2 * j.val) := ⟨k.val + j.val, by omega⟩
    rw [momentMatrix_apply, integral_pow_symm_half]
    simp only [hev, ↓reduceIte]
    push_cast
    ring
  rw [hlhs, hrhs] at hrow
  have hmul := congr_arg (fun z ↦ (2 : ℝ) ^ (2 * k.val + (r + 1)) * z) hrow
  rw [Finset.mul_sum] at hmul
  have hrhs2 : (2 : ℝ) ^ (2 * k.val + (r + 1)) *
      ((2 : ℝ)⁻¹ ^ (2 * k.val + (r + 1)) / ((2 * k.val : ℝ) + (r + 2 : ℝ))) =
      1 / ((2 * k.val : ℝ) + (r + 2 : ℝ)) := by
    rw [mul_div_assoc', ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  rw [hrhs2] at hmul
  rw [← hmul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [b]
  have hsplit : (2 : ℝ) ^ (2 * k.val + (r + 1)) =
      (2 : ℝ) ^ (r + 1 - 2 * j.val) * (2 : ℝ) ^ (2 * k.val + 2 * j.val) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit]
  have hcancel : (2 : ℝ) ^ (2 * k.val + 2 * j.val) * (2 : ℝ)⁻¹ ^ (2 * k.val + 2 * j.val) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  calc (2 : ℝ) ^ (r + 1 - 2 * j.val) * tightBiasCoeff r ⟨2 * j.val, by omega⟩ /
        ((2 * k.val : ℝ) + (2 * j.val + 1 : ℝ))
      = (2 : ℝ) ^ (r + 1 - 2 * j.val) *
          ((2 : ℝ) ^ (2 * k.val + 2 * j.val) * (2 : ℝ)⁻¹ ^ (2 * k.val + 2 * j.val)) *
          tightBiasCoeff r ⟨2 * j.val, by omega⟩ / ((2 * k.val : ℝ) + (2 * j.val + 1 : ℝ)) := by
        rw [hcancel, mul_one]
    _ = (2 : ℝ) ^ (r + 1 - 2 * j.val) * (2 : ℝ) ^ (2 * k.val + 2 * j.val) *
          ((2 : ℝ)⁻¹ ^ (2 * k.val + 2 * j.val) / ((2 * k.val : ℝ) + (2 * j.val + 1 : ℝ)) *
            tightBiasCoeff r ⟨2 * j.val, by omega⟩) := by ring

/-- Full resolution of the nonvanishing conjecture (`tightbias.tex`): the limiting local
polynomial bias constant `κ_r = (M⁻¹ d)_0` is nonzero for every degree `r : ℕ`. -/
theorem tightBias_moment_nonvanishing (r : ℕ) :
    tightBiasCoeff r ⟨0, Nat.zero_lt_succ r⟩ ≠ 0 := by
  let s := r / 2
  let b : Fin (s + 1) → ℝ :=
    fun j ↦ (2 : ℝ) ^ (r + 1 - 2 * j.val) * tightBiasCoeff r ⟨2 * j.val, by omega⟩
  have hcauchy := tightBiasCoeff_cauchy_eq r
  let x : Fin (s + 1) → ℝ := fun k ↦ (2 * k.val : ℝ)
  let y : Fin (s + 1) → ℝ := fun j ↦ (2 * j.val + 1 : ℝ)
  let α : ℝ := (r + 2 : ℝ)
  let P : ℝ[X] :=
    (∑ j : Fin (s + 1), Polynomial.C (b j) * (Polynomial.X + Polynomial.C α) *
        ∏ ℓ ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (y ℓ))) -
      ∏ j : Fin (s + 1), (Polynomial.X + Polynomial.C (y j))
  have hdeg_lin : ∀ c : ℝ, (Polynomial.X + Polynomial.C c).degree = (1 : WithBot ℕ) := fun c ↦ by
    simp
  have hdeg_prod : ∀ S : Finset (Fin (s + 1)),
      (∏ ℓ ∈ S, (Polynomial.X + Polynomial.C (y ℓ))).degree = (S.card : WithBot ℕ) := fun S ↦ by
    rw [Polynomial.degree_prod]
    simp [hdeg_lin]
  have hdeg_P : P.degree ≤ ((s + 1 : ℕ) : WithBot ℕ) := by
    refine (Polynomial.degree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
      have hcard : (Finset.univ.erase j : Finset (Fin (s + 1))).card = s := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        omega
      calc (Polynomial.C (b j) * (Polynomial.X + Polynomial.C α) *
              ∏ ℓ ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (y ℓ))).degree
          ≤ (Polynomial.C (b j) * (Polynomial.X + Polynomial.C α)).degree +
              (∏ ℓ ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (y ℓ))).degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ (Polynomial.C (b j)).degree + (Polynomial.X + Polynomial.C α).degree +
              (s : WithBot ℕ) := by
            rw [hdeg_prod, hcard]
            exact add_le_add (Polynomial.degree_mul_le _ _) le_rfl
        _ ≤ 0 + 1 + (s : WithBot ℕ) := by
            rw [hdeg_lin]
            exact add_le_add (add_le_add Polynomial.degree_C_le le_rfl) le_rfl
        _ = ((s + 1 : ℕ) : WithBot ℕ) := by
            rw [zero_add, add_comm]
            rfl
    · rw [hdeg_prod, Finset.card_univ, Fintype.card_fin]
  have hroot : ∀ k : Fin (s + 1), P.eval (x k) = 0 := fun k ↦ by
    let Qk : ℝ := (x k + α) * ∏ j : Fin (s + 1), (x k + y j)
    have hPeval : P.eval (x k) =
        (∑ j : Fin (s + 1), b j * (x k + α) *
          ∏ ℓ ∈ Finset.univ.erase j, (x k + y ℓ)) - ∏ j : Fin (s + 1), (x k + y j) := by
      simp [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_prod]
    have hsum_eq : ∑ j : Fin (s + 1), b j * (x k + α) *
        ∏ ℓ ∈ Finset.univ.erase j, (x k + y ℓ) =
        (∑ j : Fin (s + 1), b j / (x k + y j)) * Qk := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : x k + y j ≠ 0 := by dsimp only [x, y]; positivity
      have hprod : ∏ ℓ : Fin (s + 1), (x k + y ℓ) =
          (x k + y j) * ∏ ℓ ∈ Finset.univ.erase j, (x k + y ℓ) :=
        (Finset.mul_prod_erase Finset.univ (fun ℓ ↦ x k + y ℓ) (Finset.mem_univ j)).symm
      dsimp only [Qk]
      rw [hprod]
      field_simp [hne]
    have hprod_eq : ∏ j : Fin (s + 1), (x k + y j) = (1 / (x k + α)) * Qk := by
      have hne : x k + α ≠ 0 := by dsimp only [x, α]; positivity
      dsimp only [Qk]
      field_simp [hne]
    rw [hPeval, hsum_eq, hprod_eq, ← sub_mul]
    have hck : ∑ j : Fin (s + 1), b j / (x k + y j) = 1 / (x k + α) := by
      simpa [x, y, α] using hcauchy k
    rw [hck, sub_self, zero_mul]
  let D : ℝ[X] := ∏ k : Fin (s + 1), (Polynomial.X - Polynomial.C (x k))
  have hD_monic : D.Monic := Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C _
  have hD_deg : D.degree = ((s + 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_prod]
    simp [Polynomial.degree_X_sub_C]
  have hD_dvd : D ∣ P := by
    refine Finset.prod_dvd_of_coprime ?_ fun k _ ↦ Polynomial.dvd_iff_isRoot.mpr (hroot k)
    intro k₁ _ k₂ _ hne
    refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
    refine isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun heq ↦ hne (Fin.ext ?_))
    dsimp only [x] at heq
    have : (k₁.val : ℝ) = (k₂.val : ℝ) := by linarith
    exact Nat.cast_injective this
  obtain ⟨q, hPq⟩ := hD_dvd
  have hq_natDeg : q.natDegree = 0 := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hDne : D ≠ 0 := hD_monic.ne_zero
      have hadd : D.degree + q.degree ≤ ((s + 1 : ℕ) : WithBot ℕ) := by
        rw [← Polynomial.degree_mul, ← hPq]
        exact hdeg_P
      rw [hD_deg, Polynomial.degree_eq_natDegree hq0] at hadd
      have hle : (s + 1) + q.natDegree ≤ s + 1 := by exact_mod_cast hadd
      omega
  let c : ℝ := q.coeff 0
  have hP_fact : P = Polynomial.C c * D := by
    rw [hPq, Polynomial.eq_C_of_natDegree_eq_zero hq_natDeg, mul_comm]
  have hc_ne : c ≠ 0 := by
    have hP_neg_α : P.eval (-α) = -∏ j : Fin (s + 1), (-α + y j) := by
      simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_prod]
      have hsum0 : ∑ j : Fin (s + 1),
          b j * (-α + α) * ∏ ℓ ∈ Finset.univ.erase j, (-α + y ℓ) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by ring
      rw [hsum0, zero_sub]
    have hprod_ne : ∏ j : Fin (s + 1), (-α + y j) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
      dsimp only [y, α]
      intro heq
      have hnat : (2 * j.val + 1 : ℕ) = r + 2 := by
        have hreal : ((2 * j.val + 1 : ℕ) : ℝ) = ((r + 2 : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast hreal
      omega
    have hne0 : P.eval (-α) ≠ 0 := by rw [hP_neg_α]; exact neg_ne_zero.mpr hprod_ne
    rw [hP_fact, Polynomial.eval_mul, Polynomial.eval_C] at hne0
    exact left_ne_zero_of_mul hne0
  let j₀ : Fin (s + 1) := ⟨0, Nat.zero_lt_succ s⟩
  have hP_ne_y0 : P.eval (-y j₀) ≠ 0 := by
    rw [hP_fact, Polynomial.eval_mul, Polynomial.eval_C]
    refine mul_ne_zero hc_ne ?_
    simp only [D, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
    dsimp only [y, x, j₀]
    linarith [Nat.cast_nonneg (α := ℝ) k.val]
  have hb0_ne : b j₀ ≠ 0 := by
    intro hb0
    apply hP_ne_y0
    simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_prod]
    have hprod0 : ∏ j : Fin (s + 1), (-y j₀ + y j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by ring)
    have hsum0 : ∑ j : Fin (s + 1),
        b j * (-y j₀ + α) * ∏ ℓ ∈ Finset.univ.erase j, (-y j₀ + y ℓ) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j = j₀
      · subst hj; simp [hb0]
      · have hzero : ∏ ℓ ∈ Finset.univ.erase j, (-y j₀ + y ℓ) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ j₀⟩) (by ring)
        rw [hzero, mul_zero]
    rw [hsum0, hprod0, sub_self]
  intro ha0
  apply hb0_ne
  dsimp only [b, j₀]
  simpa using congr_arg (fun z ↦ (2 : ℝ) ^ (r + 1) * z) ha0

end NonvanishingBiasConstant

/-! ### 3. Regularity of `f(x) = |x - x₀|^{r + 1}` in `C^{r, 1}([0, 1])` -/

section WorstCaseSmoothness

private noncomputable def signedAbsPow (p : Bool) (m : ℕ) (x : ℝ) : ℝ :=
  if p then |x| ^ m else if 0 ≤ x then x ^ m else -((-x) ^ m)

private theorem continuous_signedAbsPow (p : Bool) {m : ℕ} (hm : 1 ≤ m) :
    Continuous (signedAbsPow p m) := by
  cases p
  · unfold signedAbsPow
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Continuous.if_le (continuous_pow m)
      (continuous_neg.comp ((continuous_neg.comp continuous_id).pow m))
      continuous_const continuous_id fun x hx ↦ ?_
    have hx0 : x = 0 := hx.symm
    subst hx0
    simp [zero_pow (by omega : m ≠ 0)]
  · unfold signedAbsPow
    simp only [↓reduceIte]
    exact continuous_abs.pow m

private theorem hasDerivAt_signedAbsPow (p : Bool) {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    HasDerivAt (signedAbsPow p (m + 1)) (((m + 1 : ℕ) : ℝ) * signedAbsPow (!p) m x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : ∀ᶠ y in nhds x, y < 0 := isOpen_Iio.mem_nhds hx
    cases p
    · have h1 : HasDerivAt (fun y : ℝ ↦ -((-y) ^ (m + 1)))
          (((m + 1 : ℕ) : ℝ) * (-x) ^ m) x := by
        have hneg : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id x).neg
        have hpow := (hneg.pow (m + 1)).neg
        convert hpow using 1
        simp only [Nat.add_sub_cancel]
        ring
      refine h1.congr_of_eventuallyEq (hev.mono fun y hy ↦ ?_) |>.congr_deriv ?_
      · simp [signedAbsPow, not_le.mpr hy]
      · simp [signedAbsPow, abs_of_neg hx]
    · have h1 : HasDerivAt (fun y : ℝ ↦ (-y) ^ (m + 1))
          (-(((m + 1 : ℕ) : ℝ) * (-x) ^ m)) x := by
        have hneg : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id x).neg
        convert hneg.pow (m + 1) using 1
        simp only [Nat.add_sub_cancel]
        ring
      refine h1.congr_of_eventuallyEq (hev.mono fun y hy ↦ ?_) |>.congr_deriv ?_
      · simp [signedAbsPow, abs_of_neg hy]
      · simp [signedAbsPow, not_le.mpr hx]
  · have hval0 : signedAbsPow p (m + 1) 0 = 0 := by
      cases p <;> simp [signedAbsPow, zero_pow (Nat.succ_ne_zero m)]
    have hderiv0 : ((m + 1 : ℕ) : ℝ) * signedAbsPow (!p) m 0 = 0 := by
      cases p <;> simp [signedAbsPow, zero_pow (by omega : m ≠ 0)]
    rw [hderiv0, hasDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hlim : Filter.Tendsto (fun h : ℝ ↦ |h| ^ m) (nhds 0) (nhds 0) := by
      have ht : Filter.Tendsto (fun h : ℝ ↦ |h| ^ m) (nhds 0) (nhds (|(0 : ℝ)| ^ m)) :=
        ((continuous_abs.pow m).tendsto (0 : ℝ))
      simpa [zero_pow (by omega : m ≠ 0)] using ht
    filter_upwards [hlim.eventually (gt_mem_nhds hc)] with h hh
    have habs : |signedAbsPow p (m + 1) h| = |h| ^ (m + 1) := by
      cases p
      · by_cases hh0 : 0 ≤ h
        · simp [signedAbsPow, hh0, abs_of_nonneg hh0]
        · simp [signedAbsPow, hh0, abs_of_neg (lt_of_not_ge hh0)]
      · simp [signedAbsPow]
    rw [zero_add, hval0, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, habs,
      pow_succ]
    exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  · have hev : ∀ᶠ y in nhds x, 0 < y := isOpen_Ioi.mem_nhds hx
    cases p
    · have h1 : HasDerivAt (fun y : ℝ ↦ y ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * x ^ m) x := by
        simpa using hasDerivAt_pow (m + 1) x
      refine h1.congr_of_eventuallyEq (hev.mono fun y hy ↦ ?_) |>.congr_deriv ?_
      · simp [signedAbsPow, hy.le]
      · simp [signedAbsPow, abs_of_pos hx]
    · have h1 : HasDerivAt (fun y : ℝ ↦ y ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * x ^ m) x := by
        simpa using hasDerivAt_pow (m + 1) x
      refine h1.congr_of_eventuallyEq (hev.mono fun y hy ↦ ?_) |>.congr_deriv ?_
      · simp [signedAbsPow, abs_of_pos hy]
      · simp [signedAbsPow, hx.le]

private theorem contDiff_and_iteratedDeriv_signedAbsPow :
    ∀ (k : ℕ) (p : Bool) (m : ℕ), 1 ≤ m →
      ContDiff ℝ k (signedAbsPow p (m + k)) ∧
        ∀ x : ℝ, iteratedDeriv k (signedAbsPow p (m + k)) x =
          ((m + k).descFactorial k : ℝ) * signedAbsPow (xor p (k % 2 == 1)) m x
  | 0, p, m, hm => by
    refine ⟨contDiff_zero.mpr (continuous_signedAbsPow p hm), fun x ↦ ?_⟩
    simp [iteratedDeriv_zero]
  | k + 1, p, m, hm => by
    have hmk : 1 ≤ m + k := by omega
    have hderiv_eq : deriv (signedAbsPow p (m + (k + 1))) =
        fun x ↦ ((m + k + 1 : ℕ) : ℝ) * signedAbsPow (!p) (m + k) x := by
      ext x
      exact (hasDerivAt_signedAbsPow p hmk x).deriv
    have hdiff : Differentiable ℝ (signedAbsPow p (m + (k + 1))) :=
      fun x ↦ (hasDerivAt_signedAbsPow p hmk x).differentiableAt
    obtain ⟨hcd_ih, hit_ih⟩ := contDiff_and_iteratedDeriv_signedAbsPow k (!p) m hm
    have hcd_deriv : ContDiff ℝ k (deriv (signedAbsPow p (m + (k + 1)))) := by
      rw [hderiv_eq]
      exact contDiff_const.mul hcd_ih
    refine ⟨contDiff_succ_iff_deriv.mpr ⟨hdiff, by simp, hcd_deriv⟩, fun x ↦ ?_⟩
    rw [iteratedDeriv_succ', hderiv_eq, iteratedDeriv_const_mul_field, hit_ih x]
    have hdesc : ((m + (k + 1)).descFactorial (k + 1) : ℝ) =
        ((m + k + 1 : ℕ) : ℝ) * ((m + k).descFactorial k : ℝ) := by
      have hnat : (m + (k + 1)).descFactorial (k + 1) =
          (m + k + 1) * (m + k).descFactorial k := by
        rw [show m + (k + 1) = (m + k) + 1 by omega, Nat.succ_descFactorial_succ]
      exact_mod_cast hnat
    have hbool : xor (!p) (k % 2 == 1) = xor p ((k + 1) % 2 == 1) := by
      cases p <;> rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk, Nat.add_mod]
    rw [← mul_assoc, ← hdesc, hbool]

private theorem abs_signedAbsPow_one_sub_le (p : Bool) (s t : ℝ) :
    |signedAbsPow p 1 s - signedAbsPow p 1 t| ≤ |s - t| := by
  cases p
  · have heq : ∀ x : ℝ, signedAbsPow false 1 x = x := fun x ↦ by
      unfold signedAbsPow
      by_cases hx : 0 ≤ x <;> simp [hx]
    simp [heq]
  · simp only [signedAbsPow, ↓reduceIte, pow_one]
    exact abs_abs_sub_abs_le_abs_sub s t

private theorem iteratedDeriv_comp_sub_const (g : ℝ → ℝ) (x₀ : ℝ) :
    ∀ (k : ℕ) (x : ℝ), iteratedDeriv k (fun y ↦ g (y - x₀)) x = iteratedDeriv k g (x - x₀)
  | 0, x => by simp [iteratedDeriv_zero]
  | k + 1, x => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun y ↦ g (y - x₀)) = fun y ↦ iteratedDeriv k g (y - x₀) :=
      funext (iteratedDeriv_comp_sub_const g x₀ k)
    rw [hfun, deriv_comp_sub_const]

/-- For every `r : ℕ` and center `x₀ : ℝ`, the function `f(x) = |x - x₀|^{r + 1}` lies in
`C^{r, 1}([0, 1])` with Lipschitz constant `(r + 1)!` for its `r`-th derivative. -/
theorem hasHolderSmoothDerivOn_abs_sub_pow (r : ℕ) (x₀ : ℝ) :
    BSpline.HasHolderSmoothDerivOn (fun x ↦ |x - x₀| ^ (r + 1)) 0 1 r 1
      ((Nat.factorial (r + 1) : ℕ) : ℝ) := by
  let g : ℝ → ℝ := signedAbsPow true (1 + r)
  have hf_eq : (fun x : ℝ ↦ |x - x₀| ^ (r + 1)) = fun x ↦ g (x - x₀) := by
    ext x
    simp [g, signedAbsPow, add_comm]
  obtain ⟨hcd_g, hit_g⟩ := contDiff_and_iteratedDeriv_signedAbsPow r true 1 le_rfl
  have hcd_f : ContDiff ℝ r (fun x : ℝ ↦ |x - x₀| ^ (r + 1)) := by
    rw [hf_eq]
    exact hcd_g.comp (contDiff_id.sub contDiff_const)
  rw [BSpline.hasHolderSmoothDerivOn_iff]
  refine ⟨zero_lt_one, zero_lt_one, le_rfl, Nat.cast_nonneg _, hcd_f.contDiffOn, ?_⟩
  intro s hs t ht
  have hwithin : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin r (fun x ↦ |x - x₀| ^ (r + 1)) (Set.Icc 0 1) u =
        ((Nat.factorial (r + 1) : ℕ) : ℝ) *
          signedAbsPow (xor true (r % 2 == 1)) 1 (u - x₀) := by
    intro u hu
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hcd_f.contDiffAt hu]
    rw [hf_eq, iteratedDeriv_comp_sub_const, hit_g (u - x₀)]
    have hfac : (1 + r).descFactorial r = Nat.factorial (r + 1) := by
      rw [add_comm 1 r, Nat.descFactorial_eq_factorial_mul_choose]
      simp [Nat.factorial_succ, mul_comm]
    rw [hfac]
  rw [hwithin s hs, hwithin t ht, ← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (Nat.factorial (r + 1))), Real.rpow_one]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hlip := abs_signedAbsPow_one_sub_le (xor true (r % 2 == 1)) (s - x₀) (t - x₀)
  simpa [sub_sub_sub_cancel_right] using hlip

end WorstCaseSmoothness

/-! ### 4. Discrete Moment System, Midpoint Riemann Error, and Stability -/

section DiscreteMomentsStability

private noncomputable def discMomentMatrix (r m : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  fun k ℓ ↦ (1 / (2 * m + 1 : ℝ)) *
    ∑ s : Fin (2 * m + 1), (((s.val : ℝ) - (m : ℝ)) / (2 * m + 1 : ℝ)) ^ (k.val + ℓ.val)

private noncomputable def discAbsMomentVec (r m : ℕ) : Fin (r + 1) → ℝ :=
  fun k ↦ (1 / (2 * m + 1 : ℝ)) *
    ∑ s : Fin (2 * m + 1),
      (((s.val : ℝ) - (m : ℝ)) / (2 * m + 1 : ℝ)) ^ k.val *
        |(((s.val : ℝ) - (m : ℝ)) / (2 * m + 1 : ℝ))| ^ (r + 1)

private theorem abs_pow_sub_pow_le_on_half {x y : ℝ}
    (hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (hy : y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (d : ℕ) :
    |x ^ d - y ^ d| ≤ (d : ℝ) * |x - y| := by
  have hx1 : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy1 : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  induction d with
  | zero => simp
  | succ k ih =>
    have hyk : |y ^ k| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg y) hy1
    calc |x ^ (k + 1) - y ^ (k + 1)|
        = |x * (x ^ k - y ^ k) + (x - y) * y ^ k| := by ring_nf
      _ ≤ |x| * |x ^ k - y ^ k| + |x - y| * |y ^ k| :=
          (abs_add_le _ _).trans_eq (by simp only [abs_mul])
      _ ≤ 1 * ((k : ℝ) * |x - y|) + |x - y| * 1 := by gcongr
      _ = ((k + 1 : ℕ) : ℝ) * |x - y| := by push_cast; ring

private theorem midpoint_riemann_error {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg_cont : ContinuousOn g (Set.Icc (-1 / 2 : ℝ) (1 / 2)))
    (hg_lip : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∀ y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      |g x - g y| ≤ L * |x - y|)
    (m : ℕ) :
    |(∫ u in (-1 / 2 : ℝ)..(1 / 2), g u) -
        (1 / (2 * m + 1 : ℝ)) *
          ∑ s : Fin (2 * m + 1), g (((s.val : ℝ) - (m : ℝ)) / (2 * m + 1 : ℝ))| ≤
      L / (2 * m + 1 : ℝ) := by
  let N : ℕ := 2 * m + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let pts : ℕ → ℝ := fun k ↦ -1 / 2 + (k : ℝ) / (N : ℝ)
  let mid : Fin N → ℝ := fun s ↦ ((s.val : ℝ) - (m : ℝ)) / (N : ℝ)
  have hlen : ∀ s : Fin N, pts (s.val + 1) - pts s.val = 1 / (N : ℝ) := fun s ↦ by
    simp only [pts, Nat.cast_add, Nat.cast_one]; ring
  have hpts_le : ∀ s : Fin N, pts s.val ≤ pts (s.val + 1) := fun s ↦ by
    linarith [hlen s, show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
  have hpts_in : ∀ k ≤ N, pts k ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun k hk ↦ by
    refine ⟨by dsimp only [pts]; linarith [show (0 : ℝ) ≤ (k : ℝ) / (N : ℝ) by positivity], ?_⟩
    dsimp only [pts]
    have hdiv : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hk)
    linarith
  have hmid_in : ∀ s : Fin N, mid s ∈ Set.Icc (pts s.val) (pts (s.val + 1)) := fun s ↦ by
    have hN_eq : (N : ℝ) = 2 * (m : ℝ) + 1 := by dsimp only [N]; push_cast; ring
    constructor
    · dsimp only [pts, mid]
      rw [show -1 / 2 + (s.val : ℝ) / (N : ℝ) =
        ((s.val : ℝ) - (m : ℝ) - 1 / 2) / (N : ℝ) by rw [hN_eq]; field_simp [hN_pos.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
    · dsimp only [pts, mid]
      rw [show -1 / 2 + ((s.val + 1 : ℕ) : ℝ) / (N : ℝ) =
        ((s.val : ℝ) - (m : ℝ) + 1 / 2) / (N : ℝ) by
          push_cast; rw [hN_eq]; field_simp [hN_pos.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
  have hint_sub : ∀ k < N, IntervalIntegrable g MeasureTheory.volume (pts k) (pts (k + 1)) :=
    fun k hk ↦ (hg_cont.mono (by
      rw [Set.uIcc_of_le (by dsimp only [pts]; gcongr; exact Nat.le_succ k)]
      exact Set.Icc_subset_Icc (hpts_in k hk.le).1 (hpts_in (k + 1) hk).2)).intervalIntegrable
  have hsub_eq : (∫ u in (-1 / 2 : ℝ)..(1 / 2), g u) -
      (1 / (N : ℝ)) * ∑ s : Fin N, g (mid s) =
      ∑ s : Fin N, ∫ u in (pts s.val)..(pts (s.val + 1)), (g u - g (mid s)) := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (f := g) (a := pts) (n := N) hint_sub
    rw [show pts 0 = -1 / 2 by simp [pts],
      show pts N = 1 / 2 by dsimp only [pts]; rw [div_self hN_pos.ne']; ring] at hadj
    rw [← hadj, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    rw [show ∑ s : Fin N, (1 / (N : ℝ)) * g (mid s) =
        ∑ s : Fin N, ∫ _ in (pts s.val)..(pts (s.val + 1)), g (mid s) from
      Finset.sum_congr rfl fun s _ ↦ by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen s, mul_comm],
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦
      (intervalIntegral.integral_sub (hint_sub s.val s.isLt) intervalIntegrable_const).symm
  have hN_eq : (2 * m + 1 : ℝ) = (N : ℝ) := by dsimp only [N]; push_cast; ring
  rw [hN_eq]
  change |(∫ u in (-1 / 2 : ℝ)..(1 / 2), g u) - (1 / (N : ℝ)) * ∑ s : Fin N, g (mid s)| ≤
    L / (N : ℝ)
  rw [hsub_eq]
  calc |∑ s : Fin N, ∫ u in (pts s.val)..(pts (s.val + 1)), (g u - g (mid s))|
      ≤ ∑ s : Fin N, ∫ u in (pts s.val)..(pts (s.val + 1)), |g u - g (mid s)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦
          intervalIntegral.abs_integral_le_integral_abs (hpts_le s))
    _ ≤ ∑ s : Fin N, ∫ _ in (pts s.val)..(pts (s.val + 1)), (L / (N : ℝ)) := by
        refine Finset.sum_le_sum fun s _ ↦ intervalIntegral.integral_mono_on (hpts_le s) ?_
          intervalIntegrable_const fun u hu ↦ ?_
        · exact ((hg_cont.mono (by
            rw [Set.uIcc_of_le (hpts_le s)]
            exact Set.Icc_subset_Icc (hpts_in s.val s.isLt.le).1
              (hpts_in (s.val + 1) s.isLt).2)).sub continuousOn_const).abs.intervalIntegrable
        · have hu_in : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
            ⟨(hpts_in s.val s.isLt.le).1.trans hu.1, hu.2.trans (hpts_in (s.val + 1) s.isLt).2⟩
          have hm_in : mid s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
            ⟨(hpts_in s.val s.isLt.le).1.trans (hmid_in s).1,
              (hmid_in s).2.trans (hpts_in (s.val + 1) s.isLt).2⟩
          have hdist : |u - mid s| ≤ 1 / (N : ℝ) :=
            abs_le.mpr ⟨by linarith [hu.1, (hmid_in s).2, hlen s],
              by linarith [hu.2, (hmid_in s).1, hlen s]⟩
          exact (hg_lip u hu_in (mid s) hm_in).trans
            ((mul_le_mul_of_nonneg_left hdist hL).trans_eq (by ring))
    _ = L / (N : ℝ) := by
        simp only [intervalIntegral.integral_const, smul_eq_mul, hlen, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne']

private theorem abs_discMomentMatrix_sub_le (r m : ℕ) (k ℓ : Fin (r + 1)) :
    |momentMatrix r k ℓ - discMomentMatrix r m k ℓ| ≤ (2 * r + 1 : ℝ) / (2 * m + 1 : ℝ) := by
  have hlip : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∀ y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      |x ^ (k.val + ℓ.val) - y ^ (k.val + ℓ.val)| ≤ (2 * r + 1 : ℝ) * |x - y| := fun x hx y hy ↦ by
    refine (abs_pow_sub_pow_le_on_half hx hy (k.val + ℓ.val)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have : k.val + ℓ.val ≤ 2 * r + 1 := by omega
    exact_mod_cast this
  simpa [momentMatrix_apply, discMomentMatrix] using midpoint_riemann_error (by positivity)
    (continuous_pow (k.val + ℓ.val)).continuousOn hlip m

private theorem abs_discAbsMomentVec_sub_le (r m : ℕ) (k : Fin (r + 1)) :
    |absMomentVec r k - discAbsMomentVec r m k| ≤ (2 * r + 1 : ℝ) / (2 * m + 1 : ℝ) := by
  have hlip : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∀ y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      |x ^ k.val * |x| ^ (r + 1) - y ^ k.val * |y| ^ (r + 1)| ≤ (2 * r + 1 : ℝ) * |x - y| := by
    intro x hx y hy
    have hx1 : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy1 : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hax_in : |x| ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
      ⟨by linarith [abs_nonneg x], abs_le.mpr ⟨by linarith [hx.1], hx.2⟩⟩
    have hay_in : |y| ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
      ⟨by linarith [abs_nonneg y], abs_le.mpr ⟨by linarith [hy.1], hy.2⟩⟩
    have h1 : |x ^ k.val - y ^ k.val| ≤ (k.val : ℝ) * |x - y| :=
      abs_pow_sub_pow_le_on_half hx hy k.val
    have h2 : |(|x| ^ (r + 1)) - (|y| ^ (r + 1))| ≤ ((r + 1 : ℕ) : ℝ) * |x - y| :=
      (abs_pow_sub_pow_le_on_half hax_in hay_in (r + 1)).trans
        (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) (Nat.cast_nonneg _))
    have hax_pow : |(|x| ^ (r + 1))| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg (abs_nonneg x) _)]
      exact pow_le_one₀ (abs_nonneg x) hx1
    have hy_pow : |y ^ k.val| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg y) hy1
    calc |x ^ k.val * |x| ^ (r + 1) - y ^ k.val * |y| ^ (r + 1)|
        = |(x ^ k.val - y ^ k.val) * |x| ^ (r + 1) +
            y ^ k.val * (|x| ^ (r + 1) - |y| ^ (r + 1))| := by ring_nf
      _ ≤ |x ^ k.val - y ^ k.val| * |(|x| ^ (r + 1))| +
            |y ^ k.val| * |(|x| ^ (r + 1)) - (|y| ^ (r + 1))| :=
          (abs_add_le _ _).trans_eq (by simp only [abs_mul])
      _ ≤ ((k.val : ℝ) * |x - y|) * 1 + 1 * (((r + 1 : ℕ) : ℝ) * |x - y|) := by gcongr
      _ = ((k.val + r + 1 : ℕ) : ℝ) * |x - y| := by push_cast; ring
      _ ≤ (2 * r + 1 : ℝ) * |x - y| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have : k.val + r + 1 ≤ 2 * r + 1 := by omega
          exact_mod_cast this
  simpa [absMomentVec_apply, discAbsMomentVec] using midpoint_riemann_error (by positivity)
    ((continuous_pow k.val).mul (continuous_abs.pow (r + 1))).continuousOn hlip m

private theorem exists_momentMatrix_coercive (r : ℕ) :
    ∃ lam > 0, ∀ x : Fin (r + 1) → ℝ,
      lam * ∑ k : Fin (r + 1), (x k) ^ 2 ≤
        ∑ k : Fin (r + 1), ∑ ℓ : Fin (r + 1), x k * momentMatrix r k ℓ * x ℓ := by
  let Q : EuclideanSpace ℝ (Fin (r + 1)) → ℝ :=
    fun v ↦ ∑ k : Fin (r + 1), ∑ ℓ : Fin (r + 1), v k * momentMatrix r k ℓ * v ℓ
  have hQ_cont : Continuous Q :=
    continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun ℓ _ ↦
      ((PiLp.continuous_apply 2 _ k).mul continuous_const).mul (PiLp.continuous_apply 2 _ ℓ)
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1).Nonempty :=
    ⟨EuclideanSpace.single ⟨0, Nat.zero_lt_succ r⟩ (1 : ℝ), by
      rw [mem_sphere_zero_iff_norm, PiLp.norm_single]; simp⟩
  obtain ⟨v₀, hv₀, hmin⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (r +
      1))) 1).exists_isMinOn hne hQ_cont.continuousOn
  have hv₀_ne : (fun k : Fin (r + 1) ↦ v₀ k) ≠ 0 := by
    intro h0
    have hv0 : v₀ = 0 := by ext k; exact congr_fun h0 k
    rw [mem_sphere_zero_iff_norm, hv0, norm_zero] at hv₀
    exact zero_ne_one hv₀
  refine ⟨Q v₀, momentMatrix_posDef r (fun k ↦ v₀ k) hv₀_ne, fun x ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin (r + 1)) := WithLp.toLp 2 x
  have hnorm_sq : ‖v‖ ^ 2 = ∑ k : Fin (r + 1), (x k) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  by_cases hv : v = 0
  · have hx0 : ∀ k, x k = 0 := fun k ↦ by
      have := congr_fun (congr_arg WithLp.ofLp hv) k; simpa [v] using this
    simp [hx0]
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : EuclideanSpace ℝ (Fin (r + 1)) := ‖v‖⁻¹ • v
    have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    have hscale : Q v = ‖v‖ ^ 2 * Q u := by
      simp only [Q, u, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
      field_simp [hpos.ne']
    rw [← hnorm_sq]
    change Q v₀ * ‖v‖ ^ 2 ≤ Q v
    rw [hscale, mul_comm (Q v₀)]
    exact mul_le_mul_of_nonneg_left (hmin hu) (sq_nonneg _)

private theorem exists_disc_coeff_lower_bound (r : ℕ) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m → ∀ c : Fin (r + 1) → ℝ,
      discMomentMatrix r m *ᵥ c = discAbsMomentVec r m →
        |tightBiasCoeff r ⟨0, Nat.zero_lt_succ r⟩| / 2 ≤ |c ⟨0, Nat.zero_lt_succ r⟩| := by
  obtain ⟨lam, hlam, hcoerc⟩ := exists_momentMatrix_coercive r
  let a := tightBiasCoeff r
  let a₀ : ℝ := a ⟨0, Nat.zero_lt_succ r⟩
  have ha₀_pos : 0 < |a₀| := abs_pos.mpr (tightBias_moment_nonvanishing r)
  let A : ℝ := 1 + ∑ ℓ : Fin (r + 1), |a ℓ|
  have hA_pos : 0 < A := by
    have : 0 ≤ ∑ ℓ : Fin (r + 1), |a ℓ| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let δ : ℝ := min (lam / (2 * (r + 1 : ℝ))) (lam * |a₀| / (4 * A * (r + 1 : ℝ)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  let M₀ : ℕ := Nat.ceil ((2 * r + 1 : ℝ) / δ) + 1
  refine ⟨M₀, by omega, fun m hm c hc ↦ ?_⟩
  let ε : ℝ := (2 * r + 1 : ℝ) / (2 * m + 1 : ℝ)
  have hε_nonneg : 0 ≤ ε := by positivity
  have hε_le_δ : ε ≤ δ := by
    have hceil : (2 * r + 1 : ℝ) / δ ≤ (2 * m + 1 : ℝ) := by
      have h1 : (2 * r + 1 : ℝ) / δ ≤ (M₀ : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((2 * r + 1 : ℝ) / δ) ≤ M₀))
      have h2 : (M₀ : ℝ) ≤ (2 * m + 1 : ℝ) := by exact_mod_cast (by omega : M₀ ≤ 2 * m + 1)
      exact h1.trans h2
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * m + 1)).mpr
      (by linarith [(div_le_iff₀ hδ_pos).mp hceil])
  have hε1 : ε * (r + 1 : ℝ) ≤ lam / 2 := by
    have h1 : ε ≤ lam / (2 * (r + 1 : ℝ)) := hε_le_δ.trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (r + 1 : ℝ))).mp h1
    linarith
  have hε2 : ε * A * (r + 1 : ℝ) ≤ lam * |a₀| / 4 := by
    have h1 : ε ≤ lam * |a₀| / (4 * A * (r + 1 : ℝ)) := hε_le_δ.trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * A * (r + 1 : ℝ))).mp h1
    linarith
  let e : Fin (r + 1) → ℝ := c - a
  let S : ℝ := ∑ k : Fin (r + 1), (e k) ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs : (∑ k : Fin (r + 1), |e k|) ^ 2 ≤ (r + 1 : ℝ) * S := by
    simpa [S, Finset.card_univ, Fintype.card_fin, sq_abs] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (r + 1)))) (f := fun k ↦ |e k|)
  have hquad_diff :
      |∑ k : Fin (r + 1), ∑ ℓ : Fin (r + 1),
          e k * (momentMatrix r k ℓ - discMomentMatrix r m k ℓ) * e ℓ| ≤
        (lam / 2) * S := by
    calc |∑ k : Fin (r + 1), ∑ ℓ : Fin (r + 1),
            e k * (momentMatrix r k ℓ - discMomentMatrix r m k ℓ) * e ℓ|
        ≤ ∑ k : Fin (r + 1), ∑ ℓ : Fin (r + 1),
            |e k| * ε * |e ℓ| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_discMomentMatrix_sub_le r m k ℓ) (abs_nonneg _))
            (abs_nonneg _)
      _ = ε * (∑ k : Fin (r + 1), |e k|) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
      _ ≤ ε * ((r + 1 : ℝ) * S) := mul_le_mul_of_nonneg_left hcs hε_nonneg
      _ = (ε * (r + 1 : ℝ)) * S := by ring
      _ ≤ (lam / 2) * S := mul_le_mul_of_nonneg_right hε1 hS_nonneg
  have hlower : (lam / 2) * S ≤ ∑ k : Fin (r + 1), e k * (discMomentMatrix r m *ᵥ e) k := by
    have hsplit : ∑ k : Fin (r + 1), e k * (discMomentMatrix r m *ᵥ e) k =
        (∑ k : Fin (r + 1), ∑ ℓ : Fin (r + 1), e k * momentMatrix r k ℓ * e ℓ) -
          (∑ k : Fin (r + 1), ∑ ℓ : Fin (r + 1),
            e k * (momentMatrix r k ℓ - discMomentMatrix r m k ℓ) * e ℓ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
    rw [hsplit]
    have h1 := hcoerc e
    have h2 := (abs_le.mp hquad_diff).2
    linarith
  have hres_bound : ∀ k : Fin (r + 1), |(discMomentMatrix r m *ᵥ e) k| ≤ ε * A := fun k ↦ by
    have hMe : discMomentMatrix r m *ᵥ e =
        (discAbsMomentVec r m - absMomentVec r) +
          (momentMatrix r - discMomentMatrix r m) *ᵥ a := by
      ext j
      have h1 := congr_fun hc j
      have h2 := congr_fun (momentMatrix_mulVec_tightBiasCoeff r) j
      simp only [e, Matrix.mulVec_sub, Matrix.sub_mulVec, Pi.sub_apply, Pi.add_apply]
      linarith
    rw [hMe, Pi.add_apply, Pi.sub_apply]
    calc |(discAbsMomentVec r m k - absMomentVec r k) +
            ((momentMatrix r - discMomentMatrix r m) *ᵥ a) k|
        ≤ |discAbsMomentVec r m k - absMomentVec r k| +
            |((momentMatrix r - discMomentMatrix r m) *ᵥ a) k| := abs_add_le _ _
      _ ≤ ε + ∑ ℓ : Fin (r + 1), ε * |a ℓ| := by
          refine add_le_add ?_ ?_
          · rw [abs_sub_comm]; exact abs_discAbsMomentVec_sub_le r m k
          · simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (abs_discMomentMatrix_sub_le r m k ℓ) (abs_nonneg _)
      _ = ε * A := by rw [← Finset.mul_sum]; dsimp only [A]; ring
  have hupper : ∑ k : Fin (r + 1), e k * (discMomentMatrix r m *ᵥ e) k ≤
      (ε * A) * ∑ k : Fin (r + 1), |e k| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc e k * (discMomentMatrix r m *ᵥ e) k
        ≤ |e k * (discMomentMatrix r m *ᵥ e) k| := le_abs_self _
      _ = |e k| * |(discMomentMatrix r m *ᵥ e) k| := abs_mul _ _
      _ ≤ |e k| * (ε * A) := mul_le_mul_of_nonneg_left (hres_bound k) (abs_nonneg _)
      _ = ε * A * |e k| := by ring
  have hS_bound : (lam / 2) ^ 2 * S ≤ (ε * A) ^ 2 * (r + 1 : ℝ) := by
    have hsq : ((lam / 2) * S) ^ 2 ≤ ((ε * A) * ∑ k : Fin (r + 1), |e k|) ^ 2 :=
      (sq_le_sq₀ (by positivity) (by positivity)).mpr (hlower.trans hupper)
    have hsq2 : ((lam / 2) * S) ^ 2 ≤ (ε * A) ^ 2 * (r + 1 : ℝ) * S := by
      calc ((lam / 2) * S) ^ 2 ≤ (ε * A) ^ 2 * (∑ k : Fin (r + 1), |e k|) ^ 2 := by
            simpa [mul_pow] using hsq
        _ ≤ (ε * A) ^ 2 * ((r + 1 : ℝ) * S) := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = (ε * A) ^ 2 * (r + 1 : ℝ) * S := by ring
    rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
    · rw [← hS0, mul_zero]; positivity
    · have hmul : (lam / 2) ^ 2 * S * S ≤ (ε * A) ^ 2 * (r + 1 : ℝ) * S := by
        linarith [show ((lam / 2) * S) ^ 2 = (lam / 2) ^ 2 * S * S by ring]
      exact le_of_mul_le_mul_right hmul hSpos
  have he0_sq : (e ⟨0, Nat.zero_lt_succ r⟩) ^ 2 ≤ (|a₀| / 2) ^ 2 := by
    have h1 : (lam / 2) ^ 2 * (e ⟨0, Nat.zero_lt_succ r⟩) ^ 2 ≤ (lam / 2) ^ 2 * S :=
      mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)) (sq_nonneg _)
    have h2 : (ε * A) ^ 2 * (r + 1 : ℝ) ≤ (lam / 2) ^ 2 * (|a₀| / 2) ^ 2 := by
      have hr1 : (1 : ℝ) ≤ (r + 1 : ℝ) := by exact_mod_cast Nat.succ_pos r
      have hr_sq : (r + 1 : ℝ) ≤ (r + 1 : ℝ) ^ 2 := by nlinarith
      calc (ε * A) ^ 2 * (r + 1 : ℝ)
          ≤ (ε * A) ^ 2 * (r + 1 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hr_sq (sq_nonneg _)
        _ = (ε * A * (r + 1 : ℝ)) ^ 2 := by ring
        _ ≤ (lam * |a₀| / 4) ^ 2 := (sq_le_sq₀ (by positivity) (by positivity)).mpr hε2
        _ = (lam / 2) ^ 2 * (|a₀| / 2) ^ 2 := by ring
    have hlam2 : 0 < (lam / 2) ^ 2 := by positivity
    exact le_of_mul_le_mul_left (h1.trans (hS_bound.trans h2)) hlam2
  have he0_abs : |c ⟨0, Nat.zero_lt_succ r⟩ - a₀| ≤ |a₀| / 2 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
    exact he0_sq
  have htri : |a₀| - |c ⟨0, Nat.zero_lt_succ r⟩| ≤ |c ⟨0, Nat.zero_lt_succ r⟩ - a₀| := by
    rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
  linarith

end DiscreteMomentsStability

/-! ### 5. Bridge to `localPolyProj` and Main Lemma `lem:biastight` -/

section LocalBiasLowerBoundMain

private theorem sum_fin_euclidean_apply {n ι : ℕ} (g : Fin ι → EuclideanSpace ℝ (Fin n))
    (t : Fin n) : (∑ j : Fin ι, g j) t = ∑ j : Fin ι, g j t := by
  simp

private theorem exists_coeffs_span_range {n r : ℕ}
    (φ : Fin (r + 1) → EuclideanSpace ℝ (Fin n)) {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ Submodule.span ℝ (Set.range φ)) :
    ∃ d : Fin (r + 1) → ℝ, v = ∑ ℓ : Fin (r + 1), d ℓ • φ ℓ := by
  induction hv using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨k, rfl⟩ := hx
    exact ⟨fun ℓ ↦ if ℓ = k then 1 else 0, (Finset.sum_eq_single k
      (fun ℓ _ hℓk ↦ by simp [hℓk]) (fun hk ↦ absurd (Finset.mem_univ k) hk) |>.trans
      (by simp)).symm⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨dx, rfl⟩ := hx; obtain ⟨dy, rfl⟩ := hy
    exact ⟨dx + dy, by simp [add_smul, Finset.sum_add_distrib]⟩
  | smul a _ _ hx =>
    obtain ⟨dx, rfl⟩ := hx
    exact ⟨fun ℓ ↦ a * dx ℓ, by simp [Finset.smul_sum, smul_smul]⟩

private theorem card_symmInterval_interior {n : ℕ} (i : Fin n) {m : ℕ}
    (hm_left : m ≤ i.val) (hm_right : i.val + m < n) :
    (symmInterval i m).card = 2 * m + 1 := by
  have hmin : min (i.val + m) (n - 1) = i.val + m := min_eq_left (by omega)
  rw [symmInterval_def, card_Icc_fin (Fin.mk_le_mk.mpr (by omega))]
  dsimp only
  omega

private theorem exists_disc_normal_eq_for_symmInterval (r : ℕ) {n : ℕ} (i : Fin n) {m : ℕ}
    (hm_left : m ≤ i.val) (hm_right : i.val + m < n) :
    let J := symmInterval i m
    let x₀ : ℝ := ((i.val + 1 : ℕ) : ℝ) / (n : ℝ)
    let f : ℝ → ℝ := fun x ↦ |x - x₀| ^ (r + 1)
    let θstar : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun t : Fin n ↦ f (((t.val + 1 : ℕ) : ℝ) / (n : ℝ))
    ∃ c : Fin (r + 1) → ℝ,
      discMomentMatrix r m *ᵥ c = discAbsMomentVec r m ∧
        localPolyProj r J θstar i = (((J.card : ℝ) / (n : ℝ)) ^ (r + 1)) *
          c ⟨0, Nat.zero_lt_succ r⟩ := by
  intro J x₀ f θstar
  have hJ_card : J.card = 2 * m + 1 := card_symmInterval_interior i hm_left hm_right
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  have hN_pos : (0 : ℝ) < (2 * m + 1 : ℝ) := by positivity
  let h : ℝ := (J.card : ℝ) / (n : ℝ)
  have hh_eq : h = (2 * m + 1 : ℝ) / (n : ℝ) := by
    dsimp only [h]; rw [hJ_card]; push_cast; rfl
  have hh_pos : 0 < h := by rw [hh_eq]; positivity
  let u : Fin n → ℝ := fun t ↦ ((t.val : ℝ) - (i.val : ℝ)) / (2 * m + 1 : ℝ)
  let φ : Fin (r + 1) → EuclideanSpace ℝ (Fin n) :=
    fun k ↦ WithLp.toLp 2 fun t : Fin n ↦ if t ∈ J then (u t) ^ k.val else 0
  have hspan_eq : polyOnInterval n r J = Submodule.span ℝ (Set.range φ) := by
    rw [polyOnInterval_def]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      dsimp only
      have hexp : intervalMonomialVec n J k.val =
          ∑ j : Fin (k.val + 1),
            ((k.val.choose j.val : ℝ) * ((i.val + 1 : ℕ) : ℝ) ^ (k.val - j.val) *
              (2 * m + 1 : ℝ) ^ j.val) • φ ⟨j.val, by omega⟩ := by
        ext t
        rw [intervalMonomialVec_apply, sum_fin_euclidean_apply]
        by_cases ht : t ∈ J
        · simp only [ht, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, φ]
          have hlin : ((t.val + 1 : ℕ) : ℝ) =
              (2 * m + 1 : ℝ) * u t + ((i.val + 1 : ℕ) : ℝ) := by
            dsimp only [u]; push_cast; field_simp [hN_pos.ne']; ring
          rw [hlin, add_pow, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_pow]; ring
        · simp [ht, φ]
      rw [hexp]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      have hexp : φ k =
          ∑ j : Fin (k.val + 1),
            ((k.val.choose j.val : ℝ) * (-((i.val + 1 : ℕ) : ℝ)) ^ (k.val - j.val) /
              (2 * m + 1 : ℝ) ^ k.val) • intervalMonomialVec n J j.val := by
        ext t
        rw [sum_fin_euclidean_apply]
        simp only [φ, PiLp.smul_apply, smul_eq_mul, intervalMonomialVec_apply]
        by_cases ht : t ∈ J
        · simp only [ht, ↓reduceIte]
          have hlin : u t =
              (((t.val + 1 : ℕ) : ℝ) + (-((i.val + 1 : ℕ) : ℝ))) / (2 * m + 1 : ℝ) := by
            dsimp only [u]; push_cast; ring
          rw [hlin, div_pow, add_pow, ← Fin.sum_univ_eq_sum_range, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        · simp [ht]
      rw [hexp]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨j.val, by omega⟩, rfl⟩)
  let p := (polyOnInterval n r J).starProjection θstar
  have hp_mem : p ∈ Submodule.span ℝ (Set.range φ) := by
    rw [← hspan_eq]; exact Submodule.starProjection_apply_mem _ _
  obtain ⟨d, hd⟩ := exists_coeffs_span_range φ hp_mem
  let c : Fin (r + 1) → ℝ := fun ℓ ↦ d ℓ / h ^ (r + 1)
  have hhr_ne : h ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) hh_pos.ne'
  have hd_eq : ∀ ℓ, d ℓ = h ^ (r + 1) * c ℓ := fun ℓ ↦ by
    dsimp only [c]; field_simp [hhr_ne]
  have hsum_J : ∀ F : ℝ → ℝ,
      ∑ t ∈ J, F (u t) = ∑ s : Fin (2 * m + 1), F (((s.val : ℝ) - (m : ℝ)) / (2 * m + 1 : ℝ)) := by
    intro F
    symm
    refine Finset.sum_bij (fun (s : Fin (2 * m + 1)) _ ↦ (⟨i.val - m + s.val, by omega⟩ : Fin n))
      (fun s _ ↦ by
        rw [mem_symmInterval]; dsimp only; omega)
      (fun s₁ _ s₂ _ h ↦ Fin.ext (by have := Fin.ext_iff.mp h; dsimp at this; omega))
      (fun t ht ↦ by
        rw [mem_symmInterval] at ht
        exact ⟨⟨t.val - (i.val - m), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      fun s _ ↦ ?_
    congr 1
    dsimp only [u]
    have hnat : ((i.val - m + s.val : ℕ) : ℝ) - (i.val : ℝ) = (s.val : ℝ) - (m : ℝ) := by
      have : (i.val - m + s.val : ℕ) + m = i.val + s.val := by omega
      have hcast : ((i.val - m + s.val : ℕ) : ℝ) + (m : ℝ) = (i.val : ℝ) + (s.val : ℝ) := by
        exact_mod_cast this
      linarith
    rw [hnat]
  refine ⟨c, ?_, ?_⟩
  · ext k
    have horth : inner ℝ (φ k) (θstar - p) = 0 := by
      rw [real_inner_comm]
      exact Submodule.starProjection_inner_eq_zero θstar (φ k) (by
        rw [hspan_eq]; exact Submodule.subset_span ⟨k, rfl⟩)
    rw [inner_sub_right, sub_eq_zero] at horth
    have hlhs : inner ℝ (φ k) p =
        (2 * m + 1 : ℝ) * h ^ (r + 1) * (discMomentMatrix r m *ᵥ c) k := by
      rw [hd, inner_sum]
      have hinner : ∀ ℓ : Fin (r + 1),
          inner ℝ (φ k) (d ℓ • φ ℓ) =
            (2 * m + 1 : ℝ) * h ^ (r + 1) * (discMomentMatrix r m k ℓ * c ℓ) := fun ℓ ↦ by
        rw [inner_smul_right, PiLp.inner_apply]
        have hdot : ∑ t : Fin n, inner ℝ (φ k t) (φ ℓ t) =
            ∑ t ∈ J, (u t) ^ (k.val + ℓ.val) := by
          calc ∑ t : Fin n, inner ℝ (φ k t) (φ ℓ t)
              = ∑ t : Fin n, (if t ∈ J then (u t) ^ (k.val + ℓ.val) else 0) := by
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                by_cases ht : t ∈ J
                · simp [φ, ht, RCLike.inner_apply, pow_add, mul_comm]
                · simp [φ, ht]
            _ = ∑ t ∈ J, (u t) ^ (k.val + ℓ.val) := by simp [Finset.sum_ite_mem]
        rw [hdot, hsum_J (fun z ↦ z ^ (k.val + ℓ.val)), hd_eq ℓ]
        dsimp only [discMomentMatrix]
        field_simp [hN_pos.ne']
      simp_rw [hinner, ← Finset.mul_sum]
      rfl
    have hrhs : inner ℝ (φ k) θstar =
        (2 * m + 1 : ℝ) * h ^ (r + 1) * discAbsMomentVec r m k := by
      rw [PiLp.inner_apply]
      have hdot : ∑ t : Fin n, inner ℝ (φ k t) (θstar t) =
          h ^ (r + 1) * ∑ t ∈ J, (u t) ^ k.val * |u t| ^ (r + 1) := by
        calc ∑ t : Fin n, inner ℝ (φ k t) (θstar t)
            = ∑ t : Fin n, (if t ∈ J then
                h ^ (r + 1) * ((u t) ^ k.val * |u t| ^ (r + 1)) else 0) := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              by_cases ht : t ∈ J
              · have hfx : θstar t = h ^ (r + 1) * |u t| ^ (r + 1) := by
                  have hsub : ((t.val + 1 : ℕ) : ℝ) / (n : ℝ) - x₀ = h * u t := by
                    dsimp only [x₀, u]; rw [hh_eq]; push_cast
                    field_simp [hn_pos.ne', hN_pos.ne']; ring
                  simp only [θstar, f, hsub, abs_mul, abs_of_pos hh_pos, mul_pow]
                simp [φ, ht, hfx, RCLike.inner_apply]
                ring
              · simp [φ, ht]
          _ = ∑ t ∈ J, h ^ (r + 1) * ((u t) ^ k.val * |u t| ^ (r + 1)) := by
              simp [Finset.sum_ite_mem]
          _ = h ^ (r + 1) * ∑ t ∈ J, (u t) ^ k.val * |u t| ^ (r + 1) := by
              rw [Finset.mul_sum]
      rw [hdot, hsum_J (fun z ↦ z ^ k.val * |z| ^ (r + 1))]
      dsimp only [discAbsMomentVec]
      field_simp [hN_pos.ne']
    rw [hlhs, hrhs] at horth
    exact mul_left_cancel₀ (mul_ne_zero hN_pos.ne' hhr_ne) horth.symm
  · rw [localPolyProj_def]
    change p i = h ^ (r + 1) * c ⟨0, Nat.zero_lt_succ r⟩
    rw [hd, sum_fin_euclidean_apply, Finset.sum_eq_single ⟨0, Nat.zero_lt_succ r⟩]
    · have hiJ : i ∈ J := self_mem_symmInterval i m
      simp [φ, hiJ, hd_eq]
    · intro ℓ _ hℓ0
      have hval : ℓ.val ≠ 0 := fun h0 ↦ hℓ0 (Fin.ext h0)
      have hui : u i = 0 := by simp [u]
      simp [φ, hui, zero_pow hval]
    · intro h0; exact absurd (Finset.mem_univ _) h0

/-- Lemma `lem:biastight` (`tightbias.tex:1-18`), proved uniformly for all integer degrees
`r : ℕ`: for every interior symmetric interval `J = [i ± m]` with `m ≥ M₀`, the worst-case
`C^{r, 1}` function `f(x) = |x - i/n|^{r + 1}` attains local bias at least
`C_r * (|J| / n)^{r + 1}`. -/
theorem lem_biastight (r : ℕ) :
    ∃ C_r > 0, ∃ M₀ : ℕ, 1 ≤ M₀ ∧
      ∀ {n : ℕ} (i : Fin n) (m : ℕ), M₀ ≤ m → m ≤ i.val → i.val + m < n →
        let J := symmInterval i m
        let x₀ : ℝ := ((i.val + 1 : ℕ) : ℝ) / (n : ℝ)
        let f : ℝ → ℝ := fun x ↦ |x - x₀| ^ (r + 1)
        let θstar : EuclideanSpace ℝ (Fin n) :=
          WithLp.toLp 2 fun t : Fin n ↦ f (((t.val + 1 : ℕ) : ℝ) / (n : ℝ))
        BSpline.HasHolderSmoothDerivOn f 0 1 r 1 ((Nat.factorial (r + 1) : ℕ) : ℝ) ∧
          C_r * (((J.card : ℝ) / (n : ℝ)) ^ (r + 1)) ≤
            max |biasPos r i J θstar| |biasNeg r i J θstar| := by
  obtain ⟨M₀, hM₀_ge, hM₀⟩ := exists_disc_coeff_lower_bound r
  refine ⟨|tightBiasCoeff r ⟨0, Nat.zero_lt_succ r⟩| / 2,
    half_pos (abs_pos.mpr (tightBias_moment_nonvanishing r)), M₀, hM₀_ge,
    fun {n} i m hm hm_left hm_right ↦ ?_⟩
  dsimp only
  refine ⟨hasHolderSmoothDerivOn_abs_sub_pow r _, ?_⟩
  let J := symmInterval i m
  let x₀ : ℝ := ((i.val + 1 : ℕ) : ℝ) / (n : ℝ)
  let f : ℝ → ℝ := fun x ↦ |x - x₀| ^ (r + 1)
  let θstar : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun t : Fin n ↦ f (((t.val + 1 : ℕ) : ℝ) / (n : ℝ))
  obtain ⟨c, hc_eq, hproj_eq⟩ := exists_disc_normal_eq_for_symmInterval r i hm_left hm_right
  have hc0 : |tightBiasCoeff r ⟨0, Nat.zero_lt_succ r⟩| / 2 ≤ |c ⟨0, Nat.zero_lt_succ r⟩| :=
    hM₀ m hm c hc_eq
  have hθi : θstar i = 0 := by
    simp [θstar, f, x₀, zero_pow (Nat.succ_ne_zero r)]
  have hiJ : i ∈ J := self_mem_symmInterval i m
  have hJ_mem : J ∈ subintervalsContaining i J :=
    mem_subintervalsContaining.mpr ⟨symmInterval_mem_discreteIntervals i m, hiJ, Finset.Subset.rfl⟩
  have hpos_ge : localPolyProj r J θstar i ≤ biasPos r i J θstar := by
    rw [biasPos_def, dite_eq_left hiJ]
    have hsup := Finset.le_sup' (fun I ↦ localPolyProj r I θstar i - θstar i) hJ_mem
    simpa only [hθi, sub_zero] using hsup
  have hneg_le : biasNeg r i J θstar ≤ localPolyProj r J θstar i := by
    rw [biasNeg_def, dite_eq_left hiJ]
    have hinf := Finset.inf'_le (fun I ↦ localPolyProj r I θstar i - θstar i) hJ_mem
    simpa only [hθi, sub_zero] using hinf
  have habs_le : |localPolyProj r J θstar i| ≤
      max |biasPos r i J θstar| |biasNeg r i J θstar| := by
    rcases le_total 0 (localPolyProj r J θstar i) with hle | hle
    · rw [abs_of_nonneg hle]
      exact (hpos_ge.trans (le_abs_self _)).trans (le_max_left _ _)
    · rw [abs_of_nonpos hle]
      have hneg_abs : -localPolyProj r J θstar i ≤ |biasNeg r i J θstar| := by
        rw [abs_of_nonpos (biasNeg_nonpos r hiJ θstar)]; linarith
      exact hneg_abs.trans (le_max_right _ _)
  have hh_nonneg : 0 ≤ ((J.card : ℝ) / (n : ℝ)) ^ (r + 1) := by positivity
  calc |tightBiasCoeff r ⟨0, Nat.zero_lt_succ r⟩| / 2 * (((J.card : ℝ) / (n : ℝ)) ^ (r + 1))
      ≤ |c ⟨0, Nat.zero_lt_succ r⟩| * (((J.card : ℝ) / (n : ℝ)) ^ (r + 1)) :=
        mul_le_mul_of_nonneg_right hc0 hh_nonneg
    _ = |localPolyProj r J θstar i| := by
        rw [hproj_eq, abs_mul, abs_of_nonneg hh_nonneg, mul_comm]
    _ ≤ max |biasPos r i J θstar| |biasNeg r i J θstar| := habs_le

end LocalBiasLowerBoundMain

end Papers.arxiv_2410_03041

end
