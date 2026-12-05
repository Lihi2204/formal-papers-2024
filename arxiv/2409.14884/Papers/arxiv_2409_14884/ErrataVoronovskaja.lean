module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaranjan Pradhan, Madan Mohan Soren,
   "Weighted Approximation By Max-Product Generalized Exponential Sampling Series",
   arXiv:2409.14884, https://arxiv.org/abs/2409.14884. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14884.Voronovskaja

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Voronovskaja Commutation Counterexample and Joint Non-Vacuity Witness

This module documents the fourth formal statement discrepancy in `arXiv:2409.14884`
(`main.tex`) concerning commutation in the quantitative Voronovskaja
theorem, together with a concrete joint non-vacuity witness for the repaired quantitative
Voronovskaja theorems, under standard Lean axioms:

1. **Quantitative Voronovskaja commutation (`Theorem 3.5`)**:
   The nonlinear operator `bigVee` does not commute with `∑ t ≤ r`: on `piecewiseMomentKernel`
   (which satisfies `(χ₁)`, `(χ₂)`, and `(χ₃)` for `r = 2` with positive constants `1, 1, 4`)
   and `psiWeight` (`ContDiffOn ℝ 2`, `IsWeightedLogUCNonneg (ϑ^2 psiWeight)`), the paper's
   RHS is `0` while its LHS equals `3` (`erratum_theorem3_5_commute_fails`).
2. **Joint non-vacuity**:
   `voronovskaja_joint_nonvacuity` verifies all hypotheses of `voronovskaja_maxProductOp_le` and
   `voronovskaja_maxProductOp_sub_sum_le` on `piecewiseMomentKernel` and `t ↦ t / (1 + t)`
   with strictly positive modulus `0 < weightedLogModulus (ϑ f) (1 / 2)`.

## Main declarations

- `Papers.arxiv_2409_14884.piecewiseKernelProfile`,
  `Papers.arxiv_2409_14884.piecewiseMomentKernel`,
  `Papers.arxiv_2409_14884.piecewiseMomentConst`,
  `Papers.arxiv_2409_14884.piecewiseMomentKernel_props`,
  `Papers.arxiv_2409_14884.erratum_theorem3_5_commute_fails`: counterexample showing `bigVee`
  cannot be moved outside `∑ t ≤ r`.
- `Papers.arxiv_2409_14884.rationalLogWitness`,
  `Papers.arxiv_2409_14884.rationalLogWitness_apply`,
  `Papers.arxiv_2409_14884.voronovskaja_joint_nonvacuity`: joint non-vacuity witness with
  positive modulus `0 < Ω(ϑ f, 1 / 2)`.

## Source correspondence

Formalizes and disproves the un-repaired Voronovskaja commutation statement in
`main.tex` (Section 3, Theorem 3.5) and verifies joint
non-vacuity of `voronovskaja_maxProductOp_le` and `voronovskaja_maxProductOp_sub_sum_le`.

## Formalization Notes

See `README.md#formalization-notes` (Item 4).
-/

public section

namespace Papers.arxiv_2409_14884

open Set Real Filter
open scoped Nat

/-! ### Erratum 4: Voronovskaja commutation fails -/

/-- Logarithmic-coordinate profile for a kernel satisfying `(χ₁)`, `(χ₂)`, and `(χ₃)` up to
order `r = 2` with constant positive algebraic moments `1, 1, 4`. -/
@[expose] noncomputable def piecewiseKernelProfile (y : ℝ) : ℝ :=
  if y ∈ Set.Icc (-1 : ℝ) 0 then 1
  else if y ∈ Set.Ico (2 : ℝ) 3 then 1 / y
  else if y ∈ Set.Ico (4 : ℝ) 5 then 4 / y ^ 2
  else 0

/-- Kernel `piecewiseMomentKernel t = piecewiseKernelProfile (-Real.log t)` on `(0, ∞)`. -/
@[expose] noncomputable def piecewiseMomentKernel (t : ℝ) : ℝ :=
  piecewiseKernelProfile (-Real.log t)

/-- Target constant algebraic moments `(1, 1, 4)` for `piecewiseMomentKernel`. -/
@[expose] def piecewiseMomentConst : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | _ => 4

private lemma piecewiseKernelProfile_of_mem_Icc {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 0) :
    piecewiseKernelProfile y = 1 := by
  dsimp only [piecewiseKernelProfile]
  split_ifs
  rfl

private lemma piecewiseKernelProfile_of_mem_Ico23 {y : ℝ} (hy : y ∈ Set.Ico (2 : ℝ) 3) :
    piecewiseKernelProfile y = 1 / y := by
  dsimp only [piecewiseKernelProfile]
  split_ifs with h1
  · linarith [hy.1, h1.2]
  · rfl

private lemma piecewiseKernelProfile_of_mem_Ico45 {y : ℝ} (hy : y ∈ Set.Ico (4 : ℝ) 5) :
    piecewiseKernelProfile y = 4 / y ^ 2 := by
  dsimp only [piecewiseKernelProfile]
  split_ifs with h1 h2
  · linarith [hy.1, h1.2]
  · linarith [hy.1, h2.2]
  · rfl

private lemma piecewiseKernelProfile_nonneg (y : ℝ) : 0 ≤ piecewiseKernelProfile y := by
  dsimp only [piecewiseKernelProfile]
  split_ifs with h1 h2 h3
  · exact zero_le_one
  · exact one_div_nonneg.2 (by linarith [h2.1])
  · exact div_nonneg (by norm_num) (sq_nonneg _)
  · exact le_rfl

private lemma piecewiseKernelProfile_le_one (y : ℝ) : piecewiseKernelProfile y ≤ 1 := by
  dsimp only [piecewiseKernelProfile]
  split_ifs with h1 h2 h3
  · exact le_rfl
  · exact div_le_one_of_le₀ (by linarith [h2.1]) (by linarith [h2.1])
  · rw [div_le_one (by nlinarith [h3.1])]
    nlinarith [h3.1]
  · exact zero_le_one

private lemma piecewiseKernelProfile_eq_zero_of_abs_gt_five {y : ℝ} (hy : 5 < |y|) :
    piecewiseKernelProfile y = 0 := by
  dsimp only [piecewiseKernelProfile]
  rcases lt_abs.1 hy with hgt | hlt
  · have h1 : y ∉ Set.Icc (-1 : ℝ) 0 := fun h ↦ by linarith [h.2]
    have h2 : y ∉ Set.Ico (2 : ℝ) 3 := fun h ↦ by linarith [h.2]
    have h3 : y ∉ Set.Ico (4 : ℝ) 5 := fun h ↦ by linarith [h.2]
    simp [h1, h2, h3]
  · have h1 : y ∉ Set.Icc (-1 : ℝ) 0 := fun h ↦ by linarith [h.1]
    have h2 : y ∉ Set.Ico (2 : ℝ) 3 := fun h ↦ by linarith [h.1]
    have h3 : y ∉ Set.Ico (4 : ℝ) 5 := fun h ↦ by linarith [h.1]
    simp [h1, h2, h3]

private lemma piecewiseMomentKernel_exp_mul {u : ℝ} (hu : 0 < u) (k : ℤ) :
    piecewiseMomentKernel (Real.exp (-(k : ℝ)) * u) =
      piecewiseKernelProfile ((k : ℝ) - Real.log u) := by
  rw [piecewiseMomentKernel, Real.log_mul (Real.exp_pos _).ne' hu.ne', Real.log_exp]
  congr 1
  ring

/-- `piecewiseMomentKernel` satisfies boundedness, measurability, `(χ₁)` for all `μ ≥ 0`,
`(χ₂)` with `η = 1`, and `(χ₃)` for `r = 2` with constants `1, 1, 4`. -/
theorem piecewiseMomentKernel_props :
    IsKernelBoundedMeasurable piecewiseMomentKernel ∧
      KernelLowerBound piecewiseMomentKernel 1 ∧
      (∀ μ ≥ 0, KernelMomentFinite piecewiseMomentKernel μ) ∧
      KernelAlgMomentConst piecewiseMomentKernel 2 piecewiseMomentConst := by
  have hbdd : IsBoundedOnIoi piecewiseMomentKernel := by
    refine ⟨1, fun x _ ↦ ?_⟩
    rw [piecewiseMomentKernel, abs_of_nonneg (piecewiseKernelProfile_nonneg _)]
    exact piecewiseKernelProfile_le_one _
  have hprof_meas : Measurable piecewiseKernelProfile :=
    Measurable.ite measurableSet_Icc measurable_const
      (Measurable.ite measurableSet_Ico (measurable_const.div measurable_id)
        (Measurable.ite measurableSet_Ico
          (measurable_const.div (measurable_id.pow_const 2)) measurable_const))
  have hmeas : IsKernelBoundedMeasurable piecewiseMomentKernel :=
    ⟨hbdd, (hprof_meas.comp (Real.measurable_log.neg)).comp measurable_subtype_coe⟩
  have hlow : KernelLowerBound piecewiseMomentKernel 1 := by
    refine ⟨one_pos, fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := one_pos.trans_le hx.1
    have hmem : -Real.log x ∈ Set.Icc (-1 : ℝ) 0 := by
      have h1 : 0 ≤ Real.log x := Real.log_nonneg hx.1
      have h2 : Real.log x ≤ 1 := by
        simpa [Real.log_exp] using Real.log_le_log hx_pos hx.2
      exact ⟨by linarith, by linarith⟩
    rw [piecewiseMomentKernel, piecewiseKernelProfile_of_mem_Icc hmem]
  have hfin : ∀ μ ≥ 0, KernelMomentFinite piecewiseMomentKernel μ := by
    intro μ hμ
    rw [kernelMomentFinite_iff_exists_bound]
    refine ⟨5 ^ μ, fun u hu k ↦ ?_⟩
    rw [piecewiseMomentKernel_exp_mul hu k,
      abs_of_nonneg (piecewiseKernelProfile_nonneg _)]
    by_cases hy : |((k : ℝ) - Real.log u)| ≤ 5
    · have h1 := piecewiseKernelProfile_le_one ((k : ℝ) - Real.log u)
      have h2 : |((k : ℝ) - Real.log u)| ^ μ ≤ 5 ^ μ :=
        Real.rpow_le_rpow (abs_nonneg _) hy hμ
      calc
        piecewiseKernelProfile ((k : ℝ) - Real.log u) * |((k : ℝ) - Real.log u)| ^ μ
          ≤ 1 * 5 ^ μ := mul_le_mul h1 h2 (Real.rpow_nonneg (abs_nonneg _) _) zero_le_one
        _ = 5 ^ μ := one_mul _
    · rw [piecewiseKernelProfile_eq_zero_of_abs_gt_five (not_le.1 hy), zero_mul]
      exact Real.rpow_nonneg (by norm_num) μ
  have halg : KernelAlgMomentConst piecewiseMomentKernel 2 piecewiseMomentConst := by
    intro j hj u hu
    rw [algebraicMoment_apply]
    interval_cases j
    · refine le_antisymm (bigVee_le fun k ↦ ?_) ?_
      · rw [piecewiseMomentKernel_exp_mul hu k, pow_zero, mul_one]
        exact piecewiseKernelProfile_le_one _
      · have hlow' := le_bigVee_of_kernelLowerBound 1 hu hlow hbdd
        simpa [piecewiseMomentConst] using hlow'
    · have hc1 : piecewiseMomentConst 1 = 1 := rfl
      rw [hc1]
      refine le_antisymm (bigVee_le fun k ↦ ?_) ?_
      · rw [piecewiseMomentKernel_exp_mul hu k, pow_one]
        dsimp only [piecewiseKernelProfile]
        split_ifs with h1 h2 h3
        · linarith [h1.2]
        · rw [one_div_mul_cancel (by linarith [h2.1])]
        · have hpos : 0 < (k : ℝ) - Real.log u := by linarith [h3.1]
          rw [div_mul_eq_mul_div, div_le_one (sq_pos_of_pos hpos)]
          nlinarith [h3.1]
        · norm_num
      · let k₁ : ℤ := ⌈Real.log u + 2⌉
        have hk₁_lo : 2 ≤ (k₁ : ℝ) - Real.log u := by
          have h := Int.le_ceil (Real.log u + 2)
          dsimp only [k₁]; linarith
        have hk₁_hi : (k₁ : ℝ) - Real.log u < 3 := by
          have h := Int.ceil_lt_add_one (Real.log u + 2)
          dsimp only [k₁]; linarith
        have hmem2 : (k₁ : ℝ) - Real.log u ∈ Set.Ico (2 : ℝ) 3 := ⟨hk₁_lo, hk₁_hi⟩
        have hB : BddAbove (Set.range fun k : ℤ ↦
            piecewiseMomentKernel (Real.exp (-(k : ℝ)) * u) * ((k : ℝ) - Real.log u) ^ 1) := by
          refine ⟨1, by
            rintro _ ⟨k, rfl⟩
            dsimp only
            rw [piecewiseMomentKernel_exp_mul hu k, pow_one]
            dsimp only [piecewiseKernelProfile]
            split_ifs with ha hb hc
            · linarith [ha.2]
            · rw [one_div_mul_cancel (by linarith [hb.1])]
            · have hpos : 0 < (k : ℝ) - Real.log u := by linarith [hc.1]
              rw [div_mul_eq_mul_div, div_le_one (sq_pos_of_pos hpos)]
              nlinarith [hc.1]
            · norm_num⟩
        have hterm := le_bigVee hB k₁
        rw [piecewiseMomentKernel_exp_mul hu k₁, pow_one,
          piecewiseKernelProfile_of_mem_Ico23 hmem2,
          one_div_mul_cancel (by linarith)] at hterm
        exact hterm
    · have hc2 : piecewiseMomentConst 2 = 4 := rfl
      rw [hc2]
      refine le_antisymm (bigVee_le fun k ↦ ?_) ?_
      · rw [piecewiseMomentKernel_exp_mul hu k]
        dsimp only [piecewiseKernelProfile]
        split_ifs with h1 h2 h3
        · nlinarith [h1.1, h1.2]
        · have hpos : 0 < (k : ℝ) - Real.log u := by linarith [h2.1]
          rw [one_div_mul_eq_div, div_le_iff₀ hpos]
          nlinarith [h2.2]
        · have hpos : (k : ℝ) - Real.log u ≠ 0 := by linarith [h3.1]
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 hpos)]
        · norm_num
      · let k₂ : ℤ := ⌈Real.log u + 4⌉
        have hk₂_lo : 4 ≤ (k₂ : ℝ) - Real.log u := by
          have h := Int.le_ceil (Real.log u + 4)
          dsimp only [k₂]; linarith
        have hk₂_hi : (k₂ : ℝ) - Real.log u < 5 := by
          have h := Int.ceil_lt_add_one (Real.log u + 4)
          dsimp only [k₂]; linarith
        have hmem3 : (k₂ : ℝ) - Real.log u ∈ Set.Ico (4 : ℝ) 5 := ⟨hk₂_lo, hk₂_hi⟩
        have hB : BddAbove (Set.range fun k : ℤ ↦
            piecewiseMomentKernel (Real.exp (-(k : ℝ)) * u) * ((k : ℝ) - Real.log u) ^ 2) := by
          refine ⟨4, by
            rintro _ ⟨k, rfl⟩
            dsimp only
            rw [piecewiseMomentKernel_exp_mul hu k]
            dsimp only [piecewiseKernelProfile]
            split_ifs with ha hb hc
            · nlinarith [ha.1, ha.2]
            · have hpos : 0 < (k : ℝ) - Real.log u := by linarith [hb.1]
              rw [one_div_mul_eq_div, div_le_iff₀ hpos]
              nlinarith [hb.2]
            · have hpos : (k : ℝ) - Real.log u ≠ 0 := by linarith [hc.1]
              rw [div_mul_cancel₀ _ (pow_ne_zero 2 hpos)]
            · norm_num⟩
        have hterm := le_bigVee hB k₂
        rw [piecewiseMomentKernel_exp_mul hu k₂,
          piecewiseKernelProfile_of_mem_Ico45 hmem3,
          div_mul_cancel₀ _ (pow_ne_zero 2 (by linarith))] at hterm
        exact hterm
  exact ⟨hmeas, hlow, hfin, halg⟩

private lemma contDiffOn_psiWeight : ContDiffOn ℝ 2 psiWeight (Ioi 0) :=
  contDiffOn_const.add ((contDiffOn_log.mono (fun _ hx ↦ ne_of_gt hx)).pow 2)

private lemma eulerHomogOp_psiWeight {t : ℝ} (ht : 0 < t) :
    MeasureTheory.eulerHomogOp psiWeight t = 2 * Real.log t := by
  have hd : HasDerivAt psiWeight (2 * Real.log t / t) t := by
    have hlog := Real.hasDerivAt_log ht.ne'
    have h := (hasDerivAt_const t (1 : ℝ)).fun_add (hlog.fun_pow 2)
    have hpsi : (fun x ↦ 1 + (Real.log x) ^ 2) = psiWeight := by
      ext x
      rw [psiWeight_def]
    rw [hpsi] at h
    exact h.congr_deriv (by ring)
  rw [MeasureTheory.eulerHomogOp_apply, hd.deriv, smul_eq_mul]
  field_simp [ht.ne']

private lemma eulerHomogOp_iterate_two_psiWeight {t : ℝ} (ht : 0 < t) :
    (MeasureTheory.eulerHomogOp^[2] psiWeight) t = 2 := by
  have heq : EqOn (MeasureTheory.eulerHomogOp psiWeight) (fun x ↦ 2 * Real.log x) (Ioi 0) :=
    fun x hx ↦ eulerHomogOp_psiWeight hx
  rw [MeasureTheory.eulerHomogOp_iterate_succ, MeasureTheory.eulerHomogOp_iterate_one,
    MeasureTheory.eulerHomogOp_congr_open isOpen_Ioi heq ht,
    MeasureTheory.eulerHomogOp_apply]
  have hd : HasDerivAt (fun x ↦ 2 * Real.log x) (2 * t⁻¹) t :=
    (Real.hasDerivAt_log ht.ne').const_mul 2
  rw [hd.deriv, smul_eq_mul]
  field_simp [ht.ne']

/-- Counterexample showing the nonlinear supremum `bigVee` does not commute with `∑ t ≤ r`:
all hypotheses of the quantitative Voronovskaja theorem hold for `r = 2`,
`χ = piecewiseMomentKernel`, `f = psiWeight`, `x = 1`, `w = 2`, yet the paper's RHS equals `0`
while its LHS equals `3`. -/
theorem erratum_theorem3_5_commute_fails :
    IsKernelBoundedMeasurable piecewiseMomentKernel ∧
      KernelLowerBound piecewiseMomentKernel 1 ∧
      KernelMomentFinite piecewiseMomentKernel 7 ∧
      KernelAlgMomentConst piecewiseMomentKernel 2 piecewiseMomentConst ∧
      ContDiffOn ℝ 2 psiWeight (Ioi 0) ∧
      IsWeightedLogUCNonneg (MeasureTheory.eulerHomogOp^[2] psiWeight) ∧
      (64 / ((2 ! : ℝ) * piecewiseMomentConst 0)) * (1 + (Real.log 1) ^ 2) *
          weightedLogModulus (MeasureTheory.eulerHomogOp^[2] psiWeight) (1 / 2) *
          (discreteAbsMoment piecewiseMomentKernel 2 +
            discreteAbsMoment piecewiseMomentKernel 7) = 0 ∧
      (2 : ℝ) ^ 2 * |maxProductOp piecewiseMomentKernel 2 psiWeight 1 -
          (1 / piecewiseMomentConst 0) * ∑ t ∈ Finset.range 3,
            (MeasureTheory.eulerHomogOp^[t] psiWeight) 1 / ((t ! : ℝ) * (2 : ℝ) ^ t) *
              piecewiseMomentConst t| = 3 := by
  obtain ⟨hmeas, hlow, hfin, halg⟩ := piecewiseMomentKernel_props
  have hfin7 : KernelMomentFinite piecewiseMomentKernel 7 := hfin 7 (by norm_num)
  have h2_uc : IsWeightedLogUCNonneg (MeasureTheory.eulerHomogOp^[2] psiWeight) :=
    ⟨(isWeightedLogUC_const 2).congr_Ioi
        fun t ht ↦ (eulerHomogOp_iterate_two_psiWeight ht).symm,
      fun t ht ↦ by rw [eulerHomogOp_iterate_two_psiWeight ht]; norm_num⟩
  have hΩ0 : weightedLogModulus (MeasureTheory.eulerHomogOp^[2] psiWeight) (1 / 2) = 0 := by
    refine le_antisymm (weightedLogModulus_le le_rfl fun t x ht hx _ ↦ ?_)
      (weightedLogModulus_nonneg _ _)
    rw [eulerHomogOp_iterate_two_psiWeight (mul_pos ht hx),
      eulerHomogOp_iterate_two_psiWeight hx]
    simp
  have hM0_den :
      bigVee (fun k : ℤ ↦ piecewiseMomentKernel (Real.exp (-(k : ℝ)) * (1 : ℝ) ^ (2 : ℝ))) =
        1 := by
    simpa [algebraicMoment_apply, piecewiseMomentConst] using halg 0 (by norm_num) 1 one_pos
  have hMG_val : maxProductOp piecewiseMomentKernel 2 psiWeight 1 = 5 / 4 := by
    rw [maxProductOp_def, hM0_den, div_one]
    refine le_antisymm (bigVee_le fun k ↦ ?_) ?_
    · rw [Real.one_rpow, mul_one, piecewiseMomentKernel, Real.log_exp, neg_neg,
        psiWeight_apply, Real.log_exp]
      dsimp only [piecewiseKernelProfile]
      split_ifs with h1 h2 h3
      · have hk : k = -1 ∨ k = 0 := by
          have h1a : (-1 : ℝ) ≤ k := h1.1
          have h1b : (k : ℝ) ≤ 0 := h1.2
          have : (-1 : ℤ) ≤ k := by exact_mod_cast h1a
          have : k ≤ 0 := by exact_mod_cast h1b
          omega
        rcases hk with rfl | rfl <;> norm_num
      · have hk : k = 2 := by
          have h2a : (2 : ℝ) ≤ k := h2.1
          have h2b : (k : ℝ) < 3 := h2.2
          have : (2 : ℤ) ≤ k := by exact_mod_cast h2a
          have : k < 3 := by exact_mod_cast h2b
          omega
        subst hk
        norm_num
      · have hk : k = 4 := by
          have h3a : (4 : ℝ) ≤ k := h3.1
          have h3b : (k : ℝ) < 5 := h3.2
          have : (4 : ℤ) ≤ k := by exact_mod_cast h3a
          have : k < 5 := by exact_mod_cast h3b
          omega
        subst hk
        norm_num
      · norm_num
    · have hB := bddAbove_maxProductOp_abs_num_of_contDiffOn hmeas.1 hfin7 contDiffOn_psiWeight
        h2_uc.1.isWeightedBounded (by norm_num : (1 : ℝ) ≤ 2) one_pos
      have hBr : BddAbove (Set.range fun k : ℤ ↦
          piecewiseMomentKernel (Real.exp (-(k : ℝ)) * (1 : ℝ) ^ (2 : ℝ)) *
            psiWeight (Real.exp ((k : ℝ) / 2))) := by
        rcases hB with ⟨C, hC⟩
        exact ⟨C, by rintro _ ⟨k, rfl⟩; exact (le_abs_self _).trans (hC ⟨k, rfl⟩)⟩
      have hterm := le_bigVee hBr (-1)
      have heq :
          piecewiseMomentKernel (Real.exp (-((-1 : ℤ) : ℝ)) * (1 : ℝ) ^ (2 : ℝ)) *
              psiWeight (Real.exp (((-1 : ℤ) : ℝ) / 2)) = 5 / 4 := by
        rw [Real.one_rpow, mul_one, piecewiseMomentKernel, Real.log_exp, neg_neg,
          psiWeight_apply, Real.log_exp]
        have hmem : (((-1 : ℤ) : ℝ)) ∈ Set.Icc (-1 : ℝ) 0 := by norm_num
        rw [piecewiseKernelProfile_of_mem_Icc hmem]
        norm_num
      exact heq ▸ hterm
  have hsum_val :
      (1 / piecewiseMomentConst 0) * ∑ t ∈ Finset.range 3,
          (MeasureTheory.eulerHomogOp^[t] psiWeight) 1 / ((t ! : ℝ) * (2 : ℝ) ^ t) *
            piecewiseMomentConst t = 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [MeasureTheory.eulerHomogOp_iterate_zero, MeasureTheory.eulerHomogOp_iterate_one,
      eulerHomogOp_psiWeight one_pos, eulerHomogOp_iterate_two_psiWeight one_pos,
      psiWeight_one, Real.log_one, piecewiseMomentConst]
    norm_num
  refine ⟨hmeas, hlow, hfin7, halg, contDiffOn_psiWeight, h2_uc, ?_, ?_⟩
  · rw [hΩ0]
    simp
  · rw [hMG_val, hsum_val]
    norm_num

/-! ### Joint non-vacuity witness for the repaired Voronovskaja theorems -/

/-- Non-constant test function `t ↦ t / (1 + t)` for verifying joint non-vacuity of the repaired
Voronovskaja bounds with strictly positive modulus `0 < weightedLogModulus (ϑ f) (1 / 2)`. -/
@[expose] noncomputable def rationalLogWitness (t : ℝ) : ℝ :=
  t / (1 + t)

/-- Pointwise evaluation of `rationalLogWitness`. -/
@[simp, grind =]
theorem rationalLogWitness_apply (t : ℝ) : rationalLogWitness t = t / (1 + t) :=
  rfl

private lemma eulerHomogOp_rationalLogWitness {t : ℝ} (ht : 0 < t) :
    MeasureTheory.eulerHomogOp rationalLogWitness t = t / (1 + t) ^ 2 := by
  have hd : HasDerivAt rationalLogWitness (1 / (1 + t) ^ 2) t := by
    have h := (hasDerivAt_id' t).fun_div ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t))
      (by linarith)
    exact h.congr_deriv (by
      have hne : 1 + t ≠ 0 := by linarith
      field_simp [hne]
      ring)
  rw [MeasureTheory.eulerHomogOp_apply, hd.deriv, smul_eq_mul]
  ring

private lemma isWeightedLogUCNonneg_eulerHomogOp_rationalLogWitness :
    IsWeightedLogUCNonneg (MeasureTheory.eulerHomogOp rationalLogWitness) := by
  let g : ℝ → ℝ := fun u ↦ Real.exp u / (1 + Real.exp u) ^ 2
  have hg_lip : LipschitzWith 1 g := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun u ↦ ?_) (fun u ↦ ?_)
    · exact (Real.differentiableAt_exp).div
        (((differentiableAt_const 1).add Real.differentiableAt_exp).pow 2)
        (by positivity)
    · have hd : HasDerivAt g (Real.exp u * (1 - Real.exp u) / (1 + Real.exp u) ^ 3) u := by
        have h1 := Real.hasDerivAt_exp u
        have h2 := ((hasDerivAt_const u (1 : ℝ)).fun_add (Real.hasDerivAt_exp u)).fun_pow 2
        have h := h1.fun_div h2 (by positivity)
        exact h.congr_deriv (by
          have hne : 1 + Real.exp u ≠ 0 := by positivity
          field_simp [hne]
          ring)
      change ‖deriv g u‖₊ ≤ (1 : NNReal)
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, hd.deriv]
      change |Real.exp u * (1 - Real.exp u) / (1 + Real.exp u) ^ 3| ≤ 1
      have hden : 0 < (1 + Real.exp u) ^ 3 := pow_pos (add_pos one_pos (Real.exp_pos u)) 3
      rw [abs_div, abs_of_pos hden, div_le_one hden]
      have he : 0 < Real.exp u := Real.exp_pos u
      have habs : |Real.exp u * (1 - Real.exp u)| ≤ Real.exp u * (1 + Real.exp u) := by
        rw [abs_mul, abs_of_pos he]
        exact mul_le_mul_of_nonneg_left (abs_sub _ _ |>.trans (by simp [abs_of_pos he])) he.le
      have hpoly : Real.exp u * (1 + Real.exp u) ≤ (1 + Real.exp u) ^ 3 := by
        nlinarith [sq_nonneg (Real.exp u)]
      exact habs.trans hpoly
  have hloguc : IsLogUniformContinuous (MeasureTheory.eulerHomogOp rationalLogWitness) := by
    rw [isLogUniformContinuous_iff_uniformContinuous_comp_exp]
    have hfun : (fun s : ℝ ↦ MeasureTheory.eulerHomogOp rationalLogWitness (Real.exp s)) = g := by
      ext s
      rw [eulerHomogOp_rationalLogWitness (Real.exp_pos s)]
    rw [hfun]
    exact hg_lip.uniformContinuous
  have hbdd : IsBoundedOnIoi (MeasureTheory.eulerHomogOp rationalLogWitness) := by
    refine ⟨1 / 4, fun t ht ↦ ?_⟩
    rw [eulerHomogOp_rationalLogWitness ht, abs_of_nonneg (div_nonneg ht.le (sq_nonneg _)),
      div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (t - 1)]
  exact ⟨hloguc.isWeightedLogUC hbdd, fun t ht ↦ by
    rw [eulerHomogOp_rationalLogWitness ht]; exact div_nonneg ht.le (sq_nonneg _)⟩

/-- Concrete joint non-vacuity witness for `voronovskaja_maxProductOp_le` and
`voronovskaja_maxProductOp_sub_sum_le` with `r = 1`, `χ = piecewiseMomentKernel`,
`f = rationalLogWitness`, `x = 1`, `w = 2`, and strictly positive modulus
`0 < weightedLogModulus (MeasureTheory.eulerHomogOp^[1] rationalLogWitness) (1 / 2)`. -/
theorem voronovskaja_joint_nonvacuity :
    IsKernelBoundedMeasurable piecewiseMomentKernel ∧
      KernelLowerBound piecewiseMomentKernel 1 ∧
      KernelMomentFinite piecewiseMomentKernel 6 ∧
      KernelAlgMomentConst piecewiseMomentKernel 1 piecewiseMomentConst ∧
      ContDiffOn ℝ 1 rationalLogWitness (Ioi 0) ∧
      IsWeightedLogUCNonneg (MeasureTheory.eulerHomogOp^[1] rationalLogWitness) ∧
      (∀ t ≤ 1, 0 ≤ (MeasureTheory.eulerHomogOp^[t] rationalLogWitness) 1) ∧
      0 < weightedLogModulus (MeasureTheory.eulerHomogOp^[1] rationalLogWitness) (1 / 2) ∧
      (2 : ℝ) ^ 1 *
          |maxProductOp piecewiseMomentKernel 2 rationalLogWitness 1 -
            maxProductOp piecewiseMomentKernel 2 (mellinTaylorPoly rationalLogWitness 1 1) 1| ≤
        (64 / ((1 ! : ℝ) * piecewiseMomentConst 0)) * (1 + (Real.log 1) ^ 2) *
          weightedLogModulus (MeasureTheory.eulerHomogOp^[1] rationalLogWitness) (1 / 2) *
          (discreteAbsMoment piecewiseMomentKernel 1 +
            discreteAbsMoment piecewiseMomentKernel 6) := by
  obtain ⟨hmeas, hlow, hfin, halg⟩ := piecewiseMomentKernel_props
  have hfin6 : KernelMomentFinite piecewiseMomentKernel 6 := hfin 6 (by norm_num)
  have halg1 : KernelAlgMomentConst piecewiseMomentKernel 1 piecewiseMomentConst :=
    fun j hj u hu ↦ halg j (hj.trans (by norm_num)) u hu
  have hcd : ContDiffOn ℝ 1 rationalLogWitness (Ioi 0) :=
    contDiffOn_id.div (contDiffOn_const.add contDiffOn_id) fun t (ht : 0 < t) ↦ by linarith
  have h1_uc : IsWeightedLogUCNonneg (MeasureTheory.eulerHomogOp^[1] rationalLogWitness) := by
    simpa [MeasureTheory.eulerHomogOp_iterate_one] using
      isWeightedLogUCNonneg_eulerHomogOp_rationalLogWitness
  have hf_nn : ∀ t ≤ 1, 0 ≤ (MeasureTheory.eulerHomogOp^[t] rationalLogWitness) 1 := by
    intro t ht
    interval_cases t
    · simp [rationalLogWitness]
    · simp only [MeasureTheory.eulerHomogOp_iterate_one]
      exact h1_uc.2 1 one_pos
  have hΩ_pos :
      0 < weightedLogModulus (MeasureTheory.eulerHomogOp^[1] rationalLogWitness) (1 / 2) := by
    let t₀ : ℝ := Real.exp (1 / 2)
    have ht₀_pos : 0 < t₀ := Real.exp_pos (1 / 2)
    have hlog_t₀ : |Real.log t₀| ≤ 1 / 2 := by
      rw [Real.log_exp, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hdiff_ne :
        (MeasureTheory.eulerHomogOp^[1] rationalLogWitness) (t₀ * 1) -
          (MeasureTheory.eulerHomogOp^[1] rationalLogWitness) 1 ≠ 0 := by
      rw [mul_one, MeasureTheory.eulerHomogOp_iterate_one,
        eulerHomogOp_rationalLogWitness ht₀_pos, eulerHomogOp_rationalLogWitness one_pos]
      intro h
      have heq : t₀ / (1 + t₀) ^ 2 = 1 / 4 := by
        rw [sub_eq_zero.1 h]
        norm_num
      have hclear : t₀ = (1 / 4 : ℝ) * (1 + t₀) ^ 2 := by
        field_simp [show (1 + t₀) ^ 2 ≠ 0 by positivity] at heq
        linarith
      have hsq : (t₀ - 1) ^ 2 = 0 := by linarith
      have ht1 : t₀ = 1 := sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)
      have hgt1 : 1 < t₀ := Real.one_lt_exp_iff.2 (by norm_num)
      linarith
    have hpos_div :
        0 < |(MeasureTheory.eulerHomogOp^[1] rationalLogWitness) (t₀ * 1) -
            (MeasureTheory.eulerHomogOp^[1] rationalLogWitness) 1| /
          ((1 + (Real.log 1) ^ 2) * (1 + (Real.log t₀) ^ 2)) :=
      div_pos (abs_pos.2 hdiff_ne) (by positivity)
    exact hpos_div.trans_le
      (div_le_weightedLogModulus h1_uc.1.isWeightedBounded ht₀_pos one_pos hlog_t₀)
  refine ⟨hmeas, hlow, hfin6, halg1, hcd, h1_uc, hf_nn, hΩ_pos, ?_⟩
  simpa [show ((1 + 5 : ℕ) : ℝ) = 6 by norm_num] using
    voronovskaja_maxProductOp_le hmeas.1 hfin6 hlow halg1 hcd h1_uc.1.isWeightedBounded
      (by norm_num : (1 : ℝ) ≤ 2) one_pos

end Papers.arxiv_2409_14884
