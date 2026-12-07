/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitesh Kumar Singh, Ion Necoara, "A
   stochastic moving ball approximation method for smooth convex constrained minimization",
   arXiv:2402.15016 (v2), https://arxiv.org/abs/2402.15016, DOI:
   https://doi.org/10.1007/s10589-024-00612-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2402_15016.WeightedAveraging

/-!
# Strongly Convex SMBA Convergence Analysis and Rates

This module formalizes the strongly convex convergence analysis from Section 4.2 of the paper:
uniqueness of the global minimizer `x^*`, the `μ`-strongly convex expected recurrence
(`\eqref{eq:waySMBA}`, `\label{lemma_main_recc_strconvSMBA}`, `\eqref{eq:main_recc_strconvSMBA}`),
the weighted-average polynomial weights `(t + 1)^2` and exact cumulative sum identity, explicit
`O((k + 1)^{-1})` optimality and `O((k + 1)^{-2})` feasibility bounds, and their asymptotic rates
(`\label{Th:strconvex_caseSMBA}`).

## Main declarations

- `smbaStrongStep`, `smbaStrongWeight`: stepsize schedule `α_k = 2 / (μ (k + 1))` and
  ergodic averaging weights `w_k = (k + 1)^2`.
- `six_mul_smbaWeightSum_smbaStrongWeight`,
  `mul_smbaStrongWeight_le_four_mul_smbaWeightSum`: exact cubic weight-sum identity
  `6 S_k = k (k + 1) (2 k + 1)` and lower-bound estimate `k (k + 1)^2 ≤ 4 S_k` for `1 ≤ k`.
- `eq_of_mem_optSet`, `hilbertProj_optSet_eq_const`: uniqueness of optimal points and
  constant projection onto `optSet X f` when `μ > 0`.
- `lemma_way_strconvSMBA`, `lemma_way_strconvSMBA_of_pos`: intermediate one-step
  expectation inequality for arbitrary positive stepsizes `(α_k)`.
- `lemma_main_recc_strconvSMBA`, `lemma_main_recc_strconvSMBA_of_pos`: weighted
  `((k + 1)^2, k^2)` recurrence both for `x₀ ∈ Y` (`∀ k ≥ 0`) and unconditionally (`∀ k ≥ 1`).
- `th_strconvex_caseSMBA_proj`, `th_strconvex_caseSMBA_diff`,
  `th_strconvex_caseSMBA`, `th_strconvex_caseSMBA_isBigO`: explicit non-asymptotic
  and asymptotic `O((k + 1)^{-1})` optimality and `O((k + 1)^{-2})` feasibility bounds for the
  `(t + 1)^2`-weighted ergodic average `\hat{x}_k`.

## Source correspondence

Anchored to `Revision3_Sept24.tex` (`arXiv:2402.15016v2`),
Section 4.2:

- Intermediate strongly convex inequality (`\eqref{eq:waySMBA}`):
  `lemma_way_strconvSMBA`, `lemma_way_strconvSMBA_of_pos`.
- Main strongly convex recurrence (`\label{lemma_main_recc_strconvSMBA}`,
  `\eqref{eq:main_recc_strconvSMBA}`): `lemma_main_recc_strconvSMBA`,
  `lemma_main_recc_strconvSMBA_of_pos`.
- Weighted averages and weights `\bar{S}_k = ∑_{t=0}^{k-1} (t + 1)^2`:
  `smbaStrongStep`, `smbaStrongWeight`,
  `six_mul_smbaWeightSum_smbaStrongWeight`.
- Strongly convex convergence rate theorem (`\label{Th:strconvex_caseSMBA}`, formalized for
  `k ≥ 1` where `\bar{S}_k > 0`): `th_strconvex_caseSMBA`,
  `th_strconvex_caseSMBA_isBigO`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Set Topology ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2402_15016

/-! ### Stepsize, polynomial weights, and uniqueness helpers -/

section StronglyConvexSchedule

/-- Stepsize sequence `α_k = 2 / (μ * (k + 1))` for strongly convex SMBA with modulus `μ`. -/
def smbaStrongStep (μ : ℝ) (k : ℕ) : ℝ :=
  2 / (μ * ((k : ℝ) + 1))

/-- Definitional equality for `smbaStrongStep`. -/
theorem smbaStrongStep_def (μ : ℝ) (k : ℕ) :
    smbaStrongStep μ k = 2 / (μ * ((k : ℝ) + 1)) :=
  rfl

/-- Strict positivity of `smbaStrongStep` whenever `0 < μ`. -/
theorem smbaStrongStep_pos {μ : ℝ} (hμ : 0 < μ) (k : ℕ) : 0 < smbaStrongStep μ k := by
  rw [smbaStrongStep_def]
  exact div_pos two_pos (mul_pos hμ (by positivity))

/-- Nonnegativity of `smbaStrongStep` whenever `0 ≤ μ`. -/
theorem smbaStrongStep_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) : 0 ≤ smbaStrongStep μ k := by
  rw [smbaStrongStep_def]
  exact div_nonneg zero_le_two (mul_nonneg hμ (by positivity))

/-- Polynomial averaging weight `w_t = (t + 1) ^ 2` for strongly convex SMBA. -/
def smbaStrongWeight (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) ^ 2

/-- Definitional equality for `smbaStrongWeight`. -/
theorem smbaStrongWeight_def (k : ℕ) : smbaStrongWeight k = ((k : ℝ) + 1) ^ 2 :=
  rfl

/-- Strict positivity of `smbaStrongWeight`. -/
theorem smbaStrongWeight_pos (k : ℕ) : 0 < smbaStrongWeight k := by
  rw [smbaStrongWeight_def]
  positivity

/-- Nonnegativity of `smbaStrongWeight`. -/
theorem smbaStrongWeight_nonneg (k : ℕ) : 0 ≤ smbaStrongWeight k :=
  (smbaStrongWeight_pos k).le

/-- Exact cubic summation formula `6 * ∑_{t < k} (t + 1)^2 = k * (k + 1) * (2 k + 1)`. -/
theorem six_mul_smbaWeightSum_smbaStrongWeight (k : ℕ) :
    6 * smbaWeightSum smbaStrongWeight k =
      (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [smbaWeightSum_succ, mul_add, ih, smbaStrongWeight_def]
    push_cast
    ring

/-- Polynomial weight sum lower bound `k * (k + 1)^2 ≤ 4 * ∑_{t < k} (t + 1)^2` for `1 ≤ k`. -/
theorem mul_smbaStrongWeight_le_four_mul_smbaWeightSum {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * ((k : ℝ) + 1) ^ 2 ≤ 4 * smbaWeightSum smbaStrongWeight k := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hid := six_mul_smbaWeightSum_smbaStrongWeight k
  have hmul : 6 * ((k : ℝ) * ((k : ℝ) + 1) ^ 2) ≤ 4 * (6 * smbaWeightSum smbaStrongWeight k) := by
    rw [hid]
    have hdiff :
        4 * ((k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) -
            6 * ((k : ℝ) * ((k : ℝ) + 1) ^ 2) =
          2 * (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) - 1) := by
      ring
    have hnn : 0 ≤ 2 * (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) - 1) := by
      have hm1 : 0 ≤ (k : ℝ) - 1 := sub_nonneg.mpr hk1
      positivity
    linarith
  linarith

end StronglyConvexSchedule

section StrongUniqueness

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Uniqueness of the global minimizer on convex `X ⊆ Y` when `0 < μ`. -/
theorem eq_of_mem_optSet {Y X : Set E} (hconvY : Convex ℝ Y) (hconvX : Convex ℝ X) (hXY : X ⊆ Y)
    {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ} {gf : E → E} (hsF : IsStrongSubgradOn Y μ f gf)
    {x₁ x₂ : E} (hx₁ : x₁ ∈ optSet X f) (hx₂ : x₂ ∈ optSet X f) : x₁ = x₂ :=
  hsF.subsingleton_optSet hconvY hconvX hXY hμ hx₁ hx₂

/-- When `0 < μ`, the projection of any point onto `optSet X f` equals the unique minimizer
`xStar`. -/
theorem hilbertProj_optSet_eq_const {Y X : Set E} (hconvY : Convex ℝ Y) (hconvX : Convex ℝ X)
    (hXY : X ⊆ Y) {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ} {gf : E → E}
    (hsF : IsStrongSubgradOn Y μ f gf) {xStar : E} (hxStar : xStar ∈ optSet X f)
    (hneXStar : (optSet X f).Nonempty) (hclXStar : IsClosed (optSet X f))
    (hconvXStar : Convex ℝ (optSet X f)) (z : E) :
    hilbertProj (optSet X f) hneXStar hclXStar hconvXStar z = xStar :=
  eq_of_mem_optSet hconvY hconvX hXY hμ hsF
    (hilbertProj_mem (optSet X f) hneXStar hclXStar hconvXStar z) hxStar

/-- Jensen's inequality for the weighted projection average `\hat{w}_k` around any point `y`:
`‖\hat{w}_k - y‖^2 ≤ (S_k)⁻¹ * ∑_{t < k} w_t * ‖Π_X(x_t) - y‖^2`. -/
theorem norm_smbaWeightedAvgProj_sub_const_sq_le (Y X : Set E) (hneX : X.Nonempty)
    (hclX : IsClosed X) (hconvX : Convex ℝ X) (hneY : Y.Nonempty) (hclY : IsClosed Y)
    (hconvY : Convex ℝ Y) (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α : ℕ → ℝ) (β : ℝ) {w : ℕ → ℝ} (x₀ : E) (ξ : ℕ → Ω) {k : ℕ}
    (hw_nn : ∀ t < k, 0 ≤ w t) (hw_pos : 0 < smbaWeightSum w k) (y : E) :
    ‖smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β w x₀ ξ k -
        y‖ ^ 2 ≤
      (smbaWeightSum w k)⁻¹ *
        ∑ t ∈ Finset.range k, w t *
          ‖hilbertProj X hneX hclX hconvX
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ t) - y‖ ^ 2 := by
  have hsum1 : ∑ t ∈ Finset.range k, w t / smbaWeightSum w k = 1 := by
    rw [← Finset.sum_div, ← smbaWeightSum_def, div_self hw_pos.ne']
  have hdiff :
      smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β w x₀ ξ k - y =
        ∑ t ∈ Finset.range k, (w t / smbaWeightSum w k) •
          (hilbertProj X hneX hclX hconvX
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ t) - y) := by
    rw [smbaWeightedAvgProj_def, Finset.smul_sum]
    have hsub : (∑ t ∈ Finset.range k, (smbaWeightSum w k)⁻¹ • w t •
        hilbertProj X hneX hclX hconvX (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ t)) - y =
        (∑ t ∈ Finset.range k, (w t / smbaWeightSum w k) •
          hilbertProj X hneX hclX hconvX (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ t)) -
        (∑ t ∈ Finset.range k, w t / smbaWeightSum w k) • y := by
      rw [hsum1, one_smul]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [smul_smul, inv_mul_eq_div]
    rw [hsub, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ by rw [smul_sub]
  have hjensen := convexOn_norm_sq.map_sum_le
    (t := Finset.range k)
    (w := fun t ↦ w t / smbaWeightSum w k)
    (p := fun t ↦ hilbertProj X hneX hclX hconvX
      (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ t) - y)
    (fun t ht ↦ div_nonneg (hw_nn t (Finset.mem_range.mp ht)) hw_pos.le)
    hsum1
    (fun _ _ ↦ Set.mem_univ _)
  rw [hdiff]
  refine hjensen.trans_eq ?_
  simp only [smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ by ring

end StrongUniqueness

/-! ### Strongly convex one-step SMBA recurrences -/

section StronglyConvexRecurrence

variable {E Ω S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma pathwise_vk_strconv_bound {Y X : Set E} (hneX : X.Nonempty) (hclX : IsClosed X)
    (hconvX : Convex ℝ X) (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {μ : ℝ} {f : E → ℝ} {gf : E → E} (hsF : IsStrongSubgradOn Y μ f gf) (hXY : X ⊆ Y)
    {xStar : E} (hxStar : xStar ∈ optSet X f) {α η : ℝ} (hα : 0 ≤ α) (hη : 0 < η)
    {B_f_bar B_f : ℝ} {x : E} (hxY : x ∈ Y)
    (hgf_bar : ‖gf (hilbertProj X hneX hclX hconvX x)‖ ≤ B_f_bar) (hgf : ‖gf x‖ ≤ B_f) :
    ‖smbaV Y hneY hclY hconvY gf α x - xStar‖ ^ 2 ≤
      (1 - μ * α) * ‖x - xStar‖ ^ 2 -
        μ * α * ‖hilbertProj X hneX hclX hconvX x - xStar‖ ^ 2 +
        η * Metric.infDist x X ^ 2 +
        (B_f_bar ^ 2 / η + B_f ^ 2) * α ^ 2 := by
  set v := smbaV Y hneY hclY hconvY gf α x
  set w := hilbertProj X hneX hclX hconvX x
  have hxStarX : xStar ∈ X := optSet_subset X f hxStar
  have hxStarY : xStar ∈ Y := hXY hxStarX
  have hwX : w ∈ X := hilbertProj_mem X hneX hclX hconvX x
  have hwY : w ∈ Y := hXY hwX
  have hv_u : ‖v - xStar‖ ^ 2 ≤ ‖(x - α • gf x) - xStar‖ ^ 2 := by
    dsimp only [v]
    rw [smbaV_def]
    simpa only [hilbertProj_eq_self hneY hclY hconvY hxStarY] using
      norm_hilbertProj_sub_hilbertProj_sq_le Y hneY hclY hconvY (x - α • gf x) xStar
  have hexp : ‖(x - α • gf x) - xStar‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * α * ⟪gf x, x - xStar⟫ + α ^ 2 * ‖gf x‖ ^ 2 := by
    have hsplit : (x - α • gf x) - xStar = (x - xStar) - α • gf x := by abel
    rw [hsplit, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x - xStar) (gf x),
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have htan1 : f x + ⟪gf x, xStar - x⟫ + μ / 2 * ‖xStar - x‖ ^ 2 ≤ f xStar :=
    hsF.tangent_le hxY hxStarY
  have hinn1 : f x - f xStar + μ / 2 * ‖x - xStar‖ ^ 2 ≤ ⟪gf x, x - xStar⟫ := by
    have hneg : ⟪gf x, xStar - x⟫ = -⟪gf x, x - xStar⟫ := by
      rw [show xStar - x = -(x - xStar) by abel, inner_neg_right]
    rw [norm_sub_rev] at htan1
    linarith
  have hterm1 : -2 * α * ⟪gf x, x - xStar⟫ ≤
      -(μ * α) * ‖x - xStar‖ ^ 2 - 2 * α * (f x - f xStar) := by
    have hmul := mul_le_mul_of_nonneg_left hinn1 (by linarith : 0 ≤ 2 * α)
    linarith
  have htan2 : f w + ⟪gf w, x - w⟫ + μ / 2 * ‖x - w‖ ^ 2 ≤ f x :=
    hsF.tangent_le hwY hxY
  have hmu_xw : 0 ≤ μ / 2 * ‖x - w‖ ^ 2 :=
    mul_nonneg (div_nonneg hsF.nonneg zero_le_two) (sq_nonneg _)
  have hcs : ⟪gf w, w - x⟫ ≤ ‖gf w‖ * ‖w - x‖ := real_inner_le_norm _ _
  have hinner2 : -⟪gf w, x - w⟫ = ⟪gf w, w - x⟫ := by
    rw [show x - w = -(w - x) by abel, inner_neg_right, neg_neg]
  have hdist_eq : ‖w - x‖ = Metric.infDist x X := by
    rw [norm_sub_rev, norm_sub_hilbertProj_eq_infDist]
  have hfwx : f w - f x ≤ B_f_bar * Metric.infDist x X := by
    have hmul : ‖gf w‖ * ‖w - x‖ ≤ B_f_bar * Metric.infDist x X := by
      rw [hdist_eq]
      exact mul_le_mul_of_nonneg_right hgf_bar Metric.infDist_nonneg
    linarith
  have h2fwx : -2 * α * (f x - f w) ≤ 2 * (α * B_f_bar) * Metric.infDist x X := by
    have hmul := mul_le_mul_of_nonneg_left hfwx (by linarith : 0 ≤ 2 * α)
    linarith
  have hyoung : 2 * (α * B_f_bar) * Metric.infDist x X ≤
      α ^ 2 * B_f_bar ^ 2 / η + η * Metric.infDist x X ^ 2 := by
    have hsq : 0 ≤ (α * B_f_bar - η * Metric.infDist x X) ^ 2 / η :=
      div_nonneg (sq_nonneg _) hη.le
    have hexp' : (α * B_f_bar - η * Metric.infDist x X) ^ 2 / η =
        α ^ 2 * B_f_bar ^ 2 / η - 2 * (α * B_f_bar) * Metric.infDist x X +
          η * Metric.infDist x X ^ 2 := by
      field_simp [hη.ne']
      ring
    linarith
  have hqg : μ / 2 * ‖w - xStar‖ ^ 2 ≤ f w - f xStar :=
    hsF.quadGrowth hconvY hconvX hXY hxStar.1 hxStar.2 hwX
  have h2qg : -2 * α * (f w - f xStar) ≤ -(μ * α) * ‖w - xStar‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hqg (by linarith : 0 ≤ 2 * α)
    linarith
  have hgf_sq : α ^ 2 * ‖gf x‖ ^ 2 ≤ α ^ 2 * B_f ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgf 2) (sq_nonneg _)
  have hsplit_f : -2 * α * (f x - f xStar) = -2 * α * (f x - f w) + -2 * α * (f w - f xStar) := by
    ring
  have hcomb :
      α ^ 2 * B_f_bar ^ 2 / η + η * Metric.infDist x X ^ 2 + α ^ 2 * B_f ^ 2 =
        η * Metric.infDist x X ^ 2 + (B_f_bar ^ 2 / η + B_f ^ 2) * α ^ 2 := by
    ring
  linarith

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace Ω] [MeasurableSpace S]

private lemma lemma_way_strconvSMBA_of_mem {Y X : Set E} {hneX : X.Nonempty}
    {hclX : IsClosed X} {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y)
    (hconvY : Convex ℝ Y) {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ} {xStar : E}
    (hxStar : xStar ∈ optSet X f) {gf : E → E} (hsF : IsStrongSubgradOn Y μ f gf)
    {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ} {α : ℕ → ℝ} {β : ℝ} {x₀ : E}
    {ξ : ℕ → S → Ω} {P : Measure Ω} {μ_meas : Measure S} (hξ : IsIIDSample ξ P μ_meas)
    (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) {c : ℝ} (hr : IsLinearRegular Y X P h c)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα : ∀ t : ℕ, 0 ≤ α t) (hm_gf : Measurable gf)
    (hm_h : Measurable (Function.uncurry h)) (hm_gh : Measurable (Function.uncurry gh))
    (hm_L : Measurable L) {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) (hBh_pos : 0 < smbaBhSq B_h M_h L_max) {k : ℕ}
    (hxk_mem : ∀ s : S, smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k ∈ Y)
    (hrecc :
      ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1) -
          hilbertProj (optSet X f) ⟨xStar, hxStar⟩
            (isClosed_optSet_feasible hclX (hX ▸ feasibleSet_subset_left Y h) hsF ⟨xStar, hxStar⟩)
            (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF)
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1))‖ ^ 2 ∂μ_meas ≤
        ∫ s, ‖smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
            hilbertProj (optSet X f) ⟨xStar, hxStar⟩
              (isClosed_optSet_feasible hclX (hX ▸ feasibleSet_subset_left Y h) hsF ⟨xStar, hxStar⟩)
              (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF)
              (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2 ∂μ_meas -
          (β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) *
            ∫ s, Metric.infDist
              (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 ∂μ_meas +
          (2 * β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) * (α k) ^ 2 * B_f ^ 2) :
    ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1) -
        xStar‖ ^ 2 ∂μ_meas ≤
      (1 - μ * α k) *
          ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
            xStar‖ ^ 2 ∂μ_meas -
        μ * α k *
          ∫ s, ‖hilbertProj X hneX hclX hconvX
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) - xStar‖ ^ 2 ∂μ_meas -
        (β * (1 - β) / (2 * c * smbaBhSq B_h M_h L_max)) *
          ∫ s, Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 ∂μ_meas +
        smbaHatConst c B_h M_h L_max B_f B_f_bar β * (α k) ^ 2 := by
  have hXY : X ⊆ Y := hX ▸ feasibleSet_subset_left Y h
  have hneXStar : (optSet X f).Nonempty := ⟨xStar, hxStar⟩
  have hclXStar : IsClosed (optSet X f) := isClosed_optSet_feasible hclX hXY hsF hneXStar
  have hconvXStar : Convex ℝ (optSet X f) := convex_optSet_feasible hconvY hconvX hXY hsF
  have hXStar_sub : optSet X f ⊆ X := optSet_subset X f
  have : IsProbabilityMeasure μ_meas := hξ.isProbabilityMeasure_left
  simp_rw [hilbertProj_optSet_eq_const hconvY hconvX hXY hμ hsF hxStar hneXStar hclXStar hconvXStar]
    at hrecc
  set η : ℝ := β * (1 - β) / (2 * c * smbaBhSq B_h M_h L_max)
  have hη : 0 < η := div_pos (mul_pos hβ0 (sub_pos.mpr hβ1))
    (mul_pos (mul_pos two_pos hr.pos_c) hBh_pos)
  have hpt : ∀ s : S,
      ‖smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k - xStar‖ ^ 2 ≤
        (1 - μ * α k) *
            ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k - xStar‖ ^ 2 -
          μ * α k * ‖hilbertProj X hneX hclX hconvX
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) - xStar‖ ^ 2 +
          η * Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 +
          (B_f_bar ^ 2 / η + B_f ^ 2) * (α k) ^ 2 := fun s ↦ by
    rw [smbaSeqV_def]
    exact pathwise_vk_strconv_bound hneX hclX hconvX hneY hclY hconvY hsF hXY hxStar (hα k) hη
      (hxk_mem s) (hb s k).1 (hb s k).2.1
  have hv_int_raw := integrable_norm_smbaSeqV_sub_hilbertProj_sq hXStar_sub hneXStar hclXStar
    hconvXStar hξ hX hs hh hβ0.le hβ1.le hm_gf hm_h hm_gh hm_L hb k
  simp_rw [hilbertProj_optSet_eq_const hconvY hconvX hXY hμ hsF hxStar hneXStar hclXStar hconvXStar]
    at hv_int_raw
  have hx_int := integrable_norm_smbaSeqX_sub_const_sq hξ hX hs hh hβ0.le hβ1.le hm_gf hm_h hm_gh
    hm_L hb hxStar.1 k
  have hp_int := integrable_norm_hilbertProj_smbaSeqX_sub_const_sq hξ hX hs hh hβ0.le hβ1.le hm_gf
    hm_h hm_gh hm_L hb hxStar.1 k
  have hd_int := integrable_infDist_sq_smbaSeqX hξ hX hs hh hβ0.le hβ1.le hm_gf hm_h hm_gh hm_L
    hb k
  have hrhs_int : Integrable (fun s ↦
      (1 - μ * α k) *
          ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k - xStar‖ ^ 2 -
        μ * α k * ‖hilbertProj X hneX hclX hconvX
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) - xStar‖ ^ 2 +
        η * Metric.infDist
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 +
        (B_f_bar ^ 2 / η + B_f ^ 2) * (α k) ^ 2) μ_meas :=
    (((hx_int.const_mul (1 - μ * α k)).sub (hp_int.const_mul (μ * α k))).add
      (hd_int.const_mul η)).add (integrable_const _)
  have hint := integral_mono hv_int_raw hrhs_int hpt
  have hrhs_eq :
      ∫ s, ((1 - μ * α k) *
            ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k - xStar‖ ^ 2 -
          μ * α k * ‖hilbertProj X hneX hclX hconvX
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) - xStar‖ ^ 2 +
          η * Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 +
          (B_f_bar ^ 2 / η + B_f ^ 2) * (α k) ^ 2) ∂μ_meas =
        (1 - μ * α k) *
            ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
              xStar‖ ^ 2 ∂μ_meas -
          μ * α k *
            ∫ s, ‖hilbertProj X hneX hclX hconvX
              (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) -
              xStar‖ ^ 2 ∂μ_meas +
          η * ∫ s, Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 ∂μ_meas +
          (B_f_bar ^ 2 / η + B_f ^ 2) * (α k) ^ 2 := by
    have h1 := integral_add
      (((hx_int.const_mul (1 - μ * α k)).sub (hp_int.const_mul (μ * α k))).add
        (hd_int.const_mul η))
      (integrable_const ((B_f_bar ^ 2 / η + B_f ^ 2) * (α k) ^ 2))
    have h2 := integral_add
      ((hx_int.const_mul (1 - μ * α k)).sub (hp_int.const_mul (μ * α k)))
      (hd_int.const_mul η)
    have h3 := integral_sub (hx_int.const_mul (1 - μ * α k)) (hp_int.const_mul (μ * α k))
    simp only [Pi.add_apply, Pi.sub_apply, integral_const_mul, integral_const,
      probReal_univ, one_smul] at h1
    simp only [Pi.sub_apply, integral_const_mul] at h2 h3
    linarith
  have h2η : β * (1 - β) / (c * smbaBhSq B_h M_h L_max) = 2 * η := by
    dsimp only [η]
    ring
  have hhat : (B_f_bar ^ 2 / η + B_f ^ 2) * (α k) ^ 2 +
        (2 * β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) * (α k) ^ 2 * B_f ^ 2 =
      smbaHatConst c B_h M_h L_max B_f B_f_bar β * (α k) ^ 2 := by
    dsimp only [η]
    rw [smbaHatConst_def, smbaConvConst_def]
    field_simp [hβ0.ne', (sub_pos.mpr hβ1).ne', hr.pos_c.ne', hBh_pos.ne']
    ring
  rw [hrhs_eq] at hint
  rw [h2η] at hrecc
  have hη_eq : η = β * (1 - β) / (2 * c * smbaBhSq B_h M_h L_max) := rfl
  rw [hη_eq] at hint hrecc hhat
  linarith

/-- Intermediate expected strongly convex recurrence for `x₀ ∈ Y`: for every `k : ℕ`,
`𝔼[‖x_{k+1} - x^*‖^2] ≤ (1 - μ α_k) 𝔼[‖x_k - x^*‖^2] - μ α_k 𝔼[‖Π_X x_k - x^*‖^2] -`
`(β (1 - β) / (2 c B_h^2)) 𝔼[dist^2(x_k, X)] + \hat{C}_{β, B_f, B_h} α_k^2`. -/
theorem lemma_way_strconvSMBA {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ} {xStar : E} (hxStar : xStar ∈ optSet X f) {gf : E → E}
    (hsF : IsStrongSubgradOn Y μ f gf) {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {x₀ : E} (hx₀ : x₀ ∈ Y) {ξ : ℕ → S → Ω} {P : Measure Ω}
    {μ_meas : Measure S} (hξ : IsIIDSample ξ P μ_meas) (hX : X = feasibleSet Y h)
    (hs : IsSmoothConstraint Y h gh L) (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η))
    {c : ℝ} (hr : IsLinearRegular Y X P h c) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hα : ∀ t : ℕ, 0 ≤ α t) (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) (hL_max : ∀ η : Ω, L η ≤ L_max)
    (hBh_pos : 0 < smbaBhSq B_h M_h L_max) (k : ℕ) :
    ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1) -
        xStar‖ ^ 2 ∂μ_meas ≤
      (1 - μ * α k) *
          ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
            xStar‖ ^ 2 ∂μ_meas -
        μ * α k *
          ∫ s, ‖hilbertProj X hneX hclX hconvX
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) - xStar‖ ^ 2 ∂μ_meas -
        (β * (1 - β) / (2 * c * smbaBhSq B_h M_h L_max)) *
          ∫ s, Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 ∂μ_meas +
        smbaHatConst c B_h M_h L_max B_f B_f_bar β * (α k) ^ 2 := by
  have hXY : X ⊆ Y := hX ▸ feasibleSet_subset_left Y h
  have hneXStar : (optSet X f).Nonempty := ⟨xStar, hxStar⟩
  have hclXStar : IsClosed (optSet X f) := isClosed_optSet_feasible hclX hXY hsF hneXStar
  have hconvXStar : Convex ℝ (optSet X f) := convex_optSet_feasible hconvY hconvX hXY hsF
  have hrecc := lemma_main_reccSMBA_expectation hneY hclY hconvY (optSet_subset X f) hneXStar
    hclXStar hconvXStar hx₀ hξ hX hs hh hr hβ0 hβ1 hm_gf hm_h hm_gh hm_L hb hL_max hBh_pos k
  exact lemma_way_strconvSMBA_of_mem hneY hclY hconvY hμ hxStar hsF hξ hX hs hh hr hβ0 hβ1 hα
    hm_gf hm_h hm_gh hm_L hb hBh_pos
    (fun s ↦ smbaSeqX_mem Y hneY hclY hconvY gf h gh L α β hx₀ (fun t ↦ ξ t s) k) hrecc

/-- Unconditional intermediate strongly convex recurrence valid for all `k ≥ 1` without `x₀ ∈ Y`. -/
theorem lemma_way_strconvSMBA_of_pos {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ} {xStar : E} (hxStar : xStar ∈ optSet X f) {gf : E → E}
    (hsF : IsStrongSubgradOn Y μ f gf) {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} (x₀ : E) {ξ : ℕ → S → Ω} {P : Measure Ω}
    {μ_meas : Measure S} (hξ : IsIIDSample ξ P μ_meas) (hX : X = feasibleSet Y h)
    (hs : IsSmoothConstraint Y h gh L) (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η))
    {c : ℝ} (hr : IsLinearRegular Y X P h c) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hα : ∀ t : ℕ, 0 ≤ α t) (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) (hL_max : ∀ η : Ω, L η ≤ L_max)
    (hBh_pos : 0 < smbaBhSq B_h M_h L_max) {k : ℕ} (hk : 1 ≤ k) :
    ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1) -
        xStar‖ ^ 2 ∂μ_meas ≤
      (1 - μ * α k) *
          ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
            xStar‖ ^ 2 ∂μ_meas -
        μ * α k *
          ∫ s, ‖hilbertProj X hneX hclX hconvX
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) - xStar‖ ^ 2 ∂μ_meas -
        (β * (1 - β) / (2 * c * smbaBhSq B_h M_h L_max)) *
          ∫ s, Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 ∂μ_meas +
        smbaHatConst c B_h M_h L_max B_f B_f_bar β * (α k) ^ 2 := by
  have hXY : X ⊆ Y := hX ▸ feasibleSet_subset_left Y h
  have hneXStar : (optSet X f).Nonempty := ⟨xStar, hxStar⟩
  have hclXStar : IsClosed (optSet X f) := isClosed_optSet_feasible hclX hXY hsF hneXStar
  have hconvXStar : Convex ℝ (optSet X f) := convex_optSet_feasible hconvY hconvX hXY hsF
  have hrecc := lemma_main_reccSMBA_expectation_of_pos hneY hclY hconvY (optSet_subset X f)
    hneXStar hclXStar hconvXStar x₀ hξ hX hs hh hr hβ0 hβ1 hm_gf hm_h hm_gh hm_L hb hL_max
    hBh_pos hk
  exact lemma_way_strconvSMBA_of_mem hneY hclY hconvY hμ hxStar hsF hξ hX hs hh hr hβ0 hβ1 hα
    hm_gf hm_h hm_gh hm_L hb hBh_pos
    (fun s ↦ smbaSeqX_mem_of_pos Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) hk) hrecc

private lemma scale_strconv_recc {μ c B_h M_h L_max B_f B_f_bar β E_x1 E_x0 E_proj E_dist : ℝ}
    (hμ : 0 < μ) (hE0 : 0 ≤ E_x0) (k : ℕ)
    (hway : E_x1 ≤ (1 - μ * smbaStrongStep μ k) * E_x0 -
      μ * smbaStrongStep μ k * E_proj -
      (β * (1 - β) / (2 * c * smbaBhSq B_h M_h L_max)) * E_dist +
      smbaHatConst c B_h M_h L_max B_f B_f_bar β * (smbaStrongStep μ k) ^ 2) :
    ((k : ℝ) + 1) ^ 2 * E_x1 ≤
      (k : ℝ) ^ 2 * E_x0 + 4 / μ ^ 2 * smbaHatConst c B_h M_h L_max B_f B_f_bar β -
        2 * ((k : ℝ) + 1) * E_proj -
        (β * (1 - β) * ((k : ℝ) + 1) ^ 2 / (2 * c * smbaBhSq B_h M_h L_max)) * E_dist := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hw_nn : 0 ≤ ((k : ℝ) + 1) ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hway hw_nn
  have h1 : ((k : ℝ) + 1) ^ 2 * ((1 - μ * smbaStrongStep μ k) * E_x0) =
      ((k : ℝ) ^ 2 - 1) * E_x0 := by
    rw [smbaStrongStep_def]
    field_simp [hμ.ne', hk1]
    ring
  have h2 : ((k : ℝ) + 1) ^ 2 * (μ * smbaStrongStep μ k * E_proj) = 2 * ((k : ℝ) + 1) * E_proj := by
    rw [smbaStrongStep_def]
    field_simp [hμ.ne', hk1]
  have h3 : ((k : ℝ) + 1) ^ 2 * ((β * (1 - β) / (2 * c * smbaBhSq B_h M_h L_max)) * E_dist) =
      (β * (1 - β) * ((k : ℝ) + 1) ^ 2 / (2 * c * smbaBhSq B_h M_h L_max)) * E_dist := by
    ring
  have h4 : ((k : ℝ) + 1) ^ 2 *
        (smbaHatConst c B_h M_h L_max B_f B_f_bar β * (smbaStrongStep μ k) ^ 2) =
      4 / μ ^ 2 * smbaHatConst c B_h M_h L_max B_f B_f_bar β := by
    rw [smbaStrongStep_def]
    field_simp [hμ.ne', hk1]
    ring
  have hk2_le : ((k : ℝ) ^ 2 - 1) * E_x0 ≤ (k : ℝ) ^ 2 * E_x0 := by nlinarith
  have hdist :
      ((k : ℝ) + 1) ^ 2 *
          ((1 - μ * smbaStrongStep μ k) * E_x0 - μ * smbaStrongStep μ k * E_proj -
            (β * (1 - β) / (2 * c * smbaBhSq B_h M_h L_max)) * E_dist +
            smbaHatConst c B_h M_h L_max B_f B_f_bar β * (smbaStrongStep μ k) ^ 2) =
        ((k : ℝ) + 1) ^ 2 * ((1 - μ * smbaStrongStep μ k) * E_x0) -
          ((k : ℝ) + 1) ^ 2 * (μ * smbaStrongStep μ k * E_proj) -
          ((k : ℝ) + 1) ^ 2 * ((β * (1 - β) / (2 * c * smbaBhSq B_h M_h L_max)) * E_dist) +
          ((k : ℝ) + 1) ^ 2 *
            (smbaHatConst c B_h M_h L_max B_f B_f_bar β * (smbaStrongStep μ k) ^ 2) := by
    ring
  rw [hdist, h1, h2, h3, h4] at hmul
  linarith

/-- Strongly convex SMBA weighted recurrence for `x₀ ∈ Y` and `α_k = 2 / (μ (k + 1))`:
for all `k : ℕ`,
`(k + 1)^2 𝔼[‖x_{k+1} - x^*‖^2] ≤ k^2 𝔼[‖x_k - x^*‖^2] + (4 / μ^2) \hat{C}_{β, B_f, B_h} -`
`2 (k + 1) 𝔼[‖Π_X(x_k) - x^*‖^2] - (β (1 - β) (k + 1)^2 / (2 c B_h^2)) 𝔼[dist^2(x_k, X)]`. -/
theorem lemma_main_recc_strconvSMBA {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ} {xStar : E} (hxStar : xStar ∈ optSet X f) {gf : E → E}
    (hsF : IsStrongSubgradOn Y μ f gf) {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {β : ℝ} {x₀ : E} (hx₀ : x₀ ∈ Y) {ξ : ℕ → S → Ω} {P : Measure Ω} {μ_meas : Measure S}
    (hξ : IsIIDSample ξ P μ_meas) (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) {c : ℝ} (hr : IsLinearRegular Y X P h c)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hm_gf : Measurable gf)
    (hm_h : Measurable (Function.uncurry h)) (hm_gh : Measurable (Function.uncurry gh))
    (hm_L : Measurable L) {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀
      ξ B_f_bar B_f B_h M_h) (hL_max : ∀ η : Ω, L η ≤ L_max)
    (hBh_pos : 0 < smbaBhSq B_h M_h L_max) (k : ℕ) :
    ((k : ℝ) + 1) ^ 2 *
        ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun t ↦ ξ t s)
          (k + 1) - xStar‖ ^ 2 ∂μ_meas ≤
      (k : ℝ) ^ 2 *
          ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun t ↦ ξ t s)
            k - xStar‖ ^ 2 ∂μ_meas +
        4 / μ ^ 2 * smbaHatConst c B_h M_h L_max B_f B_f_bar β -
        2 * ((k : ℝ) + 1) *
          ∫ s, ‖hilbertProj X hneX hclX hconvX
            (smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun t ↦ ξ t s) k) -
            xStar‖ ^ 2 ∂μ_meas -
        (β * (1 - β) * ((k : ℝ) + 1) ^ 2 / (2 * c * smbaBhSq B_h M_h L_max)) *
          ∫ s, Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun t ↦ ξ t s) k)
            X ^ 2 ∂μ_meas :=
  scale_strconv_recc hμ (integral_nonneg fun _ ↦ sq_nonneg _) k
    (lemma_way_strconvSMBA hneY hclY hconvY hμ hxStar hsF hx₀ hξ hX hs hh hr hβ0 hβ1
      (smbaStrongStep_nonneg hμ.le) hm_gf hm_h hm_gh hm_L hb hL_max hBh_pos k)

/-- Unconditional strongly convex SMBA weighted recurrence valid for all `k ≥ 1` without
requiring `x₀ ∈ Y`. -/
theorem lemma_main_recc_strconvSMBA_of_pos {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ} {xStar : E} (hxStar : xStar ∈ optSet X f) {gf : E → E}
    (hsF : IsStrongSubgradOn Y μ f gf) {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {β : ℝ} (x₀ : E) {ξ : ℕ → S → Ω} {P : Measure Ω} {μ_meas : Measure S}
    (hξ : IsIIDSample ξ P μ_meas) (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) {c : ℝ} (hr : IsLinearRegular Y X P h c)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hm_gf : Measurable gf)
    (hm_h : Measurable (Function.uncurry h)) (hm_gh : Measurable (Function.uncurry gh))
    (hm_L : Measurable L) {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀
      ξ B_f_bar B_f B_h M_h) (hL_max : ∀ η : Ω, L η ≤ L_max)
    (hBh_pos : 0 < smbaBhSq B_h M_h L_max) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + 1) ^ 2 *
        ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun t ↦ ξ t s)
          (k + 1) - xStar‖ ^ 2 ∂μ_meas ≤
      (k : ℝ) ^ 2 *
          ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun t ↦ ξ t s)
            k - xStar‖ ^ 2 ∂μ_meas +
        4 / μ ^ 2 * smbaHatConst c B_h M_h L_max B_f B_f_bar β -
        2 * ((k : ℝ) + 1) *
          ∫ s, ‖hilbertProj X hneX hclX hconvX
            (smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun t ↦ ξ t s) k) -
            xStar‖ ^ 2 ∂μ_meas -
        (β * (1 - β) * ((k : ℝ) + 1) ^ 2 / (2 * c * smbaBhSq B_h M_h L_max)) *
          ∫ s, Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun t ↦ ξ t s) k)
            X ^ 2 ∂μ_meas :=
  scale_strconv_recc hμ (integral_nonneg fun _ ↦ sq_nonneg _) k
    (lemma_way_strconvSMBA_of_pos hneY hclY hconvY hμ hxStar hsF x₀ hξ hX hs hh hr hβ0 hβ1
      (smbaStrongStep_nonneg hμ.le) hm_gf hm_h hm_gh hm_L hb hL_max hBh_pos hk)

end StronglyConvexRecurrence

/-! ### Strongly convex convergence rates for weighted averages -/

section StronglyConvexRates

variable {E Ω S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace Ω] [MeasurableSpace S]

private lemma sum_range_succ_sub_self (D : ℕ → ℝ) (k : ℕ) :
    ∑ t ∈ Finset.range k, (D (t + 1) - D t) = D k - D 0 := by
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private lemma th_strconvex_telescoped {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ} {xStar : E} (hxStar : xStar ∈ optSet X f) {gf : E → E}
    (hsF : IsStrongSubgradOn Y μ f gf) {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {β : ℝ} {x₀ : E} (hx₀ : x₀ ∈ Y) {ξ : ℕ → S → Ω} {P : Measure Ω} {μ_meas : Measure S}
    (hξ : IsIIDSample ξ P μ_meas) (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) {c : ℝ} (hr : IsLinearRegular Y X P h c)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hm_gf : Measurable gf)
    (hm_h : Measurable (Function.uncurry h)) (hm_gh : Measurable (Function.uncurry gh))
    (hm_L : Measurable L) {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀
      ξ B_f_bar B_f B_h M_h) (hL_max : ∀ η : Ω, L η ≤ L_max)
    (hBh_pos : 0 < smbaBhSq B_h M_h L_max) {k : ℕ} (hk : 1 ≤ k) :
    (2 * smbaWeightSum smbaStrongWeight k / ((k : ℝ) + 1)) *
          ∫ s, ‖smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L
            (smbaStrongStep μ) β smbaStrongWeight x₀ (fun t ↦ ξ t s) k - xStar‖ ^ 2 ∂μ_meas +
        (β * (1 - β) * smbaWeightSum smbaStrongWeight k / (2 * c * smbaBhSq B_h M_h L_max)) *
          ∫ s, ‖smbaWeightedAvgX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β
            smbaStrongWeight x₀ (fun t ↦ ξ t s) k -
            smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L
              (smbaStrongStep μ) β smbaStrongWeight x₀ (fun t ↦ ξ t s) k‖ ^ 2 ∂μ_meas ≤
      (4 / μ ^ 2) * smbaHatConst c B_h M_h L_max B_f B_f_bar β * (k : ℝ) := by
  have : IsProbabilityMeasure μ_meas := hξ.isProbabilityMeasure_left
  set S_k : ℝ := smbaWeightSum smbaStrongWeight k
  have hSpos : 0 < S_k := smbaWeightSum_pos_of_pos smbaStrongWeight_pos hk
  have hSnn : ∀ t < k, 0 ≤ smbaStrongWeight t := fun t _ ↦ smbaStrongWeight_nonneg t
  let D : ℕ → ℝ := fun t ↦ (t : ℝ) ^ 2 *
    ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s) t -
      xStar‖ ^ 2 ∂μ_meas
  have hstep : ∀ t ∈ Finset.range k,
      2 / ((k : ℝ) + 1) * (smbaStrongWeight t *
          ∫ s, ‖hilbertProj X hneX hclX hconvX
            (smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s) t) -
            xStar‖ ^ 2 ∂μ_meas) +
        (β * (1 - β) / (2 * c * smbaBhSq B_h M_h L_max)) * (smbaStrongWeight t *
          ∫ s, Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s) t)
            X ^ 2 ∂μ_meas) ≤
        D t - D (t + 1) + 4 / μ ^ 2 * smbaHatConst c B_h M_h L_max B_f B_f_bar β := by
    intro t ht
    have ht_lt : t < k := Finset.mem_range.mp ht
    have hrecc := lemma_main_recc_strconvSMBA hneY hclY hconvY hμ hxStar hsF hx₀ hξ hX hs hh hr
      hβ0 hβ1 hm_gf hm_h hm_gh hm_L hb hL_max hBh_pos t
    have hmono1 :
        2 / ((k : ℝ) + 1) * (smbaStrongWeight t *
            ∫ s, ‖hilbertProj X hneX hclX hconvX
              (smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s) t) -
              xStar‖ ^ 2 ∂μ_meas) ≤
          2 * ((t : ℝ) + 1) *
            ∫ s, ‖hilbertProj X hneX hclX hconvX
              (smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s) t) -
              xStar‖ ^ 2 ∂μ_meas := by
      have hp_nn : 0 ≤ ∫ s, ‖hilbertProj X hneX hclX hconvX
          (smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s) t) -
          xStar‖ ^ 2 ∂μ_meas := integral_nonneg fun _ ↦ sq_nonneg _
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have htk1 : (t : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : t + 1 ≤ k + 1)
      have hc_le : 2 / ((k : ℝ) + 1) * smbaStrongWeight t ≤ 2 * ((t : ℝ) + 1) := by
        rw [smbaStrongWeight_def]
        have h1 : 2 * ((t : ℝ) + 1) ^ 2 ≤ 2 * ((t : ℝ) + 1) * ((k : ℝ) + 1) := by nlinarith
        have heq : 2 / ((k : ℝ) + 1) * ((t : ℝ) + 1) ^ 2 =
            (2 * ((t : ℝ) + 1) ^ 2) / ((k : ℝ) + 1) := by ring
        rw [heq, div_le_iff₀ hk1_pos]
        exact h1
      have hm := mul_le_mul_of_nonneg_right hc_le hp_nn
      linarith
    have heq_D1 : D (t + 1) = ((t : ℝ) + 1) ^ 2 *
        ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s)
          (t + 1) - xStar‖ ^ 2 ∂μ_meas := by
      dsimp only [D]
      push_cast
      rfl
    have heq_D0 : D t = (t : ℝ) ^ 2 *
        ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s) t -
          xStar‖ ^ 2 ∂μ_meas := rfl
    have heq_w :
        (β * (1 - β) / (2 * c * smbaBhSq B_h M_h L_max)) * (smbaStrongWeight t *
            ∫ s, Metric.infDist
              (smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s) t)
              X ^ 2 ∂μ_meas) =
          (β * (1 - β) * ((t : ℝ) + 1) ^ 2 / (2 * c * smbaBhSq B_h M_h L_max)) *
            ∫ s, Metric.infDist
              (smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s) t)
              X ^ 2 ∂μ_meas := by
      rw [smbaStrongWeight_def]
      ring
    rw [heq_D1, heq_D0, heq_w]
    linarith
  have hsum := Finset.sum_le_sum hstep
  have hD0 : D 0 = 0 := by simp [D]
  have hDk_nn : 0 ≤ D k := mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have htel : ∑ t ∈ Finset.range k, (D t - D (t + 1)) = D 0 - D k := by
    have h := sum_range_succ_sub_self D k
    have hneg : ∑ t ∈ Finset.range k, (D t - D (t + 1)) =
        -(∑ t ∈ Finset.range k, (D (t + 1) - D t)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib] at hsum
  have htel2 : (∑ x ∈ Finset.range k, (D x - D (x + 1))) = D 0 - D k := htel
  have hrhs_le :
      (∑ x ∈ Finset.range k, (D x - D (x + 1))) +
          ∑ x ∈ Finset.range k, (4 / μ ^ 2 * smbaHatConst c B_h M_h L_max B_f B_f_bar β) ≤
        (4 / μ ^ 2) * smbaHatConst c B_h M_h L_max B_f B_f_bar β * (k : ℝ) := by
    rw [htel2, hD0, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  have hj1_int : Integrable (fun s ↦ ‖smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h
      gh L (smbaStrongStep μ) β smbaStrongWeight x₀ (fun t ↦ ξ t s) k - xStar‖ ^ 2) μ_meas :=
    integrable_norm_smbaWeightedAvgProj_sub_const_sq hξ hX hs hh hβ0.le hβ1.le hm_gf hm_h hm_gh
      hm_L hb hxStar.1 hSnn hSpos
  have hp_int : ∀ t ∈ Finset.range k, Integrable (fun s ↦ smbaStrongWeight t *
      ‖hilbertProj X hneX hclX hconvX
        (smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s) t) -
        xStar‖ ^ 2) μ_meas := fun t _ ↦
    (integrable_norm_hilbertProj_smbaSeqX_sub_const_sq hξ hX hs hh hβ0.le hβ1.le hm_gf hm_h
      hm_gh hm_L hb hxStar.1 t).const_mul (smbaStrongWeight t)
  have hj1_rhs_int : Integrable (fun s ↦ S_k⁻¹ * ∑ t ∈ Finset.range k, smbaStrongWeight t *
      ‖hilbertProj X hneX hclX hconvX
        (smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s) t) -
        xStar‖ ^ 2) μ_meas :=
    (integrable_finsetSum (Finset.range k) hp_int).const_mul S_k⁻¹
  have hj1_mono := integral_mono hj1_int hj1_rhs_int fun s ↦
    norm_smbaWeightedAvgProj_sub_const_sq_le Y X hneX hclX hconvX hneY hclY hconvY gf h gh L
      (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s) hSnn hSpos xStar
  have hj1_eq : ∫ s, (S_k⁻¹ * ∑ t ∈ Finset.range k, smbaStrongWeight t *
        ‖hilbertProj X hneX hclX hconvX
          (smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s) t) -
          xStar‖ ^ 2) ∂μ_meas =
      S_k⁻¹ * ∑ t ∈ Finset.range k, smbaStrongWeight t *
        ∫ s, ‖hilbertProj X hneX hclX hconvX
          (smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s) t) -
          xStar‖ ^ 2 ∂μ_meas := by
    rw [integral_const_mul, integral_finsetSum (Finset.range k) hp_int]
    congr 1
    exact Finset.sum_congr rfl fun t _ ↦ integral_const_mul _ _
  rw [hj1_eq] at hj1_mono
  have hj2_int := integrable_norm_smbaWeightedAvgX_sub_proj_sq hξ hX hs hh hβ0.le hβ1.le hm_gf
    hm_h hm_gh hm_L hb hSnn hSpos
  have hd_int : ∀ t ∈ Finset.range k, Integrable (fun s ↦ smbaStrongWeight t *
      Metric.infDist
        (smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s) t)
        X ^ 2) μ_meas := fun t _ ↦
    (integrable_infDist_sq_smbaSeqX hξ hX hs hh hβ0.le hβ1.le hm_gf hm_h hm_gh hm_L hb
      t).const_mul (smbaStrongWeight t)
  have hj2_rhs_int : Integrable (fun s ↦ S_k⁻¹ * ∑ t ∈ Finset.range k, smbaStrongWeight t *
      Metric.infDist
        (smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s) t)
        X ^ 2) μ_meas :=
    (integrable_finsetSum (Finset.range k) hd_int).const_mul S_k⁻¹
  have hj2_mono := integral_mono hj2_int hj2_rhs_int fun s ↦
    norm_smbaWeightedAvgX_sub_proj_sq_le Y X hneX hclX hconvX hneY hclY hconvY gf h gh L
      (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s) hSnn hSpos
  have hj2_eq : ∫ s, (S_k⁻¹ * ∑ t ∈ Finset.range k, smbaStrongWeight t *
        Metric.infDist
          (smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s) t)
          X ^ 2) ∂μ_meas =
      S_k⁻¹ * ∑ t ∈ Finset.range k, smbaStrongWeight t *
        ∫ s, Metric.infDist
          (smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s) t)
          X ^ 2 ∂μ_meas := by
    rw [integral_const_mul, integral_finsetSum (Finset.range k) hd_int]
    congr 1
    exact Finset.sum_congr rfl fun t _ ↦ integral_const_mul _ _
  rw [hj2_eq] at hj2_mono
  have hc1_nn : 0 ≤ 2 * S_k / ((k : ℝ) + 1) := by positivity
  have hm1 := mul_le_mul_of_nonneg_left hj1_mono hc1_nn
  have hc1_eq : (2 * S_k / ((k : ℝ) + 1)) * (S_k⁻¹ * ∑ t ∈ Finset.range k, smbaStrongWeight t *
      ∫ s, ‖hilbertProj X hneX hclX hconvX
        (smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s) t) -
        xStar‖ ^ 2 ∂μ_meas) =
      2 / ((k : ℝ) + 1) * ∑ t ∈ Finset.range k, smbaStrongWeight t *
        ∫ s, ‖hilbertProj X hneX hclX hconvX
          (smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s) t) -
          xStar‖ ^ 2 ∂μ_meas := by
    field_simp [hSpos.ne']
  have hc2_nn : 0 ≤ β * (1 - β) * S_k / (2 * c * smbaBhSq B_h M_h L_max) :=
    div_nonneg (mul_nonneg (mul_pos hβ0 (sub_pos.mpr hβ1)).le hSpos.le)
      (mul_pos (mul_pos two_pos hr.pos_c) hBh_pos).le
  have hm2 := mul_le_mul_of_nonneg_left hj2_mono hc2_nn
  have hc2_eq : (β * (1 - β) * S_k / (2 * c * smbaBhSq B_h M_h L_max)) *
      (S_k⁻¹ * ∑ t ∈ Finset.range k, smbaStrongWeight t *
        ∫ s, Metric.infDist
          (smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s) t)
          X ^ 2 ∂μ_meas) =
      (β * (1 - β) / (2 * c * smbaBhSq B_h M_h L_max)) *
        ∑ t ∈ Finset.range k, smbaStrongWeight t *
          ∫ s, Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s) t)
            X ^ 2 ∂μ_meas := by
    field_simp [hSpos.ne', hr.pos_c.ne', hBh_pos.ne']
  rw [hc1_eq] at hm1
  rw [hc2_eq] at hm2
  have hsum_le :
      2 / ((k : ℝ) + 1) * ∑ t ∈ Finset.range k, smbaStrongWeight t *
          ∫ s, ‖hilbertProj X hneX hclX hconvX
            (smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s) t) -
            xStar‖ ^ 2 ∂μ_meas +
        (β * (1 - β) / (2 * c * smbaBhSq B_h M_h L_max)) *
          ∑ t ∈ Finset.range k, smbaStrongWeight t *
            ∫ s, Metric.infDist
              (smbaSeqX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀ (fun j ↦ ξ j s) t)
              X ^ 2 ∂μ_meas ≤
        (4 / μ ^ 2) * smbaHatConst c B_h M_h L_max B_f B_f_bar β * (k : ℝ) := by
    have hsplit_tel :
        ∑ x ∈ Finset.range k, (D x - D (x + 1)) =
          ∑ x ∈ Finset.range k, D x - ∑ x ∈ Finset.range k, D (x + 1) := by
      exact Finset.sum_sub_distrib D (fun x ↦ D (x + 1))
    linarith
  exact (add_le_add hm1 hm2).trans hsum_le

/-- Explicit `O(1 / (k + 1))` bound for the feasible weighted projection average `\hat{w}_k` around
`x^*` (`1 ≤ k`). -/
theorem th_strconvex_caseSMBA_proj {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ} {xStar : E} (hxStar : xStar ∈ optSet X f) {gf : E → E}
    (hsF : IsStrongSubgradOn Y μ f gf) {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {β : ℝ} {x₀ : E} (hx₀ : x₀ ∈ Y) {ξ : ℕ → S → Ω} {P : Measure Ω} {μ_meas : Measure S}
    (hξ : IsIIDSample ξ P μ_meas) (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) {c : ℝ} (hr : IsLinearRegular Y X P h c)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hm_gf : Measurable gf)
    (hm_h : Measurable (Function.uncurry h)) (hm_gh : Measurable (Function.uncurry gh))
    (hm_L : Measurable L) {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀
      ξ B_f_bar B_f B_h M_h) (hL_max : ∀ η : Ω, L η ≤ L_max)
    (hBh_pos : 0 < smbaBhSq B_h M_h L_max) {k : ℕ} (hk : 1 ≤ k) :
    ∫ s, ‖smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L
        (smbaStrongStep μ) β smbaStrongWeight x₀ (fun t ↦ ξ t s) k - xStar‖ ^ 2 ∂μ_meas ≤
      8 * smbaHatConst c B_h M_h L_max B_f B_f_bar β / (μ ^ 2 * ((k : ℝ) + 1)) := by
  have htel := th_strconvex_telescoped hneY hclY hconvY hμ hxStar hsF hx₀ hξ hX hs hh hr hβ0 hβ1
    hm_gf hm_h hm_gh hm_L hb hL_max hBh_pos hk
  set S_k := smbaWeightSum smbaStrongWeight k
  have hSpos : 0 < S_k := smbaWeightSum_pos_of_pos smbaStrongWeight_pos hk
  have hterm2_nn : 0 ≤
      (β * (1 - β) * S_k / (2 * c * smbaBhSq B_h M_h L_max)) *
        ∫ s, ‖smbaWeightedAvgX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β
          smbaStrongWeight x₀ (fun t ↦ ξ t s) k -
          smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L
            (smbaStrongStep μ) β smbaStrongWeight x₀ (fun t ↦ ξ t s) k‖ ^ 2 ∂μ_meas := by
    have hcoeff : 0 ≤ β * (1 - β) * S_k / (2 * c * smbaBhSq B_h M_h L_max) :=
      div_nonneg (mul_nonneg (mul_pos hβ0 (sub_pos.mpr hβ1)).le hSpos.le)
        (mul_pos (mul_pos two_pos hr.pos_c) hBh_pos).le
    exact mul_nonneg hcoeff (integral_nonneg fun _ ↦ sq_nonneg _)
  have hle1 : (2 * S_k / ((k : ℝ) + 1)) *
      ∫ s, ‖smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L
        (smbaStrongStep μ) β smbaStrongWeight x₀ (fun t ↦ ξ t s) k - xStar‖ ^ 2 ∂μ_meas ≤
      (4 / μ ^ 2) * smbaHatConst c B_h M_h L_max B_f B_f_bar β * (k : ℝ) := by
    linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hcoeff_pos : 0 < 2 * S_k / ((k : ℝ) + 1) := div_pos (mul_pos two_pos hSpos) hk1_pos
  have hdiv := (le_div_iff₀' hcoeff_pos).mpr hle1
  have hrw : (4 / μ ^ 2 * smbaHatConst c B_h M_h L_max B_f B_f_bar β * (k : ℝ)) /
        (2 * S_k / ((k : ℝ) + 1)) =
      2 * smbaHatConst c B_h M_h L_max B_f B_f_bar β / μ ^ 2 *
        ((k : ℝ) * ((k : ℝ) + 1) / S_k) := by
    field_simp [hμ.ne', hSpos.ne', hk1_pos.ne']
    ring
  rw [hrw] at hdiv
  have hpoly := mul_smbaStrongWeight_le_four_mul_smbaWeightSum hk
  have hratio : (k : ℝ) * ((k : ℝ) + 1) / S_k ≤ 4 / ((k : ℝ) + 1) := by
    rw [div_le_div_iff₀ hSpos hk1_pos]
    calc
      (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 1) = (k : ℝ) * ((k : ℝ) + 1) ^ 2 := by ring
      _ ≤ 4 * S_k := hpoly
  have hC_nn : 0 ≤ 2 * smbaHatConst c B_h M_h L_max B_f B_f_bar β / μ ^ 2 := by
    have hhat := smbaHatConst_nonneg (B_h := B_h) (M_h := M_h) (L_max := L_max)
      (B_f := B_f) (B_f_bar := B_f_bar) hr.pos_c.le hβ0.le hβ1.le
    positivity
  have hfin := hdiv.trans (mul_le_mul_of_nonneg_left hratio hC_nn)
  refine hfin.trans_eq ?_
  field_simp [hμ.ne', hk1_pos.ne']
  ring

/-- Explicit `O(1 / (k + 1)^2)` bound on `𝔼[‖\hat{x}_k - \hat{w}_k‖^2]` for strongly convex
SMBA (`1 ≤ k`). -/
theorem th_strconvex_caseSMBA_diff {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ} {xStar : E} (hxStar : xStar ∈ optSet X f) {gf : E → E}
    (hsF : IsStrongSubgradOn Y μ f gf) {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {β : ℝ} {x₀ : E} (hx₀ : x₀ ∈ Y) {ξ : ℕ → S → Ω} {P : Measure Ω} {μ_meas : Measure S}
    (hξ : IsIIDSample ξ P μ_meas) (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) {c : ℝ} (hr : IsLinearRegular Y X P h c)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hm_gf : Measurable gf)
    (hm_h : Measurable (Function.uncurry h)) (hm_gh : Measurable (Function.uncurry gh))
    (hm_L : Measurable L) {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀
      ξ B_f_bar B_f B_h M_h) (hL_max : ∀ η : Ω, L η ≤ L_max)
    (hBh_pos : 0 < smbaBhSq B_h M_h L_max) {k : ℕ} (hk : 1 ≤ k) :
    ∫ s, ‖smbaWeightedAvgX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β smbaStrongWeight x₀
        (fun t ↦ ξ t s) k -
        smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L (smbaStrongStep μ) β
          smbaStrongWeight x₀ (fun t ↦ ξ t s) k‖ ^ 2 ∂μ_meas ≤
      32 * c * smbaBhSq B_h M_h L_max * smbaHatConst c B_h M_h L_max B_f B_f_bar β /
        (β * (1 - β) * μ ^ 2 * ((k : ℝ) + 1) ^ 2) := by
  have htel := th_strconvex_telescoped hneY hclY hconvY hμ hxStar hsF hx₀ hξ hX hs hh hr hβ0 hβ1
    hm_gf hm_h hm_gh hm_L hb hL_max hBh_pos hk
  set S_k := smbaWeightSum smbaStrongWeight k
  have hSpos : 0 < S_k := smbaWeightSum_pos_of_pos smbaStrongWeight_pos hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hterm1_nn : 0 ≤
      (2 * S_k / ((k : ℝ) + 1)) *
        ∫ s, ‖smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L
          (smbaStrongStep μ) β smbaStrongWeight x₀ (fun t ↦ ξ t s) k - xStar‖ ^ 2 ∂μ_meas :=
    mul_nonneg (div_nonneg (mul_pos two_pos hSpos).le hk1_pos.le)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hle2 : (β * (1 - β) * S_k / (2 * c * smbaBhSq B_h M_h L_max)) *
      ∫ s, ‖smbaWeightedAvgX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β
        smbaStrongWeight x₀ (fun t ↦ ξ t s) k -
        smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L
          (smbaStrongStep μ) β smbaStrongWeight x₀ (fun t ↦ ξ t s) k‖ ^ 2 ∂μ_meas ≤
      (4 / μ ^ 2) * smbaHatConst c B_h M_h L_max B_f B_f_bar β * (k : ℝ) := by
    linarith
  have hcoeff_pos : 0 < β * (1 - β) * S_k / (2 * c * smbaBhSq B_h M_h L_max) :=
    div_pos (mul_pos (mul_pos hβ0 (sub_pos.mpr hβ1)) hSpos)
      (mul_pos (mul_pos two_pos hr.pos_c) hBh_pos)
  have hdiv := (le_div_iff₀' hcoeff_pos).mpr hle2
  have hrw : (4 / μ ^ 2 * smbaHatConst c B_h M_h L_max B_f B_f_bar β * (k : ℝ)) /
        (β * (1 - β) * S_k / (2 * c * smbaBhSq B_h M_h L_max)) =
      (8 * c * smbaBhSq B_h M_h L_max * smbaHatConst c B_h M_h L_max B_f B_f_bar β /
          (β * (1 - β) * μ ^ 2)) *
        ((k : ℝ) / S_k) := by
    field_simp [hμ.ne', hSpos.ne', hβ0.ne', (sub_pos.mpr hβ1).ne', hr.pos_c.ne', hBh_pos.ne']
    ring
  rw [hrw] at hdiv
  have hpoly := mul_smbaStrongWeight_le_four_mul_smbaWeightSum hk
  have hratio : (k : ℝ) / S_k ≤ 4 / ((k : ℝ) + 1) ^ 2 := by
    rw [div_le_div_iff₀ hSpos (by positivity)]
    exact hpoly
  have hC_nn : 0 ≤ 8 * c * smbaBhSq B_h M_h L_max * smbaHatConst c B_h M_h L_max B_f B_f_bar β /
      (β * (1 - β) * μ ^ 2) := by
    have hhat := smbaHatConst_nonneg (B_h := B_h) (M_h := M_h) (L_max := L_max)
      (B_f := B_f) (B_f_bar := B_f_bar) hr.pos_c.le hβ0.le hβ1.le
    have h1mb : 0 ≤ 1 - β := (sub_pos.mpr hβ1).le
    have hc : 0 ≤ c := hr.pos_c.le
    have hbh : 0 ≤ smbaBhSq B_h M_h L_max := hBh_pos.le
    positivity
  have hfin := hdiv.trans (mul_le_mul_of_nonneg_left hratio hC_nn)
  refine hfin.trans_eq ?_
  field_simp [hβ0.ne', (sub_pos.mpr hβ1).ne', hμ.ne', hk1_pos.ne']
  ring

/-- Explicit non-asymptotic strongly convex convergence bounds for the `(t + 1)^2`-weighted ergodic
average `\hat{x}_k` (`1 ≤ k`):
`𝔼[‖\hat{x}_k - x^*‖^2] ≤ 16 \hat{C} / (μ^2 (k + 1)) +`
`64 c B_h^2 \hat{C} / (β (1 - β) μ^2 (k + 1)^2)` and
`𝔼[dist^2(\hat{x}_k, X)] ≤ 32 c B_h^2 \hat{C} / (β (1 - β) μ^2 (k + 1)^2)`. -/
theorem th_strconvex_caseSMBA {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ} {xStar : E} (hxStar : xStar ∈ optSet X f) {gf : E → E}
    (hsF : IsStrongSubgradOn Y μ f gf) {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {β : ℝ} {x₀ : E} (hx₀ : x₀ ∈ Y) {ξ : ℕ → S → Ω} {P : Measure Ω} {μ_meas : Measure S}
    (hξ : IsIIDSample ξ P μ_meas) (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) {c : ℝ} (hr : IsLinearRegular Y X P h c)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hm_gf : Measurable gf)
    (hm_h : Measurable (Function.uncurry h)) (hm_gh : Measurable (Function.uncurry gh))
    (hm_L : Measurable L) {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀
      ξ B_f_bar B_f B_h M_h) (hL_max : ∀ η : Ω, L η ≤ L_max)
    (hBh_pos : 0 < smbaBhSq B_h M_h L_max) {k : ℕ} (hk : 1 ≤ k) :
    ∫ s, ‖smbaWeightedAvgX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β smbaStrongWeight x₀
          (fun t ↦ ξ t s) k - xStar‖ ^ 2 ∂μ_meas ≤
        16 * smbaHatConst c B_h M_h L_max B_f B_f_bar β / (μ ^ 2 * ((k : ℝ) + 1)) +
          64 * c * smbaBhSq B_h M_h L_max * smbaHatConst c B_h M_h L_max B_f B_f_bar β /
            (β * (1 - β) * μ ^ 2 * ((k : ℝ) + 1) ^ 2) ∧
      ∫ s, Metric.infDist (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β
          smbaStrongWeight x₀ (fun t ↦ ξ t s) k) X ^ 2 ∂μ_meas ≤
        32 * c * smbaBhSq B_h M_h L_max * smbaHatConst c B_h M_h L_max B_f B_f_bar β /
          (β * (1 - β) * μ ^ 2 * ((k : ℝ) + 1) ^ 2) := by
  have : IsProbabilityMeasure μ_meas := hξ.isProbabilityMeasure_left
  have hSpos : 0 < smbaWeightSum smbaStrongWeight k :=
    smbaWeightSum_pos_of_pos smbaStrongWeight_pos hk
  have hSnn : ∀ t < k, 0 ≤ smbaStrongWeight t := fun t _ ↦ smbaStrongWeight_nonneg t
  have hproj := th_strconvex_caseSMBA_proj hneY hclY hconvY hμ hxStar hsF hx₀ hξ hX hs hh hr hβ0
    hβ1 hm_gf hm_h hm_gh hm_L hb hL_max hBh_pos hk
  have hdiff := th_strconvex_caseSMBA_diff hneY hclY hconvY hμ hxStar hsF hx₀ hξ hX hs hh hr hβ0
    hβ1 hm_gf hm_h hm_gh hm_L hb hL_max hBh_pos hk
  have hx_int := integrable_norm_smbaWeightedAvgX_sub_const_sq hξ hX hs hh hβ0.le hβ1.le hm_gf
    hm_h hm_gh hm_L hb hxStar.1 hSnn hSpos
  have hxw_int := integrable_norm_smbaWeightedAvgX_sub_proj_sq hξ hX hs hh hβ0.le hβ1.le hm_gf
    hm_h hm_gh hm_L hb hSnn hSpos
  have hwx_int := integrable_norm_smbaWeightedAvgProj_sub_const_sq hξ hX hs hh hβ0.le hβ1.le hm_gf
    hm_h hm_gh hm_L hb hxStar.1 hSnn hSpos
  have hd_int := integrable_infDist_sq_smbaWeightedAvgX hξ hX hs hh hβ0.le hβ1.le hm_gf hm_h hm_gh
    hm_L hb hSnn hSpos
  refine ⟨?_, ?_⟩
  · have hpt : ∀ s : S,
        ‖smbaWeightedAvgX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β smbaStrongWeight x₀
            (fun t ↦ ξ t s) k - xStar‖ ^ 2 ≤
          2 * ‖smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L
              (smbaStrongStep μ) β smbaStrongWeight x₀ (fun t ↦ ξ t s) k - xStar‖ ^ 2 +
            2 * ‖smbaWeightedAvgX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β
                smbaStrongWeight x₀ (fun t ↦ ξ t s) k -
                smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L
                  (smbaStrongStep μ) β smbaStrongWeight x₀ (fun t ↦ ξ t s) k‖ ^ 2 := fun s ↦ by
      set xhat := smbaWeightedAvgX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β
        smbaStrongWeight x₀ (fun t ↦ ξ t s) k
      set what := smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L
        (smbaStrongStep μ) β smbaStrongWeight x₀ (fun t ↦ ξ t s) k
      have htri : ‖xhat - xStar‖ ≤ ‖what - xStar‖ + ‖xhat - what‖ := by
        calc
          ‖xhat - xStar‖ = ‖(what - xStar) + (xhat - what)‖ := by congr 1; abel
          _ ≤ ‖what - xStar‖ + ‖xhat - what‖ := norm_add_le _ _
      have hsq : ‖xhat - xStar‖ ^ 2 ≤ (‖what - xStar‖ + ‖xhat - what‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖what - xStar‖ - ‖xhat - what‖)]
    have hsum_int : Integrable (fun s : S ↦
        2 * ‖smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L
            (smbaStrongStep μ) β smbaStrongWeight x₀ (fun t ↦ ξ t s) k - xStar‖ ^ 2 +
          2 * ‖smbaWeightedAvgX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β
              smbaStrongWeight x₀ (fun t ↦ ξ t s) k -
              smbaWeightedAvgProj Y X hneX hclX hconvX hneY hclY hconvY gf h gh L
                (smbaStrongStep μ) β smbaStrongWeight x₀ (fun t ↦ ξ t s) k‖ ^ 2) μ_meas :=
      (hwx_int.const_mul 2).add (hxw_int.const_mul 2)
    have hm := integral_mono hx_int hsum_int hpt
    rw [integral_add (hwx_int.const_mul 2) (hxw_int.const_mul 2), integral_const_mul,
      integral_const_mul] at hm
    have heq_opt :
        2 * (8 * smbaHatConst c B_h M_h L_max B_f B_f_bar β / (μ ^ 2 * ((k : ℝ) + 1))) +
          2 * (32 * c * smbaBhSq B_h M_h L_max * smbaHatConst c B_h M_h L_max B_f B_f_bar β /
            (β * (1 - β) * μ ^ 2 * ((k : ℝ) + 1) ^ 2)) =
          16 * smbaHatConst c B_h M_h L_max B_f B_f_bar β / (μ ^ 2 * ((k : ℝ) + 1)) +
            64 * c * smbaBhSq B_h M_h L_max * smbaHatConst c B_h M_h L_max B_f B_f_bar β /
              (β * (1 - β) * μ ^ 2 * ((k : ℝ) + 1) ^ 2) := by
      ring
    linarith
  · have hm := integral_mono hd_int hxw_int fun s ↦
      infDist_sq_smbaWeightedAvgX_le Y X hneX hclX hconvX hneY hclY hconvY gf h gh L
        (smbaStrongStep μ) β x₀ (fun t ↦ ξ t s) hSnn hSpos
    exact hm.trans hdiff

/-- Asymptotic convergence rates for strongly convex SMBA with `α_k = 2 / (μ (k + 1))` and
weights `(t + 1)^2`:
`𝔼[‖\hat{x}_k - x^*‖^2] = O((k + 1)^{-1} + (k + 1)^{-2})` and
`𝔼[dist^2(\hat{x}_k, X)] = O((k + 1)^{-2})`. -/
theorem th_strconvex_caseSMBA_isBigO {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {μ : ℝ} (hμ : 0 < μ) {f : E → ℝ} {xStar : E} (hxStar : xStar ∈ optSet X f) {gf : E → E}
    (hsF : IsStrongSubgradOn Y μ f gf) {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {β : ℝ} {x₀ : E} (hx₀ : x₀ ∈ Y) {ξ : ℕ → S → Ω} {P : Measure Ω} {μ_meas : Measure S}
    (hξ : IsIIDSample ξ P μ_meas) (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) {c : ℝ} (hr : IsLinearRegular Y X P h c)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hm_gf : Measurable gf)
    (hm_h : Measurable (Function.uncurry h)) (hm_gh : Measurable (Function.uncurry gh))
    (hm_L : Measurable L) {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L (smbaStrongStep μ) β x₀
      ξ B_f_bar B_f B_h M_h) (hL_max : ∀ η : Ω, L η ≤ L_max)
    (hBh_pos : 0 < smbaBhSq B_h M_h L_max) :
    (fun k : ℕ ↦ ∫ s, ‖smbaWeightedAvgX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β
        smbaStrongWeight x₀ (fun t ↦ ξ t s) k - xStar‖ ^ 2 ∂μ_meas)
      =O[atTop] (fun k : ℕ ↦
        smbaHatConst c B_h M_h L_max B_f B_f_bar β / (μ ^ 2 * ((k : ℝ) + 1)) +
          c * smbaBhSq B_h M_h L_max * smbaHatConst c B_h M_h L_max B_f B_f_bar β /
            (β * (1 - β) * μ ^ 2 * ((k : ℝ) + 1) ^ 2)) ∧
    (fun k : ℕ ↦ ∫ s, Metric.infDist (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L
        (smbaStrongStep μ) β smbaStrongWeight x₀ (fun t ↦ ξ t s) k) X ^ 2 ∂μ_meas)
      =O[atTop] (fun k : ℕ ↦
        c * smbaBhSq B_h M_h L_max * smbaHatConst c B_h M_h L_max B_f B_f_bar β /
          (β * (1 - β) * μ ^ 2 * ((k : ℝ) + 1) ^ 2)) := by
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  have hhat : 0 ≤ smbaHatConst c B_h M_h L_max B_f B_f_bar β :=
    smbaHatConst_nonneg hr.pos_c.le hβ0.le hβ1.le
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨64, eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩,
    Asymptotics.isBigO_iff.mpr ⟨32, eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩⟩
  · have hbd := (th_strconvex_caseSMBA hneY hclY hconvY hμ hxStar hsF hx₀ hξ hX hs hh hr hβ0 hβ1
      hm_gf hm_h hm_gh hm_L hb hL_max hBh_pos hk).1
    have hL_nn : 0 ≤ ∫ s, ‖smbaWeightedAvgX Y hneY hclY hconvY gf h gh L (smbaStrongStep μ) β
        smbaStrongWeight x₀ (fun t ↦ ξ t s) k - xStar‖ ^ 2 ∂μ_meas :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hR1_nn : 0 ≤ smbaHatConst c B_h M_h L_max B_f B_f_bar β / (μ ^ 2 * ((k : ℝ) + 1)) := by
      positivity
    have hR2_nn : 0 ≤ c * smbaBhSq B_h M_h L_max * smbaHatConst c B_h M_h L_max B_f B_f_bar β /
        (β * (1 - β) * μ ^ 2 * ((k : ℝ) + 1) ^ 2) := by
      have hc := hr.pos_c.le
      have hbh := hBh_pos.le
      positivity
    rw [Real.norm_of_nonneg hL_nn, Real.norm_of_nonneg (add_nonneg hR1_nn hR2_nn)]
    have h16 : 16 * smbaHatConst c B_h M_h L_max B_f B_f_bar β / (μ ^ 2 * ((k : ℝ) + 1)) =
        16 * (smbaHatConst c B_h M_h L_max B_f B_f_bar β / (μ ^ 2 * ((k : ℝ) + 1))) := by ring
    have h64 :
        64 * c * smbaBhSq B_h M_h L_max * smbaHatConst c B_h M_h L_max B_f B_f_bar β /
            (β * (1 - β) * μ ^ 2 * ((k : ℝ) + 1) ^ 2) =
          64 * (c * smbaBhSq B_h M_h L_max * smbaHatConst c B_h M_h L_max B_f B_f_bar β /
            (β * (1 - β) * μ ^ 2 * ((k : ℝ) + 1) ^ 2)) := by
      ring
    have hup : 16 * smbaHatConst c B_h M_h L_max B_f B_f_bar β / (μ ^ 2 * ((k : ℝ) + 1)) +
          64 * c * smbaBhSq B_h M_h L_max * smbaHatConst c B_h M_h L_max B_f B_f_bar β /
            (β * (1 - β) * μ ^ 2 * ((k : ℝ) + 1) ^ 2) ≤
        64 * (smbaHatConst c B_h M_h L_max B_f B_f_bar β / (μ ^ 2 * ((k : ℝ) + 1)) +
          c * smbaBhSq B_h M_h L_max * smbaHatConst c B_h M_h L_max B_f B_f_bar β /
            (β * (1 - β) * μ ^ 2 * ((k : ℝ) + 1) ^ 2)) := by
      linarith
    exact hbd.trans hup
  · have hbd := (th_strconvex_caseSMBA hneY hclY hconvY hμ hxStar hsF hx₀ hξ hX hs hh hr hβ0 hβ1
      hm_gf hm_h hm_gh hm_L hb hL_max hBh_pos hk).2
    have hL_nn : 0 ≤ ∫ s, Metric.infDist (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L
        (smbaStrongStep μ) β smbaStrongWeight x₀ (fun t ↦ ξ t s) k) X ^ 2 ∂μ_meas :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hR_nn : 0 ≤ c * smbaBhSq B_h M_h L_max * smbaHatConst c B_h M_h L_max B_f B_f_bar β /
        (β * (1 - β) * μ ^ 2 * ((k : ℝ) + 1) ^ 2) := by
      have hc := hr.pos_c.le
      have hbh := hBh_pos.le
      positivity
    rw [Real.norm_of_nonneg hL_nn, Real.norm_of_nonneg hR_nn]
    exact hbd.trans_eq (by ring)

end StronglyConvexRates

end Papers.arxiv_2402_15016

end
