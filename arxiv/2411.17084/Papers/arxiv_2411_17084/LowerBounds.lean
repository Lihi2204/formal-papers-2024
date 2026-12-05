module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Brown, Jeffrey S. Rosenthal, "Upper
   and lower bounds on the subgeometric convergence of adaptive Markov chain Monte Carlo",
   arXiv:2411.17084, https://arxiv.org/abs/2411.17084. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2411_17084.Preliminaries
public import Papers.arxiv_2411_17084.SubgeometricRate

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# General Subgeometric Lower Bounds for Adaptive MCMC

This module formalizes the general lower bounds on total variation and weak convergence for
adaptive Markov chain Monte Carlo under arbitrary adaptation plans under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_17084.lowerBoundConst`: the explicit prefactor
  `C ^ (α / (α - κ)) * ((κ / α) ^ (κ / (α - κ)) - (κ / α) ^ (α / (α - κ)))`, its positivity,
  and its specialization `C ^ 2 / 4` at `κ = 1, α = 2`.
* `Papers.arxiv_2411_17084.integrable_and_integral_rpow_stateCoord_le_subgeomRateInv` and
  `Papers.arxiv_2411_17084.adaptiveMarginal_tail_le`: inductive Lyapunov moment growth along
  arbitrary adaptive trajectories and the resulting Markov tail bound.
* `Papers.arxiv_2411_17084.exists_tail_lb_of_ge_threshold`,
  `Papers.arxiv_2411_17084.probTVDist_adaptiveMarginal_ge`,
  `Papers.arxiv_2411_17084.theorem_lb_with_target_tails`,
  `Papers.arxiv_2411_17084.example_polynomial_tv_lb`, and
  `Papers.arxiv_2411_17084.example_subgeometric_tv_lb`: general total variation lower bound
  under target tail decay and polynomial / log-subgeometric specializations.
* `Papers.arxiv_2411_17084.theorem_weak_lb_of_infDist_decay`,
  `Papers.arxiv_2411_17084.theorem_weak_lb_with_target_tails`, and
  `Papers.arxiv_2411_17084.boundedWassersteinDist_sInf_ge_of_target_tails`: Strassen-based
  coupling-tail and bounded-Wasserstein lower bounds for log-Lipschitz (or locally slowly
  varying) Lyapunov functions.
* `Papers.arxiv_2411_17084.theorem_tv_lb` and `Papers.arxiv_2411_17084.theorem_weak_lb`:
  subsequence total variation and bounded-Wasserstein lower bounds when `W` is not `π`-integrable.

## Source correspondence

* `subgeometric_adaptive_mcmc.tex`, Section 3:
  * `\label{theorem:lb_with_target_tails}`, `\eqref{eq:M}` (lines 197–280):
    `lowerBoundConst`, `integrable_and_integral_rpow_stateCoord_le_subgeomRateInv`,
    `theorem_lb_with_target_tails`.
  * Polynomial and subgeometric examples (lines 286–318): `example_polynomial_tv_lb`,
    `example_subgeometric_tv_lb`.
  * `\label{theorem:weak_lb_with_target_tails}` and local-decay extension (lines 322–382):
    `theorem_weak_lb_of_infDist_decay`, `theorem_weak_lb_with_target_tails`,
    `boundedWassersteinDist_sInf_ge_of_target_tails`.
  * `\label{theorem:weak_lb}` and TV analogue (lines 445–502): `theorem_tv_lb`, `theorem_weak_lb`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_17084

/-! ### 1. Explicit Lower-Bound Constant -/

section LowerBoundConst

/-- Explicit lower-bound prefactor
$M = C^{\alpha / (\alpha - \kappa)} [(\kappa / \alpha)^{\kappa / (\alpha - \kappa)} -
(\kappa / \alpha)^{\alpha / (\alpha - \kappa)}]$. -/
def lowerBoundConst (C κ α : ℝ) : ℝ :=
  C ^ (α / (α - κ)) * ((κ / α) ^ (κ / (α - κ)) - (κ / α) ^ (α / (α - κ)))

/-- Unfolding formula for `lowerBoundConst`. -/
theorem lowerBoundConst_def (C κ α : ℝ) :
    lowerBoundConst C κ α =
      C ^ (α / (α - κ)) * ((κ / α) ^ (κ / (α - κ)) - (κ / α) ^ (α / (α - κ))) :=
  rfl

/-- Positivity of `lowerBoundConst C κ α` for `0 < C`, `0 < κ`, and `κ < α`. -/
theorem lowerBoundConst_pos {C κ α : ℝ} (hC : 0 < C) (hκ : 0 < κ) (hκα : κ < α) :
    0 < lowerBoundConst C κ α := by
  have hα : 0 < α := lt_trans hκ hκα
  have hdiff : 0 < α - κ := sub_pos.mpr hκα
  have hratio_pos : 0 < κ / α := div_pos hκ hα
  have hratio_lt : κ / α < 1 := (div_lt_one hα).mpr hκα
  have hexp_lt : κ / (α - κ) < α / (α - κ) := div_lt_div_of_pos_right hκα hdiff
  have hrpow_lt : (κ / α) ^ (α / (α - κ)) < (κ / α) ^ (κ / (α - κ)) :=
    Real.rpow_lt_rpow_of_exponent_gt hratio_pos hratio_lt hexp_lt
  exact mul_pos (Real.rpow_pos_of_pos hC _) (sub_pos.mpr hrpow_lt)

/-- Specialization of `lowerBoundConst` at `κ = 1` and `α = 2`. -/
@[simp]
theorem lowerBoundConst_one_two (C : ℝ) :
    lowerBoundConst C 1 2 = C ^ 2 / 4 := by
  rw [lowerBoundConst_def]
  have h1 : (2 : ℝ) / (2 - 1) = (2 : ℕ) := by norm_num
  have h2 : (1 : ℝ) / (2 - 1) = 1 := by norm_num
  rw [h1, h2, Real.rpow_natCast, Real.rpow_one]
  norm_num
  ring

private lemma rpow_tail_opt_eq {C κ α H : ℝ}
    (hC : 0 < C) (hκ : 0 < κ) (hκα : κ < α) (hH : 0 < H) :
    let r : ℝ := (α * H / (κ * C)) ^ (1 / (α - κ))
    C * r ^ (-κ) - H / r ^ α = lowerBoundConst C κ α / H ^ (κ / (α - κ)) := by
  intro r
  have hα : 0 < α := lt_trans hκ hκα
  have hdiff : 0 < α - κ := sub_pos.mpr hκα
  let q : ℝ := α * H / (κ * C)
  have hq_pos : 0 < q := by positivity
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hq_pos _
  have hr_diff : r ^ (α - κ) = q := by
    change (q ^ (1 / (α - κ))) ^ (α - κ) = q
    rw [← Real.rpow_mul hq_pos.le, one_div_mul_cancel hdiff.ne', Real.rpow_one]
  have hr_alpha : r ^ α = q * r ^ κ := by
    rw [← hr_diff, ← Real.rpow_add hr_pos, sub_add_cancel]
  have hr_neg_k : r ^ (-κ) = (r ^ κ)⁻¹ := Real.rpow_neg hr_pos.le κ
  have hfactor : C * r ^ (-κ) - H / r ^ α = C * (r ^ κ)⁻¹ * (1 - κ / α) := by
    rw [hr_neg_k, hr_alpha]
    dsimp [q]
    field_simp [hC.ne', hκ.ne', hα.ne', hH.ne', (Real.rpow_pos_of_pos hr_pos κ).ne']
  have hr_k : r ^ κ = q ^ (κ / (α - κ)) := by
    change (q ^ (1 / (α - κ))) ^ κ = q ^ (κ / (α - κ))
    rw [← Real.rpow_mul hq_pos.le, one_div_mul_eq_div]
  have hr_k_inv :
      (r ^ κ)⁻¹ = (κ / α) ^ (κ / (α - κ)) * C ^ (κ / (α - κ)) * H ^ (-(κ / (α - κ))) := by
    rw [hr_k, ← Real.rpow_neg hq_pos.le]
    have hq_inv : q⁻¹ = (κ / α) * C * H⁻¹ := by
      change (α * H / (κ * C))⁻¹ = _
      field_simp [hC.ne', hκ.ne', hα.ne', hH.ne']
    have hmul_eq : q ^ (-(κ / (α - κ))) = (q⁻¹) ^ (κ / (α - κ)) := by
      rw [Real.inv_rpow hq_pos.le, Real.rpow_neg hq_pos.le]
    rw [hmul_eq, hq_inv,
      Real.mul_rpow (mul_nonneg (div_pos hκ hα).le hC.le) (inv_nonneg.mpr hH.le),
      Real.mul_rpow (div_pos hκ hα).le hC.le, Real.inv_rpow hH.le,
      Real.rpow_neg hH.le]
  have hC_pow : C * C ^ (κ / (α - κ)) = C ^ (α / (α - κ)) := by
    nth_rw 1 [← Real.rpow_one C]
    rw [← Real.rpow_add hC]
    congr 1
    field_simp [hdiff.ne']
    ring
  have hkap_pow : (κ / α) ^ (κ / (α - κ)) * (1 - κ / α) =
      (κ / α) ^ (κ / (α - κ)) - (κ / α) ^ (α / (α - κ)) := by
    have h1 : (κ / α) ^ (κ / (α - κ)) * (κ / α) = (κ / α) ^ (α / (α - κ)) := by
      nth_rw 2 [← Real.rpow_one (κ / α)]
      rw [← Real.rpow_add (div_pos hκ hα)]
      congr 1
      field_simp [hdiff.ne']
      ring
    linarith [mul_sub ((κ / α) ^ (κ / (α - κ))) 1 (κ / α)]
  rw [hfactor, hr_k_inv]
  calc C * ((κ / α) ^ (κ / (α - κ)) * C ^ (κ / (α - κ)) * H ^ (-(κ / (α - κ)))) * (1 - κ / α)
      = (C * C ^ (κ / (α - κ))) * ((κ / α) ^ (κ / (α - κ)) * (1 - κ / α)) *
          H ^ (-(κ / (α - κ))) := by ring
    _ = C ^ (α / (α - κ)) * ((κ / α) ^ (κ / (α - κ)) - (κ / α) ^ (α / (α - κ))) *
          (H ^ (κ / (α - κ)))⁻¹ := by
        rw [hC_pow, hkap_pow, Real.rpow_neg hH.le]
    _ = lowerBoundConst C κ α / H ^ (κ / (α - κ)) := by
        simp only [lowerBoundConst_def, div_eq_mul_inv]

end LowerBoundConst

/-! ### 2. Iterated Lyapunov Growth Bound Along Adaptive Trajectories -/

section IteratedLyapunov

/-- **Iterated Lyapunov moment bound along adaptive trajectories**: under a simultaneous concave
growth condition `∫ y, W y ^ α ∂P (γ, x) - W x ^ α ≤ φ (W x ^ α)`, at every time `t` the
moment `W (X_t) ^ α` is integrable under `adaptiveLaw P Q γ₀ x₀` and its expectation is at most
`subgeomRateInv (W x₀ ^ α) φ t`. -/
theorem integrable_and_integral_rpow_stateCoord_le_subgeomRateInv
    {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P]
    {W : X → ℝ} (hW_meas : Measurable W) (hW_ge : ∀ x, 1 ≤ W x)
    {α : ℝ} (hα : 0 < α)
    {φ : ℝ → ℝ} (hφ_conc : ConcaveOn ℝ (Ioi 0) φ) (hφ_pos : ∀ w > 0, 0 < φ w)
    (hdrift : ∀ (γ : Y) (x : X),
      Integrable (fun y ↦ W y ^ α) (P (γ, x)) ∧
        ∫ y, W y ^ α ∂P (γ, x) - W x ^ α ≤ φ (W x ^ α))
    (Q : AdaptationPlan Y X) (γ₀ : Y) (x₀ : X) (t : ℕ) :
    Integrable (fun ω ↦ W (stateCoord t ω) ^ α) (adaptiveLaw P Q γ₀ x₀) ∧
      ∫ ω, W (stateCoord t ω) ^ α ∂adaptiveLaw P Q γ₀ x₀ ≤
        subgeomRateInv (W x₀ ^ α) φ t := by
  let μ : Measure (ℕ → Y × X) := adaptiveLaw P Q γ₀ x₀
  let V : X → ℝ := fun x ↦ W x ^ α
  let w₀ : ℝ := V x₀
  have hV_meas : Measurable V := hW_meas.pow_const α
  have hV_ge : ∀ x, 1 ≤ V x := fun x ↦ Real.one_le_rpow (hW_ge x) hα.le
  have hV_pos : ∀ x, 0 < V x := fun x ↦ lt_of_lt_of_le zero_lt_one (hV_ge x)
  have hV_nonneg : ∀ x, 0 ≤ V x := fun x ↦ (hV_pos x).le
  have hw₀_pos : 0 < w₀ := hV_pos x₀
  have hφ_cont : ContinuousOn φ (Ioi 0) := continuousOn_of_concaveOn_Ioi hφ_conc
  have hφ_sub_conc : ConcaveOn ℝ (Ici 1) φ :=
    hφ_conc.subset (fun _ hv ↦ lt_of_lt_of_le zero_lt_one hv) (convex_Ici 1)
  have hφ_sub_cont : ContinuousOn φ (Ici 1) :=
    hφ_cont.mono fun _ hv ↦ lt_of_lt_of_le zero_lt_one hv
  have hφV_meas : Measurable (fun x ↦ φ (V x)) := by
    have hrest : Continuous ((Ioi (0 : ℝ)).domRestrict φ) :=
      continuousOn_iff_continuous_domRestrict.mp hφ_cont
    exact hrest.measurable.comp (hV_meas.codRestrict hV_pos)
  obtain ⟨m, _, hm_bound⟩ := exists_linear_upper_bound_of_concaveOn_pos one_pos hφ_conc hφ_pos
  have hφ_mono : MonotoneOn φ (Ioi 0) := monotoneOn_of_concaveOn_pos hφ_conc hφ_pos
  induction t with
  | zero =>
    have hmap : μ.map (stateCoord 0) = Measure.dirac x₀ := by
      rw [← adaptiveMarginal_def, adaptiveMarginal_zero]
    have hint0 : Integrable (fun ω ↦ V (stateCoord 0 ω)) μ := by
      change Integrable (V ∘ stateCoord 0) μ
      rw [← integrable_map_measure hV_meas.aestronglyMeasurable
        (measurable_stateCoord 0).aemeasurable, hmap]
      refine ⟨hV_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_dirac' _ hV_meas.eNorm]
      exact eNorm_lt_top
    refine ⟨hint0, ?_⟩
    have hint_eq : ∫ ω, V (stateCoord 0 ω) ∂μ = V x₀ := by
      rw [← integral_map (measurable_stateCoord 0).aemeasurable hV_meas.aestronglyMeasurable,
        hmap, integral_dirac' _ x₀ hV_meas.stronglyMeasurable]
    rw [hint_eq, Nat.cast_zero, subgeomRateInv_zero]
  | succ t ih =>
    obtain ⟨hInt_t, hLe_t⟩ := ih
    have hφV_int : Integrable (fun ω ↦ φ (V (stateCoord t ω))) μ := by
      refine Integrable.mono (hInt_t.const_mul m)
        (hφV_meas.comp (measurable_stateCoord t)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      have hpos_val : 0 < φ (V (stateCoord t ω)) := hφ_pos _ (hV_pos (stateCoord t ω))
      have hle_m : φ (V (stateCoord t ω)) ≤ m * V (stateCoord t ω) :=
        hm_bound _ (hV_ge (stateCoord t ω))
      have hnonneg_m : 0 ≤ m * V (stateCoord t ω) :=
        (hpos_val.le).trans hle_m
      rw [Real.norm_of_nonneg hpos_val.le, Real.norm_of_nonneg hnonneg_m]
      exact hle_m
    let g : X → ℝ := fun x ↦ V x + φ (V x)
    have hg_int : Integrable (fun ω ↦ g (stateCoord t ω)) μ := hInt_t.add hφV_int
    have hstep : ∀ (γ : Y) (x : X), Integrable V (P (γ, x)) ∧ ∫ y, V y ∂P (γ, x) ≤ g x :=
      fun γ x ↦ ⟨(hdrift γ x).1, by linarith [(hdrift γ x).2]⟩
    obtain ⟨hInt_succ, hLe_succ⟩ := integrable_and_integral_stateCoord_succ_le
      P Q γ₀ x₀ t hV_meas hV_nonneg hg_int hstep
    refine ⟨hInt_succ, ?_⟩
    have hjensen : ∫ ω, φ (V (stateCoord t ω)) ∂μ ≤
        φ (∫ ω, V (stateCoord t ω) ∂μ) :=
      hφ_sub_conc.le_map_integral hφ_sub_cont isClosed_Ici
        (ae_of_all _ fun ω ↦ hV_ge (stateCoord t ω)) hInt_t hφV_int
    have hEV_ge_one : 1 ≤ ∫ ω, V (stateCoord t ω) ∂μ := by
      have h1 := integral_mono (integrable_const (1 : ℝ)) hInt_t
        fun ω ↦ hV_ge (stateCoord t ω)
      simpa using h1
    have hEV_pos : 0 < ∫ ω, V (stateCoord t ω) ∂μ := lt_of_lt_of_le zero_lt_one hEV_ge_one
    have hinv_pos : 0 < subgeomRateInv w₀ φ (t : ℝ) :=
      subgeomRateInv_pos hw₀_pos hφ_conc hφ_pos (t : ℝ)
    have hφ_le : φ (∫ ω, V (stateCoord t ω) ∂μ) ≤ φ (subgeomRateInv w₀ φ (t : ℝ)) :=
      hφ_mono hEV_pos hinv_pos hLe_t
    have hadd_eq : ∫ ω, g (stateCoord t ω) ∂μ =
        ∫ ω, V (stateCoord t ω) ∂μ + ∫ ω, φ (V (stateCoord t ω)) ∂μ :=
      integral_add hInt_t hφV_int
    have hrate_step := subgeomRateInv_add_apply_le hw₀_pos hφ_conc hφ_pos (Nat.cast_nonneg t)
    rw [Nat.cast_succ]
    linarith

/-- **Markov tail upper bound for adaptive marginals**: under the hypotheses of
`integrable_and_integral_rpow_stateCoord_le_subgeomRateInv`, for every `r > 0`,
`(adaptiveMarginal P Q γ₀ x₀ t).real {x | r ≤ W x} ≤ subgeomRateInv (W x₀ ^ α) φ t / r ^ α`. -/
theorem adaptiveMarginal_tail_le
    {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P]
    {W : X → ℝ} (hW_meas : Measurable W) (hW_ge : ∀ x, 1 ≤ W x)
    {α : ℝ} (hα : 0 < α)
    {φ : ℝ → ℝ} (hφ_conc : ConcaveOn ℝ (Ioi 0) φ) (hφ_pos : ∀ w > 0, 0 < φ w)
    (hdrift : ∀ (γ : Y) (x : X),
      Integrable (fun y ↦ W y ^ α) (P (γ, x)) ∧
        ∫ y, W y ^ α ∂P (γ, x) - W x ^ α ≤ φ (W x ^ α))
    (Q : AdaptationPlan Y X) (γ₀ : Y) (x₀ : X) (t : ℕ) {r : ℝ} (hr : 0 < r) :
    (adaptiveMarginal P Q γ₀ x₀ t).real {x | r ≤ W x} ≤
      subgeomRateInv (W x₀ ^ α) φ t / r ^ α := by
  obtain ⟨hInt, hLe⟩ := integrable_and_integral_rpow_stateCoord_le_subgeomRateInv
    P hW_meas hW_ge hα hφ_conc hφ_pos hdrift Q γ₀ x₀ t
  let S : Set X := {x | r ≤ W x}
  let E : Set (ℕ → Y × X) := stateCoord t ⁻¹' S
  have hS_meas : MeasurableSet S := hW_meas measurableSet_Ici
  have hE_meas : MeasurableSet E := (measurable_stateCoord t) hS_meas
  have hmap_real : (adaptiveMarginal P Q γ₀ x₀ t).real S = (adaptiveLaw P Q γ₀ x₀).real E := by
    rw [adaptiveMarginal_def, map_measureReal_apply (measurable_stateCoord t) hS_meas]
  have hrα_pos : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  have hint_ind : Integrable (E.indicator (fun _ ↦ r ^ α)) (adaptiveLaw P Q γ₀ x₀) :=
    (integrable_const (r ^ α)).indicator hE_meas
  have hmarkov : r ^ α * (adaptiveLaw P Q γ₀ x₀).real E ≤
      ∫ ω, W (stateCoord t ω) ^ α ∂adaptiveLaw P Q γ₀ x₀ := by
    calc r ^ α * (adaptiveLaw P Q γ₀ x₀).real E
        = ∫ ω, E.indicator (fun _ ↦ r ^ α) ω ∂adaptiveLaw P Q γ₀ x₀ := by
          rw [integral_indicator_const (r ^ α) hE_meas, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, W (stateCoord t ω) ^ α ∂adaptiveLaw P Q γ₀ x₀ := by
          refine integral_mono hint_ind hInt fun ω ↦ ?_
          by_cases hω : ω ∈ E
          · rw [indicator_of_mem hω]
            exact Real.rpow_le_rpow hr.le hω hα.le
          · rw [indicator_of_notMem hω]
            exact Real.rpow_nonneg (le_trans zero_le_one (hW_ge (stateCoord t ω))) α
  rw [hmap_real]
  exact (le_div_iff₀' hrα_pos).mpr (hmarkov.trans hLe)

end IteratedLyapunov

/-! ### 3. General Total Variation Lower Bound and Explicit Examples -/

section TotalVariationLowerBounds

/-- Extending an asymptotic tail lower bound valid for `r ≥ r₀` (with `r₀ ≥ 1`) down to all
`r ≥ 1` with a normalized constant `C ∈ (0, 1]`. -/
theorem exists_tail_lb_of_ge_threshold
    {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]
    {W : X → ℝ} {r₀ C₀ κ : ℝ} (hr₀ : 1 ≤ r₀) (hC₀ : 0 < C₀) (hκ : 0 < κ)
    (htail : ∀ r ≥ r₀, C₀ * r ^ (-κ) ≤ π.real {x | r ≤ W x}) :
    ∃ C ∈ Ioc (0 : ℝ) 1, ∀ r ≥ 1, C * r ^ (-κ) ≤ π.real {x | r ≤ W x} := by
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le zero_lt_one hr₀
  let C : ℝ := min 1 (C₀ * r₀ ^ (-κ))
  have hC_pos : 0 < C := lt_min zero_lt_one (mul_pos hC₀ (Real.rpow_pos_of_pos hr₀_pos _))
  have hC_le_one : C ≤ 1 := min_le_left _ _
  refine ⟨C, ⟨hC_pos, hC_le_one⟩, fun r hr ↦ ?_⟩
  rcases le_or_gt r₀ r with hge | hlt
  · have hr₀_neg_le_one : r₀ ^ (-κ) ≤ 1 := by
      rw [Real.rpow_neg hr₀_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hr₀ hκ.le)
    have hC_le_C₀ : C ≤ C₀ := (min_le_right 1 _).trans <| by
      simpa using mul_le_mul_of_nonneg_left hr₀_neg_le_one hC₀.le
    exact (mul_le_mul_of_nonneg_right hC_le_C₀ (Real.rpow_nonneg (by linarith) _)).trans
      (htail r hge)
  · have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
    have hr_neg_le_one : r ^ (-κ) ≤ 1 := by
      rw [Real.rpow_neg hr_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hr hκ.le)
    calc C * r ^ (-κ)
        ≤ C * 1 := mul_le_mul_of_nonneg_left hr_neg_le_one hC_pos.le
      _ = C := mul_one C
      _ ≤ C₀ * r₀ ^ (-κ) := min_le_right _ _
      _ ≤ π.real {x | r₀ ≤ W x} := htail r₀ le_rfl
      _ ≤ π.real {x | r ≤ W x} := measureReal_mono fun x hx ↦ hlt.le.trans hx

/-- Fixed-plan total variation lower bound under target tail decay and simultaneous subgeometric
moment growth. -/
theorem probTVDist_adaptiveMarginal_ge
    {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P]
    (π : Measure X) [IsProbabilityMeasure π]
    {W : X → ℝ} (hW_meas : Measurable W) (hW_ge : ∀ x, 1 ≤ W x)
    {C κ α : ℝ} (hC : C ∈ Ioc (0 : ℝ) 1) (hκ : 0 < κ) (hκα : κ < α)
    (htail : ∀ r ≥ 1, C * r ^ (-κ) ≤ π.real {x | r ≤ W x})
    {φ : ℝ → ℝ} (hφ_conc : ConcaveOn ℝ (Ioi 0) φ) (hφ_pos : ∀ w > 0, 0 < φ w)
    (hdrift : ∀ (γ : Y) (x : X),
      Integrable (fun y ↦ W y ^ α) (P (γ, x)) ∧
        ∫ y, W y ^ α ∂P (γ, x) - W x ^ α ≤ φ (W x ^ α))
    (Q : AdaptationPlan Y X) (γ₀ : Y) (x₀ : X) (t : ℕ) :
    lowerBoundConst C κ α / (subgeomRateInv (W x₀ ^ α) φ t) ^ (κ / (α - κ)) ≤
      probTVDist (adaptiveMarginal P Q γ₀ x₀ t) π := by
  have hα : 0 < α := lt_trans hκ hκα
  have hdiff : 0 < α - κ := sub_pos.mpr hκα
  let H : ℝ := subgeomRateInv (W x₀ ^ α) φ t
  have hw₀_ge : 1 ≤ W x₀ ^ α := Real.one_le_rpow (hW_ge x₀) hα.le
  have hw₀_pos : 0 < W x₀ ^ α := lt_of_lt_of_le zero_lt_one hw₀_ge
  have hH_ge : 1 ≤ H := hw₀_ge.trans (le_subgeomRateInv hw₀_pos hφ_conc hφ_pos (t : ℝ))
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hH_ge
  let r : ℝ := (α * H / (κ * C)) ^ (1 / (α - κ))
  have harg_ge : 1 ≤ α * H / (κ * C) := by
    rw [one_le_div (mul_pos hκ hC.1)]
    have hkC : κ * C ≤ κ * 1 := mul_le_mul_of_nonneg_left hC.2 hκ.le
    have hk_lt : κ ≤ α * H := hκα.le.trans (le_mul_of_one_le_right hα.le hH_ge)
    linarith
  have hr_ge : 1 ≤ r := Real.one_le_rpow harg_ge (by positivity)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge
  have hS_meas : MeasurableSet {x | r ≤ W x} := hW_meas measurableSet_Ici
  have htv_sub : π.real {x | r ≤ W x} - (adaptiveMarginal P Q γ₀ x₀ t).real {x | r ≤ W x} ≤
      probTVDist (adaptiveMarginal P Q γ₀ x₀ t) π := by
    have habs := abs_measureReal_sub_le_probTVDist (adaptiveMarginal P Q γ₀ x₀ t) π hS_meas
    exact le_trans (by linarith [neg_le_abs ((adaptiveMarginal P Q γ₀ x₀ t).real {x | r ≤ W x} -
      π.real {x | r ≤ W x})]) habs
  have hpi := htail r hr_ge
  have hmarg := adaptiveMarginal_tail_le P hW_meas hW_ge hα hφ_conc hφ_pos hdrift Q γ₀ x₀ t hr_pos
  have hopt := rpow_tail_opt_eq hC.1 hκ hκα hH_pos
  dsimp only at hopt
  linarith

/-- **General subgeometric total variation lower bound**: under target tail decay
`π.real {x | r ≤ W x} ≥ C * r ^ (-κ)` for all `r ≥ 1` and simultaneous growth
`∫ y, W y ^ α ∂P (γ, x) - W x ^ α ≤ φ (W x ^ α)`, every adaptation plan has time-`t` TV error at
least `lowerBoundConst C κ α / (subgeomRateInv (W x₀ ^ α) φ t) ^ (κ / (α - κ))`. -/
theorem theorem_lb_with_target_tails
    {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P]
    (π : Measure X) [IsProbabilityMeasure π]
    {W : X → ℝ} (hW_meas : Measurable W) (hW_ge : ∀ x, 1 ≤ W x)
    {C κ α : ℝ} (hC : C ∈ Ioc (0 : ℝ) 1) (hκ : 0 < κ) (hκα : κ < α)
    (htail : ∀ r ≥ 1, C * r ^ (-κ) ≤ π.real {x | r ≤ W x})
    {φ : ℝ → ℝ} (hφ_conc : ConcaveOn ℝ (Ioi 0) φ) (hφ_pos : ∀ w > 0, 0 < φ w)
    (hdrift : ∀ (γ : Y) (x : X),
      Integrable (fun y ↦ W y ^ α) (P (γ, x)) ∧
        ∫ y, W y ^ α ∂P (γ, x) - W x ^ α ≤ φ (W x ^ α))
    (γ₀ : Y) (x₀ : X) (t : ℕ) :
    lowerBoundConst C κ α / (subgeomRateInv (W x₀ ^ α) φ t) ^ (κ / (α - κ)) ≤
      sInf ((fun Q : AdaptationPlan Y X ↦
        probTVDist (adaptiveMarginal P Q γ₀ x₀ t) π) '' univ) := by
  refine le_csInf ⟨_, ⟨constAdaptationPlan γ₀, mem_univ _, rfl⟩⟩ ?_
  rintro _ ⟨Q, -, rfl⟩
  exact probTVDist_adaptiveMarginal_ge P π hW_meas hW_ge hC hκ hκα htail
    hφ_conc hφ_pos hdrift Q γ₀ x₀ t

/-- **Polynomial total variation lower bound**: under `π.real {x | r ≤ W x} ≥ C * r⁻¹` (`r ≥ 1`)
and simultaneous polynomial growth `∫ y, W y ^ 2 ∂P (γ, x) - W x ^ 2 ≤ c * (W x ^ 2) ^ β`
(`c > 0`, `β ∈ (0, 1)`), the infimal TV distance over all adaptation plans satisfies a
polynomial rate lower bound with constant `C ^ 2 / 4`. -/
theorem example_polynomial_tv_lb
    {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P]
    (π : Measure X) [IsProbabilityMeasure π]
    {W : X → ℝ} (hW_meas : Measurable W) (hW_ge : ∀ x, 1 ≤ W x)
    {C : ℝ} (hC : 0 < C)
    (htail : ∀ r ≥ 1, C * r ^ (-1 : ℝ) ≤ π.real {x | r ≤ W x})
    {c β : ℝ} (hc : 0 < c) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hdrift : ∀ (γ : Y) (x : X),
      Integrable (fun y ↦ W y ^ 2) (P (γ, x)) ∧
        ∫ y, W y ^ 2 ∂P (γ, x) - W x ^ 2 ≤ c * (W x ^ 2) ^ β)
    (γ₀ : Y) (x₀ : X) (t : ℕ) :
    C ^ 2 / (4 * ((1 - β) * c * t + W x₀ ^ (2 * (1 - β))) ^ (1 / (1 - β))) ≤
      sInf ((fun Q : AdaptationPlan Y X ↦
        probTVDist (adaptiveMarginal P Q γ₀ x₀ t) π) '' univ) := by
  have hC_le_one : C ≤ 1 := by
    have h1 := htail 1 le_rfl
    rw [Real.one_rpow, mul_one] at h1
    exact h1.trans ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  have hdrift' : ∀ (γ : Y) (x : X),
      Integrable (fun y ↦ W y ^ (2 : ℝ)) (P (γ, x)) ∧
        ∫ y, W y ^ (2 : ℝ) ∂P (γ, x) - W x ^ (2 : ℝ) ≤ c * (W x ^ (2 : ℝ)) ^ β := by
    simpa [Real.rpow_two] using hdrift
  have hconc : ConcaveOn ℝ (Ioi 0) (fun w : ℝ ↦ c * w ^ β) := concaveOn_Ioi_const_mul_rpow hc hβ
  have hpos : ∀ w > 0, 0 < c * w ^ β := fun w hw ↦ mul_pos hc (Real.rpow_pos_of_pos hw β)
  have hlb := theorem_lb_with_target_tails P π hW_meas hW_ge ⟨hC, hC_le_one⟩ one_pos
    (one_lt_two : (1 : ℝ) < 2) htail hconc hpos hdrift' γ₀ x₀ t
  have hw₀_pos : 0 < W x₀ ^ (2 : ℝ) :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hW_ge x₀)) 2
  have hinv : subgeomRateInv (W x₀ ^ (2 : ℝ)) (fun w : ℝ ↦ c * w ^ β) t =
      ((1 - β) * c * t + W x₀ ^ (2 * (1 - β))) ^ (1 / (1 - β)) := by
    rw [subgeomRateInv_const_mul_rpow hw₀_pos hc hβ (Nat.cast_nonneg t),
      ← Real.rpow_mul (le_trans zero_le_one (hW_ge x₀))]
  have hexp : (1 : ℝ) / (2 - 1) = 1 := by norm_num
  rw [lowerBoundConst_one_two, hexp, Real.rpow_one, hinv, div_div] at hlb
  exact hlb

/-- **Log-subgeometric total variation lower bound**: under `π.real {x | r ≤ W x} ≥ C * r⁻¹`
(`r ≥ 1`) and simultaneous log-subgeometric growth with `φ(w) = c (w + K_β) / log(w + K_β)^β`
(`K_β = exp (β + 1)`, `c > 0`, `β ∈ (0, 1)`), the infimal TV distance over all adaptation plans
satisfies a stretched-exponential rate lower bound. -/
theorem example_subgeometric_tv_lb
    {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P]
    (π : Measure X) [IsProbabilityMeasure π]
    {W : X → ℝ} (hW_meas : Measurable W) (hW_ge : ∀ x, 1 ≤ W x)
    {C : ℝ} (hC : 0 < C)
    (htail : ∀ r ≥ 1, C * r ^ (-1 : ℝ) ≤ π.real {x | r ≤ W x})
    {c β : ℝ} (hc : 0 < c) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hdrift : ∀ (γ : Y) (x : X),
      Integrable (fun y ↦ W y ^ 2) (P (γ, x)) ∧
        ∫ y, W y ^ 2 ∂P (γ, x) - W x ^ 2 ≤
          c * (W x ^ 2 + Real.exp (β + 1)) / (Real.log (W x ^ 2 + Real.exp (β + 1))) ^ β)
    (γ₀ : Y) (x₀ : X) (t : ℕ) :
    (C ^ 2 / (4 * (W x₀ ^ 2 + Real.exp (β + 1)))) *
        Real.exp (-(((1 + β) * c * t) ^ (1 / (1 + β)))) ≤
      sInf ((fun Q : AdaptationPlan Y X ↦
        probTVDist (adaptiveMarginal P Q γ₀ x₀ t) π) '' univ) := by
  have hC_le_one : C ≤ 1 := by
    have h1 := htail 1 le_rfl
    rw [Real.one_rpow, mul_one] at h1
    exact h1.trans ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  let K : ℝ := Real.exp (β + 1)
  let φ : ℝ → ℝ := logSubgeomPhi c K β
  have hdrift' : ∀ (γ : Y) (x : X),
      Integrable (fun y ↦ W y ^ (2 : ℝ)) (P (γ, x)) ∧
        ∫ y, W y ^ (2 : ℝ) ∂P (γ, x) - W x ^ (2 : ℝ) ≤ φ (W x ^ (2 : ℝ)) := by
    simpa [φ, K, logSubgeomPhi_def, Real.rpow_two] using hdrift
  have hconc : ConcaveOn ℝ (Ioi 0) φ := concaveOn_Ioi_logSubgeomPhi hc hβ.1 le_rfl
  have hpos : ∀ w > 0, 0 < φ w := fun _ hw ↦ logSubgeomPhi_pos hc hβ.1 le_rfl hw.le
  have hlb := theorem_lb_with_target_tails P π hW_meas hW_ge ⟨hC, hC_le_one⟩ one_pos
    (one_lt_two : (1 : ℝ) < 2) htail hconc hpos hdrift' γ₀ x₀ t
  have hw₀_pos : 0 < W x₀ ^ (2 : ℝ) :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hW_ge x₀)) 2
  have hinv_le :=
    subgeomRateInv_logSubgeomPhi_le hw₀_pos hc hβ.1 (le_rfl : K ≤ K) (Nat.cast_nonneg t)
  have hinv_pos : 0 < subgeomRateInv (W x₀ ^ (2 : ℝ)) φ t :=
    subgeomRateInv_pos hw₀_pos hconc hpos (t : ℝ)
  have hden_pos : 0 < W x₀ ^ 2 + K := add_pos (pow_pos (lt_of_lt_of_le zero_lt_one (hW_ge x₀)) 2)
    (Real.exp_pos _)
  have hexp : (1 : ℝ) / (2 - 1) = 1 := by norm_num
  rw [lowerBoundConst_one_two, hexp, Real.rpow_one] at hlb
  simp_rw [Real.rpow_two] at hlb hinv_le hinv_pos
  have hdiv_le : (C ^ 2 / 4) / ((W x₀ ^ 2 + K) * Real.exp (((1 + β) * c * t) ^ (1 / (1 + β)))) ≤
      (C ^ 2 / 4) / subgeomRateInv (W x₀ ^ 2) φ t :=
    div_le_div_of_nonneg_left (by positivity) hinv_pos hinv_le
  have hrewrite : (C ^ 2 / (4 * (W x₀ ^ 2 + K))) *
        Real.exp (-(((1 + β) * c * t) ^ (1 / (1 + β)))) =
      (C ^ 2 / 4) / ((W x₀ ^ 2 + K) * Real.exp (((1 + β) * c * t) ^ (1 / (1 + β)))) := by
    rw [Real.exp_neg]
    field_simp [hden_pos.ne', (Real.exp_pos _).ne']
  rw [hrewrite]
  exact hdiv_le.trans hlb

end TotalVariationLowerBounds

/-! ### 4. Weak-Convergence Coupling and Bounded-Wasserstein Lower Bounds -/

section WeakLowerBounds

private lemma infDist_le_implies_mul_le_of_lipschitz_log
    {X : Type*} [PseudoMetricSpace X] {W : X → ℝ} (hW_ge : ∀ x, 1 ≤ W x)
    {L : ℝ≥0} (hW_lip : LipschitzWith L (fun x ↦ Real.log (W x)))
    {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) :
    let δ : ℝ := min (1 / 2) (-Real.log (1 - η) / (2 * ((L : ℝ) + 1)))
    δ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ r : ℝ, 1 ≤ r → {z : X | r ≤ W z}.Nonempty → ∀ x : X,
        Metric.infDist x {z : X | r ≤ W z} ≤ δ → (1 - η) * r ≤ W x := by
  intro δ
  have h1mη_pos : 0 < 1 - η := sub_pos.mpr hη.2
  have h1mη_lt : 1 - η < 1 := sub_lt_self 1 hη.1
  have hneg_log_pos : 0 < -Real.log (1 - η) := neg_pos.mpr (Real.log_neg h1mη_pos h1mη_lt)
  have hL_pos : 0 < (L : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨⟨hδ_pos, hδ_lt_one⟩, fun r hr hne x hinf ↦ ?_⟩
  have hlt_2δ : Metric.infDist x {z : X | r ≤ W z} < 2 * δ :=
    lt_of_le_of_lt hinf (by linarith)
  obtain ⟨z, hz_mem, hz_dist⟩ := (Metric.infDist_lt_iff hne).mp hlt_2δ
  have hW_pos : ∀ y : X, 0 < W y := fun y ↦ lt_of_lt_of_le zero_lt_one (hW_ge y)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hlog_r_le : Real.log r ≤ Real.log (W z) := Real.log_le_log hr_pos hz_mem
  have hlog_lip := hW_lip.le_add_mul z x
  have hL_mul : (L : ℝ) * dist z x ≤ -Real.log (1 - η) := by
    rw [dist_comm]
    have h2δ_le : 2 * δ ≤ -Real.log (1 - η) / ((L : ℝ) + 1) := by
      calc 2 * δ
          ≤ 2 * (-Real.log (1 - η) / (2 * ((L : ℝ) + 1))) := by
            gcongr; exact min_le_right _ _
        _ = -Real.log (1 - η) / ((L : ℝ) + 1) := by field_simp [hL_pos.ne']
    have hmul_le : (L : ℝ) * dist x z ≤ (L : ℝ) * (-Real.log (1 - η) / ((L : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (hz_dist.le.trans h2δ_le) L.coe_nonneg
    have hdiv_le : (L : ℝ) / ((L : ℝ) + 1) ≤ 1 :=
      (div_le_one hL_pos).mpr (by linarith)
    calc (L : ℝ) * dist x z
        ≤ (L : ℝ) * (-Real.log (1 - η) / ((L : ℝ) + 1)) := hmul_le
      _ = ((L : ℝ) / ((L : ℝ) + 1)) * (-Real.log (1 - η)) := by ring
      _ ≤ 1 * (-Real.log (1 - η)) :=
          mul_le_mul_of_nonneg_right hdiv_le hneg_log_pos.le
      _ = -Real.log (1 - η) := one_mul _
  have hlog_prod : Real.log ((1 - η) * r) ≤ Real.log (W x) := by
    rw [Real.log_mul h1mη_pos.ne' hr_pos.ne']
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_prod
  rwa [Real.exp_log (mul_pos h1mη_pos hr_pos), Real.exp_log (hW_pos x)] at hexp

private lemma measurable_of_lipschitz_log
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {W : X → ℝ} (hW_ge : ∀ x, 1 ≤ W x)
    {L : ℝ≥0} (hW_lip : LipschitzWith L (fun x ↦ Real.log (W x))) :
    Measurable W := by
  have hcont : Continuous W := by
    have heq : W = fun x ↦ Real.exp (Real.log (W x)) := by
      ext x
      exact (Real.exp_log (lt_of_lt_of_le zero_lt_one (hW_ge x))).symm
    rw [heq]
    exact Real.continuous_exp.comp hW_lip.continuous
  exact hcont.measurable

/-- **Fixed-plan weak coupling tail lower bound under local infimum-distance decay**:
generalizing log-Lipschitz `W` to any measurable `W ≥ 1` satisfying `d(x, {W ≥ r}) ≤ δ ⇒
W(x) ≥ (1 - η) r`. -/
theorem weak_coupling_tail_lb_of_infDist_decay
    {Y X : Type*} [MeasurableSpace Y]
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P]
    (π : Measure X) [IsProbabilityMeasure π]
    {W : X → ℝ} (hW_meas : Measurable W) (hW_ge : ∀ x, 1 ≤ W x)
    (hW_decay : ∀ η ∈ Ioo (0 : ℝ) 1, ∃ δ ∈ Ioo (0 : ℝ) 1,
      ∀ r : ℝ, 1 ≤ r → ∀ x : X, Metric.infDist x {z | r ≤ W z} ≤ δ → (1 - η) * r ≤ W x)
    {C κ α : ℝ} (hC : C ∈ Ioc (0 : ℝ) 1) (hκ : 0 < κ) (hκα : κ < α)
    (htail : ∀ r ≥ 1, C * r ^ (-κ) ≤ π.real {x | r ≤ W x})
    {φ : ℝ → ℝ} (hφ_conc : ConcaveOn ℝ (Ioi 0) φ) (hφ_pos : ∀ w > 0, 0 < φ w)
    (hdrift : ∀ (γ : Y) (x : X),
      Integrable (fun y ↦ W y ^ α) (P (γ, x)) ∧
        ∫ y, W y ^ α ∂P (γ, x) - W x ^ α ≤ φ (W x ^ α))
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ (γ₀ : Y) (x₀ : X) (t : ℕ) (Q : AdaptationPlan Y X),
      (1 - ε) * lowerBoundConst C κ α / (subgeomRateInv (W x₀ ^ α) φ t) ^ (κ / (α - κ)) ≤
        sInf ((fun ξ : Measure (X × X) ↦ ξ.real {p : X × X | δ < dist p.1 p.2}) ''
          {ξ : Measure (X × X) | TauCeti.IsCoupling ξ (adaptiveMarginal P Q γ₀ x₀ t) π}) := by
  have hα : 0 < α := lt_trans hκ hκα
  have hdiff : 0 < α - κ := sub_pos.mpr hκα
  let p : ℝ := α * κ / (α - κ)
  let q : ℝ := (α - κ) / (α * κ)
  have hp_pos : 0 < p := by positivity
  have hq_pos : 0 < q := by positivity
  have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε.2
  have h1mε_lt : 1 - ε < 1 := sub_lt_self 1 hε.1
  let θ : ℝ := (1 - ε) ^ q
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos h1mε_pos q
  have hθ_lt : θ < 1 := Real.rpow_lt_one h1mε_pos.le h1mε_lt hq_pos
  let η : ℝ := 1 - θ
  have hη : η ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hθ_lt, sub_lt_self 1 hθ_pos⟩
  have h1mη_eq : 1 - η = θ := by ring
  have hθ_pow : (1 - η) ^ p = 1 - ε := by
    rw [h1mη_eq]
    change ((1 - ε) ^ q) ^ p = 1 - ε
    rw [← Real.rpow_mul h1mε_pos.le]
    have hqp : q * p = 1 := by
      dsimp [q, p]
      field_simp [hα.ne', hκ.ne', hdiff.ne']
    rw [hqp, Real.rpow_one]
  obtain ⟨δ, hδ, hδ_decay⟩ := hW_decay η hη
  refine ⟨δ, hδ, fun γ₀ x₀ t Q ↦ ?_⟩
  let H : ℝ := subgeomRateInv (W x₀ ^ α) φ t
  have hw₀_ge : 1 ≤ W x₀ ^ α := Real.one_le_rpow (hW_ge x₀) hα.le
  have hw₀_pos : 0 < W x₀ ^ α := lt_of_lt_of_le zero_lt_one hw₀_ge
  have hH_ge : 1 ≤ H := hw₀_ge.trans (le_subgeomRateInv hw₀_pos hφ_conc hφ_pos (t : ℝ))
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hH_ge
  have h1mη_pow_pos : 0 < (1 - η) ^ α := Real.rpow_pos_of_pos (sub_pos.mpr hη.2) α
  have h1mη_pow_le : (1 - η) ^ α ≤ 1 :=
    Real.rpow_le_one (sub_pos.mpr hη.2).le (sub_lt_self 1 hη.1).le hα.le
  let H' : ℝ := H / (1 - η) ^ α
  have hH'_pos : 0 < H' := div_pos hH_pos h1mη_pow_pos
  let r : ℝ := (α * H' / (κ * C)) ^ (1 / (α - κ))
  have harg_ge : 1 ≤ α * H' / (κ * C) := by
    have hH'_ge : 1 ≤ H' := (one_le_div h1mη_pow_pos).mpr (h1mη_pow_le.trans hH_ge)
    rw [one_le_div (mul_pos hκ hC.1)]
    have hkC : κ * C ≤ κ * 1 := mul_le_mul_of_nonneg_left hC.2 hκ.le
    have hk_le : κ ≤ α * H' := hκα.le.trans (le_mul_of_one_le_right hα.le hH'_ge)
    linarith
  have hr_ge : 1 ≤ r := Real.one_le_rpow harg_ge (by positivity)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge
  let T : Set X := {z : X | r ≤ W z}
  have hT_meas : MeasurableSet T := hW_meas measurableSet_Ici
  have hstrassen := strassen_sInf_coupling_tail_lower_bound
    (adaptiveMarginal P Q γ₀ x₀ t) π hT_meas δ
  have hsub : {x : X | Metric.infDist x T ≤ δ} ⊆ {x : X | (1 - η) * r ≤ W x} :=
    fun x hx ↦ hδ_decay r hr_ge x hx
  have hmarg_mono : (adaptiveMarginal P Q γ₀ x₀ t).real {x : X | Metric.infDist x T ≤ δ} ≤
      (adaptiveMarginal P Q γ₀ x₀ t).real {x : X | (1 - η) * r ≤ W x} :=
    measureReal_mono hsub
  have hmarg_tail := adaptiveMarginal_tail_le P hW_meas hW_ge hα hφ_conc hφ_pos hdrift Q γ₀ x₀ t
    (mul_pos (sub_pos.mpr hη.2) hr_pos)
  have hrpow_mul : ((1 - η) * r) ^ α = (1 - η) ^ α * r ^ α :=
    Real.mul_rpow (sub_pos.mpr hη.2).le hr_pos.le
  have hH_div_eq : H / ((1 - η) * r) ^ α = H' / r ^ α := by
    rw [hrpow_mul]
    dsimp [H']
    rw [div_div, mul_comm ((1 - η) ^ α) (r ^ α), ← div_div]
  have hopt := rpow_tail_opt_eq hC.1 hκ hκα hH'_pos
  dsimp only at hopt
  have hH'_rpow : H' ^ (κ / (α - κ)) = H ^ (κ / (α - κ)) / (1 - η) ^ p := by
    dsimp [H']
    rw [Real.div_rpow hH_pos.le h1mη_pow_pos.le,
      ← Real.rpow_mul (sub_pos.mpr hη.2).le]
    have hexp_eq : α * (κ / (α - κ)) = p := by
      dsimp [p]
      ring
    rw [hexp_eq]
  have hrhs_eq : lowerBoundConst C κ α / H' ^ (κ / (α - κ)) =
      (1 - ε) * lowerBoundConst C κ α / H ^ (κ / (α - κ)) := by
    rw [hH'_rpow, ← hθ_pow, div_div_eq_mul_div, mul_comm (lowerBoundConst C κ α)]
  have hpi := htail r hr_ge
  linarith

/-- **Weak-convergence infimal coupling-tail lower bound under local `infDist` decay**:
universal-over-adaptation-plans form of `weak_coupling_tail_lb_of_infDist_decay`. -/
theorem theorem_weak_lb_of_infDist_decay
    {Y X : Type*} [MeasurableSpace Y]
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P]
    (π : Measure X) [IsProbabilityMeasure π]
    {W : X → ℝ} (hW_meas : Measurable W) (hW_ge : ∀ x, 1 ≤ W x)
    (hW_decay : ∀ η ∈ Ioo (0 : ℝ) 1, ∃ δ ∈ Ioo (0 : ℝ) 1,
      ∀ r : ℝ, 1 ≤ r → ∀ x : X, Metric.infDist x {z | r ≤ W z} ≤ δ → (1 - η) * r ≤ W x)
    {C κ α : ℝ} (hC : C ∈ Ioc (0 : ℝ) 1) (hκ : 0 < κ) (hκα : κ < α)
    (htail : ∀ r ≥ 1, C * r ^ (-κ) ≤ π.real {x | r ≤ W x})
    {φ : ℝ → ℝ} (hφ_conc : ConcaveOn ℝ (Ioi 0) φ) (hφ_pos : ∀ w > 0, 0 < φ w)
    (hdrift : ∀ (γ : Y) (x : X),
      Integrable (fun y ↦ W y ^ α) (P (γ, x)) ∧
        ∫ y, W y ^ α ∂P (γ, x) - W x ^ α ≤ φ (W x ^ α))
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ (γ₀ : Y) (x₀ : X) (t : ℕ),
      (1 - ε) * lowerBoundConst C κ α / (subgeomRateInv (W x₀ ^ α) φ t) ^ (κ / (α - κ)) ≤
        sInf ((fun Q : AdaptationPlan Y X ↦
          sInf ((fun ξ : Measure (X × X) ↦ ξ.real {p : X × X | δ < dist p.1 p.2}) ''
            {ξ : Measure (X × X) | TauCeti.IsCoupling ξ (adaptiveMarginal P Q γ₀ x₀ t) π})) ''
          univ) := by
  obtain ⟨δ, hδ, hplan⟩ := weak_coupling_tail_lb_of_infDist_decay P π hW_meas hW_ge hW_decay
    hC hκ hκα htail hφ_conc hφ_pos hdrift hε
  refine ⟨δ, hδ, fun γ₀ x₀ t ↦ le_csInf ⟨_, ⟨constAdaptationPlan γ₀, mem_univ _, rfl⟩⟩ ?_⟩
  rintro _ ⟨Q, -, rfl⟩
  exact hplan γ₀ x₀ t Q

/-- **Weak-convergence coupling-tail lower bound under target tail decay and log-Lipschitz `W`**:
fixed-plan form of `theorem_weak_lb_with_target_tails`. -/
theorem weak_coupling_tail_lb_with_target_tails
    {Y X : Type*} [MeasurableSpace Y]
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P]
    (π : Measure X) [IsProbabilityMeasure π]
    {W : X → ℝ} (hW_ge : ∀ x, 1 ≤ W x)
    (hW_lip : ∃ L : ℝ≥0, LipschitzWith L (fun x ↦ Real.log (W x)))
    {C κ α : ℝ} (hC : C ∈ Ioc (0 : ℝ) 1) (hκ : 0 < κ) (hκα : κ < α)
    (htail : ∀ r ≥ 1, C * r ^ (-κ) ≤ π.real {x | r ≤ W x})
    {φ : ℝ → ℝ} (hφ_conc : ConcaveOn ℝ (Ioi 0) φ) (hφ_pos : ∀ w > 0, 0 < φ w)
    (hdrift : ∀ (γ : Y) (x : X),
      Integrable (fun y ↦ W y ^ α) (P (γ, x)) ∧
        ∫ y, W y ^ α ∂P (γ, x) - W x ^ α ≤ φ (W x ^ α))
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ (γ₀ : Y) (x₀ : X) (t : ℕ) (Q : AdaptationPlan Y X),
      (1 - ε) * lowerBoundConst C κ α / (subgeomRateInv (W x₀ ^ α) φ t) ^ (κ / (α - κ)) ≤
        sInf ((fun ξ : Measure (X × X) ↦ ξ.real {p : X × X | δ < dist p.1 p.2}) ''
          {ξ : Measure (X × X) | TauCeti.IsCoupling ξ (adaptiveMarginal P Q γ₀ x₀ t) π}) := by
  obtain ⟨L, hLip⟩ := hW_lip
  have hW_meas : Measurable W := measurable_of_lipschitz_log hW_ge hLip
  have hne : ∀ r ≥ (1 : ℝ), {z : X | r ≤ W z}.Nonempty := by
    intro r hr
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have h0 := htail r hr
    rw [hemp, measureReal_empty] at h0
    have hpos : 0 < C * r ^ (-κ) :=
      mul_pos hC.1 (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hr) _)
    linarith
  have hW_decay : ∀ η ∈ Ioo (0 : ℝ) 1, ∃ δ ∈ Ioo (0 : ℝ) 1,
      ∀ r : ℝ, 1 ≤ r → ∀ x : X, Metric.infDist x {z | r ≤ W z} ≤ δ → (1 - η) * r ≤ W x := by
    intro η hη
    obtain ⟨hδ, hdec⟩ := infDist_le_implies_mul_le_of_lipschitz_log hW_ge hLip hη
    exact ⟨_, hδ, fun r hr x hx ↦ hdec r hr (hne r hr) x hx⟩
  exact weak_coupling_tail_lb_of_infDist_decay P π hW_meas hW_ge hW_decay
    hC hκ hκα htail hφ_conc hφ_pos hdrift hε

/-- **Weak-convergence coupling-tail lower bound under target tail decay and log-Lipschitz `W`**:
for every `ε ∈ (0, 1)`, there exists `δ ∈ (0, 1)` such that the infimum over all adaptation plans
and couplings of `ξ.real {p | δ < dist p.1 p.2}` is at least
`(1 - ε) * lowerBoundConst C κ α / (subgeomRateInv (W x₀ ^ α) φ t) ^ (κ / (α - κ))`. -/
theorem theorem_weak_lb_with_target_tails
    {Y X : Type*} [MeasurableSpace Y]
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P]
    (π : Measure X) [IsProbabilityMeasure π]
    {W : X → ℝ} (hW_ge : ∀ x, 1 ≤ W x)
    (hW_lip : ∃ L : ℝ≥0, LipschitzWith L (fun x ↦ Real.log (W x)))
    {C κ α : ℝ} (hC : C ∈ Ioc (0 : ℝ) 1) (hκ : 0 < κ) (hκα : κ < α)
    (htail : ∀ r ≥ 1, C * r ^ (-κ) ≤ π.real {x | r ≤ W x})
    {φ : ℝ → ℝ} (hφ_conc : ConcaveOn ℝ (Ioi 0) φ) (hφ_pos : ∀ w > 0, 0 < φ w)
    (hdrift : ∀ (γ : Y) (x : X),
      Integrable (fun y ↦ W y ^ α) (P (γ, x)) ∧
        ∫ y, W y ^ α ∂P (γ, x) - W x ^ α ≤ φ (W x ^ α))
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ (γ₀ : Y) (x₀ : X) (t : ℕ),
      (1 - ε) * lowerBoundConst C κ α / (subgeomRateInv (W x₀ ^ α) φ t) ^ (κ / (α - κ)) ≤
        sInf ((fun Q : AdaptationPlan Y X ↦
          sInf ((fun ξ : Measure (X × X) ↦ ξ.real {p : X × X | δ < dist p.1 p.2}) ''
            {ξ : Measure (X × X) | TauCeti.IsCoupling ξ (adaptiveMarginal P Q γ₀ x₀ t) π})) ''
          univ) := by
  obtain ⟨δ, hδ, hplan⟩ := weak_coupling_tail_lb_with_target_tails P π hW_ge hW_lip
    hC hκ hκα htail hφ_conc hφ_pos hdrift hε
  refine ⟨δ, hδ, fun γ₀ x₀ t ↦ le_csInf ⟨_, ⟨constAdaptationPlan γ₀, mem_univ _, rfl⟩⟩ ?_⟩
  rintro _ ⟨Q, -, rfl⟩
  exact hplan γ₀ x₀ t Q

/-- **Bounded-Wasserstein lower bound under target tail decay**: on a second-countable Borel
pseudometric space, under the assumptions of `theorem_weak_lb_with_target_tails`, there exists
`M_w > 0` such that for all `t : ℕ`, the infimal `boundedWassersteinDist` over all adaptation plans
is at least `M_w / (subgeomRateInv (W x₀ ^ α) φ t) ^ (κ / (α - κ))`. -/
theorem boundedWassersteinDist_sInf_ge_of_target_tails
    {Y X : Type*} [MeasurableSpace Y]
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P]
    (π : Measure X) [IsProbabilityMeasure π]
    {W : X → ℝ} (hW_ge : ∀ x, 1 ≤ W x)
    (hW_lip : ∃ L : ℝ≥0, LipschitzWith L (fun x ↦ Real.log (W x)))
    {C κ α : ℝ} (hC : C ∈ Ioc (0 : ℝ) 1) (hκ : 0 < κ) (hκα : κ < α)
    (htail : ∀ r ≥ 1, C * r ^ (-κ) ≤ π.real {x | r ≤ W x})
    {φ : ℝ → ℝ} (hφ_conc : ConcaveOn ℝ (Ioi 0) φ) (hφ_pos : ∀ w > 0, 0 < φ w)
    (hdrift : ∀ (γ : Y) (x : X),
      Integrable (fun y ↦ W y ^ α) (P (γ, x)) ∧
        ∫ y, W y ^ α ∂P (γ, x) - W x ^ α ≤ φ (W x ^ α))
    (γ₀ : Y) (x₀ : X) :
    ∃ M_w > 0, ∀ t : ℕ,
      M_w / (subgeomRateInv (W x₀ ^ α) φ t) ^ (κ / (α - κ)) ≤
        sInf ((fun Q : AdaptationPlan Y X ↦
          boundedWassersteinDist (adaptiveMarginal P Q γ₀ x₀ t) π) '' univ) := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨δ, hδ, hplan⟩ := weak_coupling_tail_lb_with_target_tails P π hW_ge hW_lip
    hC hκ hκα htail hφ_conc hφ_pos hdrift hhalf
  let M_w : ℝ := δ * (1 - 1 / 2) * lowerBoundConst C κ α
  have hM_pos : 0 < M_w :=
    mul_pos (mul_pos hδ.1 (by norm_num)) (lowerBoundConst_pos hC.1 hκ hκα)
  refine ⟨M_w, hM_pos, fun t ↦ le_csInf ⟨_, ⟨constAdaptationPlan γ₀, mem_univ _, rfl⟩⟩ ?_⟩
  rintro _ ⟨Q, -, rfl⟩
  have hbw :=
    boundedWassersteinDist_ge_mul_sInf_tail (adaptiveMarginal P Q γ₀ x₀ t) π hδ.1.le hδ.2.le
  have htail_lb := mul_le_mul_of_nonneg_left (hplan γ₀ x₀ t Q) hδ.1.le
  have hmul : M_w / (subgeomRateInv (W x₀ ^ α) φ t) ^ (κ / (α - κ)) =
      δ * ((1 - 1 / 2) * lowerBoundConst C κ α /
        (subgeomRateInv (W x₀ ^ α) φ t) ^ (κ / (α - κ))) := by
    dsimp [M_w]
    ring
  rw [hmul]
  exact htail_lb.trans hbw

end WeakLowerBounds

/-! ### 5. Subsequence Lower Bounds for Non-Integrable Lyapunov Functions -/

section NonIntegrableLowerBounds

private lemma exists_tail_ge_of_lintegral_eq_top
    {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]
    {W : X → ℝ} (hW_meas : Measurable W) (hW_ge : ∀ x, 1 ≤ W x)
    (hW_nint : ∫⁻ x, ENNReal.ofReal (W x) ∂π = ⊤)
    {β R : ℝ} (hβ : 0 < β) (C : ℝ) (hR : 1 ≤ R) :
    ∃ r ≥ R, C * r ^ (-(1 + β)) ≤ π.real {x | r ≤ W x} := by
  by_contra hno
  push Not at hno
  have hlayer : ∫⁻ x, ENNReal.ofReal (W x) ∂π = ∫⁻ r in Ioi 0, π {x | r ≤ W x} :=
    lintegral_eq_lintegral_meas_le π (ae_of_all _ fun x ↦ le_trans zero_le_one (hW_ge x))
      hW_meas.aemeasurable
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hsplit : Ioi (0 : ℝ) = Ioc 0 R ∪ Ioi R := by
    ext r
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro hr
      rcases le_or_gt r R with hle | hgt
      · exact Or.inl ⟨hr, hle⟩
      · exact Or.inr hgt
    · rintro (⟨hr, _⟩ | hr)
      · exact hr
      · exact hR_pos.trans hr
  have hIoc_lt : ∫⁻ r in Ioc (0 : ℝ) R, π {x | r ≤ W x} < ⊤ := by
    have hle1 : ∫⁻ r in Ioc (0 : ℝ) R, π {x | r ≤ W x} ≤ ∫⁻ _ in Ioc (0 : ℝ) R, (1 : ℝ≥0∞) :=
      setLIntegral_mono' measurableSet_Ioc fun r _ ↦
        (measure_mono (subset_univ _)).trans_eq measure_univ
    rw [setLIntegral_const, one_mul, Real.volume_Ioc, sub_zero] at hle1
    exact lt_of_le_of_lt hle1 ENNReal.ofReal_lt_top
  have hint_rpow : IntegrableOn (fun r : ℝ ↦ C * r ^ (-(1 + β))) (Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + β) < -1) hR_pos).const_mul C
  have hIoi_lt : ∫⁻ r in Ioi R, π {x | r ≤ W x} < ⊤ := by
    have hmono : ∫⁻ r in Ioi R, π {x | r ≤ W x} ≤
        ∫⁻ r in Ioi R, ENNReal.ofReal (C * r ^ (-(1 + β))) := by
      refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hno r (mem_Ioi.mp hr).le).le
    exact lt_of_le_of_lt hmono hint_rpow.lintegral_lt_top
  have hrest : volume.restrict (Ioi (0 : ℝ)) =
      volume.restrict (Ioc (0 : ℝ) R) + volume.restrict (Ioi R) := by
    rw [hsplit]
    exact Measure.restrict_union Ioc_disjoint_Ioi_same measurableSet_Ioi
  have htop_lt : ∫⁻ x, ENNReal.ofReal (W x) ∂π < ⊤ := by
    rw [hlayer, hrest, lintegral_add_measure]
    exact ENNReal.add_lt_top.mpr ⟨hIoc_lt, hIoi_lt⟩
  rw [hW_nint] at htop_lt
  exact lt_irrefl ⊤ htop_lt

private lemma exists_subgeom_tail_subseq
    {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]
    {W : X → ℝ} (hW_meas : Measurable W) (hW_ge : ∀ x, 1 ≤ W x)
    (hW_nint : ∫⁻ x, ENNReal.ofReal (W x) ∂π = ⊤)
    {w₀ : ℝ} (hw₀ : 1 ≤ w₀)
    {φ : ℝ → ℝ} (hφ_conc : ConcaveOn ℝ (Ioi 0) φ) (hφ_pos : ∀ w > 0, 0 < φ w)
    {q β : ℝ} (hq : 0 < q) (hβ : 0 < β) (C : ℝ) :
    ∃ (t_seq : ℕ → ℕ) (r_seq : ℕ → ℝ),
      StrictMono t_seq ∧
      ∀ n : ℕ,
        1 ≤ r_seq n ∧
        subgeomRateInv w₀ φ (t_seq n) ^ q ≤ r_seq n ∧
        r_seq n ≤ subgeomRateInv w₀ φ (t_seq n + 1) ^ q ∧
        C * (r_seq n) ^ (-(1 + β)) ≤ π.real {x | r_seq n ≤ W x} := by
  have hw₀_pos : 0 < w₀ := lt_of_lt_of_le zero_lt_one hw₀
  let H : ℕ → ℝ := fun t ↦ subgeomRateInv w₀ φ t
  have hH_ge : ∀ t : ℕ, 1 ≤ H t := fun t ↦
    hw₀.trans (le_subgeomRateInv hw₀_pos hφ_conc hφ_pos (t : ℝ))
  have hH_mono : Monotone H := fun a b hab ↦
    monotone_subgeomRateInv hw₀_pos hφ_conc hφ_pos (Nat.cast_le.mpr hab)
  have hH_top : Tendsto (fun t : ℕ ↦ H t ^ q) atTop atTop :=
    (tendsto_rpow_atTop hq).comp
      ((tendsto_subgeomRateInv_atTop hw₀_pos hφ_conc hφ_pos).comp tendsto_natCast_atTop_atTop)
  have hstep : ∀ Tmin : ℕ, ∃ p : ℕ × ℝ, Tmin ≤ p.1 ∧
      1 ≤ p.2 ∧ H p.1 ^ q ≤ p.2 ∧ p.2 ≤ H (p.1 + 1) ^ q ∧
      C * p.2 ^ (-(1 + β)) ≤ π.real {x | p.2 ≤ W x} := by
    intro Tmin
    let R : ℝ := H Tmin ^ q
    have hR : 1 ≤ R := Real.one_le_rpow (hH_ge Tmin) hq.le
    obtain ⟨r, hrR, hrπ⟩ := exists_tail_ge_of_lintegral_eq_top π hW_meas hW_ge hW_nint hβ C hR
    have hex : ∃ k : ℕ, r < H k ^ q := (tendsto_atTop.mp hH_top (r + 1)).exists.imp
      fun k hk ↦ lt_of_lt_of_le (lt_add_one r) hk
    classical
    let k : ℕ := Nat.find hex
    have hk_gt : r < H k ^ q := Nat.find_spec hex
    have hk_gt_Tmin : Tmin < k := by
      by_contra hle
      push Not at hle
      have hH_le : H k ^ q ≤ H Tmin ^ q :=
        Real.rpow_le_rpow (le_trans zero_le_one (hH_ge k)) (hH_mono hle) hq.le
      exact (not_lt.mpr (hH_le.trans hrR)) hk_gt
    let t : ℕ := k - 1
    have ht_ge : Tmin ≤ t := Nat.le_pred_of_lt hk_gt_Tmin
    have ht_succ : t + 1 = k := Nat.sub_add_cancel (Nat.zero_lt_of_lt hk_gt_Tmin)
    have ht_lt : t < k := by omega
    have hHt_le : H t ^ q ≤ r := le_of_not_gt (Nat.find_min hex ht_lt)
    refine ⟨(t, r), ht_ge, (Real.one_le_rpow (hH_ge t) hq.le).trans hHt_le, hHt_le, ?_, hrπ⟩
    rw [ht_succ]
    exact hk_gt.le
  let seq : ℕ → {p : ℕ × ℝ // 1 ≤ p.2 ∧ H p.1 ^ q ≤ p.2 ∧ p.2 ≤ H (p.1 + 1) ^ q ∧
      C * p.2 ^ (-(1 + β)) ≤ π.real {x | p.2 ≤ W x}} :=
    Nat.rec
      (let p₀ := Classical.choose (hstep 0)
       have hp₀ := Classical.choose_spec (hstep 0)
       ⟨p₀, hp₀.2⟩)
      (fun _ prev ↦
       let pnext := Classical.choose (hstep (prev.1.1 + 1))
       have hpnext := Classical.choose_spec (hstep (prev.1.1 + 1))
       ⟨pnext, hpnext.2⟩)
  refine ⟨fun n ↦ (seq n).1.1, fun n ↦ (seq n).1.2, ?_, fun n ↦ ?_⟩
  · refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have hsucc : (seq n).1.1 + 1 ≤ (seq (n + 1)).1.1 :=
      (Classical.choose_spec (hstep ((seq n).1.1 + 1))).1
    exact Nat.lt_of_succ_le hsucc
  · simpa [H, Nat.cast_add, Nat.cast_one] using (seq n).2

/-- **Total variation subsequence lower bound for non-integrable `W`**: if `W` is not
`π`-integrable, then for every `β ∈ (0, 1)` with `1 + β < α` there exist `M_* > 0` and a
strictly increasing subsequence `t_n` such that the infimal TV distance over all adaptation plans
at time `t_n` is at least `M_* / (subgeomRateInv (W x₀ ^ α) φ (t_n)) ^ ((1 + β) / (α - 1 - β))`.
-/
theorem theorem_tv_lb
    {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P]
    (π : Measure X) [IsProbabilityMeasure π]
    {W : X → ℝ} (hW_meas : Measurable W) (hW_ge : ∀ x, 1 ≤ W x)
    (hW_nint : ∫⁻ x, ENNReal.ofReal (W x) ∂π = ⊤)
    {α β : ℝ} (hα : 1 < α) (hβ : β ∈ Ioo (0 : ℝ) 1) (hαβ : 1 + β < α)
    {φ : ℝ → ℝ} (hφ_conc : ConcaveOn ℝ (Ioi 0) φ) (hφ_pos : ∀ w > 0, 0 < φ w)
    (hdrift : ∀ (γ : Y) (x : X),
      Integrable (fun y ↦ W y ^ α) (P (γ, x)) ∧
        ∫ y, W y ^ α ∂P (γ, x) - W x ^ α ≤ φ (W x ^ α))
    (γ₀ : Y) (x₀ : X) :
    ∃ (M_star : ℝ) (t_seq : ℕ → ℕ),
      0 < M_star ∧ StrictMono t_seq ∧
        ∀ n : ℕ,
          M_star / (subgeomRateInv (W x₀ ^ α) φ (t_seq n)) ^ ((1 + β) / (α - 1 - β)) ≤
            sInf ((fun Q : AdaptationPlan Y X ↦
              probTVDist (adaptiveMarginal P Q γ₀ x₀ (t_seq n)) π) '' univ) := by
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  have hdiff_pos : 0 < α - 1 - β := by linarith
  have h1β_pos : 0 < 1 + β := by linarith [hβ.1]
  let w₀ : ℝ := W x₀ ^ α
  have hw₀_ge : 1 ≤ w₀ := Real.one_le_rpow (hW_ge x₀) hα_pos.le
  have hw₀_pos : 0 < w₀ := lt_of_lt_of_le zero_lt_one hw₀_ge
  obtain ⟨m, _, hm_exp⟩ := exists_subgeomRateInv_add_one_le_exp_mul hw₀_pos hφ_conc hφ_pos
  let p : ℝ := (1 + β) / (α - 1 - β)
  let q : ℝ := 1 / (α - 1 - β)
  have hp_pos : 0 < p := div_pos h1β_pos hdiff_pos
  have hq_pos : 0 < q := one_div_pos.mpr hdiff_pos
  let C : ℝ := 2 * Real.exp (m * p)
  obtain ⟨t_seq, r_seq, hmono, hseq⟩ := exists_subgeom_tail_subseq π hW_meas hW_ge hW_nint
    hw₀_ge hφ_conc hφ_pos hq_pos hβ.1 C
  refine ⟨1, t_seq, one_pos, hmono, fun n ↦
    le_csInf ⟨_, ⟨constAdaptationPlan γ₀, mem_univ _, rfl⟩⟩ ?_⟩
  rintro _ ⟨Q, -, rfl⟩
  obtain ⟨hr_ge1, hlow, hhigh, hpi⟩ := hseq n
  let H : ℝ := subgeomRateInv w₀ φ (t_seq n)
  have hH_ge : 1 ≤ H := hw₀_ge.trans (le_subgeomRateInv hw₀_pos hφ_conc hφ_pos (t_seq n : ℝ))
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hH_ge
  have hr_pos : 0 < r_seq n := lt_of_lt_of_le zero_lt_one hr_ge1
  have hS_meas : MeasurableSet {x | r_seq n ≤ W x} := hW_meas measurableSet_Ici
  have htv_sub : π.real {x | r_seq n ≤ W x} -
      (adaptiveMarginal P Q γ₀ x₀ (t_seq n)).real {x | r_seq n ≤ W x} ≤
      probTVDist (adaptiveMarginal P Q γ₀ x₀ (t_seq n)) π := by
    have habs := abs_measureReal_sub_le_probTVDist
      (adaptiveMarginal P Q γ₀ x₀ (t_seq n)) π hS_meas
    have hneg := neg_le_abs
      ((adaptiveMarginal P Q γ₀ x₀ (t_seq n)).real {x | r_seq n ≤ W x} -
        π.real {x | r_seq n ≤ W x})
    exact le_trans (by linarith) habs
  have hmarg := adaptiveMarginal_tail_le P hW_meas hW_ge hα_pos hφ_conc hφ_pos hdrift
    Q γ₀ x₀ (t_seq n) hr_pos
  have hH_step : subgeomRateInv w₀ φ ((t_seq n : ℝ) + 1) ≤ Real.exp m * H :=
    hm_exp (t_seq n : ℝ) (Nat.cast_nonneg _)
  have hr_upper : (r_seq n) ^ (1 + β) ≤ Real.exp (m * p) * H ^ p := by
    have hr_le_exp : r_seq n ≤ (Real.exp m * H) ^ q :=
      hhigh.trans (Real.rpow_le_rpow (subgeomRateInv_pos hw₀_pos hφ_conc hφ_pos _).le
        hH_step hq_pos.le)
    have hpow := Real.rpow_le_rpow hr_pos.le hr_le_exp h1β_pos.le
    rw [← Real.rpow_mul (mul_pos (Real.exp_pos m) hH_pos).le,
      Real.mul_rpow (Real.exp_pos m).le hH_pos.le,
      ← Real.exp_mul] at hpow
    have hqp : q * (1 + β) = p := by dsimp [q, p]; ring
    rwa [hqp] at hpow
  have hC_term : 2 / H ^ p ≤ C * (r_seq n) ^ (-(1 + β)) := by
    rw [Real.rpow_neg hr_pos.le, ← div_eq_mul_inv]
    have hr_pow_pos : 0 < (r_seq n) ^ (1 + β) := Real.rpow_pos_of_pos hr_pos _
    have hH_pow_pos : 0 < H ^ p := Real.rpow_pos_of_pos hH_pos _
    rw [le_div_iff₀ hr_pow_pos, div_mul_eq_mul_div, div_le_iff₀ hH_pow_pos]
    dsimp [C]
    linarith [mul_le_mul_of_nonneg_left hr_upper (by positivity : (0 : ℝ) ≤ 2)]
  have hr_lower : H * H ^ p ≤ (r_seq n) ^ α := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hH_pos.le q) hlow hα_pos.le
    rw [← Real.rpow_mul hH_pos.le] at hpow
    have hqα : q * α = 1 + p := by
      dsimp [q, p]
      field_simp [hdiff_pos.ne']
      ring
    rwa [hqα, Real.rpow_add hH_pos, Real.rpow_one] at hpow
  have hH_term : H / (r_seq n) ^ α ≤ 1 / H ^ p := by
    have hrα_pos : 0 < (r_seq n) ^ α := Real.rpow_pos_of_pos hr_pos _
    have hH_pow_pos : 0 < H ^ p := Real.rpow_pos_of_pos hH_pos _
    rw [div_le_div_iff₀ hrα_pos hH_pow_pos, one_mul]
    exact hr_lower
  have hsub : 1 / H ^ p ≤ 2 / H ^ p - 1 / H ^ p := by ring_nf; exact le_rfl
  linarith

/-- **Weak-convergence subsequence lower bound for non-integrable `W`**: on a second-countable
Borel pseudometric space, if `W ≥ 1` has Lipschitz logarithm, `∫ W dπ = ∞`, and the Markov family
satisfies simultaneous moment growth `∫ y, W y ^ α ∂P (γ, x) - W x ^ α ≤ φ (W x ^ α)` (`α > 1`),
then for every `β ∈ (0, 1)` with `1 + β < α` and any initial `(γ₀, x₀)`, there exist `M_* > 0`
and a strictly increasing subsequence `t_n` such that the infimal `boundedWassersteinDist` over all
adaptation plans at time `t_n` is at least
`M_* / (subgeomRateInv (W x₀ ^ α) φ (t_n)) ^ ((1 + β) / (α - 1 - β))`. -/
theorem theorem_weak_lb
    {Y X : Type*} [MeasurableSpace Y]
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (P : Kernel (Y × X) X) [IsMarkovKernel P]
    (π : Measure X) [IsProbabilityMeasure π]
    {W : X → ℝ} (hW_ge : ∀ x, 1 ≤ W x)
    (hW_lip : ∃ L : ℝ≥0, LipschitzWith L (fun x ↦ Real.log (W x)))
    (hW_nint : ∫⁻ x, ENNReal.ofReal (W x) ∂π = ⊤)
    {α β : ℝ} (hα : 1 < α) (hβ : β ∈ Ioo (0 : ℝ) 1) (hαβ : 1 + β < α)
    {φ : ℝ → ℝ} (hφ_conc : ConcaveOn ℝ (Ioi 0) φ) (hφ_pos : ∀ w > 0, 0 < φ w)
    (hdrift : ∀ (γ : Y) (x : X),
      Integrable (fun y ↦ W y ^ α) (P (γ, x)) ∧
        ∫ y, W y ^ α ∂P (γ, x) - W x ^ α ≤ φ (W x ^ α))
    (γ₀ : Y) (x₀ : X) :
    ∃ (M_star : ℝ) (t_seq : ℕ → ℕ),
      0 < M_star ∧ StrictMono t_seq ∧
        ∀ n : ℕ,
          M_star / (subgeomRateInv (W x₀ ^ α) φ (t_seq n)) ^ ((1 + β) / (α - 1 - β)) ≤
            sInf ((fun Q : AdaptationPlan Y X ↦
              boundedWassersteinDist (adaptiveMarginal P Q γ₀ x₀ (t_seq n)) π) '' univ) := by
  obtain ⟨L, hLip⟩ := hW_lip
  have hW_meas : Measurable W := measurable_of_lipschitz_log hW_ge hLip
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  have hdiff_pos : 0 < α - 1 - β := by linarith
  have h1β_pos : 0 < 1 + β := by linarith [hβ.1]
  let w₀ : ℝ := W x₀ ^ α
  have hw₀_ge : 1 ≤ w₀ := Real.one_le_rpow (hW_ge x₀) hα_pos.le
  have hw₀_pos : 0 < w₀ := lt_of_lt_of_le zero_lt_one hw₀_ge
  obtain ⟨m, _, hm_exp⟩ := exists_subgeomRateInv_add_one_le_exp_mul hw₀_pos hφ_conc hφ_pos
  let p : ℝ := (1 + β) / (α - 1 - β)
  let q : ℝ := 1 / (α - 1 - β)
  have hp_pos : 0 < p := div_pos h1β_pos hdiff_pos
  have hq_pos : 0 < q := one_div_pos.mpr hdiff_pos
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hδ, hdec⟩ := infDist_le_implies_mul_le_of_lipschitz_log hW_ge hLip hhalf
  let δ : ℝ := min (1 / 2) (-Real.log (1 - 1 / 2) / (2 * ((L : ℝ) + 1)))
  have hδ_mem : δ ∈ Ioo (0 : ℝ) 1 := hδ
  let C : ℝ := Real.exp (m * p) * ((2 : ℝ) ^ α + 1)
  have hC_pos : 0 < C := by positivity
  obtain ⟨t_seq, r_seq, hmono, hseq⟩ := exists_subgeom_tail_subseq π hW_meas hW_ge hW_nint
    hw₀_ge hφ_conc hφ_pos hq_pos hβ.1 C
  refine ⟨δ, t_seq, hδ_mem.1, hmono, fun n ↦
    le_csInf ⟨_, ⟨constAdaptationPlan γ₀, mem_univ _, rfl⟩⟩ ?_⟩
  rintro _ ⟨Q, -, rfl⟩
  obtain ⟨hr_ge1, hlow, hhigh, hpi⟩ := hseq n
  let H : ℝ := subgeomRateInv w₀ φ (t_seq n)
  have hH_ge : 1 ≤ H := hw₀_ge.trans (le_subgeomRateInv hw₀_pos hφ_conc hφ_pos (t_seq n : ℝ))
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hH_ge
  have hr_pos : 0 < r_seq n := lt_of_lt_of_le zero_lt_one hr_ge1
  let T : Set X := {z : X | r_seq n ≤ W z}
  have hT_meas : MeasurableSet T := hW_meas measurableSet_Ici
  have hT_ne : T.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have h0 := hpi
    change C * (r_seq n) ^ (-(1 + β)) ≤ π.real T at h0
    rw [hemp, measureReal_empty] at h0
    have hpos : 0 < C * (r_seq n) ^ (-(1 + β)) :=
      mul_pos hC_pos (Real.rpow_pos_of_pos hr_pos _)
    linarith
  have hstrassen := strassen_sInf_coupling_tail_lower_bound
    (adaptiveMarginal P Q γ₀ x₀ (t_seq n)) π hT_meas δ
  have hsub : {x : X | Metric.infDist x T ≤ δ} ⊆ {x : X | (1 - 1 / 2) * r_seq n ≤ W x} :=
    fun x hx ↦ hdec (r_seq n) hr_ge1 hT_ne x hx
  have hmarg_mono :
      (adaptiveMarginal P Q γ₀ x₀ (t_seq n)).real {x : X | Metric.infDist x T ≤ δ} ≤
        (adaptiveMarginal P Q γ₀ x₀ (t_seq n)).real {x : X | (1 - 1 / 2) * r_seq n ≤ W x} :=
    measureReal_mono hsub
  have hmarg_tail := adaptiveMarginal_tail_le P hW_meas hW_ge hα_pos hφ_conc hφ_pos hdrift
    Q γ₀ x₀ (t_seq n) (mul_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2) hr_pos)
  have hH_step : subgeomRateInv w₀ φ ((t_seq n : ℝ) + 1) ≤ Real.exp m * H :=
    hm_exp (t_seq n : ℝ) (Nat.cast_nonneg _)
  have hr_upper : (r_seq n) ^ (1 + β) ≤ Real.exp (m * p) * H ^ p := by
    have hr_le_exp : r_seq n ≤ (Real.exp m * H) ^ q :=
      hhigh.trans (Real.rpow_le_rpow (subgeomRateInv_pos hw₀_pos hφ_conc hφ_pos _).le
        hH_step hq_pos.le)
    have hpow := Real.rpow_le_rpow hr_pos.le hr_le_exp h1β_pos.le
    rw [← Real.rpow_mul (mul_pos (Real.exp_pos m) hH_pos).le,
      Real.mul_rpow (Real.exp_pos m).le hH_pos.le,
      ← Real.exp_mul] at hpow
    have hqp : q * (1 + β) = p := by dsimp [q, p]; ring
    rwa [hqp] at hpow
  have hC_term : ((2 : ℝ) ^ α + 1) / H ^ p ≤ C * (r_seq n) ^ (-(1 + β)) := by
    rw [Real.rpow_neg hr_pos.le, ← div_eq_mul_inv]
    have hr_pow_pos : 0 < (r_seq n) ^ (1 + β) := Real.rpow_pos_of_pos hr_pos _
    have hH_pow_pos : 0 < H ^ p := Real.rpow_pos_of_pos hH_pos _
    rw [le_div_iff₀ hr_pow_pos, div_mul_eq_mul_div, div_le_iff₀ hH_pow_pos]
    dsimp [C]
    linarith [mul_le_mul_of_nonneg_left hr_upper (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ α + 1)]
  have hr_lower : H * H ^ p ≤ (r_seq n) ^ α := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hH_pos.le q) hlow hα_pos.le
    rw [← Real.rpow_mul hH_pos.le] at hpow
    have hqα : q * α = 1 + p := by
      dsimp [q, p]
      field_simp [hdiff_pos.ne']
      ring
    rwa [hqα, Real.rpow_add hH_pos, Real.rpow_one] at hpow
  have hhalf_pow : ((1 - 1 / 2 : ℝ) * r_seq n) ^ α = ((2 : ℝ) ^ α)⁻¹ * (r_seq n) ^ α := by
    have h12 : (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [h12, Real.mul_rpow (by norm_num) hr_pos.le, Real.inv_rpow (by norm_num)]
  have hH_term : H / ((1 - 1 / 2 : ℝ) * r_seq n) ^ α ≤ (2 : ℝ) ^ α / H ^ p := by
    rw [hhalf_pow]
    have hrα_pos : 0 < ((2 : ℝ) ^ α)⁻¹ * (r_seq n) ^ α :=
      mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) α))
        (Real.rpow_pos_of_pos hr_pos α)
    have hH_pow_pos : 0 < H ^ p := Real.rpow_pos_of_pos hH_pos _
    rw [div_le_div_iff₀ hrα_pos hH_pow_pos]
    have hcancel : (2 : ℝ) ^ α * ((2 : ℝ) ^ α)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num) α).ne'
    calc H * H ^ p
        = ((2 : ℝ) ^ α * ((2 : ℝ) ^ α)⁻¹) * (H * H ^ p) := by rw [hcancel, one_mul]
      _ = (2 : ℝ) ^ α * (((2 : ℝ) ^ α)⁻¹ * (H * H ^ p)) := by ring
      _ ≤ (2 : ℝ) ^ α * (((2 : ℝ) ^ α)⁻¹ * (r_seq n) ^ α) := by
          gcongr
  have htail_sInf : 1 / H ^ p ≤
      sInf ((fun ξ : Measure (X × X) ↦ ξ.real {p : X × X | δ < dist p.1 p.2}) ''
        {ξ : Measure (X × X) | TauCeti.IsCoupling ξ (adaptiveMarginal P Q γ₀ x₀ (t_seq n)) π}) := by
    change _ ≤ _ at hpi
    have h1 : 1 / H ^ p ≤ ((2 : ℝ) ^ α + 1) / H ^ p - (2 : ℝ) ^ α / H ^ p := by
      ring_nf; exact le_rfl
    linarith
  have hbw := boundedWassersteinDist_ge_mul_sInf_tail
    (adaptiveMarginal P Q γ₀ x₀ (t_seq n)) π hδ_mem.1.le hδ_mem.2.le
  have hmul : δ / H ^ p = δ * (1 / H ^ p) := by ring
  rw [hmul]
  exact (mul_le_mul_of_nonneg_left htail_sInf hδ_mem.1.le).trans hbw

end NonIntegrableLowerBounds

end Papers.arxiv_2411_17084
