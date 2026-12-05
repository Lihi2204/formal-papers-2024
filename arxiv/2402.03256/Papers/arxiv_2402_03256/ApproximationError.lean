module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Huang, Vishal Gupta,
   "Decision-Focused Learning with Directional Gradients", arXiv:2402.03256 (v1),
   https://arxiv.org/abs/2402.03256. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03256.Defs
public import PaperLib.Probability.EmpiricalProcess.Generalization
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.Density

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Expected Approximation Error and Pointwise Bounds

Derivative interchange for `H(λ) = E[V(T + λ Y)]`, backward finite-difference error for smooth
univariate functions, solution-stability upper bound for PGB loss, Lipschitz log conditional
density assumptions via `ProbabilityTheory.condDistrib` and `Measure.withDensity`, density-ratio
estimate, expected approximation error bound, and pointwise Hoeffding generalization bound for
Michael Huang and Vishal Gupta, *Decision-Focused Learning with Directional Gradients*
(`arXiv:2402.03256v1`).

## Main declarations

* `Papers.«arxiv-2402.03256».hasDerivAt_valueObj_line_at`,
  `Papers.«arxiv-2402.03256».integrable_valueObj_shift_of_integrable`,
  `Papers.«arxiv-2402.03256».integrable_valueObj_of_integrable`,
  `Papers.«arxiv-2402.03256».hasDerivAt_expectedValueObj`, and
  `Papers.«arxiv-2402.03256».expected_pgbLoss_sub_trueDecisionLoss_eq`: line derivative,
  dominated-convergence derivative interchange for `H(λ) = E[V(T + λ Y)]`, and finite-difference
  error representation.
* `Papers.«arxiv-2402.03256».abs_deriv_sub_backwardDiff_le`: backward finite-difference error
  bound `|H'(λ) - (H(λ) - H(λ - h)) / h| ≤ β * h` for `β`-smooth `H`.
* `Papers.«arxiv-2402.03256».pgbLoss_sub_trueDecisionLoss_le`: pointwise solution-stability
  sandwich `0 ≤ pgbLoss Z h t y - trueDecisionLoss π t y ≤ ⟪y, π (t - h • y) - π t⟫`.
* `Papers.«arxiv-2402.03256».IsLipschitzLogDensity` and
  `Papers.«arxiv-2402.03256».HasLipschitzLogCondDensity`: strictly positive `L`-Lipschitz
  log conditional densities of `f(X) ∣ Y` with respect to Lebesgue measure on `ℝ^d`.
* `Papers.«arxiv-2402.03256».abs_density_ratio_sub_one_le`: density-ratio bound
  `|g t' / g t - 1| ≤ (exp 1 - 1) * L * ‖t - t'‖` when `‖t - t'‖ ≤ 1 / L`.
* `Papers.«arxiv-2402.03256».integral_inner_sub_pi_le`,
  `Papers.«arxiv-2402.03256».integral_pgbLoss_sub_trueDecisionLoss_le`,
  `Papers.«arxiv-2402.03256».abs_integral_pgbLoss_sub_trueDecisionLoss_le`, and
  `Papers.«arxiv-2402.03256».measureReal_pointwise_pgbLoss_sub_trueDecisionLoss_le`: expected
  solution-stability and approximation error `≤ (exp 1 - 1) * B * L * h` and pointwise
  high-probability Hoeffding bound.

## Source correspondence

Read against `1_Main.tex` (`arXiv:2402.03256v1`):

* `\label{lem:DifferentialH}` (`1_Main.tex:1192-1208`): `hasDerivAt_valueObj_line_at`,
  `hasDerivAt_expectedValueObj`, `expected_pgbLoss_sub_trueDecisionLoss_eq`.
* `\label{lem:SmoothFirstOrder}` (`1_Main.tex:1211-1227`): `abs_deriv_sub_backwardDiff_le`.
* `\label{prop:BiasError}` (`1_Main.tex:1235-1264`): `pgbLoss_sub_trueDecisionLoss_le`.
* `\label{assm:smooth-density}` (`1_Main.tex:522-524`): `IsLipschitzLogDensity`,
  `HasLipschitzLogCondDensity`.
* `\label{lem:density-ratio-bnd}` (`1_Main.tex:1267-1311`): `abs_density_ratio_sub_one_le`.
* `\label{lem:exp-approx-err}`, `\label{eq:sol-stability-bnd}` (`1_Main.tex:528-535, 1315-1344`):
  `integral_inner_sub_pi_le`, `integral_pgbLoss_sub_trueDecisionLoss_le`,
  `abs_integral_pgbLoss_sub_trueDecisionLoss_le`.
* `\label{pointwiseBound}` (`1_Main.tex:539-544`):
  `measureReal_pointwise_pgbLoss_sub_trueDecisionLoss_le`.

## Formalization notes

None for the results formalized in this module.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2402_03256

/-! ### Derivative interchange for `H(λ) = E[V(T + λ Y)]` and finite-difference error -/

section SmoothObjective

/-- Directional line derivative `d/dλ V(t + λ y)|_{λ = λ₀} = trueDecisionLoss π (t + λ₀ • y) y`
when `π (t + λ₀ • y)` is the unique minimizer on compact `Z`. -/
theorem hasDerivAt_valueObj_line_at {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    (hZc : IsCompact Z) {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hπ : IsPlugInPolicy Z π) (t y : EuclideanSpace ℝ (Fin d)) (lam₀ : ℝ)
    (hu : IsUniqueMinAt Z (t + lam₀ • y) (π (t + lam₀ • y))) :
    HasDerivAt (fun lam : ℝ ↦ valueObj Z (t + lam • y))
      (trueDecisionLoss π (t + lam₀ • y) y) lam₀ := by
  have h0 := hasDerivAt_valueObj_line_of_unique hZc hπ (t + lam₀ • y) y hu
  have hsub : HasDerivAt (fun lam : ℝ ↦ lam - lam₀) 1 lam₀ := (hasDerivAt_id lam₀).sub_const lam₀
  have hcomp := h0.comp_of_eq lam₀ hsub (sub_self lam₀).symm
  have hfun : (fun lam : ℝ ↦ valueObj Z ((t + lam₀ • y) + (lam - lam₀) • y)) =
      fun lam : ℝ ↦ valueObj Z (t + lam • y) := funext fun lam ↦ by
    congr 1; module
  rw [mul_one] at hcomp
  exact hfun ▸ hcomp

/-- If `ω ↦ V(T ω + λ₀ • Y ω)` is integrable and `Y` is a.e. unit-bounded, then
`ω ↦ V(T ω + λ • Y ω)` is integrable for every `λ : ℝ`. -/
theorem integrable_valueObj_shift_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hZ : HasBoundedFeasibleSet Z B) {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY_meas : Measurable Y)
    (hY_bnd : HasUnitBoundedResponse μ Y) {T : Ω → EuclideanSpace ℝ (Fin d)}
    (hT_meas : Measurable T) {lam₀ : ℝ}
    (hT_int : Integrable (fun ω ↦ valueObj Z (T ω + lam₀ • Y ω)) μ) (lam : ℝ) :
    Integrable (fun ω ↦ valueObj Z (T ω + lam • Y ω)) μ := by
  have hVcont := continuous_valueObj hZ.1 hZ.2.1
  have hmeas : AEStronglyMeasurable (fun ω ↦ valueObj Z (T ω + lam • Y ω)) μ :=
    (hVcont.measurable.comp (hT_meas.add (hY_meas.const_smul lam))).aestronglyMeasurable
  refine Integrable.mono' (hT_int.norm.add (integrable_const (B * |lam - lam₀|))) hmeas ?_
  filter_upwards [hY_bnd] with ω hω
  have hdiff : |valueObj Z (T ω + lam • Y ω) - valueObj Z (T ω + lam₀ • Y ω)| ≤
      B * |lam - lam₀| := by
    have hlip := valueObj_lipschitz hZ (T ω + lam • Y ω) (T ω + lam₀ • Y ω)
    have hsub : (T ω + lam • Y ω) - (T ω + lam₀ • Y ω) = (lam - lam₀) • Y ω := by module
    rw [hsub, norm_smul, Real.norm_eq_abs] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (abs_nonneg _) hω) hZ.2.2.1.le)
  have htri := abs_le.1 hdiff
  simp only [Pi.add_apply, Real.norm_eq_abs]
  exact abs_le.2 ⟨by linarith [neg_abs_le (valueObj Z (T ω + lam₀ • Y ω))],
    by linarith [le_abs_self (valueObj Z (T ω + lam₀ • Y ω))]⟩

/-- If `T` is integrable and `Z` satisfies `HasBoundedFeasibleSet Z B`, then
`ω ↦ valueObj Z (T ω)` is integrable. -/
theorem integrable_valueObj_of_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ} (hZ : HasBoundedFeasibleSet Z B)
    {T : Ω → EuclideanSpace ℝ (Fin d)} (hT_int : Integrable T μ) :
    Integrable (fun ω ↦ valueObj Z (T ω)) μ := by
  have hVcont := continuous_valueObj hZ.1 hZ.2.1
  have hmeas : AEStronglyMeasurable (fun ω ↦ valueObj Z (T ω)) μ :=
    hVcont.comp_aestronglyMeasurable hT_int.aestronglyMeasurable
  have hV0 : valueObj Z 0 = 0 := by
    rw [valueObj_def]
    have himg : (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪(0 : EuclideanSpace ℝ (Fin d)), z⟫) '' Z =
        {0} := by
      ext r; simp only [Set.mem_image, inner_zero_left, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ let ⟨z, hz⟩ := hZ.1; ⟨z, hz, hr.symm⟩⟩
    rw [himg, csInf_singleton]
  refine Integrable.mono' (hT_int.norm.const_mul B) hmeas (Eventually.of_forall fun ω ↦ ?_)
  have hlip := valueObj_lipschitz hZ (T ω) 0
  rw [hV0, sub_zero, sub_zero] at hlip
  simpa only [Real.norm_eq_abs] using hlip

/-- Interchange of differentiation and expectation for the expected plug-in value objective:
under bounded `Z`, a.e. unit-bounded `Y`, and a.e. unique optimal decisions at `T + λ₀ • Y`,
`d/dλ E[V(T + λ Y)]|_{λ = λ₀} = E[trueDecisionLoss π (T + λ₀ • Y) Y]`. -/
theorem hasDerivAt_expectedValueObj {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hZ : HasBoundedFeasibleSet Z B) {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY_meas : Measurable Y)
    (hY_bnd : HasUnitBoundedResponse μ Y) {T : Ω → EuclideanSpace ℝ (Fin d)}
    (hT_meas : Measurable T) {lam₀ : ℝ}
    (hT_int : Integrable (fun ω ↦ valueObj Z (T ω + lam₀ • Y ω)) μ)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hπ : IsPlugInPolicy Z π)
    (hu : ∀ᵐ ω ∂μ, IsUniqueMinAt Z (T ω + lam₀ • Y ω) (π (T ω + lam₀ • Y ω))) :
    HasDerivAt (fun lam : ℝ ↦ ∫ ω, valueObj Z (T ω + lam • Y ω) ∂μ)
      (∫ ω, trueDecisionLoss π (T ω + lam₀ • Y ω) (Y ω) ∂μ) lam₀ := by
  have hB : 0 ≤ B := hZ.2.2.1.le
  have hV_int : ∀ lam : ℝ, Integrable (fun ω ↦ valueObj Z (T ω + lam • Y ω)) μ :=
    integrable_valueObj_shift_of_integrable hZ hY_meas hY_bnd hT_meas hT_int
  have hV_meas : ∀ lam : ℝ, Measurable (fun ω ↦ valueObj Z (T ω + lam • Y ω)) := fun lam ↦
    (continuous_valueObj hZ.1 hZ.2.1).measurable.comp (hT_meas.add (hY_meas.const_smul lam))
  let S : ℝ → Ω → ℝ := fun lam ω ↦
    slope (fun s : ℝ ↦ valueObj Z (T ω + s • Y ω)) lam₀ lam
  have hS_int : ∀ lam : ℝ, ∫ ω, S lam ω ∂μ =
      slope (fun s : ℝ ↦ ∫ ω, valueObj Z (T ω + s • Y ω) ∂μ) lam₀ lam := fun lam ↦ by
    simp only [S, slope_def_field, div_eq_inv_mul]
    rw [integral_const_mul, integral_sub (hV_int lam) (hV_int lam₀)]
  have hS_tend : Tendsto (fun lam : ℝ ↦ ∫ ω, S lam ω ∂μ) (𝓝[≠] lam₀)
      (𝓝 (∫ ω, trueDecisionLoss π (T ω + lam₀ • Y ω) (Y ω) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B) ?_ ?_
      (integrable_const B) ?_
    · refine Eventually.of_forall fun lam ↦ ?_
      simp only [S, slope_def_field]
      exact (((hV_meas lam).sub (hV_meas lam₀)).div_const (lam - lam₀)).aestronglyMeasurable
    · refine Eventually.of_forall fun lam ↦ ?_
      filter_upwards [hY_bnd] with ω hω
      by_cases hlam : lam = lam₀
      · simp only [S, hlam, slope_same, norm_zero, hB]
      · have hne : lam - lam₀ ≠ 0 := sub_ne_zero.2 hlam
        have hlip := valueObj_lipschitz hZ (T ω + lam • Y ω) (T ω + lam₀ • Y ω)
        have hsub : (T ω + lam • Y ω) - (T ω + lam₀ • Y ω) = (lam - lam₀) • Y ω := by module
        rw [hsub, norm_smul, Real.norm_eq_abs] at hlip
        have hle : |valueObj Z (T ω + lam • Y ω) - valueObj Z (T ω + lam₀ • Y ω)| ≤
            B * |lam - lam₀| :=
          hlip.trans (mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (abs_nonneg _) hω) hB)
        simp only [S, slope_def_field, Real.norm_eq_abs, abs_div]
        exact (div_le_div_of_nonneg_right hle (abs_nonneg (lam - lam₀))).trans_eq
          (mul_div_cancel_right₀ B (abs_ne_zero.2 hne))
    · filter_upwards [hu] with ω hω
      exact (hasDerivAt_valueObj_line_at hZ.2.1 hπ (T ω) (Y ω) lam₀ hω).tendsto_slope
  rw [hasDerivAt_iff_tendsto_slope]
  exact hS_tend.congr fun lam ↦ hS_int lam

/-- Expected PGB approximation error equals the backward finite-difference error of
`H(λ) = E[V(T + λ Y)]` at `λ = 0`. -/
theorem expected_pgbLoss_sub_trueDecisionLoss_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hZ : HasBoundedFeasibleSet Z B) {h : ℝ} (hh : 0 < h)
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY_meas : Measurable Y)
    (hY_bnd : HasUnitBoundedResponse μ Y) {T : Ω → EuclideanSpace ℝ (Fin d)}
    (hT_meas : Measurable T) (hT_int : Integrable (fun ω ↦ valueObj Z (T ω)) μ)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hπ : IsPlugInPolicy Z π)
    (hπ_meas : Measurable π) :
    let H : ℝ → ℝ := fun lam ↦ ∫ ω, valueObj Z (T ω + lam • Y ω) ∂μ
    ∫ ω, (pgbLoss Z h (T ω) (Y ω) - trueDecisionLoss π (T ω) (Y ω)) ∂μ =
      (H 0 - H (-h)) / h - ∫ ω, trueDecisionLoss π (T ω) (Y ω) ∂μ := by
  intro H
  have hT_int0 : Integrable (fun ω ↦ valueObj Z (T ω + (0 : ℝ) • Y ω)) μ := by
    simpa only [zero_smul, add_zero] using hT_int
  have hV_sub : Integrable (fun ω ↦ valueObj Z (T ω - h • Y ω)) μ := by
    simpa only [sub_eq_add_neg, neg_smul] using
      integrable_valueObj_shift_of_integrable hZ hY_meas hY_bnd hT_meas hT_int0 (-h)
  have hpgb_meas : AEStronglyMeasurable (fun ω ↦ pgbLoss Z h (T ω) (Y ω)) μ := by
    have hVcont := continuous_valueObj hZ.1 hZ.2.1
    have h1 : Measurable (fun ω ↦ valueObj Z (T ω)) := hVcont.measurable.comp hT_meas
    have h2 : Measurable (fun ω ↦ valueObj Z (T ω - h • Y ω)) :=
      hVcont.measurable.comp (hT_meas.sub (hY_meas.const_smul h))
    exact ((h1.sub h2).div_const h).aestronglyMeasurable
  have hpgb_int : Integrable (fun ω ↦ pgbLoss Z h (T ω) (Y ω)) μ := by
    refine Integrable.of_bound hpgb_meas B ?_
    filter_upwards [hY_bnd] with ω hω
    simpa only [Real.norm_eq_abs] using abs_pgbLoss_le_of_norm_le_one hZ hh (T ω) hω
  have hloss_meas : AEStronglyMeasurable (fun ω ↦ trueDecisionLoss π (T ω) (Y ω)) μ :=
    (continuous_inner.measurable.comp
      (hY_meas.prodMk (hπ_meas.comp hT_meas))).aestronglyMeasurable
  have hloss_int : Integrable (fun ω ↦ trueDecisionLoss π (T ω) (Y ω)) μ := by
    refine Integrable.of_bound hloss_meas B ?_
    filter_upwards [hY_bnd] with ω hω
    rw [Real.norm_eq_abs, trueDecisionLoss_apply]
    have hcs := abs_real_inner_le_norm (Y ω) (π (T ω))
    have hπb : ‖π (T ω)‖ ≤ B := hZ.2.2.2 _ (hπ (T ω)).1
    exact hcs.trans ((mul_le_mul hω hπb (norm_nonneg _) zero_le_one).trans_eq (one_mul B))
  rw [integral_sub hpgb_int hloss_int]
  have hpgb_eq : ∫ ω, pgbLoss Z h (T ω) (Y ω) ∂μ = (H 0 - H (-h)) / h := by
    have hfun : (fun ω ↦ pgbLoss Z h (T ω) (Y ω)) =
        fun ω ↦ (valueObj Z (T ω) - valueObj Z (T ω - h • Y ω)) / h :=
      funext fun ω ↦ pgbLoss_apply Z h (T ω) (Y ω)
    rw [hfun, integral_div, integral_sub hT_int hV_sub]
    simp only [H, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg]
  rw [hpgb_eq]

/-- Backward finite-difference error bound: if `H` has derivative `H'` on `[λ - h, λ]` and `H'`
is `β`-Lipschitz on `[λ - h, λ]`, then `|H'(λ) - (H(λ) - H(λ - h)) / h| ≤ β * h`. -/
theorem abs_deriv_sub_backwardDiff_le {H H' : ℝ → ℝ} {lam h β : ℝ} (hh : 0 < h)
    (hdiff : ∀ x ∈ Set.Icc (lam - h) lam, HasDerivAt H (H' x) x)
    (hsmooth : ∀ x ∈ Set.Icc (lam - h) lam, ∀ y ∈ Set.Icc (lam - h) lam,
      |H' x - H' y| ≤ β * |x - y|) :
    |H' lam - (H lam - H (lam - h)) / h| ≤ β * h := by
  have hlt : lam - h < lam := sub_lt_self lam hh
  have hcont : ContinuousOn H (Set.Icc (lam - h) lam) := fun x hx ↦
    (hdiff x hx).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo (lam - h) lam, HasDerivAt H (H' x) x := fun x hx ↦
    hdiff x (Set.Ioo_subset_Icc_self hx)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope H H' hlt hcont hderiv
  have hslope : (H lam - H (lam - h)) / h = H' c := by
    have hden : lam - (lam - h) = h := by ring
    calc (H lam - H (lam - h)) / h = (H lam - H (lam - h)) / (lam - (lam - h)) := by rw [hden]
      _ = H' c := hc_eq.symm
  have hlam_mem : lam ∈ Set.Icc (lam - h) lam := ⟨hlt.le, le_rfl⟩
  have hlo_mem : lam - h ∈ Set.Icc (lam - h) lam := ⟨le_rfl, hlt.le⟩
  have hc_icc : c ∈ Set.Icc (lam - h) lam := Set.Ioo_subset_Icc_self hc_mem
  have hβ_nonneg : 0 ≤ β := by
    have h0 := hsmooth lam hlam_mem (lam - h) hlo_mem
    have hdiff_abs : |lam - (lam - h)| = h := by
      rw [show lam - (lam - h) = h by ring, abs_of_pos hh]
    rw [hdiff_abs] at h0
    nlinarith [abs_nonneg (H' lam - H' (lam - h))]
  have hdist : |lam - c| ≤ h := by
    rw [abs_of_nonneg (sub_nonneg.2 hc_mem.2.le)]
    linarith [hc_mem.1]
  rw [hslope]
  exact (hsmooth lam hlam_mem c hc_icc).trans (mul_le_mul_of_nonneg_left hdist hβ_nonneg)

end SmoothObjective

/-! ### Solution stability, Lipschitz log conditional density, and expected approximation error -/

section BiasAndApproximationError

/-- Pointwise solution stability upper-bounds the PGB approximation gap: for any compact `Z`,
`0 < h`, plug-in policy `π`, and vectors `t y : ℝ^d`,
`0 ≤ pgbLoss Z h t y - trueDecisionLoss π t y ≤ ⟪y, π (t - h • y) - π t⟫`. -/
theorem pgbLoss_sub_trueDecisionLoss_le {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    (hZc : IsCompact Z) {h : ℝ} (hh : 0 < h)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hπ : IsPlugInPolicy Z π)
    (t y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ pgbLoss Z h t y - trueDecisionLoss π t y ∧
      pgbLoss Z h t y - trueDecisionLoss π t y ≤ ⟪y, π (t - h • y) - π t⟫ := by
  have hlow : 0 ≤ pgbLoss Z h t y - trueDecisionLoss π t y :=
    sub_nonneg.2 (trueDecisionLoss_le_pgbLoss hZc hh hπ t y)
  refine ⟨hlow, ?_⟩
  have hVt : valueObj Z t ≤ ⟪t, π (t - h • y)⟫ := valueObj_le hZc t (hπ (t - h • y)).1
  have hVsub : valueObj Z (t - h • y) = ⟪t - h • y, π (t - h • y)⟫ :=
    valueObj_eq_inner_of_isPlugInPolicy hπ (t - h • y)
  have hVdiff : valueObj Z t - valueObj Z (t - h • y) ≤ h * ⟪y, π (t - h • y)⟫ := by
    rw [hVsub]
    have hinner : ⟪t, π (t - h • y)⟫ - ⟪t - h • y, π (t - h • y)⟫ =
        h * ⟪y, π (t - h • y)⟫ := by
      rw [inner_sub_left, real_inner_smul_left]; ring
    linarith
  have hpgb_le : pgbLoss Z h t y ≤ ⟪y, π (t - h • y)⟫ := by
    rw [pgbLoss_apply, div_le_iff₀ hh]
    linarith
  have hsub_inner : ⟪y, π (t - h • y)⟫ - ⟪y, π t⟫ = ⟪y, π (t - h • y) - π t⟫ :=
    (inner_sub_right y (π (t - h • y)) (π t)).symm
  rw [trueDecisionLoss_apply, ← hsub_inner]
  linarith

/-- Strictly positive function `g : ℝ^d → ℝ` whose logarithm `t ↦ Real.log (g t)` is globally
`L`-Lipschitz (`L > 0`). -/
def IsLipschitzLogDensity {d : ℕ} (L : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < L ∧ (∀ t, 0 < g t) ∧ ∀ t t', |Real.log (g t) - Real.log (g t')| ≤ L * ‖t - t'‖

@[simp, grind =]
theorem isLipschitzLogDensity_iff {d : ℕ} (L : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLipschitzLogDensity L g ↔
      0 < L ∧ (∀ t, 0 < g t) ∧ ∀ t t', |Real.log (g t) - Real.log (g t')| ≤ L * ‖t - t'‖ :=
  Iff.rfl

/-- Every function satisfying `IsLipschitzLogDensity L g` is continuous. -/
theorem IsLipschitzLogDensity.continuous {d : ℕ} {L : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IsLipschitzLogDensity L g) : Continuous g := by
  have hL : 0 < L := hg.1
  let K : NNReal := ⟨L, hL.le⟩
  have hlog_lip : LipschitzWith K (fun t ↦ Real.log (g t)) :=
    LipschitzWith.of_dist_le_mul fun t t' ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact hg.2.2 t t'
  have hexp : g = fun t ↦ Real.exp (Real.log (g t)) :=
    funext fun t ↦ (Real.exp_log (hg.2.1 t)).symm
  rw [hexp]
  exact Real.continuous_exp.comp hlog_lip.continuous

/-- Every function satisfying `IsLipschitzLogDensity L g` is Borel measurable. -/
theorem IsLipschitzLogDensity.measurable {d : ℕ} {L : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IsLipschitzLogDensity L g) : Measurable g :=
  hg.continuous.measurable

/-- Smoothness condition on conditional densities: `0 < L`, and for every predictor `f ∈ ℱ`, the
conditional distribution of `f(X)` given `Y` (`ProbabilityTheory.condDistrib (f ∘ X) Y μ`) admits a
Lebesgue density `g y` satisfying `IsLipschitzLogDensity L (g y)` for `(μ.map Y)`-almost every `y`.
-/
def HasLipschitzLogCondDensity {Ω α : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → α) (Y : Ω → EuclideanSpace ℝ (Fin d))
    (ℱ : Set (α → EuclideanSpace ℝ (Fin d))) (L : ℝ) : Prop :=
  0 < L ∧ ∀ f ∈ ℱ, ∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
    ∀ᵐ y ∂(μ.map Y), IsLipschitzLogDensity L (g y) ∧
      ProbabilityTheory.condDistrib (fun ω ↦ f (X ω)) Y μ y =
        (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
          (fun t ↦ ENNReal.ofReal (g y t))

@[simp, grind =]
theorem hasLipschitzLogCondDensity_iff {Ω α : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → α) (Y : Ω → EuclideanSpace ℝ (Fin d))
    (ℱ : Set (α → EuclideanSpace ℝ (Fin d))) (L : ℝ) :
    HasLipschitzLogCondDensity μ X Y ℱ L ↔
      0 < L ∧ ∀ f ∈ ℱ, ∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
        ∀ᵐ y ∂(μ.map Y), IsLipschitzLogDensity L (g y) ∧
          ProbabilityTheory.condDistrib (fun ω ↦ f (X ω)) Y μ y =
            (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
              (fun t ↦ ENNReal.ofReal (g y t)) := Iff.rfl

/-- Restricting a predictor class preserves `HasLipschitzLogCondDensity`. -/
theorem HasLipschitzLogCondDensity.mono {Ω α : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → EuclideanSpace ℝ (Fin d)}
    {ℱ 𝒢 : Set (α → EuclideanSpace ℝ (Fin d))} {L : ℝ} (hsub : ℱ ⊆ 𝒢)
    (h : HasLipschitzLogCondDensity μ X Y 𝒢 L) :
    HasLipschitzLogCondDensity μ X Y ℱ L := ⟨h.1, fun f hf ↦ h.2 f (hsub hf)⟩

/-- Density-ratio bound: if `g` has positive `L`-Lipschitz log-density and `‖t - t'‖ ≤ 1 / L`,
then `|g t' / g t - 1| ≤ (exp 1 - 1) * L * ‖t - t'‖`. -/
theorem abs_density_ratio_sub_one_le {d : ℕ} {L : ℝ} (hL : 0 < L)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_pos : ∀ t, 0 < g t)
    (hg_lip : ∀ t t', |Real.log (g t) - Real.log (g t')| ≤ L * ‖t - t'‖)
    {t t' : EuclideanSpace ℝ (Fin d)} (htt' : ‖t - t'‖ ≤ 1 / L) :
    |g t' / g t - 1| ≤ (Real.exp 1 - 1) * L * ‖t - t'‖ := by
  have hx_nonneg : 0 ≤ L * ‖t - t'‖ := mul_nonneg hL.le (norm_nonneg _)
  have hx_le_one : L * ‖t - t'‖ ≤ 1 := by
    calc L * ‖t - t'‖ ≤ L * (1 / L) := mul_le_mul_of_nonneg_left htt' hL.le
      _ = 1 := mul_one_div_cancel hL.ne'
  have hratio_eq : g t' / g t = Real.exp (Real.log (g t') - Real.log (g t)) := by
    rw [Real.exp_sub, Real.exp_log (hg_pos t'), Real.exp_log (hg_pos t)]
  have hlog_abs : |Real.log (g t') - Real.log (g t)| ≤ L * ‖t - t'‖ := by
    simpa only [norm_sub_rev] using hg_lip t' t
  have hlog_bounds := abs_le.1 hlog_abs
  have hexp_conv : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → Real.exp x ≤ 1 + (Real.exp 1 - 1) * x :=
    fun x hx0 hx1 ↦ by
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
        (sub_nonneg.2 hx1) hx0 (by ring)
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
      linarith
  have hupper : g t' / g t - 1 ≤ (Real.exp 1 - 1) * L * ‖t - t'‖ := by
    rw [hratio_eq]
    have h1 := Real.exp_le_exp.2 hlog_bounds.2
    have h2 := hexp_conv (L * ‖t - t'‖) hx_nonneg hx_le_one
    linarith
  have hexp1_ge : 1 ≤ Real.exp 1 - 1 := by linarith [Real.exp_one_gt_d9]
  have hlower : -((Real.exp 1 - 1) * L * ‖t - t'‖) ≤ g t' / g t - 1 := by
    rw [hratio_eq]
    have h1 := Real.exp_le_exp.2 hlog_bounds.1
    have h2 := Real.add_one_le_exp (-(L * ‖t - t'‖))
    have h3 : L * ‖t - t'‖ ≤ (Real.exp 1 - 1) * (L * ‖t - t'‖) :=
      le_mul_of_one_le_left hx_nonneg hexp1_ge
    linarith
  exact abs_le.2 ⟨hlower, hupper⟩

private lemma volume_euclideanSpace_measurePreserving_add_right {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (fun t : EuclideanSpace ℝ (Fin d) ↦ t + v) volume volume := by
  have heq : (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.addHaar :=
    (EuclideanSpace.basisFun (Fin d) ℝ).addHaar_eq_volume.symm
  rw [heq]
  exact measurePreserving_add_right _ v

private lemma inner_sub_pi_cond_le {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hZ : HasBoundedFeasibleSet Z B) {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hπ : IsPlugInPolicy Z π) (hπ_meas : Measurable π) {h L : ℝ} (hh : 0 ≤ h) (hL : 0 < L)
    (hhL : h ≤ 1 / L) {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ 1)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IsLipschitzLogDensity L g)
    (hcond_prob : IsProbabilityMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
      (fun t ↦ ENNReal.ofReal (g t)))) :
    ∫ t, ⟪y, π (t - h • y) - π t⟫ ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
      (fun t ↦ ENNReal.ofReal (g t))) ≤ (Real.exp 1 - 1) * B * L * h := by
  have hB : 0 < B := hZ.2.2.1
  let vol : Measure (EuclideanSpace ℝ (Fin d)) := volume
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := vol.withDensity (fun t ↦ ENNReal.ofReal (g t))
  have hg_aemeas : AEMeasurable g vol := hg.measurable.aemeasurable
  have hg_nonneg : 0 ≤ᵐ[vol] g := Eventually.of_forall fun t ↦ (hg.2.1 t).le
  have hg_int : Integrable g vol :=
    TauCeti.Probability.integrable_of_eq_withDensity (μ := vol) (ν := ν) rfl hg_aemeas hg_nonneg
  have hg_integral_one : ∫ t, g t ∂vol = 1 := by
    have h1 := TauCeti.Probability.integral_withDensity_ofReal (μ := vol) (ρ := g)
      hg_aemeas hg_nonneg (fun _ ↦ (1 : ℝ))
    have hν1 : ∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂ν = 1 := by
      rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
    simpa only [ν, smul_eq_mul, mul_one, hν1] using h1.symm
  have hπ_bnd : ∀ t, |⟪y, π t⟫| ≤ B := fun t ↦
    (abs_real_inner_le_norm y (π t)).trans
      ((mul_le_mul hy (hZ.2.2.2 _ (hπ t).1) (norm_nonneg _) zero_le_one).trans_eq (one_mul B))
  have hπ_meas_in : Measurable (fun t ↦ ⟪y, π t⟫) :=
    continuous_inner.measurable.comp (measurable_const.prodMk hπ_meas)
  have hπ_shift_meas_in : Measurable (fun t ↦ ⟪y, π (t - h • y)⟫) :=
    hπ_meas_in.comp (measurable_id.sub measurable_const)
  have hg_prod_int : Integrable (fun t ↦ g t * ⟪y, π t⟫) vol := by
    refine Integrable.mono' (hg_int.const_mul B)
      (hg.measurable.mul hπ_meas_in).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hg.2.1 t)]
    exact (mul_le_mul_of_nonneg_left (hπ_bnd t) (hg.2.1 t).le).trans_eq (mul_comm _ B)
  have hg_shift_prod_int : Integrable (fun t ↦ g t * ⟪y, π (t - h • y)⟫) vol := by
    refine Integrable.mono' (hg_int.const_mul B)
      (hg.measurable.mul hπ_shift_meas_in).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hg.2.1 t)]
    exact (mul_le_mul_of_nonneg_left (hπ_bnd (t - h • y)) (hg.2.1 t).le).trans_eq (mul_comm _ B)
  have hmp_eq : MeasurePreserving (MeasurableEquiv.addRight (h • y)) vol vol :=
    ⟨(MeasurableEquiv.addRight (h • y)).measurable,
      (volume_euclideanSpace_measurePreserving_add_right (h • y)).map_eq⟩
  have hshift_eq : ∫ t, g t * ⟪y, π (t - h • y)⟫ ∂vol =
      ∫ t, g (t + h • y) * ⟪y, π t⟫ ∂vol := by
    have hcomp := hmp_eq.integral_comp' (fun t ↦ g t * ⟪y, π (t - h • y)⟫)
    simpa only [MeasurableEquiv.coe_addRight, add_sub_cancel_right] using hcomp.symm
  have hshift_int : Integrable (fun t ↦ g (t + h • y) * ⟪y, π t⟫) vol := by
    have hint := (hmp_eq.integrable_comp_emb
      (MeasurableEquiv.addRight (h • y)).measurableEmbedding).2 hg_shift_prod_int
    simpa only [Function.comp_def, MeasurableEquiv.coe_addRight, add_sub_cancel_right] using hint
  have hdiff_eq : ∫ t, ⟪y, π (t - h • y) - π t⟫ ∂ν =
      ∫ t, (g (t + h • y) - g t) * ⟪y, π t⟫ ∂vol := by
    have hden := TauCeti.Probability.integral_withDensity_ofReal (μ := vol) (ρ := g)
      hg_aemeas hg_nonneg (fun t ↦ ⟪y, π (t - h • y) - π t⟫)
    simp only [smul_eq_mul] at hden
    have hsplit : (fun t ↦ g t * ⟪y, π (t - h • y) - π t⟫) =
        fun t ↦ g t * ⟪y, π (t - h • y)⟫ - g t * ⟪y, π t⟫ := funext fun t ↦ by
      rw [inner_sub_right, mul_sub]
    rw [hden, hsplit, integral_sub hg_shift_prod_int hg_prod_int, hshift_eq,
      ← integral_sub hshift_int hg_prod_int]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    ring
  have hrhs_bound : ∀ t, (g (t + h • y) - g t) * ⟪y, π t⟫ ≤
      ((Real.exp 1 - 1) * B * L * h) * g t := fun t ↦ by
    have hnorm_diff : ‖t - (t + h • y)‖ ≤ 1 / L := by
      have hle : h * ‖y‖ ≤ h := mul_le_of_le_one_right hh hy
      rw [show t - (t + h • y) = -(h • y) by abel, norm_neg, norm_smul, Real.norm_of_nonneg hh]
      exact hle.trans hhL
    have hrat := abs_density_ratio_sub_one_le hL hg.2.1 hg.2.2 hnorm_diff
    rw [show t - (t + h • y) = -(h • y) by abel, norm_neg, norm_smul, Real.norm_of_nonneg hh]
      at hrat
    have hgt := hg.2.1 t
    have habs_sub : |g (t + h • y) - g t| = g t * |g (t + h • y) / g t - 1| := by
      calc |g (t + h • y) - g t|
          = |g t * (g (t + h • y) / g t - 1)| := by congr 1; field_simp [hgt.ne']
        _ = |g t| * |g (t + h • y) / g t - 1| := abs_mul _ _
        _ = g t * |g (t + h • y) / g t - 1| := by rw [abs_of_pos hgt]
    have hexp_pos : 0 ≤ Real.exp 1 - 1 := by linarith [Real.exp_one_gt_d9]
    calc (g (t + h • y) - g t) * ⟪y, π t⟫
        ≤ |g (t + h • y) - g t| * |⟪y, π t⟫| :=
            (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ (g t * ((Real.exp 1 - 1) * L * (h * ‖y‖))) * B := by
            rw [habs_sub]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hrat hgt.le) (hπ_bnd t)
              (abs_nonneg _) (mul_nonneg hgt.le (mul_nonneg (mul_nonneg hexp_pos hL.le)
                (mul_nonneg hh (norm_nonneg _))))
      _ ≤ (g t * ((Real.exp 1 - 1) * L * h)) * B := by
            have hny : h * ‖y‖ ≤ h := mul_le_of_le_one_right hh hy
            gcongr
      _ = ((Real.exp 1 - 1) * B * L * h) * g t := by ring
  have hsub_int : Integrable (fun t ↦ (g (t + h • y) - g t) * ⟪y, π t⟫) vol := by
    have heq : (fun t ↦ (g (t + h • y) - g t) * ⟪y, π t⟫) =
        fun t ↦ g (t + h • y) * ⟪y, π t⟫ - g t * ⟪y, π t⟫ := funext fun t ↦ sub_mul _ _ _
    exact heq ▸ hshift_int.sub hg_prod_int
  rw [hdiff_eq]
  calc ∫ t, (g (t + h • y) - g t) * ⟪y, π t⟫ ∂vol
      ≤ ∫ t, ((Real.exp 1 - 1) * B * L * h) * g t ∂vol :=
        integral_mono hsub_int (hg_int.const_mul ((Real.exp 1 - 1) * B * L * h)) hrhs_bound
    _ = ((Real.exp 1 - 1) * B * L * h) * ∫ t, g t ∂vol := integral_const_mul _ _
    _ = (Real.exp 1 - 1) * B * L * h := by rw [hg_integral_one, mul_one]

/-- Solution-stability expectation bound: under bounded `Z`, a.e. unit-bounded `Y`, and
`L`-Lipschitz log conditional density of `f(X) ∣ Y`, when `0 < h < 1 / L`,
`E[⟪Y ω, π (f (X ω) - h • Y ω) - π (f (X ω))⟫] ≤ (exp 1 - 1) * B * L * h`. -/
theorem integral_inner_sub_pi_le {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ} (hZ : HasBoundedFeasibleSet Z B)
    {X : Ω → α} (hX_meas : Measurable X) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y) (hY_bnd : HasUnitBoundedResponse μ Y)
    {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} {L : ℝ}
    (hcond : HasLipschitzLogCondDensity μ X Y ℱ L)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hπ : IsPlugInPolicy Z π)
    (hπ_meas : Measurable π) {f : α → EuclideanSpace ℝ (Fin d)} (hf : f ∈ ℱ)
    (hf_meas : Measurable f) {h : ℝ} (hh : 0 < h) (hhL : h < 1 / L) :
    ∫ ω, ⟪Y ω, π (f (X ω) - h • Y ω) - π (f (X ω))⟫ ∂μ ≤
      (Real.exp 1 - 1) * B * L * h := by
  have hB : 0 < B := hZ.2.2.1
  let T : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ f (X ω)
  have hT_meas : Measurable T := hf_meas.comp hX_meas
  let stab : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ ⟪p.1, π (p.2 - h • p.1) - π p.2⟫
  have hstab_meas : Measurable stab := by
    have hp1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1) :=
      measurable_fst
    have hp2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.2) :=
      measurable_snd
    exact continuous_inner.measurable.comp
      (hp1.prodMk ((hπ_meas.comp (hp2.sub (hp1.const_smul h))).sub (hπ_meas.comp hp2)))
  have hstab_omega_int : Integrable (fun ω ↦ stab (Y ω, T ω)) μ := by
    refine Integrable.of_bound (hstab_meas.comp (hY_meas.prodMk hT_meas)).aestronglyMeasurable
      (2 * B) ?_
    filter_upwards [hY_bnd] with ω hω
    rw [Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm (Y ω) (π (T ω - h • Y ω) - π (T ω))
    have h1 := hZ.2.2.2 _ (hπ (T ω - h • Y ω)).1
    have h2 := hZ.2.2.2 _ (hπ (T ω)).1
    have hsub_norm : ‖π (T ω - h • Y ω) - π (T ω)‖ ≤ 2 * B :=
      (norm_sub_le _ _).trans (by linarith)
    change |⟪Y ω, π (T ω - h • Y ω) - π (T ω)⟫| ≤ 2 * B
    exact hcs.trans ((mul_le_mul hω hsub_norm (norm_nonneg _) zero_le_one).trans_eq
      (one_mul (2 * B)))
  let κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    ProbabilityTheory.condDistrib T Y μ
  have hcomp : μ.map (fun ω ↦ (Y ω, T ω)) = (μ.map Y) ⊗ₘ κ :=
    (ProbabilityTheory.compProd_map_condDistrib hY_meas.aemeasurable hT_meas.aemeasurable).symm
  have hstab_prod_int : Integrable stab ((μ.map Y) ⊗ₘ κ) := by
    rw [← hcomp]
    exact (integrable_map_measure hstab_meas.aestronglyMeasurable
      (hY_meas.prodMk hT_meas).aemeasurable).2 hstab_omega_int
  have hstab_eq : ∫ ω, stab (Y ω, T ω) ∂μ = ∫ y, (∫ t, stab (y, t) ∂κ y) ∂(μ.map Y) := by
    rw [← integral_map (hY_meas.prodMk hT_meas).aemeasurable hstab_meas.aestronglyMeasurable,
      hcomp, Measure.integral_compProd hstab_prod_int]
  have : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY_meas.aemeasurable).2 inferInstance
  obtain ⟨g, hg⟩ := hcond.2 f hf
  have hy_bnd_map : ∀ᵐ y ∂(μ.map Y), ‖y‖ ≤ 1 :=
    (ae_map_iff hY_meas.aemeasurable (measurableSet_le measurable_norm measurable_const)).2 hY_bnd
  have hinner_int_map : Integrable (fun y ↦ ∫ t, stab (y, t) ∂κ y) (μ.map Y) :=
    hstab_prod_int.integral_compProd
  have hinner_ae : ∀ᵐ y ∂(μ.map Y), ∫ t, stab (y, t) ∂κ y ≤ (Real.exp 1 - 1) * B * L * h := by
    filter_upwards [hg, hy_bnd_map] with y ⟨hgy, hκy⟩ hy1
    have hprob : IsProbabilityMeasure
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
          (fun t ↦ ENNReal.ofReal (g y t))) := by
      rw [← hκy]; infer_instance
    rw [hκy]
    exact inner_sub_pi_cond_le hZ hπ hπ_meas hh.le hcond.1 hhL.le hy1 hgy hprob
  have houter : ∫ y, (∫ t, stab (y, t) ∂κ y) ∂(μ.map Y) ≤ (Real.exp 1 - 1) * B * L * h := by
    have hconst : ∫ _ : EuclideanSpace ℝ (Fin d), ((Real.exp 1 - 1) * B * L * h) ∂(μ.map Y) =
        (Real.exp 1 - 1) * B * L * h := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact (integral_mono_ae hinner_int_map (integrable_const _) hinner_ae).trans_eq hconst
  exact hstab_eq.trans_le houter

/-- Expected PGB approximation-error bound: for any `f ∈ ℱ`, under bounded `Z`, a.e. unit-bounded
`Y`, and `L`-Lipschitz log conditional density of `f(X) ∣ Y`, when `0 < h` and `h < 1 / L`,
`0 ≤ E[pgbLoss Z h (f (X ω)) (Y ω) - trueDecisionLoss π (f (X ω)) (Y ω)]` and
`E[pgbLoss Z h (f (X ω)) (Y ω) - trueDecisionLoss π (f (X ω)) (Y ω)] ≤`
`(exp 1 - 1) * B * L * h`. -/
theorem integral_pgbLoss_sub_trueDecisionLoss_le {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ} (hZ : HasBoundedFeasibleSet Z B)
    {X : Ω → α} (hX_meas : Measurable X) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y) (hY_bnd : HasUnitBoundedResponse μ Y)
    {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} {L : ℝ}
    (hcond : HasLipschitzLogCondDensity μ X Y ℱ L)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hπ : IsPlugInPolicy Z π)
    (hπ_meas : Measurable π) {f : α → EuclideanSpace ℝ (Fin d)} (hf : f ∈ ℱ)
    (hf_meas : Measurable f) {h : ℝ} (hh : 0 < h) (hhL : h < 1 / L) :
    0 ≤ ∫ ω, (pgbLoss Z h (f (X ω)) (Y ω) - trueDecisionLoss π (f (X ω)) (Y ω)) ∂μ ∧
      ∫ ω, (pgbLoss Z h (f (X ω)) (Y ω) - trueDecisionLoss π (f (X ω)) (Y ω)) ∂μ ≤
        (Real.exp 1 - 1) * B * L * h := by
  have hB : 0 < B := hZ.2.2.1
  let T : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ f (X ω)
  have hT_meas : Measurable T := hf_meas.comp hX_meas
  let diff : Ω → ℝ := fun ω ↦ pgbLoss Z h (T ω) (Y ω) - trueDecisionLoss π (T ω) (Y ω)
  let stab : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ ⟪p.1, π (p.2 - h • p.1) - π p.2⟫
  have hdiff_nn : ∀ ω, 0 ≤ diff ω := fun ω ↦
    (pgbLoss_sub_trueDecisionLoss_le hZ.2.1 hh hπ (T ω) (Y ω)).1
  have hdiff_le : ∀ ω, diff ω ≤ stab (Y ω, T ω) := fun ω ↦
    (pgbLoss_sub_trueDecisionLoss_le hZ.2.1 hh hπ (T ω) (Y ω)).2
  have hstab_meas : Measurable stab := by
    have hp1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1) :=
      measurable_fst
    have hp2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.2) :=
      measurable_snd
    exact continuous_inner.measurable.comp
      (hp1.prodMk ((hπ_meas.comp (hp2.sub (hp1.const_smul h))).sub (hπ_meas.comp hp2)))
  have hstab_omega_int : Integrable (fun ω ↦ stab (Y ω, T ω)) μ := by
    refine Integrable.of_bound (hstab_meas.comp (hY_meas.prodMk hT_meas)).aestronglyMeasurable
      (2 * B) ?_
    filter_upwards [hY_bnd] with ω hω
    rw [Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm (Y ω) (π (T ω - h • Y ω) - π (T ω))
    have h1 := hZ.2.2.2 _ (hπ (T ω - h • Y ω)).1
    have h2 := hZ.2.2.2 _ (hπ (T ω)).1
    have hsub_norm : ‖π (T ω - h • Y ω) - π (T ω)‖ ≤ 2 * B :=
      (norm_sub_le _ _).trans (by linarith)
    change |⟪Y ω, π (T ω - h • Y ω) - π (T ω)⟫| ≤ 2 * B
    exact hcs.trans ((mul_le_mul hω hsub_norm (norm_nonneg _) zero_le_one).trans_eq
      (one_mul (2 * B)))
  have hVcont := continuous_valueObj hZ.1 hZ.2.1
  have hdiff_meas : Measurable diff := by
    have hp : Measurable (fun ω ↦ pgbLoss Z h (T ω) (Y ω)) :=
      ((hVcont.measurable.comp hT_meas).sub
        (hVcont.measurable.comp (hT_meas.sub (hY_meas.const_smul h)))).div_const h
    have hl : Measurable (fun ω ↦ trueDecisionLoss π (T ω) (Y ω)) :=
      continuous_inner.measurable.comp (hY_meas.prodMk (hπ_meas.comp hT_meas))
    exact hp.sub hl
  have hdiff_int : Integrable diff μ := by
    refine Integrable.of_bound hdiff_meas.aestronglyMeasurable (2 * B) ?_
    filter_upwards [hY_bnd] with ω hω
    rw [Real.norm_eq_abs]
    have h1 := abs_pgbLoss_le_of_norm_le_one hZ hh (T ω) hω
    have h2 : |trueDecisionLoss π (T ω) (Y ω)| ≤ B := by
      rw [trueDecisionLoss_apply]
      exact (abs_real_inner_le_norm (Y ω) (π (T ω))).trans
        ((mul_le_mul hω (hZ.2.2.2 _ (hπ (T ω)).1) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul B))
    exact (abs_sub _ _).trans (by linarith)
  refine ⟨integral_nonneg hdiff_nn, ?_⟩
  have hstep1 : ∫ ω, diff ω ∂μ ≤ ∫ ω, stab (Y ω, T ω) ∂μ :=
    integral_mono hdiff_int hstab_omega_int hdiff_le
  exact hstep1.trans
    (integral_inner_sub_pi_le hZ hX_meas hY_meas hY_bnd hcond hπ hπ_meas hf hf_meas hh hhL)

/-- Absolute difference bound between expected PGB surrogate loss and expected downstream decision
loss:
`|E[pgbLoss Z h (f (X ω)) (Y ω)] - E[trueDecisionLoss π (f (X ω)) (Y ω)]| ≤`
`(exp 1 - 1) * B * L * h`. -/
theorem abs_integral_pgbLoss_sub_trueDecisionLoss_le {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ} (hZ : HasBoundedFeasibleSet Z B)
    {X : Ω → α} (hX_meas : Measurable X) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y) (hY_bnd : HasUnitBoundedResponse μ Y)
    {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} {L : ℝ}
    (hcond : HasLipschitzLogCondDensity μ X Y ℱ L)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hπ : IsPlugInPolicy Z π)
    (hπ_meas : Measurable π) {f : α → EuclideanSpace ℝ (Fin d)} (hf : f ∈ ℱ)
    (hf_meas : Measurable f) {h : ℝ} (hh : 0 < h) (hhL : h < 1 / L) :
    |∫ ω, pgbLoss Z h (f (X ω)) (Y ω) ∂μ - ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ| ≤
      (Real.exp 1 - 1) * B * L * h := by
  have hB : 0 < B := hZ.2.2.1
  have hVcont := continuous_valueObj hZ.1 hZ.2.1
  have hT_meas : Measurable (fun ω ↦ f (X ω)) := hf_meas.comp hX_meas
  have hpgb_meas : AEStronglyMeasurable (fun ω ↦ pgbLoss Z h (f (X ω)) (Y ω)) μ :=
    (((hVcont.measurable.comp hT_meas).sub
      (hVcont.measurable.comp (hT_meas.sub (hY_meas.const_smul h)))).div_const
      h).aestronglyMeasurable
  have hpgb_int : Integrable (fun ω ↦ pgbLoss Z h (f (X ω)) (Y ω)) μ := by
    refine Integrable.of_bound hpgb_meas B ?_
    filter_upwards [hY_bnd] with ω hω
    simpa only [Real.norm_eq_abs] using abs_pgbLoss_le_of_norm_le_one hZ hh (f (X ω)) hω
  have hloss_meas : AEStronglyMeasurable
      (fun ω ↦ trueDecisionLoss π (f (X ω)) (Y ω)) μ :=
    (continuous_inner.measurable.comp
      (hY_meas.prodMk (hπ_meas.comp hT_meas))).aestronglyMeasurable
  have hloss_int : Integrable (fun ω ↦ trueDecisionLoss π (f (X ω)) (Y ω)) μ := by
    refine Integrable.of_bound hloss_meas B ?_
    filter_upwards [hY_bnd] with ω hω
    rw [Real.norm_eq_abs, trueDecisionLoss_apply]
    exact (abs_real_inner_le_norm (Y ω) (π (f (X ω)))).trans
      ((mul_le_mul hω (hZ.2.2.2 _ (hπ (f (X ω))).1) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul B))
  have ⟨hnn, hle⟩ := integral_pgbLoss_sub_trueDecisionLoss_le hZ hX_meas hY_meas hY_bnd hcond hπ
    hπ_meas hf hf_meas hh hhL
  rw [integral_sub hpgb_int hloss_int] at hnn hle
  rwa [abs_of_nonneg hnn]

/-- Pointwise finite-sample approximation-error bound: for fixed `f ∈ ℱ`, `0 < n`, `0 < h < 1 / L`,
and `0 < δ < 1 / 2`, with i.i.d. probability at least `1 - δ`,
`|((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) -`
`E[trueDecisionLoss π (f (X ω)) (Y ω)]| ≤ (exp 1 - 1) * B * L * h + 2 * B * √(log (1 / δ) / n)`.
-/
theorem measureReal_pointwise_pgbLoss_sub_trueDecisionLoss_le {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {d n : ℕ} (hn : 0 < n)
    {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ} (hZ : HasBoundedFeasibleSet Z B)
    {X : Ω → α} (hX_meas : Measurable X) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y) (hY_bnd : HasUnitBoundedResponse μ Y)
    {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} {L : ℝ}
    (hcond : HasLipschitzLogCondDensity μ X Y ℱ L)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hπ : IsPlugInPolicy Z π)
    (hπ_meas : Measurable π) {f : α → EuclideanSpace ℝ (Fin d)} (hf : f ∈ ℱ)
    (hf_meas : Measurable f) {h : ℝ} (hh : 0 < h) (hhL : h < 1 / L)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ).real
      {ωs : Fin n → Ω |
        |((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) -
          ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ| ≤
          (Real.exp 1 - 1) * B * L * h + 2 * B * √(Real.log (1 / δ) / (n : ℝ))} := by
  have hB : 0 < B := hZ.2.2.1
  let g : Ω → ℝ := fun ω ↦ pgbLoss Z h (f (X ω)) (Y ω)
  have hVcont := continuous_valueObj hZ.1 hZ.2.1
  have hT_meas : Measurable (fun ω ↦ f (X ω)) := hf_meas.comp hX_meas
  have hg_meas : Measurable g :=
    ((hVcont.measurable.comp hT_meas).sub
      (hVcont.measurable.comp (hT_meas.sub (hY_meas.const_smul h)))).div_const h
  have hg_bdd : ∀ᵐ ω ∂μ, g ω ∈ Set.Icc (-B) B := by
    filter_upwards [hY_bnd] with ω hω
    exact abs_le.1 (abs_pgbLoss_le_of_norm_le_one hZ hh (f (X ω)) hω)
  have hhoef :=
    ProbabilityTheory.measureReal_abs_empiricalExpectation_sub_integral_le_ge_hoeffding
      (P := μ) hn hg_meas (by linarith : -B ≤ B) hg_bdd hδ (by linarith)
  have hlog2 : Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by
    have h2_lt : 2 < 1 / δ := (lt_div_iff₀ hδ).2 (by linarith)
    rw [Real.log_div two_ne_zero hδ.ne', show Real.log (1 / δ) = -Real.log δ by
      rw [one_div, Real.log_inv]]
    linarith [Real.log_lt_log zero_lt_two h2_lt,
      show Real.log (1 / δ) = -Real.log δ by rw [one_div, Real.log_inv]]
  have hhoef_simp : (B - -B) * √(Real.log (2 / δ) / (2 * (n : ℝ))) ≤
      2 * B * √(Real.log (1 / δ) / (n : ℝ)) := by
    rw [show B - -B = 2 * B by ring]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [(by positivity : (0 : ℝ) < n)]
  have hbias := abs_integral_pgbLoss_sub_trueDecisionLoss_le hZ hX_meas hY_meas hY_bnd hcond hπ
    hπ_meas hf hf_meas hh hhL
  refine hhoef.trans (MeasureTheory.measureReal_mono fun ωs hωs ↦ ?_)
  simp only [Set.mem_ofPred_eq, ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]
    at hωs ⊢
  have htri := abs_add_le
    (((n : ℝ)⁻¹ * ∑ i, g (ωs i)) - ∫ ω, g ω ∂μ)
    (∫ ω, g ω ∂μ - ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ)
  have hsum_eq : (((n : ℝ)⁻¹ * ∑ i, g (ωs i)) - ∫ ω, g ω ∂μ) +
      (∫ ω, g ω ∂μ - ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ) =
      ((n : ℝ)⁻¹ * ∑ i, g (ωs i)) - ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ := by ring
  rw [hsum_eq] at htri
  exact htri.trans (by linarith)

end BiasAndApproximationError

end Papers.arxiv_2402_03256

end
