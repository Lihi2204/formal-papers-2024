module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Wang, Zifan Wang, Karl Henrik
   Johansson, Sandra Hirche, "Risk-averse learning with delayed feedback", arXiv:2409.16866
   (v3), https://arxiv.org/abs/2409.16866. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2409.16866/README.md.
-/

public import Papers.arxiv_2409_16866.Defs
public import PaperLib.Probability.Decision.ShortfallStability

import Mathlib.Probability.UniformOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CVaR Smoothing, Spherical Gradient Identity, and Estimator Bounds

This module establishes the analytical properties of Conditional Value-at-Risk (CVaR), its
ball-smoothed approximation on the shrunken domain $\mathcal{X}^\delta$, the Flaxman spherical
gradient and subgradient inequality requiring regularity only on $\mathcal{X}$, the shrunken
projection regret bridge, Kolmogorov–Smirnov stability of empirical CVaR gradient estimators, and
the polynomial batch-sampling sum bound for `arXiv:2409.16866v3`, under standard Lean axioms.

## Main declarations

- Value-at-Risk and boundedness (`varMeasure`, `varCost`, `varCost_le_cvarCost`, `abs_cvar_le`,
  `abs_cvarCost_le`, `abs_smoothedCvar_le`, `abs_empiricalCvar_le`): quantile Value-at-Risk
  wrapper, $\mathrm{VaR}_\alpha \le \mathrm{CVaR}_\alpha$ ordering, and uniform boundedness of
  population, smoothed, and empirical CVaR under bounded cost magnitude.
- Convexity (`convexOn_cvarCost`, `convexOn_smoothedCvar`): preservation of convexity from sample
  costs $J(\cdot, \xi)$ to $C(x)$ and $C^\delta(x)$ on $\mathcal{X}^\delta$.
- Lipschitz continuity (`lipschitzOnWith_cvarCost`, `lipschitzOnWith_smoothedCvar`,
  `abs_smoothedCvar_sub_cvarCost_le`): $L_0$-Lipschitz preservation and $\delta L_0$ smoothing bias
  on $\mathcal{X}^\delta$.
- Spherical gradient (`smoothedCvarGrad`, `smoothedCvarGrad_eq_twoPoint`,
  `norm_smoothedCvarGrad_le`, `smoothedCvar_sub_le_inner_smoothedCvarGrad`,
  `hasGradientAt_smoothedCvar_of_lipschitzWith`, `hasGradientAt_smoothedCvar_of_lipschitzOn`):
  two-point symmetry identity, $L_0$ gradient norm bound, Fréchet gradient identity, and
  first-order convexity inequality on $\mathcal{X}^\delta$ requiring regularity only on
  $\mathcal{X}$.
- Shrunken comparator mismatch (`cvarCost_shrunkenPoint_sub_le`,
  `smoothedCvar_shrunkenPoint_sub_le`, `cvarCost_add_smul_sub_le_smoothedCvar`,
  `cvarCost_twoPoint_avg_sub_le_smoothedCvar`): $(3 + D_x / r) \delta L_0$ regret reduction
  evaluating `cvarCost` exclusively inside $\mathcal{X}$.
- Estimator bounds (`abs_cvarMeasure_sub_le_of_Icc_zero`, `abs_cvarMeasure_sub_le_of_abs_le`,
  `abs_empiricalCvar_sub_cvar_le`, `norm_onePointGradEst_le`, `onePointGradEst_sub_true`,
  `twoPointGradEst_sub_true`, `norm_twoPointGradEst_le`, `norm_twoPointGradEst_common_le`) and
  polynomial sampling schedule (`polySamplingSchedule_pos`,
  `sum_inv_sqrt_polySamplingSchedule_le`).

## Source correspondence

Corresponds to `2prelim.tex`, `3one-point.tex`, and `3two-point.tex` in `arXiv:2409.16866v3`:
- `2prelim.tex:11-26` (`\label{eq:CVaR def}`): Value-at-Risk $J_t^\alpha = F_t^{-1}(1 - \alpha)$
  and Conditional Value-at-Risk ordering.
- `3one-point.tex:7-36` (`\label{eq:smoothed cvar}`, `\label{eq:one point gradient estimate}`,
  `\label{lemma:cvar convex}`, `\label{lemma:smoothed cvar Lipschitz}`,
  `\label{lemma:cvar-estimation error bound}`): spherical gradient formula, convexity of $C_t$ and
  $C_t^\delta$, $L_0$-Lipschitz / $\delta L_0$ approximation bounds, and CVaR estimation error
  bound in terms of Kolmogorov–Smirnov distance.
- `3one-point.tex:47-55` (`\label{eq:sampling requirement}`, `\label{eq:sampling example}`):
  polynomial sampling schedule $m_t = \lceil b(T - t + 1)^a \rceil$ and $\sum m_t^{-1/2}$ bound.
- `3one-point.tex:307-338`, `400-422` (`\label{eq:convex11}`, `\label{eq:projection mismatch}`,
  `\label{eq:convex1}`): shrunken comparator mismatch and one-point estimator error decomposition.
- `3two-point.tex:182-249` (`\label{eq:empirical error decomposition 2}`,
  `\label{eq:two point gradient norm}`): two-point estimator decomposition and norm bound.
- `3two-point.tex:419-427` (`\label{remark:common random samples}`): pathwise $d L_0$ norm bound
  for the two-point gradient estimator under common random samples.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16866

open MeasureTheory Filter Set
open scoped Pointwise ENNReal NNReal ProbabilityTheory Topology RealInnerProductSpace

/-! ### 1. Value-at-Risk Wrappers and Boundedness of CVaR -/

section RiskAndEstimators

/-- Measure-level Value-at-Risk $\mathrm{VaR}_\alpha(\mu) = F_\mu^{-1}(1 - \alpha)$ at upper
tail probability $\alpha \in (0, 1)$, defined as `ProbabilityTheory.valueAtRisk μ (1 - α)`. -/
def varMeasure (μ : Measure ℝ) (α : ℝ) : ℝ :=
  ProbabilityTheory.valueAtRisk μ (1 - α)

lemma varMeasure_def (μ : Measure ℝ) :
    varMeasure μ = fun α ↦ ProbabilityTheory.valueAtRisk μ (1 - α) := by
  rfl

@[simp]
theorem varMeasure_apply (μ : Measure ℝ) (α : ℝ) :
    varMeasure μ α = ProbabilityTheory.valueAtRisk μ (1 - α) := by
  rfl

/-- Cost Value-at-Risk $J^\alpha(x) = \mathrm{VaR}_\alpha[J(x, \xi)]$ at upper tail probability
$\alpha \in (0, 1)$. -/
def varCost {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) (α : ℝ)
    (J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ProbabilityTheory.rvValueAtRisk P (1 - α) (J x)

lemma varCost_def {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) (α : ℝ)
    (J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) :
    varCost P α J = fun x ↦ ProbabilityTheory.rvValueAtRisk P (1 - α) (J x) := by
  rfl

@[simp]
theorem varCost_apply {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) (α : ℝ)
    (J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    varCost P α J x = ProbabilityTheory.rvValueAtRisk P (1 - α) (J x) := by
  rfl

/-- Value-at-Risk is bounded above by Conditional Value-at-Risk:
`varCost P α J x ≤ cvarCost P α J x` whenever `α ∈ (0, 1)` and `J x` is `P`-integrable. -/
theorem varCost_le_cvarCost {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hJ : Integrable (J x) P) :
    varCost P α J x ≤ cvarCost P α J x := by
  have : IsProbabilityMeasure (P.map (J x)) :=
    (Measure.isProbabilityMeasure_map_iff hJ.aemeasurable).mpr ‹_›
  have hint : Integrable id (P.map (J x)) :=
    (integrable_map_measure aestronglyMeasurable_id hJ.aemeasurable).mpr hJ
  have h1α : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  rw [varCost_apply, ProbabilityTheory.rvValueAtRisk_apply, cvarCost_apply, cvar_apply,
    ProbabilityTheory.rvExpectedShortfall_apply]
  exact ProbabilityTheory.valueAtRisk_le_expectedShortfall hint h1α

end RiskAndEstimators

section Boundedness

private lemma one_sub_mem_Ico_of_mem_Ioc {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    1 - α ∈ Set.Ico 0 1 :=
  ⟨sub_nonneg.mpr hα.2, sub_lt_self 1 hα.1⟩

/-- For any nonempty batch size `0 < m`, `empiricalSampleMeasure vals` is a Borel probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_empiricalSampleMeasure {m : ℕ} (hm : 0 < m) (vals : Fin m → ℝ) :
    IsProbabilityMeasure (empiricalSampleMeasure vals) := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [empiricalSampleMeasure_of_pos hm]; infer_instance

private lemma ae_empiricalSampleMeasure_of_forall {m : ℕ} (hm : 0 < m) {vals : Fin m → ℝ}
    {p : ℝ → Prop} (hp : ∀ i : Fin m, p (vals i)) :
    ∀ᵐ x ∂empiricalSampleMeasure vals, p x := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [empiricalSampleMeasure_of_pos hm, ae_iff]
  have hsub : {x : ℝ | ¬ p x} ⊆ (Set.range vals)ᶜ := fun x hx ⟨i, hi⟩ ↦ hx (hi ▸ hp i)
  refine measure_mono_null hsub ?_
  rw [TauCeti.Probability.empiricalMeasureOfFintype_apply
    (Set.finite_range vals).isClosed.measurableSet.compl]
  simp

/-- If an a.e.-measurable random variable `Z` satisfies `|Z ξ| ≤ U` almost surely (`0 ≤ U`), then
`|cvar P α Z| ≤ U` for every tail probability `α ∈ (0, 1]`. -/
theorem abs_cvar_le {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
    {U α : ℝ} (hU : 0 ≤ U) (hα : α ∈ Set.Ioc 0 1) {Z : Ξ → ℝ} (hZ_meas : AEMeasurable Z P)
    (hZ : ∀ᵐ ξ ∂P, |Z ξ| ≤ U) : |cvar P α Z| ≤ U := by
  rw [cvar_apply]
  exact ProbabilityTheory.abs_rvExpectedShortfall_le_of_ae_abs_le hU hZ_meas hZ
    (one_sub_mem_Ico_of_mem_Ioc hα)

/-- If `J x` is a.e.-measurable and satisfies `|J x ξ| ≤ U` almost surely (`0 ≤ U`), then
`|cvarCost P α J x| ≤ U` for every `α ∈ (0, 1]`. -/
theorem abs_cvarCost_le {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {U α : ℝ} (hU : 0 ≤ U) (hα : α ∈ Set.Ioc 0 1)
    {J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hJ_meas : AEMeasurable (J x) P) (hJ : ∀ᵐ ξ ∂P, |J x ξ| ≤ U) : |cvarCost P α J x| ≤ U := by
  rw [cvarCost_apply]; exact abs_cvar_le hU hα hJ_meas hJ

/-- If `|cvarCost P α J y| ≤ U` for every `y ∈ X`, then `|smoothedCvar P α δ J x| ≤ U` for every
`x ∈ shrunkenSet X r δ` whenever `X` is convex, `closedBall 0 r ⊆ X`, and `0 ≤ δ < r`. -/
theorem abs_smoothedCvar_le {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α U : ℝ} (hX_conv : Convex ℝ X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 ≤ δ) (hδr : δ < r) {J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hbound : ∀ y ∈ X, |cvarCost P α J y| ≤ U) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ shrunkenSet X r δ) : |smoothedCvar P α δ J x| ≤ U := by
  let μB := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1
  have : IsProbabilityMeasure μB :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
  rw [smoothedCvar_apply, NonsmoothOptimization.ballSmoothedFun_def, ← Real.norm_eq_abs]
  have hae : ∀ᵐ u ∂μB, ‖cvarCost P α J (x + δ • u)‖ ≤ U := by
    filter_upwards [TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure
      (0 : EuclideanSpace ℝ (Fin d)) 1] with u hu
    rw [Real.norm_eq_abs]
    exact hbound _ (add_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0 hδr hx (by simpa using hu))
  simpa using norm_integral_le_of_norm_le_const hae

/-- For a nonempty sample batch `vals : Fin m → ℝ` (`0 < m`) with `|vals i| ≤ U` for all `i`,
`|empiricalCvar α vals| ≤ U` for every `α ∈ (0, 1]`. -/
theorem abs_empiricalCvar_le {m : ℕ} (hm : 0 < m) {U α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {vals : Fin m → ℝ} (hvals : ∀ i : Fin m, |vals i| ≤ U) : |empiricalCvar α vals| ≤ U := by
  have : IsProbabilityMeasure (empiricalSampleMeasure vals) :=
    isProbabilityMeasure_empiricalSampleMeasure hm vals
  rw [empiricalCvar_apply]
  exact ProbabilityTheory.abs_expectedShortfall_le_of_ae_abs_le
    ((abs_nonneg _).trans (hvals ⟨0, hm⟩)) (ae_empiricalSampleMeasure_of_forall hm hvals)
    (one_sub_mem_Ico_of_mem_Ioc hα)

end Boundedness

/-! ### 2. Convexity of CVaR and Smoothed CVaR on the Shrunken Domain -/

section Convexity

private lemma mem_interior_add_smul_of_mem_shrunkenSet {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {r δ : ℝ} (hX_conv : Convex ℝ X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 < δ)
    (hδr : δ < r) {x u : EuclideanSpace ℝ (Fin d)} (hx : x ∈ shrunkenSet X r δ)
    (hu : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
    x + δ • u ∈ interior X := by
  rw [Metric.mem_ball, dist_zero_right] at hu
  have hε : 0 < (1 - ‖u‖) * δ := mul_pos (sub_pos.mpr hu) hδ0
  refine mem_interior.mpr ⟨Metric.ball (x + δ • u) ((1 - ‖u‖) * δ), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hε⟩
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hy_eq : y = x + δ • (u + δ⁻¹ • (y - (x + δ • u))) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hδ0.ne', one_smul]
    abel
  rw [hy_eq]
  refine add_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0.le hδr hx ?_
  calc ‖u + δ⁻¹ • (y - (x + δ • u))‖
      ≤ ‖u‖ + ‖δ⁻¹ • (y - (x + δ • u))‖ := norm_add_le _ _
    _ = ‖u‖ + δ⁻¹ * ‖y - (x + δ • u)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ0.le)]
    _ ≤ ‖u‖ + δ⁻¹ * ((1 - ‖u‖) * δ) := by gcongr
    _ = 1 := by field_simp [hδ0.ne']; ring

private lemma integrable_ball_shift_of_convexOn_bound {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {r δ U : ℝ} (hX_conv : Convex ℝ X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 ≤ δ)
    (hδr : δ < r) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_conv : ConvexOn ℝ X g)
    (hg_bound : ∀ y ∈ X, |g y| ≤ U) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ shrunkenSet X r δ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ g (x + δ • u))
      (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
  · simp only [zero_smul, add_zero]
    have : IsProbabilityMeasure
        (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
    exact integrable_const _
  · let B₀ := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
    let μB := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1
    have : IsProbabilityMeasure μB :=
      TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
    have hmaps : Set.MapsTo (fun u : EuclideanSpace ℝ (Fin d) ↦ x + δ • u) B₀ (interior X) :=
      fun u hu ↦ mem_interior_add_smul_of_mem_shrunkenSet hX_conv hball hr hδ_pos hδr hx hu
    have hcontB : ContinuousOn (fun u : EuclideanSpace ℝ (Fin d) ↦ g (x + δ • u)) B₀ :=
      hg_conv.continuousOn_interior.comp
        ((continuous_id.const_smul δ).const_add x).continuousOn hmaps
    have hae_ball : ∀ᵐ u ∂μB, u ∈ B₀ :=
      TauCeti.Probability.ae_mem_ball_uniformBallMeasure zero_lt_one
    have hae_meas : AEStronglyMeasurable (fun u : EuclideanSpace ℝ (Fin d) ↦ g (x + δ • u)) μB := by
      have haesm_on : AEStronglyMeasurable (fun u ↦ g (x + δ • u)) (μB.restrict B₀) :=
        hcontB.aestronglyMeasurable Metric.isOpen_ball.measurableSet
      rwa [Measure.restrict_eq_self_of_ae_mem hae_ball] at haesm_on
    refine Integrable.of_bound hae_meas U ?_
    filter_upwards [hae_ball] with u hu
    rw [Real.norm_eq_abs]
    exact hg_bound _ (interior_subset (hmaps hu))

private lemma integrable_sphere_of_continuous {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → F} (hf : Continuous f) :
    Integrable f (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨C, hC⟩ := (isCompact_iff_isCompact_univ.mp
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1)).exists_bound_of_continuousOn
      hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun u ↦ hC u trivial)

/-- Parametric convexity of `cvarCost`: if `X` is convex, `J x` is `P`-integrable for all `x ∈ X`,
and `x ↦ J x ξ` is convex on `X` for `P`-almost every `ξ`, then `cvarCost P α J` is convex on `X`
for every `α ∈ (0, 1]`. -/
theorem convexOn_cvarCost {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))} (hX : Convex ℝ X) {α : ℝ}
    (hα : α ∈ Set.Ioc 0 1) {J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hJ_int : ∀ x ∈ X, Integrable (J x) P) (hJ_conv : ∀ᵐ ξ ∂P, ConvexOn ℝ X (fun x ↦ J x ξ)) :
    ConvexOn ℝ X (cvarCost P α J) := by
  rw [cvarCost_def]; simp only [cvar_apply]
  exact ProbabilityTheory.convexOn_rvExpectedShortfall_of_convexOn hX hJ_int hJ_conv
    (one_sub_mem_Ico_of_mem_Ioc hα)

/-- Preservation of convexity under ball smoothing on `shrunkenSet X r δ` (`lemma:cvar convex` at
`3one-point.tex:17-19`): if `cvarCost P α J` is convex and uniformly bounded on `X` with
`closedBall 0 r ⊆ X` and `0 ≤ δ < r`, then `smoothedCvar P α δ J` is convex on
`shrunkenSet X r δ`. -/
theorem convexOn_smoothedCvar {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α U : ℝ} (hX_conv : Convex ℝ X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 ≤ δ)
    (hδr : δ < r) {J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (hC_conv : ConvexOn ℝ X (cvarCost P α J))
    (hbound : ∀ y ∈ X, |cvarCost P α J y| ≤ U) :
    ConvexOn ℝ (shrunkenSet X r δ) (smoothedCvar P α δ J) := by
  refine ⟨convex_shrunkenSet hX_conv r δ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let μB := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1
  have hxy := convex_shrunkenSet hX_conv r δ hx hy ha hb hab
  have hint_x := integrable_ball_shift_of_convexOn_bound hX_conv hball hr hδ0 hδr hC_conv hbound hx
  have hint_y := integrable_ball_shift_of_convexOn_bound hX_conv hball hr hδ0 hδr hC_conv hbound hy
  have hint_xy :=
    integrable_ball_shift_of_convexOn_bound hX_conv hball hr hδ0 hδr hC_conv hbound hxy
  simp only [smul_eq_mul, smoothedCvar_apply, NonsmoothOptimization.ballSmoothedFun_def]
  have hae : ∀ᵐ u ∂μB, cvarCost P α J ((a • x + b • y) + δ • u) ≤
      a * cvarCost P α J (x + δ • u) + b * cvarCost P α J (y + δ • u) := by
    filter_upwards [TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure
      (0 : EuclideanSpace ℝ (Fin d)) 1] with u hu
    have hu1 : ‖u‖ ≤ 1 := by simpa using hu
    have hcomb : (a • x + b • y) + δ • u = a • (x + δ • u) + b • (y + δ • u) := by
      calc (a • x + b • y) + δ • u = (a • x + b • y) + (a + b) • (δ • u) := by rw [hab, one_smul]
        _ = a • (x + δ • u) + b • (y + δ • u) := by module
    rw [hcomb]
    exact hC_conv.2 (add_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0 hδr hx hu1)
      (add_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0 hδr hy hu1) ha hb hab
  calc ∫ u, cvarCost P α J ((a • x + b • y) + δ • u) ∂μB
      ≤ ∫ u, (a * cvarCost P α J (x + δ • u) + b * cvarCost P α J (y + δ • u)) ∂μB :=
        integral_mono_ae hint_xy ((hint_x.const_mul a).add (hint_y.const_mul b)) hae
    _ = a * ∫ u, cvarCost P α J (x + δ • u) ∂μB + b * ∫ u, cvarCost P α J (y + δ • u) ∂μB := by
        rw [integral_add (hint_x.const_mul a) (hint_y.const_mul b),
          integral_const_mul, integral_const_mul]

end Convexity

/-! ### 3. McShane–Infimal Extension and Lipschitz Continuity of Smoothed CVaR -/

section LipschitzAndExtension

private noncomputable def convexLipExt {E : Type*} [SeminormedAddCommGroup E]
    (X : Set E) (L₀ : ℝ≥0) (g : E → ℝ) (z : E) : ℝ :=
  sInf ((fun y ↦ g y + (L₀ : ℝ) * ‖z - y‖) '' X)

private lemma convexLipExt_bddBelow {E : Type*} [SeminormedAddCommGroup E] {X : Set E}
    (hX_ne : X.Nonempty) {L₀ : ℝ≥0} {g : E → ℝ} (hg_lip : LipschitzOnWith L₀ g X) (z : E) :
    BddBelow ((fun y ↦ g y + (L₀ : ℝ) * ‖z - y‖) '' X) := by
  rcases hX_ne with ⟨y₀, hy₀⟩
  refine ⟨g y₀ - (L₀ : ℝ) * ‖z - y₀‖, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hdist := lipschitzOnWith_iff_dist_le_mul.mp hg_lip y₀ hy₀ y hy
  rw [Real.dist_eq, dist_eq_norm] at hdist
  have hn : ‖y₀ - y‖ ≤ ‖z - y‖ + ‖z - y₀‖ := by
    simpa [sub_sub_sub_cancel_left] using norm_sub_le (z - y) (z - y₀)
  nlinarith [(abs_le.mp hdist).2, NNReal.coe_nonneg L₀]

private lemma convexLipExt_eq_of_mem {E : Type*} [SeminormedAddCommGroup E] {X : Set E}
    {L₀ : ℝ≥0} {g : E → ℝ} (hg_lip : LipschitzOnWith L₀ g X) {x : E} (hx : x ∈ X) :
    convexLipExt X L₀ g x = g x := by
  refine le_antisymm ?_ (le_csInf ⟨_, ⟨x, hx, rfl⟩⟩ ?_)
  · simpa [convexLipExt] using csInf_le (convexLipExt_bddBelow ⟨x, hx⟩ hg_lip x) ⟨x, hx, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hdist := lipschitzOnWith_iff_dist_le_mul.mp hg_lip x hx y hy
    rw [Real.dist_eq, dist_eq_norm] at hdist; linarith [(abs_le.mp hdist).2]

private lemma lipschitzWith_convexLipExt {E : Type*} [SeminormedAddCommGroup E] {X : Set E}
    (hX_ne : X.Nonempty) {L₀ : ℝ≥0} {g : E → ℝ} (hg_lip : LipschitzOnWith L₀ g X) :
    LipschitzWith L₀ (convexLipExt X L₀ g) := by
  have hle_step (z₁ z₂ : E) :
      convexLipExt X L₀ g z₁ - convexLipExt X L₀ g z₂ ≤ (L₀ : ℝ) * ‖z₁ - z₂‖ := by
    have hsub : convexLipExt X L₀ g z₁ - (L₀ : ℝ) * ‖z₁ - z₂‖ ≤ convexLipExt X L₀ g z₂ := by
      refine le_csInf (hX_ne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      have h1 : convexLipExt X L₀ g z₁ ≤ g y + (L₀ : ℝ) * ‖z₁ - y‖ :=
        csInf_le (convexLipExt_bddBelow hX_ne hg_lip z₁) ⟨y, hy, rfl⟩
      have hn : ‖z₁ - y‖ ≤ ‖z₁ - z₂‖ + ‖z₂ - y‖ := norm_sub_le_norm_sub_add_norm_sub z₁ z₂ y
      nlinarith [NNReal.coe_nonneg L₀]
    linarith
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  exact abs_sub_le_iff.mpr ⟨hle_step z₁ z₂, by simpa [norm_sub_rev] using hle_step z₂ z₁⟩

private lemma convexOn_convexLipExt {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) {L₀ : ℝ≥0} {g : E → ℝ}
    (hg_conv : ConvexOn ℝ X g) (hg_lip : LipschitzOnWith L₀ g X) :
    ConvexOn ℝ Set.univ (convexLipExt X L₀ g) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨y₁, hy₁, rfl⟩, hy₁_lt⟩ := exists_lt_of_csInf_lt (hX_ne.image _)
    (lt_add_of_pos_right (convexLipExt X L₀ g z₁) hε)
  obtain ⟨_, ⟨y₂, hy₂, rfl⟩, hy₂_lt⟩ := exists_lt_of_csInf_lt (hX_ne.image _)
    (lt_add_of_pos_right (convexLipExt X L₀ g z₂) hε)
  dsimp only at hy₁_lt hy₂_lt
  let y := a • y₁ + b • y₂
  have hcs : convexLipExt X L₀ g (a • z₁ + b • z₂) ≤ g y + (L₀ : ℝ) * ‖(a • z₁ + b • z₂) - y‖ :=
    csInf_le (convexLipExt_bddBelow hX_ne hg_lip (a • z₁ + b • z₂))
      ⟨y, hX_conv hy₁ hy₂ ha hb hab, rfl⟩
  have hg_le : g y ≤ a * g y₁ + b * g y₂ := hg_conv.2 hy₁ hy₂ ha hb hab
  have hnorm_le : ‖(a • z₁ + b • z₂) - y‖ ≤ a * ‖z₁ - y₁‖ + b * ‖z₂ - y₂‖ := by
    calc ‖(a • z₁ + b • z₂) - (a • y₁ + b • y₂)‖ = ‖a • (z₁ - y₁) + b • (z₂ - y₂)‖ := by
          congr 1; module
      _ ≤ ‖a • (z₁ - y₁)‖ + ‖b • (z₂ - y₂)‖ := norm_add_le _ _
      _ = a * ‖z₁ - y₁‖ + b * ‖z₂ - y₂‖ := by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb]
  have hL_le := mul_le_mul_of_nonneg_left hnorm_le (NNReal.coe_nonneg L₀)
  have h1 := mul_le_mul_of_nonneg_left hy₁_lt.le ha
  have h2 := mul_le_mul_of_nonneg_left hy₂_lt.le hb
  have hsum : a * (convexLipExt X L₀ g z₁ + ε) + b * (convexLipExt X L₀ g z₂ + ε) =
      a * convexLipExt X L₀ g z₁ + b * convexLipExt X L₀ g z₂ + ε := by
    linear_combination ε * hab
  linarith

private lemma ballSmoothedFun_convexLipExt_eq_smoothedCvar {d : ℕ} {Ξ : Type*}
    [MeasurableSpace Ξ] {P : Measure Ξ} {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α : ℝ}
    (hX_conv : Convex ℝ X) (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 ≤ δ) (hδr : δ < r) {L₀ : ℝ≥0}
    {J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (hC_lip : LipschitzOnWith L₀ (cvarCost P α J) X)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ shrunkenSet X r δ) :
    NonsmoothOptimization.ballSmoothedFun δ (convexLipExt X L₀ (cvarCost P α J)) x =
      smoothedCvar P α δ J x := by
  rw [smoothedCvar_apply, NonsmoothOptimization.ballSmoothedFun_def,
    NonsmoothOptimization.ballSmoothedFun_def]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure
    (0 : EuclideanSpace ℝ (Fin d)) 1] with u hu
  exact convexLipExt_eq_of_mem hC_lip
    (add_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0 hδr hx (by simpa using hu))

/-- Parametric Lipschitz continuity of `cvarCost`: if `J x` is `P`-integrable for all `x ∈ X` and
`x ↦ J x ξ` is `L₀`-Lipschitz on `X` for `P`-almost every `ξ`, then `cvarCost P α J` is
`L₀`-Lipschitz on `X` for every `α ∈ (0, 1]`. -/
theorem lipschitzOnWith_cvarCost {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {L₀ : ℝ≥0} {J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (hJ_int : ∀ x ∈ X, Integrable (J x) P)
    (hJ_lip : ∀ᵐ ξ ∂P, LipschitzOnWith L₀ (fun x ↦ J x ξ) X) :
    LipschitzOnWith L₀ (cvarCost P α J) X := by
  rw [cvarCost_def]; simp only [cvar_apply]
  exact ProbabilityTheory.lipschitzOnWith_rvExpectedShortfall_of_lipschitzOnWith hJ_int hJ_lip
    (one_sub_mem_Ico_of_mem_Ioc hα)

/-- Preservation of Lipschitz constant `L₀` under ball smoothing on `shrunkenSet X r δ`: if
`cvarCost P α J` is `L₀`-Lipschitz on `X` with `closedBall 0 r ⊆ X` and `0 ≤ δ < r`, then
`smoothedCvar P α δ J` is `L₀`-Lipschitz on `shrunkenSet X r δ`. -/
theorem lipschitzOnWith_smoothedCvar {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α : ℝ} (hX_conv : Convex ℝ X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 ≤ δ)
    (hδr : δ < r) {L₀ : ℝ≥0} {J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hC_lip : LipschitzOnWith L₀ (cvarCost P α J) X) :
    LipschitzOnWith L₀ (smoothedCvar P α δ J) (shrunkenSet X r δ) := by
  have hX_ne : X.Nonempty := ⟨0, hball (Metric.mem_closedBall_self hr.le)⟩
  have hglob := NonsmoothOptimization.lipschitzWith_ballSmoothedFun
    (lipschitzWith_convexLipExt hX_ne hC_lip) δ
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_
  rw [← ballSmoothedFun_convexLipExt_eq_smoothedCvar hX_conv hball hr hδ0 hδr hC_lip hx,
    ← ballSmoothedFun_convexLipExt_eq_smoothedCvar hX_conv hball hr hδ0 hδr hC_lip hy]
  exact hglob.dist_le_mul x y

/-- Uniform `δ * L₀` smoothing approximation bound on `shrunkenSet X r δ`: if `cvarCost P α J` is
`L₀`-Lipschitz on `X` with `closedBall 0 r ⊆ X` and `0 ≤ δ < r`, then
`|smoothedCvar P α δ J x - cvarCost P α J x| ≤ δ * L₀` for every `x ∈ shrunkenSet X r δ`. -/
theorem abs_smoothedCvar_sub_cvarCost_le {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α : ℝ} (hX_conv : Convex ℝ X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 ≤ δ)
    (hδr : δ < r) {L₀ : ℝ≥0} {J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hC_lip : LipschitzOnWith L₀ (cvarCost P α J) X) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ shrunkenSet X r δ) : |smoothedCvar P α δ J x - cvarCost P α J x| ≤ δ * (L₀ : ℝ) := by
  have hX_ne : X.Nonempty := ⟨0, hball (Metric.mem_closedBall_self hr.le)⟩
  rw [← ballSmoothedFun_convexLipExt_eq_smoothedCvar hX_conv hball hr hδ0 hδr hC_lip hx,
    ← convexLipExt_eq_of_mem hC_lip (shrunkenSet_subset X r δ hx)]
  exact NonsmoothOptimization.abs_ballSmoothedFun_sub_le
    (lipschitzWith_convexLipExt hX_ne hC_lip) hδ0 x

end LipschitzAndExtension

/-! ### 4. Flaxman Spherical Gradient and Subgradient Inequality on `shrunkenSet X r δ` -/

section SphericalGradient

/-- Spherical gradient functional $\nabla C^\delta(x) = \mathbb{E}_{u \sim \mathbb{S}^{d-1}}
[\frac{d}{\delta} C(x + \delta u) u]$ of the ball-smoothed CVaR objective. -/
def smoothedCvarGrad {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) (α δ : ℝ)
    (J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    ((d : ℝ) / δ * cvarCost P α J (x + δ • (u : EuclideanSpace ℝ (Fin d)))) •
      (u : EuclideanSpace ℝ (Fin d))
    ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))

lemma smoothedCvarGrad_def {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) (α δ : ℝ)
    (J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) :
    smoothedCvarGrad P α δ J = fun x ↦
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ((d : ℝ) / δ * cvarCost P α J (x + δ • (u : EuclideanSpace ℝ (Fin d)))) •
          (u : EuclideanSpace ℝ (Fin d))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  rfl

@[simp]
theorem smoothedCvarGrad_apply {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) (α δ : ℝ)
    (J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    smoothedCvarGrad P α δ J x =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ((d : ℝ) / δ * cvarCost P α J (x + δ • (u : EuclideanSpace ℝ (Fin d)))) •
          (u : EuclideanSpace ℝ (Fin d))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  rfl

private lemma integral_onePoint_eq_integral_twoPoint {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hcont_pos : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      g (x + δ • (u : EuclideanSpace ℝ (Fin d))))) :
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ((d : ℝ) / δ * g (x + δ • (u : EuclideanSpace ℝ (Fin d)))) •
          (u : EuclideanSpace ℝ (Fin d))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        NonsmoothOptimization.twoPointEstimator g δ x (u : EuclideanSpace ℝ (Fin d))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μS := TauCeti.Probability.uniformSphereMeasure E
  let negE : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  let negS : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map negE fun u hu ↦ by simpa using hu
  have hnegS_cont : Continuous negS := negE.continuous.subtype_map _
  have hf_pos_cont : Continuous (fun u : Metric.sphere (0 : E) 1 ↦
      ((d : ℝ) / δ * g (x + δ • (u : E))) • (u : E)) :=
    (continuous_const.mul hcont_pos).smul continuous_subtype_val
  have hf_neg_cont : Continuous (fun u : Metric.sphere (0 : E) 1 ↦
      ((d : ℝ) / δ * g (x - δ • (u : E))) • (u : E)) := by
    have heq : (fun u : Metric.sphere (0 : E) 1 ↦ g (x - δ • (u : E))) =
        (fun u : Metric.sphere (0 : E) 1 ↦ g (x + δ • (u : E))) ∘ negS := by
      ext u
      have hcoe : ((negS u : Metric.sphere (0 : E) 1) : E) = -(u : E) := rfl
      simp [Function.comp_apply, hcoe, smul_neg, sub_eq_add_neg]
    exact (continuous_const.mul (heq ▸ hcont_pos.comp hnegS_cont)).smul continuous_subtype_val
  have hsymm : (∫ u : Metric.sphere (0 : E) 1,
        ((d : ℝ) / δ * g (x + δ • (u : E))) • (u : E) ∂μS) =
      - ∫ u : Metric.sphere (0 : E) 1, ((d : ℝ) / δ * g (x - δ • (u : E))) • (u : E) ∂μS := by
    have hmap := integral_map (μ := μS) (φ := negS) hnegS_cont.measurable.aemeasurable
      (f := fun u : Metric.sphere (0 : E) 1 ↦ ((d : ℝ) / δ * g (x + δ • (u : E))) • (u : E))
      hf_pos_cont.aestronglyMeasurable
    rw [negE.map_uniformSphereMeasure] at hmap; rw [hmap, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    have hcoe : ((negS u : Metric.sphere (0 : E) 1) : E) = -(u : E) := rfl
    dsimp only; rw [hcoe, smul_neg, smul_neg, ← sub_eq_add_neg]
  have hint_pos := integrable_sphere_of_continuous hf_pos_cont
  have hint_neg := integrable_sphere_of_continuous hf_neg_cont
  calc (∫ u : Metric.sphere (0 : E) 1, ((d : ℝ) / δ * g (x + δ • (u : E))) • (u : E) ∂μS)
      = (1 / 2 : ℝ) • ((∫ u : Metric.sphere (0 : E) 1,
            ((d : ℝ) / δ * g (x + δ • (u : E))) • (u : E) ∂μS) -
          ∫ u : Metric.sphere (0 : E) 1, ((d : ℝ) / δ * g (x - δ • (u : E))) • (u : E) ∂μS) := by
        rw [hsymm]; module
    _ = ∫ u : Metric.sphere (0 : E) 1, (1 / 2 : ℝ) •
          (((d : ℝ) / δ * g (x + δ • (u : E))) • (u : E) -
            ((d : ℝ) / δ * g (x - δ • (u : E))) • (u : E)) ∂μS := by
        rw [← integral_sub hint_pos hint_neg, ← integral_smul]
    _ = ∫ u : Metric.sphere (0 : E) 1,
          NonsmoothOptimization.twoPointEstimator g δ x (u : E) ∂μS := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        simp only [NonsmoothOptimization.twoPointEstimator_def, finrank_euclideanSpace_fin,
          ← sub_smul, smul_smul]; congr 1; ring

/-- Antithetic spherical symmetry identity on `shrunkenSet X r δ`: the one-point spherical gradient
`smoothedCvarGrad P α δ J x` equals the uniform spherical expectation of the symmetric two-point
estimator `NonsmoothOptimization.twoPointEstimator (cvarCost P α J) δ x`. -/
theorem smoothedCvarGrad_eq_twoPoint {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α : ℝ} (hX_conv : Convex ℝ X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 ≤ δ)
    (hδr : δ < r) {L₀ : ℝ≥0} {J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hC_lip : LipschitzOnWith L₀ (cvarCost P α J) X) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ shrunkenSet X r δ) :
    smoothedCvarGrad P α δ J x =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        NonsmoothOptimization.twoPointEstimator (cvarCost P α J) δ x
          (u : EuclideanSpace ℝ (Fin d))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  rw [smoothedCvarGrad_apply]
  exact integral_onePoint_eq_integral_twoPoint <|
    hC_lip.continuousOn.comp_continuous ((continuous_subtype_val.const_smul δ).const_add x)
      fun u ↦ add_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0 hδr hx
        (norm_eq_of_mem_sphere u).le

/-- Global Fréchet gradient identity for `smoothedCvar` when `cvarCost P α J` is globally
`L₀`-Lipschitz on `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`, `0 < δ`). -/
theorem hasGradientAt_smoothedCvar_of_lipschitzWith {d : ℕ} (hd : 1 ≤ d)
    {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} {α δ : ℝ} (hδ : 0 < δ) {L₀ : ℝ≥0}
    {J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (hC_lip : LipschitzWith L₀ (cvarCost P α J))
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (smoothedCvar P α δ J) (smoothedCvarGrad P α δ J x) x := by
  have hfin : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hd
  rw [smoothedCvar_def, smoothedCvarGrad_apply, integral_onePoint_eq_integral_twoPoint
    (hC_lip.continuous.comp ((continuous_subtype_val.const_smul δ).const_add x))]
  exact NonsmoothOptimization.hasGradientAt_ballSmoothedFun hfin hC_lip hδ x

private lemma hasGradientAt_ballSmoothedFun_convexLipExt {d : ℕ} (hd : 1 ≤ d)
    {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {r δ α : ℝ} (hX_conv : Convex ℝ X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 < δ)
    (hδr : δ < r) {L₀ : ℝ≥0} {J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hC_lip : LipschitzOnWith L₀ (cvarCost P α J) X) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ shrunkenSet X r δ) :
    HasGradientAt (NonsmoothOptimization.ballSmoothedFun δ (convexLipExt X L₀ (cvarCost P α J)))
      (smoothedCvarGrad P α δ J x) x := by
  have hX_ne : X.Nonempty := ⟨0, hball (Metric.mem_closedBall_self hr.le)⟩
  have hfin : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hd
  have hgrad := NonsmoothOptimization.hasGradientAt_ballSmoothedFun hfin
    (lipschitzWith_convexLipExt hX_ne hC_lip) hδ0 x
  have heq : (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        NonsmoothOptimization.twoPointEstimator (convexLipExt X L₀ (cvarCost P α J)) δ x
          (u : EuclideanSpace ℝ (Fin d))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      smoothedCvarGrad P α δ J x := by
    rw [smoothedCvarGrad_eq_twoPoint hX_conv hball hr hδ0.le hδr hC_lip hx]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [NonsmoothOptimization.twoPointEstimator_def]
    rw [convexLipExt_eq_of_mem hC_lip (add_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0.le
          hδr hx (norm_eq_of_mem_sphere u).le),
      convexLipExt_eq_of_mem hC_lip (sub_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0.le
          hδr hx (norm_eq_of_mem_sphere u).le)]
  rwa [heq] at hgrad

/-- Local Fréchet gradient identity for `smoothedCvar` on the interior of `shrunkenSet X r δ`,
requiring `L₀`-Lipschitz continuity of `cvarCost P α J` only on `X` (`1 ≤ d`, `0 < δ < r`). -/
theorem hasGradientAt_smoothedCvar_of_lipschitzOn {d : ℕ} (hd : 1 ≤ d) {Ξ : Type*}
    [MeasurableSpace Ξ] {P : Measure Ξ} {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α : ℝ}
    (hX_conv : Convex ℝ X) (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 < δ) (hδr : δ < r) {L₀ : ℝ≥0}
    {J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (hC_lip : LipschitzOnWith L₀ (cvarCost P α J) X)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (shrunkenSet X r δ)) :
    HasGradientAt (smoothedCvar P α δ J) (smoothedCvarGrad P α δ J x) x := by
  have heq : smoothedCvar P α δ J =ᶠ[𝓝 x]
      NonsmoothOptimization.ballSmoothedFun δ (convexLipExt X L₀ (cvarCost P α J)) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    exact (ballSmoothedFun_convexLipExt_eq_smoothedCvar hX_conv hball hr hδ0.le hδr hC_lip hy).symm
  exact (hasGradientAt_ballSmoothedFun_convexLipExt hd hX_conv hball hr hδ0 hδr hC_lip
    (interior_subset hx)).congr_of_eventuallyEq heq

private lemma tendsto_slope_of_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ} {G x : E}
    (hgrad : HasGradientAt F G x) (v : E) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (F (x + t • v) - F x)) (𝓝[>] 0) (𝓝 ⟪G, v⟫) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf : HasFDerivAt F (InnerProductSpace.toDual ℝ E G) (x + (0 : ℝ) • v) := by
    simpa using hgrad.hasFDerivAt
  have hderiv : HasDerivAt (fun t : ℝ ↦ F (x + t • v)) ⟪G, v⟫ 0 := by
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hf.comp_hasDerivAt 0 hline
  simpa [slope_def_field, div_eq_inv_mul] using hderiv.tendsto_slope_zero_right

private lemma norm_gradient_le_of_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ} {L₀ : ℝ≥0} (hF : LipschitzWith L₀ F)
    {G x : E} (hgrad : HasGradientAt F G x) : ‖G‖ ≤ (L₀ : ℝ) := by
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (F (x + t • G) - F x) ≤ (L₀ : ℝ) * ‖G‖ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hdist := hF.dist_le_mul (x + t • G) x
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.le] at hdist
    rw [inv_mul_le_iff₀ ht]; linarith [(abs_le.mp hdist).2]
  have hsq : ‖G‖ ^ 2 ≤ (L₀ : ℝ) * ‖G‖ := by
    simpa [real_inner_self_eq_norm_sq] using
      le_of_tendsto (tendsto_slope_of_hasGradientAt hgrad G) hle
  by_cases hG : ‖G‖ = 0
  · rw [hG]; exact NNReal.coe_nonneg L₀
  · have hG_pos : 0 < ‖G‖ := lt_of_le_of_ne (norm_nonneg G) (Ne.symm hG)
    nlinarith

private lemma sub_le_inner_of_convexOn_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ} (hconv : ConvexOn ℝ Set.univ F)
    {G x : E} (hgrad : HasGradientAt F G x) (y : E) : F x - F y ≤ ⟪G, x - y⟫ := by
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (F (x + t • (y - x)) - F x) ≤ F y - F x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hc := hconv.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    rw [show (1 - t) • x + t • y = x + t • (y - x) by module] at hc
    simp only [smul_eq_mul] at hc; rw [inv_mul_le_iff₀ ht.1]; linarith
  have hslope := le_of_tendsto (tendsto_slope_of_hasGradientAt hgrad (y - x)) hle
  have hneg : -⟪G, y - x⟫ = ⟪G, x - y⟫ := by rw [← inner_neg_right, neg_sub]
  linarith

/-- Norm bound `‖smoothedCvarGrad P α δ J x‖ ≤ L₀` for `x ∈ shrunkenSet X r δ`, requiring
`L₀`-Lipschitz continuity of `cvarCost P α J` only on `X` (`1 ≤ d`, `0 < δ < r`). -/
theorem norm_smoothedCvarGrad_le {d : ℕ} (hd : 1 ≤ d) {Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ξ} {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α : ℝ} (hX_conv : Convex ℝ X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 < δ)
    (hδr : δ < r) {L₀ : ℝ≥0} {J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hC_lip : LipschitzOnWith L₀ (cvarCost P α J) X) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ shrunkenSet X r δ) : ‖smoothedCvarGrad P α δ J x‖ ≤ (L₀ : ℝ) := by
  have hX_ne : X.Nonempty := ⟨0, hball (Metric.mem_closedBall_self hr.le)⟩
  exact norm_gradient_le_of_lipschitzWith
    (NonsmoothOptimization.lipschitzWith_ballSmoothedFun
      (lipschitzWith_convexLipExt hX_ne hC_lip) δ)
    (hasGradientAt_ballSmoothedFun_convexLipExt hd hX_conv hball hr hδ0 hδr hC_lip hx)

/-- First-order convexity inequality on `shrunkenSet X r δ`: for `x, y ∈ shrunkenSet X r δ`,
`smoothedCvar P α δ J x - smoothedCvar P α δ J y ≤ ⟪smoothedCvarGrad P α δ J x, x - y⟫`,
requiring convexity and `L₀`-Lipschitz continuity of `cvarCost P α J` only on `X`. -/
theorem smoothedCvar_sub_le_inner_smoothedCvarGrad {d : ℕ} (hd : 1 ≤ d) {Ξ : Type*}
    [MeasurableSpace Ξ] {P : Measure Ξ} {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α : ℝ}
    (hX_conv : Convex ℝ X) (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X)
    (hr : 0 < r) (hδ0 : 0 < δ) (hδr : δ < r) {L₀ : ℝ≥0} {J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hC_conv : ConvexOn ℝ X (cvarCost P α J)) (hC_lip : LipschitzOnWith L₀ (cvarCost P α J) X)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ shrunkenSet X r δ) (hy : y ∈ shrunkenSet X r δ) :
    smoothedCvar P α δ J x - smoothedCvar P α δ J y ≤
      ⟪smoothedCvarGrad P α δ J x, x - y⟫ := by
  have hX_ne : X.Nonempty := ⟨0, hball (Metric.mem_closedBall_self hr.le)⟩
  have hg_lip := lipschitzWith_convexLipExt hX_ne hC_lip
  have hg_conv := convexOn_convexLipExt hX_ne hX_conv hC_conv hC_lip
  have hF_conv : ConvexOn ℝ Set.univ
      (NonsmoothOptimization.ballSmoothedFun δ (convexLipExt X L₀ (cvarCost P α J))) := by
    simpa using NonsmoothOptimization.convexOn_ballSmoothedFun_add_half_norm_sq
      hg_lip.continuous (ρ := 0) (by simpa using hg_conv) δ
  rw [← ballSmoothedFun_convexLipExt_eq_smoothedCvar hX_conv hball hr hδ0.le hδr hC_lip hx,
    ← ballSmoothedFun_convexLipExt_eq_smoothedCvar hX_conv hball hr hδ0.le hδr hC_lip hy]
  exact sub_le_inner_of_convexOn_hasGradientAt hF_conv
    (hasGradientAt_ballSmoothedFun_convexLipExt hd hX_conv hball hr hδ0 hδr hC_lip hx) y

end SphericalGradient

/-! ### 5. Shrunken Projection Mismatch and Regret Bridge -/

section ShrunkenMismatch

/-- Distance between a scaled comparator `shrunkenPoint r δ x` and `x` when `0 < r` and `0 ≤ δ`. -/
theorem norm_shrunkenPoint_sub_self {d : ℕ} {r δ : ℝ} (hr : 0 < r) (hδ0 : 0 ≤ δ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖shrunkenPoint r δ x - x‖ = (δ / r) * ‖x‖ := by
  have hsub : shrunkenPoint r δ x - x = (-(δ / r)) • x := by rw [shrunkenPoint_apply]; module
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg hδ0 hr.le)]

/-- Exact scaling identity `‖shrunkenPoint r δ x - shrunkenPoint r δ y‖ = (1 - δ / r) * ‖x - y‖`
when `0 < r` and `δ ≤ r`. -/
theorem norm_shrunkenPoint_sub_shrunkenPoint {d : ℕ} {r δ : ℝ} (hr : 0 < r) (hδr : δ ≤ r)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖shrunkenPoint r δ x - shrunkenPoint r δ y‖ = (1 - δ / r) * ‖x - y‖ := by
  rw [shrunkenPoint_apply, shrunkenPoint_apply, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hr).mpr hδr))]

/-- Contraction bound `‖shrunkenPoint r δ x - shrunkenPoint r δ y‖ ≤ ‖x - y‖` when `0 < r` and
`0 ≤ δ ≤ r`. -/
theorem norm_shrunkenPoint_sub_le {d : ℕ} {r δ : ℝ} (hr : 0 < r) (hδ0 : 0 ≤ δ) (hδr : δ ≤ r)
    (x y : EuclideanSpace ℝ (Fin d)) : ‖shrunkenPoint r δ x - shrunkenPoint r δ y‖ ≤ ‖x - y‖ := by
  rw [norm_shrunkenPoint_sub_shrunkenPoint hr hδr]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [div_nonneg hδ0 hr.le])

/-- Shrunken comparator Lipschitz bound on `cvarCost`: for `xStar ∈ X` with diameter `D_x`,
`cvarCost P α J (shrunkenPoint r δ xStar) - cvarCost P α J xStar ≤ (D_x / r) * δ * L₀`. -/
theorem cvarCost_shrunkenPoint_sub_le {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α D_x : ℝ} (hX_conv : Convex ℝ X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 ≤ δ)
    (hδr : δ < r) (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D_x) {L₀ : ℝ≥0}
    {J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (hC_lip : LipschitzOnWith L₀ (cvarCost P α J) X)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ X) :
    cvarCost P α J (shrunkenPoint r δ xStar) - cvarCost P α J xStar ≤
      (D_x / r) * δ * (L₀ : ℝ) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X := hball (Metric.mem_closedBall_self hr.le)
  have hsh_mem := shrunkenPoint_mem_shrunkenSet hX_conv h0 hr hδ0 hδr hxStar
  have hdist := lipschitzOnWith_iff_dist_le_mul.mp hC_lip _
    (shrunkenSet_subset X r δ hsh_mem) xStar hxStar
  rw [Real.dist_eq, dist_eq_norm, norm_shrunkenPoint_sub_self hr hδ0] at hdist
  have hnorm_le : ‖xStar‖ ≤ D_x := by simpa using hdiam xStar hxStar 0 h0
  calc cvarCost P α J (shrunkenPoint r δ xStar) - cvarCost P α J xStar
      ≤ (L₀ : ℝ) * ((δ / r) * ‖xStar‖) := (abs_le.mp hdist).2
    _ ≤ (L₀ : ℝ) * ((δ / r) * D_x) := by gcongr
    _ = (D_x / r) * δ * (L₀ : ℝ) := by ring

/-- Shrunken comparator bound on `smoothedCvar` within `shrunkenSet X r δ`: for
`xStar ∈ shrunkenSet X r δ`,
`smoothedCvar P α δ J (shrunkenPoint r δ xStar) - smoothedCvar P α δ J xStar ≤ (D_x / r) * δ * L₀`.
-/
theorem smoothedCvar_shrunkenPoint_sub_le {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α D_x : ℝ} (hX_conv : Convex ℝ X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 ≤ δ)
    (hδr : δ < r) (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D_x) {L₀ : ℝ≥0}
    {J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (hC_lip : LipschitzOnWith L₀ (cvarCost P α J) X)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ shrunkenSet X r δ) :
    smoothedCvar P α δ J (shrunkenPoint r δ xStar) - smoothedCvar P α δ J xStar ≤
      (D_x / r) * δ * (L₀ : ℝ) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X := hball (Metric.mem_closedBall_self hr.le)
  have hxStar_X := shrunkenSet_subset X r δ hxStar
  have hsh_mem := shrunkenPoint_mem_shrunkenSet hX_conv h0 hr hδ0 hδr hxStar_X
  have hsm_lip := lipschitzOnWith_smoothedCvar hX_conv hball hr hδ0 hδr hC_lip
  have hdist := lipschitzOnWith_iff_dist_le_mul.mp hsm_lip _ hsh_mem xStar hxStar
  rw [Real.dist_eq, dist_eq_norm, norm_shrunkenPoint_sub_self hr hδ0] at hdist
  have hnorm_le : ‖xStar‖ ≤ D_x := by simpa using hdiam xStar hxStar_X 0 h0
  calc smoothedCvar P α δ J (shrunkenPoint r δ xStar) - smoothedCvar P α δ J xStar
      ≤ (L₀ : ℝ) * ((δ / r) * ‖xStar‖) := (abs_le.mp hdist).2
    _ ≤ (L₀ : ℝ) * ((δ / r) * D_x) := by gcongr
    _ = (D_x / r) * δ * (L₀ : ℝ) := by ring

/-- One-point per-slot regret bridge to `smoothedCvar` on `shrunkenSet X r δ`: for every
`x ∈ shrunkenSet X r δ`, `‖u‖ ≤ 1`, and `xStar ∈ X`,
`cvarCost (x + δ • u) - cvarCost xStar ≤ smoothedCvar x - smoothedCvar (shrunkenPoint r δ xStar)
+ (3 + D_x / r) * δ * L₀`, evaluating `cvarCost` exclusively inside `X`. -/
theorem cvarCost_add_smul_sub_le_smoothedCvar {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ξ} {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α D_x : ℝ} (hX_conv : Convex ℝ X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 ≤ δ)
    (hδr : δ < r) (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D_x) {L₀ : ℝ≥0}
    {J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (hC_lip : LipschitzOnWith L₀ (cvarCost P α J) X)
    {x u xStar : EuclideanSpace ℝ (Fin d)} (hx : x ∈ shrunkenSet X r δ) (hu : ‖u‖ ≤ 1)
    (hxStar : xStar ∈ X) :
    cvarCost P α J (x + δ • u) - cvarCost P α J xStar ≤
      smoothedCvar P α δ J x - smoothedCvar P α δ J (shrunkenPoint r δ xStar) +
        (3 + D_x / r) * δ * (L₀ : ℝ) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X := hball (Metric.mem_closedBall_self hr.le)
  have hx_add := add_smul_mem_of_mem_shrunkenSet hX_conv hball hr hδ0 hδr hx hu
  have h1 : cvarCost P α J (x + δ • u) - cvarCost P α J x ≤ δ * (L₀ : ℝ) := by
    have hdist := lipschitzOnWith_iff_dist_le_mul.mp hC_lip (x + δ • u) hx_add x
      (shrunkenSet_subset X r δ hx)
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hδ0] at hdist
    calc cvarCost P α J (x + δ • u) - cvarCost P α J x
        ≤ (L₀ : ℝ) * (δ * ‖u‖) := (abs_le.mp hdist).2
      _ ≤ (L₀ : ℝ) * (δ * 1) := by gcongr
      _ = δ * (L₀ : ℝ) := by ring
  have h2 := (abs_le.mp (abs_smoothedCvar_sub_cvarCost_le hX_conv hball hr hδ0 hδr hC_lip hx)).1
  have hsh_mem := shrunkenPoint_mem_shrunkenSet hX_conv h0 hr hδ0 hδr hxStar
  have h3 :=
    (abs_le.mp (abs_smoothedCvar_sub_cvarCost_le hX_conv hball hr hδ0 hδr hC_lip hsh_mem)).2
  have h4 := cvarCost_shrunkenPoint_sub_le hX_conv hball hr hδ0 hδr hdiam hC_lip hxStar
  linarith

/-- Two-point antithetic per-slot regret bridge to `smoothedCvar` on `shrunkenSet X r δ`: for every
`x ∈ shrunkenSet X r δ`, `‖u‖ ≤ 1`, and `xStar ∈ X`,
`(cvarCost (x + δ • u) + cvarCost (x - δ • u)) / 2 - cvarCost xStar ≤
smoothedCvar x - smoothedCvar (shrunkenPoint r δ xStar) + (3 + D_x / r) * δ * L₀`. -/
theorem cvarCost_twoPoint_avg_sub_le_smoothedCvar {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {P : Measure Ξ} {X : Set (EuclideanSpace ℝ (Fin d))} {r δ α D_x : ℝ} (hX_conv : Convex ℝ X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hδ0 : 0 ≤ δ)
    (hδr : δ < r) (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D_x) {L₀ : ℝ≥0}
    {J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (hC_lip : LipschitzOnWith L₀ (cvarCost P α J) X)
    {x u xStar : EuclideanSpace ℝ (Fin d)} (hx : x ∈ shrunkenSet X r δ) (hu : ‖u‖ ≤ 1)
    (hxStar : xStar ∈ X) :
    (cvarCost P α J (x + δ • u) + cvarCost P α J (x - δ • u)) / 2 - cvarCost P α J xStar ≤
      smoothedCvar P α δ J x - smoothedCvar P α δ J (shrunkenPoint r δ xStar) +
        (3 + D_x / r) * δ * (L₀ : ℝ) := by
  have hplus := cvarCost_add_smul_sub_le_smoothedCvar hX_conv hball hr hδ0 hδr hdiam hC_lip
    hx hu hxStar
  have hminus : cvarCost P α J (x - δ • u) - cvarCost P α J xStar ≤
      smoothedCvar P α δ J x - smoothedCvar P α δ J (shrunkenPoint r δ xStar) +
        (3 + D_x / r) * δ * (L₀ : ℝ) := by
    rw [show x - δ • u = x + δ • (-u) by rw [smul_neg, sub_eq_add_neg]]
    exact cvarCost_add_smul_sub_le_smoothedCvar hX_conv hball hr hδ0 hδr hdiam hC_lip
      hx (by simpa using hu) hxStar
  linarith

end ShrunkenMismatch

/-! ### 6. Kolmogorov–Smirnov Stability of Empirical CVaR and Gradient Estimator Bounds -/

section EstimatorBounds

/-- Kolmogorov–Smirnov stability of `cvarMeasure` for Borel probability measures supported in
`[0, U]` (`0 ≤ U`, `α ∈ (0, 1]`):
`|cvarMeasure μ α - cvarMeasure ν α| ≤ (U / α) * kolmogorovSmirnovDist μ ν`. -/
theorem abs_cvarMeasure_sub_le_of_Icc_zero {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {U α : ℝ} (hU : 0 ≤ U)
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc 0 U) (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc 0 U) (hα : α ∈ Set.Ioc 0 1) :
    |cvarMeasure μ α - cvarMeasure ν α| ≤
      (U / α) * ProbabilityTheory.kolmogorovSmirnovDist μ ν := by
  rw [cvarMeasure_apply, cvarMeasure_apply]
  simpa only [sub_sub_cancel] using ProbabilityTheory.abs_expectedShortfall_sub_le_of_Icc_zero
    hU hμ hν (one_sub_mem_Ico_of_mem_Ioc hα)

/-- Kolmogorov–Smirnov stability of `cvarMeasure` for Borel probability measures with `|x| ≤ U`
almost surely (`0 ≤ U`, `α ∈ (0, 1]`):
`|cvarMeasure μ α - cvarMeasure ν α| ≤ (2 * U / α) * kolmogorovSmirnovDist μ ν`. -/
theorem abs_cvarMeasure_sub_le_of_abs_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {U α : ℝ} (hU : 0 ≤ U)
    (hμ : ∀ᵐ x ∂μ, |x| ≤ U) (hν : ∀ᵐ x ∂ν, |x| ≤ U) (hα : α ∈ Set.Ioc 0 1) :
    |cvarMeasure μ α - cvarMeasure ν α| ≤
      (2 * U / α) * ProbabilityTheory.kolmogorovSmirnovDist μ ν := by
  rw [cvarMeasure_apply, cvarMeasure_apply]
  simpa only [sub_sub_cancel] using ProbabilityTheory.abs_expectedShortfall_sub_le_of_abs_le
    hU hμ hν (one_sub_mem_Ico_of_mem_Ioc hα)

/-- Empirical-to-population CVaR estimation error bound under `|f ξ| ≤ U` (`0 < m`, `α ∈ (0, 1]`):
`|empiricalCvar α (fun i ↦ f (vals i)) - cvar P α f| ≤ (2 * U / α) *
kolmogorovSmirnovDist (empiricalSampleMeasure (fun i ↦ f (vals i))) (P.map f)`. -/
theorem abs_empiricalCvar_sub_cvar_le {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m) {U α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {f : Ξ → ℝ} (hf_meas : AEMeasurable f P) (hf_bound : ∀ ξ, |f ξ| ≤ U) (vals : Fin m → Ξ) :
    |empiricalCvar α (fun i ↦ f (vals i)) - cvar P α f| ≤
      (2 * U / α) * ProbabilityTheory.kolmogorovSmirnovDist
        (empiricalSampleMeasure (fun i ↦ f (vals i))) (P.map f) := by
  have : IsProbabilityMeasure (empiricalSampleMeasure (fun i ↦ f (vals i))) :=
    isProbabilityMeasure_empiricalSampleMeasure hm _
  have : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf_meas).mpr ‹_›
  have hmeas_abs : MeasurableSet {x : ℝ | |x| ≤ U} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  rw [show empiricalCvar α (fun i ↦ f (vals i)) =
      cvarMeasure (empiricalSampleMeasure (fun i ↦ f (vals i))) α by
        rw [empiricalCvar_apply, cvarMeasure_apply], cvar_eq_cvarMeasure_map]
  exact abs_cvarMeasure_sub_le_of_abs_le ((abs_nonneg _).trans (hf_bound (vals ⟨0, hm⟩)))
    (ae_empiricalSampleMeasure_of_forall hm fun i ↦ hf_bound (vals i))
    ((ae_map_iff hf_meas hmeas_abs).mpr (Filter.Eventually.of_forall hf_bound)) hα

/-- Empirical-to-population CVaR estimation error bound for nonnegative bounded costs
`f ξ ∈ [0, U]` (`0 < m`, `α ∈ (0, 1]`):
`|empiricalCvar α (fun i ↦ f (vals i)) - cvar P α f| ≤ (U / α) *
kolmogorovSmirnovDist (empiricalSampleMeasure (fun i ↦ f (vals i))) (P.map f)`. -/
theorem abs_empiricalCvar_sub_cvar_le_of_Icc_zero {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m) {U α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {f : Ξ → ℝ} (hf_meas : AEMeasurable f P) (hf_bound : ∀ ξ, f ξ ∈ Set.Icc 0 U)
    (vals : Fin m → Ξ) :
    |empiricalCvar α (fun i ↦ f (vals i)) - cvar P α f| ≤
      (U / α) * ProbabilityTheory.kolmogorovSmirnovDist
        (empiricalSampleMeasure (fun i ↦ f (vals i))) (P.map f) := by
  have h0 := hf_bound (vals ⟨0, hm⟩)
  have : IsProbabilityMeasure (empiricalSampleMeasure (fun i ↦ f (vals i))) :=
    isProbabilityMeasure_empiricalSampleMeasure hm _
  have : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf_meas).mpr ‹_›
  rw [show empiricalCvar α (fun i ↦ f (vals i)) =
      cvarMeasure (empiricalSampleMeasure (fun i ↦ f (vals i))) α by
        rw [empiricalCvar_apply, cvarMeasure_apply], cvar_eq_cvarMeasure_map]
  exact abs_cvarMeasure_sub_le_of_Icc_zero (h0.1.trans h0.2)
    (ae_empiricalSampleMeasure_of_forall hm fun i ↦ hf_bound (vals i))
    ((ae_map_iff hf_meas measurableSet_Icc).mpr (Filter.Eventually.of_forall hf_bound)) hα

/-- Uniform norm bound `‖onePointGradEst α δ vals u‖ ≤ d * U / δ` for unit direction `‖u‖ = 1`
when `0 < m`, `0 < δ`, `α ∈ (0, 1]`, and `|vals i| ≤ U` for all `i`. -/
theorem norm_onePointGradEst_le {d m : ℕ} (hm : 0 < m) {U α δ : ℝ} (hδ : 0 < δ)
    (hα : α ∈ Set.Ioc 0 1) {vals : Fin m → ℝ} (hvals : ∀ i : Fin m, |vals i| ≤ U)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ‖onePointGradEst α δ vals u‖ ≤ (d : ℝ) * U / δ := by
  have hcvar := abs_empiricalCvar_le hm hα hvals
  rw [onePointGradEst_apply, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) / δ)]
  calc (d : ℝ) / δ * |empiricalCvar α vals| ≤ (d : ℝ) / δ * U := by gcongr
    _ = (d : ℝ) * U / δ := by ring

/-- Algebraic decomposition of `onePointGradEst` into the population one-point spherical integrand
at `xHat` plus the empirical CVaR estimation residual. -/
theorem onePointGradEst_sub_true {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    (α δ : ℝ) (J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (xHat : EuclideanSpace ℝ (Fin d))
    (vals : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    onePointGradEst α δ vals u =
      ((d : ℝ) / δ * cvarCost P α J xHat) • u +
        ((d : ℝ) / δ * (empiricalCvar α vals - cvarCost P α J xHat)) • u := by
  rw [onePointGradEst_apply, ← add_smul]; congr 1; ring

/-- Algebraic decomposition of `twoPointGradEst` into the population `twoPointEstimator` at `x`
plus the antithetic empirical CVaR estimation residual. -/
theorem twoPointGradEst_sub_true {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    (α δ : ℝ) (J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (vals₁ vals₂ : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    twoPointGradEst α δ vals₁ vals₂ u =
      NonsmoothOptimization.twoPointEstimator (cvarCost P α J) δ x u +
        ((d : ℝ) / (2 * δ) * ((empiricalCvar α vals₁ - cvarCost P α J (x + δ • u)) -
          (empiricalCvar α vals₂ - cvarCost P α J (x - δ • u)))) • u := by
  rw [twoPointGradEst_apply, NonsmoothOptimization.twoPointEstimator_def,
    finrank_euclideanSpace_fin, smul_smul, ← add_smul]; congr 1; ring

/-- Population two-point estimator norm bound `‖twoPointEstimator (cvarCost P α J) δ x u‖ ≤ L₀ * d`
for unit direction `‖u‖ = 1` when `0 < δ` and `x ± δ • u ∈ X`. -/
theorem norm_twoPointEstimator_cvarCost_le {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {α δ : ℝ} (hδ : 0 < δ) {L₀ : ℝ≥0}
    {J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (hC_lip : LipschitzOnWith L₀ (cvarCost P α J) X)
    {x u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hxPlus : x + δ • u ∈ X)
    (hxMinus : x - δ • u ∈ X) :
    ‖NonsmoothOptimization.twoPointEstimator (cvarCost P α J) δ x u‖ ≤ (L₀ : ℝ) * (d : ℝ) := by
  have hdist := lipschitzOnWith_iff_dist_le_mul.mp hC_lip (x + δ • u) hxPlus (x - δ • u) hxMinus
  rw [Real.dist_eq, dist_eq_norm, show (x + δ • u) - (x - δ • u) = (2 * δ) • u by module,
    norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * δ)] at hdist
  rw [NonsmoothOptimization.twoPointEstimator_def, finrank_euclideanSpace_fin, smul_smul,
    norm_smul, hu, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) / (2 * δ))]
  calc (d : ℝ) / (2 * δ) * |cvarCost P α J (x + δ • u) - cvarCost P α J (x - δ • u)|
      ≤ (d : ℝ) / (2 * δ) * ((L₀ : ℝ) * (2 * δ)) := by gcongr
    _ = (L₀ : ℝ) * (d : ℝ) := by field_simp [hδ.ne']

/-- Norm bound for `twoPointGradEst` combining the `L₀ * d` population Lipschitz bound with the
finite-sample CVaR estimation errors at `x ± δ • u`. -/
theorem norm_twoPointGradEst_le {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {α δ : ℝ} (hδ : 0 < δ) {L₀ : ℝ≥0}
    {J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} (hC_lip : LipschitzOnWith L₀ (cvarCost P α J) X)
    {x u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hxPlus : x + δ • u ∈ X)
    (hxMinus : x - δ • u ∈ X) (vals₁ vals₂ : Fin m → ℝ) :
    ‖twoPointGradEst α δ vals₁ vals₂ u‖ ≤
      (L₀ : ℝ) * (d : ℝ) +
        (d : ℝ) / (2 * δ) * (|empiricalCvar α vals₁ - cvarCost P α J (x + δ • u)| +
          |empiricalCvar α vals₂ - cvarCost P α J (x - δ • u)|) := by
  rw [twoPointGradEst_sub_true P α δ J x vals₁ vals₂ u]
  refine (norm_add_le _ _).trans (add_le_add
    (norm_twoPointEstimator_cvarCost_le hδ hC_lip hu hxPlus hxMinus) ?_)
  rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) / (2 * δ))]
  gcongr; exact abs_sub _ _

/-- Coarse sample-bounded norm estimate `‖twoPointGradEst α δ vals₁ vals₂ u‖ ≤ d * U / δ` for unit
direction `‖u‖ = 1` when `0 < m`, `0 < δ`, `α ∈ (0, 1]`, and both batches satisfy `|valsᵢ| ≤ U`. -/
theorem norm_twoPointGradEst_le_of_abs_le {d m : ℕ} (hm : 0 < m) {U α δ : ℝ} (hδ : 0 < δ)
    (hα : α ∈ Set.Ioc 0 1) {vals₁ vals₂ : Fin m → ℝ}
    (hvals₁ : ∀ i : Fin m, |vals₁ i| ≤ U) (hvals₂ : ∀ i : Fin m, |vals₂ i| ≤ U)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ‖twoPointGradEst α δ vals₁ vals₂ u‖ ≤ (d : ℝ) * U / δ := by
  have hc₁ := abs_empiricalCvar_le hm hα hvals₁
  have hc₂ := abs_empiricalCvar_le hm hα hvals₂
  rw [twoPointGradEst_apply, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) / (2 * δ))]
  have hdiff : |empiricalCvar α vals₁ - empiricalCvar α vals₂| ≤ 2 * U :=
    (abs_sub _ _).trans (by linarith)
  calc (d : ℝ) / (2 * δ) * |empiricalCvar α vals₁ - empiricalCvar α vals₂|
      ≤ (d : ℝ) / (2 * δ) * (2 * U) := by gcongr
    _ = (d : ℝ) * U / δ := by ring

/-- Pathwise norm bound `‖twoPointGradEst α δ ... u‖ ≤ L₀ * d` when the two perturbed actions
share common random samples `ξ : Fin m → Ξ` (`3two-point.tex:422-427`). -/
theorem norm_twoPointGradEst_common_le {d m : ℕ} {Ξ : Type*} (hm : 0 < m)
    {X : Set (EuclideanSpace ℝ (Fin d))} {α δ : ℝ} (hδ : 0 < δ) (hα : α ∈ Set.Ioc 0 1)
    {L₀ : ℝ≥0} {J : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    (hJ_lip : ∀ ξ : Ξ, LipschitzOnWith L₀ (fun x ↦ J x ξ) X)
    {x u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (hxPlus : x + δ • u ∈ X) (hxMinus : x - δ • u ∈ X) (ξ : Fin m → Ξ) :
    ‖twoPointGradEst α δ (fun i ↦ J (x + δ • u) (ξ i))
      (fun i ↦ J (x - δ • u) (ξ i)) u‖ ≤ (L₀ : ℝ) * (d : ℝ) := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let Q : Measure (Fin m) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))
  have : IsProbabilityMeasure Q :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hdiff_pt (i : Fin m) :
      |J (x + δ • u) (ξ i) - J (x - δ • u) (ξ i)| ≤ (L₀ : ℝ) * (2 * δ) := by
    have hdist := lipschitzOnWith_iff_dist_le_mul.mp (hJ_lip (ξ i))
      (x + δ • u) hxPlus (x - δ • u) hxMinus
    rw [Real.dist_eq, dist_eq_norm, show (x + δ • u) - (x - δ • u) = (2 * δ) • u by module,
      norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * δ)] at hdist
    exact hdist
  have hdiff_cvar :
      |empiricalCvar α (fun i ↦ J (x + δ • u) (ξ i)) -
          empiricalCvar α (fun i ↦ J (x - δ • u) (ξ i))| ≤ (L₀ : ℝ) * (2 * δ) := by
    rw [empiricalCvar_apply, empiricalCvar_apply,
      empiricalSampleMeasure_of_pos hm, empiricalSampleMeasure_of_pos hm,
      TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn,
      TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn,
      ← ProbabilityTheory.rvExpectedShortfall_apply,
      ← ProbabilityTheory.rvExpectedShortfall_apply]
    exact ProbabilityTheory.abs_rvExpectedShortfall_sub_le_of_ae_abs_sub_le
      Integrable.of_finite Integrable.of_finite
      (Filter.Eventually.of_forall hdiff_pt) (one_sub_mem_Ico_of_mem_Ioc hα)
  rw [twoPointGradEst_apply, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) / (2 * δ))]
  calc (d : ℝ) / (2 * δ) * |empiricalCvar α (fun i ↦ J (x + δ • u) (ξ i)) -
        empiricalCvar α (fun i ↦ J (x - δ • u) (ξ i))|
      ≤ (d : ℝ) / (2 * δ) * ((L₀ : ℝ) * (2 * δ)) := by gcongr
    _ = (L₀ : ℝ) * (d : ℝ) := by field_simp [hδ.ne']

end EstimatorBounds

/-! ### 7. Polynomial Batch-Sampling Schedule -/

section SamplingSchedule

/-- Every slot in the polynomial sampling schedule `polySamplingSchedule b a T t` has strictly
positive batch size `0 < m_t` whenever `0 < b`. -/
theorem polySamplingSchedule_pos {b : ℝ} (hb : 0 < b) (a : ℝ) {T : ℕ} (t : Fin T) :
    0 < polySamplingSchedule b a T t := by
  rw [polySamplingSchedule_def]
  exact Nat.ceil_pos.mpr (mul_pos hb
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt t.isLt)) a))

/-- Inverse-square-root sum bound for the polynomial sampling schedule: for `0 < b` and
`0 ≤ a < 2`,
`∑ t : Fin T, 1 / √(polySamplingSchedule b a T t) ≤ (1 / (√b * (1 - a / 2))) * T ^ (1 - a / 2)`. -/
theorem sum_inv_sqrt_polySamplingSchedule_le {b a : ℝ} (hb : 0 < b) (ha0 : 0 ≤ a) (ha2 : a < 2)
    (T : ℕ) :
    ∑ t : Fin T, 1 / Real.sqrt (polySamplingSchedule b a T t : ℝ) ≤
      (1 / (Real.sqrt b * (1 - a / 2))) * (T : ℝ) ^ (1 - a / 2) := by
  have hsqrt_b_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have h1a_pos : 0 < 1 - a / 2 := by linarith
  have hstep (t : Fin T) : 1 / Real.sqrt (polySamplingSchedule b a T t : ℝ) ≤
      (1 / Real.sqrt b) * ((T - t.val : ℕ) : ℝ) ^ (-(a / 2)) := by
    set n : ℕ := T - t.val
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt t.isLt)
    have hceil : b * (n : ℝ) ^ a ≤ (polySamplingSchedule b a T t : ℝ) := by
      rw [polySamplingSchedule_def]; exact Nat.le_ceil _
    have hsqrt_eq : Real.sqrt (b * (n : ℝ) ^ a) = Real.sqrt b * (n : ℝ) ^ (a / 2) := by
      rw [Real.sqrt_mul hb.le, Real.sqrt_eq_rpow ((n : ℝ) ^ a), ← Real.rpow_mul hn_pos.le]
      congr 2; ring
    have hpos_lhs := mul_pos hsqrt_b_pos (Real.rpow_pos_of_pos hn_pos (a / 2))
    calc 1 / Real.sqrt (polySamplingSchedule b a T t : ℝ)
        ≤ 1 / (Real.sqrt b * (n : ℝ) ^ (a / 2)) :=
          one_div_le_one_div_of_le hpos_lhs (hsqrt_eq ▸ Real.sqrt_le_sqrt hceil)
      _ = (1 / Real.sqrt b) * (n : ℝ) ^ (-(a / 2)) := by
          rw [one_div, mul_inv, ← one_div, Real.rpow_neg hn_pos.le]
  have hreindex : ∑ t : Fin T, ((T - t.val : ℕ) : ℝ) ^ (-(a / 2)) =
      ∑ k ∈ Finset.range T, ((k : ℝ) + 1) ^ (-(a / 2)) := by
    refine Finset.sum_bij (fun (t : Fin T) _ ↦ T - 1 - t.val)
      (fun t _ ↦ Finset.mem_range.mpr (by omega)) (fun _ _ _ _ heq ↦ Fin.ext (by omega))
      (fun k hk ↦ ⟨⟨T - 1 - k, by have := Finset.mem_range.mp hk; omega⟩, Finset.mem_univ _,
        by have := Finset.mem_range.mp hk; simp; omega⟩) (fun t _ ↦ ?_)
    rw [show (T - t.val : ℕ) = (T - 1 - t.val) + 1 by omega]; push_cast; rfl
  calc ∑ t : Fin T, 1 / Real.sqrt (polySamplingSchedule b a T t : ℝ)
      ≤ ∑ t : Fin T, (1 / Real.sqrt b) * ((T - t.val : ℕ) : ℝ) ^ (-(a / 2)) :=
        Finset.sum_le_sum fun t _ ↦ hstep t
    _ = (1 / Real.sqrt b) * ∑ k ∈ Finset.range T, ((k : ℝ) + 1) ^ (-(a / 2)) := by
        rw [← Finset.mul_sum, hreindex]
    _ ≤ (1 / Real.sqrt b) * ((T : ℝ) ^ (1 - a / 2) / (1 - a / 2)) :=
        mul_le_mul_of_nonneg_left
          (Optimization.sum_add_one_rpow_neg_le (by linarith) (by linarith) T) (by positivity)
    _ = (1 / (Real.sqrt b * (1 - a / 2))) * (T : ℝ) ^ (1 - a / 2) := by
        field_simp [hsqrt_b_pos.ne', h1a_pos.ne']

end SamplingSchedule

end Papers.arxiv_2409_16866
