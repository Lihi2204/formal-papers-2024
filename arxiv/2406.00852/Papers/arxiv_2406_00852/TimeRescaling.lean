module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Bot, Dang-Khoa Nguyen, "Tikhonov
   regularization of monotone operator flows not only ensures strong convergence of the
   trajectories but also speeds up the vanishing of the residuals", arXiv:2406.00852,
   https://arxiv.org/abs/2406.00852, DOI: https://doi.org/10.1016/j.jco.2026.102029. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2406_00852.Defs
public import Papers.arxiv_2406_00852.TikhonovFlow
public import Papers.arxiv_2406_00852.TikhonovRates

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue

/-!
# First-Order Monotone Operator Flow with Tikhonov Regularization and Time Rescaling

Time-rescaling diffeomorphism, trajectory equivalence, strong convergence to the minimum-norm
solution, asymptotic convergence rates, and velocity-scaling counterexamples for the
time-rescaled Tikhonov monotone operator dynamical system
$$\dot{z}(s) + \beta(s) M(z(s)) + \delta(s) z(s) = 0, \qquad z(s_0) = z_0,$$
on arbitrary infinite-dimensional real Hilbert spaces under standard Lean axioms
(`arXiv:2406.00852`, `main.tex`, Section 2.2 `\label{sec23}`).

## Main declarations

- **Time-rescaling diffeomorphism and integral substitution**:
  `timeRescale`, `invTimeRescale`, `hasDerivWithinAt_timeRescale`, `derivWithin_timeRescale`,
  `hasDerivAt_timeRescale`, `contDiffOn_timeRescale`, `strictMonoOn_timeRescale`,
  `tendsto_timeRescale_atTop`, `mapsTo_timeRescale`, `image_timeRescale_Ici`,
  `bijOn_timeRescale`, `invTimeRescale_mem_Ici`, `timeRescale_invTimeRescale`,
  `invTimeRescale_timeRescale`, `bijOn_invTimeRescale`, `strictMonoOn_invTimeRescale`,
  `continuousOn_invTimeRescale`, `tendsto_invTimeRescale_atTop`,
  `hasDerivWithinAt_invTimeRescale`, `derivWithin_invTimeRescale`, `hasDerivAt_invTimeRescale`,
  `contDiffOn_invTimeRescale`, `integral_comp_timeRescale_mul`,
  `integral_div_comp_invTimeRescale`, `tikhonovGamma_comp_timeRescale`,
  `tikhonovGamma_div_comp_invTimeRescale`.
- **Trajectory and regularity equivalence under time rescaling**:
  `isRescaledTikhonovSol_comp_timeRescale`, `isTikhonovFlowSol_comp_invTimeRescale`,
  `tendsto_zero_comp_invTimeRescale_iff`, `tendsto_zero_comp_timeRescale_iff`,
  `tendsto_integral_comp_invTimeRescale_atTop_iff`, `tendsto_integral_comp_timeRescale_atTop_iff`,
  `isTikhonovReg_comp_invTimeRescale_iff_isRescaledTikhonovReg`.
- **Strong convergence and sharp asymptotic rates**:
  `derivWithin_div_comp_invTimeRescale`, `derivWithin_div_comp_invTimeRescale_eq_logDeriv_sub`,
  `rescaledTikhonov_tendsto_zero_and_nearestPointProj`, `epsInfIndex_eq_deltaInfIndex`,
  `epsSupIndex_eq_deltaSupIndex`, `derivWithin_eq_smul_comp_timeRescale`,
  `rescaledTikhonov_rates_and_tendsto_of_deltaIndex`.
- **Velocity-scaling counterexamples**:
  `planarRot`, `rescaledTikhonov_supercritical_vel_counterexample`,
  `rescaledTikhonov_subcritical_vel_counterexample`.

## Source correspondence

Anchored to `main.tex` (`\label{sec23}`):

- `\label{defi:tau}`, `\label{defi:d-sigma}`, `\label{rescaling:eq:exp}`:
  `timeRescale`, `invTimeRescale`, inverse-derivative formulas, and integral/`tikhonovGamma`
  identities.
- `\label{prop:time-rescaling}`:
  `isRescaledTikhonovSol_comp_timeRescale`, `isTikhonovFlowSol_comp_invTimeRescale`,
  `tendsto_zero_comp_invTimeRescale_iff`, `tendsto_integral_comp_invTimeRescale_atTop_iff`, and
  `isTikhonovReg_comp_invTimeRescale_iff_isRescaledTikhonovReg`.
- `\label{der:eps-sigma}`, `\label{thm:rescaling}`:
  `derivWithin_div_comp_invTimeRescale`, `derivWithin_div_comp_invTimeRescale_eq_logDeriv_sub`,
  and `rescaledTikhonov_tendsto_zero_and_nearestPointProj`.
- `\label{der:inverse:eps-sigma}`, `\label{thm:rescaling:rates}`:
  `epsInfIndex_eq_deltaInfIndex`, `epsSupIndex_eq_deltaSupIndex`,
  `derivWithin_eq_smul_comp_timeRescale`, and `rescaledTikhonov_rates_and_tendsto_of_deltaIndex`.

## Formalization notes

In `main.tex` (`arXiv:2406.00852`, `\label{thm:rescaling:rates}`,
display `\label{rescaling:eps:rates}`, lines 1113–1116), the velocity bound is printed as
$\|\dot{z}(s)\| = \mathcal{O}(1 / \gamma_\delta(t))$ when $1 < \delta_i$ or
$\delta_i = \delta_s = 1$, and $\|\dot{z}(s)\| = \mathcal{O}(\delta(s) / \beta(s))$ when
$-1 < \delta_i \le \delta_s < 1$, omitting the chain-rule factor $\beta(s)$ derived at the end
of the paper's own proof (`main.tex` line 1156:
$\|\dot{z}(s)\| = \beta(s)\|\dot{x}(\tau(s))\|$; note also the variable typo $t$ for $s$ in
$\gamma_\delta(t)$). Both unmultiplied velocity bounds fail under all standing assumptions:
`rescaledTikhonov_supercritical_vel_counterexample` refutes the supercritical bound on
`EuclideanSpace ℝ (Fin 2)` with planar rotation, $\beta(s) = s^2$, and $\delta(s) = 2/s$, while
`rescaledTikhonov_subcritical_vel_counterexample` refutes the subcritical bound on `ℝ` with
$M(x) = x - 1$, $\beta(s) = 2 s e^{s^2}$, and $\delta(s) = 4 s$. The sharp repaired rates
$\|\dot{z}(s)\| = \mathcal{O}(\beta(s) / \gamma_\delta(s))$ and
$\|\dot{z}(s)\| = \mathcal{O}(\delta(s))$ are proved in
`rescaledTikhonov_rates_and_tendsto_of_deltaIndex`.
-/

public section

namespace Papers.arxiv_2406_00852

open Asymptotics Filter MeasureTheory MonotoneEquation Set
open scoped Topology InnerProductSpace NNReal ENNReal

/-! ### Section 1: Time-Rescaling Diffeomorphism and Integral Substitution -/

section TimeRescaleDiffeo

private lemma hasDerivWithinAt_integral_Ici_local {β : ℝ → ℝ} {s₀ s : ℝ}
    (hβ : ContinuousOn β (Set.Ici s₀)) (hs : s₀ ≤ s) :
    HasDerivWithinAt (fun u ↦ ∫ r in s₀..u, β r) (β s) (Set.Ici s₀) s := by
  rcases hs.eq_or_lt with rfl | hs_lt
  · have hmeas : StronglyMeasurableAtFilter β (𝓝[>] s₀) :=
      (hβ.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi s₀
    exact intervalIntegral.integral_hasDerivWithinAt_right IntervalIntegrable.refl hmeas
      ((hβ s₀ le_rfl).mono Ioi_subset_Ici_self)
  · have hint : IntervalIntegrable β volume s₀ s :=
      (hβ.mono (by rw [uIcc_of_le hs]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter β (𝓝 s) :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hβ.mono Ioi_subset_Ici_self) s hs_lt
    exact (intervalIntegral.integral_hasDerivAt_right hint hmeas
      ((hβ s hs).continuousAt (Ici_mem_nhds hs_lt))).hasDerivWithinAt

/-- Forward time-rescaling map $\tau(s) = t_0 + \int_{s_0}^s \beta(u)\,du$ mapping $[s_0, +\infty)$
onto $[t_0, +\infty)$. -/
noncomputable def timeRescale (s₀ t₀ : ℝ) (β : ℝ → ℝ) (s : ℝ) : ℝ :=
  t₀ + ∫ u in s₀..s, β u

/-- Unapplied definition of `timeRescale`. -/
theorem timeRescale_def (s₀ t₀ : ℝ) (β : ℝ → ℝ) :
    timeRescale s₀ t₀ β = fun s ↦ t₀ + ∫ u in s₀..s, β u := by
  rfl

/-- Evaluation formula for `timeRescale`. -/
@[simp, grind =]
theorem timeRescale_apply (s₀ t₀ : ℝ) (β : ℝ → ℝ) (s : ℝ) :
    timeRescale s₀ t₀ β s = t₀ + ∫ u in s₀..s, β u := by
  rfl

/-- Initial-time normalization $\tau(s_0) = t_0$. -/
@[grind =]
theorem timeRescale_self (s₀ t₀ : ℝ) (β : ℝ → ℝ) :
    timeRescale s₀ t₀ β s₀ = t₀ := by
  simp [timeRescale_apply]

/-- Right-derivative $\dot{\tau}(s) = \beta(s)$ within $[s_0, +\infty)$ for continuous $\beta$. -/
theorem hasDerivWithinAt_timeRescale {s₀ : ℝ} (t₀ : ℝ) {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) {s : ℝ} (hs : s₀ ≤ s) :
    HasDerivWithinAt (timeRescale s₀ t₀ β) (β s) (Set.Ici s₀) s := by
  rw [timeRescale_def]
  exact (hasDerivWithinAt_integral_Ici_local hβ_cont hs).const_add t₀

/-- Formula for `derivWithin` of `timeRescale` on $[s_0, +\infty)$. -/
theorem derivWithin_timeRescale {s₀ : ℝ} (t₀ : ℝ) {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) {s : ℝ} (hs : s₀ ≤ s) :
    derivWithin (timeRescale s₀ t₀ β) (Set.Ici s₀) s = β s :=
  (hasDerivWithinAt_timeRescale t₀ hβ_cont hs).derivWithin (uniqueDiffOn_Ici s₀ s hs)

/-- Interior derivative $\dot{\tau}(s) = \beta(s)$ for $s > s_0$. -/
theorem hasDerivAt_timeRescale {s₀ : ℝ} (t₀ : ℝ) {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) {s : ℝ} (hs : s₀ < s) :
    HasDerivAt (timeRescale s₀ t₀ β) (β s) s :=
  (hasDerivWithinAt_timeRescale t₀ hβ_cont hs.le).hasDerivAt (Ici_mem_nhds hs)

/-- Formula for `deriv` of `timeRescale` for $s > s_0$. -/
theorem deriv_timeRescale {s₀ : ℝ} (t₀ : ℝ) {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) {s : ℝ} (hs : s₀ < s) :
    deriv (timeRescale s₀ t₀ β) s = β s :=
  (hasDerivAt_timeRescale t₀ hβ_cont hs).deriv

/-- Continuity of `timeRescale` on $[s_0, +\infty)$ when $\beta$ is continuous on $[s_0, +\infty)$.
-/
theorem continuousOn_timeRescale {s₀ : ℝ} (t₀ : ℝ) {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) :
    ContinuousOn (timeRescale s₀ t₀ β) (Set.Ici s₀) :=
  fun _ hs ↦ (hasDerivWithinAt_timeRescale t₀ hβ_cont hs).continuousWithinAt

/-- Continuous differentiability of `timeRescale` on $[s_0, +\infty)$ when $\beta$ is continuous
on $[s_0, +\infty)$. -/
theorem contDiffOn_timeRescale {s₀ : ℝ} (t₀ : ℝ) {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) :
    ContDiffOn ℝ 1 (timeRescale s₀ t₀ β) (Set.Ici s₀) := by
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici s₀)]
  refine ⟨fun s hs ↦ (hasDerivWithinAt_timeRescale t₀ hβ_cont hs).differentiableWithinAt,
    by simp, contDiffOn_zero.mpr ?_⟩
  exact hβ_cont.congr fun s hs ↦ derivWithin_timeRescale t₀ hβ_cont hs

/-- Strict monotonicity of `timeRescale` on $[s_0, +\infty)$ when $\beta > 0$ on $[s_0, +\infty)$.
-/
theorem strictMonoOn_timeRescale {s₀ : ℝ} (t₀ : ℝ) {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s) :
    StrictMonoOn (timeRescale s₀ t₀ β) (Set.Ici s₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici s₀) (continuousOn_timeRescale t₀ hβ_cont) ?_
  rw [interior_Ici]
  intro s (hs : s₀ < s)
  rw [deriv_timeRescale t₀ hβ_cont hs]
  exact hβ_pos s hs.le

/-- `timeRescale` maps $[s_0, +\infty)$ into $[t_0, +\infty)$ when $\beta > 0$ on $[s_0, +\infty)$.
-/
theorem mapsTo_timeRescale {s₀ : ℝ} (t₀ : ℝ) {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s) :
    Set.MapsTo (timeRescale s₀ t₀ β) (Set.Ici s₀) (Set.Ici t₀) := by
  intro s hs
  change t₀ ≤ timeRescale s₀ t₀ β s
  have hle := (strictMonoOn_timeRescale t₀ hβ_cont hβ_pos).monotoneOn le_rfl hs hs
  rwa [timeRescale_self] at hle

/-- Divergence $\tau(s) \to +\infty$ as $s \to +\infty$ when $\int_{s_0}^{+\infty} \beta = +\infty$.
-/
theorem tendsto_timeRescale_atTop {s₀ : ℝ} (t₀ : ℝ) {β : ℝ → ℝ}
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) :
    Tendsto (timeRescale s₀ t₀ β) atTop atTop := by
  rw [timeRescale_def]
  exact tendsto_const_nhds.add_atTop hβ_div

/-- Surjectivity of `timeRescale` from $[s_0, +\infty)$ onto $[t_0, +\infty)$. -/
theorem image_timeRescale_Ici {s₀ : ℝ} (t₀ : ℝ) {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) :
    timeRescale s₀ t₀ β '' Set.Ici s₀ = Set.Ici t₀ := by
  refine Subset.antisymm (mapsTo_timeRescale t₀ hβ_cont hβ_pos).image_subset ?_
  intro t (ht : t₀ ≤ t)
  obtain ⟨S, hSt, hSs₀⟩ :=
    (((tendsto_timeRescale_atTop t₀ hβ_div).eventually_ge_atTop t).and
      (eventually_ge_atTop s₀)).exists
  have hivt := intermediate_value_Icc hSs₀
    ((continuousOn_timeRescale t₀ hβ_cont).mono Icc_subset_Ici_self)
  have hmem : t ∈ Set.Icc (timeRescale s₀ t₀ β s₀) (timeRescale s₀ t₀ β S) := by
    rw [timeRescale_self]; exact ⟨ht, hSt⟩
  exact image_mono Icc_subset_Ici_self (hivt hmem)

/-- `timeRescale` restricts to a bijection between $[s_0, +\infty)$ and $[t_0, +\infty)$. -/
theorem bijOn_timeRescale {s₀ : ℝ} (t₀ : ℝ) {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) :
    Set.BijOn (timeRescale s₀ t₀ β) (Set.Ici s₀) (Set.Ici t₀) :=
  ⟨mapsTo_timeRescale t₀ hβ_cont hβ_pos, (strictMonoOn_timeRescale t₀ hβ_cont hβ_pos).injOn,
    by rw [SurjOn, image_timeRescale_Ici t₀ hβ_cont hβ_pos hβ_div]⟩

/-- Inverse time-rescaling map $\sigma : \mathbb{R} \to \mathbb{R}$ equal on $[t_0, +\infty)$ to
the unique $s \ge s_0$ satisfying $\tau(s) = t$, and defaulting to $s_0$ for $t \le t_0$. -/
noncomputable def invTimeRescale (s₀ t₀ : ℝ) (β : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if h : t₀ < t ∧ ∃ s ≥ s₀, timeRescale s₀ t₀ β s = t then Classical.choose h.2 else s₀

/-- Unapplied definition of `invTimeRescale`. -/
theorem invTimeRescale_def (s₀ t₀ : ℝ) (β : ℝ → ℝ) :
    invTimeRescale s₀ t₀ β = fun t ↦ by
      classical
      exact if h : t₀ < t ∧ ∃ s ≥ s₀, timeRescale s₀ t₀ β s = t then
        Classical.choose h.2 else s₀ := by
  rfl

/-- Initial-time normalization $\sigma(t_0) = s_0$. -/
@[simp, grind =]
theorem invTimeRescale_self (s₀ t₀ : ℝ) (β : ℝ → ℝ) :
    invTimeRescale s₀ t₀ β t₀ = s₀ := by
  rw [invTimeRescale_def]
  simp

/-- Default value $\sigma(t) = s_0$ for $t \le t_0$. -/
theorem invTimeRescale_of_le {s₀ t₀ : ℝ} (β : ℝ → ℝ) {t : ℝ} (ht : t ≤ t₀) :
    invTimeRescale s₀ t₀ β t = s₀ := by
  rw [invTimeRescale_def]
  dsimp only
  split_ifs with h
  · exact absurd h.1 (not_lt_of_ge ht)
  · rfl

/-- For $t \ge t_0$, the inverse time-rescaling satisfies $\sigma(t) \ge s_0$. -/
theorem invTimeRescale_mem_Ici {s₀ t₀ : ℝ} {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) {t : ℝ} (ht : t₀ ≤ t) :
    s₀ ≤ invTimeRescale s₀ t₀ β t := by
  rcases ht.eq_or_lt with rfl | ht_lt
  · simp
  · have hex : ∃ s ≥ s₀, timeRescale s₀ t₀ β s = t := by
      have hmem : t ∈ timeRescale s₀ t₀ β '' Set.Ici s₀ := by
        rw [image_timeRescale_Ici t₀ hβ_cont hβ_pos hβ_div]; exact ht
      rcases hmem with ⟨s, hs, hst⟩
      exact ⟨s, hs, hst⟩
    rw [invTimeRescale_def]
    dsimp only
    split_ifs with h
    · exact (Classical.choose_spec h.2).1
    · exact absurd ⟨ht_lt, hex⟩ h

/-- Right-inverse identity $\tau(\sigma(t)) = t$ for every $t \ge t_0$. -/
theorem timeRescale_invTimeRescale {s₀ t₀ : ℝ} {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) {t : ℝ} (ht : t₀ ≤ t) :
    timeRescale s₀ t₀ β (invTimeRescale s₀ t₀ β t) = t := by
  rcases ht.eq_or_lt with rfl | ht_lt
  · simp
  · have hex : ∃ s ≥ s₀, timeRescale s₀ t₀ β s = t := by
      have hmem : t ∈ timeRescale s₀ t₀ β '' Set.Ici s₀ := by
        rw [image_timeRescale_Ici t₀ hβ_cont hβ_pos hβ_div]; exact ht
      rcases hmem with ⟨s, hs, hst⟩
      exact ⟨s, hs, hst⟩
    have hinv : invTimeRescale s₀ t₀ β t = Classical.choose hex := by
      rw [invTimeRescale_def]
      dsimp only
      split_ifs with h
      · rfl
      · exact absurd ⟨ht_lt, hex⟩ h
    rw [hinv]
    exact (Classical.choose_spec hex).2

/-- Left-inverse identity $\sigma(\tau(s)) = s$ for every $s \ge s_0$. -/
theorem invTimeRescale_timeRescale {s₀ : ℝ} (t₀ : ℝ) {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) {s : ℝ} (hs : s₀ ≤ s) :
    invTimeRescale s₀ t₀ β (timeRescale s₀ t₀ β s) = s := by
  have ht : t₀ ≤ timeRescale s₀ t₀ β s := mapsTo_timeRescale t₀ hβ_cont hβ_pos hs
  exact (strictMonoOn_timeRescale t₀ hβ_cont hβ_pos).injOn
    (invTimeRescale_mem_Ici hβ_cont hβ_pos hβ_div ht) hs
    (timeRescale_invTimeRescale hβ_cont hβ_pos hβ_div ht)

/-- `invTimeRescale` maps $[t_0, +\infty)$ into $[s_0, +\infty)$. -/
theorem mapsTo_invTimeRescale {s₀ : ℝ} (t₀ : ℝ) {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) :
    Set.MapsTo (invTimeRescale s₀ t₀ β) (Set.Ici t₀) (Set.Ici s₀) :=
  fun _ ht ↦ invTimeRescale_mem_Ici hβ_cont hβ_pos hβ_div ht

/-- `invTimeRescale` restricts to a bijection between $[t_0, +\infty)$ and $[s_0, +\infty)$. -/
theorem bijOn_invTimeRescale {s₀ : ℝ} (t₀ : ℝ) {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) :
    Set.BijOn (invTimeRescale s₀ t₀ β) (Set.Ici t₀) (Set.Ici s₀) := by
  refine ⟨mapsTo_invTimeRescale t₀ hβ_cont hβ_pos hβ_div, ?_, ?_⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [← timeRescale_invTimeRescale hβ_cont hβ_pos hβ_div ht₁,
      ← timeRescale_invTimeRescale hβ_cont hβ_pos hβ_div ht₂, heq]
  · intro s hs
    exact ⟨timeRescale s₀ t₀ β s, mapsTo_timeRescale t₀ hβ_cont hβ_pos hs,
      invTimeRescale_timeRescale t₀ hβ_cont hβ_pos hβ_div hs⟩

/-- Strict monotonicity of `invTimeRescale` on $[t_0, +\infty)$. -/
theorem strictMonoOn_invTimeRescale {s₀ : ℝ} (t₀ : ℝ) {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) :
    StrictMonoOn (invTimeRescale s₀ t₀ β) (Set.Ici t₀) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  by_contra hge
  have hle : invTimeRescale s₀ t₀ β t₂ ≤ invTimeRescale s₀ t₀ β t₁ := le_of_not_gt hge
  have hmono := (strictMonoOn_timeRescale t₀ hβ_cont hβ_pos).monotoneOn
    (invTimeRescale_mem_Ici hβ_cont hβ_pos hβ_div ht₂)
    (invTimeRescale_mem_Ici hβ_cont hβ_pos hβ_div ht₁) hle
  rw [timeRescale_invTimeRescale hβ_cont hβ_pos hβ_div ht₁,
    timeRescale_invTimeRescale hβ_cont hβ_pos hβ_div ht₂] at hmono
  exact not_le_of_gt hlt hmono

/-- Continuity of `invTimeRescale` on $[t_0, +\infty)$. -/
theorem continuousOn_invTimeRescale {s₀ : ℝ} (t₀ : ℝ) {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) :
    ContinuousOn (invTimeRescale s₀ t₀ β) (Set.Ici t₀) := by
  let e : Set.Ici t₀ ≃o Set.Ici s₀ :=
    { toFun := fun t ↦ ⟨invTimeRescale s₀ t₀ β t.1,
        invTimeRescale_mem_Ici hβ_cont hβ_pos hβ_div t.2⟩
      invFun := fun s ↦ ⟨timeRescale s₀ t₀ β s.1, mapsTo_timeRescale t₀ hβ_cont hβ_pos s.2⟩
      left_inv := fun t ↦ Subtype.ext (timeRescale_invTimeRescale hβ_cont hβ_pos hβ_div t.2)
      right_inv := fun s ↦ Subtype.ext (invTimeRescale_timeRescale t₀ hβ_cont hβ_pos hβ_div s.2)
      map_rel_iff' := @fun t₁ t₂ ↦
        (strictMonoOn_invTimeRescale t₀ hβ_cont hβ_pos hβ_div).le_iff_le t₁.2 t₂.2 }
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp e.continuous

/-- Divergence $\sigma(t) \to +\infty$ as $t \to +\infty$. -/
theorem tendsto_invTimeRescale_atTop {s₀ : ℝ} (t₀ : ℝ) {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) :
    Tendsto (invTimeRescale s₀ t₀ β) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  let S : ℝ := max s₀ B
  have hS : s₀ ≤ S := le_max_left s₀ B
  filter_upwards [eventually_ge_atTop (max t₀ (timeRescale s₀ t₀ β S))] with t ht
  have ht₀ : t₀ ≤ t := (le_max_left t₀ _).trans ht
  have hτS : timeRescale s₀ t₀ β S ≤ timeRescale s₀ t₀ β (invTimeRescale s₀ t₀ β t) := by
    rw [timeRescale_invTimeRescale hβ_cont hβ_pos hβ_div ht₀]
    exact (le_max_right t₀ _).trans ht
  have hS_le : S ≤ invTimeRescale s₀ t₀ β t :=
    ((strictMonoOn_timeRescale t₀ hβ_cont hβ_pos).le_iff_le hS
      (invTimeRescale_mem_Ici hβ_cont hβ_pos hβ_div ht₀)).mp hτS
  exact (le_max_right s₀ B).trans hS_le

/-- Right-derivative $\dot{\sigma}(t) = 1 / \beta(\sigma(t))$ within $[t_0, +\infty)$. -/
theorem hasDerivWithinAt_invTimeRescale {s₀ t₀ : ℝ} {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt (invTimeRescale s₀ t₀ β)
      (1 / β (invTimeRescale s₀ t₀ β t)) (Set.Ici t₀) t := by
  have hs : s₀ ≤ invTimeRescale s₀ t₀ β t := invTimeRescale_mem_Ici hβ_cont hβ_pos hβ_div ht
  have hd_τ : Tendsto (slope (timeRescale s₀ t₀ β) (invTimeRescale s₀ t₀ β t))
      (𝓝[Set.Ici s₀ \ {invTimeRescale s₀ t₀ β t}] (invTimeRescale s₀ t₀ β t))
      (𝓝 (β (invTimeRescale s₀ t₀ β t))) :=
    hasDerivWithinAt_iff_tendsto_slope.mp (hasDerivWithinAt_timeRescale t₀ hβ_cont hs)
  have hσ_maps : MapsTo (invTimeRescale s₀ t₀ β)
      (Set.Ici t₀ \ {t}) (Set.Ici s₀ \ {invTimeRescale s₀ t₀ β t}) := by
    rintro r ⟨hr, hrt⟩
    refine ⟨invTimeRescale_mem_Ici hβ_cont hβ_pos hβ_div hr, fun heq ↦ hrt ?_⟩
    rw [Set.mem_singleton_iff] at heq ⊢
    rw [← timeRescale_invTimeRescale hβ_cont hβ_pos hβ_div hr,
      ← timeRescale_invTimeRescale hβ_cont hβ_pos hβ_div ht, heq]
  have hσ_tend : Tendsto (invTimeRescale s₀ t₀ β)
      (𝓝[Set.Ici t₀ \ {t}] t)
      (𝓝[Set.Ici s₀ \ {invTimeRescale s₀ t₀ β t}] (invTimeRescale s₀ t₀ β t)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuousOn_invTimeRescale t₀ hβ_cont hβ_pos hβ_div t ht).mono sdiff_subset,
        eventually_mem_nhdsWithin.mono fun _ hr ↦ hσ_maps hr⟩
  have hinv_slope : Tendsto
      (fun r ↦ ((slope (timeRescale s₀ t₀ β) (invTimeRescale s₀ t₀ β t) ∘
        invTimeRescale s₀ t₀ β) r)⁻¹)
      (𝓝[Set.Ici t₀ \ {t}] t) (𝓝 (1 / β (invTimeRescale s₀ t₀ β t))) := by
    simpa only [one_div] using (hd_τ.comp hσ_tend).inv₀ (hβ_pos _ hs).ne'
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine hinv_slope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r ⟨hr, _⟩
  dsimp only [Function.comp_apply]
  rw [slope_def_field, slope_def_field,
    timeRescale_invTimeRescale hβ_cont hβ_pos hβ_div hr,
    timeRescale_invTimeRescale hβ_cont hβ_pos hβ_div ht, inv_div]

/-- Formula for `derivWithin` of `invTimeRescale` on $[t_0, +\infty)$. -/
theorem derivWithin_invTimeRescale {s₀ t₀ : ℝ} {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) {t : ℝ} (ht : t₀ ≤ t) :
    derivWithin (invTimeRescale s₀ t₀ β) (Set.Ici t₀) t =
      1 / β (invTimeRescale s₀ t₀ β t) :=
  (hasDerivWithinAt_invTimeRescale hβ_cont hβ_pos hβ_div ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)

/-- Interior derivative $\dot{\sigma}(t) = 1 / \beta(\sigma(t))$ for $t > t_0$. -/
theorem hasDerivAt_invTimeRescale {s₀ t₀ : ℝ} {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (invTimeRescale s₀ t₀ β) (1 / β (invTimeRescale s₀ t₀ β t)) t :=
  (hasDerivWithinAt_invTimeRescale hβ_cont hβ_pos hβ_div ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Formula for `deriv` of `invTimeRescale` for $t > t_0$. -/
theorem deriv_invTimeRescale {s₀ t₀ : ℝ} {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) {t : ℝ} (ht : t₀ < t) :
    deriv (invTimeRescale s₀ t₀ β) t = 1 / β (invTimeRescale s₀ t₀ β t) :=
  (hasDerivAt_invTimeRescale hβ_cont hβ_pos hβ_div ht).deriv

/-- Continuous differentiability of `invTimeRescale` on $[t_0, +\infty)$. -/
theorem contDiffOn_invTimeRescale {s₀ : ℝ} (t₀ : ℝ) {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) :
    ContDiffOn ℝ 1 (invTimeRescale s₀ t₀ β) (Set.Ici t₀) := by
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici t₀)]
  refine ⟨fun t ht ↦
      (hasDerivWithinAt_invTimeRescale hβ_cont hβ_pos hβ_div ht).differentiableWithinAt,
    by simp, contDiffOn_zero.mpr ?_⟩
  have hcont_rhs : ContinuousOn (fun t ↦ 1 / β (invTimeRescale s₀ t₀ β t)) (Set.Ici t₀) :=
    continuousOn_const.div
      (hβ_cont.comp (continuousOn_invTimeRescale t₀ hβ_cont hβ_pos hβ_div)
        (mapsTo_invTimeRescale t₀ hβ_cont hβ_pos hβ_div))
      fun t ht ↦ (hβ_pos _ (invTimeRescale_mem_Ici hβ_cont hβ_pos hβ_div ht)).ne'
  exact hcont_rhs.congr fun t ht ↦ derivWithin_invTimeRescale hβ_cont hβ_pos hβ_div ht

/-- Forward substitution $\int_{s_0}^s \varepsilon(\tau(u))\beta(u)\,du =
\int_{t_0}^{\tau(s)} \varepsilon(r)\,dr$ for $s \ge s_0$. -/
theorem integral_comp_timeRescale_mul {s₀ : ℝ} (t₀ : ℝ) {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (ε : ℝ → ℝ) {s : ℝ} (hs : s₀ ≤ s) :
    ∫ u in s₀..s, ε (timeRescale s₀ t₀ β u) * β u =
      ∫ r in t₀..timeRescale s₀ t₀ β s, ε r := by
  have hcont : ContinuousOn (timeRescale s₀ t₀ β) (uIcc s₀ s) :=
    (continuousOn_timeRescale t₀ hβ_cont).mono (by rw [uIcc_of_le hs]; exact Icc_subset_Ici_self)
  have hchg := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := ε) hcont
    (fun u hu ↦ hasDerivAt_timeRescale t₀ hβ_cont (by rw [min_eq_left hs] at hu; exact hu.1))
    (fun u hu ↦ (hβ_pos u (by rw [min_eq_left hs] at hu; exact hu.1.le)).le)
  simpa only [Function.comp_apply, timeRescale_self] using hchg

/-- Inverse substitution $\int_{t_0}^t \frac{\delta(\sigma(r))}{\beta(\sigma(r))}\,dr =
\int_{s_0}^{\sigma(t)} \delta(u)\,du$ for $t \ge t_0$. -/
theorem integral_div_comp_invTimeRescale {s₀ t₀ : ℝ} {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop)
    (δ : ℝ → ℝ) {t : ℝ} (ht : t₀ ≤ t) :
    ∫ r in t₀..t, δ (invTimeRescale s₀ t₀ β r) / β (invTimeRescale s₀ t₀ β r) =
      ∫ u in s₀..invTimeRescale s₀ t₀ β t, δ u := by
  have hcont : ContinuousOn (invTimeRescale s₀ t₀ β) (uIcc t₀ t) :=
    (continuousOn_invTimeRescale t₀ hβ_cont hβ_pos hβ_div).mono
      (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)
  have hchg := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := δ) hcont
    (fun r hr ↦ hasDerivAt_invTimeRescale hβ_cont hβ_pos hβ_div
      (by rw [min_eq_left ht] at hr; exact hr.1))
    (fun r hr ↦ by
      rw [min_eq_left ht] at hr
      exact one_div_nonneg.mpr
        (hβ_pos _ (invTimeRescale_mem_Ici hβ_cont hβ_pos hβ_div hr.1.le)).le)
  rw [invTimeRescale_self] at hchg
  refine (intervalIntegral.integral_congr fun r _ ↦ ?_).trans hchg
  dsimp only [Function.comp_apply]
  rw [div_eq_mul_one_div]

/-- Integrating-factor identity $\gamma_\varepsilon(\tau(s)) = \gamma_{\varepsilon \circ \tau \cdot
\beta}(s)$ for $s \ge s_0$. -/
theorem tikhonovGamma_comp_timeRescale {s₀ : ℝ} (t₀ : ℝ) {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (ε : ℝ → ℝ) {s : ℝ} (hs : s₀ ≤ s) :
    tikhonovGamma t₀ ε (timeRescale s₀ t₀ β s) =
      tikhonovGamma s₀ (fun u ↦ ε (timeRescale s₀ t₀ β u) * β u) s := by
  simp only [tikhonovGamma_apply, integral_comp_timeRescale_mul t₀ hβ_cont hβ_pos ε hs]

/-- Integrating-factor identity $\gamma_{\delta \circ \sigma / \beta \circ \sigma}(t) =
\gamma_\delta(\sigma(t))$ for $t \ge t_0$. -/
theorem tikhonovGamma_div_comp_invTimeRescale {s₀ t₀ : ℝ} {β : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop)
    (δ : ℝ → ℝ) {t : ℝ} (ht : t₀ ≤ t) :
    tikhonovGamma t₀
        (fun r ↦ δ (invTimeRescale s₀ t₀ β r) / β (invTimeRescale s₀ t₀ β r)) t =
      tikhonovGamma s₀ δ (invTimeRescale s₀ t₀ β t) := by
  simp only [tikhonovGamma_apply, integral_div_comp_invTimeRescale hβ_cont hβ_pos hβ_div δ ht]

end TimeRescaleDiffeo

/-! ### Section 2: Trajectory and Regularity Equivalence Under Time Rescaling -/

section TrajectoryEquivalence

private lemma ae_comp_of_monotoneOn_hasDerivWithinAt_pos {a b : ℝ} {f f' : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Set.Ici a)) (hf_maps : MapsTo f (Set.Ici a) (Set.Ici b))
    (hf' : ∀ x ∈ Set.Ici a, HasDerivWithinAt f (f' x) (Set.Ici a) x)
    (hf'_cont : ContinuousOn f' (Set.Ici a)) (hf'_pos : ∀ x ∈ Set.Ici a, 0 < f' x)
    {P : ℝ → Prop} (hP : ∀ᵐ y ∂volume.restrict (Set.Ici b), P y) :
    ∀ᵐ x ∂volume.restrict (Set.Ici a), P (f x) := by
  have hN_zero : volume ({y | ¬ P y} ∩ Set.Ici b) = 0 := by
    rw [← Measure.restrict_apply' measurableSet_Ici]
    exact hP
  obtain ⟨B, hNB, hB_meas, hB_zero⟩ := exists_measurable_superset_of_null hN_zero
  let u : ℝ → ℝ≥0∞ := B.indicator 1
  have hu_meas : Measurable u := measurable_const.indicator hB_meas
  have hu_img : ∫⁻ y in f '' Set.Ici a, u y = 0 :=
    le_antisymm ((setLIntegral_le_lintegral _ _).trans_eq
      ((lintegral_indicator_one hB_meas).trans hB_zero)) zero_le
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    measurableSet_Ici hf' hf_mono u
  rw [hu_img] at hjac
  have hf_cont : ContinuousOn f (Set.Ici a) := fun x hx ↦ (hf' x hx).continuousWithinAt
  let f_ext : ℝ → ℝ := fun x ↦ f (max x a)
  let f'_ext : ℝ → ℝ := fun x ↦ f' (max x a)
  have hf_ext_cont : Continuous f_ext :=
    hf_cont.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x a
  have hf'_ext_cont : Continuous f'_ext :=
    hf'_cont.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x a
  have hmeas_prod : Measurable fun x ↦ ENNReal.ofReal (f'_ext x) * u (f_ext x) :=
    (ENNReal.continuous_ofReal.comp hf'_ext_cont).measurable.mul
      (hu_meas.comp hf_ext_cont.measurable)
  have hcongr : ∫⁻ x in Set.Ici a, ENNReal.ofReal (f'_ext x) * u (f_ext x) = 0 :=
    (setLIntegral_congr_fun measurableSet_Ici
      (f := fun x ↦ ENNReal.ofReal (f'_ext x) * u (f_ext x))
      (g := fun x ↦ ENNReal.ofReal (f' x) * u (f x))
      fun x (hx : a ≤ x) ↦ by simp only [f_ext, f'_ext, max_eq_left hx]).trans hjac.symm
  have hae_zero := (lintegral_eq_zero_iff hmeas_prod).mp hcongr
  filter_upwards [hae_zero, self_mem_ae_restrict measurableSet_Ici] with x hx0 (hx : a ≤ x)
  simp only [f_ext, f'_ext, max_eq_left hx, Pi.zero_apply, mul_eq_zero] at hx0
  have hpos_ne : ENNReal.ofReal (f' x) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (hf'_pos x hx)).ne'
  have hu0 : u (f x) = 0 := hx0.resolve_left hpos_ne
  by_contra hnotP
  have hmemB : f x ∈ B := hNB ⟨hnotP, hf_maps hx⟩
  simp [u, Set.indicator_of_mem hmemB] at hu0

private lemma ae_deriv_comp_Ici_of_hasDerivWithinAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {u : ℝ → H} {a b : ℝ} {f f' : ℝ → ℝ}
    (hu : ∀ B ≥ b, AbsolutelyContinuousOnInterval u b B)
    (hfa : f a = b) (hf_maps : MapsTo f (Set.Ici a) (Set.Ici b))
    (hf' : ∀ x ∈ Set.Ici a, HasDerivWithinAt f (f' x) (Set.Ici a) x)
    (hf'_nonneg : ∀ x ∈ Set.Ici a, 0 ≤ f' x) :
    ∀ᵐ x ∂volume.restrict (Set.Ici a), deriv (u ∘ f) x = f' x • deriv u (f x) := by
  have hf_cont : ContinuousOn f (Set.Ici a) := fun x hx ↦ (hf' x hx).continuousWithinAt
  have hiunion : Set.Ioi a = ⋃ n : ℕ, Set.Ioo a (a + ((n : ℝ) + 1)) := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioo]
    refine ⟨fun hx ↦ ⟨⌊x - a⌋₊, hx, ?_⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
    linarith [Nat.lt_floor_add_one (x - a)]
  rw [← restrict_Ioi_eq_restrict_Ici, hiunion, ae_restrict_iUnion_iff]
  intro n
  let S : ℝ := a + ((n : ℝ) + 1)
  have haS : a ≤ S := by dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfb : b ≤ f S := hf_maps haS
  have hu_S : AbsolutelyContinuousOnInterval u (f a) (f S) := by
    rw [hfa]; exact hu (f S) hfb
  exact MonotoneEquation.ae_deriv_comp_Ioo_of_hasDerivAt haS hu_S
    (hf_cont.mono Icc_subset_Ici_self)
    (fun x hx ↦ (hf' x hx.1.le).hasDerivAt (Ici_mem_nhds hx.1))
    (fun x hx ↦ hf'_nonneg x hx.1.le)

/-- Forward trajectory equivalence: if $x$ solves the Tikhonov flow on $[t_0, +\infty)$ with
regularization $\varepsilon$, then $z(s) = x(\tau(s))$ solves the time-rescaled Tikhonov flow on
$[s_0, +\infty)$ with $\delta(s) = \varepsilon(\tau(s))\beta(s)$. -/
theorem isRescaledTikhonovSol_comp_timeRescale
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : H → H} {ε β : ℝ → ℝ} {s₀ t₀ : ℝ} {z₀ : H} {x : ℝ → H}
    (hx : IsTikhonovFlowSol M ε t₀ z₀ x)
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s) :
    IsRescaledTikhonovSol M β (fun s ↦ ε (timeRescale s₀ t₀ β s) * β s) s₀ z₀
      (fun s ↦ x (timeRescale s₀ t₀ β s)) := by
  refine ⟨by simp [hx.1], ?_, ?_, ?_⟩
  · intro S hS
    have hu : AbsolutelyContinuousOnInterval x (timeRescale s₀ t₀ β s₀) (timeRescale s₀ t₀ β S) :=
      by rw [timeRescale_self]; exact hx.2.1 _ (mapsTo_timeRescale t₀ hβ_cont hβ_pos hS)
    exact MonotoneEquation.absolutelyContinuousOnInterval_comp_of_hasDerivAt hS hu
      ((continuousOn_timeRescale t₀ hβ_cont).mono Icc_subset_Ici_self)
      (fun s hs ↦ hasDerivAt_timeRescale t₀ hβ_cont hs.1)
      (fun s hs ↦ (hβ_pos s hs.1.le).le)
  · intro S hS
    have hu : AbsolutelyContinuousOnInterval (fun t ↦ M (x t))
        (timeRescale s₀ t₀ β s₀) (timeRescale s₀ t₀ β S) := by
      rw [timeRescale_self]; exact hx.2.2.1 _ (mapsTo_timeRescale t₀ hβ_cont hβ_pos hS)
    exact MonotoneEquation.absolutelyContinuousOnInterval_comp_of_hasDerivAt hS hu
      ((continuousOn_timeRescale t₀ hβ_cont).mono Icc_subset_Ici_self)
      (fun s hs ↦ hasDerivAt_timeRescale t₀ hβ_cont hs.1)
      (fun s hs ↦ (hβ_pos s hs.1.le).le)
  · have hae_ode := ae_comp_of_monotoneOn_hasDerivWithinAt_pos
      (strictMonoOn_timeRescale t₀ hβ_cont hβ_pos).monotoneOn
      (mapsTo_timeRescale t₀ hβ_cont hβ_pos)
      (fun s hs ↦ hasDerivWithinAt_timeRescale t₀ hβ_cont hs) hβ_cont hβ_pos hx.2.2.2
    have hae_chain := ae_deriv_comp_Ici_of_hasDerivWithinAt hx.2.1 (timeRescale_self s₀ t₀ β)
      (mapsTo_timeRescale t₀ hβ_cont hβ_pos)
      (fun s hs ↦ hasDerivWithinAt_timeRescale t₀ hβ_cont hs)
      (fun s hs ↦ (hβ_pos s hs).le)
    filter_upwards [hae_ode, hae_chain] with s hode hch
    change deriv (x ∘ timeRescale s₀ t₀ β) s + β s • M (x (timeRescale s₀ t₀ β s)) +
      (ε (timeRescale s₀ t₀ β s) * β s) • x (timeRescale s₀ t₀ β s) = 0
    rw [hch]
    have hmul : β s • (deriv x (timeRescale s₀ t₀ β s) + M (x (timeRescale s₀ t₀ β s)) +
        ε (timeRescale s₀ t₀ β s) • x (timeRescale s₀ t₀ β s)) = 0 := by
      rw [hode, smul_zero]
    rw [smul_add, smul_add, smul_smul, mul_comm (β s) (ε (timeRescale s₀ t₀ β s))] at hmul
    exact hmul

/-- Inverse trajectory equivalence: if $z$ solves the time-rescaled Tikhonov flow on
$[s_0, +\infty)$ with $(\beta, \delta)$ and $\int_{s_0}^{+\infty} \beta = +\infty$, then
$x(t) = z(\sigma(t))$ solves the Tikhonov flow on $[t_0, +\infty)$ with
$\varepsilon(t) = \delta(\sigma(t)) / \beta(\sigma(t))$. -/
theorem isTikhonovFlowSol_comp_invTimeRescale
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : H → H} {β δ : ℝ → ℝ} {s₀ t₀ : ℝ} {z₀ : H} {z : ℝ → H}
    (hz : IsRescaledTikhonovSol M β δ s₀ z₀ z)
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) :
    IsTikhonovFlowSol M
      (fun t ↦ δ (invTimeRescale s₀ t₀ β t) / β (invTimeRescale s₀ t₀ β t)) t₀ z₀
      (fun t ↦ z (invTimeRescale s₀ t₀ β t)) := by
  have hσ_cont := continuousOn_invTimeRescale t₀ hβ_cont hβ_pos hβ_div
  have hσ_maps := mapsTo_invTimeRescale t₀ hβ_cont hβ_pos hβ_div
  have hσ'_cont : ContinuousOn (fun t ↦ 1 / β (invTimeRescale s₀ t₀ β t)) (Set.Ici t₀) :=
    continuousOn_const.div (hβ_cont.comp hσ_cont hσ_maps)
      fun t ht ↦ (hβ_pos _ (hσ_maps ht)).ne'
  refine ⟨by simp [hz.1], ?_, ?_, ?_⟩
  · intro T hT
    have hu : AbsolutelyContinuousOnInterval z
        (invTimeRescale s₀ t₀ β t₀) (invTimeRescale s₀ t₀ β T) := by
      rw [invTimeRescale_self]; exact hz.2.1 _ (hσ_maps hT)
    exact MonotoneEquation.absolutelyContinuousOnInterval_comp_of_hasDerivAt hT hu
      (hσ_cont.mono Icc_subset_Ici_self)
      (fun t ht ↦ hasDerivAt_invTimeRescale hβ_cont hβ_pos hβ_div ht.1)
      (fun t ht ↦ one_div_nonneg.mpr (hβ_pos _ (hσ_maps ht.1.le)).le)
  · intro T hT
    have hu : AbsolutelyContinuousOnInterval (fun s ↦ M (z s))
        (invTimeRescale s₀ t₀ β t₀) (invTimeRescale s₀ t₀ β T) := by
      rw [invTimeRescale_self]; exact hz.2.2.1 _ (hσ_maps hT)
    exact MonotoneEquation.absolutelyContinuousOnInterval_comp_of_hasDerivAt hT hu
      (hσ_cont.mono Icc_subset_Ici_self)
      (fun t ht ↦ hasDerivAt_invTimeRescale hβ_cont hβ_pos hβ_div ht.1)
      (fun t ht ↦ one_div_nonneg.mpr (hβ_pos _ (hσ_maps ht.1.le)).le)
  · have hae_ode := ae_comp_of_monotoneOn_hasDerivWithinAt_pos
      (strictMonoOn_invTimeRescale t₀ hβ_cont hβ_pos hβ_div).monotoneOn hσ_maps
      (fun t ht ↦ hasDerivWithinAt_invTimeRescale hβ_cont hβ_pos hβ_div ht) hσ'_cont
      (fun t ht ↦ one_div_pos.mpr (hβ_pos _ (hσ_maps ht))) hz.2.2.2
    have hae_chain := ae_deriv_comp_Ici_of_hasDerivWithinAt hz.2.1 (invTimeRescale_self s₀ t₀ β)
      hσ_maps (fun t ht ↦ hasDerivWithinAt_invTimeRescale hβ_cont hβ_pos hβ_div ht)
      (fun t ht ↦ one_div_nonneg.mpr (hβ_pos _ (hσ_maps ht)).le)
    filter_upwards [hae_ode, hae_chain, self_mem_ae_restrict measurableSet_Ici] with t hode hch ht
    change deriv (z ∘ invTimeRescale s₀ t₀ β) t + M (z (invTimeRescale s₀ t₀ β t)) +
      (δ (invTimeRescale s₀ t₀ β t) / β (invTimeRescale s₀ t₀ β t)) •
        z (invTimeRescale s₀ t₀ β t) = 0
    rw [hch]
    have hβ_ne : β (invTimeRescale s₀ t₀ β t) ≠ 0 := (hβ_pos _ (hσ_maps ht)).ne'
    have hmul : (1 / β (invTimeRescale s₀ t₀ β t)) •
        (deriv z (invTimeRescale s₀ t₀ β t) +
          β (invTimeRescale s₀ t₀ β t) • M (z (invTimeRescale s₀ t₀ β t)) +
          δ (invTimeRescale s₀ t₀ β t) • z (invTimeRescale s₀ t₀ β t)) = 0 := by
      rw [hode, smul_zero]
    rw [smul_add, smul_add, smul_smul, smul_smul, one_div_mul_cancel hβ_ne, one_smul,
      one_div_mul_eq_div] at hmul
    exact hmul

/-- Vanishing equivalence $\lim_{t \to +\infty} \delta(\sigma(t)) / \beta(\sigma(t)) = 0 \iff
\lim_{s \to +\infty} \delta(s) / \beta(s) = 0$. -/
theorem tendsto_zero_comp_invTimeRescale_iff {s₀ : ℝ} (t₀ : ℝ) {β δ : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) :
    Tendsto (fun t ↦ δ (invTimeRescale s₀ t₀ β t) / β (invTimeRescale s₀ t₀ β t))
        atTop (𝓝 0) ↔
      Tendsto (fun s ↦ δ s / β s) atTop (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (tendsto_invTimeRescale_atTop t₀ hβ_cont hβ_pos hβ_div)⟩
  refine (h.comp (tendsto_timeRescale_atTop t₀ hβ_div)).congr' ?_
  filter_upwards [eventually_ge_atTop s₀] with s hs
  dsimp only [Function.comp_apply]
  rw [invTimeRescale_timeRescale t₀ hβ_cont hβ_pos hβ_div hs]

/-- Dual vanishing equivalence $\lim_{s \to +\infty} \varepsilon(\tau(s)) = 0 \iff
\lim_{t \to +\infty} \varepsilon(t) = 0$. -/
theorem tendsto_zero_comp_timeRescale_iff {s₀ : ℝ} (t₀ : ℝ) {β ε : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) :
    Tendsto (fun s ↦ ε (timeRescale s₀ t₀ β s)) atTop (𝓝 0) ↔
      Tendsto ε atTop (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (tendsto_timeRescale_atTop t₀ hβ_div)⟩
  refine (h.comp (tendsto_invTimeRescale_atTop t₀ hβ_cont hβ_pos hβ_div)).congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  dsimp only [Function.comp_apply]
  rw [timeRescale_invTimeRescale hβ_cont hβ_pos hβ_div ht]

/-- Integral divergence equivalence $\int_{t_0}^{+\infty} \frac{\delta(\sigma(r))}{\beta(\sigma(r))}
\,dr = +\infty \iff \int_{s_0}^{+\infty} \delta(u)\,du = +\infty$. -/
theorem tendsto_integral_comp_invTimeRescale_atTop_iff {s₀ : ℝ} (t₀ : ℝ) {β δ : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) :
    Tendsto (fun t ↦ ∫ r in t₀..t,
        δ (invTimeRescale s₀ t₀ β r) / β (invTimeRescale s₀ t₀ β r)) atTop atTop ↔
      Tendsto (fun s ↦ ∫ u in s₀..s, δ u) atTop atTop := by
  have hev : (fun t ↦ ∫ r in t₀..t,
      δ (invTimeRescale s₀ t₀ β r) / β (invTimeRescale s₀ t₀ β r)) =ᶠ[atTop]
      fun t ↦ ∫ u in s₀..invTimeRescale s₀ t₀ β t, δ u := by
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact integral_div_comp_invTimeRescale hβ_cont hβ_pos hβ_div δ ht
  rw [tendsto_congr' hev]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (tendsto_invTimeRescale_atTop t₀ hβ_cont hβ_pos hβ_div)⟩
  refine (h.comp (tendsto_timeRescale_atTop t₀ hβ_div)).congr' ?_
  filter_upwards [eventually_ge_atTop s₀] with s hs
  dsimp only [Function.comp_apply]
  rw [invTimeRescale_timeRescale t₀ hβ_cont hβ_pos hβ_div hs]

/-- Dual integral divergence equivalence $\int_{s_0}^{+\infty} \varepsilon(\tau(u))\beta(u)\,du =
+\infty \iff \int_{t_0}^{+\infty} \varepsilon(r)\,dr = +\infty$. -/
theorem tendsto_integral_comp_timeRescale_atTop_iff {s₀ : ℝ} (t₀ : ℝ) {β ε : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) :
    Tendsto (fun s ↦ ∫ u in s₀..s, ε (timeRescale s₀ t₀ β u) * β u) atTop atTop ↔
      Tendsto (fun t ↦ ∫ r in t₀..t, ε r) atTop atTop := by
  have hev : (fun s ↦ ∫ u in s₀..s, ε (timeRescale s₀ t₀ β u) * β u) =ᶠ[atTop]
      fun s ↦ ∫ r in t₀..timeRescale s₀ t₀ β s, ε r := by
    filter_upwards [eventually_ge_atTop s₀] with s hs
    exact integral_comp_timeRescale_mul t₀ hβ_cont hβ_pos ε hs
  rw [tendsto_congr' hev]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (tendsto_timeRescale_atTop t₀ hβ_div)⟩
  refine (h.comp (tendsto_invTimeRescale_atTop t₀ hβ_cont hβ_pos hβ_div)).congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  dsimp only [Function.comp_apply]
  rw [timeRescale_invTimeRescale hβ_cont hβ_pos hβ_div ht]

/-- Equivalence between `IsRescaledTikhonovReg s₀ β δ` and `IsTikhonovReg t₀` for the rescaled
regularization $\varepsilon(t) = \delta(\sigma(t)) / \beta(\sigma(t))$. -/
theorem isTikhonovReg_comp_invTimeRescale_iff_isRescaledTikhonovReg
    {s₀ : ℝ} (t₀ : ℝ) {β δ : ℝ → ℝ} :
    IsRescaledTikhonovReg s₀ β δ ↔
      ContDiffOn ℝ 1 β (Set.Ici s₀) ∧ ContDiffOn ℝ 1 δ (Set.Ici s₀) ∧
        (∀ s ≥ s₀, 0 < β s) ∧ Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop ∧
        IsTikhonovReg t₀
          (fun t ↦ δ (invTimeRescale s₀ t₀ β t) / β (invTimeRescale s₀ t₀ β t)) := by
  rw [isRescaledTikhonovReg_iff, isTikhonovReg_iff]
  constructor
  · rintro ⟨hβ_cd, hδ_cd, hβ_pos, hδ_pos, hzero, hδ_div, hβ_div⟩
    have hβ_cont := hβ_cd.continuousOn
    have hσ_cd := contDiffOn_invTimeRescale t₀ hβ_cont hβ_pos hβ_div
    have hσ_maps := mapsTo_invTimeRescale t₀ hβ_cont hβ_pos hβ_div
    have hε_cd : ContDiffOn ℝ 1
        (fun t ↦ δ (invTimeRescale s₀ t₀ β t) / β (invTimeRescale s₀ t₀ β t)) (Set.Ici t₀) :=
      (hδ_cd.comp hσ_cd hσ_maps).div (hβ_cd.comp hσ_cd hσ_maps)
        fun t ht ↦ (hβ_pos _ (hσ_maps ht)).ne'
    have hε_pos : ∀ t ≥ t₀,
        0 < δ (invTimeRescale s₀ t₀ β t) / β (invTimeRescale s₀ t₀ β t) :=
      fun t ht ↦ div_pos (hδ_pos _ (hσ_maps ht)) (hβ_pos _ (hσ_maps ht))
    exact ⟨hβ_cd, hδ_cd, hβ_pos, hβ_div, hε_cd, hε_pos,
      (tendsto_zero_comp_invTimeRescale_iff t₀ hβ_cont hβ_pos hβ_div).mpr hzero,
      (tendsto_integral_comp_invTimeRescale_atTop_iff t₀ hβ_cont hβ_pos hβ_div).mpr hδ_div⟩
  · rintro ⟨hβ_cd, hδ_cd, hβ_pos, hβ_div, _, hε_pos, hε_zero, hε_div⟩
    have hβ_cont := hβ_cd.continuousOn
    have hδ_pos : ∀ s ≥ s₀, 0 < δ s := by
      intro s hs
      have hpos := hε_pos (timeRescale s₀ t₀ β s) (mapsTo_timeRescale t₀ hβ_cont hβ_pos hs)
      rw [invTimeRescale_timeRescale t₀ hβ_cont hβ_pos hβ_div hs] at hpos
      exact (div_pos_iff_of_pos_right (hβ_pos s hs)).mp hpos
    exact ⟨hβ_cd, hδ_cd, hβ_pos, hδ_pos,
      (tendsto_zero_comp_invTimeRescale_iff t₀ hβ_cont hβ_pos hβ_div).mp hε_zero,
      (tendsto_integral_comp_invTimeRescale_atTop_iff t₀ hβ_cont hβ_pos hβ_div).mp hε_div,
      hβ_div⟩

end TrajectoryEquivalence

/-! ### Section 3: Strong Convergence Under Time Rescaling -/

section RescaledStrongConvergence

/-- Right-derivative chain rule $\dot{\varepsilon}(t) = \frac{1}{\beta(\sigma(t))}
\bigl[\frac{d}{ds}\bigl(\frac{\delta}{\beta}\bigr)\bigr](\sigma(t))$ on $[t_0, +\infty)$ for
$\varepsilon(t) = \delta(\sigma(t)) / \beta(\sigma(t))$. -/
theorem derivWithin_div_comp_invTimeRescale {s₀ t₀ : ℝ} {β δ : ℝ → ℝ}
    (hβ_cd : ContDiffOn ℝ 1 β (Set.Ici s₀)) (hδ_cd : ContDiffOn ℝ 1 δ (Set.Ici s₀))
    (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) {t : ℝ} (ht : t₀ ≤ t) :
    derivWithin (fun r ↦ δ (invTimeRescale s₀ t₀ β r) / β (invTimeRescale s₀ t₀ β r))
        (Set.Ici t₀) t =
      (1 / β (invTimeRescale s₀ t₀ β t)) *
        derivWithin (fun u ↦ δ u / β u) (Set.Ici s₀) (invTimeRescale s₀ t₀ β t) := by
  have hβ_cont := hβ_cd.continuousOn
  have hs : s₀ ≤ invTimeRescale s₀ t₀ β t := invTimeRescale_mem_Ici hβ_cont hβ_pos hβ_div ht
  have hq_cd : ContDiffOn ℝ 1 (fun u ↦ δ u / β u) (Set.Ici s₀) :=
    hδ_cd.div hβ_cd fun u hu ↦ (hβ_pos u hu).ne'
  have hd_q : HasDerivWithinAt (fun u ↦ δ u / β u)
      (derivWithin (fun u ↦ δ u / β u) (Set.Ici s₀) (invTimeRescale s₀ t₀ β t))
      (Set.Ici s₀) (invTimeRescale s₀ t₀ β t) :=
    (hq_cd.differentiableOn one_ne_zero _ hs).hasDerivWithinAt
  have hd_comp := hd_q.scomp t (hasDerivWithinAt_invTimeRescale hβ_cont hβ_pos hβ_div ht)
    (mapsTo_invTimeRescale t₀ hβ_cont hβ_pos hβ_div)
  change derivWithin ((fun u ↦ δ u / β u) ∘ invTimeRescale s₀ t₀ β) (Set.Ici t₀) t = _
  simpa only [smul_eq_mul] using hd_comp.derivWithin (uniqueDiffOn_Ici t₀ t ht)

private lemma derivWithin_div_eq_logDeriv_sub {s₀ : ℝ} {β δ : ℝ → ℝ}
    (hβ_cd : ContDiffOn ℝ 1 β (Set.Ici s₀)) (hδ_cd : ContDiffOn ℝ 1 δ (Set.Ici s₀))
    (hβ_pos : ∀ s ≥ s₀, 0 < β s) (hδ_pos : ∀ s ≥ s₀, 0 < δ s) {s : ℝ} (hs : s₀ ≤ s) :
    derivWithin (fun u ↦ δ u / β u) (Set.Ici s₀) s =
      (δ s / β s) * (derivWithin δ (Set.Ici s₀) s / δ s - derivWithin β (Set.Ici s₀) s / β s) := by
  have hd_δ := (hδ_cd.differentiableOn one_ne_zero s hs).hasDerivWithinAt
  have hd_β := (hβ_cd.differentiableOn one_ne_zero s hs).hasDerivWithinAt
  change derivWithin (δ / β) (Set.Ici s₀) s = _
  rw [(hd_δ.div hd_β (hβ_pos s hs).ne').derivWithin (uniqueDiffOn_Ici s₀ s hs)]
  have hβ_ne := (hβ_pos s hs).ne'
  have hδ_ne := (hδ_pos s hs).ne'
  field_simp [hβ_ne, hδ_ne]

/-- Logarithmic-derivative form $\dot{\varepsilon}(t) = \frac{\delta(\sigma(t))}{\beta(\sigma(t))^2}
\bigl(\frac{\dot{\delta}(\sigma(t))}{\delta(\sigma(t))} -
\frac{\dot{\beta}(\sigma(t))}{\beta(\sigma(t))}\bigr)$ on $[t_0, +\infty)$. -/
theorem derivWithin_div_comp_invTimeRescale_eq_logDeriv_sub {s₀ t₀ : ℝ} {β δ : ℝ → ℝ}
    (hβ_cd : ContDiffOn ℝ 1 β (Set.Ici s₀)) (hδ_cd : ContDiffOn ℝ 1 δ (Set.Ici s₀))
    (hβ_pos : ∀ s ≥ s₀, 0 < β s) (hδ_pos : ∀ s ≥ s₀, 0 < δ s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) {t : ℝ} (ht : t₀ ≤ t) :
    derivWithin (fun r ↦ δ (invTimeRescale s₀ t₀ β r) / β (invTimeRescale s₀ t₀ β r))
        (Set.Ici t₀) t =
      (δ (invTimeRescale s₀ t₀ β t) / β (invTimeRescale s₀ t₀ β t) ^ 2) *
        (derivWithin δ (Set.Ici s₀) (invTimeRescale s₀ t₀ β t) /
            δ (invTimeRescale s₀ t₀ β t) -
          derivWithin β (Set.Ici s₀) (invTimeRescale s₀ t₀ β t) /
            β (invTimeRescale s₀ t₀ β t)) := by
  have hs := invTimeRescale_mem_Ici hβ_cd.continuousOn hβ_pos hβ_div ht
  rw [derivWithin_div_comp_invTimeRescale hβ_cd hδ_cd hβ_pos hβ_div ht,
    derivWithin_div_eq_logDeriv_sub hβ_cd hδ_cd hβ_pos hδ_pos hs]
  ring

/-- Strong convergence to the minimum-norm zero for the time-rescaled Tikhonov monotone operator
flow under either bounded-variation or logarithmic-derivative decay of $\delta / \beta$. -/
theorem rescaledTikhonov_tendsto_zero_and_nearestPointProj
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : H → H} {β δ : ℝ → ℝ} {s₀ : ℝ} {z₀ : H} {z : ℝ → H}
    (hM : IsMonotoneOperator M) (hcont : Continuous M)
    (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hreg : IsRescaledTikhonovReg s₀ β δ) (hz : IsRescaledTikhonovSol M β δ s₀ z₀ z)
    (hcond : IntegrableOn (fun s ↦ |derivWithin (fun u ↦ δ u / β u) (Set.Ici s₀) s|)
        (Set.Ici s₀) volume ∨
      Tendsto (fun s ↦ (1 / β s) *
        |derivWithin δ (Set.Ici s₀) s / δ s - derivWithin β (Set.Ici s₀) s / β s|)
        atTop (𝓝 0)) :
    Tendsto (fun s ↦ ‖M (z s)‖) atTop (𝓝 0) ∧
      Tendsto z atTop (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M) 0)) := by
  obtain ⟨hβ_cd, hδ_cd, hβ_pos, hβ_div, hε_reg⟩ :=
    (isTikhonovReg_comp_invTimeRescale_iff_isRescaledTikhonovReg (0 : ℝ)).mp hreg
  have hδ_pos : ∀ s ≥ s₀, 0 < δ s := (isRescaledTikhonovReg_iff.mp hreg).2.2.2.1
  have hβ_cont := hβ_cd.continuousOn
  let ε : ℝ → ℝ := fun t ↦ δ (invTimeRescale s₀ 0 β t) / β (invTimeRescale s₀ 0 β t)
  let x : ℝ → H := fun t ↦ z (invTimeRescale s₀ 0 β t)
  have hx : IsTikhonovFlowSol M ε 0 z₀ x :=
    isTikhonovFlowSol_comp_invTimeRescale hz hβ_cont hβ_pos hβ_div
  have hε_cond : IntegrableOn (fun t ↦ |derivWithin ε (Set.Ici 0) t|) (Set.Ici 0) volume ∨
      Tendsto (fun t ↦ |derivWithin ε (Set.Ici 0) t| / ε t) atTop (𝓝 0) := by
    rcases hcond with hBV | hlim
    · refine Or.inl ?_
      have hjac := MeasureTheory.integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
        measurableSet_Ici (fun s hs ↦ hasDerivWithinAt_timeRescale 0 hβ_cont hs)
        (strictMonoOn_timeRescale 0 hβ_cont hβ_pos).monotoneOn
        (fun t ↦ |derivWithin ε (Set.Ici 0) t|)
      rw [image_timeRescale_Ici 0 hβ_cont hβ_pos hβ_div] at hjac
      refine hjac.mpr (hBV.congr_fun ?_ measurableSet_Ici)
      intro s (hs : s₀ ≤ s)
      have ht : 0 ≤ timeRescale s₀ 0 β s := mapsTo_timeRescale 0 hβ_cont hβ_pos hs
      have hd := derivWithin_div_comp_invTimeRescale (t₀ := 0) hβ_cd hδ_cd hβ_pos hβ_div ht
      change |derivWithin (fun u ↦ δ u / β u) (Set.Ici s₀) s| =
        β s • |derivWithin ε (Set.Ici 0) (timeRescale s₀ 0 β s)|
      rw [smul_eq_mul, hd, invTimeRescale_timeRescale 0 hβ_cont hβ_pos hβ_div hs,
        abs_mul, abs_of_pos (one_div_pos.mpr (hβ_pos s hs)), ← mul_assoc,
        mul_one_div_cancel (hβ_pos s hs).ne', one_mul]
    · refine Or.inr ?_
      refine (hlim.comp (tendsto_invTimeRescale_atTop 0 hβ_cont hβ_pos hβ_div)).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      dsimp only [Function.comp_apply, ε]
      have hs : s₀ ≤ invTimeRescale s₀ 0 β t := invTimeRescale_mem_Ici hβ_cont hβ_pos hβ_div ht
      have hβs : 0 < β (invTimeRescale s₀ 0 β t) := hβ_pos _ hs
      have hδs : 0 < δ (invTimeRescale s₀ 0 β t) := hδ_pos _ hs
      rw [derivWithin_div_comp_invTimeRescale_eq_logDeriv_sub hβ_cd hδ_cd hβ_pos hδ_pos hβ_div ht,
        abs_mul, abs_of_pos (div_pos hδs (sq_pos_of_pos hβs))]
      field_simp [hβs.ne', hδs.ne']
  obtain ⟨hMx_zero, hx_proj⟩ :=
    tikhonov_tendsto_zero_and_nearestPointProj hM hcont hne hε_reg hx hε_cond
  have hτ_top := tendsto_timeRescale_atTop 0 hβ_div
  refine ⟨(hMx_zero.comp hτ_top).congr' ?_, (hx_proj.comp hτ_top).congr' ?_⟩
  · filter_upwards [eventually_ge_atTop s₀] with s hs
    dsimp only [Function.comp_apply, x]
    rw [invTimeRescale_timeRescale 0 hβ_cont hβ_pos hβ_div hs]
  · filter_upwards [eventually_ge_atTop s₀] with s hs
    dsimp only [Function.comp_apply, x]
    rw [invTimeRescale_timeRescale 0 hβ_cont hβ_pos hβ_div hs]

end RescaledStrongConvergence

/-! ### Section 4: Sharp Asymptotic Rates and Velocity-Scaling Counterexamples -/

section RescaledRatesAndCounterexamples

private lemma image_neg_derivWithin_div_sq_eq {s₀ t₀ : ℝ} {β δ : ℝ → ℝ}
    (hβ_cd : ContDiffOn ℝ 1 β (Set.Ici s₀)) (hδ_cd : ContDiffOn ℝ 1 δ (Set.Ici s₀))
    (hβ_pos : ∀ s ≥ s₀, 0 < β s) (hδ_pos : ∀ s ≥ s₀, 0 < δ s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) :
    ((fun t ↦ ((-derivWithin
          (fun r ↦ δ (invTimeRescale s₀ t₀ β r) / β (invTimeRescale s₀ t₀ β r))
          (Set.Ici t₀) t /
        (δ (invTimeRescale s₀ t₀ β t) / β (invTimeRescale s₀ t₀ β t)) ^ 2 : ℝ) : EReal)) ''
      Set.Ici t₀) =
      (fun s ↦ (((derivWithin β (Set.Ici s₀) s / β s -
        derivWithin δ (Set.Ici s₀) s / δ s) / δ s : ℝ) : EReal)) '' Set.Ici s₀ := by
  have hβ_cont := hβ_cd.continuousOn
  have hpt : ∀ t ≥ t₀,
      -derivWithin (fun r ↦ δ (invTimeRescale s₀ t₀ β r) / β (invTimeRescale s₀ t₀ β r))
          (Set.Ici t₀) t /
        (δ (invTimeRescale s₀ t₀ β t) / β (invTimeRescale s₀ t₀ β t)) ^ 2 =
        (derivWithin β (Set.Ici s₀) (invTimeRescale s₀ t₀ β t) /
            β (invTimeRescale s₀ t₀ β t) -
          derivWithin δ (Set.Ici s₀) (invTimeRescale s₀ t₀ β t) /
            δ (invTimeRescale s₀ t₀ β t)) /
          δ (invTimeRescale s₀ t₀ β t) := by
    intro t ht
    have hs := invTimeRescale_mem_Ici hβ_cont hβ_pos hβ_div ht
    have hβs := (hβ_pos _ hs).ne'
    have hδs := (hδ_pos _ hs).ne'
    rw [derivWithin_div_comp_invTimeRescale_eq_logDeriv_sub hβ_cd hδ_cd hβ_pos hδ_pos hβ_div ht]
    field_simp [hβs, hδs]
    ring
  ext q
  simp only [Set.mem_image, Set.mem_Ici]
  refine ⟨fun ⟨t, ht, hq⟩ ↦ ⟨invTimeRescale s₀ t₀ β t,
      invTimeRescale_mem_Ici hβ_cont hβ_pos hβ_div ht,
      hq ▸ congrArg (fun r : ℝ ↦ (r : EReal)) (hpt t ht).symm⟩,
    fun ⟨s, hs, hq⟩ ↦ ⟨timeRescale s₀ t₀ β s, mapsTo_timeRescale t₀ hβ_cont hβ_pos hs, ?_⟩⟩
  rw [← hq, hpt _ (mapsTo_timeRescale t₀ hβ_cont hβ_pos hs),
    invTimeRescale_timeRescale t₀ hβ_cont hβ_pos hβ_div hs]

/-- Equality of lower extended-real indices $\varepsilon_i = \delta_i$ under time rescaling
$\varepsilon(t) = \delta(\sigma(t)) / \beta(\sigma(t))$. -/
theorem epsInfIndex_eq_deltaInfIndex {s₀ : ℝ} (t₀ : ℝ) {β δ : ℝ → ℝ}
    (hβ_cd : ContDiffOn ℝ 1 β (Set.Ici s₀)) (hδ_cd : ContDiffOn ℝ 1 δ (Set.Ici s₀))
    (hβ_pos : ∀ s ≥ s₀, 0 < β s) (hδ_pos : ∀ s ≥ s₀, 0 < δ s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) :
    epsInfIndex t₀ (fun r ↦ δ (invTimeRescale s₀ t₀ β r) / β (invTimeRescale s₀ t₀ β r)) =
      deltaInfIndex s₀ β δ := by
  rw [epsInfIndex_def, deltaInfIndex_def,
    image_neg_derivWithin_div_sq_eq hβ_cd hδ_cd hβ_pos hδ_pos hβ_div]

/-- Equality of upper extended-real indices $\varepsilon_s = \delta_s$ under time rescaling
$\varepsilon(t) = \delta(\sigma(t)) / \beta(\sigma(t))$. -/
theorem epsSupIndex_eq_deltaSupIndex {s₀ : ℝ} (t₀ : ℝ) {β δ : ℝ → ℝ}
    (hβ_cd : ContDiffOn ℝ 1 β (Set.Ici s₀)) (hδ_cd : ContDiffOn ℝ 1 δ (Set.Ici s₀))
    (hβ_pos : ∀ s ≥ s₀, 0 < β s) (hδ_pos : ∀ s ≥ s₀, 0 < δ s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) :
    epsSupIndex t₀ (fun r ↦ δ (invTimeRescale s₀ t₀ β r) / β (invTimeRescale s₀ t₀ β r)) =
      deltaSupIndex s₀ β δ := by
  rw [epsSupIndex_def, deltaSupIndex_def,
    image_neg_derivWithin_div_sq_eq hβ_cd hδ_cd hβ_pos hδ_pos hβ_div]

/-- Pointwise right-derivative relation $\dot{z}(s) = \beta(s) \dot{x}(\tau(s))$ on $[s_0, +\infty)$
between a rescaled solution $z$ and $x(t) = z(\sigma(t))$. -/
theorem derivWithin_eq_smul_comp_timeRescale
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : H → H} {β δ : ℝ → ℝ} {s₀ : ℝ} (t₀ : ℝ) {z₀ : H} {z : ℝ → H}
    (hz : IsRescaledTikhonovSol M β δ s₀ z₀ z)
    (hβ_cont : ContinuousOn β (Set.Ici s₀)) (hδ_cont : ContinuousOn δ (Set.Ici s₀))
    (hβ_pos : ∀ s ≥ s₀, 0 < β s)
    (hβ_div : Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop) {s : ℝ} (hs : s₀ ≤ s) :
    derivWithin z (Set.Ici s₀) s =
      β s • derivWithin (fun t ↦ z (invTimeRescale s₀ t₀ β t))
        (Set.Ici t₀) (timeRescale s₀ t₀ β s) := by
  have hx := isTikhonovFlowSol_comp_invTimeRescale (t₀ := t₀) hz hβ_cont hβ_pos hβ_div
  have hσ_cont := continuousOn_invTimeRescale t₀ hβ_cont hβ_pos hβ_div
  have hσ_maps := mapsTo_invTimeRescale t₀ hβ_cont hβ_pos hβ_div
  have hε_cont : ContinuousOn
      (fun t ↦ δ (invTimeRescale s₀ t₀ β t) / β (invTimeRescale s₀ t₀ β t)) (Set.Ici t₀) :=
    (hδ_cont.comp hσ_cont hσ_maps).div (hβ_cont.comp hσ_cont hσ_maps)
      fun t ht ↦ (hβ_pos _ (hσ_maps ht)).ne'
  rw [hz.derivWithin_Ici hβ_cont hδ_cont hs,
    hx.derivWithin_Ici hε_cont (mapsTo_timeRescale t₀ hβ_cont hβ_pos hs),
    invTimeRescale_timeRescale t₀ hβ_cont hβ_pos hβ_div hs,
    smul_neg, smul_add, smul_smul, mul_div_cancel₀ _ (hβ_pos s hs).ne']

/-- Sharp asymptotic convergence rates and strong trajectory convergence for the time-rescaled
Tikhonov monotone operator flow under the extended-real index regimes $1 < \delta_i$,
$-1 < \delta_i \le \delta_s < 1$, or $\delta_i = \delta_s = 1$. -/
theorem rescaledTikhonov_rates_and_tendsto_of_deltaIndex
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : H → H} {β δ : ℝ → ℝ} {s₀ : ℝ} {z₀ : H} {z : ℝ → H}
    (hM : IsMonotoneOperator M) (hcont : Continuous M)
    (hne : (MonotoneEquation.zeroSet M).Nonempty)
    (hreg : IsRescaledTikhonovReg s₀ β δ) (hz : IsRescaledTikhonovSol M β δ s₀ z₀ z)
    (hidx : (1 : EReal) < deltaInfIndex s₀ β δ ∨
      ((-1 : EReal) < deltaInfIndex s₀ β δ ∧ deltaSupIndex s₀ β δ < (1 : EReal)) ∨
      (deltaInfIndex s₀ β δ = (1 : EReal) ∧ deltaSupIndex s₀ β δ = (1 : EReal))) :
    (((1 : EReal) < deltaInfIndex s₀ β δ ∨
        (deltaInfIndex s₀ β δ = (1 : EReal) ∧ deltaSupIndex s₀ β δ = (1 : EReal))) →
      (fun s ↦ ‖derivWithin z (Set.Ici s₀) s‖) =O[atTop]
        (fun s ↦ β s / tikhonovGamma s₀ δ s) ∧
      (fun s ↦ ‖M (z s)‖) =O[atTop] (fun s ↦ (tikhonovGamma s₀ δ s)⁻¹)) ∧
    (((-1 : EReal) < deltaInfIndex s₀ β δ ∧ deltaSupIndex s₀ β δ < (1 : EReal)) →
      (fun s ↦ ‖derivWithin z (Set.Ici s₀) s‖) =O[atTop] δ ∧
      (fun s ↦ ‖M (z s)‖) =O[atTop] (fun s ↦ δ s / β s)) ∧
    Tendsto z atTop (𝓝 (Metric.nearestPointProj (MonotoneEquation.zeroSet M) 0)) := by
  obtain ⟨hβ_cd, hδ_cd, hβ_pos, hβ_div, hε_reg⟩ :=
    (isTikhonovReg_comp_invTimeRescale_iff_isRescaledTikhonovReg (0 : ℝ)).mp hreg
  have hδ_pos : ∀ s ≥ s₀, 0 < δ s := (isRescaledTikhonovReg_iff.mp hreg).2.2.2.1
  have hβ_cont := hβ_cd.continuousOn
  have hδ_cont := hδ_cd.continuousOn
  let ε : ℝ → ℝ := fun t ↦ δ (invTimeRescale s₀ 0 β t) / β (invTimeRescale s₀ 0 β t)
  let x : ℝ → H := fun t ↦ z (invTimeRescale s₀ 0 β t)
  have hx : IsTikhonovFlowSol M ε 0 z₀ x :=
    isTikhonovFlowSol_comp_invTimeRescale hz hβ_cont hβ_pos hβ_div
  have hinf_eq : epsInfIndex 0 ε = deltaInfIndex s₀ β δ :=
    epsInfIndex_eq_deltaInfIndex 0 hβ_cd hδ_cd hβ_pos hδ_pos hβ_div
  have hsup_eq : epsSupIndex 0 ε = deltaSupIndex s₀ β δ :=
    epsSupIndex_eq_deltaSupIndex 0 hβ_cd hδ_cd hβ_pos hδ_pos hβ_div
  have hidx_ε : (1 : EReal) < epsInfIndex 0 ε ∨
      ((-1 : EReal) < epsInfIndex 0 ε ∧ epsSupIndex 0 ε < (1 : EReal)) ∨
      (epsInfIndex 0 ε = (1 : EReal) ∧ epsSupIndex 0 ε = (1 : EReal)) := by
    rwa [hinf_eq, hsup_eq]
  obtain ⟨h1, h2, htend_x⟩ :=
    tikhonov_rates_and_tendsto_of_epsIndex hM hcont hne hε_reg hx hidx_ε
  have hτ_top := tendsto_timeRescale_atTop 0 hβ_div
  have hvel_eq : (fun s ↦ ‖derivWithin z (Set.Ici s₀) s‖) =ᶠ[atTop]
      fun s ↦ β s * ‖derivWithin x (Set.Ici 0) (timeRescale s₀ 0 β s)‖ := by
    filter_upwards [eventually_ge_atTop s₀] with s hs
    rw [derivWithin_eq_smul_comp_timeRescale 0 hz hβ_cont hδ_cont hβ_pos hβ_div hs,
      norm_smul, Real.norm_of_nonneg (hβ_pos s hs).le]
  have hop_eq : (fun s ↦ ‖M (z s)‖) =ᶠ[atTop]
      fun s ↦ ‖M (x (timeRescale s₀ 0 β s))‖ := by
    filter_upwards [eventually_ge_atTop s₀] with s hs
    dsimp only [x]
    rw [invTimeRescale_timeRescale 0 hβ_cont hβ_pos hβ_div hs]
  have hγ_eq : (fun s ↦ (tikhonovGamma 0 ε (timeRescale s₀ 0 β s))⁻¹) =ᶠ[atTop]
      fun s ↦ (tikhonovGamma s₀ δ s)⁻¹ := by
    filter_upwards [eventually_ge_atTop s₀] with s hs
    have ht : 0 ≤ timeRescale s₀ 0 β s := mapsTo_timeRescale 0 hβ_cont hβ_pos hs
    dsimp only [ε]
    rw [tikhonovGamma_div_comp_invTimeRescale hβ_cont hβ_pos hβ_div δ ht,
      invTimeRescale_timeRescale 0 hβ_cont hβ_pos hβ_div hs]
  have hε_eq : (fun s ↦ ε (timeRescale s₀ 0 β s)) =ᶠ[atTop] fun s ↦ δ s / β s := by
    filter_upwards [eventually_ge_atTop s₀] with s hs
    dsimp only [ε]
    rw [invTimeRescale_timeRescale 0 hβ_cont hβ_pos hβ_div hs]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · obtain ⟨hv_x, hm_x⟩ := h1 (by rwa [hinf_eq, hsup_eq])
    have hv_comp : (fun s ↦ ‖derivWithin x (Set.Ici 0) (timeRescale s₀ 0 β s)‖) =O[atTop]
        (fun s ↦ (tikhonovGamma s₀ δ s)⁻¹) :=
      (hv_x.comp_tendsto hτ_top).congr' EventuallyEq.rfl hγ_eq
    have hv_mul : (fun s ↦ β s * ‖derivWithin x (Set.Ici 0) (timeRescale s₀ 0 β s)‖) =O[atTop]
        (fun s ↦ β s * (tikhonovGamma s₀ δ s)⁻¹) :=
      (isBigO_refl β atTop).mul hv_comp
    have hm_comp : (fun s ↦ ‖M (x (timeRescale s₀ 0 β s))‖) =O[atTop]
        (fun s ↦ (tikhonovGamma s₀ δ s)⁻¹) :=
      (hm_x.comp_tendsto hτ_top).congr' EventuallyEq.rfl hγ_eq
    exact ⟨hv_mul.congr' hvel_eq.symm (Eventually.of_forall fun s ↦ (div_eq_mul_inv _ _).symm),
      hm_comp.congr' hop_eq.symm EventuallyEq.rfl⟩
  · obtain ⟨hv_x, hm_x⟩ := h2 (by rwa [hinf_eq, hsup_eq])
    have hv_comp : (fun s ↦ ‖derivWithin x (Set.Ici 0) (timeRescale s₀ 0 β s)‖) =O[atTop]
        (fun s ↦ δ s / β s) :=
      (hv_x.comp_tendsto hτ_top).congr' EventuallyEq.rfl hε_eq
    have hv_mul : (fun s ↦ β s * ‖derivWithin x (Set.Ici 0) (timeRescale s₀ 0 β s)‖) =O[atTop]
        (fun s ↦ β s * (δ s / β s)) :=
      (isBigO_refl β atTop).mul hv_comp
    have hβδ_eq : (fun s ↦ β s * (δ s / β s)) =ᶠ[atTop] δ := by
      filter_upwards [eventually_ge_atTop s₀] with s hs
      exact mul_div_cancel₀ (δ s) (hβ_pos s hs).ne'
    have hm_comp : (fun s ↦ ‖M (x (timeRescale s₀ 0 β s))‖) =O[atTop]
        (fun s ↦ δ s / β s) :=
      (hm_x.comp_tendsto hτ_top).congr' EventuallyEq.rfl hε_eq
    exact ⟨hv_mul.congr' hvel_eq.symm hβδ_eq, hm_comp.congr' hop_eq.symm EventuallyEq.rfl⟩
  · refine (htend_x.comp hτ_top).congr' ?_
    filter_upwards [eventually_ge_atTop s₀] with s hs
    dsimp only [Function.comp_apply, x]
    rw [invTimeRescale_timeRescale 0 hβ_cont hβ_pos hβ_div hs]

private lemma isRescaledTikhonovSol_of_hasDerivAt_Ici
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : ℝ≥0} {M : H → H} {β δ : ℝ → ℝ} {s₀ : ℝ} {z₀ : H} {z : ℝ → H}
    (hM_lip : LipschitzWith K M) (hβ_cont : ContinuousOn β (Set.Ici s₀))
    (hδ_cont : ContinuousOn δ (Set.Ici s₀)) (hz0 : z s₀ = z₀)
    (hderiv : ∀ s ≥ s₀, HasDerivAt z (-(β s • M (z s) + δ s • z s)) s) :
    IsRescaledTikhonovSol M β δ s₀ z₀ z := by
  have hz_cont : ContinuousOn z (Set.Ici s₀) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  have hF_cont : ContinuousOn (fun s ↦ -(β s • M (z s) + δ s • z s)) (Set.Ici s₀) :=
    ((hβ_cont.smul (hM_lip.continuous.comp_continuousOn hz_cont)).add
      (hδ_cont.smul hz_cont)).neg
  have hz_ac : ∀ S ≥ s₀, AbsolutelyContinuousOnInterval z s₀ S := fun S hS ↦ by
    refine (MonotoneEquation.absolutelyContinuousOnInterval_iff_exists_integral_eq hS).mpr
      ⟨_, (hF_cont.mono (by rw [uIcc_of_le hS]; exact Icc_subset_Ici_self)).intervalIntegrable,
        fun s hs ↦ ?_⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (by rw [uIcc_of_le hs.1]; exact hz_cont.mono Icc_subset_Ici_self)
      (fun u hu ↦ (hderiv u (by rw [min_eq_left hs.1] at hu; exact hu.1.le)).hasDerivWithinAt)
      ((hF_cont.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Ici_self)).intervalIntegrable)
    rw [hftc, add_sub_cancel]
  refine ⟨hz0, hz_ac, fun S hS ↦ hM_lip.comp_absolutelyContinuousOnInterval (hz_ac S hS), ?_⟩
  rw [← restrict_Ioi_eq_restrict_Ici, ae_restrict_iff' measurableSet_Ioi]
  exact Eventually.of_forall fun s (hs : s₀ < s) ↦ by rw [(hderiv s hs.le).deriv]; abel

/-- Skew-symmetric planar rotation operator $J(x_0, x_1) = (-x_1, x_0)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarRot (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x.ofLp 1, x.ofLp 0]

/-- Unapplied definition of `planarRot`. -/
theorem planarRot_def :
    planarRot = fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![-x.ofLp 1, x.ofLp 0] := by rfl

/-- Evaluation of `planarRot` on a vector in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem planarRot_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarRot x = WithLp.toLp 2 ![-x.ofLp 1, x.ofLp 0] := by rfl

/-- Skew-symmetry $\langle J(x), x \rangle = 0$ of `planarRot`. -/
theorem inner_planarRot_self (x : EuclideanSpace ℝ (Fin 2)) : ⟪planarRot x, x⟫_ℝ = 0 := by
  rw [planarRot_apply, PiLp.inner_apply]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
  ring

/-- Isometric property $\|J(x)\| = \|x\|$ of `planarRot`. -/
theorem norm_planarRot (x : EuclideanSpace ℝ (Fin 2)) : ‖planarRot x‖ = ‖x‖ := by
  have hsq : ‖planarRot x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, planarRot_apply]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, neg_sq]
    ring
  nlinarith [norm_nonneg (planarRot x), norm_nonneg x]

private lemma planarRot_add (x y : EuclideanSpace ℝ (Fin 2)) :
    planarRot (x + y) = planarRot x + planarRot y := by
  ext i; fin_cases i <;> simp [planarRot_apply]; ring

private lemma planarRot_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    planarRot (x - y) = planarRot x - planarRot y := by
  ext i; fin_cases i <;> simp [planarRot_apply]; ring

private lemma planarRot_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarRot (c • x) = c • planarRot x := by
  ext i; fin_cases i <;> simp [planarRot_apply]

/-- `planarRot` is $1$-Lipschitz. -/
theorem lipschitzWith_planarRot : LipschitzWith 1 planarRot := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← planarRot_sub, norm_planarRot]

/-- `planarRot` is a monotone operator on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isMonotoneOperator_planarRot : IsMonotoneOperator planarRot :=
  isMonotoneOperator_iff.mpr fun x y ↦ by rw [← planarRot_sub, inner_planarRot_self]

/-- **Supercritical velocity counterexample ($1 < \delta_i$)**: on `EuclideanSpace ℝ (Fin 2)` with
$M = \mathrm{planarRot}$, $s_0 = 1$, $\beta(s) = s^2$, and $\delta(s) = 2 / s$, all standing
hypotheses hold with $\delta_i = \delta_s = 3 / 2 > 1$, yet the explicit closed-form trajectory
$z(s) = (s^{-2}\cos((s^3 - 1)/3), -s^{-2}\sin((s^3 - 1)/3))$ has $\|\dot{z}(s)\| \ge 1$ for every
$s \ge 1$ while $\gamma_\delta(s)^{-1} = s^{-2} \to 0$, refuting the unmultiplied bound
$\|\dot{z}(s)\| = \mathcal{O}(\gamma_\delta(s)^{-1})$. -/
theorem rescaledTikhonov_supercritical_vel_counterexample :
    let H := EuclideanSpace ℝ (Fin 2)
    let β : ℝ → ℝ := fun s ↦ s ^ 2
    let δ : ℝ → ℝ := fun s ↦ 2 / s
    let z : ℝ → H := fun s ↦
      WithLp.toLp 2 ![s⁻¹ ^ 2 * Real.cos ((s ^ 3 - 1) / 3),
        -(s⁻¹ ^ 2 * Real.sin ((s ^ 3 - 1) / 3))]
    IsMonotoneOperator planarRot ∧
      Continuous planarRot ∧
      (MonotoneEquation.zeroSet planarRot).Nonempty ∧
      IsRescaledTikhonovReg 1 β δ ∧
      deltaInfIndex 1 β δ = ((3 / 2 : ℝ) : EReal) ∧
      deltaSupIndex 1 β δ = ((3 / 2 : ℝ) : EReal) ∧
      (1 : EReal) < deltaInfIndex 1 β δ ∧
      IsRescaledTikhonovSol planarRot β δ 1 (WithLp.toLp 2 ![1, 0]) z ∧
      (∀ s ≥ 1, 1 ≤ ‖derivWithin z (Set.Ici 1) s‖) ∧
      ¬ ((fun s ↦ ‖derivWithin z (Set.Ici 1) s‖) =O[atTop]
        (fun s ↦ (tikhonovGamma 1 δ s)⁻¹)) := by
  intro H β δ z
  let e₀ : H := WithLp.toLp 2 ![1, 0]
  let e₁ : H := WithLp.toLp 2 ![0, 1]
  obtain ⟨hδ_reg, _, _, _⟩ := isTikhonovReg_alpha_div_t zero_lt_one zero_lt_two
  obtain ⟨hδ_cd, hδ_pos, _, hδ_div⟩ := isTikhonovReg_iff.mp hδ_reg
  have hβ_cd : ContDiffOn ℝ 1 β (Set.Ici 1) := contDiffOn_id.pow 2
  have hβ_pos : ∀ s ≥ 1, 0 < β s := fun s hs ↦ sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hs)
  have hzero_ratio : Tendsto (fun s ↦ δ s / β s) atTop (𝓝 0) := by
    have h3 : Tendsto (fun s : ℝ ↦ 2 * (s⁻¹ ^ 3)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.pow 3).const_mul (2 : ℝ)
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hs0 : s ≠ 0 := (lt_of_lt_of_le zero_lt_one hs).ne'
    dsimp only [β, δ]; field_simp [hs0]
  have hβ_div : Tendsto (fun s ↦ ∫ u in (1 : ℝ)..s, β u) atTop atTop := by
    have hev : (fun s ↦ ∫ u in (1 : ℝ)..s, β u) =ᶠ[atTop] fun s ↦ (s ^ 3 - 1) / 3 := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (((continuous_id.pow 3).sub continuous_const).div_const 3).continuousOn
        (fun u _ ↦ (((hasDerivAt_pow 3 u).sub_const 1).div_const 3 |>.congr_deriv
          (by ring)).hasDerivWithinAt)
        ((hβ_cd.continuousOn.mono
          (by rw [uIcc_of_le hs]; exact Icc_subset_Ici_self)).intervalIntegrable)]
      norm_num
    rw [tendsto_congr' hev]
    exact (((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).atTop_add
      (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_mul_const
      (by positivity : (0 : ℝ) < 3⁻¹)).congr fun s ↦ by ring
  have hreg : IsRescaledTikhonovReg 1 β δ :=
    isRescaledTikhonovReg_iff.mpr ⟨hβ_cd, hδ_cd, hβ_pos, hδ_pos, hzero_ratio, hδ_div, hβ_div⟩
  have hidx_pt : ∀ s ≥ (1 : ℝ),
      (derivWithin β (Set.Ici 1) s / β s - derivWithin δ (Set.Ici 1) s / δ s) / δ s = 3 / 2 := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hd_β : derivWithin β (Set.Ici 1) s = 2 * s :=
      ((hasDerivAt_pow 2 s).congr_deriv (by ring)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici 1 s hs)
    have hd_δ : derivWithin δ (Set.Ici 1) s = -2 / s ^ 2 :=
      (((hasDerivAt_const s (2 : ℝ)).div (hasDerivAt_id s) hs_pos.ne').congr_deriv
        (by dsimp only [id]; ring)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 s hs)
    rw [hd_β, hd_δ]; dsimp only [β, δ]; field_simp [hs_pos.ne']; ring
  obtain ⟨hinf_raw, hsup_raw⟩ := sInf_eq_coe_and_sSup_eq_coe_Ici_iff.mpr hidx_pt
  have hinf : deltaInfIndex 1 β δ = ((3 / 2 : ℝ) : EReal) := by
    simpa only [deltaInfIndex_def] using hinf_raw
  have hsup : deltaSupIndex 1 β δ = ((3 / 2 : ℝ) : EReal) := by
    simpa only [deltaSupIndex_def] using hsup_raw
  have h1_lt : (1 : EReal) < deltaInfIndex 1 β δ := by
    rw [hinf, ← EReal.coe_one, EReal.coe_lt_coe_iff]; norm_num
  have hz_basis : z = fun s ↦
      (s⁻¹ ^ 2 * Real.cos ((s ^ 3 - 1) / 3)) • e₀ +
        (-(s⁻¹ ^ 2 * Real.sin ((s ^ 3 - 1) / 3))) • e₁ := by
    funext s; ext i
    fin_cases i <;> simp [H, z, e₀, e₁]
  have hz_deriv : ∀ s ≥ (1 : ℝ),
      HasDerivAt z (-(β s • planarRot (z s) + δ s • z s)) s := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hd_θ : HasDerivAt (fun u : ℝ ↦ (u ^ 3 - 1) / 3) (s ^ 2) s := by
      convert (((hasDerivAt_pow 3 s).sub_const 1).div_const 3) using 1; ring
    have hd_inv2 : HasDerivAt (fun u : ℝ ↦ u⁻¹ ^ 2) (-2 * s⁻¹ ^ 3) s := by
      convert ((hasDerivAt_inv hs_pos.ne').pow 2) using 1; ring
    have hd_c₀ := hd_inv2.mul ((Real.hasDerivAt_cos _).comp s hd_θ)
    have hd_c₁ := (hd_inv2.mul ((Real.hasDerivAt_sin _).comp s hd_θ)).neg
    have hd_z : HasDerivAt z
        ((-2 * s⁻¹ ^ 3 * Real.cos ((s ^ 3 - 1) / 3) +
            s⁻¹ ^ 2 * (-Real.sin ((s ^ 3 - 1) / 3) * s ^ 2)) • e₀ +
          -(-2 * s⁻¹ ^ 3 * Real.sin ((s ^ 3 - 1) / 3) +
            s⁻¹ ^ 2 * (Real.cos ((s ^ 3 - 1) / 3) * s ^ 2)) • e₁) s := by
      rw [hz_basis]; exact (hd_c₀.smul_const e₀).add (hd_c₁.smul_const e₁)
    refine hd_z.congr_deriv ?_
    ext i
    fin_cases i
    · simp [H, z, e₀, e₁, planarRot_apply, β, δ]; field_simp [hs_pos.ne']
    · simp [H, z, e₀, e₁, planarRot_apply, β, δ]; field_simp [hs_pos.ne']; ring
  have hz_sol : IsRescaledTikhonovSol planarRot β δ 1 e₀ z :=
    isRescaledTikhonovSol_of_hasDerivAt_Ici lipschitzWith_planarRot hβ_cd.continuousOn
      hδ_cd.continuousOn (by ext i; fin_cases i <;> simp [z, e₀]) hz_deriv
  have hnorm_z : ∀ s ≥ (1 : ℝ), ‖z s‖ = s⁻¹ ^ 2 := fun s hs ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hsq : ‖z s‖ ^ 2 = (s⁻¹ ^ 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, z, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, neg_sq]
      nlinarith [Real.cos_sq_add_sin_sq ((s ^ 3 - 1) / 3)]
    nlinarith [norm_nonneg (z s), sq_pos_of_pos (inv_pos.mpr hs_pos)]
  have hvel_ge_one : ∀ s ≥ (1 : ℝ), 1 ≤ ‖derivWithin z (Set.Ici 1) s‖ := fun s hs ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    rw [hz_sol.derivWithin_Ici hβ_cd.continuousOn hδ_cd.continuousOn hs, norm_neg]
    have horth : ⟪β s • planarRot (z s), δ s • z s⟫_ℝ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, inner_planarRot_self, mul_zero, mul_zero]
    have hpyth : ‖β s • planarRot (z s) + δ s • z s‖ ^ 2 =
        ‖β s • planarRot (z s)‖ ^ 2 + ‖δ s • z s‖ ^ 2 := by
      rw [norm_add_sq_real, horth]; ring
    have h1_norm : ‖β s • planarRot (z s)‖ = 1 := by
      rw [norm_smul, norm_planarRot, hnorm_z s hs, Real.norm_of_nonneg (hβ_pos s hs).le]
      dsimp only [β]; field_simp [hs_pos.ne']
    have hge_sq : 1 ≤ ‖β s • planarRot (z s) + δ s • z s‖ ^ 2 := by
      rw [hpyth, h1_norm]; nlinarith [sq_nonneg ‖δ s • z s‖]
    nlinarith [norm_nonneg (β s • planarRot (z s) + δ s • z s)]
  have hnot_bigO : ¬ ((fun s ↦ ‖derivWithin z (Set.Ici 1) s‖) =O[atTop]
      (fun s ↦ (tikhonovGamma 1 δ s)⁻¹)) := by
    intro hO
    have hv_zero : Tendsto (fun s ↦ ‖derivWithin z (Set.Ici 1) s‖) atTop (𝓝 0) :=
      hO.trans_tendsto ((tendsto_tikhonovGamma_atTop hδ_div).inv_tendsto_atTop)
    have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto hv_zero
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs using hvel_ge_one s hs)
    linarith
  exact ⟨isMonotoneOperator_planarRot, lipschitzWith_planarRot.continuous,
    ⟨0, by simp [MonotoneEquation.mem_zeroSet_iff, planarRot_apply]⟩,
    hreg, hinf, hsup, h1_lt, hz_sol, hvel_ge_one, hnot_bigO⟩

/-- **Subcritical velocity counterexample ($-1 < \delta_i \le \delta_s < 1$)**: on $\mathbb{R}$
with $M(x) = x - 1$, $s_0 = 1$, $\beta(s) = 2 s e^{s^2}$, and $\delta(s) = 4 s$, all standing
hypotheses hold with $\delta_i = \delta_s = 1 / 2 \in (-1, 1)$, yet the explicit trajectory
$z(s) = 1 - 2 e^{-s^2} + 2 e^{-2 s^2}$ satisfies $\|\dot{z}(s)\| \ge s \cdot (\delta(s)/\beta(s))$
for all $s \ge 2$, refuting the unmultiplied bound
$\|\dot{z}(s)\| = \mathcal{O}(\delta(s) / \beta(s))$. -/
theorem rescaledTikhonov_subcritical_vel_counterexample :
    let M : ℝ → ℝ := fun x ↦ x - 1
    let β : ℝ → ℝ := fun s ↦ 2 * s * Real.exp (s ^ 2)
    let δ : ℝ → ℝ := fun s ↦ 4 * s
    let z : ℝ → ℝ := fun s ↦ 1 - 2 * Real.exp (-(s ^ 2)) + 2 * Real.exp (-(2 * s ^ 2))
    IsMonotoneOperator M ∧
      Continuous M ∧
      (MonotoneEquation.zeroSet M).Nonempty ∧
      IsRescaledTikhonovReg 1 β δ ∧
      deltaInfIndex 1 β δ = ((1 / 2 : ℝ) : EReal) ∧
      deltaSupIndex 1 β δ = ((1 / 2 : ℝ) : EReal) ∧
      ((-1 : EReal) < deltaInfIndex 1 β δ ∧ deltaSupIndex 1 β δ < (1 : EReal)) ∧
      IsRescaledTikhonovSol M β δ 1 (z 1) z ∧
      ¬ ((fun s ↦ ‖derivWithin z (Set.Ici 1) s‖) =O[atTop] (fun s ↦ δ s / β s)) := by
  intro M β δ z
  have hM : IsMonotoneOperator M := isMonotoneOperator_iff.mpr fun x y ↦ by
    simp only [M, RCLike.inner_apply, conj_trivial]; nlinarith [sq_nonneg (x - y)]
  have hlip_M : LipschitzWith 1 M := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp [M, dist_eq_norm]
  have hne_M : (MonotoneEquation.zeroSet M).Nonempty :=
    ⟨1, by simp [MonotoneEquation.mem_zeroSet_iff, M]⟩
  have hβ_cd : ContDiffOn ℝ 1 β (Set.Ici 1) :=
    (contDiffOn_const.mul contDiffOn_id).mul (contDiffOn_id.pow 2).exp
  have hδ_cd : ContDiffOn ℝ 1 δ (Set.Ici 1) := contDiffOn_const.mul contDiffOn_id
  have hβ_pos : ∀ s ≥ 1, 0 < β s := fun s hs ↦
    mul_pos (mul_pos zero_lt_two (lt_of_lt_of_le zero_lt_one hs)) (Real.exp_pos _)
  have hδ_pos : ∀ s ≥ 1, 0 < δ s := fun s hs ↦
    mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one hs)
  have hzero_ratio : Tendsto (fun s ↦ δ s / β s) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun s : ℝ ↦ 2 * Real.exp (-(s ^ 2))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))).const_mul 2
    refine hexp0.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hs0 : s ≠ 0 := (lt_of_lt_of_le zero_lt_one hs).ne'
    dsimp only [β, δ]; rw [Real.exp_neg]; field_simp [hs0, (Real.exp_pos (s ^ 2)).ne']; ring
  have hδ_div : Tendsto (fun s ↦ ∫ u in (1 : ℝ)..s, δ u) atTop atTop := by
    have hev : (fun s ↦ ∫ u in (1 : ℝ)..s, δ u) =ᶠ[atTop] fun s ↦ 2 * s ^ 2 - 2 := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (f := fun r : ℝ ↦ 2 * r ^ 2 - 2)
        ((continuous_const.mul (continuous_id.pow 2)).sub continuous_const).continuousOn
        (fun u _ ↦ (((hasDerivAt_pow 2 u).const_mul 2).sub_const 2 |>.congr_deriv
          (by ring)).hasDerivWithinAt)
        ((hδ_cd.continuousOn.mono
          (by rw [uIcc_of_le hs]; exact Icc_subset_Ici_self)).intervalIntegrable)]
      ring
    rw [tendsto_congr' hev]
    exact ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop zero_lt_two).atTop_add
      tendsto_const_nhds
  have hβ_div : Tendsto (fun s ↦ ∫ u in (1 : ℝ)..s, β u) atTop atTop := by
    have hev : (fun s ↦ ∫ u in (1 : ℝ)..s, β u) =ᶠ[atTop]
        fun s ↦ Real.exp (s ^ 2) - Real.exp 1 := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (f := fun r : ℝ ↦ Real.exp (r ^ 2))
        ((continuous_id.pow 2).rexp.continuousOn)
        (fun u _ ↦ ((hasDerivAt_pow 2 u).exp.congr_deriv (by simp; ring)).hasDerivWithinAt)
        ((hβ_cd.continuousOn.mono
          (by rw [uIcc_of_le hs]; exact Icc_subset_Ici_self)).intervalIntegrable)]
      norm_num
    rw [tendsto_congr' hev]
    exact (Real.tendsto_exp_atTop.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).atTop_add
      tendsto_const_nhds
  have hreg : IsRescaledTikhonovReg 1 β δ :=
    isRescaledTikhonovReg_iff.mpr ⟨hβ_cd, hδ_cd, hβ_pos, hδ_pos, hzero_ratio, hδ_div, hβ_div⟩
  have hidx_pt : ∀ s ≥ (1 : ℝ),
      (derivWithin β (Set.Ici 1) s / β s - derivWithin δ (Set.Ici 1) s / δ s) / δ s = 1 / 2 := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hd_β : derivWithin β (Set.Ici 1) s = (2 + 4 * s ^ 2) * Real.exp (s ^ 2) := by
      have hd1 : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
      have hd2 : HasDerivAt (fun r : ℝ ↦ Real.exp (r ^ 2)) (Real.exp (s ^ 2) * (2 * s)) s := by
        simpa using (hasDerivAt_pow 2 s).exp
      exact ((hd1.mul hd2).congr_deriv (by ring)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici 1 s hs)
    have hd_δ : derivWithin δ (Set.Ici 1) s = 4 := by
      have hd : HasDerivWithinAt δ 4 (Set.Ici 1) s := by
        simpa using ((hasDerivAt_id s).const_mul 4).hasDerivWithinAt
      exact hd.derivWithin (uniqueDiffOn_Ici 1 s hs)
    rw [hd_β, hd_δ]; dsimp only [β, δ]; field_simp [hs_pos.ne', (Real.exp_pos (s ^ 2)).ne']; ring
  obtain ⟨hinf_raw, hsup_raw⟩ := sInf_eq_coe_and_sSup_eq_coe_Ici_iff.mpr hidx_pt
  have hinf : deltaInfIndex 1 β δ = ((1 / 2 : ℝ) : EReal) := by
    simpa only [deltaInfIndex_def] using hinf_raw
  have hsup : deltaSupIndex 1 β δ = ((1 / 2 : ℝ) : EReal) := by
    simpa only [deltaSupIndex_def] using hsup_raw
  have hbet : (-1 : EReal) < deltaInfIndex 1 β δ ∧ deltaSupIndex 1 β δ < (1 : EReal) := by
    rw [hinf, hsup, show (-1 : EReal) = ((-1 : ℝ) : EReal) by rfl, ← EReal.coe_one,
      EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
    norm_num
  have hz_deriv : ∀ s : ℝ,
      HasDerivAt z (4 * s * Real.exp (-(s ^ 2)) - 8 * s * Real.exp (-(2 * s ^ 2))) s := fun s ↦ by
    have hd1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-(r ^ 2)))
        (Real.exp (-(s ^ 2)) * -(2 * s)) s := by simpa using (hasDerivAt_pow 2 s).neg.exp
    have hd2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-(2 * r ^ 2)))
        (Real.exp (-(2 * s ^ 2)) * -(4 * s)) s := by
      convert (((hasDerivAt_pow 2 s).const_mul 2).neg.exp) using 1; simp; ring
    exact (((hasDerivAt_const s (1 : ℝ)).sub (hd1.const_mul 2)).add
      (hd2.const_mul 2)).congr_deriv (by ring)
  have hode_pt : ∀ s : ℝ,
      4 * s * Real.exp (-(s ^ 2)) - 8 * s * Real.exp (-(2 * s ^ 2)) =
        -(β s • M (z s) + δ s • z s) := fun s ↦ by
    dsimp only [β, δ, M, z]
    have h2 : -(2 * s ^ 2) = -(s ^ 2) + -(s ^ 2) := by ring
    rw [smul_eq_mul, smul_eq_mul, h2, Real.exp_add, Real.exp_neg]
    field_simp [(Real.exp_pos (s ^ 2)).ne']; ring
  have hz_sol : IsRescaledTikhonovSol M β δ 1 (z 1) z :=
    isRescaledTikhonovSol_of_hasDerivAt_Ici hlip_M hβ_cd.continuousOn hδ_cd.continuousOn rfl
      fun s _ ↦ (hz_deriv s).congr_deriv (hode_pt s)
  have hnot_bigO : ¬ ((fun s ↦ ‖derivWithin z (Set.Ici 1) s‖) =O[atTop]
      (fun s ↦ δ s / β s)) := by
    intro hO
    obtain ⟨C, hC⟩ := isBigO_iff.mp hO
    obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp hC
    let s : ℝ := max (max 2 S₀) (C + 1)
    have hs2 : (2 : ℝ) ≤ s := (le_max_left 2 S₀).trans (le_max_left _ _)
    have hsS₀ : S₀ ≤ s := (le_max_right 2 S₀).trans (le_max_left _ _)
    have hsC : C + 1 ≤ s := le_max_right _ _
    have hs1 : (1 : ℝ) ≤ s := by linarith
    have hs_pos : 0 < s := by linarith
    have hbd := hS₀ s hsS₀
    have hdz : derivWithin z (Set.Ici 1) s =
        4 * s * Real.exp (-(s ^ 2)) * (1 - 2 * Real.exp (-(s ^ 2))) := by
      rw [((hz_deriv s).hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici 1 s hs1)]
      have h2 : -(2 * s ^ 2) = -(s ^ 2) + -(s ^ 2) := by ring
      rw [h2, Real.exp_add]; ring
    have hexp_ge5 : (5 : ℝ) ≤ Real.exp (s ^ 2) := by
      nlinarith [Real.add_one_le_exp (s ^ 2), hs2]
    have hexp_neg_le : Real.exp (-(s ^ 2)) ≤ 1 / 5 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) hexp_ge5
    have hfac_ge : (1 / 2 : ℝ) ≤ 1 - 2 * Real.exp (-(s ^ 2)) := by linarith
    have hdz_ge : s * (δ s / β s) ≤ ‖derivWithin z (Set.Ici 1) s‖ := by
      have hratio_eq : δ s / β s = 2 * Real.exp (-(s ^ 2)) := by
        dsimp only [β, δ]; rw [Real.exp_neg]
        field_simp [hs_pos.ne', (Real.exp_pos (s ^ 2)).ne']; ring
      have hdz_nn : 0 ≤ derivWithin z (Set.Ici 1) s := by
        rw [hdz]; exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (by linarith)
      rw [Real.norm_of_nonneg hdz_nn, hdz, hratio_eq]
      nlinarith [Real.exp_pos (-(s ^ 2)), hfac_ge]
    have hpos_ratio : 0 < δ s / β s := div_pos (hδ_pos s hs1) (hβ_pos s hs1)
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hpos_ratio.le] at hbd
    linarith [le_of_mul_le_mul_right (hdz_ge.trans hbd) hpos_ratio]
  exact ⟨hM, hlip_M.continuous, hne_M, hreg, hinf, hsup, hbet, hz_sol, hnot_bigO⟩

end RescaledRatesAndCounterexamples

end Papers.arxiv_2406_00852
