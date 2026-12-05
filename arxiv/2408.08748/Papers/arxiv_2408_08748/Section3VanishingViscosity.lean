module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kayyunnapara Divya Joseph, P. A Dinesh,
   "Initial Boundary Value Problem For A Non-conservative System In Elastodynamics",
   arXiv:2408.08748, https://arxiv.org/abs/2408.08748, DOI:
   https://doi.org/10.1016/S0252-9602(18)30800-2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08748.Section3RobinSemigroup
public import Papers.arxiv_2408_08748.Section3ViscousBounds

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact

/-!
# Section 3 (Part III-E): Vanishing-Viscosity Convergence for General Robin Heat Solutions

This module establishes interior continuity and measurability, almost-everywhere pointwise
convergence at Fréchet differentiability points of `variationalPotential`, distributional
convergence against compactly supported continuous test functions, the viscous weak identity,
and the packaged existence and vanishing-viscosity theorem for `robinHeatSolution`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology MeasureTheory

/-! ### 1. Interior continuity and measurability of viscous velocity and stress -/

private lemma isOpen_quarterPlane_vv : IsOpen quarterPlane := by
  rw [show quarterPlane = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} from Set.ext fun ⟨_, _⟩ ↦
    mem_quarterPlane_iff]
  exact (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd)

private lemma robinHeatSolution_viscousVelocity_c3 {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) {ε : ℝ} (hε : 0 < ε) :
    ∀ p ∈ quarterPlane,
      ContDiffAt ℝ 3
        (Function.uncurry (viscousLevelSetVelocity ε k j (robinHeatSolution k j u₀ u_b ε)))
        p := by
  let w := robinHeatSolution k j u₀ u_b ε
  let W : ℝ × ℝ → ℝ := Function.uncurry w
  let Wx : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ W q (1, 0)
  have hw_c4 := (robinHeatSolution_smooth_heat (k := k) (j := j) hu₀ hub hε).1
  have hW_c4 : ∀ q ∈ quarterPlane, ContDiffAt ℝ 4 W q :=
    fun q hq ↦ hw_c4.contDiffAt (isOpen_quarterPlane_vv.mem_nhds hq)
  intro p hp
  have hWx_at : ContDiffAt ℝ 3 Wx p :=
    ((hW_c4 p hp).fderiv_right (m := 3) (by norm_num)).clm_apply contDiffAt_const
  have h_ev : Function.uncurry (viscousLevelSetVelocity ε k j w) =ᶠ[𝓝 p]
      fun q ↦ (-2 * ε * Wx q) / W q + (-1 : ℝ) ^ (j + 1) * k := by
    filter_upwards [isOpen_quarterPlane_vv.mem_nhds hp] with q hq
    have hd := ((hW_c4 q hq).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      (f := fun z ↦ (z, q.2)) q.1 ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))
    have hdx : deriv (fun z ↦ w z q.2) q.1 = Wx q := by
      simpa [Function.comp_def, W, Wx] using hd.deriv
    simp only [Function.uncurry, viscousLevelSetVelocity_def, hopfColeVelocity_def, hdx, W]
  have hw_pos : W p ≠ 0 := (robinHeatSolution_pos hu₀ hub hε hp.1.le hp.2.le).ne'
  have hcont_rhs : ContDiffAt ℝ 3
      (fun q ↦ (-2 * ε * Wx q) / W q + (-1 : ℝ) ^ (j + 1) * k) p :=
    ((contDiffAt_const.mul hWx_at).div ((hW_c4 p hp).of_le (by norm_num)) hw_pos).add
      contDiffAt_const
  exact hcont_rhs.congr_of_eventuallyEq h_ev

/-- Joint interior continuity of `viscousLevelSetVelocity` for `robinHeatSolution` on
`quarterPlane`. -/
theorem continuousOn_robinHeatSolution_viscousVelocity
    {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn
      (Function.uncurry (viscousLevelSetVelocity ε k j (robinHeatSolution k j u₀ u_b ε)))
      quarterPlane := fun p hp ↦
  (robinHeatSolution_viscousVelocity_c3 hu₀ hub hε p hp).continuousAt.continuousWithinAt

/-- Joint interior continuity of `viscousLevelSetStress` for `robinHeatSolution` on
`quarterPlane`. -/
theorem continuousOn_robinHeatSolution_viscousStress
    {k c M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn
      (Function.uncurry (viscousLevelSetStress ε k c j (robinHeatSolution k j u₀ u_b ε)))
      quarterPlane := by
  have hcont_u := continuousOn_robinHeatSolution_viscousVelocity (k := k) (j := j) hu₀ hub hε
  have h_eq : Function.uncurry (viscousLevelSetStress ε k c j (robinHeatSolution k j u₀ u_b ε)) =
      fun p ↦ levelSetStress k c j
        (Function.uncurry (viscousLevelSetVelocity ε k j (robinHeatSolution k j u₀ u_b ε)) p) :=
    funext fun ⟨x, t⟩ ↦ viscousLevelSetStress_def ε k c j _ x t
  rw [h_eq]
  exact (continuous_levelSetStress k c j).comp_continuousOn hcont_u

/-- `AEStronglyMeasurable` on `quarterPlane` for `viscousLevelSetVelocity` of
`robinHeatSolution`. -/
theorem aestronglyMeasurable_robinHeatSolution_viscousVelocity
    {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {ε : ℝ} (hε : 0 < ε) :
    AEStronglyMeasurable
      (Function.uncurry (viscousLevelSetVelocity ε k j (robinHeatSolution k j u₀ u_b ε)))
      (volume.restrict quarterPlane) :=
  (continuousOn_robinHeatSolution_viscousVelocity hu₀ hub hε).aestronglyMeasurable
    measurableSet_quarterPlane

/-- `AEStronglyMeasurable` on `quarterPlane` for `viscousLevelSetStress` of
`robinHeatSolution`. -/
theorem aestronglyMeasurable_robinHeatSolution_viscousStress
    {k c M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {ε : ℝ} (hε : 0 < ε) :
    AEStronglyMeasurable
      (Function.uncurry (viscousLevelSetStress ε k c j (robinHeatSolution k j u₀ u_b ε)))
      (volume.restrict quarterPlane) :=
  (continuousOn_robinHeatSolution_viscousStress hu₀ hub hε).aestronglyMeasurable
    measurableSet_quarterPlane

/-! ### 2. Pointwise convergence at points of differentiability and a.e. convergence -/

/-- Pointwise vanishing-viscosity convergence of `hopfColeVelocity`, `viscousLevelSetVelocity`, and
`viscousLevelSetStress` at any `(x₀, t₀) ∈ quarterPlane` where `variationalPotential` is
Fréchet differentiable. -/
theorem robinHeatSolution_tendsto_at_differentiableAt
    {k c M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {x₀ t₀ : ℝ} (hx₀ : 0 < x₀) (ht₀ : 0 < t₀)
    (hdiff : DifferentiableAt ℝ (Function.uncurry (variationalPotential k j u₀ u_b)) (x₀, t₀)) :
    Tendsto (fun ε ↦ hopfColeVelocity ε (robinHeatSolution k j u₀ u_b ε) x₀ t₀)
      (𝓝[>] 0) (𝓝 (variationalSlope k j u₀ u_b x₀ t₀)) ∧
    Tendsto (fun ε ↦ viscousLevelSetVelocity ε k j (robinHeatSolution k j u₀ u_b ε) x₀ t₀)
      (𝓝[>] 0) (𝓝 (variationalVelocity k j u₀ u_b x₀ t₀)) ∧
    Tendsto (fun ε ↦ viscousLevelSetStress ε k c j (robinHeatSolution k j u₀ u_b ε) x₀ t₀)
      (𝓝[>] 0) (𝓝 (variationalStress k c j u₀ u_b x₀ t₀)) := by
  let r' : ℝ := x₀ / 2
  have hr' : 0 < r' := by positivity
  have hr'x : r' < x₀ := by dsimp only [r']; linarith
  let r : ℝ := r' / 2
  have hr : 0 < r := by positivity
  have hβ_cont : Continuous (fun t ↦ |shiftedBurgersVel k j (u_b t)|) := by
    simp_rw [shiftedBurgersVel_def]
    exact (hub.sub continuous_const).abs
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht₀.le)
    hβ_cont.continuousOn
  let M_b : ℝ := |shiftedBurgersVel k j (u_b s₀)|
  have hMb : 0 ≤ M_b := abs_nonneg _
  have hβ_bd : ∀ t ∈ Icc 0 t₀, |shiftedBurgersVel k j (u_b t)| ≤ M_b := fun t ht ↦ hs₀ ht
  let M : ℝ := max (M₀ + |k|) M_b
  have hM : 0 ≤ M := le_trans hMb (le_max_right _ _)
  let K : ℝ := 8 / t₀ + 8 * M / r' + 64 / r' ^ 2
  have hfx₀ : DifferentiableAt ℝ (fun z ↦ variationalPotential k j u₀ u_b z t₀) x₀ := by
    have hc := hdiff.hasFDerivAt.comp_hasDerivAt x₀
      ((hasDerivAt_id' x₀).prodMk (hasDerivAt_const x₀ t₀))
    exact (by simpa [Function.comp_def] using hc : HasDerivAt _ _ x₀).differentiableAt
  have hconv : ∀ x ∈ Icc (x₀ - r) (x₀ + r),
      Tendsto (fun ε ↦ -2 * ε * Real.log (robinHeatSolution k j u₀ u_b ε x t₀))
        (𝓝[>] 0) (𝓝 (variationalPotential k j u₀ u_b x t₀)) := fun x hx ↦
    (tendsto_hopfCole_potential_robinHeatSolution (k := k) (j := j) hu₀ hub).2 x
      (by dsimp only [r, r'] at hx; linarith [hx.1]) t₀ ht₀
  have hreg : ∃ ε₁ > 0, ∀ ε ∈ Ioo 0 ε₁, ∀ x ∈ Ioo (x₀ - r) (x₀ + r),
      HasDerivAt (fun z ↦ -2 * ε * Real.log (robinHeatSolution k j u₀ u_b ε z t₀))
        (hopfColeVelocity ε (robinHeatSolution k j u₀ u_b ε) x t₀) x ∧
      HasDerivAt (fun z ↦ hopfColeVelocity ε (robinHeatSolution k j u₀ u_b ε) z t₀)
        (deriv (fun y ↦ hopfColeVelocity ε (robinHeatSolution k j u₀ u_b ε) y t₀) x) x ∧
      deriv (fun y ↦ hopfColeVelocity ε (robinHeatSolution k j u₀ u_b ε) y t₀) x ≤ K := by
    refine ⟨1, zero_lt_one, fun ε hε x hx ↦ ?_⟩
    have hw_smooth := robinHeatSolution_smooth_heat (k := k) (j := j) hu₀ hub hε.1
    have hbdd : ∀ z ∈ Icc (x₀ - r') (x₀ + r'), ∀ t ∈ Icc (t₀ / 2) t₀,
        |hopfColeVelocity ε (robinHeatSolution k j u₀ u_b ε) z t| ≤ M := fun z hz t ht ↦
      robinHeatSolution_hopfColeVelocity_bound hu₀ hub hε.1 ht₀ hMb hβ_bd z
        (by dsimp only [r'] at hz; linarith [hz.1]) t ⟨by linarith [ht.1], ht.2⟩
    obtain ⟨hders, hsc⟩ := viscousBurgers_semiconcave_interior hε hr' hr'x ht₀ hM hw_smooth.1
      (fun z t hzt ↦ robinHeatSolution_pos hu₀ hub hε.1 hzt.1.le hzt.2.le)
      (fun z t hzt ↦ (hw_smooth.2 z hzt.1 t hzt.2).2.2.2) hbdd
    have hx_r' : x ∈ Ioo (x₀ - r') (x₀ + r') :=
      ⟨by dsimp only [r, r'] at hx ⊢; linarith [hx.1],
       by dsimp only [r, r'] at hx ⊢; linarith [hx.2]⟩
    have hx_half : x ∈ Ioo (x₀ - r' / 2) (x₀ + r' / 2) :=
      ⟨by dsimp only [r] at hx; linarith [hx.1], by dsimp only [r] at hx; linarith [hx.2]⟩
    exact ⟨(hders x hx_r').1, (hders x hx_r').2, hsc x hx_half⟩
  have hslope := tendsto_deriv_of_semiconcave_tendsto hr hfx₀ hconv hreg
  rw [← variationalSlope_def] at hslope
  have hu : Tendsto
      (fun ε ↦ viscousLevelSetVelocity ε k j (robinHeatSolution k j u₀ u_b ε) x₀ t₀)
      (𝓝[>] 0) (𝓝 (variationalVelocity k j u₀ u_b x₀ t₀)) := by
    simpa only [viscousLevelSetVelocity_def, variationalVelocity_def] using
      hslope.add_const ((-1 : ℝ) ^ (j + 1) * k)
  have hσ : Tendsto
      (fun ε ↦ viscousLevelSetStress ε k c j (robinHeatSolution k j u₀ u_b ε) x₀ t₀)
      (𝓝[>] 0) (𝓝 (variationalStress k c j u₀ u_b x₀ t₀)) := by
    rw [show (fun ε ↦ viscousLevelSetStress ε k c j (robinHeatSolution k j u₀ u_b ε) x₀ t₀) =
        levelSetStress k c j ∘
          fun ε ↦ viscousLevelSetVelocity ε k j (robinHeatSolution k j u₀ u_b ε) x₀ t₀ from
      funext fun ε ↦ viscousLevelSetStress_def ε k c j _ x₀ t₀, variationalStress_def]
    exact (continuous_levelSetStress k c j).continuousAt.tendsto.comp hu
  exact ⟨hslope, hu, hσ⟩

/-- Almost-everywhere vanishing-viscosity convergence on `quarterPlane` for `(u^ε, σ^ε)` of
`robinHeatSolution`. -/
theorem robinHeatSolution_ae_tendsto_variational
    {k c M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) :
    ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ quarterPlane →
      Tendsto (fun ε ↦ viscousLevelSetVelocity ε k j (robinHeatSolution k j u₀ u_b ε) p.1 p.2)
        (𝓝[>] 0) (𝓝 (variationalVelocity k j u₀ u_b p.1 p.2)) ∧
      Tendsto (fun ε ↦ viscousLevelSetStress ε k c j (robinHeatSolution k j u₀ u_b ε) p.1 p.2)
        (𝓝[>] 0) (𝓝 (variationalStress k c j u₀ u_b p.1 p.2)) := by
  filter_upwards [ae_differentiableAt_variationalPotential (k := k) (j := j) hu₀ hub]
    with ⟨x, t⟩ hdiff ⟨hx, ht⟩
  exact (robinHeatSolution_tendsto_at_differentiableAt hu₀ hub hx ht (hdiff ⟨hx, ht⟩)).2

/-! ### 3. Distributional convergence against compactly supported continuous test functions -/

/-- Distributional convergence of `(u^{ε_n}, σ^{ε_n})` to `(variationalVelocity,
variationalStress)` against any compactly supported continuous test function `φ` on
`quarterPlane`. -/
theorem robinHeatSolution_tendsto_distributions
    {k c M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {εSeq : ℕ → ℝ} (hε_pos : ∀ n, 0 < εSeq n) (hε_lim : Tendsto εSeq atTop (𝓝 0))
    {φ : ℝ × ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_comp : HasCompactSupport φ) :
    (∀ n,
      IntegrableOn
        (fun p : ℝ × ℝ ↦
          viscousLevelSetVelocity (εSeq n) k j (robinHeatSolution k j u₀ u_b (εSeq n)) p.1 p.2 *
            φ p) quarterPlane volume ∧
      IntegrableOn
        (fun p : ℝ × ℝ ↦
          viscousLevelSetStress (εSeq n) k c j (robinHeatSolution k j u₀ u_b (εSeq n)) p.1 p.2 *
            φ p) quarterPlane volume) ∧
    IntegrableOn
      (fun p : ℝ × ℝ ↦ variationalVelocity k j u₀ u_b p.1 p.2 * φ p) quarterPlane volume ∧
    IntegrableOn
      (fun p : ℝ × ℝ ↦ variationalStress k c j u₀ u_b p.1 p.2 * φ p) quarterPlane volume ∧
    Tendsto
      (fun n ↦ ∫ p in quarterPlane,
        viscousLevelSetVelocity (εSeq n) k j (robinHeatSolution k j u₀ u_b (εSeq n)) p.1 p.2 *
          φ p)
      atTop (𝓝 (∫ p in quarterPlane, variationalVelocity k j u₀ u_b p.1 p.2 * φ p)) ∧
    Tendsto
      (fun n ↦ ∫ p in quarterPlane,
        viscousLevelSetStress (εSeq n) k c j (robinHeatSolution k j u₀ u_b (εSeq n)) p.1 p.2 *
          φ p)
      atTop (𝓝 (∫ p in quarterPlane, variationalStress k c j u₀ u_b p.1 p.2 * φ p)) := by
  have hT_ex : ∃ T > 0, ∀ p ∈ tsupport φ, p.2 ≤ T := by
    rcases (tsupport φ).eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, zero_lt_one, fun p hp ↦ by simp [hemp] at hp⟩
    · obtain ⟨p_max, _, hp_max⟩ := hφ_comp.exists_isMaxOn hne continuous_snd.continuousOn
      exact ⟨max 1 p_max.2, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
        fun p hp ↦ (hp_max hp).trans (le_max_right _ _)⟩
  obtain ⟨T, hT, hsupp_T⟩ := hT_ex
  obtain ⟨M_u, hMu, hstrip⟩ :=
    robinHeatSolution_viscousVelocity_strip_bound (k := k) (c := c) (j := j) hu₀ hub hT
  let M_σ : ℝ := |k| * M_u + |c|
  have hφ_int : IntegrableOn φ quarterPlane volume :=
    (hφ_cont.integrable_of_hasCompactSupport hφ_comp).integrableOn
  let u_n : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    viscousLevelSetVelocity (εSeq n) k j (robinHeatSolution k j u₀ u_b (εSeq n)) p.1 p.2
  let σ_n : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    viscousLevelSetStress (εSeq n) k c j (robinHeatSolution k j u₀ u_b (εSeq n)) p.1 p.2
  let u_lim : ℝ × ℝ → ℝ := fun p ↦ variationalVelocity k j u₀ u_b p.1 p.2
  let σ_lim : ℝ × ℝ → ℝ := fun p ↦ variationalStress k c j u₀ u_b p.1 p.2
  have hub_visc : ∀ n, ∀ p ∈ quarterPlane,
      ‖u_n n p * φ p‖ ≤ M_u * ‖φ p‖ ∧ ‖σ_n n p * φ p‖ ≤ M_σ * ‖φ p‖ := fun n p hp ↦ by
    by_cases hmem : p ∈ tsupport φ
    · obtain ⟨hu_le, hσ_le⟩ := hstrip (εSeq n) (hε_pos n) p.1 hp.1 p.2 ⟨hp.2, hsupp_T p hmem⟩
      simp only [norm_mul, Real.norm_eq_abs]
      exact ⟨mul_le_mul_of_nonneg_right hu_le (abs_nonneg _),
        mul_le_mul_of_nonneg_right hσ_le (abs_nonneg _)⟩
    · simp [image_eq_zero_of_notMem_tsupport hmem]
  have hmeas_u : ∀ n, AEStronglyMeasurable (u_n n) (volume.restrict quarterPlane) := fun n ↦
    aestronglyMeasurable_robinHeatSolution_viscousVelocity hu₀ hub (hε_pos n)
  have hmeas_σ : ∀ n, AEStronglyMeasurable (σ_n n) (volume.restrict quarterPlane) := fun n ↦
    aestronglyMeasurable_robinHeatSolution_viscousStress hu₀ hub (hε_pos n)
  have hε_gt : Tendsto εSeq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_lim, Filter.Eventually.of_forall hε_pos⟩
  have hae_seq : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict quarterPlane),
      Tendsto (fun n ↦ u_n n p) atTop (𝓝 (u_lim p)) ∧
      Tendsto (fun n ↦ σ_n n p) atTop (𝓝 (σ_lim p)) := by
    rw [ae_restrict_iff' measurableSet_quarterPlane]
    filter_upwards [robinHeatSolution_ae_tendsto_variational hu₀ hub] with p hp hp_mem
    exact ⟨(hp hp_mem).1.comp hε_gt, (hp hp_mem).2.comp hε_gt⟩
  have hmeas_lim_u := aestronglyMeasurable_of_tendsto_ae atTop hmeas_u (hae_seq.mono fun _ h ↦ h.1)
  have hmeas_lim_σ := aestronglyMeasurable_of_tendsto_ae atTop hmeas_σ (hae_seq.mono fun _ h ↦ h.2)
  refine ⟨fun n ↦ ⟨Integrable.mono' (hφ_int.norm.const_mul M_u)
        ((hmeas_u n).mul hφ_int.aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_quarterPlane).mono fun p hp ↦ (hub_visc n p hp).1),
      Integrable.mono' (hφ_int.norm.const_mul M_σ)
        ((hmeas_σ n).mul hφ_int.aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_quarterPlane).mono fun p hp ↦ (hub_visc n p hp).2)⟩,
    Integrable.mono' (hφ_int.norm.const_mul M_u) (hmeas_lim_u.mul hφ_int.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_quarterPlane).and hae_seq |>.mono fun p ⟨hp, hu_p, _⟩ ↦
        le_of_tendsto (hu_p.mul_const (φ p)).norm
          (Filter.Eventually.of_forall fun n ↦ (hub_visc n p hp).1)),
    Integrable.mono' (hφ_int.norm.const_mul M_σ) (hmeas_lim_σ.mul hφ_int.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_quarterPlane).and hae_seq |>.mono fun p ⟨hp, _, hσ_p⟩ ↦
        le_of_tendsto (hσ_p.mul_const (φ p)).norm
          (Filter.Eventually.of_forall fun n ↦ (hub_visc n p hp).2)),
    tendsto_integral_of_dominated_convergence (fun p ↦ M_u * ‖φ p‖)
      (fun n ↦ (hmeas_u n).mul hφ_int.aestronglyMeasurable) (hφ_int.norm.const_mul M_u)
      (fun n ↦ (ae_restrict_mem measurableSet_quarterPlane).mono fun p hp ↦ (hub_visc n p hp).1)
      (hae_seq.mono fun p hp ↦ hp.1.mul_const (φ p)),
    tendsto_integral_of_dominated_convergence (fun p ↦ M_σ * ‖φ p‖)
      (fun n ↦ (hmeas_σ n).mul hφ_int.aestronglyMeasurable) (hφ_int.norm.const_mul M_σ)
      (fun n ↦ (ae_restrict_mem measurableSet_quarterPlane).mono fun p hp ↦ (hub_visc n p hp).2)
      (hae_seq.mono fun p hp ↦ hp.2.mul_const (φ p))⟩

/-! ### 4. Viscous weak identity and packaged existence + vanishing-viscosity theorem -/

private lemma box_integral_eq_zero_of_hasDerivAt_x {a b t₁ t₂ : ℝ} (hab : a ≤ b)
    {H D : ℝ × ℝ → ℝ} (hD_cont : ContinuousOn D (Icc a b ×ˢ Icc t₁ t₂))
    (hD_deriv : ∀ t ∈ Ioc t₁ t₂, ∀ x ∈ Icc a b, HasDerivAt (fun z ↦ H (z, t)) (D (x, t)) x)
    (hH_bdry : ∀ t ∈ Ioc t₁ t₂, H (a, t) = 0 ∧ H (b, t) = 0) :
    (∫ q in Ioc a b ×ˢ Ioc t₁ t₂, D q) = 0 := by
  have hD_int : IntegrableOn D (Ioc a b ×ˢ Ioc t₁ t₂) (volume.prod volume) :=
    (hD_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, ← setIntegral_prod_swap,
    setIntegral_prod (fun z ↦ D z.swap) hD_int.swap]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
  simp only [Prod.swap_prod_mk]
  rw [← intervalIntegral.integral_of_le hab]
  have hint_x : IntervalIntegrable (fun z ↦ D (z, t)) volume a b :=
    ((hD_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun z hz ↦ ⟨hz, Ioc_subset_Icc_self ht⟩).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z hz ↦ hD_deriv t ht z (uIcc_of_le hab ▸ hz)) hint_x,
    (hH_bdry t ht).2, (hH_bdry t ht).1, sub_self]

private lemma box_integral_eq_zero_of_hasDerivAt_t {a b t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂)
    {H D : ℝ × ℝ → ℝ} (hD_cont : ContinuousOn D (Icc a b ×ˢ Icc t₁ t₂))
    (hD_deriv : ∀ x ∈ Ioc a b, ∀ t ∈ Icc t₁ t₂, HasDerivAt (fun s ↦ H (x, s)) (D (x, t)) t)
    (hH_bdry : ∀ x ∈ Ioc a b, H (x, t₁) = 0 ∧ H (x, t₂) = 0) :
    (∫ q in Ioc a b ×ˢ Ioc t₁ t₂, D q) = 0 := by
  have hD_int : IntegrableOn D (Ioc a b ×ˢ Ioc t₁ t₂) (volume.prod volume) :=
    (hD_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, setIntegral_prod _ hD_int]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  rw [← intervalIntegral.integral_of_le ht₁₂]
  have hint_t : IntervalIntegrable (fun s ↦ D (x, s)) volume t₁ t₂ :=
    ((hD_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs ↦ ⟨Ioc_subset_Icc_self hx, hs⟩).mono (by rw [uIcc_of_le ht₁₂])).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hD_deriv x hx s (uIcc_of_le ht₁₂ ▸ hs)) hint_t,
    (hH_bdry x hx).2, (hH_bdry x hx).1, sub_self]

private lemma robinHeatSolution_viscousVelocity_reg {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) {ε : ℝ} (hε : 0 < ε) :
    let uε := viscousLevelSetVelocity ε k j (robinHeatSolution k j u₀ u_b ε)
    let U_fn := Function.uncurry uε
    let Ut_fn := fun q : ℝ × ℝ ↦ fderiv ℝ U_fn q (0, 1)
    let Ux_fn := fun q : ℝ × ℝ ↦ fderiv ℝ U_fn q (1, 0)
    let Uxx_fn := fun q : ℝ × ℝ ↦ fderiv ℝ Ux_fn q (1, 0)
    ContinuousOn U_fn quarterPlane ∧ ContinuousOn Ut_fn quarterPlane ∧
    ContinuousOn Ux_fn quarterPlane ∧ ContinuousOn Uxx_fn quarterPlane ∧
    ∀ x t, (x, t) ∈ quarterPlane →
      HasDerivAt (fun s ↦ uε x s) (Ut_fn (x, t)) t ∧
      HasDerivAt (fun z ↦ uε z t) (Ux_fn (x, t)) x ∧
      HasDerivAt (fun z ↦ Ux_fn (z, t)) (Uxx_fn (x, t)) x ∧
      Ut_fn (x, t) + (uε x t - (-1 : ℝ) ^ (j + 1) * k) * Ux_fn (x, t) = ε * Uxx_fn (x, t) := by
  intro uε U_fn Ut_fn Ux_fn Uxx_fn
  have hU_c3 := robinHeatSolution_viscousVelocity_c3 (k := k) (j := j) hu₀ hub hε
  have hUt_c2 : ∀ q ∈ quarterPlane, ContDiffAt ℝ 2 Ut_fn q := fun q hq ↦
    ((hU_c3 q hq).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hUx_c2 : ∀ q ∈ quarterPlane, ContDiffAt ℝ 2 Ux_fn q := fun q hq ↦
    ((hU_c3 q hq).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hUxx_c1 : ∀ q ∈ quarterPlane, ContDiffAt ℝ 1 Uxx_fn q := fun q hq ↦
    ((hUx_c2 q hq).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hburg := (isParabolicElastodynamicsSolution_levelSet_iff ε k 0 j isOpen_quarterPlane_vv).mp
    (robinHeatSolution_parabolic_and_robinBC (k := k) (j := j) hu₀ hub (c := 0) hε).2.2.2.1
  refine ⟨fun q hq ↦ (hU_c3 q hq).continuousAt.continuousWithinAt,
    fun q hq ↦ (hUt_c2 q hq).continuousAt.continuousWithinAt,
    fun q hq ↦ (hUx_c2 q hq).continuousAt.continuousWithinAt,
    fun q hq ↦ (hUxx_c1 q hq).continuousAt.continuousWithinAt, fun x t hxt ↦ ?_⟩
  have hUd := (hU_c3 (x, t) hxt).differentiableAt (by norm_num)
  have hUxd := (hUx_c2 (x, t) hxt).differentiableAt (by norm_num)
  have hut : HasDerivAt (fun s ↦ uε x s) (Ut_fn (x, t)) t := by
    simpa [Function.comp_def, U_fn, Ut_fn] using hUd.hasFDerivAt.comp_hasDerivAt
      (f := fun s ↦ (x, s)) t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
  have hux : HasDerivAt (fun z ↦ uε z t) (Ux_fn (x, t)) x := by
    simpa [Function.comp_def, U_fn, Ux_fn] using hUd.hasFDerivAt.comp_hasDerivAt
      (f := fun z ↦ (z, t)) x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))
  have huxx : HasDerivAt (fun z ↦ Ux_fn (z, t)) (Uxx_fn (x, t)) x := by
    simpa [Function.comp_def, Ux_fn, Uxx_fn] using hUxd.hasFDerivAt.comp_hasDerivAt
      (f := fun z ↦ (z, t)) x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))
  have hvx_ev : (fun z ↦ deriv (fun w ↦ shiftedBurgersVel k j (uε w t)) z) =ᶠ[𝓝 x]
      fun z ↦ Ux_fn (z, t) := by
    filter_upwards [Ioi_mem_nhds hxt.1] with z hz
    have hzd := (hU_c3 (z, t) ⟨hz, hxt.2⟩).differentiableAt (by norm_num)
    have hzx : HasDerivAt (fun w ↦ uε w t) (Ux_fn (z, t)) z := by
      simpa [Function.comp_def, U_fn, Ux_fn] using hzd.hasFDerivAt.comp_hasDerivAt
        (f := fun w ↦ (w, t)) z ((hasDerivAt_id' z).prodMk (hasDerivAt_const z t))
    exact (hzx.sub_const ((-1 : ℝ) ^ (j + 1) * k)).deriv
  have hpde := (hburg x t hxt).2.2.2
  simp only [shiftedBurgersVel_def] at hpde hvx_ev
  rw [(hut.sub_const ((-1 : ℝ) ^ (j + 1) * k)).deriv,
    (hux.sub_const ((-1 : ℝ) ^ (j + 1) * k)).deriv, hvx_ev.deriv_eq.trans huxx.deriv] at hpde
  exact ⟨hut, hux, huxx, hpde⟩

/-- Viscous weak identity on `quarterPlane` for
`uε = viscousLevelSetVelocity ε k j (robinHeatSolution k j u₀ u_b ε)`. -/
theorem robinHeatSolution_viscous_weak_identity
    {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {ε : ℝ} (hε : 0 < ε) {φ : ℝ × ℝ → ℝ} (hφ : IsQuarterPlaneTestFunction φ) :
    let uε := viscousLevelSetVelocity ε k j (robinHeatSolution k j u₀ u_b ε);
    -(∫ p in quarterPlane,
        (uε p.1 p.2 * deriv (fun s ↦ φ (p.1, s)) p.2 +
          (uε p.1 p.2 ^ 2 / 2 - (-1 : ℝ) ^ (j + 1) * k * uε p.1 p.2) *
            deriv (fun z ↦ φ (z, p.2)) p.1)) =
      ε * ∫ p in quarterPlane,
        uε p.1 p.2 * deriv (fun y ↦ deriv (fun z ↦ φ (z, p.2)) y) p.1 := by
  intro uε
  obtain ⟨a, b, t₁, t₂, ha, hab, ht₁, ht₁₂, hbox⟩ := exists_positive_box_of_testFunction hφ
  let s := (-1 : ℝ) ^ (j + 1)
  let U_fn := Function.uncurry uε
  let Ut_fn := fun q : ℝ × ℝ ↦ fderiv ℝ U_fn q (0, 1)
  let Ux_fn := fun q : ℝ × ℝ ↦ fderiv ℝ U_fn q (1, 0)
  let Uxx_fn := fun q : ℝ × ℝ ↦ fderiv ℝ Ux_fn q (1, 0)
  obtain ⟨hU_c, hUt_c, hUx_c, hUxx_c, hreg⟩ :=
    robinHeatSolution_viscousVelocity_reg (k := k) (j := j) hu₀ hub hε
  let φt := fun q : ℝ × ℝ ↦ deriv (fun r ↦ φ (q.1, r)) q.2
  let φx := fun q : ℝ × ℝ ↦ deriv (fun z ↦ φ (z, q.2)) q.1
  let φxx := fun q : ℝ × ℝ ↦ deriv (fun y ↦ deriv (fun z ↦ φ (z, q.2)) y) q.1
  have hφ_c1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.1.fderiv_right (m := 1) (by norm_num)
  have hφt_d : ∀ q : ℝ × ℝ, HasDerivAt (fun r ↦ φ (q.1, r)) (φt q) q.2 ∧
      φt q = (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), 1)) (fderiv ℝ φ q) := fun q ↦ by
    have hc := (hφ.1.contDiffAt.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt
      (f := fun r ↦ (q.1, r)) q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))
    have hc' : HasDerivAt (fun r ↦ φ (q.1, r)) (fderiv ℝ φ q (0, 1)) q.2 := by
      simpa [Function.comp_def] using hc
    exact ⟨hc'.differentiableAt.hasDerivAt, hc'.deriv⟩
  have hφx_d : ∀ q : ℝ × ℝ, HasDerivAt (fun z ↦ φ (z, q.2)) (φx q) q.1 ∧
      φx q = (ContinuousLinearMap.apply ℝ ℝ (1, (0 : ℝ))) (fderiv ℝ φ q) := fun q ↦ by
    have hc := (hφ.1.contDiffAt.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt
      (f := fun z ↦ (z, q.2)) q.1 ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))
    have hc' : HasDerivAt (fun z ↦ φ (z, q.2)) (fderiv ℝ φ q (1, 0)) q.1 := by
      simpa [Function.comp_def] using hc
    exact ⟨hc'.differentiableAt.hasDerivAt, hc'.deriv⟩
  have hφt_c1 : ContDiff ℝ 1 φt := by
    rw [show φt = fun q ↦ (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), 1)) (fderiv ℝ φ q) from
      funext fun q ↦ (hφt_d q).2]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), 1)).contDiff.comp hφ_c1
  have hφx_c1 : ContDiff ℝ 1 φx := by
    rw [show φx = fun q ↦ (ContinuousLinearMap.apply ℝ ℝ (1, (0 : ℝ))) (fderiv ℝ φ q) from
      funext fun q ↦ (hφx_d q).2]
    exact (ContinuousLinearMap.apply ℝ ℝ (1, (0 : ℝ))).contDiff.comp hφ_c1
  have hφxx_d : ∀ q : ℝ × ℝ, HasDerivAt (fun z ↦ φx (z, q.2)) (φxx q) q.1 ∧
      φxx q = (ContinuousLinearMap.apply ℝ ℝ (1, (0 : ℝ))) (fderiv ℝ φx q) := fun q ↦ by
    have hc := (hφx_c1.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      (f := fun z ↦ (z, q.2)) q.1 ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))
    have hc' : HasDerivAt (fun z ↦ φx (z, q.2)) (fderiv ℝ φx q (1, 0)) q.1 := by
      simpa [Function.comp_def] using hc
    exact ⟨hc'.differentiableAt.hasDerivAt, hc'.deriv⟩
  have hφxx_cont : Continuous φxx := by
    rw [show φxx = fun q ↦ (ContinuousLinearMap.apply ℝ ℝ (1, (0 : ℝ))) (fderiv ℝ φx q) from
      funext fun q ↦ (hφxx_d q).2]
    exact (ContinuousLinearMap.apply ℝ ℝ (1, (0 : ℝ))).continuous.comp
      (hφx_c1.continuous_fderiv one_ne_zero)
  have hzero : ∀ q ∉ Ioo a b ×ˢ Ioo t₁ t₂,
      φ q = 0 ∧ φt q = 0 ∧ φx q = 0 ∧ φxx q = 0 := fun q hnotR ↦ by
    have hnot : q ∉ tsupport φ := fun h ↦ hnotR (hbox h)
    have h0_nhds : φ =ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hf0 : fderiv ℝ φ q = 0 :=
      ((hasFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq h0_nhds).fderiv
    have hφx_nhds : φx =ᶠ[𝓝 q] 0 := (eventually_eventually_nhds.mpr h0_nhds).mono fun y hy ↦ by
      rw [(hφx_d y).2, ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hy).fderiv]; simp
    have hfx0 : fderiv ℝ φx q = 0 :=
      ((hasFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq hφx_nhds).fderiv
    exact ⟨image_eq_zero_of_notMem_tsupport hnot,
      by rw [(hφt_d q).2, hf0]; simp, by rw [(hφx_d q).2, hf0]; simp,
      by rw [(hφxx_d q).2, hfx0]; simp⟩
  let B := Ioc a b ×ˢ Ioc t₁ t₂
  let Kbox := Icc a b ×ˢ Icc t₁ t₂
  have hB_sub : B ⊆ quarterPlane := fun q ⟨hq1, hq2⟩ ↦ ⟨lt_trans ha hq1.1, lt_trans ht₁ hq2.1⟩
  have hK_sub : Kbox ⊆ quarterPlane :=
    fun q ⟨hq1, hq2⟩ ↦ ⟨lt_of_lt_of_le ha hq1.1, lt_of_lt_of_le ht₁ hq2.1⟩
  have hint_K : ∀ {f g : ℝ × ℝ → ℝ}, ContinuousOn f Kbox → ContinuousOn g Kbox →
      IntegrableOn (fun q ↦ f q * g q) B volume := fun hf hg ↦
    ((hf.mul hg).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hU_K : ContinuousOn (fun q : ℝ × ℝ ↦ uε q.1 q.2) Kbox := hU_c.mono hK_sub
  have hUt_K : ContinuousOn Ut_fn Kbox := hUt_c.mono hK_sub
  have hUx_K : ContinuousOn Ux_fn Kbox := hUx_c.mono hK_sub
  have hUxx_K : ContinuousOn Uxx_fn Kbox := hUxx_c.mono hK_sub
  have hφ_K := hφ.1.continuous.continuousOn (s := Kbox)
  have hφt_K := hφt_c1.continuous.continuousOn (s := Kbox)
  have hφx_K := hφx_c1.continuous.continuousOn (s := Kbox)
  have hφxx_K := hφxx_cont.continuousOn (s := Kbox)
  have hF_K : ContinuousOn (fun q : ℝ × ℝ ↦ uε q.1 q.2 ^ 2 / 2 - s * k * uε q.1 q.2) Kbox :=
    ((hU_K.pow 2).div_const 2).sub
      ((continuous_const : Continuous (fun _ : ℝ × ℝ ↦ s * k)).continuousOn.mul hU_K)
  have hG_K : ContinuousOn (fun q : ℝ × ℝ ↦ (uε q.1 q.2 - s * k) * Ux_fn q) Kbox :=
    (hU_K.sub (continuous_const : Continuous (fun _ : ℝ × ℝ ↦ s * k)).continuousOn).mul hUx_K
  have hI_t := hint_K hU_K hφt_K; have hI_Ut := hint_K hUt_K hφ_K
  have hI_x := hint_K hF_K hφx_K; have hI_Ux := hint_K hG_K hφ_K
  have hI_xx := hint_K hU_K hφxx_K; have hI_mid := hint_K hUx_K hφx_K
  have hI_Uxx := hint_K hUxx_K hφ_K
  have hibp_t := box_integral_eq_zero_of_hasDerivAt_t ht₁₂.le (H := fun q ↦ uε q.1 q.2 * φ q)
    (D := fun q ↦ Ut_fn q * φ q + uε q.1 q.2 * φt q) ((hUt_K.mul hφ_K).add (hU_K.mul hφt_K))
    (fun x hx t ht ↦ (hreg x t (hK_sub ⟨Ioc_subset_Icc_self hx, ht⟩)).1.mul (hφt_d (x, t)).1)
    (fun x _ ↦ ⟨by rw [(hzero (x, t₁) (fun h ↦ lt_irrefl t₁ h.2.1)).1, mul_zero],
      by rw [(hzero (x, t₂) (fun h ↦ lt_irrefl t₂ h.2.2)).1, mul_zero]⟩)
  have hibp_x := box_integral_eq_zero_of_hasDerivAt_x hab.le
    (H := fun q ↦ (uε q.1 q.2 ^ 2 / 2 - s * k * uε q.1 q.2) * φ q)
    (D := fun q ↦ (uε q.1 q.2 - s * k) * Ux_fn q * φ q +
      (uε q.1 q.2 ^ 2 / 2 - s * k * uε q.1 q.2) * φx q) ((hG_K.mul hφ_K).add (hF_K.mul hφx_K))
    (fun t ht x hx ↦ ((((hreg x t (hK_sub ⟨hx, Ioc_subset_Icc_self ht⟩)).2.1.pow 2).div_const
      2).sub ((hreg x t (hK_sub ⟨hx, Ioc_subset_Icc_self ht⟩)).2.1.const_mul (s * k))).congr_deriv
      (by ring) |>.mul (hφx_d (x, t)).1)
    (fun t _ ↦ ⟨by rw [(hzero (a, t) (fun h ↦ lt_irrefl a h.1.1)).1, mul_zero],
      by rw [(hzero (b, t) (fun h ↦ lt_irrefl b h.1.2)).1, mul_zero]⟩)
  have hibp_xx1 := box_integral_eq_zero_of_hasDerivAt_x hab.le (H := fun q ↦ uε q.1 q.2 * φx q)
    (D := fun q ↦ Ux_fn q * φx q + uε q.1 q.2 * φxx q) ((hUx_K.mul hφx_K).add (hU_K.mul hφxx_K))
    (fun t ht x hx ↦ (hreg x t (hK_sub ⟨hx, Ioc_subset_Icc_self ht⟩)).2.1.mul (hφxx_d (x, t)).1)
    (fun t _ ↦ ⟨by rw [(hzero (a, t) (fun h ↦ lt_irrefl a h.1.1)).2.2.1, mul_zero],
      by rw [(hzero (b, t) (fun h ↦ lt_irrefl b h.1.2)).2.2.1, mul_zero]⟩)
  have hibp_xx2 := box_integral_eq_zero_of_hasDerivAt_x hab.le (H := fun q ↦ Ux_fn q * φ q)
    (D := fun q ↦ Uxx_fn q * φ q + Ux_fn q * φx q) ((hUxx_K.mul hφ_K).add (hUx_K.mul hφx_K))
    (fun t ht x hx ↦ (hreg x t (hK_sub ⟨hx, Ioc_subset_Icc_self ht⟩)).2.2.1.mul (hφx_d (x, t)).1)
    (fun t _ ↦ ⟨by rw [(hzero (a, t) (fun h ↦ lt_irrefl a h.1.1)).1, mul_zero],
      by rw [(hzero (b, t) (fun h ↦ lt_irrefl b h.1.2)).1, mul_zero]⟩)
  have hpde_int : (∫ q in B, (Ut_fn q * φ q + (uε q.1 q.2 - s * k) * Ux_fn q * φ q)) =
      ε * ∫ q in B, Uxx_fn q * φ q := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun q hq ↦ ?_
    have hp := (hreg q.1 q.2 (hB_sub hq)).2.2.2
    dsimp only [s] at *; linear_combination hp * φ q
  rw [integral_add hI_Ut hI_t] at hibp_t; rw [integral_add hI_Ux hI_x] at hibp_x
  rw [integral_add hI_mid hI_xx] at hibp_xx1; rw [integral_add hI_Uxx hI_mid] at hibp_xx2
  rw [integral_add hI_Ut hI_Ux] at hpde_int
  have h_out : ∀ q ∈ quarterPlane \ B, q ∉ Ioo a b ×ˢ Ioo t₁ t₂ := fun q ⟨_, hnotB⟩ h ↦
    hnotB ⟨Ioo_subset_Ioc_self h.1, Ioo_subset_Ioc_self h.2⟩
  have hL_eq : (∫ p in quarterPlane, (uε p.1 p.2 * φt p +
        (uε p.1 p.2 ^ 2 / 2 - s * k * uε p.1 p.2) * φx p)) =
      ∫ q in B, (uε q.1 q.2 * φt q + (uε q.1 q.2 ^ 2 / 2 - s * k * uε q.1 q.2) * φx q) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_quarterPlane hB_sub
      fun q hq ↦ by obtain ⟨_, h0t, h0x, _⟩ := hzero q (h_out q hq); simp [h0t, h0x]
  have hR_eq : (∫ p in quarterPlane, uε p.1 p.2 * φxx p) = ∫ q in B, uε q.1 q.2 * φxx q :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_quarterPlane hB_sub
      fun q hq ↦ by rw [(hzero q (h_out q hq)).2.2.2, mul_zero]
  have hxx_eq : (∫ q in B, uε q.1 q.2 * φxx q) = ∫ q in B, Uxx_fn q * φ q := by linarith
  change -(∫ p in quarterPlane, (uε p.1 p.2 * φt p +
      (uε p.1 p.2 ^ 2 / 2 - s * k * uε p.1 p.2) * φx p)) =
    ε * ∫ p in quarterPlane, uε p.1 p.2 * φxx p
  rw [hL_eq, hR_eq, integral_add hI_t hI_x, hxx_eq]
  linarith

/-- Packaged existence, regularity, bounds, initial/boundary traces, and vanishing-viscosity
convergence (potential, a.e. velocity/stress, and distributional limits) for `robinHeatSolution`.
-/
theorem robinHeatSolution_existence_and_vanishing_viscosity
    {k c M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) :
    (∀ ε > 0,
      let wε := robinHeatSolution k j u₀ u_b ε
      let uε := viscousLevelSetVelocity ε k j wε
      let σε := viscousLevelSetStress ε k c j wε
      (∀ x ≥ 0, ∀ t ≥ 0, 0 < wε x t) ∧
      (∀ x ≥ 0, wε x 0 = initialHeatExtension k j u₀ ε x) ∧
      (∀ t > 0,
        HasDerivWithinAt (fun z ↦ wε z t)
          (-(shiftedBurgersVel k j (u_b t) / (2 * ε)) * wε 0 t) (Ici 0) 0 ∧
        2 * ε * derivWithin (fun z ↦ wε z t) (Ici 0) 0 +
          (u_b t - (-1 : ℝ) ^ (j + 1) * k) * wε 0 t = 0) ∧
      IsParabolicElastodynamicsSolution ε k quarterPlane uε σε ∧
      (∀ x t, riemannInvariantJ k j (uε x t) (σε x t) = c) ∧
      (∀ t₀ > 0,
        Tendsto (fun p : ℝ × ℝ ↦ uε p.1 p.2) (𝓝[quarterPlane] (0, t₀)) (𝓝 (u_b t₀)) ∧
        Tendsto (fun p : ℝ × ℝ ↦ σε p.1 p.2) (𝓝[quarterPlane] (0, t₀))
          (𝓝 (levelSetStress k c j (u_b t₀))))) ∧
    (∀ ε > 0, ∀ x₀ > 0, ContinuousAt u₀ x₀ →
      Tendsto
        (fun p : ℝ × ℝ ↦
          viscousLevelSetVelocity ε k j (robinHeatSolution k j u₀ u_b ε) p.1 p.2)
        (𝓝[quarterPlane] (x₀, 0)) (𝓝 (u₀ x₀)) ∧
      Tendsto
        (fun p : ℝ × ℝ ↦
          viscousLevelSetStress ε k c j (robinHeatSolution k j u₀ u_b ε) p.1 p.2)
        (𝓝[quarterPlane] (x₀, 0)) (𝓝 (levelSetStress k c j (u₀ x₀)))) ∧
    (∀ T > 0, ∃ M_u ≥ 0, ∀ ε > 0, ∀ x > 0, ∀ t ∈ Ioc 0 T,
      |viscousLevelSetVelocity ε k j (robinHeatSolution k j u₀ u_b ε) x t| ≤ M_u ∧
      |viscousLevelSetStress ε k c j (robinHeatSolution k j u₀ u_b ε) x t| ≤ |k| * M_u + |c|) ∧
    ((∀ R > 0, ∀ t₀ > 0, ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ x ∈ Icc 0 R,
        |-2 * ε * Real.log (robinHeatSolution k j u₀ u_b ε x t₀) -
          variationalPotential k j u₀ u_b x t₀| ≤ δ) ∧
      (∀ x ≥ 0, ∀ t₀ > 0,
        Tendsto (fun ε ↦ -2 * ε * Real.log (robinHeatSolution k j u₀ u_b ε x t₀))
          (𝓝[>] 0) (𝓝 (variationalPotential k j u₀ u_b x t₀)))) ∧
    (∀ᵐ p : ℝ × ℝ ∂volume, p ∈ quarterPlane →
      Tendsto (fun ε ↦ viscousLevelSetVelocity ε k j (robinHeatSolution k j u₀ u_b ε) p.1 p.2)
        (𝓝[>] 0) (𝓝 (variationalVelocity k j u₀ u_b p.1 p.2)) ∧
      Tendsto (fun ε ↦ viscousLevelSetStress ε k c j (robinHeatSolution k j u₀ u_b ε) p.1 p.2)
        (𝓝[>] 0) (𝓝 (variationalStress k c j u₀ u_b p.1 p.2))) ∧
    (∀ (εSeq : ℕ → ℝ), (∀ n, 0 < εSeq n) → Tendsto εSeq atTop (𝓝 0) →
      ∀ (φ : ℝ × ℝ → ℝ), Continuous φ → HasCompactSupport φ →
        (∀ n,
          IntegrableOn
            (fun p : ℝ × ℝ ↦
              viscousLevelSetVelocity (εSeq n) k j
                (robinHeatSolution k j u₀ u_b (εSeq n)) p.1 p.2 * φ p) quarterPlane volume ∧
          IntegrableOn
            (fun p : ℝ × ℝ ↦
              viscousLevelSetStress (εSeq n) k c j
                (robinHeatSolution k j u₀ u_b (εSeq n)) p.1 p.2 * φ p) quarterPlane volume) ∧
        IntegrableOn
          (fun p : ℝ × ℝ ↦ variationalVelocity k j u₀ u_b p.1 p.2 * φ p) quarterPlane volume ∧
        IntegrableOn
          (fun p : ℝ × ℝ ↦ variationalStress k c j u₀ u_b p.1 p.2 * φ p) quarterPlane volume ∧
        Tendsto
          (fun n ↦ ∫ p in quarterPlane,
            viscousLevelSetVelocity (εSeq n) k j
              (robinHeatSolution k j u₀ u_b (εSeq n)) p.1 p.2 * φ p)
          atTop (𝓝 (∫ p in quarterPlane, variationalVelocity k j u₀ u_b p.1 p.2 * φ p)) ∧
        Tendsto
          (fun n ↦ ∫ p in quarterPlane,
            viscousLevelSetStress (εSeq n) k c j
              (robinHeatSolution k j u₀ u_b (εSeq n)) p.1 p.2 * φ p)
          atTop (𝓝 (∫ p in quarterPlane, variationalStress k c j u₀ u_b p.1 p.2 * φ p))) :=
  ⟨fun _ hε ↦ robinHeatSolution_parabolic_and_robinBC hu₀ hub hε,
    fun _ hε _ hx₀ hcont ↦ robinHeatSolution_viscous_initial_trace hu₀ hub hε hx₀ hcont,
    fun _ hT ↦ robinHeatSolution_viscousVelocity_strip_bound hu₀ hub hT,
    tendsto_hopfCole_potential_robinHeatSolution hu₀ hub,
    robinHeatSolution_ae_tendsto_variational hu₀ hub,
    fun _ hε_pos hε_lim _ hφ_cont hφ_comp ↦
      robinHeatSolution_tendsto_distributions hu₀ hub hε_pos hε_lim hφ_cont hφ_comp⟩

end Papers.arxiv_2408_08748
