module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetan Barbet, James MacLaurin, Moshe
   Silverstein, "Large Deviations of Piecewise-Deterministic-Markov-Processes with Application
   to Stochastic Calcium Waves", arXiv:2406.12493v1, https://arxiv.org/abs/2406.12493. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SkorokhodSpace.SeparableMetric
public import Mathlib.Analysis.ODE.Gronwall
public import Papers.arxiv_2406_12493.Defs

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Topology and Gronwall Stability on Trajectory Space $\Upsilon$

Formalization of Section 1.1 of Barbet, MacLaurin, and
Silverstein (`arXiv:2406.12493v1`):

1. **Joint continuity of drift and reaction intensities**:
   - `continuous_drift_prod` and `continuous_rate_prod` deduce joint continuity of $A(u, x)$ and
     $\lambda_\alpha(x, u)$ from their uniform Lipschitz conditions.
2. **Concentration stability (`pdmpTrajectory_conc_pointwise_bound`,
   `pdmpTrajectory_conc_sup_bound`)**:
   - Pointwise and uniform-on-$[0, T]$ bounds $\|x_1(s) - x_2(s)\| \le C_\xi \delta$ under
     sup-norm flux proximity $|z_{1,\alpha}(s) - z_{2,\alpha}(s)| \le \delta$, where
     $C_\xi = \sum_\alpha \|\xi_\alpha\|$.
3. **Slow ODE Gronwall stability and uniqueness (`pdmpTrajectory_slow_gronwall_bound`,
   `pdmpTrajectory_injective_flux`)**:
   - Right-differentiability of $s \mapsto u_j(s)$ along $[0, \infty)$
     (`pdmpTrajectory_hasDerivWithinAt_slow_coord`), exponential Gronwall stability
     $\|u_1(s) - u_2(s)\| \le \mathrm{gronwallBound}(0, C, C C_\xi \delta, s)$, and injectivity of
     the flux projection $\omega \mapsto \omega.\mathrm{flux}$ on $\Upsilon$.
4. **Closedness under uniform-on-compacts limits (`isClosed_pdmpTrajectory_uniform`,
   `isClosed_range_pdmpTrajectory_embed`)**:
   - Any uniform-on-$[0, T]$ limit $(z, x, u)$ of trajectories $\omega_n \in \Upsilon$ satisfies
     both the stoichiometric balance and the integral ODE, and the embedded image of $\Upsilon$ is
     closed.
5. **Second-countability and separability (`instSecondCountableTopologyPdmpTrajectory`,
   `separableSpace_pdmpTrajectory`)**:
   - $\Upsilon$ inherits second-countability and separability from the Skorokhod and
     compact-convergence product space via `PdmpTrajectory.isInducing_embed`.

## Main declarations

- `stoichNormConst`, `continuous_drift_prod`, `continuous_rate_prod`
- `pdmpTrajectory_conc_pointwise_bound`, `pdmpTrajectory_conc_sup_bound`
- `pdmpTrajectory_hasDerivWithinAt_slow_coord`, `pdmpTrajectory_slow_gronwall_bound`
- `pdmpTrajectory_conc_eq_of_flux_eq`, `pdmpTrajectory_slow_eq_of_flux_eq`,
  `pdmpTrajectory_injective_flux`, `isClosed_pdmpTrajectory_uniform`,
  `isClosed_range_pdmpTrajectory_embed`, `instSecondCountableTopologyPdmpTrajectory`,
  `separableSpace_pdmpTrajectory`

## Source correspondence

- `Large-Deviations-Calcium-Channels-Final--3.tex`
  (`arXiv:2406.12493v1`), Section 1.1.

## Formalization notes

- In Section 1.1, the paper asserts that small Skorokhod
  $J_1$ distance $d^\circ_t(z_\alpha, \tilde{z}_\alpha) \le \delta$ implies small unshifted
  supremum-norm distance $\sup_{s \le t} \|x(s) - \tilde{x}(s)\| \le c_t \delta$, which fails for
  discontinuous step trajectories; `pdmpTrajectory_conc_sup_bound` and
  `pdmpTrajectory_slow_gronwall_bound` establish the bound under the unshifted supremum-norm
  hypothesis $\sup_{\alpha, s \le t} |z_\alpha(s) - \tilde{z}_\alpha(s)| \le \delta$ (see
  `Papers/arxiv_2406_12493/README.md`, `## Formalization Notes`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal BigOperators Interval

namespace Papers.arxiv_2406_12493

section TrajectoryTopology

variable {M d m : ℕ} (sys : PdmpSystem M d m)

/-- Stoichiometric norm constant $C_\xi = \sum_{\alpha \in \mathscr{R}} \|\xi_\alpha\| \ge 0$. -/
@[expose]
def stoichNormConst : ℝ :=
  ∑ α : Fin M, ‖sys.stoich α‖

/-- Definitional expansion of `stoichNormConst`. -/
theorem stoichNormConst_def : stoichNormConst sys = ∑ α : Fin M, ‖sys.stoich α‖ := rfl

theorem stoichNormConst_nonneg : 0 ≤ stoichNormConst sys :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Joint continuity of the drift $A(u, x)$ on $\mathbb{R}^m \times \mathbb{R}^d$. -/
theorem continuous_drift_prod :
    Continuous fun p : (Fin m → ℝ) × (Fin d → ℝ) ↦ sys.drift p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hden : (0 : ℝ) < 2 * (sys.lipschitzConst + 1) := by linarith [sys.lipschitzConst_nonneg]
  refine ⟨ε / (2 * (sys.lipschitzConst + 1)), div_pos hε hden, fun q hq ↦ ?_⟩
  rw [dist_eq_norm]
  have hlip := sys.drift_lipschitz q.1 q.2 p.1 p.2
  have h1 : ‖q.1 - p.1‖ < ε / (2 * (sys.lipschitzConst + 1)) := (le_max_left _ _).trans_lt hq
  have h2 : ‖q.2 - p.2‖ < ε / (2 * (sys.lipschitzConst + 1)) := (le_max_right _ _).trans_lt hq
  have hsum : ‖q.1 - p.1‖ + ‖q.2 - p.2‖ < ε / (sys.lipschitzConst + 1) := by
    have heq : ε / (2 * (sys.lipschitzConst + 1)) + ε / (2 * (sys.lipschitzConst + 1)) =
        ε / (sys.lipschitzConst + 1) := by
      have hC1 : sys.lipschitzConst + 1 ≠ 0 := by linarith [sys.lipschitzConst_nonneg]
      field_simp [hden.ne', hC1]
      ring
    linarith
  have hC : sys.lipschitzConst < sys.lipschitzConst + 1 := by linarith
  have hnn : 0 ≤ ‖q.1 - p.1‖ + ‖q.2 - p.2‖ := by positivity
  calc ‖sys.drift q.1 q.2 - sys.drift p.1 p.2‖
      ≤ sys.lipschitzConst * (‖q.1 - p.1‖ + ‖q.2 - p.2‖) := hlip
    _ ≤ (sys.lipschitzConst + 1) * (‖q.1 - p.1‖ + ‖q.2 - p.2‖) :=
        mul_le_mul_of_nonneg_right hC.le hnn
    _ < (sys.lipschitzConst + 1) * (ε / (sys.lipschitzConst + 1)) :=
        mul_lt_mul_of_pos_left hsum (by linarith [sys.lipschitzConst_nonneg])
    _ = ε := mul_div_cancel₀ _ (by linarith [sys.lipschitzConst_nonneg])

/-- Joint continuity of the reaction rate $\lambda_\alpha(x, u)$ on
$\mathbb{R}^d \times \mathbb{R}^m$. -/
theorem continuous_rate_prod (α : Fin M) :
    Continuous fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ sys.rate α p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hden : (0 : ℝ) < 2 * (sys.lipschitzConst + 1) := by linarith [sys.lipschitzConst_nonneg]
  refine ⟨ε / (2 * (sys.lipschitzConst + 1)), div_pos hε hden, fun q hq ↦ ?_⟩
  rw [Real.dist_eq]
  have hlip := sys.rate_lipschitz α q.1 q.2 p.1 p.2
  have h1 : ‖q.1 - p.1‖ < ε / (2 * (sys.lipschitzConst + 1)) := (le_max_left _ _).trans_lt hq
  have h2 : ‖q.2 - p.2‖ < ε / (2 * (sys.lipschitzConst + 1)) := (le_max_right _ _).trans_lt hq
  have hsum : ‖q.2 - p.2‖ + ‖q.1 - p.1‖ < ε / (sys.lipschitzConst + 1) := by
    have heq : ε / (2 * (sys.lipschitzConst + 1)) + ε / (2 * (sys.lipschitzConst + 1)) =
        ε / (sys.lipschitzConst + 1) := by
      have hC1 : sys.lipschitzConst + 1 ≠ 0 := by linarith [sys.lipschitzConst_nonneg]
      field_simp [hden.ne', hC1]
      ring
    linarith
  have hC : sys.lipschitzConst < sys.lipschitzConst + 1 := by linarith
  have hnn : 0 ≤ ‖q.2 - p.2‖ + ‖q.1 - p.1‖ := by positivity
  calc |sys.rate α q.1 q.2 - sys.rate α p.1 p.2|
      ≤ sys.lipschitzConst * (‖q.2 - p.2‖ + ‖q.1 - p.1‖) := hlip
    _ ≤ (sys.lipschitzConst + 1) * (‖q.2 - p.2‖ + ‖q.1 - p.1‖) :=
        mul_le_mul_of_nonneg_right hC.le hnn
    _ < (sys.lipschitzConst + 1) * (ε / (sys.lipschitzConst + 1)) :=
        mul_lt_mul_of_pos_left hsum (by linarith [sys.lipschitzConst_nonneg])
    _ = ε := mul_div_cancel₀ _ (by linarith [sys.lipschitzConst_nonneg])

/-- Interval integrability of a coordinate of `sys.drift` along a càdlàg concentration path and
continuous slow path. -/
lemma intervalIntegrable_drift_comp
    (x : ProbabilityTheory.SkorokhodSpace (Fin d → ℝ)) (u : C(ℝ≥0, Fin m → ℝ))
    (j : Fin m) (a b : ℝ) :
    IntervalIntegrable
      (fun r : ℝ ↦ sys.drift (u (Real.toNNReal r)) (x (Real.toNNReal r)) j)
      volume a b := by
  have hmeas : StronglyMeasurable
      (fun r : ℝ ↦ sys.drift (u (Real.toNNReal r)) (x (Real.toNNReal r)) j) := by
    have hconc_m : StronglyMeasurable x :=
      ProbabilityTheory.stronglyMeasurable_of_isRightContinuous x.isRightContinuous
    have hslow_m : StronglyMeasurable u := u.continuous.stronglyMeasurable
    exact (continuous_apply j).comp_stronglyMeasurable
      ((continuous_drift_prod sys).comp_stronglyMeasurable
        ((hslow_m.comp_measurable continuous_real_toNNReal.measurable).prodMk
          (hconc_m.comp_measurable continuous_real_toNNReal.measurable)))
  let T : ℝ≥0 := Real.toNNReal (max |a| |b|)
  obtain ⟨M₀, hM₀⟩ :=
    (ProbabilityTheory.isBounded_image_Iic_of_isCadlag x.isCadlag T).exists_norm_le
  have hIic : Set.Iic T = Set.Icc (0 : ℝ≥0) T := by ext y; simp
  obtain ⟨M₁, hM₁⟩ := (hIic ▸ isCompact_Icc).bddAbove_image
    (continuous_norm.comp u.continuous).continuousOn
  refine (intervalIntegrable_const
      (c := sys.growthBound * (1 + max M₁ 0 + max M₀ 0))).mono_fun'
    hmeas.aestronglyMeasurable ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  refine Eventually.of_forall fun r hr ↦ ?_
  have hr_abs : |r| ≤ max |a| |b| := by
    rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hr) with ⟨har, hrb⟩ | ⟨hbr, hra⟩
    · exact abs_le.mpr
        ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
         by linarith [le_abs_self b, le_max_right |a| |b|]⟩
    · exact abs_le.mpr
        ⟨by linarith [neg_abs_le b, le_max_right |a| |b|],
         by linarith [le_abs_self a, le_max_left |a| |b|]⟩
  have hr_le : Real.toNNReal r ≤ T := by
    dsimp only [T]
    exact (Real.toNNReal_le_toNNReal_iff (by positivity)).mpr ((le_abs_self r).trans hr_abs)
  have hc_norm : ‖x (Real.toNNReal r)‖ ≤ max M₀ 0 :=
    (hM₀ _ ⟨Real.toNNReal r, hr_le, rfl⟩).trans (le_max_left _ _)
  have hs_norm : ‖u (Real.toNNReal r)‖ ≤ max M₁ 0 :=
    (hM₁ ⟨Real.toNNReal r, hr_le, rfl⟩).trans (le_max_left _ _)
  have hcomp := (norm_le_pi_norm
    (sys.drift (u (Real.toNNReal r)) (x (Real.toNNReal r))) j).trans (sys.drift_growth _ _)
  calc ‖sys.drift (u (Real.toNNReal r)) (x (Real.toNNReal r)) j‖
      ≤ sys.growthBound * (1 + ‖u (Real.toNNReal r)‖ + ‖x (Real.toNNReal r)‖) := hcomp
    _ ≤ sys.growthBound * (1 + max M₁ 0 + max M₀ 0) :=
        mul_le_mul_of_nonneg_left (by linarith) sys.growthBound_pos.le

private lemma rightContinuous_drift_of_cadlag
    (x : ProbabilityTheory.SkorokhodSpace (Fin d → ℝ)) (u : C(ℝ≥0, Fin m → ℝ)) (s : ℝ≥0) :
    ContinuousWithinAt
      (fun r : ℝ ↦ sys.drift (u (Real.toNNReal r)) (x (Real.toNNReal r)))
      (Set.Ici (s : ℝ)) (s : ℝ) := by
  have hconc_rc : ContinuousWithinAt (fun r : ℝ ↦ x (Real.toNNReal r))
      (Set.Ici (s : ℝ)) (s : ℝ) := by
    have h1 : ContinuousWithinAt x (Set.Ici (Real.toNNReal (s : ℝ))) (Real.toNNReal (s : ℝ)) := by
      rw [Real.toNNReal_coe]
      exact continuousWithinAt_Ioi_iff_Ici.mp (x.isRightContinuous s)
    have h2 : ContinuousWithinAt Real.toNNReal (Set.Ici (s : ℝ)) (s : ℝ) :=
      continuous_real_toNNReal.continuousWithinAt
    have hmaps : Set.MapsTo Real.toNNReal (Set.Ici (s : ℝ)) (Set.Ici (Real.toNNReal (s : ℝ))) := by
      intro r hr
      rw [Real.toNNReal_coe, Set.mem_Ici, ← NNReal.coe_le_coe,
        Real.coe_toNNReal r ((NNReal.coe_nonneg s).trans hr)]
      exact hr
    exact h1.comp h2 hmaps
  have hslow_rc : ContinuousWithinAt (fun r : ℝ ↦ u (Real.toNNReal r))
      (Set.Ici (s : ℝ)) (s : ℝ) :=
    (u.continuous.comp continuous_real_toNNReal).continuousWithinAt
  exact (continuous_drift_prod sys).continuousAt.comp_continuousWithinAt (hslow_rc.prodMk hconc_rc)

/-- **Pointwise concentration stability**: if $|z_{1,\alpha}(s) - z_{2,\alpha}(s)| \le \delta$ for
all $\alpha$ and $\delta \ge 0$, then $\|x_1(s) - x_2(s)\| \le C_\xi \delta$. -/
theorem pdmpTrajectory_conc_pointwise_bound (ω₁ ω₂ : PdmpTrajectory sys) {δ : ℝ} (hδ : 0 ≤ δ)
    (s : ℝ≥0) (hflux : ∀ α, |ω₁.flux α s - ω₂.flux α s| ≤ δ) :
    ‖ω₁.conc s - ω₂.conc s‖ ≤ stoichNormConst sys * δ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (stoichNormConst_nonneg sys) hδ)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, ω₁.conc_eq s i, ω₂.conc_eq s i]
  have hdiff : (sys.initConc i + ∑ α : Fin M, ω₁.flux α s * sys.stoich α i) -
      (sys.initConc i + ∑ α : Fin M, ω₂.flux α s * sys.stoich α i) =
      ∑ α : Fin M, (ω₁.flux α s - ω₂.flux α s) * sys.stoich α i := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ by ring
  rw [hdiff]
  calc |∑ α : Fin M, (ω₁.flux α s - ω₂.flux α s) * sys.stoich α i|
      ≤ ∑ α : Fin M, |(ω₁.flux α s - ω₂.flux α s) * sys.stoich α i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ α : Fin M, |ω₁.flux α s - ω₂.flux α s| * |sys.stoich α i| := by
        refine Finset.sum_congr rfl fun α _ ↦ abs_mul _ _
    _ ≤ ∑ α : Fin M, δ * ‖sys.stoich α‖ := by
        refine Finset.sum_le_sum fun α _ ↦ ?_
        have h2 : |sys.stoich α i| ≤ ‖sys.stoich α‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (sys.stoich α) i
        exact mul_le_mul (hflux α) h2 (abs_nonneg _) hδ
    _ = stoichNormConst sys * δ := by
        rw [stoichNormConst, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ ↦ mul_comm _ _

/-- **Sup-norm concentration stability**: for any two trajectories
$\omega_1, \omega_2 \in \Upsilon$, if $|z_{1,\alpha}(s) - z_{2,\alpha}(s)| \le \delta$ for all
$\alpha$ and $s \in [0, T]$ ($\delta \ge 0$), then $\|x_1(s) - x_2(s)\| \le C_\xi \delta$ for all
$s \in [0, T]$. -/
theorem pdmpTrajectory_conc_sup_bound (ω₁ ω₂ : PdmpTrajectory sys) {T δ : ℝ} (hδ : 0 ≤ δ)
    (hflux : ∀ α (s : ℝ≥0), (s : ℝ) ≤ T → |ω₁.flux α s - ω₂.flux α s| ≤ δ)
    {s : ℝ≥0} (hs : (s : ℝ) ≤ T) :
    ‖ω₁.conc s - ω₂.conc s‖ ≤ stoichNormConst sys * δ :=
  pdmpTrajectory_conc_pointwise_bound sys ω₁ ω₂ hδ s fun α ↦ hflux α s hs

/-- Componentwise right-differentiability of the slow trajectory $s \mapsto u_j(s)$ along
$[0, \infty)$: at every $s \ge 0$, $u_j$ has right derivative $A^j(u(s), x(s))$. -/
theorem pdmpTrajectory_hasDerivWithinAt_slow_coord (ω : PdmpTrajectory sys) (s : ℝ≥0) (j : Fin m) :
    HasDerivWithinAt (fun r : ℝ ↦ ω.slow (Real.toNNReal r) j)
      (sys.drift (ω.slow s) (ω.conc s) j) (Set.Ici (s : ℝ)) (s : ℝ) := by
  have hrc : ContinuousWithinAt
      (fun r : ℝ ↦ sys.drift (ω.slow (Real.toNNReal r)) (ω.conc (Real.toNNReal r)) j)
      (Set.Ioi (s : ℝ)) (s : ℝ) :=
    ((continuous_apply j).continuousAt.comp_continuousWithinAt
      (rightContinuous_drift_of_cadlag sys ω.conc ω.slow s)).mono (Ioi_subset_Ici le_rfl)
  have hint : IntervalIntegrable
      (fun r : ℝ ↦ sys.drift (ω.slow (Real.toNNReal r)) (ω.conc (Real.toNNReal r)) j)
      volume 0 (s : ℝ) :=
    intervalIntegrable_drift_comp sys ω.conc ω.slow j 0 (s : ℝ)
  have hmeas : StronglyMeasurableAtFilter
      (fun r : ℝ ↦ sys.drift (ω.slow (Real.toNNReal r)) (ω.conc (Real.toNNReal r)) j)
      (𝓝[>] (s : ℝ)) := by
    have hsm : StronglyMeasurable
        (fun r : ℝ ↦ sys.drift (ω.slow (Real.toNNReal r)) (ω.conc (Real.toNNReal r)) j) :=
      (continuous_apply j).comp_stronglyMeasurable
        ((continuous_drift_prod sys).comp_stronglyMeasurable
          ((ω.slow.continuous.stronglyMeasurable.comp_measurable
            continuous_real_toNNReal.measurable).prodMk
            ((ProbabilityTheory.stronglyMeasurable_of_isRightContinuous
              ω.conc.isRightContinuous).comp_measurable continuous_real_toNNReal.measurable)))
    exact hsm.stronglyMeasurableAtFilter
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Ici (s : ℝ)) hint hmeas hrc
  rw [Real.toNNReal_coe] at hd
  refine (hd.const_add (sys.initSlow j)).congr_of_eventuallyEq_of_mem ?_
    (show (s : ℝ) ∈ Set.Ici (s : ℝ) from le_rfl)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 ≤ r := (NNReal.coe_nonneg s).trans hr
  have heq := ω.slow_eq (Real.toNNReal r) j
  rw [Real.coe_toNNReal r hr0] at heq
  exact heq

private lemma hasDerivWithinAt_pi_of_coord {ι : Type*} [Finite ι]
    {f : ℝ → ι → ℝ} {f' : ι → ℝ} {s : Set ℝ} {x : ℝ}
    (h : ∀ i, HasDerivWithinAt (fun r ↦ f r i) (f' i) s x) :
    HasDerivWithinAt f f' s x := by
  have := Fintype.ofFinite ι
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  have hpi : HasFDerivWithinAt (fun r i ↦ f r i)
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' i)) s x :=
    hasFDerivWithinAt_pi.mpr fun i ↦ (h i).hasFDerivWithinAt
  convert hpi using 1
  ext y
  simp

/-- **Gronwall stability of the slow ODE**: for any two
trajectories $\omega_1, \omega_2 \in \Upsilon$ and $T \ge 0$, if
$|z_{1,\alpha}(s) - z_{2,\alpha}(s)| \le \delta$ for all $\alpha$ and $s \in [0, T]$
($\delta \ge 0$), then for all $s \in [0, T]$,
$\|u_1(s) - u_2(s)\| \le \mathrm{gronwallBound}(0, C, C C_\xi \delta, s)$. -/
theorem pdmpTrajectory_slow_gronwall_bound (ω₁ ω₂ : PdmpTrajectory sys) {T δ : ℝ} (hδ : 0 ≤ δ)
    (hflux : ∀ α (s : ℝ≥0), (s : ℝ) ≤ T → |ω₁.flux α s - ω₂.flux α s| ≤ δ)
    {s : ℝ≥0} (hs : (s : ℝ) ≤ T) :
    ‖ω₁.slow s - ω₂.slow s‖ ≤
      gronwallBound 0 sys.lipschitzConst
        (sys.lipschitzConst * (stoichNormConst sys * δ)) (s : ℝ) := by
  let f : ℝ → Fin m → ℝ := fun r ↦ ω₁.slow (Real.toNNReal r) - ω₂.slow (Real.toNNReal r)
  let f' : ℝ → Fin m → ℝ := fun r ↦
    sys.drift (ω₁.slow (Real.toNNReal r)) (ω₁.conc (Real.toNNReal r)) -
      sys.drift (ω₂.slow (Real.toNNReal r)) (ω₂.conc (Real.toNNReal r))
  have hf_cont : ContinuousOn f (Set.Icc 0 T) :=
    ((ω₁.slow.continuous.comp continuous_real_toNNReal).sub
      (ω₂.slow.continuous.comp continuous_real_toNNReal)).continuousOn
  have hf_deriv : ∀ r ∈ Set.Ico (0 : ℝ) T, HasDerivWithinAt f (f' r) (Set.Ici r) r := by
    intro r hr
    let rn : ℝ≥0 := ⟨r, hr.1⟩
    have hrn_eq : Real.toNNReal r = rn := Real.toNNReal_of_nonneg hr.1
    refine hasDerivWithinAt_pi_of_coord fun j ↦ ?_
    have h1 : HasDerivWithinAt (fun u : ℝ ↦ ω₁.slow (Real.toNNReal u) j)
        (sys.drift (ω₁.slow rn) (ω₁.conc rn) j) (Set.Ici r) r :=
      pdmpTrajectory_hasDerivWithinAt_slow_coord sys ω₁ rn j
    have h2 : HasDerivWithinAt (fun u : ℝ ↦ ω₂.slow (Real.toNNReal u) j)
        (sys.drift (ω₂.slow rn) (ω₂.conc rn) j) (Set.Ici r) r :=
      pdmpTrajectory_hasDerivWithinAt_slow_coord sys ω₂ rn j
    have hsub : HasDerivWithinAt
        (fun u : ℝ ↦ ω₁.slow (Real.toNNReal u) j - ω₂.slow (Real.toNNReal u) j)
        (sys.drift (ω₁.slow rn) (ω₁.conc rn) j - sys.drift (ω₂.slow rn) (ω₂.conc rn) j)
        (Set.Ici r) r := h1.sub h2
    simpa [f, f', rn, hrn_eq] using hsub
  have hf0 : ‖f 0‖ ≤ 0 := by
    have h0 : f 0 = 0 := by
      ext j
      simp only [f, Pi.sub_apply, Pi.zero_apply, Real.toNNReal_zero]
      have h1 := ω₁.slow_eq 0 j
      have h2 := ω₂.slow_eq 0 j
      simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero] at h1 h2
      linarith
    simp [h0]
  have hbound : ∀ r ∈ Set.Ico (0 : ℝ) T,
      ‖f' r‖ ≤ sys.lipschitzConst * ‖f r‖ +
        sys.lipschitzConst * (stoichNormConst sys * δ) := by
    intro r hr
    let rn : ℝ≥0 := ⟨r, hr.1⟩
    have hrn_eq : Real.toNNReal r = rn := Real.toNNReal_of_nonneg hr.1
    have hconc := pdmpTrajectory_conc_sup_bound sys ω₁ ω₂ hδ hflux (s := rn) hr.2.le
    rw [← hrn_eq] at hconc
    calc ‖f' r‖
        ≤ sys.lipschitzConst *
            (‖ω₁.slow (Real.toNNReal r) - ω₂.slow (Real.toNNReal r)‖ +
              ‖ω₁.conc (Real.toNNReal r) - ω₂.conc (Real.toNNReal r)‖) :=
          sys.drift_lipschitz _ _ _ _
      _ ≤ sys.lipschitzConst * (‖f r‖ + stoichNormConst sys * δ) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hconc) sys.lipschitzConst_nonneg
      _ = sys.lipschitzConst * ‖f r‖ + sys.lipschitzConst * (stoichNormConst sys * δ) := by ring
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hf_cont hf_deriv hf0 hbound
    (s : ℝ) ⟨NNReal.coe_nonneg s, hs⟩
  simpa [f, Real.toNNReal_coe] using hgron

/-- **Uniqueness of concentration trajectory from reaction flux**: if $\omega_1.\mathrm{flux} =
\omega_2.\mathrm{flux}$, then $\omega_1.\mathrm{conc} = \omega_2.\mathrm{conc}$. -/
theorem pdmpTrajectory_conc_eq_of_flux_eq {ω₁ ω₂ : PdmpTrajectory sys}
    (hflux : ω₁.flux = ω₂.flux) : ω₁.conc = ω₂.conc := by
  ext s i
  rw [ω₁.conc_eq s i, ω₂.conc_eq s i, hflux]

/-- **Uniqueness of slow ODE trajectory from reaction flux**: if $\omega_1.\mathrm{flux} =
\omega_2.\mathrm{flux}$, then $\omega_1.\mathrm{slow} = \omega_2.\mathrm{slow}$. -/
theorem pdmpTrajectory_slow_eq_of_flux_eq {ω₁ ω₂ : PdmpTrajectory sys}
    (hflux : ω₁.flux = ω₂.flux) : ω₁.slow = ω₂.slow := by
  ext s j
  have hgron := pdmpTrajectory_slow_gronwall_bound sys ω₁ ω₂ (T := (s : ℝ)) (δ := 0) le_rfl
    (fun α r _ ↦ by simp [hflux]) le_rfl
  simp only [mul_zero, gronwallBound_ε0_δ0, norm_le_zero_iff] at hgron
  exact sub_eq_zero.mp (congrFun hgron j)

/-- **Injectivity of the flux projection
$\Upsilon \to \tilde{\mathcal{D}}([0, \infty), \mathbb{R}_+)^M$**:
a trajectory $(z, x, u) \in \Upsilon$ is uniquely determined by $z$. -/
theorem pdmpTrajectory_injective_flux :
    Function.Injective (fun ω : PdmpTrajectory sys ↦ ω.flux) := by
  intro ω₁ ω₂ hflux
  exact PdmpTrajectory.ext hflux
    (pdmpTrajectory_conc_eq_of_flux_eq sys hflux)
    (pdmpTrajectory_slow_eq_of_flux_eq sys hflux)

/-- **Closedness of trajectory constraints under uniform-on-compacts limits**: if a sequence of
trajectories $\omega_n \in \Upsilon$
converges uniformly on every compact interval $[0, T]$ to $(z, x, u)$, then $(z, x, u)$ satisfies
both the stoichiometric balance and the integral ODE. -/
theorem isClosed_pdmpTrajectory_uniform
    {z : Fin M → MonotoneCadlagHalfLine}
    {x : ProbabilityTheory.SkorokhodSpace (Fin d → ℝ)}
    {u : C(ℝ≥0, Fin m → ℝ)}
    {ω : ℕ → PdmpTrajectory sys}
    (hz : ∀ (T : ℝ≥0) (α : Fin M), ∀ ε > 0,
      ∃ N : ℕ, ∀ n ≥ N, ∀ s ≤ T, |(ω n).flux α s - z α s| < ε)
    (hx : ∀ (T : ℝ≥0), ∀ ε > 0,
      ∃ N : ℕ, ∀ n ≥ N, ∀ s ≤ T, ‖(ω n).conc s - x s‖ < ε)
    (hu : ∀ (T : ℝ≥0), ∀ ε > 0,
      ∃ N : ℕ, ∀ n ≥ N, ∀ s ≤ T, ‖(ω n).slow s - u s‖ < ε) :
    (∀ (t : ℝ≥0) (i : Fin d),
      x t i = sys.initConc i + ∑ α : Fin M, z α t * sys.stoich α i) ∧
    (∀ (t : ℝ≥0) (j : Fin m),
      u t j = sys.initSlow j +
        ∫ s in (0 : ℝ)..(t : ℝ),
          sys.drift (u (Real.toNNReal s)) (x (Real.toNNReal s)) j) := by
  have hconc : ∀ (t : ℝ≥0) (i : Fin d),
      x t i = sys.initConc i + ∑ α : Fin M, z α t * sys.stoich α i := by
    intro t i
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    let Cξ : ℝ := stoichNormConst sys + 1
    have hCξ : 0 < Cξ := by linarith [stoichNormConst_nonneg sys]
    let η : ℝ := ε / (2 * Cξ)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨N₁, hN₁⟩ := hx t (ε / 2) (half_pos hε)
    have hfin : ∀ᶠ n in atTop, ∀ α ∈ (Finset.univ : Finset (Fin M)),
        |(ω n).flux α t - z α t| < η := by
      rw [eventually_all_finset]
      intro α _
      rw [eventually_atTop]
      obtain ⟨Nα, hNα⟩ := hz t α η hη
      exact ⟨Nα, fun n hn ↦ hNα n hn t le_rfl⟩
    rw [eventually_atTop] at hfin
    obtain ⟨N₂, hN₂⟩ := hfin
    let n : ℕ := max N₁ N₂
    have hx_n : |x t i - (ω n).conc t i| < ε / 2 := by
      have hnorm : ‖x t - (ω n).conc t‖ < ε / 2 := by
        rw [norm_sub_rev]
        exact hN₁ n (le_max_left _ _) t le_rfl
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (x t - (ω n).conc t) i).trans_lt hnorm
    have hsum_n : |(ω n).conc t i -
        (sys.initConc i + ∑ α : Fin M, z α t * sys.stoich α i)| < ε / 2 := by
      rw [(ω n).conc_eq t i]
      have hdiff : (sys.initConc i + ∑ α : Fin M, (ω n).flux α t * sys.stoich α i) -
          (sys.initConc i + ∑ α : Fin M, z α t * sys.stoich α i) =
          ∑ α : Fin M, ((ω n).flux α t - z α t) * sys.stoich α i := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ ↦ by ring
      rw [hdiff]
      calc |∑ α : Fin M, ((ω n).flux α t - z α t) * sys.stoich α i|
          ≤ ∑ α : Fin M, |((ω n).flux α t - z α t) * sys.stoich α i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ α : Fin M, |(ω n).flux α t - z α t| * |sys.stoich α i| := by
            refine Finset.sum_congr rfl fun α _ ↦ abs_mul _ _
        _ ≤ ∑ α : Fin M, η * ‖sys.stoich α‖ := by
            refine Finset.sum_le_sum fun α _ ↦ ?_
            have h1 := (hN₂ n (le_max_right _ _) α (Finset.mem_univ α)).le
            have h2 : |sys.stoich α i| ≤ ‖sys.stoich α‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (sys.stoich α) i
            exact mul_le_mul h1 h2 (abs_nonneg _) hη.le
        _ = stoichNormConst sys * η := by
            rw [stoichNormConst, Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
        _ < Cξ * η := mul_lt_mul_of_pos_right (by linarith) hη
        _ = ε / 2 := by dsimp only [η]; field_simp [hCξ.ne']
    rw [Real.dist_eq]
    calc |x t i - (sys.initConc i + ∑ α : Fin M, z α t * sys.stoich α i)|
        ≤ |x t i - (ω n).conc t i| +
            |(ω n).conc t i - (sys.initConc i + ∑ α : Fin M, z α t * sys.stoich α i)| :=
          abs_sub_le _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hx_n.le hsum_n.le
      _ = ε := add_halves ε
  refine ⟨hconc, fun t j ↦ ?_⟩
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  have hL : 0 ≤ sys.lipschitzConst := sys.lipschitzConst_nonneg
  let K : ℝ := 1 + 2 * (t : ℝ) * (sys.lipschitzConst + 1)
  have hK : 0 < K := by positivity
  let η : ℝ := ε / K
  have hη : 0 < η := div_pos hε hK
  obtain ⟨N₁, hN₁⟩ := hx t η hη
  obtain ⟨N₂, hN₂⟩ := hu t η hη
  let n : ℕ := max N₁ N₂
  have hu_t : |u t j - (ω n).slow t j| < η := by
    have hnorm : ‖u t - (ω n).slow t‖ < η := by
      rw [norm_sub_rev]
      exact hN₂ n (le_max_right _ _) t le_rfl
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm (u t - (ω n).slow t) j).trans_lt hnorm
  have hint_n := intervalIntegrable_drift_comp sys (ω n).conc (ω n).slow j 0 (t : ℝ)
  have hint_u := intervalIntegrable_drift_comp sys x u j 0 (t : ℝ)
  have hint_diff :
      |(∫ s in (0 : ℝ)..(t : ℝ),
          sys.drift ((ω n).slow (Real.toNNReal s)) ((ω n).conc (Real.toNNReal s)) j) -
        (∫ s in (0 : ℝ)..(t : ℝ),
          sys.drift (u (Real.toNNReal s)) (x (Real.toNNReal s)) j)| ≤
        2 * (t : ℝ) * (sys.lipschitzConst + 1) * η := by
    rw [← intervalIntegral.integral_sub hint_n hint_u]
    have hle : ∀ s ∈ Set.uIoc (0 : ℝ) (t : ℝ),
        ‖sys.drift ((ω n).slow (Real.toNNReal s)) ((ω n).conc (Real.toNNReal s)) j -
          sys.drift (u (Real.toNNReal s)) (x (Real.toNNReal s)) j‖ ≤
          2 * (sys.lipschitzConst + 1) * η := by
      intro s hs
      rw [Set.uIoc_of_le (NNReal.coe_nonneg t)] at hs
      have hs_le : Real.toNNReal s ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
      have h1 : ‖(ω n).slow (Real.toNNReal s) - u (Real.toNNReal s)‖ ≤ η :=
        (hN₂ n (le_max_right _ _) (Real.toNNReal s) hs_le).le
      have h2 : ‖(ω n).conc (Real.toNNReal s) - x (Real.toNNReal s)‖ ≤ η :=
        (hN₁ n (le_max_left _ _) (Real.toNNReal s) hs_le).le
      have hlip := sys.drift_lipschitz ((ω n).slow (Real.toNNReal s))
        ((ω n).conc (Real.toNNReal s)) (u (Real.toNNReal s)) (x (Real.toNNReal s))
      have hcomp := (norm_le_pi_norm
        (sys.drift ((ω n).slow (Real.toNNReal s)) ((ω n).conc (Real.toNNReal s)) -
          sys.drift (u (Real.toNNReal s)) (x (Real.toNNReal s))) j).trans hlip
      have hC : sys.lipschitzConst ≤ sys.lipschitzConst + 1 := by linarith
      calc ‖sys.drift ((ω n).slow (Real.toNNReal s)) ((ω n).conc (Real.toNNReal s)) j -
              sys.drift (u (Real.toNNReal s)) (x (Real.toNNReal s)) j‖
          ≤ sys.lipschitzConst * (‖(ω n).slow (Real.toNNReal s) - u (Real.toNNReal s)‖ +
              ‖(ω n).conc (Real.toNNReal s) - x (Real.toNNReal s)‖) := hcomp
        _ ≤ (sys.lipschitzConst + 1) * (η + η) :=
            mul_le_mul hC (add_le_add h1 h2) (by positivity) (by linarith)
        _ = 2 * (sys.lipschitzConst + 1) * η := by ring
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hle
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)] at hnorm_int
    calc |∫ s in (0 : ℝ)..(t : ℝ),
            (sys.drift ((ω n).slow (Real.toNNReal s)) ((ω n).conc (Real.toNNReal s)) j -
              sys.drift (u (Real.toNNReal s)) (x (Real.toNNReal s)) j)|
        ≤ 2 * (sys.lipschitzConst + 1) * η * (t : ℝ) := hnorm_int
      _ = 2 * (t : ℝ) * (sys.lipschitzConst + 1) * η := by ring
  rw [Real.dist_eq]
  have hslow_n := (ω n).slow_eq t j
  have htail : |(ω n).slow t j - (sys.initSlow j +
      ∫ s in (0 : ℝ)..(t : ℝ), sys.drift (u (Real.toNNReal s)) (x (Real.toNNReal s)) j)| ≤
      2 * (t : ℝ) * (sys.lipschitzConst + 1) * η := by
    rw [hslow_n, add_sub_add_left_eq_sub]
    exact hint_diff
  calc |u t j - (sys.initSlow j +
          ∫ s in (0 : ℝ)..(t : ℝ), sys.drift (u (Real.toNNReal s)) (x (Real.toNNReal s)) j)|
      ≤ |u t j - (ω n).slow t j| +
          |(ω n).slow t j - (sys.initSlow j +
            ∫ s in (0 : ℝ)..(t : ℝ), sys.drift (u (Real.toNNReal s)) (x (Real.toNNReal s)) j)| :=
        abs_sub_le _ _ _
    _ ≤ η + 2 * (t : ℝ) * (sys.lipschitzConst + 1) * η := add_le_add hu_t.le htail
    _ = K * η := by dsimp only [K]; ring
    _ = ε := by dsimp only [η]; field_simp [hK.ne']

/-- Convergence in `ProbabilityTheory.SkorokhodSpace E` implies pointwise convergence at every
continuity point of the limit path. -/
theorem tendsto_apply_of_tendsto_skorokhod {E : Type*} [MetricSpace E]
    {y : ℕ → ProbabilityTheory.SkorokhodSpace E} {y₀ : ProbabilityTheory.SkorokhodSpace E}
    (hy : Tendsto y atTop (𝓝 y₀)) {t : ℝ≥0} (ht : ContinuousAt y₀ t) :
    Tendsto (fun n ↦ y n t) atTop (𝓝 (y₀ t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp ht (ε / 2) (half_pos hε)
  let T : ℝ≥0 := t + 1
  let η : ℝ := min (ε / 2) δ
  have hη : 0 < η := lt_min (half_pos hε) hδ
  have hev : ∀ᶠ n in atTop,
      y n ∈ {z | ∃ γ : ProbabilityTheory.SkorokhodSpace.TimeChange,
        ProbabilityTheory.SkorokhodSpace.skorokhodCostAt y₀ z T γ < η} :=
    hy.eventually ((ProbabilityTheory.SkorokhodSpace.mem_nhds_iff).mpr ⟨T, η, hη, Subset.rfl⟩)
  filter_upwards [hev] with n ⟨γ, hγ⟩
  have htT : t ≤ T := le_add_right le_rfl
  have htd : dist (γ t) t < δ := by
    rw [NNReal.dist_eq]
    exact ((ProbabilityTheory.SkorokhodSpace.abs_coe_sub_le_timeDistortion γ htT).trans_lt
      ((ProbabilityTheory.SkorokhodSpace.timeDistortion_le_skorokhodCostAt y₀ (y n) T γ).trans_lt
        hγ)).trans_le (min_le_right _ _)
  have hsup : dist (y₀ (γ t)) (y n t) < ε / 2 :=
    ((ProbabilityTheory.SkorokhodSpace.dist_le_distSupAt y₀ (y n) γ htT).trans_lt
      ((ProbabilityTheory.SkorokhodSpace.distSupAt_le_skorokhodCostAt y₀ (y n) T γ).trans_lt
        hγ)).trans_le (min_le_left _ _)
  calc dist (y n t) (y₀ t)
      ≤ dist (y n t) (y₀ (γ t)) + dist (y₀ (γ t)) (y₀ t) := dist_triangle _ _ _
    _ = dist (y₀ (γ t)) (y n t) + dist (y₀ (γ t)) (y₀ t) := by rw [dist_comm]
    _ < ε / 2 + ε / 2 := add_lt_add hsup (hball htd)
    _ = ε := add_halves ε

/-- Every càdlàg path $f : \mathbb{R}_{\ge 0} \to E$ into a metric space has at most countably
many points of discontinuity. -/
theorem countable_not_continuousAt_of_isCadlag {E : Type*} [MetricSpace E]
    {f : ℝ≥0 → E} (hf : IsCadlag f) :
    {t : ℝ≥0 | ¬ ContinuousAt f t}.Countable := by
  let S : ℕ → Set ℝ≥0 := fun k ↦
    {t : ℝ≥0 | ∀ δ > 0, ∃ s : ℝ≥0, dist s t < δ ∧ 1 / ((k : ℝ) + 1) ≤ dist (f s) (f t)}
  have hsub : {t : ℝ≥0 | ¬ ContinuousAt f t} ⊆ ⋃ k : ℕ, S k := by
    intro t ht
    simp only [Set.mem_ofPred_eq, Metric.continuousAt_iff] at ht
    push Not at ht
    obtain ⟨ε, hε, hosc⟩ := ht
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine Set.mem_iUnion.mpr ⟨k, fun δ hδ ↦ ?_⟩
    obtain ⟨s, hs_lt, hs_ge⟩ := hosc δ hδ
    exact ⟨s, hs_lt, hk.le.trans hs_ge⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun k ↦ ?_)
  let eps : ℝ := 1 / ((k : ℝ) + 1)
  have heps : 0 < eps := by dsimp only [eps]; positivity
  have hisol : ∀ t ∈ S k, ∃ r > 0, ∀ u ∈ S k, dist u t < r → u = t := by
    intro t _
    have hrc : ContinuousWithinAt f (Set.Ici t) t :=
      continuousWithinAt_Ioi_iff_Ici.mp (hf.isRightContinuous t)
    obtain ⟨r₁, hr₁, hball₁⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp hrc (eps / 3) (by linarith)
    obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT t
    obtain ⟨r₂, hr₂, hball₂⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp hl (eps / 6) (by linarith)
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun u hu hdist ↦ ?_⟩
    by_contra hut
    rcases lt_trichotomy u t with hlt | rfl | hgt
    · have hu_lt_r₂ : dist u t < r₂ := hdist.trans_le (min_le_right _ _)
      have hu_close : dist (f u) l < eps / 6 := hball₂ hlt hu_lt_r₂
      let δu : ℝ := min ((t : ℝ) - (u : ℝ)) (r₂ - dist u t)
      have hδu : 0 < δu := lt_min (sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt))
        (sub_pos.mpr hu_lt_r₂)
      obtain ⟨s, hs_dist, hs_ge⟩ := hu δu hδu
      have hs_lt_t : s < t := by
        rw [← NNReal.coe_lt_coe]
        rw [NNReal.dist_eq, abs_lt] at hs_dist
        have h1 : (s : ℝ) - (u : ℝ) < (t : ℝ) - (u : ℝ) :=
          hs_dist.2.trans_le (min_le_left ((t : ℝ) - (u : ℝ)) (r₂ - dist u t))
        linarith
      have hs_ball : dist s t < r₂ := by
        have hle : δu ≤ r₂ - dist u t := min_le_right _ _
        have htri : dist s t ≤ dist s u + dist u t := dist_triangle _ _ _
        linarith
      have hs_close : dist (f s) l < eps / 6 := hball₂ hs_lt_t hs_ball
      have htri_f : dist (f s) (f u) ≤ dist (f s) l + dist (f u) l := by
        rw [dist_comm (f u) l]
        exact dist_triangle _ _ _
      linarith
    · exact hut rfl
    · have hu_Ici : u ∈ Set.Ici t := hgt.le
      have hu_lt_r₁ : dist u t < r₁ := hdist.trans_le (min_le_left _ _)
      have hu_close : dist (f u) (f t) < eps / 3 := hball₁ hu_Ici hu_lt_r₁
      let δu : ℝ := min ((u : ℝ) - (t : ℝ)) (r₁ - dist u t)
      have hδu : 0 < δu := lt_min (sub_pos.mpr (NNReal.coe_lt_coe.mpr hgt))
        (sub_pos.mpr hu_lt_r₁)
      obtain ⟨s, hs_dist, hs_ge⟩ := hu δu hδu
      have hs_ge_t : t ≤ s := by
        rw [← NNReal.coe_le_coe]
        rw [NNReal.dist_eq, abs_lt] at hs_dist
        have h1 : (s : ℝ) - (u : ℝ) > -((u : ℝ) - (t : ℝ)) := by
          linarith [hs_dist.1, min_le_left ((u : ℝ) - (t : ℝ)) (r₁ - dist u t)]
        linarith
      have hs_ball : dist s t < r₁ := by
        have hle : δu ≤ r₁ - dist u t := min_le_right _ _
        have htri : dist s t ≤ dist s u + dist u t := dist_triangle _ _ _
        linarith
      have hs_close : dist (f s) (f t) < eps / 3 := hball₁ hs_ge_t hs_ball
      have htri : dist (f s) (f u) ≤ dist (f s) (f t) + dist (f u) (f t) := by
        rw [dist_comm (f u) (f t)]
        exact dist_triangle _ _ _
      linarith
  choose r hr_pos hr_isol using hisol
  have hrat : ∀ (t : ℝ≥0) (ht : t ∈ S k), ∃ q : ℚ × ℚ,
      (q.1 : ℝ) < (t : ℝ) ∧ (t : ℝ) < (q.2 : ℝ) ∧ (q.2 : ℝ) - (q.1 : ℝ) < r t ht := by
    intro t ht
    obtain ⟨q₁, hq₁_lt, hq₁_gt⟩ :=
      exists_rat_btwn (sub_lt_self (t : ℝ) (half_pos (hr_pos t ht)))
    obtain ⟨q₂, hq₂_lt, hq₂_gt⟩ :=
      exists_rat_btwn (lt_add_of_pos_right (t : ℝ) (half_pos (hr_pos t ht)))
    exact ⟨(q₁, q₂), hq₁_gt, hq₂_lt, by linarith⟩
  choose q hq₁ hq₂ hq_diff using hrat
  have hinj : Set.InjOn (fun t : {t // t ∈ S k} ↦ q t.1 t.2) Set.univ := by
    rintro ⟨t₁, ht₁⟩ _ ⟨t₂, ht₂⟩ _ heq
    have hq₁_eq : (q t₁ ht₁).1 = (q t₂ ht₂).1 := congrArg Prod.fst heq
    have hq₂_eq : (q t₁ ht₁).2 = (q t₂ ht₂).2 := congrArg Prod.snd heq
    have hdist : dist t₂ t₁ < r t₁ ht₁ := by
      rw [NNReal.dist_eq, abs_lt]
      have h1 := hq₁ t₁ ht₁; have h2 := hq₂ t₁ ht₁
      have h3 := hq₁ t₂ ht₂; have h4 := hq₂ t₂ ht₂
      have h5 := hq_diff t₁ ht₁
      rw [hq₁_eq] at h1; rw [hq₂_eq] at h2
      rw [hq₁_eq, hq₂_eq] at h5
      constructor <;> linarith
    exact Subtype.ext (hr_isol t₁ ht₁ t₂ ht₂ hdist).symm
  rw [← Set.countable_coe_iff]
  exact Function.Injective.countable fun a b heq ↦ hinj trivial trivial heq

/-- **Topological closedness of trajectory space $\Upsilon$**:
the image of `PdmpTrajectory.embed` is closed in the ambient Skorokhod product space
$\tilde{\mathcal{D}}([0, \infty), \mathbb{R}_+)^M \times \mathcal{D}([0, \infty), \mathbb{R}^d)
\times C(\mathbb{R}_{\ge 0}, \mathbb{R}^m)$. -/
theorem isClosed_range_pdmpTrajectory_embed :
    IsClosed (Set.range (PdmpTrajectory.embed (sys := sys))) := by
  refine IsSeqClosed.isClosed fun ω p hω hp ↦ ?_
  choose ω₀ hω₀ using hω
  rcases p with ⟨z, x, u⟩
  have hz_lim : ∀ α : Fin M,
      Tendsto (fun n ↦ ((ω₀ n).flux α).toSkorokhod) atTop (𝓝 (z α).toSkorokhod) := by
    intro α
    have h1 := (continuous_fst.tendsto (z, x, u)).comp hp
    have h2 := (continuous_apply α).continuousAt.tendsto.comp h1
    have h3 := MonotoneCadlagHalfLine.isInducing_toSkorokhod.continuous.continuousAt.tendsto.comp h2
    exact h3.congr fun n ↦ by simp [← hω₀ n, PdmpTrajectory.embed_def]
  have hx_lim : Tendsto (fun n ↦ (ω₀ n).conc) atTop (𝓝 x) := by
    have h1 := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hp
    exact h1.congr fun n ↦ by simp [← hω₀ n, PdmpTrajectory.embed_def]
  have hu_lim : Tendsto (fun n ↦ (ω₀ n).slow) atTop (𝓝 u) := by
    have h1 := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hp
    exact h1.congr fun n ↦ by simp [← hω₀ n, PdmpTrajectory.embed_def]
  let D : Set ℝ≥0 := {t : ℝ≥0 | ContinuousAt x t ∧ ∀ α : Fin M, ContinuousAt (z α) t}
  have hDc : Dᶜ.Countable := by
    have heq : Dᶜ = {t : ℝ≥0 | ¬ ContinuousAt x t} ∪
        ⋃ α : Fin M, {t : ℝ≥0 | ¬ ContinuousAt (z α) t} := by
      ext t
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, D,
        not_and_or, not_forall]
    rw [heq]
    exact (countable_not_continuousAt_of_isCadlag x.isCadlag).union
      (Set.countable_iUnion fun α ↦
        countable_not_continuousAt_of_isCadlag (z α).toSkorokhod.isCadlag)
  have hD_dense_right : ∀ t : ℝ≥0, ∃ seq : ℕ → ℝ≥0,
      (∀ k, seq k ∈ D ∧ t ≤ seq k) ∧ Tendsto seq atTop (𝓝 t) := by
    intro t
    have hmem : ∀ k : ℕ, (Set.Ioo t (t + 1 / ((k : ℝ≥0) + 1)) \ Dᶜ).Nonempty := by
      intro k
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hsub_real : Set.Ioo (t : ℝ) ((t : ℝ) + 1 / ((k : ℝ) + 1)) ⊆
          (fun r : ℝ≥0 ↦ (r : ℝ)) '' Dᶜ := by
        rintro r ⟨hr1, hr2⟩
        have hr0 : 0 ≤ r := (NNReal.coe_nonneg t).trans hr1.le
        refine ⟨Real.toNNReal r, hempty ⟨?_, ?_⟩, Real.coe_toNNReal r hr0⟩
        · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr0]
          exact hr1
        · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr0]
          push_cast
          exact hr2
      have hvol0 : volume (Set.Ioo (t : ℝ) ((t : ℝ) + 1 / ((k : ℝ) + 1))) = 0 :=
        measure_mono_null hsub_real ((hDc.image _).measure_zero volume)
      rw [Real.volume_Ioo] at hvol0
      simp only [add_sub_cancel_left, ENNReal.ofReal_eq_zero] at hvol0
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    choose seq hseq using hmem
    refine ⟨seq, fun k ↦ ⟨by simpa using (hseq k).2, (hseq k).1.1.le⟩, ?_⟩
    rw [← NNReal.tendsto_coe]
    have hlim0 : Tendsto (fun k : ℕ ↦ (t : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 ((t : ℝ) + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hlim0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
      (fun k ↦ NNReal.coe_le_coe.mpr (hseq k).1.1.le)
      (fun k ↦ ?_)
    have hlt := NNReal.coe_lt_coe.mpr (hseq k).1.2
    push_cast at hlt
    exact hlt.le
  have hconc_D : ∀ t ∈ D, ∀ i : Fin d,
      x t i = sys.initConc i + ∑ α : Fin M, z α t * sys.stoich α i := by
    intro t ht i
    have hx_t : Tendsto (fun n ↦ (ω₀ n).conc t i) atTop (𝓝 (x t i)) :=
      (continuous_apply i).continuousAt.tendsto.comp
        (tendsto_apply_of_tendsto_skorokhod hx_lim ht.1)
    have hflux_pi : Tendsto (fun n (α : Fin M) ↦ (ω₀ n).flux α t) atTop (𝓝 fun α ↦ z α t) :=
      tendsto_pi_nhds.mpr fun α ↦ tendsto_apply_of_tendsto_skorokhod (hz_lim α) (ht.2 α)
    have hcont_lin : Continuous fun w : Fin M → ℝ ↦
        sys.initConc i + ∑ α : Fin M, w α * sys.stoich α i := by
      fun_prop
    have hsum_t : Tendsto (fun n ↦ sys.initConc i + ∑ α : Fin M, (ω₀ n).flux α t * sys.stoich α i)
        atTop (𝓝 (sys.initConc i + ∑ α : Fin M, z α t * sys.stoich α i)) :=
      hcont_lin.continuousAt.tendsto.comp hflux_pi
    have heq_n : (fun n ↦ (ω₀ n).conc t i) =
        (fun n ↦ sys.initConc i + ∑ α : Fin M, (ω₀ n).flux α t * sys.stoich α i) :=
      funext fun n ↦ (ω₀ n).conc_eq t i
    rw [heq_n] at hx_t
    exact tendsto_nhds_unique hx_t hsum_t
  have hconc : ∀ (t : ℝ≥0) (i : Fin d),
      x t i = sys.initConc i + ∑ α : Fin M, z α t * sys.stoich α i := by
    intro t i
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := hD_dense_right t
    have hnhds : Tendsto seq atTop (𝓝[Set.Ici t] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
        (Eventually.of_forall fun k ↦ (hseq_mem k).2)
    have h1 : Tendsto (fun k ↦ x (seq k) i) atTop (𝓝 (x t i)) :=
      ((continuous_apply i).continuousAt.comp_continuousWithinAt
        (continuousWithinAt_Ioi_iff_Ici.mp (x.isRightContinuous t))).tendsto.comp hnhds
    have hz_pi : Tendsto (fun k (α : Fin M) ↦ z α (seq k)) atTop (𝓝 fun α ↦ z α t) :=
      tendsto_pi_nhds.mpr fun α ↦
        (continuousWithinAt_Ioi_iff_Ici.mp
          ((z α).toSkorokhod.isRightContinuous t)).tendsto.comp hnhds
    have hcont_lin : Continuous fun w : Fin M → ℝ ↦
        sys.initConc i + ∑ α : Fin M, w α * sys.stoich α i := by
      fun_prop
    have h2 : Tendsto (fun k ↦ sys.initConc i + ∑ α : Fin M, z α (seq k) * sys.stoich α i)
        atTop (𝓝 (sys.initConc i + ∑ α : Fin M, z α t * sys.stoich α i)) :=
      hcont_lin.continuousAt.tendsto.comp hz_pi
    have heq_k : (fun k ↦ x (seq k) i) =
        (fun k ↦ sys.initConc i + ∑ α : Fin M, z α (seq k) * sys.stoich α i) :=
      funext fun k ↦ hconc_D (seq k) (hseq_mem k).1 i
    rw [heq_k] at h1
    exact tendsto_nhds_unique h1 h2
  have hslow : ∀ (t : ℝ≥0) (j : Fin m),
      u t j = sys.initSlow j +
        ∫ s in (0 : ℝ)..(t : ℝ), sys.drift (u (Real.toNNReal s)) (x (Real.toNNReal s)) j := by
    intro t j
    have heval_cont : ∀ r : ℝ≥0, Continuous fun f : C(ℝ≥0, Fin m → ℝ) ↦ f r := fun r ↦
      continuous_eval.comp (continuous_id.prodMk continuous_const)
    have hu_t : Tendsto (fun n ↦ (ω₀ n).slow t j) atTop (𝓝 (u t j)) :=
      (continuous_apply j).continuousAt.tendsto.comp
        ((heval_cont t).continuousAt.tendsto.comp hu_lim)
    obtain ⟨seq, hseq_mem, _⟩ := hD_dense_right t
    let t' : ℝ≥0 := seq 0
    have htt' : t ≤ t' := (hseq_mem 0).2
    have hflux_bdd : ∀ α : Fin M, ∃ Bα : ℝ, 0 ≤ Bα ∧ ∀ n, (ω₀ n).flux α t' ≤ Bα := by
      intro α
      have hconv := Metric.tendsto_nhds.mp
        (tendsto_apply_of_tendsto_skorokhod (hz_lim α) ((hseq_mem 0).1.2 α)) 1 zero_lt_one
      rw [Filter.eventually_atTop] at hconv
      obtain ⟨N, hN⟩ := hconv
      let F : Finset ℕ := Finset.range (N + 1)
      let B0 : ℝ := F.sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ fun n ↦ (ω₀ n).flux α t'
      refine ⟨max (max B0 (z α t' + 1)) 0, le_max_right _ _, fun n ↦ ?_⟩
      by_cases hn : n ≤ N
      · exact ((Finset.le_sup' (f := fun k ↦ (ω₀ k).flux α t')
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_left _ _)).trans
          (le_max_left _ _)
      · push Not at hn
        have hdist := hN n hn.le
        rw [Real.dist_eq, abs_lt] at hdist
        change -1 < (ω₀ n).flux α t' - z α t' ∧ (ω₀ n).flux α t' - z α t' < 1 at hdist
        exact (by linarith : (ω₀ n).flux α t' ≤ z α t' + 1).trans
          ((le_max_right _ _).trans (le_max_left _ _))
    choose Bα hBα_nn hBα_le using hflux_bdd
    let Mx : ℝ := (∑ i : Fin d, |sys.initConc i|) +
      ∑ α : Fin M, Bα α * ∑ i : Fin d, |sys.stoich α i|
    have hMx_nn : 0 ≤ Mx :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.sum_nonneg fun α _ ↦
          mul_nonneg (hBα_nn α) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    have hx_unif : ∀ n (s : ℝ≥0), s ≤ t → ‖(ω₀ n).conc s‖ ≤ Mx := by
      intro n s hs
      rw [pi_norm_le_iff_of_nonneg hMx_nn]
      intro i
      rw [Real.norm_eq_abs, (ω₀ n).conc_eq s i]
      have hflux_s : ∀ α, |(ω₀ n).flux α s| ≤ Bα α := fun α ↦ by
        rw [abs_of_nonneg ((ω₀ n).flux α |>.nonneg s)]
        exact ((ω₀ n).flux α |>.monotone (hs.trans htt')).trans (hBα_le α n)
      calc |sys.initConc i + ∑ α : Fin M, (ω₀ n).flux α s * sys.stoich α i|
          ≤ |sys.initConc i| + ∑ α : Fin M, |(ω₀ n).flux α s| * |sys.stoich α i| :=
            (abs_add_le _ _).trans (add_le_add le_rfl
              ((Finset.abs_sum_le_sum_abs _ _).trans_eq
                (Finset.sum_congr rfl fun α _ ↦ abs_mul _ _)))
        _ ≤ (∑ i' : Fin d, |sys.initConc i'|) +
              ∑ α : Fin M, Bα α * ∑ i' : Fin d, |sys.stoich α i'| :=
            add_le_add
              (Finset.single_le_sum (fun i' _ ↦ abs_nonneg (sys.initConc i')) (Finset.mem_univ i))
              (Finset.sum_le_sum fun α _ ↦ mul_le_mul (hflux_s α)
                (Finset.single_le_sum (fun i' _ ↦ abs_nonneg (sys.stoich α i')) (Finset.mem_univ i))
                (abs_nonneg _) (hBα_nn α))
    have hu_unif : ∃ Mu : ℝ, 0 ≤ Mu ∧ ∀ n (s : ℝ≥0), s ≤ t → ‖(ω₀ n).slow s‖ ≤ Mu := by
      have hunif_pt : ∀ r ∈ Set.Icc (0 : ℝ≥0) t, ∃ N : ℕ, ∃ δ > 0,
          ∀ n ≥ N, ∀ s ∈ Metric.ball r δ, dist ((ω₀ n).slow s) (u r) < 1 / 2 := by
        intro r _
        have hcont_pair : ContinuousAt
            (fun q : C(ℝ≥0, Fin m → ℝ) × ℝ≥0 ↦ q.1 q.2) (u, r) :=
          continuous_eval.continuousAt
        have hW_nhds : {q : C(ℝ≥0, Fin m → ℝ) × ℝ≥0 | dist (q.1 q.2) (u r) < 1 / 2} ∈ 𝓝 (u, r) :=
          Metric.tendsto_nhds.mp hcont_pair.tendsto (1 / 2) (by norm_num)
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hW_nhds
        obtain ⟨U, hU, V, hV, hUV⟩ := hW_nhds
        obtain ⟨δ, hδ, hV_ball⟩ := Metric.mem_nhds_iff.mp hV
        have hev_U := hu_lim.eventually hU
        rw [Filter.eventually_atTop] at hev_U
        obtain ⟨N, hN⟩ := hev_U
        refine ⟨N, δ, hδ, fun n hn s hs ↦ ?_⟩
        have hpair_mem : ((ω₀ n).slow, s) ∈ U ×ˢ V := ⟨hN n hn, hV_ball hs⟩
        exact hUV hpair_mem
      choose Nr δr hδr_pos hNr using hunif_pt
      obtain ⟨F_cov, hF_sub, hF_cov⟩ := IsCompact.elim_nhds_subcover isCompact_Icc
        (fun r ↦ Metric.ball r (if hr : r ∈ Set.Icc (0 : ℝ≥0) t then δr r hr else 1))
        (fun r hr ↦ by
          rw [dite_eq_left_of_eq_true (eq_true hr)]
          exact Metric.ball_mem_nhds r (hδr_pos r hr))
      let N : ℕ := F_cov.sup fun r ↦ if hr : r ∈ Set.Icc (0 : ℝ≥0) t then Nr r hr else 0
      obtain ⟨Mu0, hMu0⟩ := IsCompact.bddAbove_image isCompact_Icc
        (continuous_norm.comp u.continuous).continuousOn
      let F : Finset ℕ := Finset.range (N + 1)
      have hFn : ∀ n : ℕ, ∃ Mn : ℝ, 0 ≤ Mn ∧ ∀ s ≤ t, ‖(ω₀ n).slow s‖ ≤ Mn := fun n ↦ by
        obtain ⟨Mn0, hMn0⟩ := IsCompact.bddAbove_image isCompact_Icc
          (continuous_norm.comp (ω₀ n).slow.continuous).continuousOn
        exact ⟨max Mn0 0, le_max_right _ _, fun s hs ↦
          (hMn0 ⟨s, ⟨zero_le (a := s), hs⟩, rfl⟩).trans (le_max_left _ _)⟩
      choose Mn hMn_nn hMn_le using hFn
      let Bfin : ℝ := F.sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ Mn
      refine ⟨max (max Bfin (max Mu0 0 + 1)) 0, le_max_right _ _, fun n s hs ↦ ?_⟩
      by_cases hn : n ≤ N
      · exact ((hMn_le n s hs).trans
          ((Finset.le_sup' (f := Mn) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans
            (le_max_left _ _))).trans (le_max_left _ _)
      · push Not at hn
        have hs_mem := hF_cov ⟨zero_le (a := s), hs⟩
        rw [Set.mem_iUnion] at hs_mem
        obtain ⟨r, hs_mem⟩ := hs_mem
        rw [Set.mem_iUnion] at hs_mem
        obtain ⟨hr_cov, hs_ball⟩ := hs_mem
        have hr_Icc : r ∈ Set.Icc (0 : ℝ≥0) t := hF_sub r hr_cov
        rw [dite_eq_left_of_eq_true (eq_true hr_Icc)] at hs_ball
        have hn_ge : Nr r hr_Icc ≤ n := by
          have hleN : (if hx : r ∈ Set.Icc (0 : ℝ≥0) t then Nr r hx else 0) ≤ N :=
            Finset.le_sup (f := fun x ↦ if hx : x ∈ Set.Icc (0 : ℝ≥0) t then Nr x hx else 0) hr_cov
          rw [dite_eq_left_of_eq_true (eq_true hr_Icc)] at hleN
          exact hleN.trans hn.le
        have hd1 : dist ((ω₀ n).slow s) (u r) < 1 / 2 := hNr r hr_Icc n hn_ge s hs_ball
        have hu_r : ‖u r‖ ≤ max Mu0 0 := (hMu0 ⟨r, hr_Icc, rfl⟩).trans (le_max_left _ _)
        have htri : ‖(ω₀ n).slow s‖ ≤ ‖u r‖ + ‖(ω₀ n).slow s - u r‖ :=
          norm_le_insert' ((ω₀ n).slow s) (u r)
        rw [dist_eq_norm] at hd1
        exact (by linarith : ‖(ω₀ n).slow s‖ ≤ max Mu0 0 + 1).trans
          ((le_max_right _ _).trans (le_max_left _ _))
    obtain ⟨Mu, hMu_nn, hu_unif⟩ := hu_unif
    have hint_lim : Tendsto
        (fun n ↦ ∫ s in (0 : ℝ)..(t : ℝ),
          sys.drift ((ω₀ n).slow (Real.toNNReal s)) ((ω₀ n).conc (Real.toNNReal s)) j)
        atTop
        (𝓝 (∫ s in (0 : ℝ)..(t : ℝ),
          sys.drift (u (Real.toNNReal s)) (x (Real.toNNReal s)) j)) := by
      simp_rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun _ : ℝ ↦ sys.growthBound * (1 + Mu + Mx))
        (fun n ↦ (intervalIntegrable_drift_comp sys (ω₀ n).conc
          (ω₀ n).slow j 0 (t : ℝ)).1.aestronglyMeasurable)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (fun n ↦ ?_) ?_
      · rw [ae_restrict_iff' measurableSet_Ioc]
        refine Eventually.of_forall fun s hs ↦ ?_
        have hs_le : Real.toNNReal s ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
        have hcomp := (norm_le_pi_norm
          (sys.drift ((ω₀ n).slow (Real.toNNReal s)) ((ω₀ n).conc (Real.toNNReal s))) j).trans
          (sys.drift_growth _ _)
        calc ‖sys.drift ((ω₀ n).slow (Real.toNNReal s)) ((ω₀ n).conc (Real.toNNReal s)) j‖
            ≤ sys.growthBound *
                (1 + ‖(ω₀ n).slow (Real.toNNReal s)‖ + ‖(ω₀ n).conc (Real.toNNReal s)‖) := hcomp
          _ ≤ sys.growthBound * (1 + Mu + Mx) :=
              mul_le_mul_of_nonneg_left
                (by linarith [hu_unif n _ hs_le, hx_unif n _ hs_le])
                sys.growthBound_pos.le
      · have hnull :
            volume {s ∈ Set.Ioc (0 : ℝ) (t : ℝ) | ¬ ContinuousAt x (Real.toNNReal s)} = 0 := by
          have hpre : {s ∈ Set.Ioc (0 : ℝ) (t : ℝ) | ¬ ContinuousAt x (Real.toNNReal s)} ⊆
              (fun r : ℝ≥0 ↦ (r : ℝ)) '' {r : ℝ≥0 | ¬ ContinuousAt x r} := by
            rintro s ⟨hs_ioc, hs_disc⟩
            exact ⟨Real.toNNReal s, hs_disc, Real.coe_toNNReal s hs_ioc.1.le⟩
          refine measure_mono_null hpre ?_
          exact ((countable_not_continuousAt_of_isCadlag x.isCadlag).image _).measure_zero volume
        rw [ae_restrict_iff' measurableSet_Ioc]
        have hcompl : ∀ᵐ s ∂volume,
            s ∉ {s ∈ Set.Ioc (0 : ℝ) (t : ℝ) | ¬ ContinuousAt x (Real.toNNReal s)} :=
          compl_mem_ae_iff.mpr hnull
        filter_upwards [hcompl] with s hs_not hs_ioc
        have hs_cont : ContinuousAt x (Real.toNNReal s) := by
          by_contra hdisc
          exact hs_not ⟨hs_ioc, hdisc⟩
        have hx_s : Tendsto (fun n ↦ (ω₀ n).conc (Real.toNNReal s)) atTop
            (𝓝 (x (Real.toNNReal s))) :=
          tendsto_apply_of_tendsto_skorokhod hx_lim hs_cont
        have hu_s : Tendsto (fun n ↦ (ω₀ n).slow (Real.toNNReal s)) atTop
            (𝓝 (u (Real.toNNReal s))) :=
          ((heval_cont (Real.toNNReal s)).continuousAt.tendsto.comp hu_lim)
        exact ((continuous_apply j).comp (continuous_drift_prod sys)).continuousAt.tendsto.comp
          (hu_s.prodMk_nhds hx_s)
    have heq_u : (fun n ↦ (ω₀ n).slow t j) =
        (fun n ↦ sys.initSlow j +
          ∫ s in (0 : ℝ)..(t : ℝ),
            sys.drift ((ω₀ n).slow (Real.toNNReal s)) ((ω₀ n).conc (Real.toNNReal s)) j) :=
      funext fun n ↦ (ω₀ n).slow_eq t j
    rw [heq_u] at hu_t
    exact tendsto_nhds_unique hu_t (tendsto_const_nhds.add hint_lim)
  exact ⟨⟨z, x, u, hconc, hslow⟩, rfl⟩

end TrajectoryTopology

/-- **Second-countability of trajectory space $\Upsilon$**:
`PdmpTrajectory sys` is second-countable under the product subspace topology induced by
`PdmpTrajectory.embed`. -/
instance instSecondCountableTopologyPdmpTrajectory {M d m : ℕ} (sys : PdmpSystem M d m) :
    SecondCountableTopology (PdmpTrajectory sys) :=
  PdmpTrajectory.isInducing_embed.secondCountableTopology

/-- **Separability of trajectory space $\Upsilon$**:
`PdmpTrajectory sys` is separable. -/
theorem separableSpace_pdmpTrajectory {M d m : ℕ} (sys : PdmpSystem M d m) :
    TopologicalSpace.SeparableSpace (PdmpTrajectory sys) := by
  let _ := sys.initConc
  exact inferInstance

end Papers.arxiv_2406_12493
