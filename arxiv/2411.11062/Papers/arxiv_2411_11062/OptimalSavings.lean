module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Stachurski, Jingni Yang, Ziyue Yang,
   "Dynamic Programming: From Local Optimality to Global Optimality", arXiv:2411.11062,
   https://arxiv.org/abs/2411.11062. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Papers.arxiv_2411_11062.MDP
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Optimal Savings and Reducible Savings Markov Decision Processes

Formalization of Sections 5.1 and 5.2 of Stachurski, Yang, and Yang (`arXiv:2411.11062v3`) under
standard Lean axioms:
- Optimal savings wealth dynamics $w' = \eta'(w - c) + y'$ on $\mathbb{R}_+$, feasible consumption
  correspondence $\Gamma(w) = [0, w]$, and transition kernel $P(w, c, B)$.
- Full-support optimal savings MDP (`OptimalSavingsModel`), open set irreducibility of $P_\sigma$
  for every feasible policy $\sigma \in \Sigma$, concavity of the optimal value function $v^*$,
  strict concavity of the state-action Bellman objective, and uniqueness and continuity of the
  optimal consumption policy $\sigma^*$ on $\mathbb{R}_+$.
- Finite-horizon Monte Carlo rollout estimator and policy-gradient loss objective, together with a
  concrete exponential-utility, exponential-shock instance.
- Bounded-shock reducible optimal savings MDP (`ReducibleSavingsModel`), including the uniform
  $[0.5, 0.8] \times [1, 8]$ benchmark, upper-bound wealth law of motion, non-reachability above
  the upper steady state, and failure of both weak irreducibility and open set irreducibility for
  every feasible policy.

## Main declarations

- `Papers.arxiv_2411_11062.wealthNext`, `Papers.arxiv_2411_11062.savingsΓ`,
  `Papers.arxiv_2411_11062.savingsKernel`: wealth transition map, feasible consumption interval,
  and stochastic transition kernel on $\mathbb{R}_+$.
- `Papers.arxiv_2411_11062.OptimalSavingsModel`,
  `Papers.arxiv_2411_11062.OptimalSavingsModel.toStandardMDP`: full-support optimal savings MDP.
- `Papers.arxiv_2411_11062.OptimalSavingsModel.isOpenSetIrreducible_kernelPolicy`: open set
  irreducibility of $P_\sigma$ for every feasible policy $\sigma$.
- `Papers.arxiv_2411_11062.OptimalSavingsModel.concaveOn_valueFunction`,
  `Papers.arxiv_2411_11062.OptimalSavingsModel.existsUnique_optimalPolicy_and_continuous`:
  concavity of $v^*$ and uniqueness and continuity of the optimal policy on $\mathbb{R}_+$.
- `Papers.arxiv_2411_11062.ReducibleSavingsModel`,
  `Papers.arxiv_2411_11062.ReducibleSavingsModel.reducibleSavings_not_irreducible`,
  `Papers.arxiv_2411_11062.reducibleBenchmarkModel`: bounded-shock reducible savings MDP, proof
  that $P_\sigma$ is neither weakly irreducible nor open set irreducible, and the concrete
  $[0.5, 0.8] \times [1, 8]$ uniform benchmark.

## Source correspondence

Corresponds to `opt.tex` (`arXiv:2411.11062v3`), Sections 5.1 and 5.2:
- Equation (9): `wealthNext`, `rolloutWealth`.
- Equation (10): `savingsKernel`, `savingsKernel_apply_lintegral`,
  `savingsKernel_apply_integral`.
- Lemma 5.1: `OptimalSavingsModel.isOpenSetIrreducible_kernelPolicy`.
- Proposition 5.2: `OptimalSavingsModel.existsUnique_optimalPolicy`,
  `OptimalSavingsModel.continuous_optimalPolicy`,
  `OptimalSavingsModel.existsUnique_optimalPolicy_and_continuous`.
- Equations (11) and (12): `mcValueApprox`, `policyLoss`,
  `isMinOn_policyLoss_iff_isMaxOn_mcValueApprox`, `differentiableAt_policyLoss`.
- Proposition 5.3 (lines 1247–1283) and Figure 3:
  `ReducibleSavingsModel.upperStep_iterate_eq`,
  `ReducibleSavingsModel.not_isReachable_above_steadyState`,
  `ReducibleSavingsModel.reducibleSavings_not_irreducible`,
  `reducibleBenchmarkModel_not_irreducible`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped BoundedContinuousFunction ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Set Filter

namespace Papers.arxiv_2411_11062

section SavingsPrimitives

/-- Next-period wealth $w' = \eta'(w - c) + y'$ on $\mathbb{R}_+$ given current wealth $w$,
consumption $c$, gross return shock $\eta'$, and labor income shock $y'$. -/
@[expose] def wealthNext (w c η' y' : ℝ≥0) : ℝ≥0 :=
  η' * (w - c) + y'

lemma wealthNext_def : wealthNext = fun w c η' y' : ℝ≥0 ↦ η' * (w - c) + y' := rfl

@[simp, grind =]
lemma wealthNext_apply (w c η' y' : ℝ≥0) :
    wealthNext w c η' y' = η' * (w - c) + y' := rfl

private lemma continuous_wealthNext_uncurry :
    Continuous (fun q : (ℝ≥0 × ℝ≥0) × (ℝ≥0 × ℝ≥0) ↦ wealthNext q.1.1 q.1.2 q.2.1 q.2.2) := by
  dsimp only [wealthNext]
  fun_prop

private lemma continuous_wealthNext_shocks (w c : ℝ≥0) :
    Continuous (fun p : ℝ≥0 × ℝ≥0 ↦ wealthNext w c p.1 p.2) := by
  dsimp only [wealthNext]
  fun_prop

/-- Feasible consumption correspondence $\Gamma(w) = \{c \in \mathbb{R}_+ : c \le w\}$. -/
@[expose] def savingsΓ (w : ℝ≥0) : Set ℝ≥0 :=
  Set.Iic w

@[simp, grind =]
lemma savingsΓ_apply (w : ℝ≥0) : savingsΓ w = Set.Iic w := rfl

private lemma mem_savingsΓ_iff {w c : ℝ≥0} : c ∈ savingsΓ w ↔ c ≤ w := Iff.rfl

/-- At every wealth level $w \in \mathbb{R}_+$, zero consumption is feasible, so $\Gamma(w)$ is
nonempty. -/
lemma savingsΓ_nonempty (w : ℝ≥0) : (savingsΓ w).Nonempty :=
  ⟨0, by simp⟩

/-- At every wealth level $w \in \mathbb{R}_+$, the feasible consumption set $\Gamma(w) = [0, w]$
is compact. -/
lemma savingsΓ_isCompact (w : ℝ≥0) : IsCompact (savingsΓ w) := by
  have heq : savingsΓ w = Set.Icc 0 w := by
    ext c
    simp
  rw [heq]
  exact isCompact_Icc

/-- The feasible consumption correspondence $w \mapsto [0, w]$ on $\mathbb{R}_+$ is upper
hemicontinuous. -/
lemma upperHemicontinuous_savingsΓ : UpperHemicontinuous savingsΓ := by
  intro w V hV
  obtain ⟨U, hU_open, hΓ_sub, hU_sub⟩ := mem_nhdsSet_iff_exists.mp hV
  have hwU : w ∈ U := hΓ_sub (le_rfl : w ∈ savingsΓ w)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open w hwU
  let δ : ℝ≥0 := ⟨ε, hε.le⟩
  have hδ_pos : (0 : ℝ≥0) < δ := by exact_mod_cast hε
  have hnhds : Set.Iio (w + δ) ∈ 𝓝 w :=
    isOpen_Iio.mem_nhds (lt_add_of_pos_right w hδ_pos)
  filter_upwards [hnhds] with w' hw'
  refine Filter.mem_of_superset (hU_open.mem_nhdsSet.mpr ?_) hU_sub
  intro c hc
  rw [savingsΓ_apply, mem_Iic] at hc
  by_cases hcw : c ≤ w
  · exact hΓ_sub hcw
  · push Not at hcw
    apply hball
    rw [Metric.mem_ball]
    have hlt : c < w + δ := hc.trans_lt hw'
    have hlt_real : (c : ℝ) < (w : ℝ) + ε := by exact_mod_cast hlt
    have hgt_real : (w : ℝ) < (c : ℝ) := by exact_mod_cast hcw
    change |(c : ℝ) - (w : ℝ)| < ε
    rw [abs_of_pos (sub_pos.mpr hgt_real)]
    linarith

/-- The feasible consumption correspondence $w \mapsto [0, w]$ on $\mathbb{R}_+$ is lower
hemicontinuous. -/
lemma lowerHemicontinuous_savingsΓ : LowerHemicontinuous savingsΓ := by
  intro w V ⟨hV, c, hcΓ, hcV⟩
  rw [savingsΓ_apply, mem_Iic] at hcΓ
  rcases lt_or_eq_of_le hcΓ with hlt | rfl
  · filter_upwards [isOpen_Ioi.mem_nhds hlt] with w' hw'
    exact ⟨hV, c, le_of_lt hw', hcV⟩
  · filter_upwards [hV.mem_nhds hcV] with w' hw'
    exact ⟨hV, w', le_rfl, hw'⟩

/-- Optimal savings transition kernel $P(w, c, \cdot)$ pushing forward the independent shock
product measure $\psi \otimes \phi$ under $(\eta', y') \mapsto \eta'(w - c) + y'$. -/
@[expose] def savingsKernel (ψ φ : Measure ℝ≥0) (w c : ℝ≥0) : Measure ℝ≥0 :=
  Measure.map (fun p : ℝ≥0 × ℝ≥0 ↦ wealthNext w c p.1 p.2) (ψ.prod φ)

lemma savingsKernel_def (ψ φ : Measure ℝ≥0) :
    savingsKernel ψ φ =
      fun w c ↦ Measure.map (fun p : ℝ≥0 × ℝ≥0 ↦ wealthNext w c p.1 p.2) (ψ.prod φ) :=
  rfl

/-- Evaluation of the optimal savings transition kernel on a Borel set $B \subseteq \mathbb{R}_+$.
-/
@[simp, grind =]
lemma savingsKernel_apply (ψ φ : Measure ℝ≥0) (w c : ℝ≥0) {B : Set ℝ≥0} (hB : MeasurableSet B) :
    savingsKernel ψ φ w c B = (ψ.prod φ) {p : ℝ≥0 × ℝ≥0 | wealthNext w c p.1 p.2 ∈ B} :=
  Measure.map_apply (continuous_wealthNext_shocks w c).measurable hB

/-- Iterated lintegeral representation of $P(w, c, B)$ over $\psi$ and $\phi$. -/
theorem savingsKernel_apply_lintegral (ψ φ : Measure ℝ≥0) [SFinite φ]
    (w c : ℝ≥0) {B : Set ℝ≥0} (hB : MeasurableSet B) :
    savingsKernel ψ φ w c B =
      ∫⁻ η', ∫⁻ y', B.indicator 1 (wealthNext w c η' y') ∂φ ∂ψ := by
  rw [savingsKernel_apply ψ φ w c hB]
  have hmeas : Measurable (fun p : ℝ≥0 × ℝ≥0 ↦ B.indicator (1 : ℝ≥0 → ℝ≥0∞)
      (wealthNext w c p.1 p.2)) :=
    (measurable_one.indicator hB).comp (continuous_wealthNext_shocks w c).measurable
  change (ψ.prod φ) ((fun p : ℝ≥0 × ℝ≥0 ↦ wealthNext w c p.1 p.2) ⁻¹' B) = _
  rw [← lintegral_indicator_one (hB.preimage (continuous_wealthNext_shocks w c).measurable)]
  have heq : ((fun p : ℝ≥0 × ℝ≥0 ↦ wealthNext w c p.1 p.2) ⁻¹' B).indicator
      (1 : ℝ≥0 × ℝ≥0 → ℝ≥0∞) =
      fun p : ℝ≥0 × ℝ≥0 ↦ B.indicator (1 : ℝ≥0 → ℝ≥0∞) (wealthNext w c p.1 p.2) := by
    ext p
    by_cases hp : wealthNext w c p.1 p.2 ∈ B
    · simp only [Set.indicator, mem_preimage, hp, ↓reduceIte, Pi.one_apply]
    · simp only [Set.indicator, mem_preimage, hp, ↓reduceIte]
  rw [heq, lintegral_prod _ hmeas.aemeasurable]

/-- Iterated Bochner integral representation of $P(w, c, B)$ for probability distributions $\psi$
and $\phi$. -/
theorem savingsKernel_apply_integral (ψ φ : Measure ℝ≥0) [IsProbabilityMeasure ψ]
    [IsProbabilityMeasure φ] (w c : ℝ≥0) {B : Set ℝ≥0} (hB : MeasurableSet B) :
    (savingsKernel ψ φ w c).real B =
      ∫ η', ∫ y', B.indicator (fun _ ↦ (1 : ℝ)) (wealthNext w c η' y') ∂φ ∂ψ := by
  let g : ℝ≥0 × ℝ≥0 → ℝ := fun p ↦ B.indicator (fun _ ↦ (1 : ℝ)) (wealthNext w c p.1 p.2)
  have hg_meas : Measurable g :=
    (measurable_const.indicator hB).comp (continuous_wealthNext_shocks w c).measurable
  have hg_int : Integrable g (ψ.prod φ) := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    by_cases hp : wealthNext w c p.1 p.2 ∈ B
    · simp only [g, Set.indicator, hp, ↓reduceIte, Real.norm_eq_abs, abs_one, le_refl]
    · simp only [g, Set.indicator, hp, ↓reduceIte, norm_zero, zero_le_one]
  rw [Measure.real, savingsKernel_apply ψ φ w c hB]
  have hpre : MeasurableSet {p : ℝ≥0 × ℝ≥0 | wealthNext w c p.1 p.2 ∈ B} :=
    hB.preimage (continuous_wealthNext_shocks w c).measurable
  have h1 : ((ψ.prod φ) {p : ℝ≥0 × ℝ≥0 | wealthNext w c p.1 p.2 ∈ B}).toReal =
      ∫ p, g p ∂(ψ.prod φ) := by
    have hind : g = ({p : ℝ≥0 × ℝ≥0 | wealthNext w c p.1 p.2 ∈ B}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext p
      by_cases hp : wealthNext w c p.1 p.2 ∈ B
      · simp only [g, Set.indicator, mem_ofPred_eq, hp, ↓reduceIte]
      · simp only [g, Set.indicator, mem_ofPred_eq, hp, ↓reduceIte]
    rw [hind, integral_indicator_const _ hpre, smul_eq_mul, mul_one, Measure.real]
  rw [h1, integral_prod g hg_int]

/-- When $\psi$ and $\phi$ are probability measures, $P(w, c, \cdot)$ is a probability measure for
every $(w, c) \in \mathbb{R}_+ \times \mathbb{R}_+$. -/
lemma isProbabilityMeasure_savingsKernel (ψ φ : Measure ℝ≥0) [IsProbabilityMeasure ψ]
    [IsProbabilityMeasure φ] (w c : ℝ≥0) :
    IsProbabilityMeasure (savingsKernel ψ φ w c) :=
  (Measure.isProbabilityMeasure_map_iff
    (continuous_wealthNext_shocks w c).measurable.aemeasurable).mpr inferInstance

/-- Joint Borel measurability of $(w, c) \mapsto P(w, c, B)$ for every Borel set
$B \subseteq \mathbb{R}_+$. -/
lemma measurable_savingsKernel_apply (ψ φ : Measure ℝ≥0) [SFinite ψ] [SFinite φ]
    {B : Set ℝ≥0} (hB : MeasurableSet B) :
    Measurable (fun q : ℝ≥0 × ℝ≥0 ↦ savingsKernel ψ φ q.1 q.2 B) := by
  let S : Set ((ℝ≥0 × ℝ≥0) × (ℝ≥0 × ℝ≥0)) :=
    {r | wealthNext r.1.1 r.1.2 r.2.1 r.2.2 ∈ B}
  have hS : MeasurableSet S := hB.preimage continuous_wealthNext_uncurry.measurable
  have heq : (fun q : ℝ≥0 × ℝ≥0 ↦ savingsKernel ψ φ q.1 q.2 B) =
      fun q : ℝ≥0 × ℝ≥0 ↦ (ψ.prod φ) (Prod.mk q ⁻¹' S) := by
    ext q
    exact savingsKernel_apply ψ φ q.1 q.2 hB
  rw [heq]
  exact measurable_measure_prodMk_left hS

/-- Expectations of bounded continuous functions against `savingsKernel` rewrite as expectations
over $\psi \otimes \phi$. -/
lemma integral_savingsKernel_ofContinuous (ψ φ : Measure ℝ≥0)
    (v : ℝ≥0 →ᵇ ℝ) (w c : ℝ≥0) :
    ∫ w', v w' ∂savingsKernel ψ φ w c =
      ∫ p, v (wealthNext w c p.1 p.2) ∂(ψ.prod φ) := by
  rw [savingsKernel_def]
  exact integral_map (continuous_wealthNext_shocks w c).measurable.aemeasurable
    v.continuous.aestronglyMeasurable

/-- Weak Feller continuity of `savingsKernel`: for every $v \in cb\mathbb{R}_+$, the map
$(w, c) \mapsto \int v(w')\,P(w, c, \mathrm{d}w')$ is continuous on $\mathbb{R}_+ \times
\mathbb{R}_+$. -/
lemma continuous_integral_savingsKernel (ψ φ : Measure ℝ≥0) [IsProbabilityMeasure ψ]
    [IsProbabilityMeasure φ] (v : ℝ≥0 →ᵇ ℝ) :
    Continuous (fun q : ℝ≥0 × ℝ≥0 ↦ ∫ w', v w' ∂savingsKernel ψ φ q.1 q.2) := by
  have heq : (fun q : ℝ≥0 × ℝ≥0 ↦ ∫ w', v w' ∂savingsKernel ψ φ q.1 q.2) =
      fun q : ℝ≥0 × ℝ≥0 ↦ ∫ p, v (wealthNext q.1 q.2 p.1 p.2) ∂(ψ.prod φ) := by
    ext q
    exact integral_savingsKernel_ofContinuous ψ φ v q.1 q.2
  rw [heq, continuous_iff_continuousAt]
  intro q₀
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖v‖)
    (Eventually.of_forall fun q ↦
      (v.continuous.comp (continuous_wealthNext_shocks q.1 q.2)).aestronglyMeasurable)
    (Eventually.of_forall fun q ↦
      ae_of_all _ fun p ↦ v.norm_coe_le_norm (wealthNext q.1 q.2 p.1 p.2))
    (integrable_const ‖v‖)
    (ae_of_all _ fun p ↦ ?_)
  have hcont_p : Continuous (fun q : ℝ≥0 × ℝ≥0 ↦ wealthNext q.1 q.2 p.1 p.2) := by
    dsimp only [wealthNext]
    fun_prop
  exact (v.continuous.comp hcont_p).continuousAt.tendsto

end SavingsPrimitives

section OptimalSavingsModel

/-- Full-support optimal savings model on state and action space $\mathbb{R}_+$ with discount
factor $\beta \in (0, 1)$, bounded continuous differentiable strictly concave consumption utility
$u$, and return and labor-income shock laws $\psi$ and $\phi$ having full support on
$\mathbb{R}_+$. -/
structure OptimalSavingsModel where
  /-- Discount factor $\beta \in (0, 1)$. -/
  β : ℝ
  /-- Positivity of the discount factor. -/
  hβ_pos : 0 < β
  /-- Discount factor strictly below $1$. -/
  hβ_lt : β < 1
  /-- Consumption utility function $u$. -/
  u : ℝ → ℝ
  /-- Continuity of $u$ on $\mathbb{R}_+ = [0, \infty)$. -/
  hu_cont : ContinuousOn u (Set.Ici 0)
  /-- Differentiability of $u$ on $(0, \infty)$. -/
  hu_diff : DifferentiableOn ℝ u (Set.Ioi 0)
  /-- Strict concavity of $u$ on $\mathbb{R}_+ = [0, \infty)$. -/
  hu_strictConcave : StrictConcaveOn ℝ (Set.Ici 0) u
  /-- Uniform reward bound on $\mathbb{R}_+$ ensuring standard MDP boundedness. -/
  hu_bdd : ∃ C : ℝ, ∀ c : ℝ≥0, |u c| ≤ C
  /-- Gross return shock distribution $\psi$ on $\mathbb{R}_+$. -/
  ψ : Measure ℝ≥0
  /-- Return shock distribution $\psi$ is a Borel probability measure. -/
  hψ_prob : IsProbabilityMeasure ψ
  /-- Return shock distribution $\psi$ has full support on $\mathbb{R}_+$. -/
  hψ_supp : ψ.IsOpenPosMeasure
  /-- Labor income shock distribution $\phi$ on $\mathbb{R}_+$. -/
  φ : Measure ℝ≥0
  /-- Labor income shock distribution $\phi$ is a Borel probability measure. -/
  hφ_prob : IsProbabilityMeasure φ
  /-- Labor income shock distribution $\phi$ has full support on $\mathbb{R}_+$. -/
  hφ_supp : φ.IsOpenPosMeasure

namespace OptimalSavingsModel

/-- Canonical `StandardMDP ℝ≥0 ℝ≥0` associated with an `OptimalSavingsModel`. -/
@[expose] def toStandardMDP (M : OptimalSavingsModel) : StandardMDP ℝ≥0 ℝ≥0 where
  β := M.β
  hβ_pos := M.hβ_pos
  hβ_lt := M.hβ_lt
  Γ := savingsΓ
  hΓ_nonempty := savingsΓ_nonempty
  hΓ_compact := savingsΓ_isCompact
  hΓ_uhc := upperHemicontinuous_savingsΓ
  hΓ_lhc := lowerHemicontinuous_savingsΓ
  r _ c := M.u c
  hr_bdd := by
    obtain ⟨C, hC⟩ := M.hu_bdd
    exact ⟨C, fun _ c _ ↦ hC c⟩
  hr_cont := by
    have hcont : Continuous (fun q : ℝ≥0 × ℝ≥0 ↦ M.u q.2) :=
      M.hu_cont.comp_continuous (NNReal.continuous_coe.comp continuous_snd) fun q ↦ q.2.coe_nonneg
    exact hcont.continuousOn
  P := savingsKernel M.ψ M.φ
  hP_prob w c _ := by
    have := M.hψ_prob
    have := M.hφ_prob
    exact isProbabilityMeasure_savingsKernel M.ψ M.φ w c
  hP_meas B hB := by
    have := M.hψ_prob
    have := M.hφ_prob
    exact measurable_savingsKernel_apply M.ψ M.φ hB
  hP_feller v := by
    have := M.hψ_prob
    have := M.hφ_prob
    exact (continuous_integral_savingsKernel M.ψ M.φ v).continuousOn

@[simp, grind =]
lemma toStandardMDP_β (M : OptimalSavingsModel) : M.toStandardMDP.β = M.β := rfl

@[simp, grind =]
lemma toStandardMDP_Γ (M : OptimalSavingsModel) (w : ℝ≥0) :
    M.toStandardMDP.Γ w = savingsΓ w := rfl

@[simp, grind =]
lemma toStandardMDP_r (M : OptimalSavingsModel) (w c : ℝ≥0) :
    M.toStandardMDP.r w c = M.u c := rfl

@[simp, grind =]
lemma toStandardMDP_P (M : OptimalSavingsModel) (w c : ℝ≥0) :
    M.toStandardMDP.P w c = savingsKernel M.ψ M.φ w c := rfl

/-- Explicit policy operator formula $(T_\sigma v)(w) = u(\sigma(w)) + \beta \int v(w')\,
P(w, \sigma(w), \mathrm{d}w')$ for the optimal savings MDP. -/
@[simp, grind =]
lemma policyOp_apply_eq (M : OptimalSavingsModel) (σ : FeasiblePolicy M.toStandardMDP)
    (v : BoundedMeasurable ℝ≥0) (w : ℝ≥0) :
    M.toStandardMDP.policyOp σ v w =
      M.u (σ w) + M.β * ∫ w', v w' ∂savingsKernel M.ψ M.φ w (σ w) := rfl

/-- One-step open positivity of the optimal savings policy transition kernel $P_\sigma$: every
nonempty open subset $G \subseteq \mathbb{R}_+$ receives strictly positive transition probability
from every wealth state $w \in \mathbb{R}_+$. -/
theorem kernelPolicy_open_pos (M : OptimalSavingsModel) (σ : FeasiblePolicy M.toStandardMDP)
    (w : ℝ≥0) {G : Set ℝ≥0} (hG : IsOpen G) (hne : G.Nonempty) :
    0 < (M.toStandardMDP.kernelPolicy σ w) G := by
  have := M.hψ_prob
  have := M.hφ_prob
  have := M.hψ_supp
  have := M.hφ_supp
  obtain ⟨y, hyG⟩ := hne
  let f : ℝ≥0 × ℝ≥0 → ℝ≥0 := fun p ↦ wealthNext w (σ w) p.1 p.2
  have hf_cont : Continuous f := continuous_wealthNext_shocks w (σ w)
  have hpre_open : IsOpen (f ⁻¹' G) := hG.preimage hf_cont
  have h0y : ((0 : ℝ≥0), y) ∈ f ⁻¹' G := by
    change wealthNext w (σ w) 0 y ∈ G
    simpa [wealthNext] using hyG
  obtain ⟨U, V, hU_open, hV_open, h0U, hyV, hUV_sub⟩ := isOpen_prod_iff.mp hpre_open 0 y h0y
  have hψU : 0 < M.ψ U := hU_open.measure_pos M.ψ ⟨0, h0U⟩
  have hφV : 0 < M.φ V := hV_open.measure_pos M.φ ⟨y, hyV⟩
  have hprod_pos : 0 < (M.ψ.prod M.φ) (U ×ˢ V) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hψU.ne' hφV.ne'
  rw [StandardMDP.kernelPolicy_apply, toStandardMDP_P, savingsKernel_apply M.ψ M.φ w (σ w)
    hG.measurableSet]
  exact hprod_pos.trans_le (measure_mono hUV_sub)

/-- Under the full-support optimal savings assumptions, the transition kernel $P_\sigma$ is open
set irreducible for every feasible policy $\sigma \in \Sigma$. -/
theorem isOpenSetIrreducible_kernelPolicy (M : OptimalSavingsModel)
    (σ : FeasiblePolicy M.toStandardMDP) :
    IsOpenSetIrreducible (M.toStandardMDP.kernelPolicy σ) := by
  rw [isOpenSetIrreducible_iff]
  intro w y
  rw [isReachable_def]
  intro G hG hyG
  refine ⟨1, ?_⟩
  rw [pow_one]
  exact M.kernelPolicy_open_pos σ w hG ⟨y, hyG⟩

/-- State-action Bellman objective
$B(w, c, v) = u(c) + \beta \iint v(\eta'(w - c) + y')\,\psi(\mathrm{d}\eta')\,\phi(\mathrm{d}y')$
of the optimal savings MDP. -/
@[expose] def bellmanObjective (M : OptimalSavingsModel) (v : ℝ≥0 →ᵇ ℝ) (w c : ℝ≥0) : ℝ :=
  M.u c + M.β * ∫ p, v (wealthNext w c p.1 p.2) ∂(M.ψ.prod M.φ)

lemma bellmanObjective_def (M : OptimalSavingsModel) (v : ℝ≥0 →ᵇ ℝ) :
    M.bellmanObjective v =
      fun w c : ℝ≥0 ↦ M.u c + M.β * ∫ p, v (wealthNext w c p.1 p.2) ∂(M.ψ.prod M.φ) := rfl

@[simp, grind =]
lemma bellmanObjective_apply (M : OptimalSavingsModel) (v : ℝ≥0 →ᵇ ℝ) (w c : ℝ≥0) :
    M.bellmanObjective v w c =
      M.u c + M.β * ∫ p, v (wealthNext w c p.1 p.2) ∂(M.ψ.prod M.φ) := rfl

/-- `bellmanObjective` coincides with `StandardMDP.bellmanStateActionVal` on $cb\mathbb{R}_+$. -/
lemma bellmanObjective_eq_bellmanStateActionVal (M : OptimalSavingsModel) (v : ℝ≥0 →ᵇ ℝ)
    (w c : ℝ≥0) :
    M.bellmanObjective v w c =
      M.toStandardMDP.bellmanStateActionVal (BoundedMeasurable.ofContinuous v) w c := by
  have := M.hψ_prob
  have := M.hφ_prob
  rw [bellmanObjective_apply, StandardMDP.bellmanStateActionVal_def, toStandardMDP_r,
    toStandardMDP_β, toStandardMDP_P, ← integral_savingsKernel_ofContinuous M.ψ M.φ v w c]
  rfl

private lemma wealthNext_convex_comb {w₁ w₂ c₁ c₂ a b : ℝ≥0} (hc₁ : c₁ ≤ w₁) (hc₂ : c₂ ≤ w₂)
    (hab : a + b = 1) (η' y' : ℝ≥0) :
    wealthNext (a * w₁ + b * w₂) (a * c₁ + b * c₂) η' y' =
      a * wealthNext w₁ c₁ η' y' + b * wealthNext w₂ c₂ η' y' := by
  have hc_le : a * c₁ + b * c₂ ≤ a * w₁ + b * w₂ :=
    add_le_add (mul_le_mul_of_nonneg_left hc₁ zero_le)
      (mul_le_mul_of_nonneg_left hc₂ zero_le)
  have hab_real : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  apply NNReal.eq
  simp only [wealthNext_apply, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hc₁,
    NNReal.coe_sub hc₂, NNReal.coe_sub hc_le]
  calc (η' : ℝ) * (((a : ℝ) * w₁ + (b : ℝ) * w₂) - ((a : ℝ) * c₁ + (b : ℝ) * c₂)) + (y' : ℝ)
      = (η' : ℝ) * (((a : ℝ) * w₁ + (b : ℝ) * w₂) - ((a : ℝ) * c₁ + (b : ℝ) * c₂)) +
          ((a : ℝ) + (b : ℝ)) * (y' : ℝ) := by rw [hab_real, one_mul]
    _ = (a : ℝ) * ((η' : ℝ) * ((w₁ : ℝ) - (c₁ : ℝ)) + (y' : ℝ)) +
          (b : ℝ) * ((η' : ℝ) * ((w₂ : ℝ) - (c₂ : ℝ)) + (y' : ℝ)) := by ring

private lemma continuation_concave_comb (M : OptimalSavingsModel) {v : ℝ≥0 →ᵇ ℝ}
    (hv : ConcaveOn ℝ≥0 Set.univ v) {w₁ w₂ c₁ c₂ a b : ℝ≥0} (hc₁ : c₁ ≤ w₁) (hc₂ : c₂ ≤ w₂)
    (hab : a + b = 1) :
    (a : ℝ) * ∫ p, v (wealthNext w₁ c₁ p.1 p.2) ∂(M.ψ.prod M.φ) +
        (b : ℝ) * ∫ p, v (wealthNext w₂ c₂ p.1 p.2) ∂(M.ψ.prod M.φ) ≤
      ∫ p, v (wealthNext (a * w₁ + b * w₂) (a * c₁ + b * c₂) p.1 p.2) ∂(M.ψ.prod M.φ) := by
  have := M.hψ_prob
  have := M.hφ_prob
  let f₁ : ℝ≥0 × ℝ≥0 → ℝ := fun p ↦ v (wealthNext w₁ c₁ p.1 p.2)
  let f₂ : ℝ≥0 × ℝ≥0 → ℝ := fun p ↦ v (wealthNext w₂ c₂ p.1 p.2)
  let f₃ : ℝ≥0 × ℝ≥0 → ℝ := fun p ↦ v (wealthNext (a * w₁ + b * w₂) (a * c₁ + b * c₂) p.1 p.2)
  have hf₁_int : Integrable f₁ (M.ψ.prod M.φ) :=
    Integrable.of_bound (v.continuous.comp (continuous_wealthNext_shocks _ _)).aestronglyMeasurable
      ‖v‖ (ae_of_all _ fun p ↦ v.norm_coe_le_norm _)
  have hf₂_int : Integrable f₂ (M.ψ.prod M.φ) :=
    Integrable.of_bound (v.continuous.comp (continuous_wealthNext_shocks _ _)).aestronglyMeasurable
      ‖v‖ (ae_of_all _ fun p ↦ v.norm_coe_le_norm _)
  have hf₃_int : Integrable f₃ (M.ψ.prod M.φ) :=
    Integrable.of_bound (v.continuous.comp (continuous_wealthNext_shocks _ _)).aestronglyMeasurable
      ‖v‖ (ae_of_all _ fun p ↦ v.norm_coe_le_norm _)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hf₁_int.const_mul _) (hf₂_int.const_mul _)]
  refine integral_mono (hf₁_int.const_mul _ |>.add (hf₂_int.const_mul _)) hf₃_int fun p ↦ ?_
  dsimp only [Pi.add_apply, f₁, f₂, f₃]
  rw [wealthNext_convex_comb hc₁ hc₂ hab p.1 p.2]
  have hconc := hv.2 (mem_univ (wealthNext w₁ c₁ p.1 p.2))
    (mem_univ (wealthNext w₂ c₂ p.1 p.2)) zero_le zero_le hab
  simpa [NNReal.smul_def, smul_eq_mul] using hconc

/-- Whenever $v \in cb\mathbb{R}_+$ is concave on $\mathbb{R}_+$, the map $c \mapsto B(w, c, v)$
is strictly concave on the feasible consumption set $\Gamma(w) = [0, w]$. -/
theorem strictConcaveOn_bellmanObjective (M : OptimalSavingsModel) {v : ℝ≥0 →ᵇ ℝ}
    (hv : ConcaveOn ℝ≥0 Set.univ v) (w : ℝ≥0) :
    StrictConcaveOn ℝ≥0 (savingsΓ w) (M.bellmanObjective v w) := by
  refine ⟨convex_Iic w, fun c₁ hc₁ c₂ hc₂ hne a b ha hb hab ↦ ?_⟩
  rw [savingsΓ_apply, mem_Iic] at hc₁ hc₂
  have hcont_ineq := M.continuation_concave_comb hv hc₁ hc₂ hab
  have hne_real : (c₁ : ℝ) ≠ (c₂ : ℝ) := NNReal.coe_injective.ne hne
  have ha_real : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_real : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hab_real : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hu_strict : (a : ℝ) * M.u c₁ + (b : ℝ) * M.u c₂ < M.u ((a * c₁ + b * c₂ : ℝ≥0) : ℝ) := by
    simpa [NNReal.coe_add, NNReal.coe_mul, smul_eq_mul] using
      M.hu_strictConcave.2 c₁.coe_nonneg c₂.coe_nonneg hne_real ha_real hb_real hab_real
  have hw_comb : a * w + b * w = w := by
    rw [← add_mul, hab, one_mul]
  rw [hw_comb] at hcont_ineq
  simp only [bellmanObjective_apply, NNReal.smul_def, smul_eq_mul]
  have hβ_cont := mul_le_mul_of_nonneg_left hcont_ineq M.hβ_pos.le
  linarith

/-- The Bellman operator on $cb\mathbb{R}_+$ preserves concavity on $\mathbb{R}_+$. -/
theorem concaveOn_bellmanOpCB (M : OptimalSavingsModel) {v : ℝ≥0 →ᵇ ℝ}
    (hv : ConcaveOn ℝ≥0 Set.univ v) :
    ConcaveOn ℝ≥0 Set.univ (M.toStandardMDP.bellmanOpCB v) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b _ _ hab ↦ ?_⟩
  obtain ⟨c₁, hc₁, hmax₁⟩ := M.toStandardMDP.exists_bellmanStateActionVal_eq_bellmanOp v w₁
  obtain ⟨c₂, hc₂, hmax₂⟩ := M.toStandardMDP.exists_bellmanStateActionVal_eq_bellmanOp v w₂
  have hc₁_le : c₁ ≤ w₁ := hc₁
  have hc₂_le : c₂ ≤ w₂ := hc₂
  let c : ℝ≥0 := a * c₁ + b * c₂
  let w : ℝ≥0 := a * w₁ + b * w₂
  have hc_mem : c ∈ M.toStandardMDP.Γ w :=
    add_le_add (mul_le_mul_of_nonneg_left hc₁_le (zero_le : (0 : ℝ≥0) ≤ a))
      (mul_le_mul_of_nonneg_left hc₂_le (zero_le : (0 : ℝ≥0) ≤ b))
  have hcont_ineq := M.continuation_concave_comb hv hc₁_le hc₂_le hab
  have hab_real : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hu_conc : (a : ℝ) * M.u c₁ + (b : ℝ) * M.u c₂ ≤ M.u (c : ℝ) := by
    simpa [c, NNReal.coe_add, NNReal.coe_mul, smul_eq_mul] using
      M.hu_strictConcave.concaveOn.2 c₁.coe_nonneg c₂.coe_nonneg a.coe_nonneg b.coe_nonneg hab_real
  have hobj_le : (a : ℝ) * M.bellmanObjective v w₁ c₁ + (b : ℝ) * M.bellmanObjective v w₂ c₂ ≤
      M.bellmanObjective v w c := by
    simp only [bellmanObjective_apply, c, w]
    have hβ_cont := mul_le_mul_of_nonneg_left hcont_ineq M.hβ_pos.le
    linarith
  rw [M.bellmanObjective_eq_bellmanStateActionVal v w₁ c₁, hmax₁,
    M.bellmanObjective_eq_bellmanStateActionVal v w₂ c₂, hmax₂,
    M.bellmanObjective_eq_bellmanStateActionVal v w c] at hobj_le
  have hsup := M.toStandardMDP.bellmanStateActionVal_le_bellmanOp
    (BoundedMeasurable.ofContinuous v) hc_mem
  simp only [StandardMDP.bellmanOpCB_apply, NNReal.smul_def, smul_eq_mul]
  exact hobj_le.trans hsup

private lemma isClosed_concaveOn_set :
    IsClosed {v : ℝ≥0 →ᵇ ℝ | ConcaveOn ℝ≥0 Set.univ v} := by
  have heq : {v : ℝ≥0 →ᵇ ℝ | ConcaveOn ℝ≥0 Set.univ v} =
      ⋂ (w₁ : ℝ≥0) (w₂ : ℝ≥0) (p : {ab : ℝ≥0 × ℝ≥0 // ab.1 + ab.2 = 1}),
        {v : ℝ≥0 →ᵇ ℝ | (p.1.1 : ℝ) * v w₁ + (p.1.2 : ℝ) * v w₂ ≤
          v (p.1.1 * w₁ + p.1.2 * w₂)} := by
    ext v
    simp only [mem_ofPred_eq, mem_iInter, Subtype.forall, Prod.forall]
    refine ⟨fun hv w₁ w₂ a b hab ↦ ?_, fun h ↦ ⟨convex_univ, fun w₁ _ w₂ _ a b _ _ hab ↦ ?_⟩⟩
    · simpa [NNReal.smul_def, smul_eq_mul] using
        hv.2 (mem_univ w₁) (mem_univ w₂) zero_le zero_le hab
    · simpa [NNReal.smul_def, smul_eq_mul] using h w₁ w₂ a b hab
  rw [heq]
  refine isClosed_iInter fun w₁ ↦ isClosed_iInter fun w₂ ↦ isClosed_iInter fun p ↦ ?_
  refine isClosed_le ?_ (BoundedContinuousFunction.evalCLM ℝ (p.1.1 * w₁ + p.1.2 * w₂)).continuous
  exact (continuous_const.mul (BoundedContinuousFunction.evalCLM ℝ w₁).continuous).add
    (continuous_const.mul (BoundedContinuousFunction.evalCLM ℝ w₂).continuous)

/-- The Bellman fixed point in $cb\mathbb{R}_+$ of the optimal savings MDP is concave on
$\mathbb{R}_+$. -/
theorem concaveOn_bellmanFixedPointCB (M : OptimalSavingsModel) :
    ConcaveOn ℝ≥0 Set.univ M.toStandardMDP.bellmanFixedPointCB := by
  have h0 : ConcaveOn ℝ≥0 Set.univ (0 : ℝ≥0 →ᵇ ℝ) := by
    refine ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ ?_⟩
    simp
  have hiter : ∀ n : ℕ, ConcaveOn ℝ≥0 Set.univ ((M.toStandardMDP.bellmanOpCB)^[n] 0) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact M.concaveOn_bellmanOpCB ih
  exact isClosed_concaveOn_set.mem_of_tendsto
    (M.toStandardMDP.contractingWith_bellmanOpCB.tendsto_iterate_fixedPoint 0)
    (Eventually.of_forall hiter)

/-- The optimal value function $v^*$ of the optimal savings MDP is concave on $\mathbb{R}_+$. -/
theorem concaveOn_valueFunction (M : OptimalSavingsModel) :
    ConcaveOn ℝ≥0 Set.univ M.toStandardMDP.valueFunction := by
  have heq : M.toStandardMDP.valueFunction = ⇑M.toStandardMDP.bellmanFixedPointCB := by
    ext w
    exact M.toStandardMDP.valueFunction_eq_bellmanFixedPointCB w
  rw [heq]
  exact M.concaveOn_bellmanFixedPointCB

/-- Canonical optimal consumption policy $\sigma^*$ of the optimal savings model. -/
@[expose] def optimalPolicy (M : OptimalSavingsModel) : FeasiblePolicy M.toStandardMDP :=
  M.toStandardMDP.greedyPolicy M.toStandardMDP.bellmanFixedPointCB

lemma optimalPolicy_def (M : OptimalSavingsModel) :
    M.optimalPolicy = M.toStandardMDP.greedyPolicy M.toStandardMDP.bellmanFixedPointCB := rfl

/-- At every wealth level $w \in \mathbb{R}_+$, the Bellman argmax correspondence for $v^*$ is the
singleton $\{\sigma^*(w)\}$. -/
theorem argmaxCorrespondence_bellmanFixedPointCB_eq_singleton (M : OptimalSavingsModel)
    (w : ℝ≥0) :
    M.toStandardMDP.argmaxCorrespondence M.toStandardMDP.bellmanFixedPointCB w =
      {M.optimalPolicy w} := by
  let vstar := M.toStandardMDP.bellmanFixedPointCB
  have hopt_mem : M.optimalPolicy w ∈ M.toStandardMDP.argmaxCorrespondence vstar w := by
    refine ⟨M.optimalPolicy.mem w, ?_⟩
    have hpol := congr_arg (fun f : BoundedMeasurable ℝ≥0 ↦ f w)
      (M.toStandardMDP.policyOp_greedyPolicy vstar)
    exact hpol
  ext c
  rw [mem_singleton_iff]
  refine ⟨fun hc ↦ ?_, fun hc ↦ hc ▸ hopt_mem⟩
  by_contra hne
  have hstrict := M.strictConcaveOn_bellmanObjective M.concaveOn_bellmanFixedPointCB w
  let half : ℝ≥0 := 1 / 2
  have hhalf_pos : (0 : ℝ≥0) < half := by positivity
  have hhalf_sum : half + half = 1 := by
    apply NNReal.eq
    push_cast [half]
    ring
  have hc_Γ : c ∈ savingsΓ w := hc.1
  have hopt_Γ : M.optimalPolicy w ∈ savingsΓ w := hopt_mem.1
  have hmid_lt := hstrict.2 hc_Γ hopt_Γ hne hhalf_pos hhalf_pos hhalf_sum
  have hmid_Γ : half • c + half • M.optimalPolicy w ∈ M.toStandardMDP.Γ w :=
    (convex_Iic w) hc_Γ hopt_Γ hhalf_pos.le hhalf_pos.le hhalf_sum
  rw [M.bellmanObjective_eq_bellmanStateActionVal vstar w c, hc.2,
    M.bellmanObjective_eq_bellmanStateActionVal vstar w (M.optimalPolicy w), hopt_mem.2,
    M.bellmanObjective_eq_bellmanStateActionVal vstar w (half • c + half • M.optimalPolicy w)]
    at hmid_lt
  have hmid_le := M.toStandardMDP.bellmanStateActionVal_le_bellmanOp
    (BoundedMeasurable.ofContinuous vstar) hmid_Γ
  dsimp only [vstar] at hmid_lt hmid_le
  simp only [NNReal.smul_def, smul_eq_mul, half] at hmid_lt hmid_le
  norm_num at hmid_lt
  linarith

/-- `optimalPolicy` is optimal for `M.toStandardMDP`. -/
theorem isOptimalPolicy_optimalPolicy (M : OptimalSavingsModel) :
    M.toStandardMDP.IsOptimalPolicy M.optimalPolicy := by
  rw [StandardMDP.isOptimalPolicy_iff]
  intro w
  rw [optimalPolicy_def, M.toStandardMDP.lifetimeValue_greedy_bellmanFixedPointCB,
    BoundedMeasurable.ofContinuous_apply, M.toStandardMDP.valueFunction_eq_bellmanFixedPointCB]

/-- Every optimal policy of the optimal savings model coincides everywhere with `optimalPolicy`. -/
theorem eq_optimalPolicy_of_isOptimalPolicy (M : OptimalSavingsModel)
    {σ : FeasiblePolicy M.toStandardMDP} (hσ : M.toStandardMDP.IsOptimalPolicy σ) :
    σ = M.optimalPolicy := by
  rw [StandardMDP.isOptimalPolicy_iff] at hσ
  let vstar := M.toStandardMDP.bellmanFixedPointCB
  have hlv_eq : M.toStandardMDP.lifetimeValue σ = BoundedMeasurable.ofContinuous vstar := by
    ext y
    rw [hσ y, BoundedMeasurable.ofContinuous_apply,
      M.toStandardMDP.valueFunction_eq_bellmanFixedPointCB]
  apply FeasiblePolicy.ext
  intro w
  have hfix := congr_arg (fun f : BoundedMeasurable ℝ≥0 ↦ f w)
    (M.toStandardMDP.policyOp_lifetimeValue σ)
  rw [hlv_eq] at hfix
  have hmem : σ w ∈ M.toStandardMDP.argmaxCorrespondence vstar w := by
    refine ⟨σ.mem w, ?_⟩
    have hbell : (BoundedMeasurable.ofContinuous vstar) w =
        M.toStandardMDP.bellmanOp (BoundedMeasurable.ofContinuous vstar) w := by
      rw [BoundedMeasurable.ofContinuous_apply, ← StandardMDP.bellmanOpCB_apply,
        M.toStandardMDP.bellmanOpCB_bellmanFixedPointCB]
    exact hfix.trans hbell
  rw [M.argmaxCorrespondence_bellmanFixedPointCB_eq_singleton w, mem_singleton_iff] at hmem
  exact hmem

/-- The optimal policy of the optimal savings model is unique. -/
theorem existsUnique_optimalPolicy (M : OptimalSavingsModel) :
    ∃! σ : FeasiblePolicy M.toStandardMDP, M.toStandardMDP.IsOptimalPolicy σ :=
  ⟨M.optimalPolicy, M.isOptimalPolicy_optimalPolicy, fun _ hσ ↦
    M.eq_optimalPolicy_of_isOptimalPolicy hσ⟩

/-- The unique optimal policy $\sigma^*$ of the optimal savings model is continuous on
$\mathbb{R}_+$. -/
theorem continuous_optimalPolicy (M : OptimalSavingsModel) :
    Continuous (M.optimalPolicy : ℝ≥0 → ℝ≥0) := by
  rw [continuous_iff_isClosed]
  intro K hK
  have harg : M.toStandardMDP.argmaxCorrespondence M.toStandardMDP.bellmanFixedPointCB =
      fun w ↦ {M.optimalPolicy w} :=
    funext M.argmaxCorrespondence_bellmanFixedPointCB_eq_singleton
  rw [← SetValuedMap.preimage_singleton (M.optimalPolicy : ℝ≥0 → ℝ≥0) K, ← harg]
  exact M.toStandardMDP.isClosed_preimage_argmaxCorrespondence_of_isClosed
    M.toStandardMDP.bellmanFixedPointCB hK

/-- Under the optimal savings assumptions, the optimal policy is unique in $\Sigma$ and continuous
on $\mathbb{R}_+$. -/
theorem existsUnique_optimalPolicy_and_continuous (M : OptimalSavingsModel) :
    (∃! σ : FeasiblePolicy M.toStandardMDP, M.toStandardMDP.IsOptimalPolicy σ) ∧
      ∀ σ : FeasiblePolicy M.toStandardMDP, M.toStandardMDP.IsOptimalPolicy σ →
        Continuous (σ : ℝ≥0 → ℝ≥0) := by
  refine ⟨M.existsUnique_optimalPolicy, fun σ hσ ↦ ?_⟩
  rw [M.eq_optimalPolicy_of_isOptimalPolicy hσ]
  exact M.continuous_optimalPolicy

end OptimalSavingsModel

end OptimalSavingsModel

section PolicyGradientRollout

/-- Sample wealth trajectory $w_{i,t}$ starting from initial wealth $\bar w$ under policy map
$\hat\sigma$ and shock sequence $(\eta_{i,t}, y_{i,t})_{t \in \mathbb{N}}$. -/
@[expose] def rolloutWealth (wBar : ℝ≥0) (σHat : ℝ≥0 → ℝ≥0) (shocks : ℕ → ℝ≥0 × ℝ≥0) : ℕ → ℝ≥0
  | 0 => wBar
  | t + 1 =>
      let wt := rolloutWealth wBar σHat shocks t
      wealthNext wt (σHat wt) (shocks t).1 (shocks t).2

@[simp, grind =]
lemma rolloutWealth_zero (wBar : ℝ≥0) (σHat : ℝ≥0 → ℝ≥0) (shocks : ℕ → ℝ≥0 × ℝ≥0) :
    rolloutWealth wBar σHat shocks 0 = wBar := rfl

@[simp, grind =]
lemma rolloutWealth_succ (wBar : ℝ≥0) (σHat : ℝ≥0 → ℝ≥0) (shocks : ℕ → ℝ≥0 × ℝ≥0) (t : ℕ) :
    rolloutWealth wBar σHat shocks (t + 1) =
      wealthNext (rolloutWealth wBar σHat shocks t) (σHat (rolloutWealth wBar σHat shocks t))
        (shocks t).1 (shocks t).2 := rfl

/-- Finite-horizon Monte Carlo approximation
$\hat v_{\hat\sigma}(\bar w) = \frac{1}{N} \sum_{i=1}^N \sum_{t=0}^{T-1} \beta^t
u(\hat\sigma(w_{i,t}; \theta))$ of the lifetime value at initial wealth $\bar w$. -/
@[expose] def mcValueApprox {P : Type*} (M : OptimalSavingsModel) (N T : ℕ) (wBar : ℝ≥0)
    (σNet : P → ℝ≥0 → ℝ≥0) (shocks : Fin N → ℕ → ℝ≥0 × ℝ≥0) (θ : P) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, ∑ t ∈ Finset.range T,
    M.β ^ t * M.u (σNet θ (rolloutWealth wBar (σNet θ) (shocks i) t))

lemma mcValueApprox_def {P : Type*} (M : OptimalSavingsModel) (N T : ℕ) (wBar : ℝ≥0)
    (σNet : P → ℝ≥0 → ℝ≥0) (shocks : Fin N → ℕ → ℝ≥0 × ℝ≥0) :
    mcValueApprox M N T wBar σNet shocks = fun θ ↦
      (1 / (N : ℝ)) * ∑ i : Fin N, ∑ t ∈ Finset.range T,
        M.β ^ t * M.u (σNet θ (rolloutWealth wBar (σNet θ) (shocks i) t)) := rfl

/-- Policy-gradient episode loss
$L(\theta) = -\frac{1}{N} \sum_{i=1}^N \sum_{t=0}^{T-1} \beta^t u(\hat\sigma(w_{i,t}; \theta))$. -/
@[expose] def policyLoss {P : Type*} (M : OptimalSavingsModel) (N T : ℕ) (wBar : ℝ≥0)
    (σNet : P → ℝ≥0 → ℝ≥0) (shocks : Fin N → ℕ → ℝ≥0 × ℝ≥0) (θ : P) : ℝ :=
  -mcValueApprox M N T wBar σNet shocks θ

@[simp, grind =]
lemma policyLoss_apply {P : Type*} (M : OptimalSavingsModel) (N T : ℕ) (wBar : ℝ≥0)
    (σNet : P → ℝ≥0 → ℝ≥0) (shocks : Fin N → ℕ → ℝ≥0 × ℝ≥0) (θ : P) :
    policyLoss M N T wBar σNet shocks θ = -mcValueApprox M N T wBar σNet shocks θ := rfl

/-- Minimizing the episode loss $L(\theta)$ over a parameter set $S$ is equivalent to maximizing
the Monte Carlo lifetime value approximation $\hat v_{\hat\sigma}(\bar w)$. -/
theorem isMinOn_policyLoss_iff_isMaxOn_mcValueApprox {P : Type*} (M : OptimalSavingsModel)
    (N T : ℕ) (wBar : ℝ≥0) (σNet : P → ℝ≥0 → ℝ≥0) (shocks : Fin N → ℕ → ℝ≥0 × ℝ≥0)
    (S : Set P) (θ : P) :
    IsMinOn (policyLoss M N T wBar σNet shocks) S θ ↔
      IsMaxOn (mcValueApprox M N T wBar σNet shocks) S θ := by
  simp only [IsMinOn, IsMaxOn, IsMinFilter, IsMaxFilter, policyLoss_apply M, neg_le_neg_iff]

/-- Because consumption utility $u$ is differentiable on $(0, \infty)$, the policy loss is
differentiable at $\theta$ whenever each trajectory consumption path is differentiable at $\theta$
and strictly positive. -/
theorem differentiableAt_policyLoss {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (M : OptimalSavingsModel) (N T : ℕ) (wBar : ℝ≥0) (σNet : P → ℝ≥0 → ℝ≥0)
    (shocks : Fin N → ℕ → ℝ≥0 × ℝ≥0) {θ : P}
    (hpos : ∀ i : Fin N, ∀ t ∈ Finset.range T,
      0 < σNet θ (rolloutWealth wBar (σNet θ) (shocks i) t))
    (hdiff : ∀ i : Fin N, ∀ t ∈ Finset.range T,
      DifferentiableAt ℝ
        (fun θ' ↦ (σNet θ' (rolloutWealth wBar (σNet θ') (shocks i) t) : ℝ)) θ) :
    DifferentiableAt ℝ (policyLoss M N T wBar σNet shocks) θ := by
  refine DifferentiableAt.neg ((differentiableAt_const _).mul ?_)
  refine DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun t ht ↦ ?_
  refine (differentiableAt_const _).mul ?_
  have hc_pos : (0 : ℝ) < (σNet θ (rolloutWealth wBar (σNet θ) (shocks i) t) : ℝ) := by
    exact_mod_cast hpos i t ht
  have hu_at : DifferentiableAt ℝ M.u
      (σNet θ (rolloutWealth wBar (σNet θ) (shocks i) t) : ℝ) :=
    M.hu_diff.differentiableAt (isOpen_Ioi.mem_nhds hc_pos)
  exact hu_at.comp θ (hdiff i t ht)

end PolicyGradientRollout

section ConcreteOptimalSavingsInstance

/-- For every positive rate $r > 0$, the exponential distribution `nnrealExpMeasure r` on
$\mathbb{R}_+$ assigns strictly positive measure to every nonempty open set. -/
theorem isOpenPosMeasure_nnrealExpMeasure {r : ℝ} (hr : 0 < r) :
    (TauCeti.Probability.nnrealExpMeasure r).IsOpenPosMeasure := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  refine ⟨fun U hU hne ↦ ?_⟩
  obtain ⟨x, hxU⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  let a : ℝ := (x : ℝ)
  let b : ℝ := (x : ℝ) + ε / 2
  have ha_nonneg : 0 ≤ a := x.coe_nonneg
  have hab : a < b := by dsimp [a, b]; linarith
  have hb_nonneg : 0 ≤ b := le_trans ha_nonneg hab.le
  have hsub : Set.Ioc a b ⊆ Real.toNNReal ⁻¹' U := by
    intro t ht
    rw [mem_preimage]
    apply hball
    rw [Metric.mem_ball]
    have ht_nonneg : 0 ≤ t := le_trans ha_nonneg ht.1.le
    change |(Real.toNNReal t : ℝ) - (x : ℝ)| < ε
    rw [Real.coe_toNNReal t ht_nonneg, abs_of_pos (sub_pos.mpr ht.1)]
    dsimp [a, b] at ht
    linarith [ht.2]
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    Measure.map_apply measurable_real_toNNReal hU.measurableSet]
  have hIoc_eq : Set.Ioc a b = Set.Ioi a \ Set.Ioi b := by
    ext t
    simp [Set.mem_Ioc]
  have hlt_exp : Real.exp (-(r * b)) < Real.exp (-(r * a)) := by
    apply Real.exp_lt_exp.mpr
    nlinarith
  have hmeas_a := TauCeti.Probability.measure_Ioi_expMeasure hr a
  have hmeas_b := TauCeti.Probability.measure_Ioi_expMeasure hr b
  simp only [ha_nonneg, hb_nonneg, ↓reduceIte] at hmeas_a hmeas_b
  have hlt_meas : expMeasure r (Set.Ioi b) < expMeasure r (Set.Ioi a) := by
    rw [hmeas_a, hmeas_b]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr hlt_exp
  have hpos_Ioc : 0 < expMeasure r (Set.Ioc a b) := by
    rw [hIoc_eq, measure_sdiff (Set.Ioi_subset_Ioi hab.le) isOpen_Ioi.nullMeasurableSet
      (measure_ne_top _ _)]
    exact tsub_pos_of_lt hlt_meas
  exact (hpos_Ioc.trans_le (measure_mono hsub)).ne'

/-- Bounded smooth strictly concave exponential utility $u(x) = 1 - e^{-x}$. -/
@[expose] def expUtility (x : ℝ) : ℝ :=
  1 - Real.exp (-x)

@[simp, grind =]
lemma expUtility_apply (x : ℝ) : expUtility x = 1 - Real.exp (-x) := rfl

lemma hasDerivAt_expUtility (x : ℝ) :
    HasDerivAt expUtility (Real.exp (-x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id x).neg
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x h1
  have h3 : HasDerivAt expUtility (0 - Real.exp (-x) * (-1)) x :=
    (hasDerivAt_const x (1 : ℝ)).sub h2
  convert h3 using 1
  ring

lemma strictConcaveOn_expUtility : StrictConcaveOn ℝ (Set.Ici 0) expUtility := by
  have hcont : Continuous expUtility := by
    unfold expUtility
    fun_prop
  have hderiv : deriv expUtility = fun x ↦ Real.exp (-x) := by
    ext x
    exact (hasDerivAt_expUtility x).deriv
  have hanti : StrictAnti (deriv expUtility) := by
    rw [hderiv]
    intro x y hxy
    exact Real.exp_lt_exp.mpr (neg_lt_neg hxy)
  exact (hanti.strictConcaveOn_univ_of_deriv hcont).subset (subset_univ _) (convex_Ici 0)

lemma abs_expUtility_le_one (c : ℝ≥0) : |expUtility c| ≤ 1 := by
  rw [expUtility_apply]
  have h1 : 0 < Real.exp (-(c : ℝ)) := Real.exp_pos _
  have h2 : Real.exp (-(c : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr c.coe_nonneg)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Concrete non-vacuous `OptimalSavingsModel` with $\beta = 1/2$, exponential utility
$u(x) = 1 - e^{-x}$, and unit-rate exponential return and income shock distributions on
$\mathbb{R}_+$. -/
def optimalSavingsExpModel : OptimalSavingsModel where
  β := 1 / 2
  hβ_pos := by norm_num
  hβ_lt := by norm_num
  u := expUtility
  hu_cont := (by unfold expUtility; fun_prop : Continuous expUtility).continuousOn
  hu_diff := fun x _ ↦ (hasDerivAt_expUtility x).differentiableAt.differentiableWithinAt
  hu_strictConcave := strictConcaveOn_expUtility
  hu_bdd := ⟨1, abs_expUtility_le_one⟩
  ψ := TauCeti.Probability.nnrealExpMeasure 1
  hψ_prob := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  hψ_supp := isOpenPosMeasure_nnrealExpMeasure zero_lt_one
  φ := TauCeti.Probability.nnrealExpMeasure 1
  hφ_prob := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  hφ_supp := isOpenPosMeasure_nnrealExpMeasure zero_lt_one

/-- Verification that `optimalSavingsExpModel` has an open-set-irreducible kernel for every
feasible policy and a unique, continuous optimal policy on $\mathbb{R}_+$. -/
theorem optimalSavingsExpModel_properties :
    (∀ σ : FeasiblePolicy optimalSavingsExpModel.toStandardMDP,
      IsOpenSetIrreducible (optimalSavingsExpModel.toStandardMDP.kernelPolicy σ)) ∧
    (∃! σ : FeasiblePolicy optimalSavingsExpModel.toStandardMDP,
      optimalSavingsExpModel.toStandardMDP.IsOptimalPolicy σ) ∧
    Continuous (optimalSavingsExpModel.optimalPolicy : ℝ≥0 → ℝ≥0) :=
  ⟨optimalSavingsExpModel.isOpenSetIrreducible_kernelPolicy,
    optimalSavingsExpModel.existsUnique_optimalPolicy,
    optimalSavingsExpModel.continuous_optimalPolicy⟩

end ConcreteOptimalSavingsInstance

section ReducibleSavings

/-- Bounded-shock optimal savings model on state space $\mathbb{R}_+$ where return shocks lie in
$[\underline{\eta}, \overline{\eta}]$ with $0 < \underline{\eta} < \overline{\eta} < 1$ and labor
income shocks lie in $[\underline{y}, \overline{y}]$ with $0 \le \underline{y} < \overline{y}$. -/
structure ReducibleSavingsModel where
  /-- Discount factor $\beta \in (0, 1)$. -/
  β : ℝ
  /-- Positivity of the discount factor. -/
  hβ_pos : 0 < β
  /-- Discount factor strictly below $1$. -/
  hβ_lt : β < 1
  /-- Consumption utility function $u$. -/
  u : ℝ → ℝ
  /-- Continuity of $u$ on $\mathbb{R}_+ = [0, \infty)$. -/
  hu_cont : ContinuousOn u (Set.Ici 0)
  /-- Differentiability of $u$ on $(0, \infty)$. -/
  hu_diff : DifferentiableOn ℝ u (Set.Ioi 0)
  /-- Strict concavity of $u$ on $\mathbb{R}_+ = [0, \infty)$. -/
  hu_strictConcave : StrictConcaveOn ℝ (Set.Ici 0) u
  /-- Uniform reward bound on $\mathbb{R}_+$. -/
  hu_bdd : ∃ C : ℝ, ∀ c : ℝ≥0, |u c| ≤ C
  /-- Lower bound $\underline{\eta}$ on gross return shocks. -/
  ηLow : ℝ≥0
  /-- Upper bound $\overline{\eta}$ on gross return shocks. -/
  ηHigh : ℝ≥0
  /-- Strict positivity $0 < \underline{\eta}$. -/
  hη_low_pos : 0 < ηLow
  /-- Non-degenerate return interval $\underline{\eta} < \overline{\eta}$. -/
  hη_lt : ηLow < ηHigh
  /-- Contractive upper return bound $\overline{\eta} < 1$. -/
  hη_lt_one : ηHigh < 1
  /-- Lower bound $\underline{y}$ on labor income shocks. -/
  yLow : ℝ≥0
  /-- Upper bound $\overline{y}$ on labor income shocks. -/
  yHigh : ℝ≥0
  /-- Non-degenerate labor income interval $\underline{y} < \overline{y}$. -/
  hy_lt : yLow < yHigh
  /-- Return shock distribution $\psi$ on $\mathbb{R}_+$. -/
  ψ : Measure ℝ≥0
  /-- Return shock distribution $\psi$ is a probability measure. -/
  hψ_prob : IsProbabilityMeasure ψ
  /-- Return shocks lie almost surely in $[\underline{\eta}, \overline{\eta}]$. -/
  hψ_supp : ψ (Set.Icc ηLow ηHigh)ᶜ = 0
  /-- Labor income shock distribution $\phi$ on $\mathbb{R}_+$. -/
  φ : Measure ℝ≥0
  /-- Labor income shock distribution $\phi$ is a probability measure. -/
  hφ_prob : IsProbabilityMeasure φ
  /-- Labor income shocks lie almost surely in $[\underline{y}, \overline{y}]$. -/
  hφ_supp : φ (Set.Icc yLow yHigh)ᶜ = 0

namespace ReducibleSavingsModel

/-- Canonical `StandardMDP ℝ≥0 ℝ≥0` on state space $\mathbb{R}_+$ associated with a
`ReducibleSavingsModel`. -/
@[expose] def toStandardMDP (M : ReducibleSavingsModel) : StandardMDP ℝ≥0 ℝ≥0 where
  β := M.β
  hβ_pos := M.hβ_pos
  hβ_lt := M.hβ_lt
  Γ := savingsΓ
  hΓ_nonempty := savingsΓ_nonempty
  hΓ_compact := savingsΓ_isCompact
  hΓ_uhc := upperHemicontinuous_savingsΓ
  hΓ_lhc := lowerHemicontinuous_savingsΓ
  r _ c := M.u c
  hr_bdd := by
    obtain ⟨C, hC⟩ := M.hu_bdd
    exact ⟨C, fun _ c _ ↦ hC c⟩
  hr_cont := by
    have hcont : Continuous (fun q : ℝ≥0 × ℝ≥0 ↦ M.u q.2) :=
      M.hu_cont.comp_continuous (NNReal.continuous_coe.comp continuous_snd) fun q ↦ q.2.coe_nonneg
    exact hcont.continuousOn
  P := savingsKernel M.ψ M.φ
  hP_prob w c _ := by
    have := M.hψ_prob
    have := M.hφ_prob
    exact isProbabilityMeasure_savingsKernel M.ψ M.φ w c
  hP_meas B hB := by
    have := M.hψ_prob
    have := M.hφ_prob
    exact measurable_savingsKernel_apply M.ψ M.φ hB
  hP_feller v := by
    have := M.hψ_prob
    have := M.hφ_prob
    exact (continuous_integral_savingsKernel M.ψ M.φ v).continuousOn

@[simp, grind =]
lemma toStandardMDP_P (M : ReducibleSavingsModel) (w c : ℝ≥0) :
    M.toStandardMDP.P w c = savingsKernel M.ψ M.φ w c := rfl

/-- Zero-consumption upper-bound wealth law of motion $w \mapsto \overline{\eta} w + \overline{y}$.
-/
@[expose] def upperStep (M : ReducibleSavingsModel) (w : ℝ≥0) : ℝ≥0 :=
  M.ηHigh * w + M.yHigh

lemma upperStep_def (M : ReducibleSavingsModel) :
    M.upperStep = fun w ↦ M.ηHigh * w + M.yHigh := rfl

@[simp, grind =]
lemma upperStep_apply (M : ReducibleSavingsModel) (w : ℝ≥0) :
    M.upperStep w = M.ηHigh * w + M.yHigh := rfl

/-- Monotonicity of the upper-bound wealth map $w \mapsto \overline{\eta} w + \overline{y}$. -/
lemma monotone_upperStep (M : ReducibleSavingsModel) : Monotone M.upperStep := by
  intro w₁ w₂ hw
  exact add_le_add_left (mul_le_mul_of_nonneg_left hw zero_le) M.yHigh

/-- Steady state $\overline{y} / (1 - \overline{\eta})$ of the upper-bound wealth law of motion. -/
@[expose] def steadyStateBound (M : ReducibleSavingsModel) : ℝ≥0 :=
  M.yHigh / (1 - M.ηHigh)

lemma steadyStateBound_def (M : ReducibleSavingsModel) :
    M.steadyStateBound = M.yHigh / (1 - M.ηHigh) := rfl

/-- Fixed-point identity $\overline{\eta} w_{\mathrm{ss}} + \overline{y} = w_{\mathrm{ss}}$ for the
upper steady state $w_{\mathrm{ss}} = \overline{y} / (1 - \overline{\eta})$. -/
lemma upperStep_steadyStateBound (M : ReducibleSavingsModel) :
    M.upperStep M.steadyStateBound = M.steadyStateBound := by
  have hlt : (M.ηHigh : ℝ) < 1 := by exact_mod_cast M.hη_lt_one
  have hsub_ne : (1 : ℝ) - M.ηHigh ≠ 0 := sub_ne_zero.mpr hlt.ne'
  apply NNReal.eq
  simp only [upperStep_apply, steadyStateBound_def, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_div, NNReal.coe_sub M.hη_lt_one.le, NNReal.coe_one]
  field_simp [hsub_ne]
  ring

/-- Explicit $n$-step iterate formula
$\mathrm{upperStep}^n(w_0) = \overline{\eta}^n w_0 + \overline{y}\frac{1 - \overline{\eta}^n}
{1 - \overline{\eta}}$. -/
theorem upperStep_iterate_eq (M : ReducibleSavingsModel) (w₀ : ℝ≥0) (n : ℕ) :
    ((M.upperStep^[n] w₀ : ℝ≥0) : ℝ) =
      (M.ηHigh : ℝ) ^ n * (w₀ : ℝ) +
        (M.yHigh : ℝ) * ((1 - (M.ηHigh : ℝ) ^ n) / (1 - (M.ηHigh : ℝ))) := by
  have hlt : (M.ηHigh : ℝ) < 1 := by exact_mod_cast M.hη_lt_one
  have hsub_ne : (1 : ℝ) - M.ηHigh ≠ 0 := sub_ne_zero.mpr hlt.ne'
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', upperStep_apply, NNReal.coe_add, NNReal.coe_mul, ih]
    field_simp [hsub_ne]
    ring

/-- Any initial wealth $w_0 \le \overline{y} / (1 - \overline{\eta})$ remains bounded above by
$\overline{y} / (1 - \overline{\eta})$ under all iterates of `upperStep`. -/
lemma upperStep_iterate_le_steadyStateBound (M : ReducibleSavingsModel) {w₀ : ℝ≥0}
    (hw₀ : w₀ ≤ M.steadyStateBound) (n : ℕ) :
    M.upperStep^[n] w₀ ≤ M.steadyStateBound := by
  induction n with
  | zero => exact hw₀
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc M.upperStep (M.upperStep^[n] w₀)
        ≤ M.upperStep M.steadyStateBound := M.monotone_upperStep ih
      _ = M.steadyStateBound := M.upperStep_steadyStateBound

/-- Every initial wealth $w_0 \in \mathbb{R}_+$ satisfies
$\mathrm{upperStep}^n(w_0) \le w_0 + \overline{y} / (1 - \overline{\eta})$ for all $n \in
\mathbb{N}$. -/
lemma upperStep_iterate_le_add_steadyStateBound (M : ReducibleSavingsModel) (w₀ : ℝ≥0) (n : ℕ) :
    M.upperStep^[n] w₀ ≤ w₀ + M.steadyStateBound := by
  have hstep : M.upperStep (w₀ + M.steadyStateBound) ≤ w₀ + M.steadyStateBound := by
    calc M.upperStep (w₀ + M.steadyStateBound)
        = M.ηHigh * w₀ + M.upperStep M.steadyStateBound := by
          simp only [upperStep_apply]
          ring
      _ = M.ηHigh * w₀ + M.steadyStateBound := by rw [M.upperStep_steadyStateBound]
      _ ≤ 1 * w₀ + M.steadyStateBound :=
          add_le_add_left (mul_le_mul_of_nonneg_right M.hη_lt_one.le zero_le) _
      _ = w₀ + M.steadyStateBound := by rw [one_mul]
  induction n with
  | zero => exact le_add_of_nonneg_right zero_le
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (M.monotone_upperStep ih).trans hstep

private lemma kernelPolicy_Ioi_upperStep_eq_zero (M : ReducibleSavingsModel)
    (σ : FeasiblePolicy M.toStandardMDP) (w : ℝ≥0) :
    (M.toStandardMDP.kernelPolicy σ w) (Set.Ioi (M.upperStep w)) = 0 := by
  have := M.hψ_prob
  have := M.hφ_prob
  rw [StandardMDP.kernelPolicy_apply, toStandardMDP_P,
    savingsKernel_apply M.ψ M.φ w (σ w) isOpen_Ioi.measurableSet]
  have hsub : {p : ℝ≥0 × ℝ≥0 | wealthNext w (σ w) p.1 p.2 ∈ Set.Ioi (M.upperStep w)} ⊆
      (Set.Icc M.ηLow M.ηHigh)ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (Set.Icc M.yLow M.yHigh)ᶜ := by
    intro p hp
    rw [mem_ofPred_eq, mem_Ioi] at hp
    by_contra hnot
    rw [mem_union, not_or] at hnot
    have hp1 : p.1 ∈ Set.Icc M.ηLow M.ηHigh := by
      by_contra hc1
      exact hnot.1 ⟨hc1, trivial⟩
    have hp2 : p.2 ∈ Set.Icc M.yLow M.yHigh := by
      by_contra hc2
      exact hnot.2 ⟨trivial, hc2⟩
    have hle1 : p.1 * (w - σ w) ≤ M.ηHigh * w :=
      mul_le_mul hp1.2 tsub_le_self zero_le zero_le
    have hle : wealthNext w (σ w) p.1 p.2 ≤ M.upperStep w :=
      add_le_add hle1 hp2.2
    exact not_lt_of_ge hle hp
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [Measure.prod_prod, M.hψ_supp, zero_mul]
  · rw [Measure.prod_prod, M.hφ_supp, mul_zero]

/-- For every feasible policy $\sigma$ and initial wealth $w_0 \in \mathbb{R}_+$, the $n$-step
transition distribution $P_\sigma^n(w_0, \cdot)$ assigns zero probability to
$(\mathrm{upperStep}^n(w_0), \infty)$. -/
theorem kernelPolicy_pow_Ioi_upperStep_iterate_eq_zero (M : ReducibleSavingsModel)
    (σ : FeasiblePolicy M.toStandardMDP) (n : ℕ) (w₀ : ℝ≥0) :
    ((M.toStandardMDP.kernelPolicy σ ^ n) w₀) (Set.Ioi (M.upperStep^[n] w₀)) = 0 := by
  let Q := M.toStandardMDP.kernelPolicy σ
  induction n generalizing w₀ with
  | zero =>
    change (Kernel.id w₀) (Set.Ioi (M.upperStep^[0] w₀)) = 0
    rw [Kernel.id_apply, Measure.dirac_apply' _ isOpen_Ioi.measurableSet]
    simp
  | succ n ih =>
    change (((Q ^ n) ∘ₖ Q) w₀) (Set.Ioi (M.upperStep^[n + 1] w₀)) = 0
    rw [Kernel.comp_apply' _ _ _ isOpen_Ioi.measurableSet]
    have hae_le : ∀ᵐ w₁ ∂(Q w₀), w₁ ≤ M.upperStep w₀ := by
      rw [ae_iff]
      have hcompl : {w₁ : ℝ≥0 | ¬ w₁ ≤ M.upperStep w₀} = Set.Ioi (M.upperStep w₀) := by
        ext w₁
        simp
      rw [hcompl]
      exact M.kernelPolicy_Ioi_upperStep_eq_zero σ w₀
    have hae_zero : ∀ᵐ w₁ ∂(Q w₀),
        ((Q ^ n) w₁) (Set.Ioi (M.upperStep^[n + 1] w₀)) = 0 := by
      filter_upwards [hae_le] with w₁ hw₁
      rw [Function.iterate_succ_apply]
      have hmono : M.upperStep^[n] w₁ ≤ M.upperStep^[n] (M.upperStep w₀) :=
        (M.monotone_upperStep.iterate n) hw₁
      exact measure_mono_null (Set.Ioi_subset_Ioi hmono) (ih w₁)
    rw [lintegral_congr_ae hae_zero, lintegral_zero]

/-- States strictly above the upper steady state $\overline{y} / (1 - \overline{\eta})$ are not
$P_\sigma$-reachable from any state $w_0 \le \overline{y} / (1 - \overline{\eta})$. -/
theorem not_isReachable_above_steadyState (M : ReducibleSavingsModel)
    (σ : FeasiblePolicy M.toStandardMDP) {w₀ y : ℝ≥0}
    (hw₀ : w₀ ≤ M.steadyStateBound) (hy : M.steadyStateBound < y) :
    ¬ IsReachable (M.toStandardMDP.kernelPolicy σ) w₀ y := by
  rw [isReachable_def]
  push Not
  refine ⟨Set.Ioi M.steadyStateBound, isOpen_Ioi, hy, fun n ↦ ?_⟩
  have hsub : Set.Ioi M.steadyStateBound ⊆ Set.Ioi (M.upperStep^[n] w₀) :=
    Set.Ioi_subset_Ioi (M.upperStep_iterate_le_steadyStateBound hw₀ n)
  exact nonpos_iff_eq_zero.mpr
    (measure_mono_null hsub (M.kernelPolicy_pow_Ioi_upperStep_iterate_eq_zero σ n w₀))

/-- For any feasible policy $\sigma \in \Sigma$, the bounded-shock transition kernel $P_\sigma$ is
not weakly irreducible on $\mathbb{R}_+$. -/
theorem not_isWeaklyIrreducible_kernelPolicy (M : ReducibleSavingsModel)
    (σ : FeasiblePolicy M.toStandardMDP) :
    ¬ IsWeaklyIrreducible (M.toStandardMDP.kernelPolicy σ) := by
  rw [isWeaklyIrreducible_def]
  rintro ⟨π, hπ_open, hπ_irr⟩
  rw [isMeasureIrreducible_def] at hπ_irr
  let B : Set ℝ≥0 := Set.Ioi M.steadyStateBound
  have hB_open : IsOpen B := isOpen_Ioi
  have hB_ne : B.Nonempty := ⟨M.steadyStateBound + 1, lt_add_of_pos_right _ zero_lt_one⟩
  obtain ⟨n, hn_pos⟩ := hπ_irr 0 B hB_open.measurableSet (hπ_open B hB_open hB_ne)
  have hsub : B ⊆ Set.Ioi (M.upperStep^[n] 0) :=
    Set.Ioi_subset_Ioi (M.upperStep_iterate_le_steadyStateBound zero_le n)
  have hzero : ((M.toStandardMDP.kernelPolicy σ ^ n) 0) B = 0 :=
    measure_mono_null hsub (M.kernelPolicy_pow_Ioi_upperStep_iterate_eq_zero σ n 0)
  exact hn_pos.ne' hzero

/-- For any feasible policy $\sigma \in \Sigma$, the bounded-shock transition kernel $P_\sigma$ is
not open set irreducible on $\mathbb{R}_+$. -/
theorem not_isOpenSetIrreducible_kernelPolicy (M : ReducibleSavingsModel)
    (σ : FeasiblePolicy M.toStandardMDP) :
    ¬ IsOpenSetIrreducible (M.toStandardMDP.kernelPolicy σ) := by
  rw [isOpenSetIrreducible_iff]
  intro hall
  exact M.not_isReachable_above_steadyState σ zero_le
    (lt_add_of_pos_right M.steadyStateBound zero_lt_one) (hall 0 (M.steadyStateBound + 1))

/-- For any feasible policy $\sigma \in \Sigma$ of the bounded-shock optimal savings MDP on
$\mathbb{R}_+$, the transition kernel $P_\sigma$ is neither weakly irreducible nor open set
irreducible. -/
theorem reducibleSavings_not_irreducible (M : ReducibleSavingsModel)
    (σ : FeasiblePolicy M.toStandardMDP) :
    ¬ IsWeaklyIrreducible (M.toStandardMDP.kernelPolicy σ) ∧
      ¬ IsOpenSetIrreducible (M.toStandardMDP.kernelPolicy σ) :=
  ⟨M.not_isWeaklyIrreducible_kernelPolicy σ, M.not_isOpenSetIrreducible_kernelPolicy σ⟩

end ReducibleSavingsModel

/-- Uniform probability distribution on $[a, b] \subseteq \mathbb{R}_+$ for $a < b$. -/
@[expose] def nnrealUniformMeasure (a b : ℝ≥0) : Measure ℝ≥0 :=
  (TauCeti.Probability.uniformMeasure (a : ℝ) (b : ℝ)).map Real.toNNReal

lemma nnrealUniformMeasure_def (a b : ℝ≥0) :
    nnrealUniformMeasure a b =
      (TauCeti.Probability.uniformMeasure (a : ℝ) (b : ℝ)).map Real.toNNReal := rfl

lemma isProbabilityMeasure_nnrealUniformMeasure {a b : ℝ≥0} (hab : a < b) :
    IsProbabilityMeasure (nnrealUniformMeasure a b) := by
  have hab_real : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab_real
  exact (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr this

lemma nnrealUniformMeasure_compl_Icc_eq_zero (a b : ℝ≥0) :
    nnrealUniformMeasure a b (Set.Icc a b)ᶜ = 0 := by
  rw [nnrealUniformMeasure_def,
    Measure.map_apply measurable_real_toNNReal isClosed_Icc.isOpen_compl.measurableSet]
  have hae := TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := (a : ℝ)) (b := (b : ℝ))
  rw [ae_iff] at hae
  refine measure_mono_null (fun x hx ↦ ?_) hae
  intro hx_mem
  apply hx
  rw [mem_Icc]
  have hx_nonneg : 0 ≤ x := le_trans a.coe_nonneg hx_mem.1.le
  refine ⟨?_, ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal x hx_nonneg]
    exact hx_mem.1.le
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal x hx_nonneg]
    exact hx_mem.2

/-- Concrete reducible optimal savings benchmark with uniform return shocks on $[0.5, 0.8]$ and
uniform labor income shocks on $[1, 8]$ on state space $\mathbb{R}_+$. -/
def reducibleBenchmarkModel : ReducibleSavingsModel where
  β := 1 / 2
  hβ_pos := by norm_num
  hβ_lt := by norm_num
  u := expUtility
  hu_cont := (by unfold expUtility; fun_prop : Continuous expUtility).continuousOn
  hu_diff := fun x _ ↦ (hasDerivAt_expUtility x).differentiableAt.differentiableWithinAt
  hu_strictConcave := strictConcaveOn_expUtility
  hu_bdd := ⟨1, abs_expUtility_le_one⟩
  ηLow := 1 / 2
  ηHigh := 4 / 5
  hη_low_pos := by positivity
  hη_lt := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num
  hη_lt_one := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num
  yLow := 1
  yHigh := 8
  hy_lt := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num
  ψ := nnrealUniformMeasure (1 / 2) (4 / 5)
  hψ_prob := isProbabilityMeasure_nnrealUniformMeasure (by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num)
  hψ_supp := nnrealUniformMeasure_compl_Icc_eq_zero (1 / 2) (4 / 5)
  φ := nnrealUniformMeasure 1 8
  hφ_prob := isProbabilityMeasure_nnrealUniformMeasure (by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num)
  hφ_supp := nnrealUniformMeasure_compl_Icc_eq_zero 1 8

/-- Every feasible policy of the $[0.5, 0.8] \times [1, 8]$ uniform benchmark model on
$\mathbb{R}_+$ induces a transition kernel that is neither weakly irreducible nor open set
irreducible. -/
theorem reducibleBenchmarkModel_not_irreducible
    (σ : FeasiblePolicy reducibleBenchmarkModel.toStandardMDP) :
    ¬ IsWeaklyIrreducible (reducibleBenchmarkModel.toStandardMDP.kernelPolicy σ) ∧
      ¬ IsOpenSetIrreducible (reducibleBenchmarkModel.toStandardMDP.kernelPolicy σ) :=
  reducibleBenchmarkModel.reducibleSavings_not_irreducible σ

end ReducibleSavings

end Papers.arxiv_2411_11062
