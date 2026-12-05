module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Shapiro, Yan Li,
   "Distributionally robust stochastic optimal control", arXiv:2406.05648,
   https://arxiv.org/abs/2406.05648. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Papers.arxiv_2406_05648.DynamicEquations
public import Papers.arxiv_2406_05648.RiskFoundations

import Mathlib.Topology.Compactness.Compact
import TauCeti.MeasureTheory.MeasurableSpace.Selection

/-!
# Dynamic Game Verification, Nested Risk Formulation, and Stagewise Independence

Dynamic game trajectories and Bellman verification for distributionally robust stochastic optimal
control, history-only trajectory reduction, non-necessity of stagewise Bellman optimality, nested
risk-averse dynamic programming equivalence, and stagewise-independent static product ambiguity
bounds (`arXiv:2406.05648`), formalized under standard Lean axioms.

## Main declarations

- `NaturePolicy`, `NaturePolicy.IsAdmissible`, `NaturePolicy.toKernel`, `prefixNatureLaw`,
  `jointNatureLaw`, `pureGameExpectedCost`, `pureGameValue`,
  `pureGameValue_eq_pureValueFun_and_bellmanOptimal_isMinOn`.
- `pureValueFun_historyOnly`, `exists_counterexample_rem_opt_bellman_not_necessary`.
- `nestedOneStepRisk`, `nestedSuffixRisk`, `nestedCompositeRisk`, `nestedProblemValue`,
  `nestedRisk_eq_pureValueFun_and_bellmanOptimal_isMinOn`.
- `IsStagewiseIndependentAmbiguity`, `isContinuousAmbiguity_of_stagewiseIndependent`,
  `valueFun_history_indep_and_exists_markov_optimal_of_stagewiseIndependent`,
  `productAmbiguitySet`, `staticProductRobustValue`, `staticProductRobustValue_le_pureValueFun`.

## Source correspondence

- `\eqref{histor}`, `\eqref{gamesoc}`, `\label{pr-cont2}`: `NaturePolicy`, `jointNatureLaw`,
  `pureGameExpectedCost`, `pureGameValue`,
  `pureGameValue_eq_pureValueFun_and_bellmanOptimal_isMinOn`.
- `\label{rem-law}`: `pureValueFun_historyOnly`.
- `\label{rem-opt}`: `exists_counterexample_rem_opt_bellman_not_necessary`.
- `\eqref{mapnest}`, `\eqref{nestedrisk}`, `\eqref{drsoc}`: `nestedOneStepRisk`,
  `nestedSuffixRisk`, `nestedCompositeRisk`, `nestedProblemValue`,
  `nestedRisk_eq_pureValueFun_and_bellmanOptimal_isMinOn`.
- `\eqref{depen-1-stage}`, `\eqref{stat}`, `\eqref{cp}`: `IsStagewiseIndependentAmbiguity`,
  `isContinuousAmbiguity_of_stagewiseIndependent`,
  `valueFun_history_indep_and_exists_markov_optimal_of_stagewiseIndependent`,
  `productAmbiguitySet`, `staticProductRobustValue`, `staticProductRobustValue_le_pureValueFun`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2406_05648

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal

/-! ### Nature Policies, Recursive Kernel Composition, and Game Verification -/

namespace StochasticControlProblem

variable {T : ℕ} (P : StochasticControlProblem T)

/-- A Borel-measurable non-anticipative policy $\gamma = (\gamma_1, \ldots, \gamma_T)$ of Nature
selecting at each stage `t` a Borel probability measure $\gamma_t(\xi_{[t-1]}) \in
\mathcal{P}(\Xi_t)$ based on the disturbance history $\xi_{[t-1]}$. -/
structure NaturePolicy where
  /-- Stagewise Borel probability measure selected by Nature given past disturbances. -/
  choose : ∀ t : Fin T, P.DistHistory t.castSucc → ProbabilityMeasure (P.DistElem t)
  /-- Borel measurability of Nature's stagewise kernel. -/
  measurable_choose : ∀ t : Fin T, Measurable (choose t)

namespace NaturePolicy

variable {P}

instance : CoeFun P.NaturePolicy (fun _ ↦ ∀ t : Fin T, P.DistHistory t.castSucc →
    ProbabilityMeasure (P.DistElem t)) := ⟨NaturePolicy.choose⟩

/-- Admissibility $\gamma \in \Gamma$: at every stage `t` and history $\xi_{[t-1]}$,
$\gamma_t(\xi_{[t-1]}) \in \mathcal{P}_t^{\xi_{[t-1]}} = \mathbb{M}_t(\xi_{[t-1]})$. -/
def IsAdmissible (M : P.AmbiguityMultifunction) (γ : P.NaturePolicy) : Prop :=
  ∀ (t : Fin T) (h : P.DistHistory t.castSucc), γ t h ∈ M t h

/-- View stage `t` of a Nature policy `γ` as a Markov kernel from $\Xi_{[t-1]}$ to $\Xi_t$. -/
noncomputable def toKernel (γ : P.NaturePolicy) (t : Fin T) :
    ProbabilityTheory.Kernel (P.DistHistory t.castSucc) (P.DistElem t) where
  toFun h := (γ t h : Measure (P.DistElem t))
  measurable' := measurable_subtype_coe.comp (γ.measurable_choose t)

instance instIsMarkovKernelToKernel (γ : P.NaturePolicy) (t : Fin T) :
    ProbabilityTheory.IsMarkovKernel (γ.toKernel t) :=
  ⟨fun h ↦ (γ t h).prop⟩

end NaturePolicy

/-- Prefix disturbance law $\mathbb{P}^{\gamma}_{[k]}$ on $\Xi_{[k]}$ induced recursively by
Nature's policy $\gamma$ starting from the degenerate empty-history distribution. -/
noncomputable def prefixNatureLaw (γ : P.NaturePolicy) :
    ∀ k : Fin (T + 1), ProbabilityMeasure (P.DistHistory k) :=
  Fin.induction
    ⟨Measure.dirac P.emptyHistory, Measure.dirac.isProbabilityMeasure⟩
    fun t Pprev ↦
      ⟨((Pprev : Measure (P.DistHistory t.castSucc)) ⊗ₘ γ.toKernel t).map
        (P.appendHistoryMeasurableEquiv t),
        (Measure.isProbabilityMeasure_map_iff
          (P.appendHistoryMeasurableEquiv t).measurable.aemeasurable).mpr inferInstance⟩

/-- Joint probability law $\mathbb{P}^{\gamma}$ on full disturbance histories $\Xi_{[T]}$ induced
by Nature's policy $\gamma$. -/
noncomputable def jointNatureLaw (γ : P.NaturePolicy) :
    ProbabilityMeasure (P.DistHistory (Fin.last T)) :=
  P.prefixNatureLaw γ (Fin.last T)

/-- Expected total cost $\mathbb{E}^{\pi, \gamma}[\sum_{t=1}^T f_t(x_t, u_t, \xi_t) +
f_{T+1}(x_{T+1})]$ under pure controller policy $\pi \in \Pi$ and Nature policy $\gamma \in \Gamma$.
-/
noncomputable def pureGameExpectedCost (π : P.PurePolicy) (γ : P.NaturePolicy)
    (x₁ : P.StateSpace 0) : ℝ :=
  P.riskNeutralExpectedCost π x₁ (P.jointNatureLaw γ)

/-- Min-max distributionally robust game value
$\inf_{\pi \in \Pi} \sup_{\gamma \in \Gamma} \mathbb{E}^{\pi, \gamma}[Z^\pi]$ for pure controller
policies and admissible Nature policies. -/
noncomputable def pureGameValue (M : P.AmbiguityMultifunction) (x₁ : P.StateSpace 0) : ℝ :=
  sInf ((fun π : P.PurePolicy ↦
    sSup ((fun γ : P.NaturePolicy ↦ P.pureGameExpectedCost π γ x₁) ''
      {γ | γ.IsAdmissible M})) '' Set.univ)

end StochasticControlProblem

section GameVerification

open StochasticControlProblem

@[simp] lemma prefixNatureLaw_zero {T : ℕ} (P : StochasticControlProblem T) (γ : P.NaturePolicy) :
    P.prefixNatureLaw γ 0 = ⟨Measure.dirac P.emptyHistory, Measure.dirac.isProbabilityMeasure⟩ := by
  simp only [prefixNatureLaw]
  exact Fin.induction_zero _ _

@[simp] lemma prefixNatureLaw_succ {T : ℕ} (P : StochasticControlProblem T) (γ : P.NaturePolicy)
    (t : Fin T) :
    (P.prefixNatureLaw γ t.succ : Measure (P.DistHistory t.succ)) =
      ((P.prefixNatureLaw γ t.castSucc : Measure (P.DistHistory t.castSucc)) ⊗ₘ
        γ.toKernel t).map (P.appendHistoryMeasurableEquiv t) := by
  simp only [prefixNatureLaw]; rfl

private lemma bddAbove_pureStageExp_univ {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (t : Fin T) (x : P.StateSpace t.castSucc)
    (h : P.DistHistory t.castSucc) (u : P.CtrlElem t) :
    BddAbove ((fun Pt : ProbabilityMeasure (P.DistElem t) ↦
      P.pureStageExp M t x h u Pt) '' Set.univ) := by
  have : CompactSpace (P.DistElem t) := hP.compactSpace_distElem t
  have : CompactSpace (ProbabilityMeasure (P.DistElem t)) :=
    compactSpace_probabilityMeasure (P.DistElem t)
  have h1 : Continuous (fun ξ : P.DistElem t ↦ (x, u.1, ξ.1)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_subtype_val)
  have hg := ((hP.continuous_stageCost t).comp h1).add ((continuous_pureValueFun hP hM t.succ).comp
    (((hP.continuous_transition t).comp h1).prodMk
      ((P.continuous_appendHistory t).comp ((continuous_const (y := h)).prodMk continuous_id))))
  have hc : Continuous (fun Pt : ProbabilityMeasure (P.DistElem t) ↦
      P.pureStageExp M t x h u Pt) :=
    (continuous_integral_parametric
      (hg.comp (continuous_snd : Continuous (fun p : Unit × P.DistElem t ↦ p.2)))).comp
      (continuous_id.prodMk (continuous_const (y := ())))
  exact (isCompact_univ.image hc).bddAbove

private lemma bddAbove_pureStageExp {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (t : Fin T) (x : P.StateSpace t.castSucc)
    (h : P.DistHistory t.castSucc) (u : P.CtrlElem t) :
    BddAbove ((fun Pt : ProbabilityMeasure (P.DistElem t) ↦
      P.pureStageExp M t x h u Pt) '' M t h) :=
  (bddAbove_pureStageExp_univ hP hM t x h u).mono (image_mono (subset_univ _))

private def reachableStateSet {T : ℕ} (P : StochasticControlProblem T) (x₁ : P.StateSpace 0) :
    ∀ k : Fin (T + 1), Set (P.StateSpace k) :=
  Fin.induction {x₁} fun t K ↦
    (fun q : P.StateSpace t.castSucc × P.CtrlSpace t × P.DistSpace t ↦
      P.transition t q.1 q.2.1 q.2.2) '' (K ×ˢ (P.ctrlSet t ×ˢ P.distSet t))

private lemma isCompact_reachableStateSet {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) (x₁ : P.StateSpace 0) (k : Fin (T + 1)) :
    IsCompact (reachableStateSet P x₁ k) := by
  induction k using Fin.induction with
  | zero => simp [reachableStateSet]
  | succ t ih =>
      simp only [reachableStateSet, Fin.induction_succ]
      exact (ih.prod ((hP.isCompact_ctrlSet t).prod (hP.isCompact_distSet t))).image
        (hP.continuous_transition t)

private lemma rolloutState_mem_reachableStateSet {T : ℕ} {P : StochasticControlProblem T}
    (π : P.PurePolicy) (x₁ : P.StateSpace 0) (k : Fin (T + 1)) (h : P.DistHistory k) :
    P.rolloutState π x₁ k h ∈ reachableStateSet P x₁ k := by
  induction k using Fin.induction with
  | zero => simp [reachableStateSet]
  | succ t ih =>
      simp only [rolloutState_succ, reachableStateSet, Fin.induction_succ]
      exact ⟨(P.rolloutState π x₁ t.castSucc (P.initHistory h),
        (π t (P.rolloutState π x₁ t.castSucc (P.initHistory h), P.initHistory h)).1,
        (P.lastDist h).1), ⟨ih (P.initHistory h), (π t _).2, (P.lastDist h).2⟩, rfl⟩

private lemma stageCost_bound_reachable {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) (x₁ : P.StateSpace 0) (t : Fin T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ reachableStateSet P x₁ t.castSucc,
      ∀ (u : P.CtrlElem t) (ξ : P.DistElem t), |P.stageCost t x u.1 ξ.1| ≤ C := by
  let π₀ := PurePolicy.const fun s ↦ (hP.nonempty_ctrlElem s).some
  let S := reachableStateSet P x₁ t.castSucc ×ˢ (P.ctrlSet t ×ˢ P.distSet t)
  have hS_ne : S.Nonempty := ⟨(P.rolloutState π₀ x₁ t.castSucc
    (hP.nonempty_distHistory t.castSucc).some, (hP.nonempty_ctrlElem t).some.1,
    (hP.nonempty_distElem t).some.1), rolloutState_mem_reachableStateSet π₀ x₁ t.castSucc _,
    (hP.nonempty_ctrlElem t).some.2, (hP.nonempty_distElem t).some.2⟩
  obtain ⟨q, -, hq⟩ := ((isCompact_reachableStateSet hP x₁ t.castSucc).prod
    ((hP.isCompact_ctrlSet t).prod (hP.isCompact_distSet t))).exists_isMaxOn hS_ne
    ((hP.continuous_stageCost t).abs.continuousOn)
  exact ⟨max |P.stageCost t q.1 q.2.1 q.2.2| 0, le_max_right _ _,
    fun x hx u ξ ↦ (isMaxOn_iff.mp hq (x, u.1, ξ.1) ⟨hx, u.2, ξ.2⟩).trans (le_max_left _ _)⟩

private noncomputable def gamePrefixPotential {T : ℕ} (P : StochasticControlProblem T)
    (M : P.AmbiguityMultifunction) (π : P.PurePolicy) (x₁ : P.StateSpace 0)
    (k : Fin (T + 1)) (h : P.DistHistory k) : ℝ :=
  (∑ s : Fin k.1, P.stageCost (P.distIndex k s)
      (P.rolloutState π x₁ (P.distIndex k s).castSucc (P.prefixHistory h s))
      (P.rolloutCtrl π x₁ (P.distIndex k s) (P.prefixHistory h s)).1 (h s).1) +
    P.pureValueFun M k (P.rolloutState π x₁ k h, h)

private lemma gamePrefixPotential_measurable_and_bound {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (π : P.PurePolicy) (x₁ : P.StateSpace 0)
    (k : Fin (T + 1)) :
    Measurable (gamePrefixPotential P M π x₁ k) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ h : P.DistHistory k, |gamePrefixPotential P M π x₁ k h| ≤ B := by
  have : CompactSpace (P.DistHistory k) := hP.compactSpace_distHistory k
  have hmeas_sum : Measurable (fun h : P.DistHistory k ↦ ∑ s : Fin k.1,
      P.stageCost (P.distIndex k s)
        (P.rolloutState π x₁ (P.distIndex k s).castSucc (P.prefixHistory h s))
        (P.rolloutCtrl π x₁ (P.distIndex k s) (P.prefixHistory h s)).1 (h s).1) := by
    refine Finset.measurable_sum Finset.univ fun s _ ↦ ?_
    have hp : Measurable (fun h : P.DistHistory k ↦ P.prefixHistory h s) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (⟨j.1, j.2.trans s.2⟩ : Fin k.1)
    exact (hP.measurable_stageCost (P.distIndex k s)).comp
      (((P.measurable_rolloutState hP.measurable_transition π x₁ _).comp hp).prodMk
        ((measurable_subtype_coe.comp
          ((P.measurable_rolloutCtrl hP.measurable_transition π x₁ _).comp hp)).prodMk
          (measurable_subtype_coe.comp (measurable_pi_apply s))))
  have hmeas_val := (continuous_pureValueFun hP hM k).measurable.comp
    ((P.measurable_rolloutState hP.measurable_transition π x₁ k).prodMk measurable_id)
  choose C hC0 hC using stageCost_bound_reachable hP x₁
  have hK_comp : IsCompact ((reachableStateSet P x₁ k) ×ˢ (Set.univ : Set (P.DistHistory k))) :=
    (isCompact_reachableStateSet hP x₁ k).prod isCompact_univ
  have hK_ne : ((reachableStateSet P x₁ k) ×ˢ (Set.univ : Set (P.DistHistory k))).Nonempty :=
    ⟨(P.rolloutState π x₁ k (hP.nonempty_distHistory k).some,
      (hP.nonempty_distHistory k).some),
      rolloutState_mem_reachableStateSet π x₁ k _, mem_univ _⟩
  obtain ⟨pm, -, hpm⟩ := hK_comp.exists_isMaxOn hK_ne
    (continuous_pureValueFun hP hM k).abs.continuousOn
  refine ⟨hmeas_sum.add hmeas_val,
    (∑ s : Fin k.1, C (P.distIndex k s)) + max |P.pureValueFun M k pm| 0,
    add_nonneg (Finset.sum_nonneg fun s _ ↦ hC0 _) (le_max_right _ _), fun h ↦ ?_⟩
  exact (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun s _ ↦ hC (P.distIndex k s) _
      (rolloutState_mem_reachableStateSet π x₁ _ _) _ _))
    ((isMaxOn_iff.mp hpm _ ⟨rolloutState_mem_reachableStateSet π x₁ k h, mem_univ h⟩).trans
      (le_max_left _ _)))

private lemma integrable_gamePrefixPotential {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (π : P.PurePolicy) (x₁ : P.StateSpace 0)
    (k : Fin (T + 1)) (μ : Measure (P.DistHistory k)) [IsFiniteMeasure μ] :
    Integrable (gamePrefixPotential P M π x₁ k) μ := by
  obtain ⟨hmeas, B, _, hB⟩ := gamePrefixPotential_measurable_and_bound hP hM π x₁ k
  exact Integrable.of_bound hmeas.aestronglyMeasurable B
    (ae_of_all _ fun h ↦ by rw [Real.norm_eq_abs]; exact hB h)

private lemma gamePrefixPotential_appendHistory_integral {T : ℕ}
    {P : StochasticControlProblem T} (hP : P.IsCompactContinuousProblem)
    {M : P.AmbiguityMultifunction} (hM : P.IsContinuousAmbiguity M)
    (π : P.PurePolicy) (x₁ : P.StateSpace 0) (t : Fin T)
    (h : P.DistHistory t.castSucc) (Pt : ProbabilityMeasure (P.DistElem t)) :
    ∫ ξ : P.DistElem t,
        gamePrefixPotential P M π x₁ t.succ ((P.appendHistoryMeasurableEquiv t) (h, ξ))
        ∂(Pt : Measure (P.DistElem t)) =
      (∑ s : Fin t.castSucc.1, P.stageCost (P.distIndex t.castSucc s)
          (P.rolloutState π x₁ (P.distIndex t.castSucc s).castSucc (P.prefixHistory h s))
          (P.rolloutCtrl π x₁ (P.distIndex t.castSucc s) (P.prefixHistory h s)).1 (h s).1) +
        P.pureStageExp M t (P.rolloutState π x₁ t.castSucc h) h (P.rolloutCtrl π x₁ t h) Pt := by
  let c : ℝ := ∑ s : Fin t.castSucc.1, P.stageCost (P.distIndex t.castSucc s)
    (P.rolloutState π x₁ (P.distIndex t.castSucc s).castSucc (P.prefixHistory h s))
    (P.rolloutCtrl π x₁ (P.distIndex t.castSucc s) (P.prefixHistory h s)).1 (h s).1
  have hfun : (fun ξ : P.DistElem t ↦ gamePrefixPotential P M π x₁ t.succ
      ((P.appendHistoryMeasurableEquiv t) (h, ξ))) = fun ξ : P.DistElem t ↦ c +
        (P.stageCost t (P.rolloutState π x₁ t.castSucc h) (P.rolloutCtrl π x₁ t h).1 ξ.1 +
          P.pureValueFun M t.succ (P.transition t (P.rolloutState π x₁ t.castSucc h)
            (P.rolloutCtrl π x₁ t h).1 ξ.1, P.appendHistory h ξ)) := by
    ext ξ; dsimp only [gamePrefixPotential, appendHistoryMeasurableEquiv_apply]
    change (∑ s : Fin (t.1 + 1), _) + _ = _; rw [Fin.sum_univ_castSucc]
    simp only [rolloutState_succ, initHistory_appendHistory, lastDist_appendHistory,
      rolloutCtrl_def, prefixHistory_appendHistory_castSucc, appendHistory_castSucc,
      prefixHistory_appendHistory_last, appendHistory_last]
    have hterm_eq : P.stageCost (P.distIndex t.succ (Fin.last t.1))
        (P.rolloutState π x₁ (P.distIndex t.succ (Fin.last t.1)).castSucc h)
        (π (P.distIndex t.succ (Fin.last t.1))
          (P.rolloutState π x₁ (P.distIndex t.succ (Fin.last t.1)).castSucc h, h)).1 ξ.1 =
        P.stageCost t (P.rolloutState π x₁ t.castSucc h)
          (π t (P.rolloutState π x₁ t.castSucc h, h)).1 ξ.1 := rfl
    rw [hterm_eq]; change c + _ + _ = c + (_ + _); ring
  have hint_tail : Integrable (fun ξ : P.DistElem t ↦
      P.stageCost t (P.rolloutState π x₁ t.castSucc h) (P.rolloutCtrl π x₁ t h).1 ξ.1 +
        P.pureValueFun M t.succ (P.transition t (P.rolloutState π x₁ t.castSucc h)
          (P.rolloutCtrl π x₁ t h).1 ξ.1, P.appendHistory h ξ))
      (Pt : Measure (P.DistElem t)) := by
    have : CompactSpace (P.DistElem t) := hP.compactSpace_distElem t
    have h1 : Continuous (fun ξ : P.DistElem t ↦
        (P.rolloutState π x₁ t.castSucc h, (P.rolloutCtrl π x₁ t h).1, ξ.1)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_subtype_val)
    have h2 := ((hP.continuous_stageCost t).comp h1).add
      ((continuous_pureValueFun hP hM t.succ).comp
        (((hP.continuous_transition t).comp h1).prodMk
          ((P.continuous_appendHistory t).comp ((continuous_const (y := h)).prodMk continuous_id))))
    exact (BoundedContinuousFunction.mkOfCompact ⟨_, h2⟩).integrable _
  rw [hfun, integral_add (integrable_const c) hint_tail, integral_const]
  simp only [probReal_univ, one_smul]; rfl

private lemma integral_gamePrefixPotential_zero {T : ℕ} (P : StochasticControlProblem T)
    (M : P.AmbiguityMultifunction) (π : P.PurePolicy) (γ : P.NaturePolicy)
    (x₁ : P.StateSpace 0) :
    ∫ h, gamePrefixPotential P M π x₁ 0 h
        ∂(P.prefixNatureLaw γ 0 : Measure (P.DistHistory 0)) =
      P.pureValueFun M 0 (x₁, P.emptyHistory) := by
  have hfun : gamePrefixPotential P M π x₁ 0 =
      fun _ ↦ P.pureValueFun M 0 (x₁, P.emptyHistory) := by
    ext h; change (∑ s : Fin 0, _) + P.pureValueFun M 0 (P.rolloutState π x₁ 0 h, h) = _
    have hh : h = P.emptyHistory := funext fun i ↦ Fin.elim0 ⟨i.1, by simpa using i.2⟩
    rw [Fin.sum_univ_zero, zero_add, rolloutState_zero, hh]
  rw [hfun, integral_const]; simp [probReal_univ]

private lemma integral_gamePrefixPotential_last {T : ℕ} (P : StochasticControlProblem T)
    (M : P.AmbiguityMultifunction) (π : P.PurePolicy) (γ : P.NaturePolicy)
    (x₁ : P.StateSpace 0) :
    ∫ h, gamePrefixPotential P M π x₁ (Fin.last T) h
        ∂(P.prefixNatureLaw γ (Fin.last T) : Measure (P.DistHistory (Fin.last T))) =
      P.pureGameExpectedCost π γ x₁ := by
  have hfun : gamePrefixPotential P M π x₁ (Fin.last T) = P.totalCost π x₁ := by
    ext ξ; simp only [gamePrefixPotential, totalCost_def, pureValueFun_last]; congr 1
  rw [hfun]; rfl

private lemma integrable_kernel_gamePrefixPotential {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (π : P.PurePolicy) (γ : P.NaturePolicy)
    (x₁ : P.StateSpace 0) (t : Fin T) :
    Integrable (fun h : P.DistHistory t.castSucc ↦
        ∫ ξ : P.DistElem t, gamePrefixPotential P M π x₁ t.succ
          ((P.appendHistoryMeasurableEquiv t) (h, ξ))
          ∂(γ t h : Measure (P.DistElem t)))
      (P.prefixNatureLaw γ t.castSucc : Measure (P.DistHistory t.castSucc)) := by
  obtain ⟨hmeas_pot, B, _, hB⟩ := gamePrefixPotential_measurable_and_bound hP hM π x₁ t.succ
  have hmeas_q : Measurable (fun q : P.DistHistory t.castSucc × P.DistElem t ↦
      gamePrefixPotential P M π x₁ t.succ ((P.appendHistoryMeasurableEquiv t) q)) :=
    hmeas_pot.comp (P.appendHistoryMeasurableEquiv t).measurable
  have hker_eq : (fun h : P.DistHistory t.castSucc ↦
      ∫ ξ : P.DistElem t, gamePrefixPotential P M π x₁ t.succ
        ((P.appendHistoryMeasurableEquiv t) (h, ξ))
        ∂(γ t h : Measure (P.DistElem t))) =
      fun h : P.DistHistory t.castSucc ↦
        ∫ ξ : P.DistElem t, gamePrefixPotential P M π x₁ t.succ
          ((P.appendHistoryMeasurableEquiv t) (h, ξ)) ∂(γ.toKernel t h) := rfl
  rw [hker_eq]
  have hsm : StronglyMeasurable (fun h : P.DistHistory t.castSucc ↦
      ∫ ξ : P.DistElem t, gamePrefixPotential P M π x₁ t.succ
        ((P.appendHistoryMeasurableEquiv t) (h, ξ)) ∂(γ.toKernel t h)) :=
    hmeas_q.stronglyMeasurable.integral_kernel_prod_right' (κ := γ.toKernel t)
  refine Integrable.of_bound hsm.aestronglyMeasurable B (ae_of_all _ fun h ↦ ?_)
  rw [Real.norm_eq_abs]
  have hint_ξ : Integrable (fun ξ : P.DistElem t ↦
      gamePrefixPotential P M π x₁ t.succ ((P.appendHistoryMeasurableEquiv t) (h, ξ)))
      (γ.toKernel t h) :=
    Integrable.of_bound
      ((hmeas_q.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      B (ae_of_all _ fun ξ ↦ by rw [Real.norm_eq_abs]; exact hB _)
  exact (abs_integral_le_integral_abs).trans
    ((integral_mono hint_ξ.abs (integrable_const B) fun ξ ↦ hB _).trans_eq
      (by have : IsProbabilityMeasure (γ.toKernel t h) := (γ t h).prop; simp [probReal_univ]))

/-- Under a Bellman-optimal pure policy $\bar{\pi}$, Nature's expected cost against any admissible
policy $\gamma \in \Gamma$ is bounded above by $\mathcal{V}_1(x_1)$. -/
theorem pureGameExpectedCost_le_pureValueFun_of_bellmanOptimal {T : ℕ}
    {P : StochasticControlProblem T} (hP : P.IsCompactContinuousProblem)
    {M : P.AmbiguityMultifunction} (hM : P.IsContinuousAmbiguity M) {π : P.PurePolicy}
    (hπ : P.IsPureBellmanOptimalPolicy M π) {γ : P.NaturePolicy}
    (hγ : γ.IsAdmissible M) (x₁ : P.StateSpace 0) :
    P.pureGameExpectedCost π γ x₁ ≤ P.pureValueFun M 0 (x₁, P.emptyHistory) := by
  have hle_k (k : Fin (T + 1)) :
      ∫ h, gamePrefixPotential P M π x₁ k h
          ∂(P.prefixNatureLaw γ k : Measure (P.DistHistory k)) ≤
        P.pureValueFun M 0 (x₁, P.emptyHistory) := by
    induction k using Fin.induction with
    | zero => rw [integral_gamePrefixPotential_zero]
    | succ t ih =>
        refine le_trans ?_ ih
        rw [prefixNatureLaw_succ,
          integral_map (P.appendHistoryMeasurableEquiv t).measurable.aemeasurable
            (integrable_gamePrefixPotential hP hM π x₁ t.succ _).aestronglyMeasurable]
        change ∫ x : P.DistHistory t.castSucc × P.DistElem t,
          (gamePrefixPotential P M π x₁ t.succ ∘ ⇑(P.appendHistoryMeasurableEquiv t)) x
            ∂(P.prefixNatureLaw γ t.castSucc : Measure (P.DistHistory t.castSucc)) ⊗ₘ
              γ.toKernel t ≤ _
        have hint_comp : Integrable
            (gamePrefixPotential P M π x₁ t.succ ∘ ⇑(P.appendHistoryMeasurableEquiv t))
            ((P.prefixNatureLaw γ t.castSucc : Measure (P.DistHistory t.castSucc)) ⊗ₘ
              γ.toKernel t) :=
          (integrable_gamePrefixPotential hP hM π x₁ t.succ _).comp_measurable
            (P.appendHistoryMeasurableEquiv t).measurable
        rw [Measure.integral_compProd hint_comp]
        have hint_outer := integrable_kernel_gamePrefixPotential hP hM π γ x₁ t
        refine integral_mono hint_outer (integrable_gamePrefixPotential hP hM π x₁ t.castSucc _)
          fun h ↦ ?_
        change (∫ ξ : P.DistElem t, gamePrefixPotential P M π x₁ t.succ
          ((P.appendHistoryMeasurableEquiv t) (h, ξ))
          ∂(γ t h : Measure (P.DistElem t))) ≤ _
        rw [gamePrefixPotential_appendHistory_integral hP hM π x₁ t h (γ t h),
          gamePrefixPotential]
        refine add_le_add le_rfl ?_
        have hstep : P.pureStageExp M t (P.rolloutState π x₁ t.castSucc h) h
            (P.rolloutCtrl π x₁ t h) (γ t h) ≤
            P.pureBellmanActionObj M t (P.rolloutState π x₁ t.castSucc h) h
              (P.rolloutCtrl π x₁ t h) :=
          le_csSup (bddAbove_pureStageExp hP hM t _ h _) ⟨γ t h, hγ t h, rfl⟩
        exact hstep.trans_eq (IsPureBellmanOptimalPolicy.bellmanObj_eq_pureValueFun hP hM hπ t _ h)
  rw [← integral_gamePrefixPotential_last P M π γ x₁]
  exact hle_k (Fin.last T)

/-- For every pure policy $\pi \in \Pi$ and $\varepsilon > 0$, there exists a Borel-measurable
admissible Nature policy $\gamma \in \Gamma$ achieving $\mathbb{E}^{\pi, \gamma}[Z^\pi] \ge
\mathcal{V}_1(x_1) - \varepsilon$. -/
theorem exists_admissible_naturePolicy_eps_optimal {T : ℕ}
    {P : StochasticControlProblem T} (hP : P.IsCompactContinuousProblem)
    {M : P.AmbiguityMultifunction} (hM : P.IsContinuousAmbiguity M)
    (π : P.PurePolicy) (x₁ : P.StateSpace 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : P.NaturePolicy, γ.IsAdmissible M ∧
      P.pureValueFun M 0 (x₁, P.emptyHistory) - ε ≤ P.pureGameExpectedCost π γ x₁ := by
  by_cases hT : T = 0
  · subst hT
    refine ⟨⟨fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t⟩, fun t ↦ Fin.elim0 t, ?_⟩
    rw [← integral_gamePrefixPotential_last P M π _ x₁]
    have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [h0, integral_gamePrefixPotential_zero]
    linarith
  have hT_pos : 0 < T := Nat.pos_of_ne_zero hT
  have hstage (t : Fin T) :
      ∃ γt : P.DistHistory t.castSucc → ProbabilityMeasure (P.DistElem t),
        Measurable γt ∧ (∀ h, γt h ∈ M t h) ∧
        ∀ h, P.pureBellmanActionObj M t (P.rolloutState π x₁ t.castSucc h) h
            (P.rolloutCtrl π x₁ t h) - ε / (T : ℝ) ≤
          P.pureStageExp M t (P.rolloutState π x₁ t.castSucc h) h
            (P.rolloutCtrl π x₁ t h) (γt h) := by
    have : CompactSpace (P.DistElem t) := hP.compactSpace_distElem t
    have : CompactSpace (ProbabilityMeasure (P.DistElem t)) :=
      compactSpace_probabilityMeasure (P.DistElem t)
    have : MetrizableSpace (ProbabilityMeasure (P.DistElem t)) :=
      metrizableSpace_probabilityMeasure (P.DistElem t)
    have : PolishSpace (ProbabilityMeasure (P.DistElem t)) :=
      polishSpace_probabilityMeasure (P.DistElem t)
    have : SecondCountableTopology (P.DistElem t) := by
      let _ := metrizableSpaceMetric (P.DistElem t)
      exact UniformSpace.secondCountable_of_separable (P.DistElem t)
    let g (h : P.DistHistory t.castSucc) (Pt : ProbabilityMeasure (P.DistElem t)) : ℝ :=
      P.pureStageExp M t (P.rolloutState π x₁ t.castSucc h) h (P.rolloutCtrl π x₁ t h) Pt
    have hg_cont (h : P.DistHistory t.castSucc) : Continuous (g h) := by
      have hin : Continuous (fun ξ : P.DistElem t ↦
          (P.rolloutState π x₁ t.castSucc h, (P.rolloutCtrl π x₁ t h).1, ξ.1)) :=
        continuous_const.prodMk (continuous_const.prodMk continuous_subtype_val)
      have hc := ((hP.continuous_stageCost t).comp hin).add
        ((continuous_pureValueFun hP hM t.succ).comp
          (((hP.continuous_transition t).comp hin).prodMk
            ((P.continuous_appendHistory t).comp
              ((continuous_const (y := h)).prodMk continuous_id))))
      exact (continuous_integral_parametric (hc.comp continuous_snd)).comp
        (continuous_id.prodMk (continuous_const (y := ())))
    have hg_meas (Pt : ProbabilityMeasure (P.DistElem t)) : Measurable (fun h ↦ g h Pt) := by
      let f (ξ : P.DistElem t) (h : P.DistHistory t.castSucc) : ℝ :=
        P.stageCost t (P.rolloutState π x₁ t.castSucc h) (P.rolloutCtrl π x₁ t h).1 ξ.1 +
          P.pureValueFun M t.succ (P.transition t (P.rolloutState π x₁ t.castSucc h)
            (P.rolloutCtrl π x₁ t h).1 ξ.1, P.appendHistory h ξ)
      have hf_meas : Measurable (Function.uncurry f) := by
        have hin : Measurable (fun q : P.DistElem t × P.DistHistory t.castSucc ↦
            (P.rolloutState π x₁ t.castSucc q.2,
              (P.rolloutCtrl π x₁ t q.2).1, q.1.1)) :=
          ((P.measurable_rolloutState hP.measurable_transition π x₁ t.castSucc).comp
            measurable_snd).prodMk
            ((measurable_subtype_coe.comp
              ((P.measurable_rolloutCtrl hP.measurable_transition π x₁ t).comp
                measurable_snd)).prodMk
              (measurable_subtype_coe.comp measurable_fst))
        exact ((hP.measurable_stageCost t).comp hin).add
          ((continuous_pureValueFun hP hM t.succ).measurable.comp
            (((hP.measurable_transition t).comp hin).prodMk
              ((P.appendHistoryMeasurableEquiv t).measurable.comp
                (measurable_snd.prodMk measurable_fst))))
      exact (hf_meas.stronglyMeasurable.integral_prod_left
        (μ := (Pt : Measure (P.DistElem t)))).measurable
    exact exists_measurable_eps_argmax_of_caratheodory
      ((hM.apply t).isClosed_apply) ((hM.apply t).nonempty)
      (fun U hU ↦
        ((lowerHemicontinuous_iff_isOpen_inter_nonempty.mp
          (hM.apply t).lowerHemicontinuous) U hU).measurableSet)
      hg_meas hg_cont (div_pos hε (Nat.cast_pos.mpr hT_pos))
  choose γf hγ_meas hγ_adm hγ_eps using hstage
  let γ : P.NaturePolicy := ⟨γf, hγ_meas⟩
  refine ⟨γ, hγ_adm, ?_⟩
  have hle_k (k : Fin (T + 1)) :
      P.pureValueFun M 0 (x₁, P.emptyHistory) - (k.1 : ℝ) * (ε / (T : ℝ)) ≤
        ∫ h, gamePrefixPotential P M π x₁ k h
          ∂(P.prefixNatureLaw γ k : Measure (P.DistHistory k)) := by
    induction k using Fin.induction with
    | zero =>
        rw [integral_gamePrefixPotential_zero]
        simp
    | succ t ih =>
        have hstep_int :
            ∫ h, gamePrefixPotential P M π x₁ t.castSucc h
                ∂(P.prefixNatureLaw γ t.castSucc : Measure (P.DistHistory t.castSucc)) -
              ε / (T : ℝ) ≤
            ∫ h, gamePrefixPotential P M π x₁ t.succ h
              ∂(P.prefixNatureLaw γ t.succ : Measure (P.DistHistory t.succ)) := by
          rw [prefixNatureLaw_succ,
            integral_map (P.appendHistoryMeasurableEquiv t).measurable.aemeasurable
              (integrable_gamePrefixPotential hP hM π x₁ t.succ _).aestronglyMeasurable]
          change _ ≤ ∫ x : P.DistHistory t.castSucc × P.DistElem t,
            (gamePrefixPotential P M π x₁ t.succ ∘ ⇑(P.appendHistoryMeasurableEquiv t)) x
              ∂(P.prefixNatureLaw γ t.castSucc : Measure (P.DistHistory t.castSucc)) ⊗ₘ
                γ.toKernel t
          rw [Measure.integral_compProd
            ((integrable_gamePrefixPotential hP hM π x₁ t.succ _).comp_measurable
              (P.appendHistoryMeasurableEquiv t).measurable)]
          have hint_outer := integrable_kernel_gamePrefixPotential hP hM π γ x₁ t
          have hsub : (∫ h, gamePrefixPotential P M π x₁ t.castSucc h
                ∂(P.prefixNatureLaw γ t.castSucc : Measure (P.DistHistory t.castSucc))) -
              ε / (T : ℝ) =
              ∫ h, (gamePrefixPotential P M π x₁ t.castSucc h - ε / (T : ℝ))
                ∂(P.prefixNatureLaw γ t.castSucc : Measure (P.DistHistory t.castSucc)) := by
            rw [integral_sub (integrable_gamePrefixPotential hP hM π x₁ t.castSucc _)
              (integrable_const _), integral_const]
            simp [probReal_univ]
          rw [hsub]
          refine integral_mono
            ((integrable_gamePrefixPotential hP hM π x₁ t.castSucc _).sub (integrable_const _))
            hint_outer fun h ↦ ?_
          change _ ≤ ∫ ξ : P.DistElem t, gamePrefixPotential P M π x₁ t.succ
            ((P.appendHistoryMeasurableEquiv t) (h, ξ))
            ∂(γ t h : Measure (P.DistElem t))
          rw [gamePrefixPotential_appendHistory_integral hP hM π x₁ t h (γ t h),
            gamePrefixPotential]
          have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
          have hbell_cont : Continuous (P.pureBellmanActionObj M t
              (P.rolloutState π x₁ t.castSucc h) h) :=
            (continuous_pureBellmanActionObj hP hM t).comp
              ((continuous_const (y := (P.rolloutState π x₁ t.castSucc h, h))).prodMk continuous_id)
          have hv_le : P.pureValueFun M t.castSucc (P.rolloutState π x₁ t.castSucc h, h) ≤
              P.pureBellmanActionObj M t (P.rolloutState π x₁ t.castSucc h) h
                (P.rolloutCtrl π x₁ t h) := by
            rw [pureValueFun_castSucc]
            exact csInf_le (isCompact_univ.image hbell_cont).bddBelow
              ⟨P.rolloutCtrl π x₁ t h, mem_univ _, rfl⟩
          have heps_h := hγ_eps t h
          linarith
        have hcast : ((t.succ.1 : ℝ) * (ε / (T : ℝ))) =
            ((t.castSucc.1 : ℝ) * (ε / (T : ℝ))) + ε / (T : ℝ) := by
          simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
        linarith
  have hlast := hle_k (Fin.last T)
  rw [integral_gamePrefixPotential_last] at hlast
  have hT_eq : ((Fin.last T).1 : ℝ) * (ε / (T : ℝ)) = ε := by
    simp only [Fin.val_last]
    exact mul_div_cancel₀ ε (Nat.cast_ne_zero.mpr hT)
  linarith

/-- **Dynamic game verification**: under `IsCompactContinuousProblem` and
`IsContinuousAmbiguity`, the minimax value over pure controller policies $\pi \in \Pi$ and
admissible Nature policies $\gamma \in \Gamma$ equals the pure Bellman value function
$\mathcal{V}_1(x_1)$, and every Bellman-optimal policy $\bar{\pi}$ is a global minimax optimal
policy. -/
theorem pureGameValue_eq_pureValueFun_and_bellmanOptimal_isMinOn {T : ℕ}
    {P : StochasticControlProblem T} (hP : P.IsCompactContinuousProblem)
    {M : P.AmbiguityMultifunction} (hM : P.IsContinuousAmbiguity M) (x₁ : P.StateSpace 0) :
    P.pureGameValue M x₁ = P.pureValueFun M 0 (x₁, P.emptyHistory) ∧
      ∀ {π : P.PurePolicy}, P.IsPureBellmanOptimalPolicy M π →
        IsMinOn (fun π' : P.PurePolicy ↦
          sSup ((fun γ : P.NaturePolicy ↦ P.pureGameExpectedCost π' γ x₁) ''
            {γ | γ.IsAdmissible M})) Set.univ π := by
  have hadm_ne : {γ : P.NaturePolicy | γ.IsAdmissible M}.Nonempty := by
    obtain ⟨γ, hγ, _⟩ := exists_admissible_naturePolicy_eps_optimal hP hM
      (PurePolicy.const fun s ↦ (hP.nonempty_ctrlElem s).some) x₁ zero_lt_one
    exact ⟨γ, hγ⟩
  have hbdd_sup (π : P.PurePolicy) :
      BddAbove ((fun γ : P.NaturePolicy ↦ P.pureGameExpectedCost π γ x₁) ''
        {γ | γ.IsAdmissible M}) := by
    obtain ⟨B, _, hB⟩ := P.exists_abs_totalCost_le hP x₁
    refine ⟨B, ?_⟩
    rintro _ ⟨γ, _, rfl⟩
    exact (le_abs_self _).trans ((abs_integral_le_integral_abs).trans
      ((integral_mono (P.integrable_totalCost hP π x₁ _).abs (integrable_const B)
        fun ξ ↦ hB π ξ).trans_eq (by simp [probReal_univ])))
  have hlb (π : P.PurePolicy) :
      P.pureValueFun M 0 (x₁, P.emptyHistory) ≤
        sSup ((fun γ : P.NaturePolicy ↦ P.pureGameExpectedCost π γ x₁) ''
          {γ | γ.IsAdmissible M}) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨γ, hγ, hge⟩ := exists_admissible_naturePolicy_eps_optimal hP hM π x₁ hε
    have hle := le_csSup (hbdd_sup π) ⟨γ, hγ, rfl⟩
    linarith
  obtain ⟨πStar, hπStar⟩ := exists_optimal_purePolicy hP hM
  have hub_star :
      sSup ((fun γ : P.NaturePolicy ↦ P.pureGameExpectedCost πStar γ x₁) ''
        {γ | γ.IsAdmissible M}) ≤ P.pureValueFun M 0 (x₁, P.emptyHistory) :=
    csSup_le (hadm_ne.image _) fun _ ⟨γ, hγ, h⟩ ↦
      h ▸ pureGameExpectedCost_le_pureValueFun_of_bellmanOptimal hP hM hπStar hγ x₁
  have hval : P.pureGameValue M x₁ = P.pureValueFun M 0 (x₁, P.emptyHistory) := by
    have hne_pi : (Set.univ : Set P.PurePolicy).Nonempty := ⟨πStar, trivial⟩
    refine le_antisymm ?_ (le_csInf (hne_pi.image _) fun _ ⟨π, _, h⟩ ↦ h ▸ hlb π)
    have hbdd_inf : BddBelow ((fun π' : P.PurePolicy ↦
        sSup ((fun γ : P.NaturePolicy ↦ P.pureGameExpectedCost π' γ x₁) ''
          {γ | γ.IsAdmissible M})) '' Set.univ) :=
      ⟨P.pureValueFun M 0 (x₁, P.emptyHistory), fun _ ⟨π, _, h⟩ ↦ h ▸ hlb π⟩
    exact (csInf_le hbdd_inf ⟨πStar, mem_univ _, rfl⟩).trans hub_star
  refine ⟨hval, fun {π} hπ π' _ ↦ ?_⟩
  have hub_π :
      sSup ((fun γ : P.NaturePolicy ↦ P.pureGameExpectedCost π γ x₁) ''
        {γ | γ.IsAdmissible M}) ≤ P.pureValueFun M 0 (x₁, P.emptyHistory) :=
    csSup_le (hadm_ne.image _) fun _ ⟨γ, hγ, h⟩ ↦
      h ▸ pureGameExpectedCost_le_pureValueFun_of_bellmanOptimal hP hM hπ hγ x₁
  exact hub_π.trans (hlb π')

/-! ### History-Only View and Non-Necessity of Stagewise Bellman Optimality -/

/-- **History-only reduction for pure policies**: under `IsCompactContinuousProblem` and
`IsContinuousAmbiguity`, for any pure policy $\pi \in \Pi$ and initial state $x_1$, there exist
Borel-measurable functions `Vhist` of $\xi_{[k-1]}$ alone and a Borel-measurable history-only
policy `η : P.HistoryPolicy` matching $\mathcal{V}_k$, the rollout trajectory, the pathwise total
cost, and the worst-case game expected cost of $\pi$, and preserving global minimax optimality when
$\pi$ is Bellman-optimal. -/
theorem pureValueFun_historyOnly {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (π : P.PurePolicy) (x₁ : P.StateSpace 0) :
    ∃ (Vhist : ∀ k : Fin (T + 1), P.DistHistory k → ℝ) (η : P.HistoryPolicy),
      (∀ k : Fin (T + 1), Measurable (Vhist k)) ∧
      (∀ (k : Fin (T + 1)) (h : P.DistHistory k),
        Vhist k h = P.pureValueFun M k (P.rolloutState π x₁ k h, h)) ∧
      (∀ (k : Fin (T + 1)) (h : P.DistHistory k),
        P.rolloutState η.toPurePolicy x₁ k h = P.rolloutState π x₁ k h) ∧
      (∀ (t : Fin T) (h : P.DistHistory t.castSucc),
        P.rolloutCtrl η.toPurePolicy x₁ t h = P.rolloutCtrl π x₁ t h) ∧
      (∀ ξ : P.DistHistory (Fin.last T),
        P.totalCost η.toPurePolicy x₁ ξ = P.totalCost π x₁ ξ) ∧
      (∀ γ : P.NaturePolicy,
        P.pureGameExpectedCost η.toPurePolicy γ x₁ = P.pureGameExpectedCost π γ x₁) ∧
      (P.IsPureBellmanOptimalPolicy M π →
        IsMinOn (fun π' : P.PurePolicy ↦
          sSup ((fun γ : P.NaturePolicy ↦ P.pureGameExpectedCost π' γ x₁) ''
            {γ | γ.IsAdmissible M})) Set.univ η.toPurePolicy) := by
  obtain ⟨η, hstate, hctrl, hcost, hexp⟩ :=
    exists_historyPolicy_trajectory_and_cost_eq hP.measurable_transition x₁ π
  let Vhist : ∀ k : Fin (T + 1), P.DistHistory k → ℝ :=
    fun k h ↦ P.pureValueFun M k (P.rolloutState π x₁ k h, h)
  have hV_meas (k : Fin (T + 1)) : Measurable (Vhist k) :=
    (continuous_pureValueFun hP hM k).measurable.comp
      ((P.measurable_rolloutState hP.measurable_transition π x₁ k).prodMk measurable_id)
  refine ⟨Vhist, η, hV_meas, fun _ _ ↦ rfl, hstate, hctrl, hcost,
    fun γ ↦ hexp (P.jointNatureLaw γ), fun hπ π' _ ↦ ?_⟩
  have hobj_eq :
      sSup ((fun γ : P.NaturePolicy ↦ P.pureGameExpectedCost η.toPurePolicy γ x₁) ''
        {γ | γ.IsAdmissible M}) =
      sSup ((fun γ : P.NaturePolicy ↦ P.pureGameExpectedCost π γ x₁) ''
        {γ | γ.IsAdmissible M}) :=
    congrArg sSup (Set.image_congr fun γ _ ↦ hexp (P.jointNatureLaw γ))
  simp only [mem_ofPred_eq]
  rw [hobj_eq]
  exact (pureGameValue_eq_pureValueFun_and_bellmanOptimal_isMinOn hP hM x₁).2 hπ (mem_univ π')

private noncomputable def eucl1Zero : EuclideanSpace ℝ (Fin 1) :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 0)

private noncomputable def eucl1One : EuclideanSpace ℝ (Fin 1) :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1)

private noncomputable def remOptCounterexampleProblem : StochasticControlProblem 2 where
  stateDim _ := 1
  ctrlDim _ := 1
  distDim _ := 1
  ctrlSet _ := (WithLp.equiv 2 (Fin 1 → ℝ)).symm '' {v : Fin 1 → ℝ | v 0 ∈ Set.Icc (0 : ℝ) 1}
  distSet _ := (WithLp.equiv 2 (Fin 1 → ℝ)).symm '' {v : Fin 1 → ℝ | v 0 ∈ Set.Icc (0 : ℝ) 1}
  stageCost t x u _ := if t = 0 then u (0 : Fin 1) else x (0 : Fin 1) * u (0 : Fin 1)
  terminalCost _ := 0
  transition t _ u _ := if t = 0 then u else eucl1Zero

private def remOptCounterexampleAmbiguity :
    remOptCounterexampleProblem.AmbiguityMultifunction :=
  fun _ _ ↦ Set.univ

private lemma isCompactContinuous_remOptCounterexample :
    remOptCounterexampleProblem.IsCompactContinuousProblem := by
  let emb : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 1) ℝ).symm).toHomeomorph
  have himg (s : Set ℝ) :
      (WithLp.equiv 2 (Fin 1 → ℝ)).symm '' {v : Fin 1 → ℝ | v 0 ∈ s} = emb '' s := by
    ext v; simp only [mem_image, mem_ofPred_eq]
    refine ⟨fun ⟨w, hw, h⟩ ↦ ⟨w 0, hw, by ext i; fin_cases i; exact congrArg (fun z ↦ z 0) h⟩,
      fun ⟨r, hr, h⟩ ↦ ⟨fun _ ↦ r, hr, h⟩⟩
  have hcoord : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ v (0 : Fin 1)) :=
    (continuous_apply (0 : Fin 1)).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, continuous_const,
    fun t ↦ ?_⟩
  · dsimp only [remOptCounterexampleProblem]; rw [himg]
    exact ⟨emb 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  · dsimp only [remOptCounterexampleProblem]; rw [himg]
    exact isCompact_Icc.image emb.continuous
  · dsimp only [remOptCounterexampleProblem]; rw [himg]
    exact ⟨emb 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  · dsimp only [remOptCounterexampleProblem]; rw [himg]
    exact isCompact_Icc.image emb.continuous
  · dsimp only [remOptCounterexampleProblem]
    split_ifs
    · exact hcoord.comp continuous_snd.fst
    · exact (hcoord.comp continuous_fst).mul (hcoord.comp continuous_snd.fst)
  · dsimp only [remOptCounterexampleProblem]
    split_ifs
    · exact continuous_snd.fst
    · exact continuous_const

/-- **Counterexample to necessity of stagewise Bellman optimality**: even when the ambiguity sets
$\mathcal{M}_t(\cdot) \equiv \mathcal{P}_t$ do not depend on $\xi_{[t-1]}$, a pure policy
$\pi \in \Pi$ can attain the global minimax optimal value starting from $x_1 = 0$ without
satisfying the stagewise Bellman optimality inclusion at off-trajectory states $(x_2, \xi_{[1]})$.
-/
theorem exists_counterexample_rem_opt_bellman_not_necessary :
    ∃ (P : StochasticControlProblem 2) (M : P.AmbiguityMultifunction)
      (x₁ : P.StateSpace 0) (π : P.PurePolicy),
      P.IsCompactContinuousProblem ∧
      P.IsContinuousAmbiguity M ∧
      (∀ (t : Fin 2) (h₁ h₂ : P.DistHistory t.castSucc), M t h₁ = M t h₂) ∧
      IsMinOn (fun π' : P.PurePolicy ↦
        sSup ((fun γ : P.NaturePolicy ↦ P.pureGameExpectedCost π' γ x₁) ''
          {γ | γ.IsAdmissible M})) Set.univ π ∧
      ¬ P.IsPureBellmanOptimalPolicy M π := by
  have hP := isCompactContinuous_remOptCounterexample
  have hM : remOptCounterexampleProblem.IsContinuousAmbiguity remOptCounterexampleAmbiguity :=
    fun t ↦ by
      have : Nonempty (ProbabilityMeasure (remOptCounterexampleProblem.DistElem t)) :=
        ⟨⟨Measure.dirac (hP.nonempty_distElem t).some, Measure.dirac.isProbabilityMeasure⟩⟩
      exact isContinuousMultifunction_const univ_nonempty isClosed_univ
  let uZero : ∀ t : Fin 2, remOptCounterexampleProblem.CtrlElem t := fun _ ↦
    ⟨eucl1Zero, fun _ ↦ 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  let uOne : ∀ t : Fin 2, remOptCounterexampleProblem.CtrlElem t := fun _ ↦
    ⟨eucl1One, fun _ ↦ 1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  let π : remOptCounterexampleProblem.PurePolicy :=
    ⟨fun t _ ↦ if t = 0 then uZero t else uOne t, fun _ ↦ measurable_const⟩
  let x₁ : remOptCounterexampleProblem.StateSpace 0 := eucl1Zero
  have hcost_π (ξ : remOptCounterexampleProblem.DistHistory (Fin.last 2)) :
      remOptCounterexampleProblem.totalCost π x₁ ξ = 0 := by
    rw [totalCost_def]; dsimp only; rw [Fin.sum_univ_two]
    have hs0 : remOptCounterexampleProblem.rolloutState π x₁ (0 : Fin 2).castSucc
        (remOptCounterexampleProblem.truncateHistory (k := (0 : Fin 2).castSucc) ξ) = eucl1Zero :=
      rfl
    have hc0 : remOptCounterexampleProblem.rolloutCtrl π x₁ 0
        (remOptCounterexampleProblem.truncateHistory (k := (0 : Fin 2).castSucc) ξ) = uZero 0 :=
      rfl
    have hs1 : remOptCounterexampleProblem.rolloutState π x₁ (1 : Fin 2).castSucc
        (remOptCounterexampleProblem.truncateHistory (k := (1 : Fin 2).castSucc) ξ) = eucl1Zero :=
      rfl
    have hc1 : remOptCounterexampleProblem.rolloutCtrl π x₁ 1
        (remOptCounterexampleProblem.truncateHistory (k := (1 : Fin 2).castSucc) ξ) = uOne 1 :=
      rfl
    have hterm : remOptCounterexampleProblem.terminalCost
        (remOptCounterexampleProblem.rolloutState π x₁ (Fin.last 2) ξ) = 0 := rfl
    rw [hs0, hc0, hs1, hc1, hterm]
    change (0 : ℝ) + (0 : ℝ) * (1 : ℝ) + 0 = 0
    ring
  have hgame_π (γ : remOptCounterexampleProblem.NaturePolicy) :
      remOptCounterexampleProblem.pureGameExpectedCost π γ x₁ = 0 := by
    rw [StochasticControlProblem.pureGameExpectedCost,
      StochasticControlProblem.riskNeutralExpectedCost_def]
    simp [hcost_π]
  have hcost_nonneg (π' : remOptCounterexampleProblem.PurePolicy)
      (ξ : remOptCounterexampleProblem.DistHistory (Fin.last 2)) :
      0 ≤ remOptCounterexampleProblem.totalCost π' x₁ ξ := by
    rw [totalCost_def]; dsimp only; rw [Fin.sum_univ_two]
    have hu0_mem := (remOptCounterexampleProblem.rolloutCtrl π' x₁ 0
      (remOptCounterexampleProblem.truncateHistory (k := (0 : Fin 2).castSucc) ξ)).2
    have hu1_mem := (remOptCounterexampleProblem.rolloutCtrl π' x₁ 1
      (remOptCounterexampleProblem.truncateHistory (k := (1 : Fin 2).castSucc) ξ)).2
    rcases hu0_mem with ⟨v₀, hv₀, hv₀_eq⟩
    rcases hu1_mem with ⟨v₁, hv₁, hv₁_eq⟩
    have hs1_eq : remOptCounterexampleProblem.rolloutState π' x₁ (1 : Fin 2).castSucc
        (remOptCounterexampleProblem.truncateHistory (k := (1 : Fin 2).castSucc) ξ) =
        (remOptCounterexampleProblem.rolloutCtrl π' x₁ 0
          (remOptCounterexampleProblem.truncateHistory (k := (0 : Fin 2).castSucc) ξ)).1 := rfl
    have h0_nn : 0 ≤ (remOptCounterexampleProblem.rolloutCtrl π' x₁ 0
        (remOptCounterexampleProblem.truncateHistory (k := (0 : Fin 2).castSucc) ξ)).1
        (0 : Fin 1) := by
      rw [← hv₀_eq]; exact hv₀.1
    have h1_nn : 0 ≤ (remOptCounterexampleProblem.rolloutCtrl π' x₁ 1
        (remOptCounterexampleProblem.truncateHistory (k := (1 : Fin 2).castSucc) ξ)).1
        (0 : Fin 1) := by
      rw [← hv₁_eq]; exact hv₁.1
    have hterm : remOptCounterexampleProblem.terminalCost
        (remOptCounterexampleProblem.rolloutState π' x₁ (Fin.last 2) ξ) = 0 := rfl
    rw [hterm]
    change 0 ≤ (remOptCounterexampleProblem.rolloutCtrl π' x₁ 0
        (remOptCounterexampleProblem.truncateHistory (k := (0 : Fin 2).castSucc) ξ)).1
        (0 : Fin 1) +
      (remOptCounterexampleProblem.rolloutState π' x₁ (1 : Fin 2).castSucc
        (remOptCounterexampleProblem.truncateHistory (k := (1 : Fin 2).castSucc) ξ))
        (0 : Fin 1) *
      (remOptCounterexampleProblem.rolloutCtrl π' x₁ 1
        (remOptCounterexampleProblem.truncateHistory (k := (1 : Fin 2).castSucc) ξ)).1
        (0 : Fin 1) + 0
    rw [hs1_eq]
    nlinarith
  have hmin : IsMinOn (fun π' : remOptCounterexampleProblem.PurePolicy ↦
      sSup ((fun γ : remOptCounterexampleProblem.NaturePolicy ↦
        remOptCounterexampleProblem.pureGameExpectedCost π' γ x₁) ''
        {γ | γ.IsAdmissible remOptCounterexampleAmbiguity})) Set.univ π := by
    intro π' _
    let γ₀ : remOptCounterexampleProblem.NaturePolicy :=
      ⟨fun t _ ↦ ⟨Measure.dirac (hP.nonempty_distElem t).some, Measure.dirac.isProbabilityMeasure⟩,
        fun _ ↦ measurable_const⟩
    have hsup_π : sSup ((fun γ : remOptCounterexampleProblem.NaturePolicy ↦
        remOptCounterexampleProblem.pureGameExpectedCost π γ x₁) ''
        {γ | γ.IsAdmissible remOptCounterexampleAmbiguity}) ≤ 0 :=
      csSup_le ⟨_, γ₀, fun _ _ ↦ mem_univ _, rfl⟩ fun _ ⟨γ, _, h⟩ ↦ h ▸ (hgame_π γ).le
    have hγ₀_le : 0 ≤ remOptCounterexampleProblem.pureGameExpectedCost π' γ₀ x₁ :=
      integral_nonneg (hcost_nonneg π')
    have hle_sup : remOptCounterexampleProblem.pureGameExpectedCost π' γ₀ x₁ ≤
        sSup ((fun γ : remOptCounterexampleProblem.NaturePolicy ↦
          remOptCounterexampleProblem.pureGameExpectedCost π' γ x₁) ''
          {γ | γ.IsAdmissible remOptCounterexampleAmbiguity}) := by
      obtain ⟨B, _, hB⟩ := remOptCounterexampleProblem.exists_abs_totalCost_le hP x₁
      refine le_csSup ⟨B, ?_⟩ ⟨γ₀, fun _ _ ↦ mem_univ _, rfl⟩
      rintro _ ⟨γ, _, rfl⟩
      exact (le_abs_self _).trans ((abs_integral_le_integral_abs).trans
        ((integral_mono (remOptCounterexampleProblem.integrable_totalCost hP π' x₁ _).abs
          (integrable_const B) fun ξ ↦ hB π' ξ).trans_eq (by simp [probReal_univ])))
    exact hsup_π.trans (hγ₀_le.trans hle_sup)
  have hnot_bell : ¬ remOptCounterexampleProblem.IsPureBellmanOptimalPolicy
      remOptCounterexampleAmbiguity π := by
    intro hbell
    let x₂ : remOptCounterexampleProblem.StateSpace (1 : Fin 2).castSucc := eucl1One
    let h₂ : remOptCounterexampleProblem.DistHistory (1 : Fin 2).castSucc :=
      (hP.nonempty_distHistory (1 : Fin 2).castSucc).some
    have hineq := hbell 1 x₂ h₂ (mem_univ (uZero 1))
    have hobj_π : remOptCounterexampleProblem.pureBellmanActionObj
        remOptCounterexampleAmbiguity 1 x₂ h₂ (π 1 (x₂, h₂)) = 1 := by
      let P₂ : ProbabilityMeasure (remOptCounterexampleProblem.DistElem 1) :=
        ⟨Measure.dirac (hP.nonempty_distElem 1).some, Measure.dirac.isProbabilityMeasure⟩
      refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨P₂, mem_univ _⟩) ?_)
        (le_csSup (bddAbove_pureStageExp_univ hP hM 1 x₂ h₂ _) ⟨P₂, mem_univ _, ?_⟩)
      · rintro _ ⟨Pt, -, rfl⟩
        have hconst : (fun ξ : remOptCounterexampleProblem.DistElem 1 ↦
            remOptCounterexampleProblem.stageCost 1 x₂ (π 1 (x₂, h₂)).1 ξ.1 +
              remOptCounterexampleProblem.pureValueFun
                remOptCounterexampleAmbiguity (1 : Fin 2).succ
                (remOptCounterexampleProblem.transition 1 x₂ (π 1 (x₂, h₂)).1 ξ.1,
                  remOptCounterexampleProblem.appendHistory h₂ ξ)) = fun _ ↦ (1 : ℝ) := by
          ext ξ
          have hlast : remOptCounterexampleProblem.pureValueFun remOptCounterexampleAmbiguity
              (1 : Fin 2).succ (remOptCounterexampleProblem.transition 1 x₂ (π 1 (x₂, h₂)).1 ξ.1,
                remOptCounterexampleProblem.appendHistory h₂ ξ) = 0 :=
            pureValueFun_last remOptCounterexampleProblem remOptCounterexampleAmbiguity _
          rw [hlast]
          change (1 : ℝ) * (1 : ℝ) + 0 = 1
          ring
        dsimp only
        rw [StochasticControlProblem.pureStageExp_def, hconst, integral_const]
        simp [probReal_univ]
      · have hconst : (fun ξ : remOptCounterexampleProblem.DistElem 1 ↦
            remOptCounterexampleProblem.stageCost 1 x₂ (π 1 (x₂, h₂)).1 ξ.1 +
              remOptCounterexampleProblem.pureValueFun
                remOptCounterexampleAmbiguity (1 : Fin 2).succ
                (remOptCounterexampleProblem.transition 1 x₂ (π 1 (x₂, h₂)).1 ξ.1,
                  remOptCounterexampleProblem.appendHistory h₂ ξ)) = fun _ ↦ (1 : ℝ) := by
          ext ξ
          have hlast : remOptCounterexampleProblem.pureValueFun remOptCounterexampleAmbiguity
              (1 : Fin 2).succ (remOptCounterexampleProblem.transition 1 x₂ (π 1 (x₂, h₂)).1 ξ.1,
                remOptCounterexampleProblem.appendHistory h₂ ξ) = 0 :=
            pureValueFun_last remOptCounterexampleProblem remOptCounterexampleAmbiguity _
          rw [hlast]
          change (1 : ℝ) * (1 : ℝ) + 0 = 1
          ring
        dsimp only
        rw [StochasticControlProblem.pureStageExp_def, hconst, integral_const]
        simp [probReal_univ]
    have hobj_0 : remOptCounterexampleProblem.pureBellmanActionObj
        remOptCounterexampleAmbiguity 1 x₂ h₂ (uZero 1) = 0 := by
      let P₂ : ProbabilityMeasure (remOptCounterexampleProblem.DistElem 1) :=
        ⟨Measure.dirac (hP.nonempty_distElem 1).some, Measure.dirac.isProbabilityMeasure⟩
      refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨P₂, mem_univ _⟩) ?_)
        (le_csSup (bddAbove_pureStageExp_univ hP hM 1 x₂ h₂ _) ⟨P₂, mem_univ _, ?_⟩)
      · rintro _ ⟨Pt, -, rfl⟩
        have hconst : (fun ξ : remOptCounterexampleProblem.DistElem 1 ↦
            remOptCounterexampleProblem.stageCost 1 x₂ (uZero 1).1 ξ.1 +
              remOptCounterexampleProblem.pureValueFun
                remOptCounterexampleAmbiguity (1 : Fin 2).succ
                (remOptCounterexampleProblem.transition 1 x₂ (uZero 1).1 ξ.1,
                  remOptCounterexampleProblem.appendHistory h₂ ξ)) = fun _ ↦ (0 : ℝ) := by
          ext ξ
          have hlast : remOptCounterexampleProblem.pureValueFun remOptCounterexampleAmbiguity
              (1 : Fin 2).succ (remOptCounterexampleProblem.transition 1 x₂ (uZero 1).1 ξ.1,
                remOptCounterexampleProblem.appendHistory h₂ ξ) = 0 :=
            pureValueFun_last remOptCounterexampleProblem remOptCounterexampleAmbiguity _
          rw [hlast]
          change (1 : ℝ) * (0 : ℝ) + 0 = 0
          ring
        dsimp only
        rw [StochasticControlProblem.pureStageExp_def, hconst, integral_const]
        simp [probReal_univ]
      · have hconst : (fun ξ : remOptCounterexampleProblem.DistElem 1 ↦
            remOptCounterexampleProblem.stageCost 1 x₂ (uZero 1).1 ξ.1 +
              remOptCounterexampleProblem.pureValueFun
                remOptCounterexampleAmbiguity (1 : Fin 2).succ
                (remOptCounterexampleProblem.transition 1 x₂ (uZero 1).1 ξ.1,
                  remOptCounterexampleProblem.appendHistory h₂ ξ)) = fun _ ↦ (0 : ℝ) := by
          ext ξ
          have hlast : remOptCounterexampleProblem.pureValueFun remOptCounterexampleAmbiguity
              (1 : Fin 2).succ (remOptCounterexampleProblem.transition 1 x₂ (uZero 1).1 ξ.1,
                remOptCounterexampleProblem.appendHistory h₂ ξ) = 0 :=
            pureValueFun_last remOptCounterexampleProblem remOptCounterexampleAmbiguity _
          rw [hlast]
          change (1 : ℝ) * (0 : ℝ) + 0 = 0
          ring
        dsimp only
        rw [StochasticControlProblem.pureStageExp_def, hconst, integral_const]
        simp [probReal_univ]
    simp only [mem_ofPred_eq] at hineq
    rw [hobj_π, hobj_0] at hineq
    linarith
  exact ⟨remOptCounterexampleProblem, remOptCounterexampleAmbiguity, x₁, π,
    hP, hM, fun _ _ _ ↦ rfl, hmin, hnot_bell⟩

end GameVerification

/-! ### Nested Risk-Averse Formulation -/

namespace StochasticControlProblem

variable {T : ℕ} (P : StochasticControlProblem T)

/-- One-step conditional risk mapping $\mathcal{R}_t : \mathcal{Z}_t \to \mathcal{Z}_{t-1}$
mapping $Z_t$ to $\xi_{[t-1]} \mapsto \sup_{P_t \in \mathcal{P}_t^{\xi_{[t-1]}}}
\int_{\Xi_t} Z_t(\xi_{[t-1]}, \xi_t)\,dP_t(\xi_t)$. -/
noncomputable def nestedOneStepRisk (M : P.AmbiguityMultifunction) (t : Fin T)
    (Zt : P.DistHistory t.succ → ℝ) (h : P.DistHistory t.castSucc) : ℝ :=
  sSup ((fun Pt : ProbabilityMeasure (P.DistElem t) ↦
    ∫ ξ : P.DistElem t, Zt (P.appendHistory h ξ) ∂(Pt : Measure (P.DistElem t))) '' M t h)

/-- Suffix nested risk functional $\mathcal{R}_{k+1} \circ \cdots \circ \mathcal{R}_T$ mapping
terminal random variables $Z_T : \Xi_{[T]} \to \mathbb{R}$ to history-dependent functions on
$\Xi_{[k]}$. -/
noncomputable def nestedSuffixRisk (M : P.AmbiguityMultifunction) :
    ∀ k : Fin (T + 1), (P.DistHistory (Fin.last T) → ℝ) → (P.DistHistory k → ℝ) :=
  Fin.reverseInduction id fun t Rnext ZT ↦ P.nestedOneStepRisk M t (Rnext ZT)

/-- Composite nested risk functional $\mathcal{R}_T(Z_T) := \mathcal{R}_1(\mathcal{R}_2(\cdots
\mathcal{R}_T(Z_T)))$. -/
noncomputable def nestedCompositeRisk (M : P.AmbiguityMultifunction)
    (ZT : P.DistHistory (Fin.last T) → ℝ) : ℝ :=
  P.nestedSuffixRisk M 0 ZT P.emptyHistory

/-- Nested distributionally robust stochastic optimal control value over all pure policies whose
intermediate nested risk iterates `nestedSuffixRisk M k (P.totalCost π x₁)` are Borel measurable.
-/
noncomputable def nestedProblemValue (M : P.AmbiguityMultifunction) (x₁ : P.StateSpace 0) : ℝ :=
  sInf ((fun π : P.PurePolicy ↦ P.nestedCompositeRisk M (P.totalCost π x₁)) ''
    {π : P.PurePolicy |
      ∀ k : Fin (T + 1), Measurable (P.nestedSuffixRisk M k (P.totalCost π x₁))})

end StochasticControlProblem

section NestedRiskEquivalence

open StochasticControlProblem

@[simp] lemma nestedSuffixRisk_last {T : ℕ} (P : StochasticControlProblem T)
    (M : P.AmbiguityMultifunction) (ZT : P.DistHistory (Fin.last T) → ℝ) :
    P.nestedSuffixRisk M (Fin.last T) ZT = ZT := by
  simp [nestedSuffixRisk]

@[simp] lemma nestedSuffixRisk_castSucc {T : ℕ} (P : StochasticControlProblem T)
    (M : P.AmbiguityMultifunction) (t : Fin T) (ZT : P.DistHistory (Fin.last T) → ℝ) :
    P.nestedSuffixRisk M t.castSucc ZT =
      P.nestedOneStepRisk M t (P.nestedSuffixRisk M t.succ ZT) := by
  simp only [nestedSuffixRisk, Fin.reverseInduction_castSucc]

private lemma nestedOneStepRisk_le_nestedOneStepRisk {T : ℕ} {P : StochasticControlProblem T}
    {M : P.AmbiguityMultifunction} (hM : P.IsContinuousAmbiguity M) (t : Fin T)
    {Z₁ Z₂ : P.DistHistory t.succ → ℝ}
    (hZ₂_bdd : ∀ h, BddAbove ((fun Pt : ProbabilityMeasure (P.DistElem t) ↦
      ∫ ξ : P.DistElem t, Z₂ (P.appendHistory h ξ) ∂(Pt : Measure (P.DistElem t))) '' M t h))
    (hZ₂_int : ∀ (h : P.DistHistory t.castSucc) (Pt : ProbabilityMeasure (P.DistElem t)),
      Pt ∈ M t h → Integrable (fun ξ : P.DistElem t ↦ Z₂ (P.appendHistory h ξ))
        (Pt : Measure (P.DistElem t)))
    (hZ₁_int : ∀ (h : P.DistHistory t.castSucc) (Pt : ProbabilityMeasure (P.DistElem t)),
      Pt ∈ M t h → Integrable (fun ξ : P.DistElem t ↦ Z₁ (P.appendHistory h ξ))
        (Pt : Measure (P.DistElem t)))
    (hle : ∀ h', Z₁ h' ≤ Z₂ h') (h : P.DistHistory t.castSucc) :
    P.nestedOneStepRisk M t Z₁ h ≤ P.nestedOneStepRisk M t Z₂ h := by
  let P₀ := Classical.choose ((hM.apply t).nonempty h)
  have hP₀ : P₀ ∈ M t h := Classical.choose_spec ((hM.apply t).nonempty h)
  refine csSup_le ⟨_, P₀, hP₀, rfl⟩ ?_
  rintro _ ⟨Pt, hPt, rfl⟩
  exact (integral_mono (hZ₁_int h Pt hPt) (hZ₂_int h Pt hPt)
    fun ξ ↦ hle (P.appendHistory h ξ)).trans (le_csSup (hZ₂_bdd h) ⟨Pt, hPt, rfl⟩)

private lemma abs_nestedSuffixRisk_le {T : ℕ} {P : StochasticControlProblem T}
    (hP : P.IsCompactContinuousProblem) {M : P.AmbiguityMultifunction}
    (hM : P.IsContinuousAmbiguity M) (π : P.PurePolicy) (x₁ : P.StateSpace 0)
    (k : Fin (T + 1)) :
    ∃ Bk : ℝ, 0 ≤ Bk ∧
      ∀ h : P.DistHistory k, |P.nestedSuffixRisk M k (P.totalCost π x₁) h| ≤ Bk := by
  induction k using Fin.reverseInduction with
  | last =>
      obtain ⟨B, hB0, hB⟩ := P.exists_abs_totalCost_le hP x₁
      exact ⟨B, hB0, fun h ↦ by rw [nestedSuffixRisk_last]; exact hB π h⟩
  | cast t ih =>
      obtain ⟨Bnext, hBnext0, hBnext⟩ := ih
      refine ⟨Bnext, hBnext0, fun h ↦ ?_⟩
      rw [nestedSuffixRisk_castSucc]
      have hne : (M t h).Nonempty := (hM.apply t).nonempty h
      let P₀ := hne.some
      have hP₀ : P₀ ∈ M t h := hne.some_mem
      have hpt_bound (Pt : ProbabilityMeasure (P.DistElem t)) :
          |∫ ξ : P.DistElem t,
            P.nestedSuffixRisk M t.succ (P.totalCost π x₁) (P.appendHistory h ξ)
            ∂(Pt : Measure (P.DistElem t))| ≤ Bnext := by
        by_cases hint : Integrable (fun ξ : P.DistElem t ↦
            P.nestedSuffixRisk M t.succ (P.totalCost π x₁) (P.appendHistory h ξ))
            (Pt : Measure (P.DistElem t))
        · exact (abs_integral_le_integral_abs).trans
            ((integral_mono hint.abs (integrable_const Bnext) fun ξ ↦ hBnext _).trans_eq
              (by simp [probReal_univ]))
        · rw [integral_undef hint, abs_zero]
          exact hBnext0
      have hbdd : BddAbove ((fun Pt : ProbabilityMeasure (P.DistElem t) ↦
          ∫ ξ : P.DistElem t,
            P.nestedSuffixRisk M t.succ (P.totalCost π x₁) (P.appendHistory h ξ)
            ∂(Pt : Measure (P.DistElem t))) '' M t h) := by
        refine ⟨Bnext, ?_⟩
        rintro _ ⟨Pt, _, rfl⟩
        exact (le_abs_self _).trans (hpt_bound Pt)
      refine abs_le.mpr ⟨?_, ?_⟩
      · exact (neg_le_of_abs_le (hpt_bound P₀)).trans (le_csSup hbdd ⟨P₀, hP₀, rfl⟩)
      · refine csSup_le (hne.image _) ?_
        rintro _ ⟨Pt, _, rfl⟩
        exact (le_abs_self _).trans (hpt_bound Pt)

/-- **Equivalence of Nested Risk-Averse Formulation and Dynamic Programming**: under
`IsCompactContinuousProblem` and `IsContinuousAmbiguity`:
1. Every Bellman-optimal pure policy $\bar{\pi}$ has Borel-measurable intermediate nested risk
   iterates `nestedSuffixRisk M k (P.totalCost π x₁)` and satisfies
   $\mathcal{R}_T(Z^{\bar{\pi}}) = \mathcal{V}_1(x_1)$.
2. For every pure policy $\pi \in \Pi$ whose intermediate nested risk functions are measurable,
   $\mathcal{V}_1(x_1) \le \mathcal{R}_T(Z^\pi)$.
3. The nested problem value `P.nestedProblemValue M x₁` equals $\mathcal{V}_1(x_1)$ and
   `P.pureGameValue M x₁`, and every Bellman-optimal pure policy minimizes the nested composite
   risk over the measurable-iterate policy domain. -/
theorem nestedRisk_eq_pureValueFun_and_bellmanOptimal_isMinOn {T : ℕ}
    {P : StochasticControlProblem T} (hP : P.IsCompactContinuousProblem)
    {M : P.AmbiguityMultifunction} (hM : P.IsContinuousAmbiguity M) (x₁ : P.StateSpace 0) :
    (∀ {π : P.PurePolicy}, P.IsPureBellmanOptimalPolicy M π →
      (∀ k : Fin (T + 1), Measurable (P.nestedSuffixRisk M k (P.totalCost π x₁))) ∧
      P.nestedCompositeRisk M (P.totalCost π x₁) = P.pureValueFun M 0 (x₁, P.emptyHistory) ∧
      IsMinOn (fun π' : P.PurePolicy ↦ P.nestedCompositeRisk M (P.totalCost π' x₁))
        {π' : P.PurePolicy |
          ∀ k : Fin (T + 1), Measurable (P.nestedSuffixRisk M k (P.totalCost π' x₁))} π) ∧
    (∀ {π : P.PurePolicy},
      (∀ k : Fin (T + 1), Measurable (P.nestedSuffixRisk M k (P.totalCost π x₁))) →
      P.pureValueFun M 0 (x₁, P.emptyHistory) ≤ P.nestedCompositeRisk M (P.totalCost π x₁)) ∧
    P.nestedProblemValue M x₁ = P.pureValueFun M 0 (x₁, P.emptyHistory) ∧
    P.nestedProblemValue M x₁ = P.pureGameValue M x₁ := by
  have hpot_cont_step (π : P.PurePolicy) (t : Fin T) (h : P.DistHistory t.castSucc) :
      Continuous (fun ξ : P.DistElem t ↦
        gamePrefixPotential P M π x₁ t.succ (P.appendHistory h ξ)) := by
    have : CompactSpace (P.DistElem t) := hP.compactSpace_distElem t
    let c : ℝ := ∑ s : Fin t.castSucc.1, P.stageCost (P.distIndex t.castSucc s)
      (P.rolloutState π x₁ (P.distIndex t.castSucc s).castSucc (P.prefixHistory h s))
      (P.rolloutCtrl π x₁ (P.distIndex t.castSucc s) (P.prefixHistory h s)).1 (h s).1
    have hfun : (fun ξ : P.DistElem t ↦ gamePrefixPotential P M π x₁ t.succ (P.appendHistory h ξ)) =
        fun ξ : P.DistElem t ↦ c +
          (P.stageCost t (P.rolloutState π x₁ t.castSucc h) (P.rolloutCtrl π x₁ t h).1 ξ.1 +
            P.pureValueFun M t.succ (P.transition t (P.rolloutState π x₁ t.castSucc h)
              (P.rolloutCtrl π x₁ t h).1 ξ.1, P.appendHistory h ξ)) := by
      ext ξ
      have heq := congrArg (gamePrefixPotential P M π x₁ t.succ)
        (appendHistoryMeasurableEquiv_apply P t (h, ξ)).symm
      dsimp only [gamePrefixPotential] at heq ⊢
      change (∑ s : Fin (t.1 + 1), _) + _ = _; rw [Fin.sum_univ_castSucc]
      simp only [rolloutState_succ, initHistory_appendHistory, lastDist_appendHistory,
        rolloutCtrl_def, prefixHistory_appendHistory_castSucc, appendHistory_castSucc,
        prefixHistory_appendHistory_last, appendHistory_last]
      have hterm_eq : P.stageCost (P.distIndex t.succ (Fin.last t.1))
          (P.rolloutState π x₁ (P.distIndex t.succ (Fin.last t.1)).castSucc h)
          (π (P.distIndex t.succ (Fin.last t.1))
            (P.rolloutState π x₁ (P.distIndex t.succ (Fin.last t.1)).castSucc h, h)).1 ξ.1 =
          P.stageCost t (P.rolloutState π x₁ t.castSucc h)
            (π t (P.rolloutState π x₁ t.castSucc h, h)).1 ξ.1 := rfl
      rw [hterm_eq]; change c + _ + _ = c + (_ + _); ring
    rw [hfun]
    have h1 : Continuous (fun ξ : P.DistElem t ↦
        (P.rolloutState π x₁ t.castSucc h, (P.rolloutCtrl π x₁ t h).1, ξ.1)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_subtype_val)
    exact continuous_const.add (((hP.continuous_stageCost t).comp h1).add
      ((continuous_pureValueFun hP hM t.succ).comp
        (((hP.continuous_transition t).comp h1).prodMk
          ((P.continuous_appendHistory t).comp
            ((continuous_const (y := h)).prodMk continuous_id)))))
  have hone_step_pot (π : P.PurePolicy) (t : Fin T) (h : P.DistHistory t.castSucc) :
      P.nestedOneStepRisk M t (gamePrefixPotential P M π x₁ t.succ) h =
        (∑ s : Fin t.castSucc.1, P.stageCost (P.distIndex t.castSucc s)
          (P.rolloutState π x₁ (P.distIndex t.castSucc s).castSucc (P.prefixHistory h s))
          (P.rolloutCtrl π x₁ (P.distIndex t.castSucc s) (P.prefixHistory h s)).1 (h s).1) +
        P.pureBellmanActionObj M t
          (P.rolloutState π x₁ t.castSucc h) h (P.rolloutCtrl π x₁ t h) := by
    let c : ℝ := ∑ s : Fin t.castSucc.1, P.stageCost (P.distIndex t.castSucc s)
      (P.rolloutState π x₁ (P.distIndex t.castSucc s).castSucc (P.prefixHistory h s))
      (P.rolloutCtrl π x₁ (P.distIndex t.castSucc s) (P.prefixHistory h s)).1 (h s).1
    have hpt (Pt : ProbabilityMeasure (P.DistElem t)) :
        ∫ ξ : P.DistElem t, gamePrefixPotential P M π x₁ t.succ (P.appendHistory h ξ)
          ∂(Pt : Measure (P.DistElem t)) =
        c + P.pureStageExp M t (P.rolloutState π x₁ t.castSucc h) h
          (P.rolloutCtrl π x₁ t h) Pt := by
      have heq := gamePrefixPotential_appendHistory_integral hP hM π x₁ t h Pt
      simpa only [appendHistoryMeasurableEquiv_apply] using heq
    have hset : ((fun Pt : ProbabilityMeasure (P.DistElem t) ↦
          ∫ ξ : P.DistElem t, gamePrefixPotential P M π x₁ t.succ (P.appendHistory h ξ)
            ∂(Pt : Measure (P.DistElem t))) '' M t h) =
        ((fun y : ℝ ↦ c + y) '' ((fun Pt : ProbabilityMeasure (P.DistElem t) ↦
          P.pureStageExp M t (P.rolloutState π x₁ t.castSucc h) h
            (P.rolloutCtrl π x₁ t h) Pt) '' M t h)) := by
      ext y; simp only [mem_image]
      refine ⟨fun ⟨Pt, hPt, hy⟩ ↦ ⟨_, ⟨Pt, hPt, rfl⟩, by rw [← hpt Pt, hy]⟩,
        fun ⟨_, ⟨Pt, hPt, rfl⟩, hy⟩ ↦ ⟨Pt, hPt, by rw [hpt Pt, hy]⟩⟩
    dsimp only [StochasticControlProblem.nestedOneStepRisk]
    rw [StochasticControlProblem.pureBellmanActionObj_def, hset]
    exact (Monotone.map_csSup_of_continuousAt (f := fun y : ℝ ↦ c + y)
      (continuous_const.add continuous_id).continuousAt (fun _ _ hab ↦ add_le_add le_rfl hab)
      (((hM.apply t).nonempty h).image _)
      (bddAbove_pureStageExp hP hM t _ h _)).symm
  have hpot_int (π : P.PurePolicy) (t : Fin T) (h : P.DistHistory t.castSucc)
      (Pt : ProbabilityMeasure (P.DistElem t)) :
      Integrable (fun ξ : P.DistElem t ↦
        gamePrefixPotential P M π x₁ t.succ (P.appendHistory h ξ))
        (Pt : Measure (P.DistElem t)) := by
    have : CompactSpace (P.DistElem t) := hP.compactSpace_distElem t
    exact (BoundedContinuousFunction.mkOfCompact ⟨_, hpot_cont_step π t h⟩).integrable _
  have hopt_id {π : P.PurePolicy} (hπ : P.IsPureBellmanOptimalPolicy M π)
      (k : Fin (T + 1)) :
      P.nestedSuffixRisk M k (P.totalCost π x₁) = gamePrefixPotential P M π x₁ k := by
    induction k using Fin.reverseInduction with
    | last =>
        ext ξ; rw [nestedSuffixRisk_last]
        simp only [gamePrefixPotential, totalCost_def, pureValueFun_last]; congr 1
    | cast t ih =>
        ext h; rw [nestedSuffixRisk_castSucc, ih, hone_step_pot π t h, gamePrefixPotential]
        congr 1
        exact IsPureBellmanOptimalPolicy.bellmanObj_eq_pureValueFun hP hM hπ t _ h
  have h1 {π : P.PurePolicy} (hπ : P.IsPureBellmanOptimalPolicy M π) :
      P.nestedCompositeRisk M (P.totalCost π x₁) = P.pureValueFun M 0 (x₁, P.emptyHistory) := by
    dsimp only [StochasticControlProblem.nestedCompositeRisk]
    rw [hopt_id hπ 0, gamePrefixPotential]
    change (∑ s : Fin 0, _) + P.pureValueFun M 0 (P.rolloutState π x₁ 0 P.emptyHistory, _) = _
    rw [Fin.sum_univ_zero, zero_add, rolloutState_zero]
  have h2 {π : P.PurePolicy}
      (hmeas : ∀ k : Fin (T + 1), Measurable (P.nestedSuffixRisk M k (P.totalCost π x₁))) :
      P.pureValueFun M 0 (x₁, P.emptyHistory) ≤ P.nestedCompositeRisk M (P.totalCost π x₁) := by
    have hle_k (k : Fin (T + 1)) (h : P.DistHistory k) :
        gamePrefixPotential P M π x₁ k h ≤ P.nestedSuffixRisk M k (P.totalCost π x₁) h := by
      induction k using Fin.reverseInduction with
      | last =>
          rw [nestedSuffixRisk_last]
          apply le_of_eq
          simp only [gamePrefixPotential, totalCost_def, pureValueFun_last]; congr 1
      | cast t ih =>
          rw [nestedSuffixRisk_castSucc]
          obtain ⟨Bnext, _, hBnext⟩ := abs_nestedSuffixRisk_le hP hM π x₁ t.succ
          have hR_int (h' : P.DistHistory t.castSucc)
              (Pt : ProbabilityMeasure (P.DistElem t)) (_ : Pt ∈ M t h') :
              Integrable (fun ξ : P.DistElem t ↦
                P.nestedSuffixRisk M t.succ (P.totalCost π x₁) (P.appendHistory h' ξ))
                (Pt : Measure (P.DistElem t)) :=
            Integrable.of_bound
              ((hmeas t.succ).comp ((P.appendHistoryMeasurableEquiv t).measurable.comp
                (measurable_const.prodMk measurable_id))).aestronglyMeasurable
              Bnext (ae_of_all _ fun ξ ↦ by rw [Real.norm_eq_abs]; exact hBnext _)
          have hR_bdd (h' : P.DistHistory t.castSucc) :
              BddAbove ((fun Pt : ProbabilityMeasure (P.DistElem t) ↦
                ∫ ξ : P.DistElem t,
                  P.nestedSuffixRisk M t.succ (P.totalCost π x₁) (P.appendHistory h' ξ)
                  ∂(Pt : Measure (P.DistElem t))) '' M t h') := by
            refine ⟨Bnext, ?_⟩
            rintro _ ⟨Pt, hPt, rfl⟩
            exact (le_abs_self _).trans ((abs_integral_le_integral_abs).trans
              ((integral_mono (hR_int h' Pt hPt).abs (integrable_const Bnext)
                fun ξ ↦ hBnext _).trans_eq (by simp [probReal_univ])))
          have hmono := nestedOneStepRisk_le_nestedOneStepRisk hM t
            hR_bdd hR_int (fun h' Pt _ ↦ hpot_int π t h' Pt)
            (fun h'' ↦ ih h'') h
          refine le_trans ?_ hmono
          rw [hone_step_pot π t h, gamePrefixPotential]
          refine add_le_add le_rfl ?_
          have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
          have hbell_cont : Continuous (P.pureBellmanActionObj M t
              (P.rolloutState π x₁ t.castSucc h) h) :=
            (continuous_pureBellmanActionObj hP hM t).comp
              ((continuous_const (y := (P.rolloutState π x₁ t.castSucc h, h))).prodMk continuous_id)
          rw [pureValueFun_castSucc]
          exact csInf_le (isCompact_univ.image hbell_cont).bddBelow
            ⟨P.rolloutCtrl π x₁ t h, mem_univ _, rfl⟩
    have h0 := hle_k 0 P.emptyHistory
    dsimp only [gamePrefixPotential] at h0
    change (∑ s : Fin 0, _) + P.pureValueFun M 0 (P.rolloutState π x₁ 0 P.emptyHistory, _) ≤ _
      at h0
    rw [Fin.sum_univ_zero, zero_add, rolloutState_zero] at h0
    exact h0
  have hopt_meas {π : P.PurePolicy} (hπ : P.IsPureBellmanOptimalPolicy M π)
      (k : Fin (T + 1)) : Measurable (P.nestedSuffixRisk M k (P.totalCost π x₁)) := by
    rw [hopt_id hπ k]
    exact (gamePrefixPotential_measurable_and_bound hP hM π x₁ k).1
  obtain ⟨πStar, hπStar⟩ := exists_optimal_purePolicy hP hM
  have hval : P.nestedProblemValue M x₁ = P.pureValueFun M 0 (x₁, P.emptyHistory) := by
    dsimp only [StochasticControlProblem.nestedProblemValue]
    refine le_antisymm ?_
      (le_csInf ⟨_, πStar, hopt_meas hπStar, rfl⟩ fun _ ⟨π, hm, hy⟩ ↦ hy ▸ h2 hm)
    have hbdd_inf : BddBelow ((fun π : P.PurePolicy ↦
        P.nestedCompositeRisk M (P.totalCost π x₁)) ''
          {π : P.PurePolicy |
            ∀ k : Fin (T + 1), Measurable (P.nestedSuffixRisk M k (P.totalCost π x₁))}) :=
      ⟨P.pureValueFun M 0 (x₁, P.emptyHistory), fun _ ⟨π, hm, hy⟩ ↦ hy ▸ h2 hm⟩
    exact (csInf_le hbdd_inf ⟨πStar, hopt_meas hπStar, rfl⟩).trans_eq (h1 hπStar)
  refine ⟨fun {π} hπ ↦ ⟨hopt_meas hπ, h1 hπ, fun π' hπ' ↦ ?_⟩, h2, hval,
    hval.trans (pureGameValue_eq_pureValueFun_and_bellmanOptimal_isMinOn hP hM x₁).1.symm⟩
  simp only [mem_ofPred_eq]
  exact (h1 hπ).trans_le (h2 hπ')

end NestedRiskEquivalence

/-! ### Stagewise Independence Setting -/

namespace StochasticControlProblem

variable {T : ℕ} (P : StochasticControlProblem T)

/-- Stagewise independence of the ambiguity sets: at every stage `t`,
$\mathcal{P}_t^{\xi_{[t-1]}} = \mathcal{P}_t$ is independent of the disturbance history
$\xi_{[t-1]}$. -/
def IsStagewiseIndependentAmbiguity (M : P.AmbiguityMultifunction) : Prop :=
  ∀ (t : Fin T) (h₁ h₂ : P.DistHistory t.castSucc), M t h₁ = M t h₂

/-- Static product ambiguity set $\mathcal{P} := \{P_1 \times \cdots \times P_T : P_t \in
\mathcal{P}_t, t = 1, \ldots, T\}$. -/
def productAmbiguitySet (PSet : ∀ t : Fin T, Set (ProbabilityMeasure (P.DistElem t))) :
    Set (ProbabilityMeasure (P.DistHistory (Fin.last T))) :=
  {Q | ∃ Pₘ : ∀ t : Fin T, ProbabilityMeasure (P.DistElem t),
    (∀ t, Pₘ t ∈ PSet t) ∧ Q = P.prodDistLaw Pₘ}

/-- Static product distributionally robust optimal control value
$\inf_{\pi \in \Pi} \sup_{P \in \mathcal{P}} \mathbb{E}^{\pi}_{\xi_{[T]} \sim P}[Z^\pi]$. -/
noncomputable def staticProductRobustValue
    (PSet : ∀ t : Fin T, Set (ProbabilityMeasure (P.DistElem t))) (x₁ : P.StateSpace 0) : ℝ :=
  sInf ((fun π : P.PurePolicy ↦
    sSup ((fun Q : ProbabilityMeasure (P.DistHistory (Fin.last T)) ↦
      P.riskNeutralExpectedCost π x₁ Q) '' P.productAmbiguitySet PSet)) '' Set.univ)

end StochasticControlProblem

section StagewiseIndependence

open StochasticControlProblem

/-- Under stagewise independence (`M t _ = PSet t`), if each static ambiguity set `PSet t` is
nonempty and weak$^*$-closed, then `M` is automatically continuous. -/
theorem isContinuousAmbiguity_of_stagewiseIndependent {T : ℕ}
    {P : StochasticControlProblem T} (hP : P.IsCompactContinuousProblem)
    (PSet : ∀ t : Fin T, Set (ProbabilityMeasure (P.DistElem t)))
    (hne : ∀ t : Fin T, (PSet t).Nonempty) (hcl : ∀ t : Fin T, IsClosed (PSet t)) :
    P.IsContinuousAmbiguity (fun t _ ↦ PSet t) := by
  intro t
  have : CompactSpace (P.DistElem t) := hP.compactSpace_distElem t
  have : Nonempty (ProbabilityMeasure (P.DistElem t)) :=
    ⟨⟨Measure.dirac (hP.nonempty_distElem t).some, Measure.dirac.isProbabilityMeasure⟩⟩
  exact isContinuousMultifunction_const (hne t) (hcl t)

/-- Under stagewise independence, both the pure value function $\mathcal{V}_k(x_k, \xi_{[k-1]})$
and the randomized value function $V_k(x_k, \xi_{[k-1]})$ are independent of the disturbance
history $\xi_{[k-1]}$, and there exists a Borel-measurable Markov optimal policy $\bar{\pi}_t(x_t)$
for the pure dynamic programming equation. -/
theorem valueFun_history_indep_and_exists_markov_optimal_of_stagewiseIndependent {T : ℕ}
    {P : StochasticControlProblem T} (hP : P.IsCompactContinuousProblem)
    {M : P.AmbiguityMultifunction} (hM : P.IsContinuousAmbiguity M)
    (hind : P.IsStagewiseIndependentAmbiguity M) :
    (∀ (k : Fin (T + 1)) (x : P.StateSpace k) (h₁ h₂ : P.DistHistory k),
      P.pureValueFun M k (x, h₁) = P.pureValueFun M k (x, h₂) ∧
      P.randValueFun M k (x, h₁) = P.randValueFun M k (x, h₂)) ∧
    ∃ κ : P.MarkovPolicy, P.IsPureBellmanOptimalPolicy M κ.toPurePolicy := by
  have hv_ind : ∀ (k : Fin (T + 1)) (x : P.StateSpace k) (h₁ h₂ : P.DistHistory k),
      P.pureValueFun M k (x, h₁) = P.pureValueFun M k (x, h₂) ∧
      P.randValueFun M k (x, h₁) = P.randValueFun M k (x, h₂) := by
    intro k
    induction k using Fin.reverseInduction with
    | last =>
        intro x h₁ h₂
        simp only [pureValueFun_last, randValueFun_last, and_self]
    | cast t ih =>
        intro x h₁ h₂
        have hpure_eq : P.pureValueFun M t.castSucc (x, h₁) =
            P.pureValueFun M t.castSucc (x, h₂) := by
          simp only [pureValueFun_castSucc]
          refine congrArg sInf (Set.image_congr fun u _ ↦ ?_)
          simp only [StochasticControlProblem.pureBellmanActionObj_def,
            StochasticControlProblem.pureStageExp_def]
          rw [hind t h₁ h₂]
          refine congrArg sSup (Set.image_congr fun Pt _ ↦ ?_)
          refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
          dsimp only
          rw [(ih _ _ (P.appendHistory h₂ ξ)).1]
        have hrand_eq : P.randValueFun M t.castSucc (x, h₁) =
            P.randValueFun M t.castSucc (x, h₂) := by
          simp only [randValueFun_castSucc]
          refine congrArg sInf (Set.image_congr fun μt _ ↦ ?_)
          simp only [StochasticControlProblem.randBellmanObj_def,
            StochasticControlProblem.randStageExp_def]
          rw [hind t h₁ h₂]
          refine congrArg sSup (Set.image_congr fun Pt _ ↦ ?_)
          refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
          dsimp only
          rw [(ih _ _ (P.appendHistory h₂ p.2)).2]
        exact ⟨hpure_eq, hrand_eq⟩
  have hmarkov : ∃ κ : P.MarkovPolicy, P.IsPureBellmanOptimalPolicy M κ.toPurePolicy := by
    have hstage (t : Fin T) :
        ∃ κt : P.StateSpace t.castSucc → P.CtrlElem t,
          Measurable κt ∧ ∀ x : P.StateSpace t.castSucc,
            IsMinOn (P.pureBellmanActionObj M t x (hP.nonempty_distHistory t.castSucc).some)
              Set.univ (κt x) := by
      have : CompactSpace (P.CtrlElem t) := hP.compactSpace_ctrlElem t
      have : Nonempty (P.CtrlElem t) := hP.nonempty_ctrlElem t
      have : PolishSpace (P.CtrlElem t) := hP.polishSpace_ctrlElem t
      let h₀ := (hP.nonempty_distHistory t.castSucc).some
      have hcont : Continuous (Function.uncurry (fun x u ↦ P.pureBellmanActionObj M t x h₀ u)) :=
        (continuous_pureBellmanActionObj hP hM t).comp
          ((continuous_fst.prodMk (continuous_const (y := h₀))).prodMk continuous_snd)
      refine Continuous.exists_measurable_isMinOn hcont fun x ↦ ?_
      obtain ⟨u, hmin, _⟩ := exists_mem_pureBellmanArgmin hP hM t x h₀
      exact ⟨u, hmin⟩
    choose κf hκ_meas hκ_min using hstage
    let κ : P.MarkovPolicy := ⟨κf, hκ_meas⟩
    refine ⟨κ, fun t x h u hu ↦ ?_⟩
    have hobj_eq (u' : P.CtrlElem t) :
        P.pureBellmanActionObj M t x h u' =
          P.pureBellmanActionObj M t x (hP.nonempty_distHistory t.castSucc).some u' := by
      simp only [StochasticControlProblem.pureBellmanActionObj_def,
        StochasticControlProblem.pureStageExp_def]
      rw [hind t h (hP.nonempty_distHistory t.castSucc).some]
      refine congrArg sSup (Set.image_congr fun Pt _ ↦ ?_)
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      rw [(hv_ind t.succ _ _ (P.appendHistory _ ξ)).1]
    simp only [mem_ofPred_eq] at hu ⊢
    rw [hobj_eq (κ.toPurePolicy t (x, h)), hobj_eq u]
    exact hκ_min t x hu
  exact ⟨hv_ind, hmarkov⟩

private noncomputable def naturePolicyOfProduct {T : ℕ} (P : StochasticControlProblem T)
    (Pₘ : ∀ t : Fin T, ProbabilityMeasure (P.DistElem t)) : P.NaturePolicy where
  choose t _ := Pₘ t
  measurable_choose _ := measurable_const

private lemma jointNatureLaw_naturePolicyOfProduct {T : ℕ} (P : StochasticControlProblem T)
    (Pₘ : ∀ t : Fin T, ProbabilityMeasure (P.DistElem t)) :
    P.jointNatureLaw (naturePolicyOfProduct P Pₘ) = P.prodDistLaw Pₘ := by
  have hk (k : Fin (T + 1)) :
      (P.prefixNatureLaw (naturePolicyOfProduct P Pₘ) k : Measure (P.DistHistory k)) =
        Measure.pi fun s : Fin k.1 ↦ (Pₘ (P.distIndex k s) : Measure _) := by
    induction k using Fin.induction with
    | zero =>
        rw [prefixNatureLaw_zero]
        symm
        refine Measure.pi_eq fun s _ ↦ ?_
        have huniv : Set.univ.pi s = {P.emptyHistory} := by
          ext h; simp only [mem_univ_pi, mem_singleton_iff]
          exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 ⟨i.1, by simpa using i.2⟩,
            fun _ i ↦ Fin.elim0 ⟨i.1, by simpa using i.2⟩⟩
        have : IsEmpty (Fin (0 : Fin (T + 1)).1) := ⟨fun i ↦ Fin.elim0 ⟨i.1, by simpa using i.2⟩⟩
        rw [huniv]
        dsimp only [ProbabilityMeasure.coe_mk]
        rw [Measure.dirac_apply' _ (MeasurableSet.singleton _),
          Set.indicator_of_mem (mem_singleton _), Finset.univ_eq_empty, Finset.prod_empty]
        simp only [Pi.one_apply]
    | succ t ih =>
        have hker : (naturePolicyOfProduct P Pₘ).toKernel t =
            Kernel.const _ (Pₘ t : Measure (P.DistElem t)) :=
          Kernel.ext fun _ ↦ rfl
        rw [prefixNatureLaw_succ, ih, hker, Measure.compProd_const]
        refine (Measure.pi_eq fun s hs ↦ ?_).symm
        let s' : ∀ j : Fin t.castSucc.1, Set (P.DistElem (P.distIndex t.castSucc j)) :=
          fun j ↦ s j.castSucc
        have hpre : (P.appendHistoryMeasurableEquiv t) ⁻¹' (Set.univ.pi s) =
            (Set.univ.pi s') ×ˢ (s (Fin.last t.1)) := by
          ext ⟨h, ξ⟩
          simp only [mem_preimage, appendHistoryMeasurableEquiv_apply, mem_univ_pi, mem_prod, s']
          refine ⟨fun H ↦ ⟨fun j ↦ ?_, ?_⟩, fun ⟨H1, H2⟩ i ↦ ?_⟩
          · simpa only [appendHistory_castSucc] using H j.castSucc
          · simpa only [appendHistory_last] using H (Fin.last t.1)
          · induction i using Fin.lastCases with
            | last => simpa only [appendHistory_last] using H2
            | cast j => simpa only [appendHistory_castSucc] using H1 j
        rw [Measure.map_apply (P.appendHistoryMeasurableEquiv t).measurable
          (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi]
        erw [Fin.prod_univ_castSucc]; rfl
  exact Subtype.ext (hk (Fin.last T))

/-- **Static product ambiguity bound**: when $\mathcal{M}_t(\cdot) \equiv \mathcal{P}_t$, the
static product distributionally robust optimal value is bounded above by the dynamic game and
Bellman value $\mathcal{V}_1(x_1)$. -/
theorem staticProductRobustValue_le_pureValueFun {T : ℕ}
    {P : StochasticControlProblem T} (hP : P.IsCompactContinuousProblem)
    (PSet : ∀ t : Fin T, Set (ProbabilityMeasure (P.DistElem t)))
    (hne : ∀ t : Fin T, (PSet t).Nonempty) (hcl : ∀ t : Fin T, IsClosed (PSet t))
    (x₁ : P.StateSpace 0) :
    P.staticProductRobustValue PSet x₁ ≤
      P.pureValueFun (fun t _ ↦ PSet t) 0 (x₁, P.emptyHistory) := by
  let M : P.AmbiguityMultifunction := fun t _ ↦ PSet t
  have hM : P.IsContinuousAmbiguity M :=
    isContinuousAmbiguity_of_stagewiseIndependent hP PSet hne hcl
  obtain ⟨πStar, hπStar⟩ := exists_optimal_purePolicy hP hM
  have hprod_ne : (P.productAmbiguitySet PSet).Nonempty :=
    ⟨P.prodDistLaw fun t ↦ (hne t).some, fun t ↦ (hne t).some, fun t ↦ (hne t).some_mem, rfl⟩
  have hbdd_all (π : P.PurePolicy) :
      BddAbove ((fun Q : ProbabilityMeasure (P.DistHistory (Fin.last T)) ↦
        P.riskNeutralExpectedCost π x₁ Q) '' P.productAmbiguitySet PSet) := by
    obtain ⟨B, _, hB⟩ := P.exists_abs_totalCost_le hP x₁
    refine ⟨B, ?_⟩
    rintro _ ⟨Q, _, rfl⟩
    exact (le_abs_self _).trans ((abs_integral_le_integral_abs).trans
      ((integral_mono (P.integrable_totalCost hP π x₁ Q).abs (integrable_const B)
        fun ξ ↦ hB π ξ).trans_eq (by simp [probReal_univ])))
  have hlb : BddBelow ((fun π : P.PurePolicy ↦
      sSup ((fun Q : ProbabilityMeasure (P.DistHistory (Fin.last T)) ↦
        P.riskNeutralExpectedCost π x₁ Q) '' P.productAmbiguitySet PSet)) '' Set.univ) := by
    obtain ⟨B, hB0, hB⟩ := P.exists_abs_totalCost_le hP x₁
    refine ⟨-B, ?_⟩
    rintro _ ⟨π, -, rfl⟩
    obtain ⟨Q₀, hQ₀⟩ := hprod_ne
    have hq_ge : -B ≤ P.riskNeutralExpectedCost π x₁ Q₀ :=
      neg_le_of_abs_le ((abs_integral_le_integral_abs).trans
        ((integral_mono (P.integrable_totalCost hP π x₁ Q₀).abs (integrable_const B)
          fun ξ ↦ hB π ξ).trans_eq (by simp [probReal_univ])))
    exact hq_ge.trans (le_csSup (hbdd_all π) ⟨Q₀, hQ₀, rfl⟩)
  refine (csInf_le hlb ⟨πStar, mem_univ _, rfl⟩).trans ?_
  refine csSup_le (hprod_ne.image _) ?_
  rintro _ ⟨Q, ⟨Pₘ, hPₘ, rfl⟩, rfl⟩
  rw [← jointNatureLaw_naturePolicyOfProduct P Pₘ]
  exact pureGameExpectedCost_le_pureValueFun_of_bellmanOptimal hP hM hπStar
    (fun t _ ↦ hPₘ t) x₁

end StagewiseIndependence

end Papers.arxiv_2406_05648
