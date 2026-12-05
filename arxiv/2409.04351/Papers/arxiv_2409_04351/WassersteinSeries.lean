module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunus Emre Demirci, Ali Devran Kara, Serdar
   Yüksel, "Refined Bounds on Near Optimality Finite Window Policies in POMDPs and Their
   Reinforcement Learning", arXiv:2409.04351, https://arxiv.org/abs/2409.04351v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04351.FiniteWindow

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Integral
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Wasserstein Filter Stability Series and Finite-Window Error Bounds

Formalizes Sections 4.1 and 4.2 of Demirci, Kara, and Yüksel (`arXiv:2409.04351v1`):
- `MainAssumption`: Assumption `main_assumption` (`L593–618`) on compact state space diameter,
  total-variation Lipschitz continuity of the transition kernel, and Lipschitz continuity and
  boundedness of the stage cost.
- `obsProb_tvDist_le_alpha_mul_wassersteinOne`: Lemma `y_x` (`L635–670`, Assumption 1(iii) only).
- `expectedWassersteinStability`, `value_diff_le_wasserstein_series`, and
  `policy_loss_le_wasserstein_series`: Theorems `J_diff` (`L620–727`) and `J_diff_policy`
  (`L732–789`), proved unconditionally over $I_0^N$ (`L712, L768, L784`; conditional `L624, L737`
  disproved in `Errata.lean`).

## Source correspondence (`Refined_Window_L.tex`)
- `\label{main_assumption}` (`L593–618`): `MainAssumption`.
- `\label{y_x}` (`L635–670`): `obsProb_tvDist_le_alpha_mul_wassersteinOne`.
- `\label{barLW1}` (`L628`), `\label{J_diff}` (`L620–727`), `\label{J_diff_policy}` (`L732–789`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2409_04351

section MainAssumptionSection

variable {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]

/-- Regularity assumptions (`Assumption main_assumption`, `L593–618`) on a POMDP over a compact
metric state space `(X, d)`: total-variation Lipschitz continuity of the controlled transition
kernel $\mathcal{T}(\cdot \mid x, u)$, Lipschitz continuity of the stage cost $c(x, u)$ in $x$,
and uniform boundedness of $c(x, u)$. -/
structure MainAssumption [PseudoMetricSpace X] (m : POMDPModel X Y U) where
  /-- Transition-kernel total variation Lipschitz constant $\alpha \ge 0$. -/
  alpha : ℝ≥0
  /-- Total-variation Lipschitz bound
  $\|\mathcal{T}(\cdot \mid x, u) - \mathcal{T}(\cdot \mid x', u)\|_{TV} \le \alpha d(x, x')$. -/
  trans_tv_lipschitz : ∀ (x x' : X) (u : U),
    tvDist (actionKernel m u x) (actionKernel m u x') ≤ (alpha : ℝ) * dist x x'
  /-- Stage-cost Lipschitz constant $K_1 \ge 0$. -/
  costLip : ℝ≥0
  /-- Stage-cost Lipschitz bound $|c(x, u) - c(x', u)| \le K_1 d(x, x')$. -/
  cost_lipschitz : ∀ (x x' : X) (u : U),
    |m.cost x u - m.cost x' u| ≤ (costLip : ℝ) * dist x x'
  /-- Uniform stage-cost bound $\|c\|_\infty \ge 0$. -/
  costBound : ℝ
  /-- Nonnegativity of $\|c\|_\infty$. -/
  costBound_nonneg : 0 ≤ costBound
  /-- Uniform bound $|c(x, u)| \le \|c\|_\infty$. -/
  cost_bounded : ∀ (x : X) (u : U), |m.cost x u| ≤ costBound

/-- State-space diameter $D = \mathrm{diam}(\mathbb{X})$. -/
noncomputable def stateDiam (X : Type*) [PseudoMetricSpace X] : ℝ :=
  Metric.diam (Set.univ : Set X)

lemma stateDiam_def (X : Type*) [PseudoMetricSpace X] :
    stateDiam X = Metric.diam (Set.univ : Set X) := by
  rw [stateDiam]

lemma stateDiam_nonneg (X : Type*) [PseudoMetricSpace X] : 0 ≤ stateDiam X :=
  Metric.diam_nonneg

end MainAssumptionSection

/-! ### Lemma `y_x`: One-Step Observation Total Variation vs. Wasserstein Distance -/

section ObsTvBound

lemma sum_obsLikelihood_eq_one {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y] [MeasurableSpace U]
    (m : POMDPModel X Y U) (x : X) :
    ∑ y' : Y, obsLikelihood m y' x = 1 := by
  have hunion := measureReal_biUnion_finset (μ := m.obsKernel x)
    (s := (Finset.univ : Finset Y)) (f := fun y' : Y ↦ ({y'} : Set Y))
    (fun y _ y' _ hyy' ↦ disjoint_singleton.mpr hyy')
    (fun y _ ↦ measurableSet_singleton y)
    (fun y _ ↦ measure_ne_top (m.obsKernel x) {y})
  have huniv : (⋃ b ∈ (Finset.univ : Finset Y), ({b} : Set Y)) = Set.univ := by
    ext y; simp
  rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one] at hunion
  exact hunion.symm

lemma integral_beliefStep_eq {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U]
    (m : POMDPModel X Y U) (z : BeliefSpace X) (u : U)
    {φ : X → ℝ} (hφ : IsBoundedMeasurable φ) :
    ∫ x₁, φ x₁ ∂((beliefStep m z u : BeliefSpace X) : Measure X) =
      ∫ x₀, kernelMarkovOp (actionKernel m u) φ x₀ ∂(z : Measure X) := by
  rw [beliefStep_coe]
  obtain ⟨hmeas, C, hC⟩ := hφ
  have hcomp : (actionKernel m u ∘ₘ (z : Measure X)) = (z : Measure X).bind (actionKernel m u) :=
    rfl
  rw [hcomp]
  have hint : Integrable φ ((z : Measure X).bind (actionKernel m u)) :=
    Integrable.of_bound hmeas.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  rw [Measure.integral_bind (actionKernel m u).measurable.aemeasurable hint]
  rfl

variable {X Y U : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y] [MeasurableSpace U]

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
private lemma sum_mul_obsProb_eq_integral (m : POMDPModel X Y U) (z : BeliefSpace X) (u : U)
    (f : Y → ℝ) :
    ∑ y' : Y, f y' * obsProb m z u y' =
      ∫ x₀, kernelMarkovOp (actionKernel m u)
        (fun x₁ ↦ ∑ y' : Y, f y' * obsLikelihood m y' x₁) x₀ ∂(z : Measure X) := by
  have hφ : IsBoundedMeasurable (fun x₁ ↦ ∑ y' : Y, f y' * obsLikelihood m y' x₁) := by
    refine ⟨Finset.measurable_sum _ fun y' _ ↦
      measurable_const.mul (measurable_obsLikelihood m y'),
      ∑ y' : Y, |f y'|, fun x₁ ↦ ?_⟩
    calc
      |∑ y' : Y, f y' * obsLikelihood m y' x₁|
          ≤ ∑ y' : Y, |f y' * obsLikelihood m y' x₁| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y' : Y, |f y'| := by
            refine Finset.sum_le_sum fun y' _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (obsLikelihood_nonneg m y' x₁)]
            exact mul_le_of_le_one_right (abs_nonneg _) (obsLikelihood_le_one m y' x₁)
  calc
    ∑ y' : Y, f y' * obsProb m z u y'
        = ∑ y' : Y, ∫ x₁, f y' * obsLikelihood m y' x₁
            ∂((beliefStep m z u : BeliefSpace X) : Measure X) := by
          refine Finset.sum_congr rfl fun y' _ ↦ ?_
          rw [obsProb_def, initObsProb_def, measureEval_apply, integral_const_mul]
    _ = ∫ x₁, (∑ y' : Y, f y' * obsLikelihood m y' x₁)
          ∂((beliefStep m z u : BeliefSpace X) : Measure X) := by
          classical
          have hint_sum : ∀ s : Finset Y,
              Integrable (fun x₁ ↦ ∑ y' ∈ s, f y' * obsLikelihood m y' x₁)
                ((beliefStep m z u : BeliefSpace X) : Measure X) ∧
              ∑ y' ∈ s, ∫ x₁, f y' * obsLikelihood m y' x₁
                ∂((beliefStep m z u : BeliefSpace X) : Measure X) =
              ∫ x₁, (∑ y' ∈ s, f y' * obsLikelihood m y' x₁)
                ∂((beliefStep m z u : BeliefSpace X) : Measure X) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
                have hint_a := (integrable_obsLikelihood m (beliefStep m z u) a).const_mul (f a)
                refine ⟨?_, ?_⟩
                · simp only [Finset.sum_insert ha]
                  exact hint_a.add ih.1
                · rw [Finset.sum_insert ha, ih.2, ← integral_add hint_a ih.1]
                  refine integral_congr_ae (Filter.Eventually.of_forall fun x₁ ↦ ?_)
                  simp [Finset.sum_insert ha]
          exact (hint_sum Finset.univ).2
    _ = ∫ x₀, kernelMarkovOp (actionKernel m u)
          (fun x₁ ↦ ∑ y' : Y, f y' * obsLikelihood m y' x₁) x₀ ∂(z : Measure X) :=
          integral_beliefStep_eq m z u hφ

/-- Lemma `y_x` (`L635–670`): under Assumption `main_assumption`-(iii) (`regularity`), the total
variation norm $\sum_{y' \in \mathbb{Y}} |P^{z_1}(Y_{t+1} = y' \mid (y, u)_{[t, t-N]}) -
P^{z_2}(Y_{t+1} = y' \mid (y, u)_{[t, t-N]})|$ between one-step observation predictions is at most
$\alpha W_1(z_1, z_2)$. -/
theorem obsProb_tvDist_le_alpha_mul_wassersteinOne {m : POMDPModel X Y U} {α : ℝ≥0}
    (hreg : ∀ x x' u, tvDist (actionKernel m u x) (actionKernel m u x') ≤ (α : ℝ) * dist x x')
    (z₁ z₂ : BeliefSpace X) (u : U) :
    ∑ y' : Y, |obsProb m z₁ u y' - obsProb m z₂ u y'| ≤
      (α : ℝ) * wassersteinOneDist z₁ z₂ := by
  classical
  let f : Y → ℝ := fun y' ↦ if obsProb m z₂ u y' ≤ obsProb m z₁ u y' then 1 else -1
  have hf_abs : ∀ y' : Y, |f y'| ≤ 1 := fun y' ↦ by
    dsimp only [f]; split_ifs <;> norm_num
  let φ : X → ℝ := fun x₁ ↦ ∑ y' : Y, f y' * obsLikelihood m y' x₁
  have hφ_meas : Measurable φ :=
    Finset.measurable_sum _ fun y' _ ↦ measurable_const.mul (measurable_obsLikelihood m y')
  have hφ_bound : ∀ x₁ : X, |φ x₁| ≤ 1 := by
    intro x₁
    calc
      |φ x₁| ≤ ∑ y' : Y, |f y' * obsLikelihood m y' x₁| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y' : Y, 1 * obsLikelihood m y' x₁ := by
            refine Finset.sum_le_sum fun y' _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (obsLikelihood_nonneg m y' x₁)]
            exact mul_le_mul_of_nonneg_right (hf_abs y') (obsLikelihood_nonneg m y' x₁)
      _ = 1 := by
            simp only [one_mul]
            exact sum_obsLikelihood_eq_one m x₁
  have hφ_bm : IsBoundedMeasurable φ := ⟨hφ_meas, 1, hφ_bound⟩
  let g : X → ℝ := kernelMarkovOp (actionKernel m u) φ
  have hg_lip : LipschitzWith α g := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x x'
    rw [Real.dist_eq]
    calc
      |g x - g x'|
          = |measureEval (actionKernel m u x) φ - measureEval (actionKernel m u x') φ| := by
            simp only [g, kernelMarkovOp_apply, measureEval_apply]
      _ ≤ tvDist (actionKernel m u x) (actionKernel m u x') * supNorm φ :=
            abs_measureEval_sub_le_tvDist_mul_supNorm _ _ hφ_bm
      _ ≤ ((α : ℝ) * dist x x') * 1 :=
            mul_le_mul (hreg x x' u) (supNorm_le_of_nonneg zero_le_one hφ_bound)
              (supNorm_nonneg φ) (mul_nonneg α.coe_nonneg dist_nonneg)
      _ = (α : ℝ) * dist x x' := mul_one _
  have habs_eq : ∑ y' : Y, |obsProb m z₁ u y' - obsProb m z₂ u y'| =
      ∑ y' : Y, f y' * obsProb m z₁ u y' - ∑ y' : Y, f y' * obsProb m z₂ u y' := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    dsimp only [f]
    split_ifs with hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hle))]; ring
  rw [habs_eq, sum_mul_obsProb_eq_integral m z₁ u f, sum_mul_obsProb_eq_integral m z₂ u f]
  exact (le_abs_self _).trans (abs_integral_sub_integral_le_mul_wassersteinOneDist z₁ z₂ hg_lip)

end ObsTvBound

/-! ### Trajectory Expectations, Filter Stability $\bar{L}_t^N$, and Theorems `J_diff` /
`J_diff_policy` -/

section WindowCombinators

/-- One-step extended window state transition $(z^-, I^N) \mapsto (z_1^-, I_1^N)$ given action $u$
and next observation $y'$. -/
@[expose] noncomputable def stepExtWindow {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace U]
    (m : POMDPModel X Y U) {N : ℕ}
    (zHat : ExtWindowState X Y U N) (u : U) (y' : Y) : ExtWindowState X Y U N :=
  (predictorUpdate m zHat.1 (zHat.2.1 0) (oldestAction zHat.2 u), shiftInfoWindow zHat.2 u y')

lemma stepExtWindow_def {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace U]
    (m : POMDPModel X Y U) {N : ℕ}
    (zHat : ExtWindowState X Y U N) (u : U) (y' : Y) :
    stepExtWindow m zHat u y' =
      (predictorUpdate m zHat.1 (zHat.2.1 0) (oldestAction zHat.2 u),
        shiftInfoWindow zHat.2 u y') := rfl

/-- Append action `u` and observation `y'` at the right end of an `N`-step window to form an
`(N + 1)`-step window `(y_0, ..., y_N, y'; u_0, ..., u_{N-1}, u)`. -/
def appendInfoWindow {Y U : Type*} {N : ℕ} (I : InfoWindow Y U N) (u : U) (y' : Y) :
    InfoWindow Y U (N + 1) :=
  (Fin.snoc I.1 y', Fin.snoc I.2 u)

@[simp] lemma initInfoWindow_appendInfoWindow {Y U : Type*} {N : ℕ}
    (I : InfoWindow Y U N) (u : U) (y' : Y) :
    initInfoWindow (appendInfoWindow I u y') = I := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · dsimp only [appendInfoWindow]; exact Fin.snoc_castSucc (α := fun _ ↦ Y) y' I.1 i
  · dsimp only [appendInfoWindow]; exact Fin.snoc_castSucc (α := fun _ ↦ U) u I.2 j

@[simp] lemma appendInfoWindow_obs_castSucc {Y U : Type*} {N : ℕ}
    (I : InfoWindow Y U N) (u : U) (y' : Y) (i : Fin (N + 1)) :
    (appendInfoWindow I u y').1 i.castSucc = I.1 i := by
  simp [appendInfoWindow]

@[simp] lemma appendInfoWindow_act_castSucc {Y U : Type*} {N : ℕ}
    (I : InfoWindow Y U N) (u : U) (y' : Y) (j : Fin N) :
    (appendInfoWindow I u y').2 j.castSucc = I.2 j := by
  simp [appendInfoWindow]

@[simp] lemma appendInfoWindow_obs_last {Y U : Type*} {N : ℕ}
    (I : InfoWindow Y U N) (u : U) (y' : Y) :
    (appendInfoWindow I u y').1 (Fin.last (N + 1)) = y' := by
  simp [appendInfoWindow]

@[simp] lemma appendInfoWindow_act_last {Y U : Type*} {N : ℕ}
    (I : InfoWindow Y U N) (u : U) (y' : Y) :
    (appendInfoWindow I u y').2 (Fin.last N) = u := by
  simp [appendInfoWindow]

lemma windowBelief_appendInfoWindow {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace U]
    (m : POMDPModel X Y U) (zMinus : BeliefSpace X)
    {N : ℕ} (I : InfoWindow Y U N) (u : U) (y' : Y) :
    windowBelief m zMinus (appendInfoWindow I u y') =
      bayesFilter m (windowBelief m zMinus I) u y' := by
  rw [windowBelief_succ, initInfoWindow_appendInfoWindow,
    appendInfoWindow_act_last, appendInfoWindow_obs_last]

end WindowCombinators

section ValueAndPolicySeries

variable {X Y U : Type*} [MeasurableSpace X]
variable [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y]
variable [MeasurableSpace U] [Fintype U] [Nonempty U]

/-- Initial `N`-step observation-action trajectory expectation $E_{z_0^-}^{\gamma}[f(I_0^N)]$
generated by a history-dependent policy $\gamma$ acting on the first $N$ steps. -/
noncomputable def initWindowExpectation (m : POMDPModel X Y U) (z₀ : BeliefSpace X)
    (γ : ∀ k : ℕ, InfoWindow Y U k → U) :
    (N : ℕ) → (InfoWindow Y U N → ℝ) → ℝ
  | 0, f => ∑ y₀ : Y, initObsProb m z₀ y₀ * f (fun _ ↦ y₀, fun j ↦ Fin.elim0 j)
  | N + 1, f =>
      initWindowExpectation m z₀ γ N fun I ↦
        ∑ y' : Y,
          obsProb m (windowBelief m z₀ I) (γ N I) y' * f (appendInfoWindow I (γ N I) y')

/-- Worst-case `N`-step initial trajectory expectation $\sup_{\gamma} E_{z_0^-}^{\gamma}[f(I_0^N)]$
computed by backward dynamic programming over the finite action set `U`. -/
@[expose] noncomputable def maxInitWindowExpectation (m : POMDPModel X Y U) (z₀ : BeliefSpace X) :
    (N : ℕ) → (InfoWindow Y U N → ℝ) → ℝ
  | 0, f => ∑ y₀ : Y, initObsProb m z₀ y₀ * f (fun _ ↦ y₀, fun j ↦ Fin.elim0 j)
  | N + 1, f =>
      maxInitWindowExpectation m z₀ N fun I ↦
        Finset.univ.sup' Finset.univ_nonempty fun u : U ↦
          ∑ y' : Y,
            obsProb m (windowBelief m z₀ I) u y' * f (appendInfoWindow I u y')

lemma maxInitWindowExpectation_succ (m : POMDPModel X Y U) (z₀ : BeliefSpace X)
    (N : ℕ) (f : InfoWindow Y U (N + 1) → ℝ) :
    maxInitWindowExpectation m z₀ (N + 1) f =
      maxInitWindowExpectation m z₀ N fun I ↦
        Finset.univ.sup' Finset.univ_nonempty fun u : U ↦
          ∑ y' : Y,
            obsProb m (windowBelief m z₀ I) u y' * f (appendInfoWindow I u y') :=
  rfl

lemma maxInitWindowExpectation_nonneg (m : POMDPModel X Y U) (z₀ : BeliefSpace X) :
    ∀ (N : ℕ) {f : InfoWindow Y U N → ℝ}, (∀ I, 0 ≤ f I) →
      0 ≤ maxInitWindowExpectation m z₀ N f
  | 0, _, hf => Finset.sum_nonneg fun y₀ _ ↦ mul_nonneg (initObsProb_nonneg m z₀ y₀) (hf _)
  | N + 1, _, hf =>
      maxInitWindowExpectation_nonneg m z₀ N fun I ↦ by
        obtain ⟨u₀⟩ := ‹Nonempty U›
        refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ u₀))
        exact Finset.sum_nonneg fun y' _ ↦ mul_nonneg (obsProb_nonneg m _ u₀ y') (hf _)

lemma maxInitWindowExpectation_mono (m : POMDPModel X Y U) (z₀ : BeliefSpace X) :
    ∀ (N : ℕ) {f g : InfoWindow Y U N → ℝ}, (∀ I, f I ≤ g I) →
      maxInitWindowExpectation m z₀ N f ≤ maxInitWindowExpectation m z₀ N g
  | 0, _, _, hfg =>
      Finset.sum_le_sum fun y₀ _ ↦ mul_le_mul_of_nonneg_left (hfg _) (initObsProb_nonneg m z₀ y₀)
  | N + 1, _, g, hfg =>
      maxInitWindowExpectation_mono m z₀ N fun I ↦
        Finset.sup'_le Finset.univ_nonempty _ fun u hu ↦ by
          have hgu := Finset.le_sup' (fun v : U ↦ ∑ y' : Y,
            obsProb m (windowBelief m z₀ I) v y' * g (appendInfoWindow I v y')) hu
          exact (Finset.sum_le_sum fun y' _ ↦
            mul_le_mul_of_nonneg_left (hfg _) (obsProb_nonneg m _ u y')).trans hgu

lemma maxInitWindowExpectation_const (m : POMDPModel X Y U) (z₀ : BeliefSpace X) :
    ∀ (N : ℕ) (c : ℝ), maxInitWindowExpectation m z₀ N (fun _ ↦ c) = c
  | 0, c => by
      simp only [maxInitWindowExpectation, ← Finset.sum_mul, sum_initObsProb, one_mul]
  | N + 1, c => by
      have hinner :
          (fun I : InfoWindow Y U N ↦ Finset.univ.sup' Finset.univ_nonempty fun u : U ↦
            ∑ y' : Y, obsProb m (windowBelief m z₀ I) u y' * c) = fun _ ↦ c := by
        ext I
        simp only [← Finset.sum_mul, sum_obsProb, one_mul]
        exact Finset.sup'_const Finset.univ_nonempty c
      simp only [maxInitWindowExpectation, hinner]
      exact maxInitWindowExpectation_const m z₀ N c

lemma maxInitWindowExpectation_const_mul (m : POMDPModel X Y U) (z₀ : BeliefSpace X)
    (N : ℕ) {c : ℝ} (hc : 0 ≤ c) (f : InfoWindow Y U N → ℝ) :
    maxInitWindowExpectation m z₀ N (fun I ↦ c * f I) =
      c * maxInitWindowExpectation m z₀ N f := by
  induction N with
  | zero =>
      simp only [maxInitWindowExpectation, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₀ _ ↦ by ring
  | succ N ih =>
      have hinner :
          (fun I : InfoWindow Y U N ↦ Finset.univ.sup' Finset.univ_nonempty fun u : U ↦
            ∑ y' : Y, obsProb m (windowBelief m z₀ I) u y' * (c * f (appendInfoWindow I u y'))) =
          fun I : InfoWindow Y U N ↦ c * Finset.univ.sup' Finset.univ_nonempty fun u : U ↦
            ∑ y' : Y, obsProb m (windowBelief m z₀ I) u y' * f (appendInfoWindow I u y') := by
        ext I
        have hsum : ∀ u : U,
            ∑ y' : Y, obsProb m (windowBelief m z₀ I) u y' * (c * f (appendInfoWindow I u y')) =
              c * ∑ y' : Y, obsProb m (windowBelief m z₀ I) u y' * f (appendInfoWindow I u y') := by
          intro u
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y' _ ↦ by ring
        simp_rw [hsum]
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le Finset.univ_nonempty _ fun u hu ↦ ?_
          have hle := Finset.le_sup' (fun v : U ↦ ∑ y' : Y,
            obsProb m (windowBelief m z₀ I) v y' * f (appendInfoWindow I v y')) hu
          exact mul_le_mul_of_nonneg_left hle hc
        · obtain ⟨uStar, huStar, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun u : U ↦ ∑ y' : Y,
              obsProb m (windowBelief m z₀ I) u y' * f (appendInfoWindow I u y'))
          rw [hmax]
          exact Finset.le_sup' (fun u : U ↦ c * ∑ y' : Y,
            obsProb m (windowBelief m z₀ I) u y' * f (appendInfoWindow I u y')) huStar
      rw [maxInitWindowExpectation, hinner]
      exact ih _

lemma initWindowExpectation_le_max (m : POMDPModel X Y U) (z₀ : BeliefSpace X)
    (γ : ∀ k : ℕ, InfoWindow Y U k → U) :
    ∀ (N : ℕ) (f : InfoWindow Y U N → ℝ),
      initWindowExpectation m z₀ γ N f ≤ maxInitWindowExpectation m z₀ N f
  | 0, _ => le_rfl
  | N + 1, f => by
      refine (initWindowExpectation_le_max m z₀ γ N _).trans ?_
      refine maxInitWindowExpectation_mono m z₀ N fun I ↦ ?_
      exact Finset.le_sup' (fun u : U ↦ ∑ y' : Y,
        obsProb m (windowBelief m z₀ I) u y' * f (appendInfoWindow I u y'))
        (Finset.mem_univ (γ N I))

omit [Fintype U] [Nonempty U] in
lemma initWindowExpectation_add_le (m : POMDPModel X Y U) (z₀ : BeliefSpace X)
    (γ : ∀ k : ℕ, InfoWindow Y U k → U) :
    ∀ (N : ℕ) (f f₁ f₂ : InfoWindow Y U N → ℝ),
      (∀ I, f I ≤ f₁ I + f₂ I) →
      initWindowExpectation m z₀ γ N f ≤
        initWindowExpectation m z₀ γ N f₁ + initWindowExpectation m z₀ γ N f₂
  | 0, _, _, _, hle => by
      simp only [initWindowExpectation, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun y₀ _ ↦ by
        nlinarith [hle (fun _ ↦ y₀, fun j ↦ Fin.elim0 j), initObsProb_nonneg m z₀ y₀]
  | N + 1, _, _, _, hle => by
      refine initWindowExpectation_add_le m z₀ γ N _ _ _ fun I ↦ ?_
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun y' _ ↦ by
        nlinarith [hle (appendInfoWindow I (γ N I) y'),
          obsProb_nonneg m (windowBelief m z₀ I) (γ N I) y']

/-- Worst-case `t`-step sliding-window expectation
$\sup_{\hat{\gamma}} E_{\hat{z}_0}^{\hat{\gamma}}[g(\hat{z}_t)]$ computed by backward dynamic
programming over `U`. -/
@[expose] noncomputable def maxWindowStepExpectation (m : POMDPModel X Y U) {N : ℕ} :
    ℕ → (ExtWindowState X Y U N → ℝ) → ExtWindowState X Y U N → ℝ
  | 0, g, zHat => g zHat
  | t + 1, g, zHat =>
      Finset.univ.sup' Finset.univ_nonempty fun u : U ↦
        ∑ y' : Y,
          obsProb m (windowBelief m zHat.1 zHat.2) u y' *
            maxWindowStepExpectation m t g (stepExtWindow m zHat u y')

lemma maxWindowStepExpectation_succ (m : POMDPModel X Y U) {N : ℕ}
    (t : ℕ) (g : ExtWindowState X Y U N → ℝ) (zHat : ExtWindowState X Y U N) :
    maxWindowStepExpectation m (t + 1) g zHat =
      Finset.univ.sup' Finset.univ_nonempty fun u : U ↦
        ∑ y' : Y,
          obsProb m (windowBelief m zHat.1 zHat.2) u y' *
            maxWindowStepExpectation m t g (stepExtWindow m zHat u y') :=
  rfl

lemma maxWindowStepExpectation_nonneg (m : POMDPModel X Y U) {N : ℕ} :
    ∀ (t : ℕ) {g : ExtWindowState X Y U N → ℝ}, (∀ zHat, 0 ≤ g zHat) →
      ∀ zHat, 0 ≤ maxWindowStepExpectation m t g zHat
  | 0, _, hg, zHat => hg zHat
  | t + 1, _, hg, zHat => by
      obtain ⟨u₀⟩ := ‹Nonempty U›
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ u₀))
      exact Finset.sum_nonneg fun y' _ ↦
        mul_nonneg (obsProb_nonneg m _ u₀ y') (maxWindowStepExpectation_nonneg m t hg _)

lemma maxWindowStepExpectation_mono (m : POMDPModel X Y U) {N : ℕ} :
    ∀ (t : ℕ) {f g : ExtWindowState X Y U N → ℝ}, (∀ zHat, f zHat ≤ g zHat) →
      ∀ zHat, maxWindowStepExpectation m t f zHat ≤ maxWindowStepExpectation m t g zHat
  | 0, _, _, hfg, zHat => hfg zHat
  | t + 1, _, g, hfg, zHat => by
      refine Finset.sup'_le Finset.univ_nonempty _ fun u hu ↦ ?_
      have hgu := Finset.le_sup' (fun v : U ↦ ∑ y' : Y,
        obsProb m (windowBelief m zHat.1 zHat.2) v y' *
          maxWindowStepExpectation m t g (stepExtWindow m zHat v y')) hu
      exact (Finset.sum_le_sum fun y' _ ↦
        mul_le_mul_of_nonneg_left (maxWindowStepExpectation_mono m t hfg _)
          (obsProb_nonneg m _ u y')).trans hgu

lemma maxWindowStepExpectation_const (m : POMDPModel X Y U) {N : ℕ} :
    ∀ (t : ℕ) (c : ℝ) (zHat : ExtWindowState X Y U N),
      maxWindowStepExpectation m t (fun _ ↦ c) zHat = c
  | 0, c, _ => rfl
  | t + 1, c, zHat => by
      simp only [maxWindowStepExpectation, maxWindowStepExpectation_const m t c,
        ← Finset.sum_mul, sum_obsProb, one_mul]
      exact Finset.sup'_const Finset.univ_nonempty c

lemma maxWindowStepExpectation_const_mul (m : POMDPModel X Y U) {N : ℕ}
    (t : ℕ) {c : ℝ} (hc : 0 ≤ c) (g : ExtWindowState X Y U N → ℝ)
    (zHat : ExtWindowState X Y U N) :
    maxWindowStepExpectation m t (fun w ↦ c * g w) zHat =
      c * maxWindowStepExpectation m t g zHat := by
  induction t generalizing zHat with
  | zero => rfl
  | succ t ih =>
      simp only [maxWindowStepExpectation, ih]
      have hsum : ∀ u : U,
          ∑ y' : Y, obsProb m (windowBelief m zHat.1 zHat.2) u y' *
              (c * maxWindowStepExpectation m t g (stepExtWindow m zHat u y')) =
            c * ∑ y' : Y, obsProb m (windowBelief m zHat.1 zHat.2) u y' *
              maxWindowStepExpectation m t g (stepExtWindow m zHat u y') := by
        intro u
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ ↦ by ring
      simp_rw [hsum]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le Finset.univ_nonempty _ fun u hu ↦ ?_
        have hle := Finset.le_sup' (fun v : U ↦ ∑ y' : Y,
          obsProb m (windowBelief m zHat.1 zHat.2) v y' *
            maxWindowStepExpectation m t g (stepExtWindow m zHat v y')) hu
        exact mul_le_mul_of_nonneg_left hle hc
      · obtain ⟨uStar, huStar, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun u : U ↦ ∑ y' : Y, obsProb m (windowBelief m zHat.1 zHat.2) u y' *
            maxWindowStepExpectation m t g (stepExtWindow m zHat u y'))
        rw [hmax]
        exact Finset.le_sup' (fun u : U ↦ c * ∑ y' : Y,
          obsProb m (windowBelief m zHat.1 zHat.2) u y' *
            maxWindowStepExpectation m t g (stepExtWindow m zHat u y')) huStar

lemma maxWindowStepExpectation_add_le (m : POMDPModel X Y U) {N : ℕ} :
    ∀ (t : ℕ) (f g : ExtWindowState X Y U N → ℝ) (zHat : ExtWindowState X Y U N),
      maxWindowStepExpectation m t (fun w ↦ f w + g w) zHat ≤
        maxWindowStepExpectation m t f zHat + maxWindowStepExpectation m t g zHat
  | 0, _, _, _ => le_rfl
  | t + 1, f, g, zHat => by
      refine Finset.sup'_le Finset.univ_nonempty _ fun u hu ↦ ?_
      have hfu := Finset.le_sup' (fun v : U ↦ ∑ y' : Y,
        obsProb m (windowBelief m zHat.1 zHat.2) v y' *
          maxWindowStepExpectation m t f (stepExtWindow m zHat v y')) hu
      have hgu := Finset.le_sup' (fun v : U ↦ ∑ y' : Y,
        obsProb m (windowBelief m zHat.1 zHat.2) v y' *
          maxWindowStepExpectation m t g (stepExtWindow m zHat v y')) hu
      calc
        ∑ y' : Y, obsProb m (windowBelief m zHat.1 zHat.2) u y' *
            maxWindowStepExpectation m t (fun w ↦ f w + g w) (stepExtWindow m zHat u y')
            ≤ ∑ y' : Y, obsProb m (windowBelief m zHat.1 zHat.2) u y' *
                (maxWindowStepExpectation m t f (stepExtWindow m zHat u y') +
                  maxWindowStepExpectation m t g (stepExtWindow m zHat u y')) := by
              refine Finset.sum_le_sum fun y' _ ↦
                mul_le_mul_of_nonneg_left (maxWindowStepExpectation_add_le m t f g _)
                  (obsProb_nonneg m _ u y')
        _ = (∑ y' : Y, obsProb m (windowBelief m zHat.1 zHat.2) u y' *
              maxWindowStepExpectation m t f (stepExtWindow m zHat u y')) +
            (∑ y' : Y, obsProb m (windowBelief m zHat.1 zHat.2) u y' *
              maxWindowStepExpectation m t g (stepExtWindow m zHat u y')) := by
              simp only [mul_add, Finset.sum_add_distrib]
        _ ≤ maxWindowStepExpectation m (t + 1) f zHat +
              maxWindowStepExpectation m (t + 1) g zHat :=
              add_le_add hfu hgu

lemma maxWindowStepExpectation_succ_left (m : POMDPModel X Y U) {N : ℕ}
    (t : ℕ) (g : ExtWindowState X Y U N → ℝ) (zHat : ExtWindowState X Y U N) :
    maxWindowStepExpectation m (t + 1) g zHat =
      maxWindowStepExpectation m 1 (maxWindowStepExpectation m t g) zHat :=
  rfl

private lemma maxWindowStepExpectation_one_sum_le (m : POMDPModel X Y U) {N : ℕ}
    {β : ℝ} (hβ₀ : 0 ≤ β) (s : Finset ℕ) (f : ℕ → ExtWindowState X Y U N → ℝ)
    (zHat : ExtWindowState X Y U N) :
    maxWindowStepExpectation m 1 (fun w ↦ ∑ t ∈ s, β ^ t * f t w) zHat ≤
      ∑ t ∈ s, β ^ t * maxWindowStepExpectation m 1 (f t) zHat := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [maxWindowStepExpectation_const m 1 0 zHat]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      refine (maxWindowStepExpectation_add_le m 1 _ _ zHat).trans (add_le_add ?_ ih)
      rw [maxWindowStepExpectation_const_mul m 1 (pow_nonneg hβ₀ a)]

private lemma maxInitWindowExpectation_add_le (m : POMDPModel X Y U) (z₀ : BeliefSpace X) :
    ∀ (N : ℕ) (f₁ f₂ : InfoWindow Y U N → ℝ),
      maxInitWindowExpectation m z₀ N (fun I₀ ↦ f₁ I₀ + f₂ I₀) ≤
        maxInitWindowExpectation m z₀ N f₁ + maxInitWindowExpectation m z₀ N f₂
  | 0, _, _ => by
      simp only [maxInitWindowExpectation, mul_add, Finset.sum_add_distrib]
      exact le_rfl
  | M + 1, f₁, f₂ => by
      simp only [maxInitWindowExpectation]
      refine (maxInitWindowExpectation_mono m z₀ M fun I ↦ ?_).trans
        (maxInitWindowExpectation_add_le m z₀ M _ _)
      refine Finset.sup'_le Finset.univ_nonempty _ fun u hu ↦ ?_
      have h1u := Finset.le_sup' (fun v : U ↦ ∑ y' : Y,
        obsProb m (windowBelief m z₀ I) v y' * f₁ (appendInfoWindow I v y')) hu
      have h2u := Finset.le_sup' (fun v : U ↦ ∑ y' : Y,
        obsProb m (windowBelief m z₀ I) v y' * f₂ (appendInfoWindow I v y')) hu
      calc
        ∑ y' : Y, obsProb m (windowBelief m z₀ I) u y' *
            (f₁ (appendInfoWindow I u y') + f₂ (appendInfoWindow I u y'))
            = (∑ y' : Y, obsProb m (windowBelief m z₀ I) u y' *
                  f₁ (appendInfoWindow I u y')) +
                (∑ y' : Y, obsProb m (windowBelief m z₀ I) u y' *
                  f₂ (appendInfoWindow I u y')) := by
              simp only [mul_add, Finset.sum_add_distrib]
        _ ≤ (Finset.univ.sup' Finset.univ_nonempty fun v : U ↦
              ∑ y' : Y, obsProb m (windowBelief m z₀ I) v y' *
                f₁ (appendInfoWindow I v y')) +
            (Finset.univ.sup' Finset.univ_nonempty fun v : U ↦
              ∑ y' : Y, obsProb m (windowBelief m z₀ I) v y' *
                f₂ (appendInfoWindow I v y')) :=
              add_le_add h1u h2u

private lemma maxInitWindowExpectation_sum_le (m : POMDPModel X Y U) (z₀ : BeliefSpace X)
    (N : ℕ) {β : ℝ} (hβ₀ : 0 ≤ β) (s : Finset ℕ) (f : ℕ → InfoWindow Y U N → ℝ) :
    maxInitWindowExpectation m z₀ N (fun I₀ ↦ ∑ t ∈ s, β ^ t * f t I₀) ≤
      ∑ t ∈ s, β ^ t * maxInitWindowExpectation m z₀ N (f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [maxInitWindowExpectation_const m z₀ N 0]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      refine (maxInitWindowExpectation_add_le m z₀ N _ _).trans (add_le_add ?_ ih)
      rw [maxInitWindowExpectation_const_mul m z₀ N (pow_nonneg hβ₀ a)]

variable [MetricSpace X]

/-- Expected Wasserstein filter stability $\bar{L}_t^N$ (`eq. barLW1`, `L628`) at lag $t$ with
window size $N$, maximized over admissible initial and sliding-window policies. -/
@[expose] noncomputable def expectedWassersteinStability (m : POMDPModel X Y U)
    (z₀ zStar : BeliefSpace X) (N t : ℕ) : ℝ :=
  maxInitWindowExpectation m z₀ N fun I₀ ↦
    maxWindowStepExpectation m t
      (fun zHat ↦ wassersteinOneDist (windowBelief m zHat.1 zHat.2) (windowBelief m zStar zHat.2))
      (z₀, I₀)

/-- Definitional unfolding of `expectedWassersteinStability`. -/
lemma expectedWassersteinStability_def (m : POMDPModel X Y U) (z₀ zStar : BeliefSpace X)
    (N t : ℕ) :
    expectedWassersteinStability m z₀ zStar N t =
      maxInitWindowExpectation m z₀ N fun I₀ ↦
        maxWindowStepExpectation m t
          (fun zHat ↦
            wassersteinOneDist (windowBelief m zHat.1 zHat.2) (windowBelief m zStar zHat.2))
          (z₀, I₀) := rfl

lemma expectedWassersteinStability_nonneg (m : POMDPModel X Y U) (z₀ zStar : BeliefSpace X)
    (N t : ℕ) :
    0 ≤ expectedWassersteinStability m z₀ zStar N t :=
  maxInitWindowExpectation_nonneg m z₀ N fun I₀ ↦
    maxWindowStepExpectation_nonneg m t (fun _ ↦ wassersteinOneDist_nonneg _ _) (z₀, I₀)

variable [CompactSpace X] [BorelSpace X]

lemma expectedWassersteinStability_le_diam (m : POMDPModel X Y U) (z₀ zStar : BeliefSpace X)
    (N t : ℕ) :
    expectedWassersteinStability m z₀ zStar N t ≤ stateDiam X := by
  calc
    expectedWassersteinStability m z₀ zStar N t
        ≤ maxInitWindowExpectation m z₀ N (fun _ ↦ stateDiam X) :=
          maxInitWindowExpectation_mono m z₀ N fun I₀ ↦
            (maxWindowStepExpectation_mono m t
              (fun zHat ↦ wassersteinOneDist_le_diam _ _) (z₀, I₀)).trans_eq
              (maxWindowStepExpectation_const m t _ _)
    _ = stateDiam X := maxInitWindowExpectation_const m z₀ N _

lemma summable_beta_pow_mul_expectedWassersteinStability (m : POMDPModel X Y U)
    (z₀ zStar : BeliefSpace X) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (N : ℕ) :
    Summable fun t : ℕ ↦ β ^ t * expectedWassersteinStability m z₀ zStar N t := by
  refine Summable.of_nonneg_of_le
    (fun t ↦ mul_nonneg (pow_nonneg hβ₀ t) (expectedWassersteinStability_nonneg m z₀ zStar N t))
    (fun t ↦ mul_le_mul_of_nonneg_left (expectedWassersteinStability_le_diam m z₀ zStar N t)
      (pow_nonneg hβ₀ t)) ?_
  simpa only [mul_comm] using (summable_geometric_of_lt_one hβ₀ hβ₁).mul_left (stateDiam X)

omit [Fintype Y] [Fintype U] [Nonempty U] in
private lemma abs_approxWindowCost_sub_beliefCost_le {m : POMDPModel X Y U}
    (h : MainAssumption m) (zStar : BeliefSpace X) {N : ℕ}
    (zHat : ExtWindowState X Y U N) (u : U) :
    |approxWindowCost m zStar zHat.2 u - beliefCost m (windowBelief m zHat.1 zHat.2) u| ≤
      (h.costLip : ℝ) *
        wassersteinOneDist (windowBelief m zHat.1 zHat.2) (windowBelief m zStar zHat.2) := by
  change |beliefCost m (windowBelief m zStar zHat.2) u -
      beliefCost m (windowBelief m zHat.1 zHat.2) u| ≤ _
  rw [beliefCost_def, beliefCost_def, wassersteinOneDist_comm]
  have hlip : LipschitzWith h.costLip (fun x : X ↦ m.cost x u) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x x'
    rw [Real.dist_eq]
    exact h.cost_lipschitz x x' u
  exact abs_integral_sub_integral_le_mul_wassersteinOneDist _ _ hlip

omit [Fintype Y] [MeasurableSingletonClass Y] [Fintype U] [Nonempty U]
  [CompactSpace X] [BorelSpace X] in
private lemma seriesConst_nonneg {m : POMDPModel X Y U} (h : MainAssumption m)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    0 ≤ (h.costLip : ℝ) + (h.alpha : ℝ) * β * (h.costBound / (1 - β)) :=
  add_nonneg h.costLip.coe_nonneg
    (mul_nonneg (mul_nonneg h.alpha.coe_nonneg hβ₀)
      (div_nonneg h.costBound_nonneg (sub_pos.mpr hβ₁).le))

private lemma oneStep_value_diff_le {m : POMDPModel X Y U} (h : MainAssumption m)
    (zStar : BeliefSpace X) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {N : ℕ}
    (zHat : ExtWindowState X Y U N) :
    |extApproxValue m zStar β zHat - extOptimalValue m β h.costBound zHat| ≤
      ((h.costLip : ℝ) + (h.alpha : ℝ) * β * (h.costBound / (1 - β))) *
        wassersteinOneDist (windowBelief m zHat.1 zHat.2) (windowBelief m zStar zHat.2) +
        β * maxWindowStepExpectation m 1
          (fun w ↦ |extApproxValue m zStar β w - extOptimalValue m β h.costBound w|) zHat := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have hJ_bound : ∀ I : InfoWindow Y U N,
      |approxOptimalValue m zStar β N I| ≤ h.costBound / (1 - β) :=
    abs_approxOptimalValue_le m zStar hβ₀ hβ₁ h.cost_bounded N
  have happrox : extApproxValue m zStar β zHat =
      Finset.univ.inf' Finset.univ_nonempty fun u ↦
        approxWindowCost m zStar zHat.2 u +
          β * ∑ y' : Y,
            extApproxValue m zStar β (stepExtWindow m zHat u y') *
              approxWindowObsProb m zStar zHat.2 u y' := by
    change approxOptimalValue m zStar β N zHat.2 = _
    rw [← congrFun (approxOptimalValue_fixedPt m zStar hβ₀ hβ₁ N) zHat.2]
    rfl
  have hopt : extOptimalValue m β h.costBound zHat =
      Finset.univ.inf' Finset.univ_nonempty fun u ↦
        beliefCost m (windowBelief m zHat.1 zHat.2) u +
          β * ∑ y' : Y,
            extOptimalValue m β h.costBound (stepExtWindow m zHat u y') *
              obsProb m (windowBelief m zHat.1 zHat.2) u y' := by
    change optimalBeliefValue m β h.costBound (windowBelief m zHat.1 zHat.2) = _
    rw [optimalBeliefValue_eq_inf m hβ₀ hβ₁ h.cost_bounded]
    refine Finset.inf'_congr Finset.univ_nonempty rfl fun u _ ↦ ?_
    congr 1; congr 1
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [stepExtWindow_def]
    change optimalBeliefValue m β h.costBound (bayesFilter m (windowBelief m zHat.1 zHat.2) u y') *
        obsProb m (windowBelief m zHat.1 zHat.2) u y' =
      optimalBeliefValue m β h.costBound
        (windowBelief m (predictorUpdate m zHat.1 (zHat.2.1 0) (oldestAction zHat.2 u))
          (shiftInfoWindow zHat.2 u y')) *
        obsProb m (windowBelief m zHat.1 zHat.2) u y'
    rw [windowBelief_shift]
  have hinf_le :
      |Finset.univ.inf' Finset.univ_nonempty (fun u ↦
          approxWindowCost m zStar zHat.2 u +
            β * ∑ y' : Y,
              extApproxValue m zStar β (stepExtWindow m zHat u y') *
                approxWindowObsProb m zStar zHat.2 u y') -
        Finset.univ.inf' Finset.univ_nonempty (fun u ↦
          beliefCost m (windowBelief m zHat.1 zHat.2) u +
            β * ∑ y' : Y,
              extOptimalValue m β h.costBound (stepExtWindow m zHat u y') *
                obsProb m (windowBelief m zHat.1 zHat.2) u y')| ≤
      Finset.univ.sup' Finset.univ_nonempty fun u ↦
        |(approxWindowCost m zStar zHat.2 u +
            β * ∑ y' : Y,
              extApproxValue m zStar β (stepExtWindow m zHat u y') *
                approxWindowObsProb m zStar zHat.2 u y') -
          (beliefCost m (windowBelief m zHat.1 zHat.2) u +
            β * ∑ y' : Y,
              extOptimalValue m β h.costBound (stepExtWindow m zHat u y') *
                obsProb m (windowBelief m zHat.1 zHat.2) u y')| := by
    rw [abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add]
      suffices hsub :
          Finset.univ.inf' Finset.univ_nonempty (fun u ↦
            beliefCost m (windowBelief m zHat.1 zHat.2) u +
              β * ∑ y' : Y,
                extOptimalValue m β h.costBound (stepExtWindow m zHat u y') *
                  obsProb m (windowBelief m zHat.1 zHat.2) u y') -
            Finset.univ.sup' Finset.univ_nonempty (fun u ↦
              |(approxWindowCost m zStar zHat.2 u +
                  β * ∑ y' : Y,
                    extApproxValue m zStar β (stepExtWindow m zHat u y') *
                      approxWindowObsProb m zStar zHat.2 u y') -
                (beliefCost m (windowBelief m zHat.1 zHat.2) u +
                  β * ∑ y' : Y,
                    extOptimalValue m β h.costBound (stepExtWindow m zHat u y') *
                      obsProb m (windowBelief m zHat.1 zHat.2) u y')|) ≤
            Finset.univ.inf' Finset.univ_nonempty (fun u ↦
              approxWindowCost m zStar zHat.2 u +
                β * ∑ y' : Y,
                  extApproxValue m zStar β (stepExtWindow m zHat u y') *
                    approxWindowObsProb m zStar zHat.2 u y') by linarith
      refine Finset.le_inf' Finset.univ_nonempty _ fun u hu ↦ ?_
      have h1 := Finset.inf'_le (fun v ↦
        beliefCost m (windowBelief m zHat.1 zHat.2) v +
          β * ∑ y' : Y,
            extOptimalValue m β h.costBound (stepExtWindow m zHat v y') *
              obsProb m (windowBelief m zHat.1 zHat.2) v y') hu
      have h2 := (le_abs_self
        ((beliefCost m (windowBelief m zHat.1 zHat.2) u +
            β * ∑ y' : Y,
              extOptimalValue m β h.costBound (stepExtWindow m zHat u y') *
                obsProb m (windowBelief m zHat.1 zHat.2) u y') -
          (approxWindowCost m zStar zHat.2 u +
            β * ∑ y' : Y,
              extApproxValue m zStar β (stepExtWindow m zHat u y') *
                approxWindowObsProb m zStar zHat.2 u y'))).trans
        (by simpa only [abs_sub_comm] using Finset.le_sup' (fun v ↦
          |(approxWindowCost m zStar zHat.2 v +
              β * ∑ y' : Y,
                extApproxValue m zStar β (stepExtWindow m zHat v y') *
                  approxWindowObsProb m zStar zHat.2 v y') -
            (beliefCost m (windowBelief m zHat.1 zHat.2) v +
              β * ∑ y' : Y,
                extOptimalValue m β h.costBound (stepExtWindow m zHat v y') *
                  obsProb m (windowBelief m zHat.1 zHat.2) v y')|) hu)
      linarith
    · rw [sub_le_iff_le_add]
      suffices hsub :
          Finset.univ.inf' Finset.univ_nonempty (fun u ↦
            approxWindowCost m zStar zHat.2 u +
              β * ∑ y' : Y,
                extApproxValue m zStar β (stepExtWindow m zHat u y') *
                  approxWindowObsProb m zStar zHat.2 u y') -
            Finset.univ.sup' Finset.univ_nonempty (fun u ↦
              |(approxWindowCost m zStar zHat.2 u +
                  β * ∑ y' : Y,
                    extApproxValue m zStar β (stepExtWindow m zHat u y') *
                      approxWindowObsProb m zStar zHat.2 u y') -
                (beliefCost m (windowBelief m zHat.1 zHat.2) u +
                  β * ∑ y' : Y,
                    extOptimalValue m β h.costBound (stepExtWindow m zHat u y') *
                      obsProb m (windowBelief m zHat.1 zHat.2) u y')|) ≤
            Finset.univ.inf' Finset.univ_nonempty (fun u ↦
              beliefCost m (windowBelief m zHat.1 zHat.2) u +
                β * ∑ y' : Y,
                  extOptimalValue m β h.costBound (stepExtWindow m zHat u y') *
                    obsProb m (windowBelief m zHat.1 zHat.2) u y') by linarith
      refine Finset.le_inf' Finset.univ_nonempty _ fun u hu ↦ ?_
      have h1 := Finset.inf'_le (fun v ↦
        approxWindowCost m zStar zHat.2 v +
          β * ∑ y' : Y,
            extApproxValue m zStar β (stepExtWindow m zHat v y') *
              approxWindowObsProb m zStar zHat.2 v y') hu
      have h2 := (le_abs_self (_ - _)).trans (Finset.le_sup' (fun v ↦
        |(approxWindowCost m zStar zHat.2 v +
            β * ∑ y' : Y,
              extApproxValue m zStar β (stepExtWindow m zHat v y') *
                approxWindowObsProb m zStar zHat.2 v y') -
          (beliefCost m (windowBelief m zHat.1 zHat.2) v +
            β * ∑ y' : Y,
              extOptimalValue m β h.costBound (stepExtWindow m zHat v y') *
                obsProb m (windowBelief m zHat.1 zHat.2) v y')|) hu)
      linarith
  rw [happrox, hopt]
  refine hinf_le.trans (Finset.sup'_le Finset.univ_nonempty _ fun u hu ↦ ?_)
  have hsplit :
      (approxWindowCost m zStar zHat.2 u +
          β * ∑ y' : Y,
            extApproxValue m zStar β (stepExtWindow m zHat u y') *
              approxWindowObsProb m zStar zHat.2 u y') -
        (beliefCost m (windowBelief m zHat.1 zHat.2) u +
          β * ∑ y' : Y,
            extOptimalValue m β h.costBound (stepExtWindow m zHat u y') *
              obsProb m (windowBelief m zHat.1 zHat.2) u y') =
      (approxWindowCost m zStar zHat.2 u - beliefCost m (windowBelief m zHat.1 zHat.2) u) +
        β * (∑ y' : Y,
          extApproxValue m zStar β (stepExtWindow m zHat u y') *
            (approxWindowObsProb m zStar zHat.2 u y' -
              obsProb m (windowBelief m zHat.1 zHat.2) u y')) +
        β * (∑ y' : Y,
          (extApproxValue m zStar β (stepExtWindow m zHat u y') -
            extOptimalValue m β h.costBound (stepExtWindow m zHat u y')) *
            obsProb m (windowBelief m zHat.1 zHat.2) u y') := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  have hobs_term :
      |∑ y' : Y,
        extApproxValue m zStar β (stepExtWindow m zHat u y') *
          (approxWindowObsProb m zStar zHat.2 u y' -
            obsProb m (windowBelief m zHat.1 zHat.2) u y')| ≤
        (h.costBound / (1 - β)) *
          ((h.alpha : ℝ) *
            wassersteinOneDist (windowBelief m zHat.1 zHat.2) (windowBelief m zStar zHat.2)) := by
    calc
      |∑ y' : Y,
          extApproxValue m zStar β (stepExtWindow m zHat u y') *
            (approxWindowObsProb m zStar zHat.2 u y' -
              obsProb m (windowBelief m zHat.1 zHat.2) u y')|
          ≤ ∑ y' : Y,
              |extApproxValue m zStar β (stepExtWindow m zHat u y') *
                (approxWindowObsProb m zStar zHat.2 u y' -
                  obsProb m (windowBelief m zHat.1 zHat.2) u y')| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y' : Y,
            (h.costBound / (1 - β)) *
              |approxWindowObsProb m zStar zHat.2 u y' -
                obsProb m (windowBelief m zHat.1 zHat.2) u y'| := by
            refine Finset.sum_le_sum fun y' _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hJ_bound _) (abs_nonneg _)
      _ = (h.costBound / (1 - β)) *
            ∑ y' : Y,
              |obsProb m (windowBelief m zHat.1 zHat.2) u y' -
                approxWindowObsProb m zStar zHat.2 u y'| := by
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun y' _ ↦ abs_sub_comm _ _
      _ ≤ (h.costBound / (1 - β)) *
            ((h.alpha : ℝ) *
              wassersteinOneDist (windowBelief m zHat.1 zHat.2) (windowBelief m zStar zHat.2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg h.costBound_nonneg h1β.le)
            change ∑ y' : Y, |obsProb m (windowBelief m zHat.1 zHat.2) u y' -
                obsProb m (windowBelief m zStar zHat.2) u y'| ≤ _
            exact obsProb_tvDist_le_alpha_mul_wassersteinOne h.trans_tv_lipschitz _ _ u
  have hnext_term :
      |∑ y' : Y,
        (extApproxValue m zStar β (stepExtWindow m zHat u y') -
          extOptimalValue m β h.costBound (stepExtWindow m zHat u y')) *
          obsProb m (windowBelief m zHat.1 zHat.2) u y'| ≤
        maxWindowStepExpectation m 1
          (fun w ↦ |extApproxValue m zStar β w - extOptimalValue m β h.costBound w|) zHat := by
    calc
      |∑ y' : Y,
          (extApproxValue m zStar β (stepExtWindow m zHat u y') -
            extOptimalValue m β h.costBound (stepExtWindow m zHat u y')) *
            obsProb m (windowBelief m zHat.1 zHat.2) u y'|
          ≤ ∑ y' : Y,
              |(extApproxValue m zStar β (stepExtWindow m zHat u y') -
                extOptimalValue m β h.costBound (stepExtWindow m zHat u y')) *
                obsProb m (windowBelief m zHat.1 zHat.2) u y'| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y' : Y,
            obsProb m (windowBelief m zHat.1 zHat.2) u y' *
              |extApproxValue m zStar β (stepExtWindow m zHat u y') -
                extOptimalValue m β h.costBound (stepExtWindow m zHat u y')| := by
            refine Finset.sum_congr rfl fun y' _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (obsProb_nonneg m _ u y'), mul_comm]
      _ ≤ maxWindowStepExpectation m 1
            (fun w ↦ |extApproxValue m zStar β w - extOptimalValue m β h.costBound w|) zHat := by
            simpa only [maxWindowStepExpectation] using Finset.le_sup' (fun v : U ↦
              ∑ y' : Y, obsProb m (windowBelief m zHat.1 zHat.2) v y' *
                |extApproxValue m zStar β (stepExtWindow m zHat v y') -
                  extOptimalValue m β h.costBound (stepExtWindow m zHat v y')|) hu
  rw [hsplit]
  calc
    |(approxWindowCost m zStar zHat.2 u - beliefCost m (windowBelief m zHat.1 zHat.2) u) +
        β * (∑ y' : Y,
          extApproxValue m zStar β (stepExtWindow m zHat u y') *
            (approxWindowObsProb m zStar zHat.2 u y' -
              obsProb m (windowBelief m zHat.1 zHat.2) u y')) +
        β * (∑ y' : Y,
          (extApproxValue m zStar β (stepExtWindow m zHat u y') -
            extOptimalValue m β h.costBound (stepExtWindow m zHat u y')) *
            obsProb m (windowBelief m zHat.1 zHat.2) u y')|
        ≤ |approxWindowCost m zStar zHat.2 u - beliefCost m (windowBelief m zHat.1 zHat.2) u| +
            |β * (∑ y' : Y,
              extApproxValue m zStar β (stepExtWindow m zHat u y') *
                (approxWindowObsProb m zStar zHat.2 u y' -
                  obsProb m (windowBelief m zHat.1 zHat.2) u y'))| +
            |β * (∑ y' : Y,
              (extApproxValue m zStar β (stepExtWindow m zHat u y') -
                extOptimalValue m β h.costBound (stepExtWindow m zHat u y')) *
                obsProb m (windowBelief m zHat.1 zHat.2) u y')| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (h.costLip : ℝ) *
          wassersteinOneDist (windowBelief m zHat.1 zHat.2) (windowBelief m zStar zHat.2) +
          β * ((h.costBound / (1 - β)) *
            ((h.alpha : ℝ) *
              wassersteinOneDist (windowBelief m zHat.1 zHat.2) (windowBelief m zStar zHat.2))) +
          β * maxWindowStepExpectation m 1
            (fun w ↦ |extApproxValue m zStar β w - extOptimalValue m β h.costBound w|) zHat := by
          rw [abs_mul, abs_mul, abs_of_nonneg hβ₀]
          exact add_le_add (add_le_add (abs_approxWindowCost_sub_beliefCost_le h zStar zHat u)
            (mul_le_mul_of_nonneg_left hobs_term hβ₀))
            (mul_le_mul_of_nonneg_left hnext_term hβ₀)
    _ = ((h.costLip : ℝ) + (h.alpha : ℝ) * β * (h.costBound / (1 - β))) *
          wassersteinOneDist (windowBelief m zHat.1 zHat.2) (windowBelief m zStar zHat.2) +
          β * maxWindowStepExpectation m 1 (fun w ↦
            |extApproxValue m zStar β w - extOptimalValue m β h.costBound w|) zHat := by ring

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
lemma abs_optimalBeliefValue_le (m : POMDPModel X Y U) {β C : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hbound : ∀ x u, |m.cost x u| ≤ C) (z : BeliefSpace X) :
    |optimalBeliefValue m β C z| ≤ C / (1 - β) := by
  classical
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have : Nonempty (DiscreteBelief X) := ⟨⟨z⟩⟩
  have hfp := ContractingWith.fixedPoint_isFixedPt
    (contractingWith_beliefBellmanBoundedOp m hβ₀ hβ₁ hbound)
  set V := ContractingWith.fixedPoint (beliefBellmanBoundedOp m (β := β) hbound)
    (contractingWith_beliefBellmanBoundedOp m hβ₀ hβ₁ hbound)
  have hval : optimalBeliefValue m β C z = V ⟨z⟩ := by
    change (if h : (0 ≤ β ∧ β < 1) ∧ ∀ x u, |m.cost x u| ≤ C then
      (ContractingWith.fixedPoint (beliefBellmanBoundedOp m h.2)
        (contractingWith_beliefBellmanBoundedOp m h.1.1 h.1.2 h.2)) ⟨z⟩ else 0) = V ⟨z⟩
    split_ifs with hcond
    · rfl
    · exact False.elim (hcond ⟨⟨hβ₀, hβ₁⟩, hbound⟩)
  have hM : ‖V‖ ≤ C + β * ‖V‖ := by
    have : Nonempty X := nonempty_of_isProbabilityMeasure (z : Measure X)
    calc
      ‖V‖ = ‖beliefBellmanBoundedOp m hbound V‖ := congrArg norm hfp.symm
      _ ≤ C + β * ‖V‖ := by
            rw [BoundedContinuousFunction.norm_le (add_nonneg ((abs_nonneg (m.cost
              (Classical.arbitrary X) (Classical.arbitrary U))).trans (hbound _ _))
              (mul_nonneg hβ₀ (norm_nonneg V)))]
            intro w
            change |Finset.univ.inf' Finset.univ_nonempty (fun u ↦
              beliefCost m w.val u +
                β * ∑ y' : Y, V ⟨bayesFilter m w.val u y'⟩ * obsProb m w.val u y')| ≤ C + β * ‖V‖
            have hle_u : ∀ u ∈ (Finset.univ : Finset U),
                |beliefCost m w.val u +
                    β * ∑ y' : Y, V ⟨bayesFilter m w.val u y'⟩ * obsProb m w.val u y'| ≤
                  C + β * ‖V‖ := by
              intro u _
              refine (abs_add_le _ _).trans (add_le_add
                (abs_beliefCost_le m w.val u fun x ↦ hbound x u) ?_)
              rw [abs_mul, abs_of_nonneg hβ₀]
              refine mul_le_mul_of_nonneg_left ?_ hβ₀
              calc
                |∑ y' : Y, V ⟨bayesFilter m w.val u y'⟩ * obsProb m w.val u y'|
                    ≤ ∑ y' : Y, |V ⟨bayesFilter m w.val u y'⟩ * obsProb m w.val u y'| :=
                      Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ y' : Y, ‖V‖ * obsProb m w.val u y' := by
                      refine Finset.sum_le_sum fun y' _ ↦ ?_
                      rw [abs_mul, abs_of_nonneg (obsProb_nonneg m w.val u y')]
                      exact mul_le_mul_of_nonneg_right (V.norm_coe_le_norm _)
                        (obsProb_nonneg m w.val u y')
                _ = ‖V‖ := by rw [← Finset.mul_sum, sum_obsProb, mul_one]
            rw [abs_le]
            exact ⟨Finset.le_inf' Finset.univ_nonempty _ fun u hu ↦ by
                linarith [(abs_le.mp (hle_u u hu)).1],
              by obtain ⟨u₀⟩ := ‹Nonempty U›
                 exact (Finset.inf'_le _ (Finset.mem_univ u₀)).trans
                   (abs_le.mp (hle_u u₀ (Finset.mem_univ u₀))).2⟩
  rw [hval]
  exact (V.norm_coe_le_norm ⟨z⟩).trans ((le_div_iff₀ h1β).mpr (by linarith))

private lemma pointwise_value_diff_le_partial_sum {m : POMDPModel X Y U} (h : MainAssumption m)
    (zStar : BeliefSpace X) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {N : ℕ} :
    ∀ (T : ℕ) (zHat : ExtWindowState X Y U N),
      |extApproxValue m zStar β zHat - extOptimalValue m β h.costBound zHat| ≤
        ((h.costLip : ℝ) + (h.alpha : ℝ) * β * (h.costBound / (1 - β))) *
          ∑ t ∈ Finset.range T,
            β ^ t * maxWindowStepExpectation m t
              (fun w ↦
                wassersteinOneDist (windowBelief m w.1 w.2) (windowBelief m zStar w.2)) zHat +
          β ^ T * (2 * (h.costBound / (1 - β)))
  | 0, zHat => by
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, pow_zero, one_mul]
      calc
        |extApproxValue m zStar β zHat - extOptimalValue m β h.costBound zHat|
            ≤ |extApproxValue m zStar β zHat| + |extOptimalValue m β h.costBound zHat| :=
              abs_sub _ _
        _ ≤ h.costBound / (1 - β) + h.costBound / (1 - β) :=
              add_le_add (abs_approxOptimalValue_le m zStar hβ₀ hβ₁ h.cost_bounded N zHat.2)
                (abs_optimalBeliefValue_le m hβ₀ hβ₁ h.cost_bounded _)
        _ = 2 * (h.costBound / (1 - β)) := by ring
  | T + 1, zHat => by
      set K : ℝ := (h.costLip : ℝ) + (h.alpha : ℝ) * β * (h.costBound / (1 - β))
      have hK_nonneg : 0 ≤ K := seriesConst_nonneg h hβ₀ hβ₁
      have hih := pointwise_value_diff_le_partial_sum (N := N) h zStar hβ₀ hβ₁ T
      let wDist : ExtWindowState X Y U N → ℝ := fun u' ↦
        wassersteinOneDist (windowBelief m u'.1 u'.2) (windowBelief m zStar u'.2)
      have hstep :
          maxWindowStepExpectation m 1
            (fun w ↦ |extApproxValue m zStar β w - extOptimalValue m β h.costBound w|) zHat ≤
          K * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m (t + 1) wDist zHat +
            β ^ T * (2 * (h.costBound / (1 - β))) := by
        calc
          maxWindowStepExpectation m 1
              (fun w ↦ |extApproxValue m zStar β w - extOptimalValue m β h.costBound w|) zHat
              ≤ maxWindowStepExpectation m 1
                  (fun w ↦
                    K * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m t wDist w +
                      β ^ T * (2 * (h.costBound / (1 - β)))) zHat :=
                maxWindowStepExpectation_mono m 1 hih zHat
          _ ≤ maxWindowStepExpectation m 1
                (fun w ↦
                  K * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m t wDist w) zHat +
              maxWindowStepExpectation m 1
                (fun _ ↦ β ^ T * (2 * (h.costBound / (1 - β)))) zHat :=
              maxWindowStepExpectation_add_le m 1 _ _ zHat
          _ = K * maxWindowStepExpectation m 1
                (fun w ↦ ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m t wDist w) zHat +
              β ^ T * (2 * (h.costBound / (1 - β))) := by
              rw [maxWindowStepExpectation_const_mul m 1 hK_nonneg,
                maxWindowStepExpectation_const m 1]
          _ ≤ K * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m (t + 1) wDist zHat +
              β ^ T * (2 * (h.costBound / (1 - β))) := by
              refine add_le_add (mul_le_mul_of_nonneg_left ?_ hK_nonneg) le_rfl
              refine (maxWindowStepExpectation_one_sum_le m hβ₀ (Finset.range T)
                (fun t w ↦ maxWindowStepExpectation m t wDist w) zHat).trans_eq ?_
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [← maxWindowStepExpectation_succ_left m t wDist zHat]
      have hsum_succ :
          ∑ t ∈ Finset.range (T + 1), β ^ t * maxWindowStepExpectation m t wDist zHat =
            wDist zHat +
              β * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m (t + 1) wDist zHat := by
        rw [Finset.sum_range_succ', pow_zero, one_mul, maxWindowStepExpectation,
          Finset.mul_sum, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [pow_succ']
        ring
      rw [hsum_succ]
      calc
        |extApproxValue m zStar β zHat - extOptimalValue m β h.costBound zHat|
            ≤ K * wDist zHat +
                β * (K * ∑ t ∈ Finset.range T,
                  β ^ t * maxWindowStepExpectation m (t + 1) wDist zHat +
                  β ^ T * (2 * (h.costBound / (1 - β)))) :=
              (oneStep_value_diff_le h zStar hβ₀ hβ₁ zHat).trans
                (add_le_add le_rfl (mul_le_mul_of_nonneg_left hstep hβ₀))
        _ = K * (wDist zHat +
              β * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m (t + 1) wDist zHat) +
              β ^ (T + 1) * (2 * (h.costBound / (1 - β))) := by
              rw [pow_succ']
              ring

/-- Theorem `J_diff` (`L620–727`): under `MainAssumption`, the expected approximation error
$E_{z_0^-}^{\gamma}[|\tilde{J}_\beta^N(\hat{z}_0) - J_\beta^*(\hat{z}_0)|]$ is bounded by
$(K_1 + \alpha \beta \|c\|_\infty / (1 - \beta)) \sum_{t=0}^\infty \beta^t \bar{L}_t^N$. -/
theorem value_diff_le_wasserstein_series {m : POMDPModel X Y U} (h : MainAssumption m)
    (z₀ zStar : BeliefSpace X) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (N : ℕ)
    (γ : ∀ k : ℕ, InfoWindow Y U k → U) :
    initWindowExpectation m z₀ γ N (fun I₀ ↦
      |extApproxValue m zStar β (z₀, I₀) - extOptimalValue m β h.costBound (z₀, I₀)|) ≤
      ((h.costLip : ℝ) + (h.alpha : ℝ) * β * (h.costBound / (1 - β))) *
        ∑' t : ℕ, β ^ t * expectedWassersteinStability m z₀ zStar N t := by
  set K : ℝ := (h.costLip : ℝ) + (h.alpha : ℝ) * β * (h.costBound / (1 - β))
  have hK_nonneg : 0 ≤ K := seriesConst_nonneg h hβ₀ hβ₁
  have hsumm := summable_beta_pow_mul_expectedWassersteinStability m z₀ zStar hβ₀ hβ₁ N
  have ht1 : Filter.Tendsto
      (fun T : ℕ ↦ K * ∑ t ∈ Finset.range T, β ^ t * expectedWassersteinStability m z₀ zStar N t +
        β ^ T * (2 * (h.costBound / (1 - β))))
      Filter.atTop
      (𝓝 (K * ∑' t : ℕ, β ^ t * expectedWassersteinStability m z₀ zStar N t + 0)) := by
    refine Filter.Tendsto.add ((hsumm.hasSum.tendsto_sum_nat).const_mul K) ?_
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁).mul_const (2 * (h.costBound / (1 - β)))
  rw [add_zero] at ht1
  refine ge_of_tendsto' ht1 fun T ↦ ?_
  refine (initWindowExpectation_le_max m z₀ γ N _).trans ?_
  refine (maxInitWindowExpectation_mono m z₀ N fun I₀ ↦
    pointwise_value_diff_le_partial_sum h zStar hβ₀ hβ₁ T (z₀, I₀)).trans ?_
  calc
    maxInitWindowExpectation m z₀ N (fun I₀ ↦
        K * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m t
              (fun w ↦ wassersteinOneDist (windowBelief m w.1 w.2) (windowBelief m zStar w.2))
              (z₀, I₀) +
          β ^ T * (2 * (h.costBound / (1 - β))))
        ≤ maxInitWindowExpectation m z₀ N (fun I₀ ↦
            K * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m t
              (fun w ↦ wassersteinOneDist (windowBelief m w.1 w.2) (windowBelief m zStar w.2))
              (z₀, I₀)) +
          maxInitWindowExpectation m z₀ N (fun _ ↦ β ^ T * (2 * (h.costBound / (1 - β)))) :=
          maxInitWindowExpectation_add_le m z₀ N _ _
    _ = K * maxInitWindowExpectation m z₀ N (fun I₀ ↦
          ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m t
            (fun w ↦ wassersteinOneDist (windowBelief m w.1 w.2) (windowBelief m zStar w.2))
            (z₀, I₀)) +
          β ^ T * (2 * (h.costBound / (1 - β))) := by
          rw [maxInitWindowExpectation_const_mul m z₀ N hK_nonneg,
            maxInitWindowExpectation_const m z₀ N]
    _ ≤ K * ∑ t ∈ Finset.range T, β ^ t * expectedWassersteinStability m z₀ zStar N t +
          β ^ T * (2 * (h.costBound / (1 - β))) := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ hK_nonneg) le_rfl
          exact maxInitWindowExpectation_sum_le m z₀ N hβ₀ (Finset.range T) _

private lemma oneStep_policy_approx_diff_le {m : POMDPModel X Y U} (h : MainAssumption m)
    (zStar : BeliefSpace X) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {N : ℕ}
    (zHat : ExtWindowState X Y U N) :
    |extWindowPolicyValue m zStar β h.costBound zHat - extApproxValue m zStar β zHat| ≤
      ((h.costLip : ℝ) + (h.alpha : ℝ) * β * (h.costBound / (1 - β))) *
        wassersteinOneDist (windowBelief m zHat.1 zHat.2) (windowBelief m zStar zHat.2) +
        β * maxWindowStepExpectation m 1
          (fun w ↦
            |extWindowPolicyValue m zStar β h.costBound w - extApproxValue m zStar β w|) zHat := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have hJ_bound : ∀ I : InfoWindow Y U N,
      |approxOptimalValue m zStar β N I| ≤ h.costBound / (1 - β) :=
    abs_approxOptimalValue_le m zStar hβ₀ hβ₁ h.cost_bounded N
  set uN := extApproxPolicy m zStar β zHat
  have hpol : extWindowPolicyValue m zStar β h.costBound zHat =
      beliefCost m (windowBelief m zHat.1 zHat.2) uN +
        β * ∑ y' : Y,
          extWindowPolicyValue m zStar β h.costBound (stepExtWindow m zHat uN y') *
            obsProb m (windowBelief m zHat.1 zHat.2) uN y' := by
    simpa only [stepExtWindow_def] using extWindowPolicyValue_eq m zStar hβ₀ hβ₁ h.cost_bounded zHat
  have happ : extApproxValue m zStar β zHat =
      approxWindowCost m zStar zHat.2 uN +
        β * ∑ y' : Y,
          extApproxValue m zStar β (stepExtWindow m zHat uN y') *
            approxWindowObsProb m zStar zHat.2 uN y' :=
    approxOptimalValue_eq_policy m zStar hβ₀ hβ₁ N zHat.2
  have hsplit :
      extWindowPolicyValue m zStar β h.costBound zHat - extApproxValue m zStar β zHat =
        (beliefCost m (windowBelief m zHat.1 zHat.2) uN - approxWindowCost m zStar zHat.2 uN) +
          β * (∑ y' : Y,
            extApproxValue m zStar β (stepExtWindow m zHat uN y') *
              (obsProb m (windowBelief m zHat.1 zHat.2) uN y' -
                approxWindowObsProb m zStar zHat.2 uN y')) +
          β * (∑ y' : Y,
            (extWindowPolicyValue m zStar β h.costBound (stepExtWindow m zHat uN y') -
              extApproxValue m zStar β (stepExtWindow m zHat uN y')) *
              obsProb m (windowBelief m zHat.1 zHat.2) uN y') := by
    rw [hpol, happ]
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  have hobs_term :
      |∑ y' : Y,
        extApproxValue m zStar β (stepExtWindow m zHat uN y') *
          (obsProb m (windowBelief m zHat.1 zHat.2) uN y' -
            approxWindowObsProb m zStar zHat.2 uN y')| ≤
        (h.costBound / (1 - β)) *
          ((h.alpha : ℝ) *
            wassersteinOneDist (windowBelief m zHat.1 zHat.2) (windowBelief m zStar zHat.2)) := by
    calc
      |∑ y' : Y,
          extApproxValue m zStar β (stepExtWindow m zHat uN y') *
            (obsProb m (windowBelief m zHat.1 zHat.2) uN y' -
              approxWindowObsProb m zStar zHat.2 uN y')|
          ≤ ∑ y' : Y,
              |extApproxValue m zStar β (stepExtWindow m zHat uN y') *
                (obsProb m (windowBelief m zHat.1 zHat.2) uN y' -
                  approxWindowObsProb m zStar zHat.2 uN y')| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y' : Y,
            (h.costBound / (1 - β)) *
              |obsProb m (windowBelief m zHat.1 zHat.2) uN y' -
                approxWindowObsProb m zStar zHat.2 uN y'| := by
            refine Finset.sum_le_sum fun y' _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hJ_bound _) (abs_nonneg _)
      _ = (h.costBound / (1 - β)) *
            ∑ y' : Y,
              |obsProb m (windowBelief m zHat.1 zHat.2) uN y' -
                approxWindowObsProb m zStar zHat.2 uN y'| := (Finset.mul_sum _ _ _).symm
      _ ≤ (h.costBound / (1 - β)) *
            ((h.alpha : ℝ) *
              wassersteinOneDist (windowBelief m zHat.1 zHat.2) (windowBelief m zStar zHat.2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg h.costBound_nonneg h1β.le)
            change ∑ y' : Y, |obsProb m (windowBelief m zHat.1 zHat.2) uN y' -
                obsProb m (windowBelief m zStar zHat.2) uN y'| ≤ _
            exact obsProb_tvDist_le_alpha_mul_wassersteinOne h.trans_tv_lipschitz _ _ uN
  let diff : ExtWindowState X Y U N → ℝ := fun w ↦
    |extWindowPolicyValue m zStar β h.costBound w - extApproxValue m zStar β w|
  have hnext_term :
      |∑ y' : Y,
        (extWindowPolicyValue m zStar β h.costBound (stepExtWindow m zHat uN y') -
          extApproxValue m zStar β (stepExtWindow m zHat uN y')) *
          obsProb m (windowBelief m zHat.1 zHat.2) uN y'| ≤
        maxWindowStepExpectation m 1 diff zHat := by
    calc
      |∑ y' : Y,
          (extWindowPolicyValue m zStar β h.costBound (stepExtWindow m zHat uN y') -
            extApproxValue m zStar β (stepExtWindow m zHat uN y')) *
            obsProb m (windowBelief m zHat.1 zHat.2) uN y'|
          ≤ ∑ y' : Y,
              |(extWindowPolicyValue m zStar β h.costBound (stepExtWindow m zHat uN y') -
                extApproxValue m zStar β (stepExtWindow m zHat uN y')) *
                obsProb m (windowBelief m zHat.1 zHat.2) uN y'| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y' : Y,
            obsProb m (windowBelief m zHat.1 zHat.2) uN y' *
              diff (stepExtWindow m zHat uN y') := by
            refine Finset.sum_congr rfl fun y' _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (obsProb_nonneg m _ uN y'), mul_comm]
      _ ≤ maxWindowStepExpectation m 1 diff zHat := by
            simpa only [maxWindowStepExpectation] using Finset.le_sup' (fun v : U ↦
              ∑ y' : Y, obsProb m (windowBelief m zHat.1 zHat.2) v y' *
                diff (stepExtWindow m zHat v y')) (Finset.mem_univ uN)
  rw [hsplit]
  calc
    |(beliefCost m (windowBelief m zHat.1 zHat.2) uN - approxWindowCost m zStar zHat.2 uN) +
        β * (∑ y' : Y,
          extApproxValue m zStar β (stepExtWindow m zHat uN y') *
            (obsProb m (windowBelief m zHat.1 zHat.2) uN y' -
              approxWindowObsProb m zStar zHat.2 uN y')) +
        β * (∑ y' : Y,
          (extWindowPolicyValue m zStar β h.costBound (stepExtWindow m zHat uN y') -
            extApproxValue m zStar β (stepExtWindow m zHat uN y')) *
            obsProb m (windowBelief m zHat.1 zHat.2) uN y')|
        ≤ |beliefCost m (windowBelief m zHat.1 zHat.2) uN - approxWindowCost m zStar zHat.2 uN| +
            |β * (∑ y' : Y,
              extApproxValue m zStar β (stepExtWindow m zHat uN y') *
                (obsProb m (windowBelief m zHat.1 zHat.2) uN y' -
                  approxWindowObsProb m zStar zHat.2 uN y'))| +
            |β * (∑ y' : Y,
              (extWindowPolicyValue m zStar β h.costBound (stepExtWindow m zHat uN y') -
                extApproxValue m zStar β (stepExtWindow m zHat uN y')) *
                obsProb m (windowBelief m zHat.1 zHat.2) uN y')| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (h.costLip : ℝ) *
          wassersteinOneDist (windowBelief m zHat.1 zHat.2) (windowBelief m zStar zHat.2) +
          β * ((h.costBound / (1 - β)) *
            ((h.alpha : ℝ) *
              wassersteinOneDist (windowBelief m zHat.1 zHat.2) (windowBelief m zStar zHat.2))) +
          β * maxWindowStepExpectation m 1 diff zHat := by
          rw [abs_sub_comm (beliefCost m _ uN), abs_mul, abs_mul, abs_of_nonneg hβ₀]
          exact add_le_add (add_le_add (abs_approxWindowCost_sub_beliefCost_le h zStar zHat uN)
            (mul_le_mul_of_nonneg_left hobs_term hβ₀))
            (mul_le_mul_of_nonneg_left hnext_term hβ₀)
    _ = ((h.costLip : ℝ) + (h.alpha : ℝ) * β * (h.costBound / (1 - β))) *
          wassersteinOneDist (windowBelief m zHat.1 zHat.2) (windowBelief m zStar zHat.2) +
          β * maxWindowStepExpectation m 1 diff zHat := by ring

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
lemma abs_extWindowPolicyValue_le (m : POMDPModel X Y U) (zStar : BeliefSpace X)
    {β C : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hbound : ∀ x u, |m.cost x u| ≤ C) {N : ℕ}
    (zHat : ExtWindowState X Y U N) :
    |extWindowPolicyValue m zStar β C zHat| ≤ C / (1 - β) := by
  classical
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have : Nonempty (DiscreteExtWindow X Y U N) := ⟨⟨zHat⟩⟩
  have hfp := ContractingWith.fixedPoint_isFixedPt
    (contractingWith_extWindowPolicyBoundedOp m zStar hβ₀ hβ₁ hbound N)
  set V := ContractingWith.fixedPoint (extWindowPolicyBoundedOp m zStar (β := β) hbound N)
    (contractingWith_extWindowPolicyBoundedOp m zStar hβ₀ hβ₁ hbound N)
  have hval : extWindowPolicyValue m zStar β C zHat = V ⟨zHat⟩ := by
    change (if h : (0 ≤ β ∧ β < 1) ∧ ∀ x u, |m.cost x u| ≤ C then
      (ContractingWith.fixedPoint (extWindowPolicyBoundedOp m zStar h.2 N)
        (contractingWith_extWindowPolicyBoundedOp m zStar h.1.1 h.1.2 h.2 N)) ⟨zHat⟩ else 0) =
      V ⟨zHat⟩
    split_ifs with hcond
    · rfl
    · exact False.elim (hcond ⟨⟨hβ₀, hβ₁⟩, hbound⟩)
  have hM : ‖V‖ ≤ C + β * ‖V‖ := by
    have : Nonempty X := nonempty_of_isProbabilityMeasure (zHat.1 : Measure X)
    calc
      ‖V‖ = ‖extWindowPolicyBoundedOp m zStar hbound N V‖ := congrArg norm hfp.symm
      _ ≤ C + β * ‖V‖ := by
            rw [BoundedContinuousFunction.norm_le (add_nonneg ((abs_nonneg (m.cost
              (Classical.arbitrary X) (Classical.arbitrary U))).trans (hbound _ _))
              (mul_nonneg hβ₀ (norm_nonneg V)))]
            intro w
            set uN := extApproxPolicy m zStar β w.val
            change |beliefCost m (windowBelief m w.val.1 w.val.2) uN +
              β * ∑ y' : Y,
                V ⟨(predictorUpdate m w.val.1 (w.val.2.1 0) (oldestAction w.val.2 uN),
                      shiftInfoWindow w.val.2 uN y')⟩ *
                  obsProb m (windowBelief m w.val.1 w.val.2) uN y'| ≤ C + β * ‖V‖
            have hsum_le :
                |∑ y' : Y,
                    V ⟨(predictorUpdate m w.val.1 (w.val.2.1 0) (oldestAction w.val.2 uN),
                          shiftInfoWindow w.val.2 uN y')⟩ *
                      obsProb m (windowBelief m w.val.1 w.val.2) uN y'| ≤ ‖V‖ := by
              calc
                _ ≤ ∑ y' : Y,
                      |V ⟨(predictorUpdate m w.val.1 (w.val.2.1 0) (oldestAction w.val.2 uN),
                            shiftInfoWindow w.val.2 uN y')⟩ *
                        obsProb m (windowBelief m w.val.1 w.val.2) uN y'| :=
                  Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ y' : Y, ‖V‖ * obsProb m (windowBelief m w.val.1 w.val.2) uN y' := by
                  refine Finset.sum_le_sum fun y' _ ↦ ?_
                  rw [abs_mul, abs_of_nonneg (obsProb_nonneg m _ uN y')]
                  exact mul_le_mul_of_nonneg_right (V.norm_coe_le_norm _)
                    (obsProb_nonneg m _ uN y')
                _ = ‖V‖ := by rw [← Finset.mul_sum, sum_obsProb, mul_one]
            exact (abs_add_le _ _).trans (add_le_add
              (abs_beliefCost_le m _ uN fun x ↦ hbound x uN)
              (by rw [abs_mul, abs_of_nonneg hβ₀]; exact mul_le_mul_of_nonneg_left hsum_le hβ₀))
  rw [hval]
  exact (V.norm_coe_le_norm ⟨zHat⟩).trans ((le_div_iff₀ h1β).mpr (by linarith))

private lemma pointwise_policy_approx_diff_le_partial_sum {m : POMDPModel X Y U}
    (h : MainAssumption m) (zStar : BeliefSpace X) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {N : ℕ} :
    ∀ (T : ℕ) (zHat : ExtWindowState X Y U N),
      |extWindowPolicyValue m zStar β h.costBound zHat - extApproxValue m zStar β zHat| ≤
        ((h.costLip : ℝ) + (h.alpha : ℝ) * β * (h.costBound / (1 - β))) *
          ∑ t ∈ Finset.range T,
            β ^ t * maxWindowStepExpectation m t
              (fun w ↦
                wassersteinOneDist (windowBelief m w.1 w.2) (windowBelief m zStar w.2)) zHat +
          β ^ T * (2 * (h.costBound / (1 - β)))
  | 0, zHat => by
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, pow_zero, one_mul]
      have h2 : |extApproxValue m zStar β zHat| ≤ h.costBound / (1 - β) :=
        abs_approxOptimalValue_le m zStar hβ₀ hβ₁ h.cost_bounded N zHat.2
      exact (abs_sub _ _).trans (by
        linarith [abs_extWindowPolicyValue_le m zStar hβ₀ hβ₁ h.cost_bounded zHat, h2])
  | T + 1, zHat => by
      set K : ℝ := (h.costLip : ℝ) + (h.alpha : ℝ) * β * (h.costBound / (1 - β))
      have hK_nonneg : 0 ≤ K := seriesConst_nonneg h hβ₀ hβ₁
      have hih := pointwise_policy_approx_diff_le_partial_sum (N := N) h zStar hβ₀ hβ₁ T
      let wDist : ExtWindowState X Y U N → ℝ := fun u' ↦
        wassersteinOneDist (windowBelief m u'.1 u'.2) (windowBelief m zStar u'.2)
      have hstep :
          maxWindowStepExpectation m 1
            (fun w ↦
              |extWindowPolicyValue m zStar β h.costBound w - extApproxValue m zStar β w|) zHat ≤
          K * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m (t + 1) wDist zHat +
            β ^ T * (2 * (h.costBound / (1 - β))) := by
        calc
          maxWindowStepExpectation m 1
              (fun w ↦
                |extWindowPolicyValue m zStar β h.costBound w - extApproxValue m zStar β w|) zHat
              ≤ maxWindowStepExpectation m 1
                  (fun w ↦
                    K * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m t wDist w +
                      β ^ T * (2 * (h.costBound / (1 - β)))) zHat :=
                maxWindowStepExpectation_mono m 1 hih zHat
          _ ≤ maxWindowStepExpectation m 1
                (fun w ↦
                  K * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m t wDist w) zHat +
              maxWindowStepExpectation m 1
                (fun _ ↦ β ^ T * (2 * (h.costBound / (1 - β)))) zHat :=
              maxWindowStepExpectation_add_le m 1 _ _ zHat
          _ = K * maxWindowStepExpectation m 1
                (fun w ↦ ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m t wDist w) zHat +
              β ^ T * (2 * (h.costBound / (1 - β))) := by
              rw [maxWindowStepExpectation_const_mul m 1 hK_nonneg,
                maxWindowStepExpectation_const m 1]
          _ ≤ K * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m (t + 1) wDist zHat +
              β ^ T * (2 * (h.costBound / (1 - β))) := by
              refine add_le_add (mul_le_mul_of_nonneg_left ?_ hK_nonneg) le_rfl
              refine (maxWindowStepExpectation_one_sum_le m hβ₀ (Finset.range T)
                (fun t w ↦ maxWindowStepExpectation m t wDist w) zHat).trans_eq ?_
              exact Finset.sum_congr rfl fun t _ ↦ by
                rw [← maxWindowStepExpectation_succ_left m t wDist zHat]
      have hsum_succ :
          ∑ t ∈ Finset.range (T + 1), β ^ t * maxWindowStepExpectation m t wDist zHat =
            wDist zHat +
              β * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m (t + 1) wDist zHat := by
        rw [Finset.sum_range_succ', pow_zero, one_mul, maxWindowStepExpectation,
          Finset.mul_sum, add_comm]
        congr 1
        exact Finset.sum_congr rfl fun t _ ↦ by rw [pow_succ']; ring
      rw [hsum_succ]
      calc
        |extWindowPolicyValue m zStar β h.costBound zHat - extApproxValue m zStar β zHat|
            ≤ K * wDist zHat +
                β * (K * ∑ t ∈ Finset.range T,
                  β ^ t * maxWindowStepExpectation m (t + 1) wDist zHat +
                  β ^ T * (2 * (h.costBound / (1 - β)))) :=
              (oneStep_policy_approx_diff_le h zStar hβ₀ hβ₁ zHat).trans
                (add_le_add le_rfl (mul_le_mul_of_nonneg_left hstep hβ₀))
        _ = K * (wDist zHat +
              β * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m (t + 1) wDist zHat) +
              β ^ (T + 1) * (2 * (h.costBound / (1 - β))) := by rw [pow_succ']; ring

/-- Theorem `J_diff_policy` (`L732–789`): under `MainAssumption`, the expected performance loss
$E_{z_0^-}^{\gamma}[|J_\beta(\hat{z}_0, \tilde{\phi}^N) - J_\beta^*(\hat{z}_0)|]$ of the
finite-window policy $\tilde{\phi}^N$ on the true POMDP is bounded by
$2 (K_1 + \alpha \beta \|c\|_\infty / (1 - \beta)) \sum_{t=0}^\infty \beta^t \bar{L}_t^N$. -/
theorem policy_loss_le_wasserstein_series {m : POMDPModel X Y U} (h : MainAssumption m)
    (z₀ zStar : BeliefSpace X) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (N : ℕ)
    (γ : ∀ k : ℕ, InfoWindow Y U k → U) :
    initWindowExpectation m z₀ γ N (fun I₀ ↦
      |extWindowPolicyValue m zStar β h.costBound (z₀, I₀) -
        extOptimalValue m β h.costBound (z₀, I₀)|) ≤
      2 * ((h.costLip : ℝ) + (h.alpha : ℝ) * β * (h.costBound / (1 - β))) *
        ∑' t : ℕ, β ^ t * expectedWassersteinStability m z₀ zStar N t := by
  set K : ℝ := (h.costLip : ℝ) + (h.alpha : ℝ) * β * (h.costBound / (1 - β))
  have hK_nonneg : 0 ≤ K := seriesConst_nonneg h hβ₀ hβ₁
  have hsumm := summable_beta_pow_mul_expectedWassersteinStability m z₀ zStar hβ₀ hβ₁ N
  have ht1 : Filter.Tendsto
      (fun T : ℕ ↦ K * ∑ t ∈ Finset.range T, β ^ t * expectedWassersteinStability m z₀ zStar N t +
        β ^ T * (2 * (h.costBound / (1 - β))))
      Filter.atTop
      (𝓝 (K * ∑' t : ℕ, β ^ t * expectedWassersteinStability m z₀ zStar N t + 0)) := by
    refine Filter.Tendsto.add ((hsumm.hasSum.tendsto_sum_nat).const_mul K) ?_
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁).mul_const (2 * (h.costBound / (1 - β)))
  rw [add_zero] at ht1
  have hpol_app :
      initWindowExpectation m z₀ γ N (fun I₀ ↦
        |extWindowPolicyValue m zStar β h.costBound (z₀, I₀) -
          extApproxValue m zStar β (z₀, I₀)|) ≤
        K * ∑' t : ℕ, β ^ t * expectedWassersteinStability m z₀ zStar N t := by
    refine ge_of_tendsto' ht1 fun T ↦ ?_
    refine (initWindowExpectation_le_max m z₀ γ N _).trans ?_
    refine (maxInitWindowExpectation_mono m z₀ N fun I₀ ↦
      pointwise_policy_approx_diff_le_partial_sum h zStar hβ₀ hβ₁ T (z₀, I₀)).trans ?_
    calc
      maxInitWindowExpectation m z₀ N (fun I₀ ↦
          K * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m t
                (fun w ↦ wassersteinOneDist (windowBelief m w.1 w.2) (windowBelief m zStar w.2))
                (z₀, I₀) +
            β ^ T * (2 * (h.costBound / (1 - β))))
          ≤ maxInitWindowExpectation m z₀ N (fun I₀ ↦
              K * ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m t
                (fun w ↦ wassersteinOneDist (windowBelief m w.1 w.2) (windowBelief m zStar w.2))
                (z₀, I₀)) +
            maxInitWindowExpectation m z₀ N (fun _ ↦ β ^ T * (2 * (h.costBound / (1 - β)))) :=
            maxInitWindowExpectation_add_le m z₀ N _ _
      _ = K * maxInitWindowExpectation m z₀ N (fun I₀ ↦
            ∑ t ∈ Finset.range T, β ^ t * maxWindowStepExpectation m t
              (fun w ↦ wassersteinOneDist (windowBelief m w.1 w.2) (windowBelief m zStar w.2))
              (z₀, I₀)) +
            β ^ T * (2 * (h.costBound / (1 - β))) := by
            rw [maxInitWindowExpectation_const_mul m z₀ N hK_nonneg,
              maxInitWindowExpectation_const m z₀ N]
      _ ≤ K * ∑ t ∈ Finset.range T, β ^ t * expectedWassersteinStability m z₀ zStar N t +
            β ^ T * (2 * (h.costBound / (1 - β))) :=
            add_le_add (mul_le_mul_of_nonneg_left
              (maxInitWindowExpectation_sum_le m z₀ N hβ₀ (Finset.range T) _) hK_nonneg) le_rfl
  have happ_opt := value_diff_le_wasserstein_series h z₀ zStar hβ₀ hβ₁ N γ
  exact (initWindowExpectation_add_le m z₀ γ N _ _ _ fun I₀ ↦ abs_sub_le _ _ _).trans
    (by linarith [hpol_app, happ_opt])

end ValueAndPolicySeries

end Papers.arxiv_2409_04351
