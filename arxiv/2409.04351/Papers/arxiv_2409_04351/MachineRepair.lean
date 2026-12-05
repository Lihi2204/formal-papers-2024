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

public import Papers.arxiv_2409_04351.Learning

import PaperLib.Probability.Coupling.DoeblinMinorization
import PaperLib.Probability.MarkovChain.HarrisErgodic

/-!
# Machine Repair POMDP Model and Case Studies

Formalizes Sections 8.2–8.3 (`L1390–1468`) of Demirci, Kara, and Yüksel (`arXiv:2409.04351v1`) under
standard Lean axioms:
- `MachineState`, `machineRepairPomdp`: binary machine repair POMDP with repair probability
  $\kappa$, breakdown probability $\theta$, observation crossover $\varepsilon$, and stage costs
  $R, E$.
- `machineRepairStationaryBelief`, `machineRepairStationaryBelief_invariant`: stationary invariant
  distribution $z^* = \frac{\theta}{\theta+\kappa}\delta_0 + \frac{\kappa}{\theta+\kappa}\delta_1$
  under uniform exploration.
- `mainAssumption_machineRepair`, `dobrushinErgodicCoeff_machineRepair`: verification of
  `MainAssumption` ($\alpha = 2 \max(1 - \theta, 1 - \kappa)$, $K_1 = E$, $\|c\|_\infty = R + E$)
  and Dobrushin coefficient $\delta(Q) = 2\varepsilon$.
- `machineRepair_wassersteinStability_bound`, `machineRepair_policy_loss_bound`,
  `machineRepair_qGreedyPolicy_loss_bound`, `machineRepair_case1_rate`,
  `machineRepair_case2_rate`, `qLearningExplorationAssump_machineRepair`,
  `exists_mainAssumption_and_qLearningExplorationAssump`: repaired filter stability and policy-loss
  bounds, numerical decay rates $0.98^N$ and $0.96^N$, and joint exploration/Lipschitz witnesses.

## Source correspondence

Labels refer to `Refined_Window_L.tex` (`arXiv:2409.04351v1`):
- Sections 8.2–8.3 (`L1390–1468`): `MachineState`, `machineRepairPomdp`,
  `machineRepairStationaryBelief`, `mainAssumption_machineRepair`,
  `dobrushinErgodicCoeff_machineRepair`, `machineRepair_policy_loss_bound`,
  `machineRepair_case1_rate`, `machineRepair_case2_rate`,
  `qLearningExplorationAssump_machineRepair`.

## Source notes

- In `L1441`, `L1452`, and `L1462`, the paper writes
  $L^N \le \frac{1}{2} (\alpha (1 - \epsilon))^N$, dropping a factor of $2$: since $D = 1$ and
  $\delta(Q) = 2\epsilon$, the general bound
  $D (\alpha \frac{D}{2} (2 - \delta(Q)))^N$ evaluates to $(\alpha (1 - \epsilon))^N$ (at $N = 0$,
  $W_1(\delta_0, \delta_1) = 1 > \frac{1}{2}$). `machineRepair_wassersteinStability_bound` and
  `machineRepair_policy_loss_bound` formalize the sharp bound with prefactor $1$.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2409_04351

section MachineRepair

/-- Binary state space of the machine repair POMDP, where `broken` corresponds to $0$ (not
working) and `working` corresponds to $1$ (working). -/
inductive MachineState : Type
  | broken : MachineState
  | working : MachineState
  deriving DecidableEq, Repr, Inhabited

instance instFintypeMachineState : Fintype MachineState where
  elems := {.broken, .working}
  complete x := by cases x <;> simp

@[simp] lemma card_machineState : Fintype.card MachineState = 2 := rfl

instance instMeasurableSpaceMachineState : MeasurableSpace MachineState := ⊤

instance instDiscreteMeasurableSpaceMachineState : DiscreteMeasurableSpace MachineState :=
  ⟨fun _ ↦ trivial⟩

instance instMetricSpaceMachineState : MetricSpace MachineState where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by by_cases h : x = y <;> simp [h, eq_comm]
  dist_triangle x y z := by cases x <;> cases y <;> cases z <;> simp
  eq_of_dist_eq_zero {x y} h := by by_contra hne; simp [hne] at h

instance instDiscreteTopologyMachineState : DiscreteTopology MachineState :=
  discreteTopology_iff_isOpen_singleton.mpr fun s ↦ by
    rw [Metric.isOpen_iff]; intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
    refine ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩
    rw [Set.mem_singleton_iff]; by_contra hne
    have hd : dist y x = 1 := by cases x <;> cases y <;> simp_all [dist]
    linarith [show dist y x < 1 / 2 from hy]

instance instBorelSpaceMachineState : BorelSpace MachineState :=
  DiscreteMeasurableSpace.toBorelSpace

@[simp] lemma dist_machineState_broken_working :
    dist MachineState.broken MachineState.working = 1 := rfl

@[simp] lemma dist_machineState_working_broken :
    dist MachineState.working MachineState.broken = 1 := rfl

/-- Diameter $D = \sup_{x, y \in \mathbb{X}} d(x, y) = 1$ of `MachineState` under the discrete
metric. -/
theorem stateDiam_machineState : stateDiam MachineState = 1 := by
  rw [stateDiam_def]
  refine le_antisymm
    (Metric.diam_le_of_forall_dist_le zero_le_one fun x _ y _ ↦ by
      cases x <;> cases y <;> simp) ?_
  simpa using Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace
    (Set.mem_univ MachineState.broken) (Set.mem_univ MachineState.working)

/-- One-step state transition measure $\mathcal{T}(\cdot \mid x, u)$ of the machine repair POMDP
with repair success probability $\kappa$ and breakdown probability $\theta$. -/
noncomputable def machineRepairTransMeasure (κ θ : ℝ) (p : MachineState × Fin 2) :
    Measure MachineState :=
  match p with
  | (.broken, 0) => Measure.dirac .broken
  | (.broken, 1) =>
      ENNReal.ofReal (1 - κ) • Measure.dirac .broken + ENNReal.ofReal κ • Measure.dirac .working
  | (.working, 0) =>
      ENNReal.ofReal θ • Measure.dirac .broken + ENNReal.ofReal (1 - θ) • Measure.dirac .working
  | (.working, 1) => Measure.dirac .working

lemma isProbabilityMeasure_machineRepairTransMeasure {κ θ : ℝ}
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (p : MachineState × Fin 2) :
    IsProbabilityMeasure (machineRepairTransMeasure κ θ p) := by
  rcases p with ⟨x, u⟩; fin_cases u <;> cases x
  · simp only [machineRepairTransMeasure]; infer_instance
  · refine ⟨?_⟩
    simp only [machineRepairTransMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hθ₀ (sub_nonneg.mpr hθ₁), add_sub_cancel, ENNReal.ofReal_one]
  · refine ⟨?_⟩
    simp only [machineRepairTransMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hκ₁) hκ₀, sub_add_cancel, ENNReal.ofReal_one]
  · simp only [machineRepairTransMeasure]; infer_instance

/-- One-step observation distribution $Q(\cdot \mid x)$ of the machine repair POMDP with binary
symmetric crossover probability $\varepsilon$. -/
noncomputable def machineRepairObsMeasure (ε : ℝ) (x : MachineState) : Measure (Fin 2) :=
  match x with
  | .broken => ENNReal.ofReal (1 - ε) • Measure.dirac 0 + ENNReal.ofReal ε • Measure.dirac 1
  | .working => ENNReal.ofReal ε • Measure.dirac 0 + ENNReal.ofReal (1 - ε) • Measure.dirac 1

lemma isProbabilityMeasure_machineRepairObsMeasure {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (x : MachineState) :
    IsProbabilityMeasure (machineRepairObsMeasure ε x) := by
  cases x
  · refine ⟨?_⟩
    simp only [machineRepairObsMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε₁) hε₀, sub_add_cancel, ENNReal.ofReal_one]
  · refine ⟨?_⟩
    simp only [machineRepairObsMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hε₀ (sub_nonneg.mpr hε₁), add_sub_cancel, ENNReal.ofReal_one]

/-- One-stage cost $c(x, u)$ of the machine repair POMDP with repair cost $R$ and broken-machine
holding cost $E$. -/
def machineRepairCost (R E : ℝ) (x : MachineState) (u : Fin 2) : ℝ :=
  match x, u with
  | .broken, 1 => R + E
  | .broken, 0 => E
  | .working, 0 => 0
  | .working, 1 => R

/-- The machine repair POMDP with repair probability $\kappa$, breakdown probability $\theta$,
observation error probability $\varepsilon$, repair cost $R$, and breakdown cost $E$. -/
@[expose] noncomputable def machineRepairPomdp (κ θ ε R E : ℝ)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) : POMDPModel MachineState (Fin 2) (Fin 2) where
  transKernel := Kernel.ofFunOfCountable (machineRepairTransMeasure κ θ)
  isMarkovKernel_trans := ⟨fun p ↦ isProbabilityMeasure_machineRepairTransMeasure hκ₀ hκ₁ hθ₀ hθ₁ p⟩
  obsKernel := Kernel.ofFunOfCountable (machineRepairObsMeasure ε)
  isMarkovKernel_obs := ⟨fun x ↦ isProbabilityMeasure_machineRepairObsMeasure hε₀ hε₁ x⟩
  cost := machineRepairCost R E
  measurable_cost := measurable_of_countable _

@[simp] lemma machineRepairPomdp_transKernel_apply (κ θ ε R E : ℝ)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (p : MachineState × Fin 2) :
    (machineRepairPomdp κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ hε₁).transKernel p =
      machineRepairTransMeasure κ θ p := rfl

@[simp] lemma machineRepairPomdp_obsKernel_apply (κ θ ε R E : ℝ)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (x : MachineState) :
    (machineRepairPomdp κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ hε₁).obsKernel x =
      machineRepairObsMeasure ε x := rfl

@[simp] lemma machineRepairPomdp_cost_apply (κ θ ε R E : ℝ)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (x : MachineState) (u : Fin 2) :
    (machineRepairPomdp κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ hε₁).cost x u =
      machineRepairCost R E x u := rfl

/-- Stationary state distribution $z^* = \frac{\theta}{\theta + \kappa} \delta_{\mathrm{broken}}
+ \frac{\kappa}{\theta + \kappa} \delta_{\mathrm{working}}$ under uniform random exploration
$\Pr(u = 0) = \Pr(u = 1) = \frac{1}{2}$. -/
noncomputable def machineRepairStationaryBelief (κ θ : ℝ)
    (hκ₀ : 0 ≤ κ) (hθ₀ : 0 ≤ θ) (hθκ : 0 < θ + κ) : BeliefSpace MachineState :=
  ⟨ENNReal.ofReal (θ / (θ + κ)) • Measure.dirac MachineState.broken +
    ENNReal.ofReal (κ / (θ + κ)) • Measure.dirac MachineState.working,
   ⟨by
     simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
       Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
     rw [← ENNReal.ofReal_add (div_nonneg hθ₀ hθκ.le) (div_nonneg hκ₀ hθκ.le),
       ← add_div, div_self hθκ.ne', ENNReal.ofReal_one]⟩⟩

@[simp] lemma machineRepairStationaryBelief_broken (κ θ : ℝ)
    (hκ₀ : 0 ≤ κ) (hθ₀ : 0 ≤ θ) (hθκ : 0 < θ + κ) :
    ((machineRepairStationaryBelief κ θ hκ₀ hθ₀ hθκ : BeliefSpace MachineState) :
        Measure MachineState) {.broken} = ENNReal.ofReal (θ / (θ + κ)) := by
  simp [machineRepairStationaryBelief]

@[simp] lemma machineRepairStationaryBelief_working (κ θ : ℝ)
    (hκ₀ : 0 ≤ κ) (hθ₀ : 0 ≤ θ) (hθκ : 0 < θ + κ) :
    ((machineRepairStationaryBelief κ θ hκ₀ hθ₀ hθκ : BeliefSpace MachineState) :
        Measure MachineState) {.working} = ENNReal.ofReal (κ / (θ + κ)) := by
  simp [machineRepairStationaryBelief]

private lemma machineRepair_beliefStep_singletons (κ θ ε R E : ℝ)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (z : BeliefSpace MachineState) :
    ((beliefStep (machineRepairPomdp κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ hε₁) z 0 :
        BeliefSpace MachineState) : Measure MachineState) {.broken} =
      (z : Measure MachineState) {.broken} +
        ENNReal.ofReal θ * (z : Measure MachineState) {.working} ∧
    ((beliefStep (machineRepairPomdp κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ hε₁) z 1 :
        BeliefSpace MachineState) : Measure MachineState) {.broken} =
      ENNReal.ofReal (1 - κ) * (z : Measure MachineState) {.broken} ∧
    ((beliefStep (machineRepairPomdp κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ hε₁) z 0 :
        BeliefSpace MachineState) : Measure MachineState) {.working} =
      ENNReal.ofReal (1 - θ) * (z : Measure MachineState) {.working} ∧
    ((beliefStep (machineRepairPomdp κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ hε₁) z 1 :
        BeliefSpace MachineState) : Measure MachineState) {.working} =
      ENNReal.ofReal κ * (z : Measure MachineState) {.broken} +
        (z : Measure MachineState) {.working} := by
  let m := machineRepairPomdp κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ hε₁
  have hcomp : ∀ (u : Fin 2) (y : MachineState),
      ((beliefStep m z u : BeliefSpace MachineState) : Measure MachineState) {y} =
        m.transKernel (.broken, u) {y} * (z : Measure MachineState) {.broken} +
          m.transKernel (.working, u) {y} * (z : Measure MachineState) {.working} := by
    intro u y
    rw [beliefStep_coe, Measure.bind_apply (measurableSet_singleton _)
      (actionKernel m u).measurable.aemeasurable, lintegral_fintype]
    have huniv : (Finset.univ : Finset MachineState) = {.broken, .working} := rfl
    rw [huniv, Finset.sum_pair (by decide)]; rfl
  exact ⟨by rw [hcomp 0 .broken]; simp [m, machineRepairTransMeasure, mul_comm],
    by rw [hcomp 1 .broken]; simp [m, machineRepairTransMeasure, mul_comm],
    by rw [hcomp 0 .working]; simp [m, machineRepairTransMeasure, mul_comm],
    by rw [hcomp 1 .working]; simp [m, machineRepairTransMeasure, mul_comm]⟩

/-- Invariance of $z^* = \frac{\theta}{\theta + \kappa} \delta_0 + \frac{\kappa}{\theta + \kappa}
\delta_1$ under the uniform `(1/2, 1/2)` exploration policy on `machineRepairPomdp`. -/
theorem machineRepairStationaryBelief_invariant (κ θ ε R E : ℝ)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hθκ : 0 < θ + κ) :
    explorationStep (machineRepairPomdp κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ hε₁)
      (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
      (machineRepairStationaryBelief κ θ hκ₀ hθ₀ hθκ) =
      (machineRepairStationaryBelief κ θ hκ₀ hθ₀ hθκ : Measure MachineState) := by
  let m := machineRepairPomdp κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ hε₁
  let zStar := machineRepairStationaryBelief κ θ hκ₀ hθ₀ hθκ
  have hsing := machineRepair_beliefStep_singletons κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ hε₁ zStar
  have h1mκ : 0 ≤ 1 - κ := sub_nonneg.mpr hκ₁
  have h1mθ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
  have hp0 : 0 ≤ θ / (θ + κ) := div_nonneg hθ₀ hθκ.le
  have hp1 : 0 ≤ κ / (θ + κ) := div_nonneg hκ₀ hθκ.le
  refine Measure.ext_of_singleton fun x ↦ ?_
  have hexp : ∀ y : MachineState,
      explorationStep m (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) zStar {y} =
        ENNReal.ofReal (1 / 2) *
            ((beliefStep m zStar 0 : BeliefSpace MachineState) : Measure MachineState) {y} +
          ENNReal.ofReal (1 / 2) *
            ((beliefStep m zStar 1 : BeliefSpace MachineState) : Measure MachineState) {y} :=
    fun y ↦ by
      rw [explorationStep_def, Fin.sum_univ_two]; simp
  rw [hexp x]; cases x
  · rw [hsing.1, hsing.2.1, machineRepairStationaryBelief_broken,
      machineRepairStationaryBelief_working, ← ENNReal.ofReal_mul hθ₀,
      ← ENNReal.ofReal_add hp0 (mul_nonneg hθ₀ hp1), ← ENNReal.ofReal_mul h1mκ,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (add_nonneg hp0 (mul_nonneg hθ₀ hp1)))
        (mul_nonneg (by norm_num) (mul_nonneg h1mκ hp0))]
    congr 1; field_simp [hθκ.ne']; ring
  · rw [hsing.2.2.1, hsing.2.2.2, machineRepairStationaryBelief_broken,
      machineRepairStationaryBelief_working, ← ENNReal.ofReal_mul h1mθ,
      ← ENNReal.ofReal_mul hκ₀, ← ENNReal.ofReal_add (mul_nonneg hκ₀ hp0) hp1,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (mul_nonneg h1mθ hp1))
        (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hκ₀ hp0) hp1))]
    congr 1; field_simp [hθκ.ne']; ring

/-- Verification of `MainAssumption` for `machineRepairPomdp` with transition Lipschitz constant
$\alpha = 2 \max(1 - \theta, 1 - \kappa)$, cost Lipschitz constant $K_1 = E$, and uniform cost
bound $\|c\|_\infty = R + E$. -/
@[expose] noncomputable def mainAssumption_machineRepair (κ θ ε R E : ℝ)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hR₀ : 0 ≤ R) (hE₀ : 0 ≤ E) :
    MainAssumption (machineRepairPomdp κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ hε₁) where
  alpha := ⟨2 * max (1 - θ) (1 - κ),
    mul_nonneg zero_le_two (le_max_of_le_left (sub_nonneg.mpr hθ₁))⟩
  trans_tv_lipschitz x x' u := by
    let m := machineRepairPomdp κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ hε₁
    have hbw : ∀ v : Fin 2,
        tvDist (actionKernel m v .broken) (actionKernel m v .working) ≤
          2 * max (1 - θ) (1 - κ) := by
      intro v; fin_cases v
      · have h0 : actionKernel m (0 : Fin 2) .broken = Measure.dirac .broken := rfl
        have h1 : actionKernel m (0 : Fin 2) .working =
            ENNReal.ofReal θ • Measure.dirac .broken +
              ENNReal.ofReal (1 - θ) • Measure.dirac .working := rfl
        have : IsProbabilityMeasure (actionKernel m (0 : Fin 2) .working) :=
          isProbabilityMeasure_machineRepairTransMeasure hκ₀ hκ₁ hθ₀ hθ₁ (.working, 0)
        change tvDist (actionKernel m (0 : Fin 2) .broken)
          (actionKernel m (0 : Fin 2) .working) ≤ _
        rw [h0, MeasureTheory.tvDist_dirac_left MachineState.broken,
          show (actionKernel m (0 : Fin 2) .working).real {.broken} = θ by
            rw [h1, measureReal_def]; simp [ENNReal.toReal_ofReal hθ₀]]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two
      · have h0 : actionKernel m (1 : Fin 2) .broken =
            ENNReal.ofReal (1 - κ) • Measure.dirac .broken +
              ENNReal.ofReal κ • Measure.dirac .working := rfl
        have h1 : actionKernel m (1 : Fin 2) .working = Measure.dirac .working := rfl
        have : IsProbabilityMeasure (actionKernel m (1 : Fin 2) .broken) :=
          isProbabilityMeasure_machineRepairTransMeasure hκ₀ hκ₁ hθ₀ hθ₁ (.broken, 1)
        change tvDist (actionKernel m (1 : Fin 2) .broken)
          (actionKernel m (1 : Fin 2) .working) ≤ _
        rw [h1, tvDist_comm, MeasureTheory.tvDist_dirac_left MachineState.working,
          show (actionKernel m (1 : Fin 2) .broken).real {.working} = κ by
            rw [h0, measureReal_def]; simp [ENNReal.toReal_ofReal hκ₀]]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two
    change tvDist (actionKernel m u x) (actionKernel m u x') ≤
      (2 * max (1 - θ) (1 - κ)) * dist x x'
    cases x <;> cases x'
    · simp
    · simpa only [dist_machineState_broken_working, mul_one] using hbw u
    · rw [tvDist_comm]; simpa only [dist_machineState_working_broken, mul_one] using hbw u
    · simp
  costLip := ⟨E, hE₀⟩
  cost_lipschitz x x' u := by
    change |machineRepairCost R E x u - machineRepairCost R E x' u| ≤ E * dist x x'
    fin_cases u <;> cases x <;> cases x' <;> simp [machineRepairCost, abs_of_nonneg hE₀]
  costBound := R + E
  costBound_nonneg := add_nonneg hR₀ hE₀
  cost_bounded x u := by
    change |machineRepairCost R E x u| ≤ R + E
    fin_cases u <;> cases x <;>
      simp [machineRepairCost, abs_of_nonneg hE₀, abs_of_nonneg hR₀,
        abs_of_nonneg (add_nonneg hR₀ hE₀)] <;> linarith

@[simp] lemma mainAssumption_machineRepair_alpha_coe (κ θ ε R E : ℝ)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hR₀ : 0 ≤ R) (hE₀ : 0 ≤ E) :
    ((mainAssumption_machineRepair κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ hε₁ hR₀ hE₀).alpha : ℝ) =
      2 * max (1 - θ) (1 - κ) := rfl

@[simp] lemma mainAssumption_machineRepair_costLip_coe (κ θ ε R E : ℝ)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hR₀ : 0 ≤ R) (hE₀ : 0 ≤ E) :
    ((mainAssumption_machineRepair κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ hε₁ hR₀ hE₀).costLip : ℝ) =
      E := rfl

@[simp] lemma mainAssumption_machineRepair_costBound (κ θ ε R E : ℝ)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hR₀ : 0 ≤ R) (hE₀ : 0 ≤ E) :
    (mainAssumption_machineRepair κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ hε₁ hR₀ hE₀).costBound =
      R + E := rfl

private lemma machineRepairObsMeasure_apply (ε : ℝ) (x : MachineState) (A : Set (Fin 2)) :
    machineRepairObsMeasure ε x A =
      A.indicator (fun _ ↦ if x = .broken then ENNReal.ofReal (1 - ε) else ENNReal.ofReal ε) 0 +
      A.indicator (fun _ ↦ if x = .broken then ENNReal.ofReal ε else ENNReal.ofReal (1 - ε)) 1 := by
  by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A <;>
    cases x <;> simp [machineRepairObsMeasure, h0, h1]

/-- Dobrushin ergodic coefficient $\delta(Q) = 2\varepsilon$ of the binary symmetric observation
channel in `machineRepairPomdp` when $0 \le \varepsilon \le \frac{1}{2}$. -/
theorem dobrushinErgodicCoeff_machineRepair (κ θ ε R E : ℝ)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hε₀ : 0 ≤ ε) (hε₂ : ε ≤ 1 / 2) :
    dobrushinErgodicCoeff
      (machineRepairPomdp κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ (by linarith)).obsKernel = 2 * ε := by
  let m := machineRepairPomdp κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ (by linarith)
  have h1mε : 0 ≤ 1 - ε := by linarith
  have h1m2ε : 0 ≤ 1 - 2 * ε := by linarith
  have : IsProbabilityMeasure (m.obsKernel .broken) :=
    isProbabilityMeasure_machineRepairObsMeasure hε₀ (by linarith) .broken
  have : IsProbabilityMeasure (m.obsKernel .working) :=
    isProbabilityMeasure_machineRepairObsMeasure hε₀ (by linarith) .working
  rw [dobrushinErgodicCoeff_def]
  suffices hdob : ProbabilityTheory.dobrushinCoeff m.obsKernel = 1 - 2 * ε by rw [hdob]; ring
  refine le_antisymm ?_ ?_
  · rw [ProbabilityTheory.dobrushinCoeff_le_iff h1m2ε]
    have hbw : tvDist (m.obsKernel .broken) (m.obsKernel .working) ≤ 2 * (1 - 2 * ε) := by
      have hetv : etvDist (m.obsKernel .broken) (m.obsKernel .working) ≤
          2 * ENNReal.ofReal (1 - 2 * ε) := by
        rw [MeasureTheory.etvDist_le_two_mul_iff (by simp only [IsProbabilityMeasure.measure_univ])]
        intro A _
        simp only [m, machineRepairPomdp_obsKernel_apply, machineRepairObsMeasure_apply]
        by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A <;>
          simp only [h0, h1, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true,
            ↓reduceIte, reduceCtorEq, zero_add, add_zero]
        · rw [add_comm (ENNReal.ofReal (1 - ε))]; exact le_self_add
        · rw [← ENNReal.ofReal_add hε₀ h1m2ε]; exact ENNReal.ofReal_le_ofReal (by linarith)
        · rw [← ENNReal.ofReal_add h1mε h1m2ε]; exact ENNReal.ofReal_le_ofReal (by linarith)
        · exact zero_le
      have htoReal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal h1m2ε] at htoReal
    intro x x'; cases x <;> cases x'
    · simp; linarith
    · exact hbw
    · rw [tvDist_comm]; exact hbw
    · simp; linarith
  · have hsplit := MeasureTheory.tvDist_restrict_add_compl
      (μ := m.obsKernel .broken) (ν := m.obsKernel .working) (measurableSet_singleton (0 : Fin 2))
    have hcomp : ({(0 : Fin 2)} : Set (Fin 2))ᶜ = {1} := by ext y; fin_cases y <;> simp
    have hle0 : (m.obsKernel .working).restrict {0} ≤ (m.obsKernel .broken).restrict {0} := by
      refine Measure.le_iff.mpr fun A hA ↦ ?_
      rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
      simp only [m, machineRepairPomdp_obsKernel_apply, machineRepairObsMeasure_apply,
        show (1 : Fin 2) ∉ A ∩ {0} by simp, Set.indicator_of_notMem, not_false_eq_true, add_zero]
      by_cases h0 : (0 : Fin 2) ∈ A ∩ {0}
      · simp only [h0, Set.indicator_of_mem, ↓reduceIte, reduceCtorEq]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · simp only [h0, Set.indicator_of_notMem, not_false_eq_true, le_rfl]
    have hle1 : (m.obsKernel .broken).restrict {1} ≤ (m.obsKernel .working).restrict {1} := by
      refine Measure.le_iff.mpr fun A hA ↦ ?_
      rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
      simp only [m, machineRepairPomdp_obsKernel_apply, machineRepairObsMeasure_apply,
        show (0 : Fin 2) ∉ A ∩ {1} by simp, Set.indicator_of_notMem, not_false_eq_true, zero_add]
      by_cases h1 : (1 : Fin 2) ∈ A ∩ {1}
      · simp only [h1, Set.indicator_of_mem, ↓reduceIte, reduceCtorEq]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · simp only [h1, Set.indicator_of_notMem, not_false_eq_true, le_rfl]
    rw [hcomp, MeasureTheory.tvDist_of_ge hle0, MeasureTheory.tvDist_of_le hle1] at hsplit
    have hreal : ∀ (x : MachineState) (y : Fin 2),
        ((m.obsKernel x).restrict {y}).real Set.univ =
          if (x = .broken ∧ y = 0) ∨ (x = .working ∧ y = 1) then 1 - ε else ε := by
      intro x y; rw [measureReal_def, Measure.restrict_apply_univ]
      cases x <;> fin_cases y <;>
        simp [m, machineRepairObsMeasure_apply, ENNReal.toReal_ofReal h1mε,
          ENNReal.toReal_ofReal hε₀]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [hreal .broken 0, hreal .working 0, hreal .working 1, hreal .broken 1] at hsplit
    simp only [h01, h10, true_and, reduceCtorEq, false_and, and_false, ↓reduceIte,
      or_false, false_or] at hsplit
    have htv_eq : tvDist (m.obsKernel .broken) (m.obsKernel .working) = 2 * (1 - 2 * ε) := by
      linarith
    have hub := ProbabilityTheory.tvDist_le_two_mul_dobrushinCoeff m.obsKernel .broken .working
    linarith

/-- Repaired geometric Wasserstein filter stability bound
$\bar{L}_t^N \le \left(2 \max(1 - \theta, 1 - \kappa)(1 - \varepsilon)\right)^N$
for the machine repair POMDP. -/
theorem machineRepair_wassersteinStability_bound (κ θ ε R E : ℝ)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hε₀ : 0 ≤ ε) (hε₂ : ε ≤ 1 / 2) (hR₀ : 0 ≤ R) (hE₀ : 0 ≤ E)
    (z₀ zStar : BeliefSpace MachineState) (N t : ℕ) :
    expectedWassersteinStability
      (machineRepairPomdp κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ (by linarith)) z₀ zStar N t ≤
      ((2 * max (1 - θ) (1 - κ)) * (1 - ε)) ^ N := by
  have hbound := expectedWassersteinStability_le_geometric
    (mainAssumption_machineRepair κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ (by linarith) hR₀ hE₀) z₀ zStar N t
  simp only [mainAssumption_machineRepair_alpha_coe, stateDiam_machineState,
    dobrushinErgodicCoeff_machineRepair κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ hε₂, one_mul] at hbound
  exact hbound.trans_eq (by congr 1; ring)

/-- Geometric finite-window policy performance loss bound for the machine repair POMDP:
$$E_{z_0^-}^{\gamma}\left[\left|J_\beta(\hat{z}_0, \tilde{\phi}^N) -
J_\beta^*(\hat{z}_0)\right|\right] \le
\frac{2 (E (1 - \beta) + \alpha \beta (R + E))}{(1 - \beta)^2}
\left(\alpha (1 - \varepsilon)\right)^N.$$ -/
theorem machineRepair_policy_loss_bound (κ θ ε R E : ℝ)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hε₀ : 0 ≤ ε) (hε₂ : ε ≤ 1 / 2) (hR₀ : 0 ≤ R) (hE₀ : 0 ≤ E)
    (z₀ zStar : BeliefSpace MachineState) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (N : ℕ)
    (γ : ∀ k : ℕ, InfoWindow (Fin 2) (Fin 2) k → Fin 2) :
    initWindowExpectation
      (machineRepairPomdp κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ (by linarith)) z₀ γ N
      (fun I₀ ↦
        |extWindowPolicyValue (machineRepairPomdp κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ (by linarith))
            zStar β (R + E) (z₀, I₀) -
          extOptimalValue (machineRepairPomdp κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ (by linarith))
            β (R + E) (z₀, I₀)|) ≤
      (2 * (E * (1 - β) + (2 * max (1 - θ) (1 - κ)) * β * (R + E)) / (1 - β) ^ 2) *
        ((2 * max (1 - θ) (1 - κ)) * (1 - ε)) ^ N := by
  have hbound := policy_loss_le_wasserstein_geometric
    (mainAssumption_machineRepair κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ (by linarith) hR₀ hE₀)
    z₀ zStar hβ₀ hβ₁ N γ
  simp only [mainAssumption_machineRepair_alpha_coe, mainAssumption_machineRepair_costLip_coe,
    mainAssumption_machineRepair_costBound, stateDiam_machineState,
    dobrushinErgodicCoeff_machineRepair κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ hε₂, one_mul] at hbound
  exact hbound.trans_eq (by congr 2; ring)

/-- Geometric performance loss bound for any Q-greedy finite-window policy $\gamma^N$ on the
machine repair POMDP. -/
theorem machineRepair_qGreedyPolicy_loss_bound (κ θ ε R E : ℝ)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hε₀ : 0 ≤ ε) (hε₂ : ε ≤ 1 / 2) (hR₀ : 0 ≤ R) (hE₀ : 0 ≤ E)
    (z₀ zStar : BeliefSpace MachineState) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (N : ℕ)
    {γN : InfoWindow (Fin 2) (Fin 2) N → Fin 2}
    (hγN : IsQGreedyPolicy
      (machineRepairPomdp κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ (by linarith)) zStar β N γN)
    (γ : ∀ k : ℕ, InfoWindow (Fin 2) (Fin 2) k → Fin 2) :
    initWindowExpectation
      (machineRepairPomdp κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ (by linarith)) z₀ γ N
      (fun I₀ ↦
        |extStationaryPolicyValue (machineRepairPomdp κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ (by linarith))
            γN β (R + E) (z₀, I₀) -
          extOptimalValue (machineRepairPomdp κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ (by linarith))
            β (R + E) (z₀, I₀)|) ≤
      (2 * (E * (1 - β) + (2 * max (1 - θ) (1 - κ)) * β * (R + E)) / (1 - β) ^ 2) *
        ((2 * max (1 - θ) (1 - κ)) * (1 - ε)) ^ N := by
  have hbound := qGreedyPolicy_loss_le_wasserstein_geometric
    (mainAssumption_machineRepair κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ (by linarith) hR₀ hE₀)
    z₀ zStar hβ₀ hβ₁ N hγN γ
  simp only [mainAssumption_machineRepair_alpha_coe, mainAssumption_machineRepair_costLip_coe,
    mainAssumption_machineRepair_costBound, stateDiam_machineState,
    dobrushinErgodicCoeff_machineRepair κ θ ε R E hκ₀ hκ₁ hθ₀ hθ₁ hε₀ hε₂, one_mul] at hbound
  exact hbound.trans_eq (by congr 2; ring)

/-- First Case Study: for $\varepsilon = 0.3$, $\kappa = 0.3$, $\theta = 0.3$, the geometric decay
factor satisfies $\alpha (1 - \varepsilon) = 0.98 < 1$ and $\bar{L}_t^N \le 0.98^N$. -/
theorem machineRepair_case1_rate (R E : ℝ) (hR₀ : 0 ≤ R) (hE₀ : 0 ≤ E)
    (z₀ zStar : BeliefSpace MachineState) (N t : ℕ) :
    (2 * max (1 - (0.3 : ℝ)) (1 - (0.3 : ℝ))) * (1 - (0.3 : ℝ)) = 0.98 ∧
      expectedWassersteinStability
        (machineRepairPomdp 0.3 0.3 0.3 R E
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        z₀ zStar N t ≤ (0.98 : ℝ) ^ N := by
  have hrate : (2 * max (1 - (0.3 : ℝ)) (1 - (0.3 : ℝ))) * (1 - (0.3 : ℝ)) = 0.98 := by norm_num
  exact ⟨hrate, by
    have hb := machineRepair_wassersteinStability_bound 0.3 0.3 0.3 R E
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hR₀ hE₀ z₀ zStar N t
    rwa [hrate] at hb⟩

/-- Second Case Study: for $\varepsilon = 0.2$, $\kappa = 0.4$, $\theta = 0.4$, the geometric decay
factor satisfies $\alpha (1 - \varepsilon) = 0.96 < 1$ and $\bar{L}_t^N \le 0.96^N$. -/
theorem machineRepair_case2_rate (R E : ℝ) (hR₀ : 0 ≤ R) (hE₀ : 0 ≤ E)
    (z₀ zStar : BeliefSpace MachineState) (N t : ℕ) :
    (2 * max (1 - (0.4 : ℝ)) (1 - (0.4 : ℝ))) * (1 - (0.2 : ℝ)) = 0.96 ∧
      expectedWassersteinStability
        (machineRepairPomdp 0.4 0.4 0.2 R E
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        z₀ zStar N t ≤ (0.96 : ℝ) ^ N := by
  have hrate : (2 * max (1 - (0.4 : ℝ)) (1 - (0.4 : ℝ))) * (1 - (0.2 : ℝ)) = 0.96 := by norm_num
  exact ⟨hrate, by
    have hb := machineRepair_wassersteinStability_bound 0.4 0.4 0.2 R E
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hR₀ hE₀ z₀ zStar N t
    rwa [hrate] at hb⟩

private lemma machineRepair_isDoeblinMinorized {κ θ ε R E : ℝ}
    (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    let m := machineRepairPomdp κ θ ε R E hκ₀.le hκ₁ hθ₀.le hθ₁ hε₀.le hε₁.le
    IsDoeblinMinorized (explorationKernel m (fun _ : Fin 2 ↦ (1 / 2 : ℝ)))
      ((1 / 2) * min κ θ) (machineRepairStationaryBelief κ θ hκ₀.le hθ₀.le (by linarith) :
        Measure MachineState) := by
  classical
  intro m
  let ν : Measure MachineState :=
    (machineRepairStationaryBelief κ θ hκ₀.le hθ₀.le (by linarith) : Measure MachineState)
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hmin_pos : 0 < (1 / 2 : ℝ) * min κ θ := by positivity
  rw [ProbabilityTheory.isDoeblinMinorized_iff]
  refine ⟨hmin_pos.le, hν_prob, fun x B hB ↦ ?_⟩
  have hker_apply : ∀ y : MachineState,
      explorationKernel m (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) x {y} =
        ENNReal.ofReal (1 / 2) * actionKernel m 0 x {y} +
          ENNReal.ofReal (1 / 2) * actionKernel m 1 x {y} := fun y ↦ by
    rw [explorationKernel_apply m _ x (measurableSet_singleton y), Fin.sum_univ_two]
  have hpt : ∀ y : MachineState,
      ENNReal.ofReal ((1 / 2 : ℝ) * min κ θ) * ν {y} ≤
        explorationKernel m (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) x {y} := by
    intro y
    rw [hker_apply y, actionKernel_apply, actionKernel_apply,
      machineRepairPomdp_transKernel_apply, machineRepairPomdp_transKernel_apply]
    have hlo_min : (1 / 2 : ℝ) * min κ θ ≤ 1 / 2 * κ ∧ (1 / 2 : ℝ) * min κ θ ≤ 1 / 2 * θ :=
      ⟨by nlinarith [min_le_left κ θ], by nlinarith [min_le_right κ θ]⟩
    have hν_le : ν {y} ≤ 1 := prob_le_one
    cases x <;> cases y
    · have hm0 : m.transKernel (.broken, 0) {.broken} = 1 := by
        change machineRepairTransMeasure κ θ (.broken, 0) {.broken} = 1
        simp [machineRepairTransMeasure]
      have hsub : ENNReal.ofReal ((1 / 2 : ℝ) * min κ θ) * ν {.broken} ≤
          ENNReal.ofReal (1 / 2) * m.transKernel (.broken, 0) {.broken} := by
        rw [hm0, mul_one]
        exact (mul_le_of_le_one_right zero_le hν_le).trans
          (ENNReal.ofReal_le_ofReal (by
            nlinarith [min_le_left κ θ, min_le_right κ θ, hκ₁, hθ₁]))
      exact hsub.trans le_self_add
    · have hm1 : m.transKernel (.broken, 1) {.working} = ENNReal.ofReal κ := by
        change machineRepairTransMeasure κ θ (.broken, 1) {.working} = ENNReal.ofReal κ
        simp [machineRepairTransMeasure]
      have hsub : ENNReal.ofReal ((1 / 2 : ℝ) * min κ θ) * ν {.working} ≤
          ENNReal.ofReal (1 / 2) * m.transKernel (.broken, 1) {.working} := by
        rw [hm1, ← ENNReal.ofReal_mul (by norm_num)]
        exact (mul_le_of_le_one_right zero_le hν_le).trans
          (ENNReal.ofReal_le_ofReal hlo_min.1)
      exact hsub.trans le_add_self
    · have hm0 : m.transKernel (.working, 0) {.broken} = ENNReal.ofReal θ := by
        change machineRepairTransMeasure κ θ (.working, 0) {.broken} = ENNReal.ofReal θ
        simp [machineRepairTransMeasure]
      have hsub : ENNReal.ofReal ((1 / 2 : ℝ) * min κ θ) * ν {.broken} ≤
          ENNReal.ofReal (1 / 2) * m.transKernel (.working, 0) {.broken} := by
        rw [hm0, ← ENNReal.ofReal_mul (by norm_num)]
        exact (mul_le_of_le_one_right zero_le hν_le).trans
          (ENNReal.ofReal_le_ofReal hlo_min.2)
      exact hsub.trans le_self_add
    · have hm1 : m.transKernel (.working, 1) {.working} = 1 := by
        change machineRepairTransMeasure κ θ (.working, 1) {.working} = 1
        simp [machineRepairTransMeasure]
      have hsub : ENNReal.ofReal ((1 / 2 : ℝ) * min κ θ) * ν {.working} ≤
          ENNReal.ofReal (1 / 2) * m.transKernel (.working, 1) {.working} := by
        rw [hm1, mul_one]
        exact (mul_le_of_le_one_right zero_le hν_le).trans
          (ENNReal.ofReal_le_ofReal (by
            nlinarith [min_le_left κ θ, min_le_right κ θ, hκ₁, hθ₁]))
      exact hsub.trans le_add_self
  have hdecomp : B = ⋃ y ∈ (Finset.univ.filter (· ∈ B)), ({y} : Set MachineState) := by
    ext y; simp
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  rw [measure_biUnion_finset (fun y _ z _ hyz ↦ disjoint_singleton.mpr hyz)
      (fun y _ ↦ measurableSet_singleton y),
    measure_biUnion_finset (fun y _ z _ hyz ↦ disjoint_singleton.mpr hyz)
      (fun y _ ↦ measurableSet_singleton y),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ ↦ hpt y

/-- Explicit witness of `QLearningExplorationAssump` for `machineRepairPomdp` under uniform random
exploration `σ = (1/2, 1/2)` whenever `0 < κ ≤ 1`, `0 < θ ≤ 1`, and `0 < ε < 1`. -/
@[expose] noncomputable def qLearningExplorationAssump_machineRepair (κ θ ε R E : ℝ)
    (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    QLearningExplorationAssump
      (machineRepairPomdp κ θ ε R E hκ₀.le hκ₁ hθ₀.le hθ₁ hε₀.le hε₁.le) where
  sigma := fun _ ↦ 1 / 2
  sigma_pos := fun _ ↦ by norm_num
  sum_sigma := by rw [Fin.sum_univ_two]; norm_num
  invariantMeasure := machineRepairStationaryBelief κ θ hκ₀.le hθ₀.le (by linarith)
  invariantMeasure_spec :=
    machineRepairStationaryBelief_invariant κ θ ε R E hκ₀.le hκ₁ hθ₀.le hθ₁ hε₀.le hε₁.le
      (by linarith)
  harrisRecurrent := by
    let m := machineRepairPomdp κ θ ε R E hκ₀.le hκ₁ hθ₀.le hθ₁ hε₀.le hε₁.le
    let ν : Measure MachineState :=
      (machineRepairStationaryBelief κ θ hκ₀.le hθ₀.le (by linarith) : Measure MachineState)
    have : IsMarkovKernel (explorationKernel m (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) :=
      isMarkovKernel_explorationKernel m (fun _ ↦ by norm_num) (by rw [Fin.sum_univ_two]; norm_num)
    have hinv : (explorationKernel m (fun _ : Fin 2 ↦ (1 / 2 : ℝ))).Invariant ν := by
      rw [ProbabilityTheory.Kernel.Invariant]
      exact (explorationKernel_comp_eq_explorationStep m _ _).trans
        (machineRepairStationaryBelief_invariant κ θ ε R E hκ₀.le hκ₁ hθ₀.le hθ₁
          hε₀.le hε₁.le (by linarith))
    have hdoeb := machineRepair_isDoeblinMinorized (R := R) (E := E) hκ₀ hκ₁ hθ₀ hθ₁ hε₀ hε₁
    have hmin_pos : 0 < (1 / 2 : ℝ) * min κ θ := by positivity
    exact ProbabilityTheory.Kernel.isHarrisRecurrent_of_tendsto_tvDist hinv fun x ↦ by
      have hcomp := hdoeb.tendsto_tvDist_pow_comp_invariant hmin_pos (μ := Measure.dirac x) hinv
      refine hcomp.congr fun n ↦ ?_
      change tvDist (((explorationKernel m fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ^ n) ∘ₘ Measure.dirac x) ν =
        tvDist (((explorationKernel m fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ^ n) x)
          (machineRepairStationaryBelief κ θ hκ₀.le hθ₀.le (by linarith) : Measure MachineState)
      rw [Measure.dirac_bind
        (explorationKernel m (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ^ n).measurable x]
  obs_pos x y := by
    let m := machineRepairPomdp κ θ ε R E hκ₀.le hκ₁ hθ₀.le hθ₁ hε₀.le hε₁.le
    rw [obsLikelihood_apply, show m.obsKernel x = machineRepairObsMeasure ε x from rfl,
      measureReal_def]
    refine ENNReal.toReal_pos ?_ (measure_ne_top (m.obsKernel x) {y})
    cases x <;> fin_cases y <;>
      simp [machineRepairObsMeasure, (ENNReal.ofReal_pos.mpr hε₀).ne',
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr hε₁)).ne']

/-- Joint non-vacuity witness showing that `MainAssumption` and `QLearningExplorationAssump` hold
simultaneously on a genuine non-trivial POMDP (`machineRepairPomdp` with `κ = 0.3, θ = 0.3,
ε = 0.3, R = 1, E = 1`). -/
theorem exists_mainAssumption_and_qLearningExplorationAssump :
    ∃ m : POMDPModel MachineState (Fin 2) (Fin 2),
      Nonempty (MainAssumption m) ∧ Nonempty (QLearningExplorationAssump m) :=
  ⟨machineRepairPomdp 0.3 0.3 0.3 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ⟨mainAssumption_machineRepair 0.3 0.3 0.3 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨qLearningExplorationAssump_machineRepair 0.3 0.3 0.3 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩⟩

end MachineRepair

end Papers.arxiv_2409_04351
