module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Zhou, Yanglei Song, Serdar Yüksel,
   "Robustness to Model Approximation, Model Learning From Data, and Sample Complexity in
   Wasserstein Regular MDPs", arXiv:2410.14116 (v6), https://arxiv.org/abs/2410.14116v6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Core Definitions for Wasserstein Regular MDPs

Foundational definitions, trajectory measures, value functions, kernel discrepancy metrics, and
regularity assumptions for discrete-time Markov decision processes (MDPs) on general measurable
and metric spaces.

## Main declarations

- `Papers.arxiv_2410_14116.AdmissiblePolicy`,
  `Papers.arxiv_2410_14116.stationaryPolicy`,
  `Papers.arxiv_2410_14116.initMeasure`,
  `Papers.arxiv_2410_14116.transAt`,
  `Papers.arxiv_2410_14116.stepKernel`,
  `Papers.arxiv_2410_14116.trajMeasure`,
  `Papers.arxiv_2410_14116.policyStepOp`:
  history-dependent admissible policies, deterministic stationary policies, Ionescu–Tulcea
  state-action trajectory measures on `ℕ → X × U`, and one-step expectation identities.
- `Papers.arxiv_2410_14116.discountedValue`,
  `Papers.arxiv_2410_14116.optDiscountedValue`,
  `Papers.arxiv_2410_14116.averageValue`,
  `Papers.arxiv_2410_14116.optAverageValue`:
  discounted-cost and average-cost value functions, integral-sum characterizations, Bellman
  consistency for stationary policies, and uniform bounds.
- `Papers.arxiv_2410_14116.supNorm`,
  `Papers.arxiv_2410_14116.kernelFunDist`,
  `Papers.arxiv_2410_14116.kernelWassersteinEDist`,
  `Papers.arxiv_2410_14116.kernelFunDist_ofReal_le_mul_wassersteinEDist`,
  `Papers.arxiv_2410_14116.kernelFunDist_le_mul_wassersteinEDist_toReal`,
  `Papers.arxiv_2410_14116.kernelWassersteinEDist_eq_iSup_kernelFunDist`,
  `Papers.arxiv_2410_14116.kernelWassersteinEDist_eq_iSup_kernelFunDist_of_compactSpace`:
  supremum norm, uniform kernel test-function discrepancy $d_f(\mathcal{T}, \mathcal{S})$,
  uniform Wasserstein-1 kernel discrepancy $d_{W_1}(\mathcal{T}, \mathcal{S})$, comparison bound
  for Lipschitz test functions, and dual exchange-of-suprema characterizations.
- `Papers.arxiv_2410_14116.BoundedMeasurableMDP`,
  `Papers.arxiv_2410_14116.BasicRegularity`,
  `Papers.arxiv_2410_14116.WassersteinRegular`,
  `Papers.arxiv_2410_14116.Minorization`,
  `Papers.arxiv_2410_14116.AverageWassersteinRegular`,
  `Papers.arxiv_2410_14116.EquicontinuousAssump`,
  `Papers.arxiv_2410_14116.KernelJointWassersteinLipschitz`:
  MDP regularity, Wasserstein Lipschitz, minorization, and vanishing-discount equicontinuity
  assumptions.

## Source correspondence

Corresponds to `ZSYModelApproximation.tex` (`arXiv:2410.14116v6`):
- Section 1.1: controlled transition kernels, admissible policies $\Gamma_A$,
  trajectory expectations, discounted-cost criteria $J_\beta, J_\beta^*$, and average-cost
  criteria $J_\infty, J_\infty^*$.
- Section 1.4:
  basic regularity, uniform discrepancies $d_f$ and $d_{W_1}$, dual exchange of suprema,
  Lipschitz comparison lemma, and Wasserstein-regular MDPs.
- Section 2.1: minorization condition and
  compactness / uniform Lipschitz / joint Wasserstein-Lipschitz assumptions.
- Section 2.4: average-cost Wasserstein-contraction regularity.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2410_14116

/-! ### 1. Admissible Policies and State-Action Trajectory Measures -/

/-- A randomized history-dependent admissible policy on state space `X` and action space `U`.
At time `0`, `policy0` maps the initial state `X` to a probability distribution on `U`; at time
`t + 1`, `policySucc t` maps the past state-action pairs `(X × U)^{t+1}` together with the current
state `X` (canonically measurably isomorphic to `X^{t+2} × U^{t+1}`) to a probability distribution
on `U`. -/
@[ext]
structure AdmissiblePolicy (X U : Type*) [MeasurableSpace X] [MeasurableSpace U] where
  /-- Action selection kernel at time `0` given the initial state. -/
  policy0 : Kernel X U
  /-- `policy0` is a Markov kernel. -/
  markov0 : IsMarkovKernel policy0
  /-- Action selection kernel at time `t + 1` given the history up to `t` and current state. -/
  policySucc (t : ℕ) : Kernel ((↥(Finset.Iic t) → X × U) × X) U
  /-- Each `policySucc t` is a Markov kernel. -/
  markovSucc (t : ℕ) : IsMarkovKernel (policySucc t)

section Trajectory

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

/-- The initial-time kernel of an admissible policy is a Markov kernel. -/
instance instIsMarkovKernelPolicy0 (γ : AdmissiblePolicy X U) : IsMarkovKernel γ.policy0 :=
  γ.markov0

/-- Each successor-time kernel of an admissible policy is a Markov kernel. -/
instance instIsMarkovKernelPolicySucc (γ : AdmissiblePolicy X U) (t : ℕ) :
    IsMarkovKernel (γ.policySucc t) :=
  γ.markovSucc t

/-- A deterministic stationary policy determined by a measurable selector `g : X → U`. -/
noncomputable def stationaryPolicy (g : X → U) (hg : Measurable g) : AdmissiblePolicy X U where
  policy0 := Kernel.deterministic g hg
  markov0 := inferInstance
  policySucc t :=
    Kernel.deterministic (fun p : (↥(Finset.Iic t) → X × U) × X ↦ g p.2)
      (hg.comp measurable_snd)
  markovSucc _ := inferInstance

/-- Evaluation of `stationaryPolicy g hg` at time `0`. -/
@[simp]
theorem stationaryPolicy_policy0 (g : X → U) (hg : Measurable g) :
    (stationaryPolicy g hg).policy0 = Kernel.deterministic g hg := by
  rw [stationaryPolicy]

/-- Evaluation of `stationaryPolicy g hg` at time `t + 1`. -/
@[simp]
theorem stationaryPolicy_policySucc (g : X → U) (hg : Measurable g) (t : ℕ) :
    (stationaryPolicy g hg).policySucc t =
      Kernel.deterministic (fun p : (↥(Finset.Iic t) → X × U) × X ↦ g p.2)
        (hg.comp measurable_snd) := by
  rw [stationaryPolicy]

/-- When the action space is nonempty, admissible policies exist (e.g. constant stationary ones). -/
instance instNonemptyAdmissiblePolicy [Nonempty U] : Nonempty (AdmissiblePolicy X U) :=
  let ⟨u₀⟩ := ‹Nonempty U›
  ⟨stationaryPolicy (fun _ ↦ u₀) measurable_const⟩

/-- Initial state-action probability distribution on `X × U` starting at `x` under policy `γ`. -/
noncomputable def initMeasure (γ : AdmissiblePolicy X U) (x : X) : Measure (X × U) :=
  Measure.dirac x ⊗ₘ γ.policy0

/-- Definitional unfolding of `initMeasure`. -/
theorem initMeasure_def (γ : AdmissiblePolicy X U) (x : X) :
    initMeasure γ x = Measure.dirac x ⊗ₘ γ.policy0 := by
  rw [initMeasure]

/-- `initMeasure γ x` is a probability measure. -/
instance instIsProbabilityMeasureInitMeasure (γ : AdmissiblePolicy X U) (x : X) :
    IsProbabilityMeasure (initMeasure γ x) := by
  rw [initMeasure_def]
  infer_instance

private lemma integrable_of_bounded_measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (hbdd : ∃ M : ℝ, ∀ ω, |f ω| ≤ M) :
    Integrable f μ := by
  obtain ⟨M, hM⟩ := hbdd
  refine .of_bound hf.aestronglyMeasurable M (ae_of_all _ fun ω ↦ ?_)
  simpa [Real.norm_eq_abs] using hM ω

/-- Expectation of a bounded measurable function under the initial state-action distribution
`initMeasure γ x`. -/
theorem integral_initMeasure (γ : AdmissiblePolicy X U) (x : X) {f : X × U → ℝ}
    (hf : Measurable f) (hbdd : ∃ M : ℝ, ∀ z, |f z| ≤ M) :
    ∫ z, f z ∂(initMeasure γ x) = ∫ u, f (x, u) ∂(γ.policy0 x) := by
  rw [initMeasure_def, Measure.integral_compProd (integrable_of_bounded_measurable hf hbdd)]
  exact integral_dirac' (fun x' ↦ ∫ u, f (x', u) ∂(γ.policy0 x')) x
    (hf.stronglyMeasurable.integral_kernel_prod_right')

/-- Transition kernel from the state-action history up to time `t` to the next state `X_{t+1}`,
obtained by evaluating the controlled transition kernel `T` at the time-`t` pair. -/
noncomputable def transAt (T : Kernel (X × U) X) (t : ℕ) :
    Kernel (↥(Finset.Iic t) → X × U) X :=
  T.comap (fun h ↦ h ⟨t, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

/-- Definitional unfolding of `transAt`. -/
theorem transAt_def (T : Kernel (X × U) X) (t : ℕ) :
    transAt T t = T.comap (fun h ↦ h ⟨t, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _) := by
  rw [transAt]

/-- Pointwise evaluation of `transAt T t` at a history `h`. -/
@[simp]
theorem transAt_apply (T : Kernel (X × U) X) (t : ℕ) (h : ↥(Finset.Iic t) → X × U) :
    transAt T t h = T (h ⟨t, Finset.mem_Iic.2 le_rfl⟩) := by
  rw [transAt_def, Kernel.comap_apply]

/-- `transAt T t` is a Markov kernel whenever `T` is a Markov kernel. -/
instance instIsMarkovKernelTransAt (T : Kernel (X × U) X) [IsMarkovKernel T] (t : ℕ) :
    IsMarkovKernel (transAt T t) := by
  rw [transAt_def]
  infer_instance

/-- One-step state-action transition kernel from history up to time `t` to `(X_{t+1}, U_{t+1})`,
sampling `X_{t+1}` via `T` and then `U_{t+1}` via `γ.policySucc t`. -/
noncomputable def stepKernel (T : Kernel (X × U) X) (γ : AdmissiblePolicy X U) (t : ℕ) :
    Kernel (↥(Finset.Iic t) → X × U) (X × U) :=
  transAt T t ⊗ₖ γ.policySucc t

/-- Definitional unfolding of `stepKernel`. -/
theorem stepKernel_def (T : Kernel (X × U) X) (γ : AdmissiblePolicy X U) (t : ℕ) :
    stepKernel T γ t = transAt T t ⊗ₖ γ.policySucc t := by
  rw [stepKernel]

/-- `stepKernel T γ t` is a Markov kernel whenever `T` is a Markov kernel. -/
instance instIsMarkovKernelStepKernel (T : Kernel (X × U) X) [IsMarkovKernel T]
    (γ : AdmissiblePolicy X U) (t : ℕ) :
    IsMarkovKernel (stepKernel T γ t) := by
  rw [stepKernel_def]
  infer_instance

/-- Infinite-horizon state-action trajectory probability measure on `ℕ → X × U` induced by a
controlled transition kernel `T`, admissible policy `γ`, and initial state `x`, constructed via
Ionescu–Tulcea (`ProbabilityTheory.Kernel.trajMeasure`). -/
noncomputable def trajMeasure (T : Kernel (X × U) X) [IsMarkovKernel T]
    (γ : AdmissiblePolicy X U) (x : X) : Measure (ℕ → X × U) :=
  Kernel.trajMeasure (X := fun _ ↦ X × U) (initMeasure γ x) (stepKernel T γ)

/-- Definitional unfolding of `trajMeasure`. -/
theorem trajMeasure_def (T : Kernel (X × U) X) [IsMarkovKernel T]
    (γ : AdmissiblePolicy X U) (x : X) :
    trajMeasure T γ x =
      Kernel.trajMeasure (X := fun _ ↦ X × U) (initMeasure γ x) (stepKernel T γ) := by
  rw [trajMeasure]

/-- `trajMeasure T γ x` is a probability measure. -/
instance instIsProbabilityMeasureTrajMeasure (T : Kernel (X × U) X) [IsMarkovKernel T]
    (γ : AdmissiblePolicy X U) (x : X) :
    IsProbabilityMeasure (trajMeasure T γ x) := by
  rw [trajMeasure_def]
  infer_instance

/-- The time-`0` marginal of `trajMeasure T γ x` is `initMeasure γ x`. -/
@[simp]
theorem trajMeasure_map_eval_zero (T : Kernel (X × U) X) [IsMarkovKernel T]
    (γ : AdmissiblePolicy X U) (x : X) :
    (trajMeasure T γ x).map (fun ω ↦ ω 0) = initMeasure γ x := by
  let e := MeasurableEquiv.piUnique fun _ : ↥(Finset.Iic (0 : ℕ)) ↦ X × U
  have h0 : (trajMeasure T γ x).map (frestrictLe 0) = (initMeasure γ x).map e.symm := by
    rw [trajMeasure_def, Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe _),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  let eval0 : (↥(Finset.Iic (0 : ℕ)) → X × U) → X × U :=
    fun u ↦ u ⟨0, Finset.mem_Iic.2 le_rfl⟩
  have heval0 : Measurable eval0 := measurable_pi_apply _
  have hid : eval0 ∘ e.symm = id := by
    funext z
    simp [eval0, e, MeasurableEquiv.piUnique, Equiv.piUnique, uniqueElim_const]
  have hcomp : (fun ω : ℕ → X × U ↦ ω 0) = eval0 ∘ frestrictLe 0 := by
    funext ω
    rfl
  calc (trajMeasure T γ x).map (fun ω ↦ ω 0)
      = (trajMeasure T γ x).map (eval0 ∘ frestrictLe 0) := by rw [hcomp]
    _ = ((trajMeasure T γ x).map (frestrictLe 0)).map eval0 :=
        (Measure.map_map heval0 (measurable_frestrictLe 0)).symm
    _ = initMeasure γ x := by
        rw [h0, Measure.map_map heval0 e.symm.measurable, hid, Measure.map_id]

/-- Joint law of the prefix up to time `t` and the state-action pair at time `t + 1`. -/
theorem trajMeasure_map_frestrictLe_compProd (T : Kernel (X × U) X) [IsMarkovKernel T]
    (γ : AdmissiblePolicy X U) (x : X) (t : ℕ) :
    (trajMeasure T γ x).map (frestrictLe t) ⊗ₘ stepKernel T γ t =
      (trajMeasure T γ x).map (fun ω ↦ (frestrictLe t ω, ω (t + 1))) := by
  rw [trajMeasure_def]
  exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure

/-- Time-`0` expectation identity for a bounded measurable function of `(X_0, U_0)`. -/
theorem integral_trajMeasure_zero (T : Kernel (X × U) X) [IsMarkovKernel T]
    (γ : AdmissiblePolicy X U) (x : X) {f : X × U → ℝ}
    (hf : Measurable f) (hbdd : ∃ M : ℝ, ∀ z, |f z| ≤ M) :
    ∫ ω, f (ω 0) ∂(trajMeasure T γ x) = ∫ u, f (x, u) ∂(γ.policy0 x) := by
  have hmap : ∫ ω, f (ω 0) ∂(trajMeasure T γ x) =
      ∫ z, f z ∂((trajMeasure T γ x).map (fun ω ↦ ω 0)) :=
    (integral_map (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable).symm
  rw [hmap, trajMeasure_map_eval_zero, integral_initMeasure γ x hf hbdd]

/-- One-step expectation identity for a bounded measurable function of `(X_{t+1}, U_{t+1})`. -/
theorem integral_trajMeasure_succ_stateAction (T : Kernel (X × U) X) [IsMarkovKernel T]
    (γ : AdmissiblePolicy X U) (x : X) (t : ℕ) {f : X × U → ℝ}
    (hf : Measurable f) (hbdd : ∃ M : ℝ, ∀ z, |f z| ≤ M) :
    ∫ ω, f (ω (t + 1)) ∂(trajMeasure T γ x) =
      ∫ h, (∫ x', (∫ u', f (x', u') ∂(γ.policySucc t (h, x')))
        ∂(T (h ⟨t, Finset.mem_Iic.2 le_rfl⟩)))
        ∂((trajMeasure T γ x).map (frestrictLe t)) := by
  have hpair : Measurable fun ω : ℕ → X × U ↦ (frestrictLe t ω, ω (t + 1)) :=
    (measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1))
  have h1 : ∫ ω, f (ω (t + 1)) ∂(trajMeasure T γ x) =
      ∫ p : (↥(Finset.Iic t) → X × U) × (X × U), f p.2
        ∂((trajMeasure T γ x).map (fun ω ↦ (frestrictLe t ω, ω (t + 1)))) :=
    (integral_map hpair.aemeasurable (hf.comp measurable_snd).aestronglyMeasurable).symm
  rw [h1, ← trajMeasure_map_frestrictLe_compProd]
  have hint : Integrable (fun p : (↥(Finset.Iic t) → X × U) × (X × U) ↦ f p.2)
      ((trajMeasure T γ x).map (frestrictLe t) ⊗ₘ stepKernel T γ t) :=
    integrable_of_bounded_measurable (hf.comp measurable_snd)
      (let ⟨M, hM⟩ := hbdd; ⟨M, fun p ↦ hM p.2⟩)
  rw [Measure.integral_compProd hint]
  refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
  have hint_step : Integrable (fun z : X × U ↦ f z) ((transAt T t ⊗ₖ γ.policySucc t) h) :=
    integrable_of_bounded_measurable hf hbdd
  rw [stepKernel_def]
  calc ∫ b, f (h, b).2 ∂(transAt T t ⊗ₖ γ.policySucc t) h
      = ∫ b, f b ∂(transAt T t ⊗ₖ γ.policySucc t) h := rfl
    _ = ∫ x', ∫ u', f (x', u') ∂(γ.policySucc t (h, x')) ∂(transAt T t h) :=
        ProbabilityTheory.integral_compProd hint_step
    _ = ∫ x', ∫ u', f (x', u') ∂(γ.policySucc t (h, x')) ∂(T (h ⟨t, Finset.mem_Iic.2 le_rfl⟩)) :=
        by rw [transAt_apply]

/-- One-step Markov expectation identity for a bounded measurable function of `X_{t+1}`. -/
theorem integral_trajMeasure_succ_state (T : Kernel (X × U) X) [IsMarkovKernel T]
    (γ : AdmissiblePolicy X U) (x : X) (t : ℕ) {v : X → ℝ}
    (hv : Measurable v) (hbdd : ∃ M : ℝ, ∀ y, |v y| ≤ M) :
    ∫ ω, v (ω (t + 1)).1 ∂(trajMeasure T γ x) =
      ∫ ω, (∫ y, v y ∂(T (ω t))) ∂(trajMeasure T γ x) := by
  have hsucc := integral_trajMeasure_succ_stateAction T γ x t (f := fun z ↦ v z.1)
    (hv.comp measurable_fst) (let ⟨M, hM⟩ := hbdd; ⟨M, fun z ↦ hM z.1⟩)
  rw [hsucc]
  have hconst : ∀ h : ↥(Finset.Iic t) → X × U,
      (∫ x', (∫ _u', v x' ∂(γ.policySucc t (h, x'))) ∂(T (h ⟨t, Finset.mem_Iic.2 le_rfl⟩))) =
        ∫ y, v y ∂(T (h ⟨t, Finset.mem_Iic.2 le_rfl⟩)) := fun h ↦ by
    refine integral_congr_ae (ae_of_all _ fun x' ↦ ?_)
    simp [integral_const]
  simp_rw [hconst]
  have hker : Measurable fun h : ↥(Finset.Iic t) → X × U ↦
      ∫ y, v y ∂(T (h ⟨t, Finset.mem_Iic.2 le_rfl⟩)) :=
    (hv.stronglyMeasurable.integral_kernel (κ := T)).measurable.comp (measurable_pi_apply _)
  rw [integral_map (measurable_frestrictLe t).aemeasurable hker.aestronglyMeasurable]
  rfl

/-- One-step expectation operator associated with a transition kernel `T` and stationary policy
`g : X → U`: `(policyStepOp T g v) x = ∫ y, v y ∂(T (x, g x))`. -/
noncomputable def policyStepOp (T : Kernel (X × U) X) (g : X → U) (v : X → ℝ) (x : X) : ℝ :=
  ∫ y, v y ∂(T (x, g x))

/-- Definitional unfolding of `policyStepOp`. -/
theorem policyStepOp_def (T : Kernel (X × U) X) (g : X → U) (v : X → ℝ) :
    policyStepOp T g v = fun x ↦ ∫ y, v y ∂(T (x, g x)) := by
  funext x
  rw [policyStepOp]

/-- Pointwise evaluation of `policyStepOp`. -/
@[simp]
theorem policyStepOp_apply (T : Kernel (X × U) X) (g : X → U) (v : X → ℝ) (x : X) :
    policyStepOp T g v x = ∫ y, v y ∂(T (x, g x)) := by
  rw [policyStepOp_def]

/-- Measurability of `policyStepOp T g v` when `g` and `v` are measurable. -/
theorem measurable_policyStepOp (T : Kernel (X × U) X) {g : X → U}
    (hg : Measurable g) {v : X → ℝ} (hv : Measurable v) :
    Measurable (policyStepOp T g v) :=
  (hv.stronglyMeasurable.integral_kernel (κ := T)).measurable.comp (measurable_id.prodMk hg)

/-- Uniform bound preservation for `policyStepOp`. -/
theorem abs_policyStepOp_le (T : Kernel (X × U) X) [IsMarkovKernel T] (g : X → U) {v : X → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hv : ∀ y, |v y| ≤ M) (x : X) :
    |policyStepOp T g v x| ≤ M := by
  rw [policyStepOp_apply]
  by_cases hi : Integrable v (T (x, g x))
  · calc |∫ y, v y ∂(T (x, g x))|
        ≤ ∫ y, |v y| ∂(T (x, g x)) := abs_integral_le_integral_abs
      _ ≤ ∫ _y, M ∂(T (x, g x)) :=
          integral_mono hi.abs (integrable_const M) hv
      _ = M := by simp
  · rw [integral_undef hi, abs_zero]
    exact hM

/-- Measurability of iterates `(policyStepOp T g)^[t] v`. -/
theorem measurable_iterate_policyStepOp (T : Kernel (X × U) X) {g : X → U}
    (hg : Measurable g) {v : X → ℝ} (hv : Measurable v) (t : ℕ) :
    Measurable ((policyStepOp T g)^[t] v) := by
  induction t with
  | zero => exact hv
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact measurable_policyStepOp T hg ih

/-- Uniform bound preservation for iterates `(policyStepOp T g)^[t] v`. -/
theorem abs_iterate_policyStepOp_le (T : Kernel (X × U) X) [IsMarkovKernel T] (g : X → U)
    {v : X → ℝ} {M : ℝ} (hM : 0 ≤ M) (hv : ∀ y, |v y| ≤ M) (t : ℕ) (x : X) :
    |(policyStepOp T g)^[t] v x| ≤ M := by
  induction t generalizing x with
  | zero => exact hv x
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact abs_policyStepOp_le T g hM ih x

/-- Time-`0` expectation under a deterministic stationary policy `g`. -/
theorem integral_trajMeasure_stationary_zero (T : Kernel (X × U) X) [IsMarkovKernel T]
    {g : X → U} (hg : Measurable g) (x : X) {f : X × U → ℝ}
    (hf : Measurable f) (hbdd : ∃ M : ℝ, ∀ z, |f z| ≤ M) :
    ∫ ω, f (ω 0) ∂(trajMeasure T (stationaryPolicy g hg) x) = f (x, g x) := by
  rw [integral_trajMeasure_zero T (stationaryPolicy g hg) x hf hbdd, stationaryPolicy_policy0,
    Kernel.deterministic_apply]
  exact integral_dirac' (fun u ↦ f (x, u)) (g x)
    (hf.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable

/-- Under a deterministic stationary policy `g`, the expectation of `f (ω t)` equals that of
`f ((ω t).1, g (ω t).1)`. -/
theorem integral_trajMeasure_stationary_action_eq (T : Kernel (X × U) X) [IsMarkovKernel T]
    {g : X → U} (hg : Measurable g) (x : X) (t : ℕ) {f : X × U → ℝ}
    (hf : Measurable f) (hbdd : ∃ M : ℝ, ∀ z, |f z| ≤ M) :
    ∫ ω, f (ω t) ∂(trajMeasure T (stationaryPolicy g hg) x) =
      ∫ ω, f ((ω t).1, g (ω t).1) ∂(trajMeasure T (stationaryPolicy g hg) x) := by
  have hfg : Measurable fun y : X ↦ f (y, g y) := hf.comp (measurable_id.prodMk hg)
  have hbdd' : ∃ M : ℝ, ∀ y : X, |f (y, g y)| ≤ M :=
    let ⟨M, hM⟩ := hbdd; ⟨M, fun y ↦ hM (y, g y)⟩
  cases t with
  | zero =>
    rw [integral_trajMeasure_stationary_zero T hg x hf hbdd,
      integral_trajMeasure_stationary_zero T hg x (f := fun z ↦ f (z.1, g z.1))
        (hfg.comp measurable_fst) (let ⟨M, hM⟩ := hbdd'; ⟨M, fun z ↦ hM z.1⟩)]
  | succ k =>
    rw [integral_trajMeasure_succ_stateAction T (stationaryPolicy g hg) x k hf hbdd]
    have hinner : ∀ h : ↥(Finset.Iic k) → X × U,
        (∫ x', (∫ u', f (x', u') ∂((stationaryPolicy g hg).policySucc k (h, x')))
          ∂(T (h ⟨k, Finset.mem_Iic.2 le_rfl⟩))) =
          ∫ x', f (x', g x') ∂(T (h ⟨k, Finset.mem_Iic.2 le_rfl⟩)) := fun h ↦ by
      refine integral_congr_ae (ae_of_all _ fun x' ↦ ?_)
      rw [stationaryPolicy_policySucc]
      dsimp only
      rw [Kernel.deterministic_apply]
      exact integral_dirac' (fun u' ↦ f (x', u')) (g x')
        (hf.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
    simp_rw [hinner]
    have hker : Measurable fun h : ↥(Finset.Iic k) → X × U ↦
        ∫ x', f (x', g x') ∂(T (h ⟨k, Finset.mem_Iic.2 le_rfl⟩)) :=
      (hfg.stronglyMeasurable.integral_kernel (κ := T)).measurable.comp (measurable_pi_apply _)
    rw [integral_map (measurable_frestrictLe k).aemeasurable hker.aestronglyMeasurable]
    exact (integral_trajMeasure_succ_state T (stationaryPolicy g hg) x k hfg hbdd').symm

/-- One-step expectation identity under a deterministic stationary policy `g`. -/
theorem integral_trajMeasure_stationary_succ (T : Kernel (X × U) X) [IsMarkovKernel T]
    {g : X → U} (hg : Measurable g) (x : X) (t : ℕ) {f : X × U → ℝ}
    (hf : Measurable f) (hbdd : ∃ M : ℝ, ∀ z, |f z| ≤ M) :
    ∫ ω, f (ω (t + 1)) ∂(trajMeasure T (stationaryPolicy g hg) x) =
      ∫ ω, (∫ y, f (y, g y) ∂(T (ω t))) ∂(trajMeasure T (stationaryPolicy g hg) x) := by
  rw [integral_trajMeasure_stationary_action_eq T hg x (t + 1) hf hbdd]
  exact integral_trajMeasure_succ_state T (stationaryPolicy g hg) x t
    (hf.comp (measurable_id.prodMk hg)) (let ⟨M, hM⟩ := hbdd; ⟨M, fun y ↦ hM (y, g y)⟩)

/-- Under a deterministic stationary policy `g`, the time-`t` expected state value equals the
`t`-fold iterate of `policyStepOp T g`. -/
theorem integral_trajMeasure_stationary_state_eq_iterate (T : Kernel (X × U) X) [IsMarkovKernel T]
    {g : X → U} (hg : Measurable g) (x : X) (t : ℕ) {v : X → ℝ}
    (hv : Measurable v) (hbdd : ∃ M : ℝ, ∀ y, |v y| ≤ M) :
    ∫ ω, v (ω t).1 ∂(trajMeasure T (stationaryPolicy g hg) x) =
      (policyStepOp T g)^[t] v x := by
  induction t generalizing v with
  | zero =>
    simpa using integral_trajMeasure_stationary_zero T hg x (f := fun z ↦ v z.1)
      (hv.comp measurable_fst) (let ⟨M, hM⟩ := hbdd; ⟨M, fun z ↦ hM z.1⟩)
  | succ k ih =>
    obtain ⟨M, hM⟩ := hbdd
    have hM0 : 0 ≤ M := le_trans (abs_nonneg (v x)) (hM x)
    have hT : Measurable fun z : X × U ↦ ∫ y, v y ∂(T z) :=
      (hv.stronglyMeasurable.integral_kernel (κ := T)).measurable
    have hTbdd : ∃ M' : ℝ, ∀ z : X × U, |∫ y, v y ∂(T z)| ≤ M' := by
      refine ⟨M, fun z ↦ ?_⟩
      calc |∫ y, v y ∂(T z)|
          ≤ ∫ y, |v y| ∂(T z) := abs_integral_le_integral_abs
        _ ≤ ∫ _y, M ∂(T z) :=
            integral_mono (integrable_of_bounded_measurable hv ⟨M, hM⟩).abs
              (integrable_const M) hM
        _ = M := by simp
    rw [integral_trajMeasure_succ_state T (stationaryPolicy g hg) x k hv ⟨M, hM⟩,
      integral_trajMeasure_stationary_action_eq T hg x k hT hTbdd]
    have hstep := ih (v := policyStepOp T g v) (measurable_policyStepOp T hg hv)
      ⟨M, abs_policyStepOp_le T g hM0 hM⟩
    simpa [policyStepOp_apply, Function.iterate_succ_apply] using hstep

/-- Under a deterministic stationary policy `g`, the time-`t` expected cost equals the `t`-fold
iterate of `policyStepOp T g` applied to `y ↦ c (y, g y)`. -/
theorem integral_trajMeasure_stationary_eq_iterate (T : Kernel (X × U) X) [IsMarkovKernel T]
    {g : X → U} (hg : Measurable g) (x : X) (t : ℕ) {c : X × U → ℝ}
    (hc : Measurable c) (hbdd : ∃ M : ℝ, ∀ z, |c z| ≤ M) :
    ∫ ω, c (ω t) ∂(trajMeasure T (stationaryPolicy g hg) x) =
      (policyStepOp T g)^[t] (fun y ↦ c (y, g y)) x := by
  rw [integral_trajMeasure_stationary_action_eq T hg x t hc hbdd]
  exact integral_trajMeasure_stationary_state_eq_iterate T hg x t
    (hc.comp (measurable_id.prodMk hg)) (let ⟨M, hM⟩ := hbdd; ⟨M, fun y ↦ hM (y, g y)⟩)

end Trajectory

/-! ### 2. Discounted-Cost and Average-Cost Value Functions -/

section ValueFunctions

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

/-- Infinite-horizon `β`-discounted value function `J_β(c, T, γ)(x)` under policy `γ` starting from
initial state `x`. -/
noncomputable def discountedValue (c : X × U → ℝ) (T : Kernel (X × U) X) [IsMarkovKernel T]
    (β : ℝ) (γ : AdmissiblePolicy X U) (x : X) : ℝ :=
  ∑' t : ℕ, β ^ t * ∫ ω, c (ω t) ∂(trajMeasure T γ x)

/-- Definitional unfolding of `discountedValue`. -/
theorem discountedValue_def (c : X × U → ℝ) (T : Kernel (X × U) X) [IsMarkovKernel T]
    (β : ℝ) (γ : AdmissiblePolicy X U) (x : X) :
    discountedValue c T β γ x = ∑' t : ℕ, β ^ t * ∫ ω, c (ω t) ∂(trajMeasure T γ x) := by
  rw [discountedValue]

/-- Optimal `β`-discounted value function `J_β^*(c, T)(x) = ⨅ γ, J_β(c, T, γ)(x)`. -/
noncomputable def optDiscountedValue (c : X × U → ℝ) (T : Kernel (X × U) X) [IsMarkovKernel T]
    (β : ℝ) (x : X) : ℝ :=
  ⨅ γ : AdmissiblePolicy X U, discountedValue c T β γ x

/-- Definitional unfolding of `optDiscountedValue`. -/
theorem optDiscountedValue_def (c : X × U → ℝ) (T : Kernel (X × U) X) [IsMarkovKernel T]
    (β : ℝ) (x : X) :
    optDiscountedValue c T β x = ⨅ γ : AdmissiblePolicy X U, discountedValue c T β γ x := by
  rw [optDiscountedValue]

/-- Long-run average value function `J_∞(c, T, γ)(x)` under policy `γ` starting from `x`. -/
noncomputable def averageValue (c : X × U → ℝ) (T : Kernel (X × U) X) [IsMarkovKernel T]
    (γ : AdmissiblePolicy X U) (x : X) : ℝ :=
  limsup (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, ∫ ω, c (ω t) ∂(trajMeasure T γ x)) atTop

/-- Definitional unfolding of `averageValue`. -/
theorem averageValue_def (c : X × U → ℝ) (T : Kernel (X × U) X) [IsMarkovKernel T]
    (γ : AdmissiblePolicy X U) (x : X) :
    averageValue c T γ x =
      limsup (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, ∫ ω, c (ω t) ∂(trajMeasure T γ x))
        atTop := by
  rw [averageValue]

/-- Optimal long-run average value function `J_∞^*(c, T)(x) = ⨅ γ, J_∞(c, T, γ)(x)`. -/
noncomputable def optAverageValue (c : X × U → ℝ) (T : Kernel (X × U) X) [IsMarkovKernel T]
    (x : X) : ℝ :=
  ⨅ γ : AdmissiblePolicy X U, averageValue c T γ x

/-- Definitional unfolding of `optAverageValue`. -/
theorem optAverageValue_def (c : X × U → ℝ) (T : Kernel (X × U) X) [IsMarkovKernel T]
    (x : X) :
    optAverageValue c T x = ⨅ γ : AdmissiblePolicy X U, averageValue c T γ x := by
  rw [optAverageValue]

private lemma abs_integral_eval_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ ω, |f ω| ≤ M) :
    |∫ ω, f ω ∂μ| ≤ M := by
  by_cases hi : Integrable f μ
  · calc |∫ ω, f ω ∂μ|
        ≤ ∫ ω, |f ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, M ∂μ := integral_mono hi.abs (integrable_const M) hf
      _ = M := by simp
  · rw [integral_undef hi, abs_zero]; exact hM

private lemma integral_eval_le_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ ω, f ω ≤ M) :
    ∫ ω, f ω ∂μ ≤ M := by
  by_cases hi : Integrable f μ
  · calc ∫ ω, f ω ∂μ
        ≤ ∫ _ω, M ∂μ := integral_mono hi (integrable_const M) hf
      _ = M := by simp
  · rw [integral_undef hi]; exact hM

/-- Summability of the discounted expected one-step costs for bounded `c` and `0 ≤ β < 1`. -/
theorem summable_discounted_step (c : X × U → ℝ) (T : Kernel (X × U) X) [IsMarkovKernel T]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (γ : AdmissiblePolicy X U) (x : X)
    {M : ℝ} (hM : ∀ p, |c p| ≤ M) :
    Summable fun t : ℕ ↦ β ^ t * ∫ ω, c (ω t) ∂(trajMeasure T γ x) := by
  obtain ⟨u₀⟩ := Measure.nonempty_of_neZero (γ.policy0 x)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (c (x, u₀))) (hM (x, u₀))
  refine Summable.of_norm_bounded (g := fun t : ℕ ↦ β ^ t * M)
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_right M) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t)]
  exact mul_le_mul_of_nonneg_left (abs_integral_eval_le hM0 fun ω ↦ hM (ω t)) (pow_nonneg hβ0 t)

/-- Interchange of expectation and infinite discounted sum:
`J_β(c, T, γ)(x) = E^{T, γ}[∑' t, β^t * c(X_t, U_t) | X_0 = x]`. -/
theorem discountedValue_eq_integral_tsum (c : X × U → ℝ) (T : Kernel (X × U) X) [IsMarkovKernel T]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (γ : AdmissiblePolicy X U) (x : X)
    (hc : Measurable c) (hbdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) :
    discountedValue c T β γ x =
      ∫ ω, (∑' t : ℕ, β ^ t * c (ω t)) ∂(trajMeasure T γ x) := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨u₀⟩ := Measure.nonempty_of_neZero (γ.policy0 x)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (c (x, u₀))) (hM (x, u₀))
  have hm : ∀ t : ℕ, AEStronglyMeasurable (fun ω : ℕ → X × U ↦ β ^ t * c (ω t))
      (trajMeasure T γ x) := fun t ↦
    (measurable_const.mul (hc.comp (measurable_pi_apply t))).aestronglyMeasurable
  have htsum : ∑' t : ℕ, ∫⁻ ω, ‖β ^ t * c (ω t)‖ₑ ∂(trajMeasure T γ x) ≠ ∞ := by
    have hle : ∀ t : ℕ, ∫⁻ ω, ‖β ^ t * c (ω t)‖ₑ ∂(trajMeasure T γ x) ≤
        ENNReal.ofReal (β ^ t * M) := fun t ↦ by
      calc ∫⁻ ω, ‖β ^ t * c (ω t)‖ₑ ∂(trajMeasure T γ x)
          ≤ ∫⁻ _ω, ENNReal.ofReal (β ^ t * M) ∂(trajMeasure T γ x) := by
            refine lintegral_mono fun ω ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t)]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left (hM (ω t)) (pow_nonneg hβ0 t))
        _ = ENNReal.ofReal (β ^ t * M) := by simp
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun t ↦ mul_nonneg (pow_nonneg hβ0 t) hM0)
      ((summable_geometric_of_lt_one hβ0 hβ1).mul_right M)]
    exact ENNReal.ofReal_ne_top
  rw [integral_tsum hm htsum, discountedValue_def]
  congr 1; funext t
  exact (integral_const_mul (β ^ t) (fun ω : ℕ → X × U ↦ c (ω t))).symm

/-- Series expansion of the discounted value function under a deterministic stationary policy. -/
theorem discountedValue_stationary_eq_tsum (c : X × U → ℝ) (T : Kernel (X × U) X)
    [IsMarkovKernel T] (β : ℝ) {g : X → U} (hg : Measurable g) (x : X)
    (hc : Measurable c) (hbdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) :
    discountedValue c T β (stationaryPolicy g hg) x =
      ∑' t : ℕ, β ^ t * (policyStepOp T g)^[t] (fun y ↦ c (y, g y)) x := by
  rw [discountedValue_def]; congr 1; funext t
  rw [integral_trajMeasure_stationary_eq_iterate T hg x t hc hbdd]

/-- Discounted-cost Bellman consistency equation for a deterministic stationary policy `g`. -/
theorem discountedValue_stationary_bellman (c : X × U → ℝ) (T : Kernel (X × U) X)
    [IsMarkovKernel T] {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {g : X → U} (hg : Measurable g)
    (x : X) (hc : Measurable c) (hbdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) :
    discountedValue c T β (stationaryPolicy g hg) x =
      c (x, g x) + β * ∫ y, discountedValue c T β (stationaryPolicy g hg) y ∂(T (x, g x)) := by
  obtain ⟨M, hM⟩ := hbdd
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (c (x, g x))) (hM (x, g x))
  have hcg : Measurable fun y : X ↦ c (y, g y) := hc.comp (measurable_id.prodMk hg)
  have hcg_bdd : ∀ y, |c (y, g y)| ≤ M := fun y ↦ hM (y, g y)
  have hsum : ∀ y : X, Summable fun t : ℕ ↦
      β ^ t * (policyStepOp T g)^[t] (fun z ↦ c (z, g z)) y := fun y ↦ by
    refine Summable.of_norm_bounded (g := fun t ↦ β ^ t * M)
      ((summable_geometric_of_lt_one hβ0 hβ1).mul_right M) fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t)]
    exact mul_le_mul_of_nonneg_left
      (abs_iterate_policyStepOp_le T g hM0 hcg_bdd t y) (pow_nonneg hβ0 t)
  have hinter : ∫ y, (∑' t : ℕ, β ^ t * (policyStepOp T g)^[t] (fun z ↦ c (z, g z)) y)
      ∂(T (x, g x)) =
      ∑' t : ℕ, β ^ t * policyStepOp T g ((policyStepOp T g)^[t] (fun z ↦ c (z, g z))) x := by
    have hm : ∀ t : ℕ, AEStronglyMeasurable
        (fun y : X ↦ β ^ t * (policyStepOp T g)^[t] (fun z ↦ c (z, g z)) y) (T (x, g x)) :=
      fun t ↦
        (measurable_const.mul (measurable_iterate_policyStepOp T hg hcg t)).aestronglyMeasurable
    have htsum : ∑' t : ℕ,
        ∫⁻ y, ‖β ^ t * (policyStepOp T g)^[t] (fun z ↦ c (z, g z)) y‖ₑ ∂(T (x, g x)) ≠ ∞ := by
      have hle : ∀ t : ℕ,
          ∫⁻ y, ‖β ^ t * (policyStepOp T g)^[t] (fun z ↦ c (z, g z)) y‖ₑ ∂(T (x, g x)) ≤
            ENNReal.ofReal (β ^ t * M) := fun t ↦ by
        calc ∫⁻ y, ‖β ^ t * (policyStepOp T g)^[t] (fun z ↦ c (z, g z)) y‖ₑ ∂(T (x, g x))
            ≤ ∫⁻ _y, ENNReal.ofReal (β ^ t * M) ∂(T (x, g x)) := by
              refine lintegral_mono fun y ↦ ?_
              rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t)]
              exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
                (abs_iterate_policyStepOp_le T g hM0 hcg_bdd t y) (pow_nonneg hβ0 t))
          _ = ENNReal.ofReal (β ^ t * M) := by simp
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun t ↦ mul_nonneg (pow_nonneg hβ0 t) hM0)
        ((summable_geometric_of_lt_one hβ0 hβ1).mul_right M)]
      exact ENNReal.ofReal_ne_top
    rw [integral_tsum hm htsum]
    congr 1; funext t
    rw [integral_const_mul, policyStepOp_apply]
  have hfun : (fun y ↦ discountedValue c T β (stationaryPolicy g hg) y) =
      fun y ↦ ∑' t : ℕ, β ^ t * (policyStepOp T g)^[t] (fun z ↦ c (z, g z)) y :=
    funext fun y ↦ discountedValue_stationary_eq_tsum c T β hg y hc ⟨M, hM⟩
  rw [discountedValue_stationary_eq_tsum c T β hg x hc ⟨M, hM⟩, hfun, hinter,
    (hsum x).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, Function.iterate_zero_apply]
  rw [← tsum_mul_left]
  congr 1; congr 1; funext t
  rw [pow_succ', Function.iterate_succ_apply', mul_assoc]

/-- Nonnegativity of `discountedValue` when `c ≥ 0` and `β ≥ 0`. -/
theorem discountedValue_nonneg {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel T]
    {β : ℝ} (hβ0 : 0 ≤ β) (γ : AdmissiblePolicy X U) (x : X) (hc : ∀ p, 0 ≤ c p) :
    0 ≤ discountedValue c T β γ x := by
  rw [discountedValue_def]
  exact tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg hβ0 t) (integral_nonneg fun ω ↦ hc (ω t))

/-- Upper bound `J_β(c, T, γ)(x) ≤ M / (1 - β)` when `0 ≤ c ≤ M` and `0 ≤ β < 1`. -/
theorem discountedValue_le {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel T]
    {β M : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (γ : AdmissiblePolicy X U) (x : X)
    (hc0 : ∀ p, 0 ≤ c p) (hcM : ∀ p, c p ≤ M) :
    discountedValue c T β γ x ≤ M / (1 - β) := by
  obtain ⟨u₀⟩ := Measure.nonempty_of_neZero (γ.policy0 x)
  have hM0 : 0 ≤ M := le_trans (hc0 (x, u₀)) (hcM (x, u₀))
  have hsum : Summable fun t : ℕ ↦ β ^ t * ∫ ω, c (ω t) ∂(trajMeasure T γ x) :=
    summable_discounted_step c T hβ0 hβ1 γ x fun p ↦ by
      rw [abs_of_nonneg (hc0 p)]
      exact hcM p
  rw [discountedValue_def]
  calc ∑' t : ℕ, β ^ t * ∫ ω, c (ω t) ∂(trajMeasure T γ x)
      ≤ ∑' t : ℕ, β ^ t * M :=
        hsum.tsum_le_tsum (fun t ↦ mul_le_mul_of_nonneg_left
          (integral_eval_le_const hM0 fun ω ↦ hcM (ω t)) (pow_nonneg hβ0 t))
          ((summable_geometric_of_lt_one hβ0 hβ1).mul_right M)
    _ = (∑' t : ℕ, β ^ t) * M := tsum_mul_right
    _ = M / (1 - β) := by
        rw [tsum_geometric_of_lt_one hβ0 hβ1, inv_mul_eq_div]

/-- Absolute bound `|J_β(c, T, γ)(x)| ≤ M / (1 - β)` when `|c| ≤ M` and `0 ≤ β < 1`. -/
theorem abs_discountedValue_le {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel T]
    {β M : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (γ : AdmissiblePolicy X U) (x : X)
    (hcM : ∀ p, |c p| ≤ M) :
    |discountedValue c T β γ x| ≤ M / (1 - β) := by
  obtain ⟨u₀⟩ := Measure.nonempty_of_neZero (γ.policy0 x)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (c (x, u₀))) (hcM (x, u₀))
  have hnorm : Summable fun t : ℕ ↦ ‖β ^ t * ∫ ω, c (ω t) ∂(trajMeasure T γ x)‖ :=
    (summable_discounted_step c T hβ0 hβ1 γ x hcM).norm
  rw [discountedValue_def, ← Real.norm_eq_abs]
  calc ‖∑' t : ℕ, β ^ t * ∫ ω, c (ω t) ∂(trajMeasure T γ x)‖
      ≤ ∑' t : ℕ, ‖β ^ t * ∫ ω, c (ω t) ∂(trajMeasure T γ x)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' t : ℕ, β ^ t * M :=
        hnorm.tsum_le_tsum (fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t)]
          exact mul_le_mul_of_nonneg_left
            (abs_integral_eval_le hM0 fun ω ↦ hcM (ω t)) (pow_nonneg hβ0 t))
          ((summable_geometric_of_lt_one hβ0 hβ1).mul_right M)
    _ = (∑' t : ℕ, β ^ t) * M := tsum_mul_right
    _ = M / (1 - β) := by
        rw [tsum_geometric_of_lt_one hβ0 hβ1, inv_mul_eq_div]

/-- `optDiscountedValue` is bounded above by the value of any admissible policy when `c ≥ 0`. -/
theorem optDiscountedValue_le {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel T]
    {β : ℝ} (hβ0 : 0 ≤ β) (γ : AdmissiblePolicy X U) (x : X) (hc0 : ∀ p, 0 ≤ c p) :
    optDiscountedValue c T β x ≤ discountedValue c T β γ x := by
  rw [optDiscountedValue_def]
  exact ciInf_le ⟨0, forall_mem_range.2 fun γ' ↦ discountedValue_nonneg T hβ0 γ' x hc0⟩ γ

/-- Nonnegativity of `optDiscountedValue` when `c ≥ 0` and `β ≥ 0`. -/
theorem optDiscountedValue_nonneg {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel T]
    {β : ℝ} (hβ0 : 0 ≤ β) (x : X) (hc0 : ∀ p, 0 ≤ c p) :
    0 ≤ optDiscountedValue c T β x := by
  rw [optDiscountedValue_def]
  exact Real.iInf_nonneg fun γ ↦ discountedValue_nonneg T hβ0 γ x hc0

/-- Upper bound `J_β^*(c, T)(x) ≤ M / (1 - β)` when `0 ≤ c ≤ M` and `0 ≤ β < 1`. -/
theorem optDiscountedValue_le_div [Nonempty U] {c : X × U → ℝ} (T : Kernel (X × U) X)
    [IsMarkovKernel T] {β M : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x : X)
    (hc0 : ∀ p, 0 ≤ c p) (hcM : ∀ p, c p ≤ M) :
    optDiscountedValue c T β x ≤ M / (1 - β) := by
  obtain ⟨γ⟩ := (inferInstance : Nonempty (AdmissiblePolicy X U))
  exact (optDiscountedValue_le T hβ0 γ x hc0).trans (discountedValue_le T hβ0 hβ1 γ x hc0 hcM)

/-- Identification of `averageValue` with the `limsup` of expected time-averaged partial sums. -/
theorem averageValue_eq_limsup_integral_sum (c : X × U → ℝ) (T : Kernel (X × U) X)
    [IsMarkovKernel T] (γ : AdmissiblePolicy X U) (x : X)
    (hc : Measurable c) (hbdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) :
    averageValue c T γ x =
      limsup (fun N : ℕ ↦ (N : ℝ)⁻¹ *
        ∫ ω, (∑ t ∈ Finset.range N, c (ω t)) ∂(trajMeasure T γ x)) atTop := by
  rw [averageValue_def]
  congr 1
  funext N
  congr 1
  exact (integral_finsetSum (Finset.range N) fun t _ ↦
    integrable_of_bounded_measurable (hc.comp (measurable_pi_apply t))
      (let ⟨M, hM⟩ := hbdd; ⟨M, fun ω ↦ hM (ω t)⟩)).symm

private lemma avgTerm_bounds {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel T]
    (γ : AdmissiblePolicy X U) (x : X) {M : ℝ} (hM : ∀ p, |c p| ≤ M) (N : ℕ) :
    -M ≤ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, ∫ ω, c (ω t) ∂(trajMeasure T γ x) ∧
      (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, ∫ ω, c (ω t) ∂(trajMeasure T γ x) ≤ M := by
  obtain ⟨u₀⟩ := Measure.nonempty_of_neZero (γ.policy0 x)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (c (x, u₀))) (hM (x, u₀))
  rcases eq_or_ne N 0 with rfl | hN
  · simp only [Nat.cast_zero, inv_zero, zero_mul]
    exact ⟨neg_nonpos.2 hM0, hM0⟩
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
    have habs : |(N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, ∫ ω, c (ω t) ∂(trajMeasure T γ x)| ≤ M := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hNpos.le)]
      calc (N : ℝ)⁻¹ * |∑ t ∈ Finset.range N, ∫ ω, c (ω t) ∂(trajMeasure T γ x)|
          ≤ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, |∫ ω, c (ω t) ∂(trajMeasure T γ x)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.2 hNpos.le)
        _ ≤ (N : ℝ)⁻¹ * ∑ _t ∈ Finset.range N, M :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun t _ ↦ abs_integral_eval_le hM0 fun ω ↦ hM (ω t))
              (inv_nonneg.2 hNpos.le)
        _ = M := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hNpos.ne']
    exact abs_le.1 habs

/-- Nonnegativity of `averageValue` when `0 ≤ c ≤ M`. -/
theorem averageValue_nonneg {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel T]
    (γ : AdmissiblePolicy X U) (x : X) (hc0 : ∀ p, 0 ≤ c p) (hbdd : ∃ M : ℝ, ∀ p, c p ≤ M) :
    0 ≤ averageValue c T γ x := by
  obtain ⟨M, hcM⟩ := hbdd
  have habs : ∀ p, |c p| ≤ M := fun p ↦ by rw [abs_of_nonneg (hc0 p)]; exact hcM p
  rw [averageValue_def]
  refine le_limsup_of_le
    ⟨M, eventually_map.2 (Eventually.of_forall fun N ↦ (avgTerm_bounds T γ x habs N).2)⟩
    fun b hb ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb
  have hge0 : 0 ≤ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, ∫ ω, c (ω t) ∂(trajMeasure T γ x) :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun t _ ↦ integral_nonneg fun ω ↦ hc0 (ω t))
  exact hge0.trans (hN N le_rfl)

/-- Upper bound `J_∞(c, T, γ)(x) ≤ M` when `0 ≤ c ≤ M`. -/
theorem averageValue_le {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel T]
    (γ : AdmissiblePolicy X U) (x : X) (hc0 : ∀ p, 0 ≤ c p) {M : ℝ} (hcM : ∀ p, c p ≤ M) :
    averageValue c T γ x ≤ M := by
  have habs : ∀ p, |c p| ≤ M := fun p ↦ by rw [abs_of_nonneg (hc0 p)]; exact hcM p
  rw [averageValue_def]
  exact limsup_le_of_le
    (isCoboundedUnder_le_of_le atTop fun N ↦ (avgTerm_bounds T γ x habs N).1)
    (Eventually.of_forall fun N ↦ (avgTerm_bounds T γ x habs N).2)

/-- Absolute bound `|J_∞(c, T, γ)(x)| ≤ M` when `|c| ≤ M`. -/
theorem abs_averageValue_le {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel T]
    (γ : AdmissiblePolicy X U) (x : X) {M : ℝ} (hcM : ∀ p, |c p| ≤ M) :
    |averageValue c T γ x| ≤ M := by
  rw [averageValue_def, abs_le]
  refine ⟨?_, ?_⟩
  · refine le_limsup_of_le
      ⟨M, eventually_map.2 (Eventually.of_forall fun N ↦ (avgTerm_bounds T γ x hcM N).2)⟩
      fun b hb ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 hb
    exact (avgTerm_bounds T γ x hcM N).1.trans (hN N le_rfl)
  · exact limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop fun N ↦ (avgTerm_bounds T γ x hcM N).1)
      (Eventually.of_forall fun N ↦ (avgTerm_bounds T γ x hcM N).2)

/-- `optAverageValue` is bounded above by the average value of any admissible policy when
`0 ≤ c ≤ M`. -/
theorem optAverageValue_le {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel T]
    (γ : AdmissiblePolicy X U) (x : X) (hc0 : ∀ p, 0 ≤ c p) (hbdd : ∃ M : ℝ, ∀ p, c p ≤ M) :
    optAverageValue c T x ≤ averageValue c T γ x := by
  rw [optAverageValue_def]
  exact ciInf_le ⟨0, forall_mem_range.2 fun γ' ↦ averageValue_nonneg T γ' x hc0 hbdd⟩ γ

/-- Nonnegativity of `optAverageValue` when `0 ≤ c ≤ M`. -/
theorem optAverageValue_nonneg {c : X × U → ℝ} (T : Kernel (X × U) X) [IsMarkovKernel T]
    (x : X) (hc0 : ∀ p, 0 ≤ c p) (hbdd : ∃ M : ℝ, ∀ p, c p ≤ M) :
    0 ≤ optAverageValue c T x := by
  rw [optAverageValue_def]
  exact Real.iInf_nonneg fun γ ↦ averageValue_nonneg T γ x hc0 hbdd

/-- Upper bound `J_∞^*(c, T)(x) ≤ M` when `0 ≤ c ≤ M`. -/
theorem optAverageValue_le_bound [Nonempty U] {c : X × U → ℝ} (T : Kernel (X × U) X)
    [IsMarkovKernel T] (x : X) (hc0 : ∀ p, 0 ≤ c p) {M : ℝ} (hcM : ∀ p, c p ≤ M) :
    optAverageValue c T x ≤ M := by
  obtain ⟨γ⟩ := (inferInstance : Nonempty (AdmissiblePolicy X U))
  exact (optAverageValue_le T γ x hc0 ⟨M, hcM⟩).trans (averageValue_le T γ x hc0 hcM)

end ValueFunctions

/-! ### 3. Supremum Norm, Kernel Discrepancies, and Lipschitz Comparison -/

section Discrepancies

/-- Supremum norm `‖f‖_∞ = sSup (Set.range fun a ↦ |f a|)` of a real-valued function. -/
noncomputable def supNorm {α : Type*} (f : α → ℝ) : ℝ :=
  sSup (Set.range fun a ↦ |f a|)

/-- Definitional unfolding of `supNorm`. -/
theorem supNorm_def {α : Type*} (f : α → ℝ) :
    supNorm f = sSup (Set.range fun a ↦ |f a|) := by
  rw [supNorm]

/-- `supNorm f` is always nonnegative. -/
theorem supNorm_nonneg {α : Type*} (f : α → ℝ) : 0 ≤ supNorm f :=
  Real.sSup_nonneg fun _ ⟨_, hr⟩ ↦ hr ▸ abs_nonneg _

/-- Pointwise absolute value is bounded by `supNorm` when the range of `|f|` is bounded above. -/
theorem abs_le_supNorm {α : Type*} {f : α → ℝ} (hf : BddAbove (Set.range fun a ↦ |f a|)) (a : α) :
    |f a| ≤ supNorm f :=
  le_csSup hf ⟨a, rfl⟩

/-- Pointwise absolute value is bounded by `supNorm` given a uniform bound. -/
theorem abs_le_supNorm_of_bdd {α : Type*} {f : α → ℝ} (hM : ∃ M : ℝ, ∀ a, |f a| ≤ M) (a : α) :
    |f a| ≤ supNorm f :=
  abs_le_supNorm (let ⟨M, hM⟩ := hM; ⟨M, forall_mem_range.2 hM⟩) a

/-- If `|f a| ≤ B` for all `a` and `0 ≤ B`, then `supNorm f ≤ B`. -/
theorem supNorm_le {α : Type*} {f : α → ℝ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ a, |f a| ≤ B) :
    supNorm f ≤ B :=
  Real.sSup_le (forall_mem_range.2 hf) hB

/-- Equivalence characterizing `supNorm f ≤ B` for a bounded function on a nonempty domain. -/
theorem supNorm_le_iff {α : Type*} [Nonempty α] {f : α → ℝ}
    (hf : BddAbove (Set.range fun a ↦ |f a|)) {B : ℝ} :
    supNorm f ≤ B ↔ ∀ a, |f a| ≤ B :=
  ⟨fun h a ↦ (abs_le_supNorm hf a).trans h, fun h ↦
    csSup_le (Set.range_nonempty _) (forall_mem_range.2 h)⟩

/-- Symmetry of `supNorm (f - g)`. -/
theorem supNorm_sub_comm {α : Type*} (f g : α → ℝ) :
    supNorm (fun a ↦ f a - g a) = supNorm (fun a ↦ g a - f a) := by
  simp only [supNorm_def, abs_sub_comm]

/-- Triangle inequality for `supNorm` on differences of bounded functions. -/
theorem supNorm_sub_le_add {α : Type*} {f g h : α → ℝ}
    (hfg : BddAbove (Set.range fun a ↦ |f a - g a|))
    (hgh : BddAbove (Set.range fun a ↦ |g a - h a|)) :
    supNorm (fun a ↦ f a - h a) ≤
      supNorm (fun a ↦ f a - g a) + supNorm (fun a ↦ g a - h a) :=
  supNorm_le (add_nonneg (supNorm_nonneg _) (supNorm_nonneg _)) fun a ↦
    (abs_sub_le (f a) (g a) (h a)).trans (add_le_add (abs_le_supNorm hfg a) (abs_le_supNorm hgh a))

/-- The supremum norm of the identically zero function is `0`. -/
@[simp]
theorem supNorm_zero {α : Type*} : supNorm (fun _ : α ↦ (0 : ℝ)) = 0 := by
  refine le_antisymm (supNorm_le le_rfl fun _ ↦ by simp) (supNorm_nonneg _)

/-- Positive homogeneity of `supNorm`. -/
theorem supNorm_const_mul {α : Type*} (c : ℝ) (f : α → ℝ) :
    supNorm (fun a ↦ c * f a) = |c| * supNorm f := by
  rw [supNorm_def, supNorm_def, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg (abs_nonneg c)]
  congr 1
  ext r
  simp only [Set.mem_range, Set.mem_smul_set, smul_eq_mul, abs_mul]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨|f a|, ⟨a, rfl⟩, ha⟩, fun ⟨_, ⟨a, rfl⟩, ha⟩ ↦ ⟨a, ha⟩⟩

/-- Agreement of `supNorm` with the Banach-space norm on `BoundedContinuousFunction`. -/
theorem supNorm_coe_eq_norm {α : Type*} [TopologicalSpace α] (f : α →ᵇ ℝ) :
    supNorm f = ‖f‖ := by
  refine le_antisymm (supNorm_le (norm_nonneg f) fun a ↦ ?_) ?_
  · simpa [Real.norm_eq_abs] using f.norm_coe_le_norm a
  · rw [BoundedContinuousFunction.norm_le (supNorm_nonneg f)]
    intro a
    simpa [Real.norm_eq_abs] using abs_le_supNorm_of_bdd
      ⟨‖f‖, fun b ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm b⟩ a

section KernelDiscrepancy

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

/-- Uniform kernel test-function discrepancy
`d_f(T, S) = sup_{x, u} |∫ f(y) T(dy | x, u) - ∫ f(y) S(dy | x, u)|`. -/
noncomputable def kernelFunDist (f : X → ℝ) (T S : Kernel (X × U) X) : ℝ :=
  sSup (Set.range fun p : X × U ↦ |∫ y, f y ∂(T p) - ∫ y, f y ∂(S p)|)

/-- Definitional unfolding of `kernelFunDist`. -/
theorem kernelFunDist_def (f : X → ℝ) (T S : Kernel (X × U) X) :
    kernelFunDist f T S =
      sSup (Set.range fun p : X × U ↦ |∫ y, f y ∂(T p) - ∫ y, f y ∂(S p)|) := by
  rw [kernelFunDist]

/-- `kernelFunDist` equals `supNorm` of the difference of kernel expectations. -/
theorem kernelFunDist_eq_supNorm (f : X → ℝ) (T S : Kernel (X × U) X) :
    kernelFunDist f T S = supNorm (fun p : X × U ↦ ∫ y, f y ∂(T p) - ∫ y, f y ∂(S p)) := by
  rw [kernelFunDist_def, supNorm_def]

/-- `kernelFunDist` is always nonnegative. -/
theorem kernelFunDist_nonneg (f : X → ℝ) (T S : Kernel (X × U) X) :
    0 ≤ kernelFunDist f T S :=
  supNorm_nonneg _

/-- Pointwise bound on kernel integral differences by `kernelFunDist` under `BddAbove`. -/
theorem abs_integral_sub_le_kernelFunDist {f : X → ℝ} {T S : Kernel (X × U) X}
    (hbdd : BddAbove (Set.range fun p : X × U ↦ |∫ y, f y ∂(T p) - ∫ y, f y ∂(S p)|))
    (p : X × U) :
    |∫ y, f y ∂(T p) - ∫ y, f y ∂(S p)| ≤ kernelFunDist f T S :=
  abs_le_supNorm hbdd p

/-- Pointwise bound on kernel integral differences by `kernelFunDist` for a uniformly bounded `f`.
-/
theorem abs_integral_sub_le_kernelFunDist_of_bdd {f : X → ℝ} {T S : Kernel (X × U) X}
    [IsMarkovKernel T] [IsMarkovKernel S] (hf : ∃ M : ℝ, ∀ y, |f y| ≤ M) (p : X × U) :
    |∫ y, f y ∂(T p) - ∫ y, f y ∂(S p)| ≤ kernelFunDist f T S := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨y₀⟩ := Measure.nonempty_of_neZero (T p)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (f y₀)) (hM y₀)
  refine abs_integral_sub_le_kernelFunDist ⟨2 * M, forall_mem_range.2 fun q ↦ ?_⟩ p
  have h1 := abs_integral_eval_le (μ := T q) hM0 hM
  have h2 := abs_integral_eval_le (μ := S q) hM0 hM
  calc |∫ y, f y ∂(T q) - ∫ y, f y ∂(S q)|
      ≤ |∫ y, f y ∂(T q)| + |∫ y, f y ∂(S q)| := abs_sub _ _
    _ ≤ M + M := add_le_add h1 h2
    _ = 2 * M := (two_mul M).symm

/-- Upper bound criterion for `kernelFunDist`. -/
theorem kernelFunDist_le {f : X → ℝ} {T S : Kernel (X × U) X} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ p, |∫ y, f y ∂(T p) - ∫ y, f y ∂(S p)| ≤ B) :
    kernelFunDist f T S ≤ B :=
  supNorm_le hB h

/-- Equivalence characterizing `kernelFunDist f T S ≤ B` under `BddAbove` and nonemptiness. -/
theorem kernelFunDist_le_iff [Nonempty X] [Nonempty U] {f : X → ℝ} {T S : Kernel (X × U) X}
    (hbdd : BddAbove (Set.range fun p : X × U ↦ |∫ y, f y ∂(T p) - ∫ y, f y ∂(S p)|)) {B : ℝ} :
    kernelFunDist f T S ≤ B ↔ ∀ p, |∫ y, f y ∂(T p) - ∫ y, f y ∂(S p)| ≤ B :=
  supNorm_le_iff hbdd

/-- Symmetry of `kernelFunDist`. -/
theorem kernelFunDist_symm (f : X → ℝ) (T S : Kernel (X × U) X) :
    kernelFunDist f T S = kernelFunDist f S T :=
  supNorm_sub_comm _ _

/-- The uniform test-function discrepancy between a kernel and itself is `0`. -/
@[simp]
theorem kernelFunDist_self (f : X → ℝ) (T : Kernel (X × U) X) :
    kernelFunDist f T T = 0 := by
  simp only [kernelFunDist_eq_supNorm, sub_self, supNorm_zero]

/-- Triangle inequality for `kernelFunDist`. -/
theorem kernelFunDist_triangle {f : X → ℝ} {T R S : Kernel (X × U) X}
    (hTR : BddAbove (Set.range fun p : X × U ↦ |∫ y, f y ∂(T p) - ∫ y, f y ∂(R p)|))
    (hRS : BddAbove (Set.range fun p : X × U ↦ |∫ y, f y ∂(R p) - ∫ y, f y ∂(S p)|)) :
    kernelFunDist f T S ≤ kernelFunDist f T R + kernelFunDist f R S :=
  supNorm_sub_le_add hTR hRS

/-- Invariance of `kernelFunDist` under adding a constant to `f` for Markov kernels. -/
theorem kernelFunDist_add_const {f : X → ℝ} {T S : Kernel (X × U) X}
    [IsMarkovKernel T] [IsMarkovKernel S]
    (hfT : ∀ p, Integrable f (T p)) (hfS : ∀ p, Integrable f (S p)) (a : ℝ) :
    kernelFunDist (fun y ↦ f y + a) T S = kernelFunDist f T S := by
  simp only [kernelFunDist_def]
  congr 1
  ext r
  simp only [Set.mem_range]
  refine exists_congr fun p ↦ ?_
  rw [integral_add (hfT p) (integrable_const a), integral_add (hfS p) (integrable_const a)]
  simp only [integral_const, probReal_univ, one_smul, add_sub_add_right_eq_sub]

/-- Invariance of `kernelFunDist` under subtracting a constant from `f` for Markov kernels. -/
theorem kernelFunDist_sub_const {f : X → ℝ} {T S : Kernel (X × U) X}
    [IsMarkovKernel T] [IsMarkovKernel S]
    (hfT : ∀ p, Integrable f (T p)) (hfS : ∀ p, Integrable f (S p)) (a : ℝ) :
    kernelFunDist (fun y ↦ f y - a) T S = kernelFunDist f T S := by
  simpa only [sub_eq_add_neg] using kernelFunDist_add_const hfT hfS (-a)

/-- Scaling homogeneity of `kernelFunDist`. -/
theorem kernelFunDist_const_mul (a : ℝ) (f : X → ℝ) (T S : Kernel (X × U) X) :
    kernelFunDist (fun y ↦ a * f y) T S = |a| * kernelFunDist f T S := by
  have hfun : (fun p : X × U ↦ ∫ y, a * f y ∂(T p) - ∫ y, a * f y ∂(S p)) =
      fun p : X × U ↦ a * (∫ y, f y ∂(T p) - ∫ y, f y ∂(S p)) := by
    funext p
    rw [integral_const_mul, integral_const_mul, ← mul_sub]
  rw [kernelFunDist_eq_supNorm, hfun, supNorm_const_mul, ← kernelFunDist_eq_supNorm]

end KernelDiscrepancy

section WassersteinDiscrepancy

variable {X U : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [MeasurableSpace U]

/-- Uniform Wasserstein-1 discrepancy between two controlled transition kernels:
`d_{W_1}(T, S) = ⨆ p : X × U, W_1(T p, S p)` in `ℝ≥0∞`. -/
noncomputable def kernelWassersteinEDist (T S : Kernel (X × U) X) : ℝ≥0∞ :=
  ⨆ p : X × U, TauCeti.wassersteinEDist 1 (T p) (S p)

/-- Definitional unfolding of `kernelWassersteinEDist`. -/
theorem kernelWassersteinEDist_def (T S : Kernel (X × U) X) :
    kernelWassersteinEDist T S = ⨆ p : X × U, TauCeti.wassersteinEDist 1 (T p) (S p) := by
  rw [kernelWassersteinEDist]

/-- Pointwise Wasserstein-1 distance is bounded by `kernelWassersteinEDist`. -/
theorem wassersteinEDist_le_kernelWassersteinEDist (T S : Kernel (X × U) X) (p : X × U) :
    TauCeti.wassersteinEDist 1 (T p) (S p) ≤ kernelWassersteinEDist T S :=
  le_iSup (fun q ↦ TauCeti.wassersteinEDist 1 (T q) (S q)) p

/-- Characterization of upper bounds on `kernelWassersteinEDist`. -/
theorem kernelWassersteinEDist_le_iff (T S : Kernel (X × U) X) (a : ℝ≥0∞) :
    kernelWassersteinEDist T S ≤ a ↔ ∀ p, TauCeti.wassersteinEDist 1 (T p) (S p) ≤ a :=
  iSup_le_iff

/-- Symmetry of `kernelWassersteinEDist` when `edist` is jointly measurable. -/
theorem kernelWassersteinEDist_symm (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (T S : Kernel (X × U) X) :
    kernelWassersteinEDist T S = kernelWassersteinEDist S T := by
  simp only [kernelWassersteinEDist_def, TauCeti.wassersteinEDist_comm hd]

/-- The uniform Wasserstein-1 discrepancy between a kernel and itself is `0`. -/
@[simp]
theorem kernelWassersteinEDist_self [MeasurableEq X] (T : Kernel (X × U) X) :
    kernelWassersteinEDist T T = 0 := by
  simp only [kernelWassersteinEDist_def, TauCeti.wassersteinEDist_self]
  exact iSup_bot

/-- Triangle inequality for `kernelWassersteinEDist` on a standard Borel space. -/
theorem kernelWassersteinEDist_triangle [StandardBorelSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (T R S : Kernel (X × U) X) [IsMarkovKernel R] :
    kernelWassersteinEDist T S ≤ kernelWassersteinEDist T R + kernelWassersteinEDist R S := by
  rw [kernelWassersteinEDist_le_iff]
  intro p
  exact (TauCeti.wassersteinEDist_triangle hd le_rfl (T p) (R p) (S p)).trans
    (add_le_add (wassersteinEDist_le_kernelWassersteinEDist T R p)
      (wassersteinEDist_le_kernelWassersteinEDist R S p))

/-- Pointwise Kantorovich–Rubinstein bound for an `L`-Lipschitz integrable function against two
probability measures. -/
theorem ofReal_abs_integral_sub_le_mul_wassersteinEDist {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {L : ℝ≥0} {f : X → ℝ}
    (hf : LipschitzWith L f) (hμ : Integrable f μ) (hν : Integrable f ν) :
    ENNReal.ofReal |∫ y, f y ∂μ - ∫ y, f y ∂ν| ≤ (L : ℝ≥0∞) * TauCeti.wassersteinEDist 1 μ ν := by
  rcases eq_or_ne L 0 with rfl | hL
  · obtain ⟨x₀⟩ := Measure.nonempty_of_neZero μ
    have hconst : ∀ y, f y = f x₀ := fun y ↦ by
      have h := hf.edist_le_mul y x₀
      simp only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero, edist_eq_zero] at h
      exact h
    simp only [hconst, integral_const, probReal_univ, one_smul, sub_self, abs_zero,
      ENNReal.ofReal_zero, zero_le]
  · have hLpos : (0 : ℝ) < L := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hL)
    let g : X → ℝ := fun y ↦ (L : ℝ)⁻¹ * f y
    have hg : LipschitzWith 1 g := by
      refine LipschitzWith.of_edist_le fun x y ↦ ?_
      calc edist (g x) (g y)
          = ENNReal.ofReal |(L : ℝ)⁻¹ * (f x - f y)| := by
            simp [g, edist_dist, Real.dist_eq, mul_sub]
        _ = ENNReal.ofReal (L : ℝ)⁻¹ * edist (f x) (f y) := by
            rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hLpos.le),
              ENNReal.ofReal_mul (inv_nonneg.2 hLpos.le), edist_dist, Real.dist_eq]
        _ ≤ ENNReal.ofReal (L : ℝ)⁻¹ * ((L : ℝ≥0∞) * edist x y) := by
            gcongr
            exact hf.edist_le_mul x y
        _ = edist x y := by
            rw [← mul_assoc, ← ENNReal.ofReal_coe_nnreal,
              ← ENNReal.ofReal_mul (inv_nonneg.2 hLpos.le), inv_mul_cancel₀ hLpos.ne',
              ENNReal.ofReal_one, one_mul]
    have hgμ : Integrable g μ := hμ.const_mul (L : ℝ)⁻¹
    have hgν : Integrable g ν := hν.const_mul (L : ℝ)⁻¹
    have hpos := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg hgμ hgν
    have hneg := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg.neg hgμ.neg hgν.neg
    simp only [Pi.neg_apply, integral_neg] at hneg
    have habs : ENNReal.ofReal |∫ y, g y ∂μ - ∫ y, g y ∂ν| ≤ TauCeti.wassersteinEDist 1 μ ν := by
      rcases le_total (∫ y, g y ∂μ) (∫ y, g y ∂ν) with h | h
      · rw [abs_of_nonpos (sub_nonpos.2 h)]
        convert hneg using 2
        ring
      · rw [abs_of_nonneg (sub_nonneg.2 h)]
        exact hpos
    have hscale : |∫ y, f y ∂μ - ∫ y, f y ∂ν| = (L : ℝ) * |∫ y, g y ∂μ - ∫ y, g y ∂ν| := by
      simp only [g, integral_const_mul, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.2 hLpos.le)]
      field_simp [hLpos.ne']
    rw [hscale, ENNReal.ofReal_mul hLpos.le, ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_right habs (L : ℝ≥0∞)

/-- **Lipschitz comparison between `d_f` and `d_{W_1}`** (in `ℝ≥0∞`): for an `L`-Lipschitz function
`f` integrable against `T p` and `S p`, `d_f(T, S) ≤ L * d_{W_1}(T, S)`. -/
theorem kernelFunDist_ofReal_le_mul_wassersteinEDist {L : ℝ≥0} {f : X → ℝ}
    (hf : LipschitzWith L f) {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    (hT : ∀ p, Integrable f (T p)) (hS : ∀ p, Integrable f (S p)) :
    ENNReal.ofReal (kernelFunDist f T S) ≤ (L : ℝ≥0∞) * kernelWassersteinEDist T S := by
  set C : ℝ≥0∞ := (L : ℝ≥0∞) * kernelWassersteinEDist T S
  by_cases hC : C = ∞
  · rw [hC]
    exact le_top
  · have hpt : ∀ p : X × U, |∫ y, f y ∂(T p) - ∫ y, f y ∂(S p)| ≤ C.toReal := fun p ↦ by
      rw [← ENNReal.ofReal_le_iff_le_toReal hC]
      exact (ofReal_abs_integral_sub_le_mul_wassersteinEDist hf (hT p) (hS p)).trans
        (mul_le_mul_right (wassersteinEDist_le_kernelWassersteinEDist T S p) (L : ℝ≥0∞))
    rw [ENNReal.ofReal_le_iff_le_toReal hC]
    exact kernelFunDist_le ENNReal.toReal_nonneg hpt

/-- Real-valued form of the Lipschitz comparison `d_f(T, S) ≤ L * d_{W_1}(T, S)` when
`kernelWassersteinEDist T S ≠ ∞`. -/
theorem kernelFunDist_le_mul_wassersteinEDist_toReal {L : ℝ≥0} {f : X → ℝ}
    (hf : LipschitzWith L f) {T S : Kernel (X × U) X} [IsMarkovKernel T] [IsMarkovKernel S]
    (hT : ∀ p, Integrable f (T p)) (hS : ∀ p, Integrable f (S p))
    (hfin : kernelWassersteinEDist T S ≠ ∞) :
    kernelFunDist f T S ≤ (L : ℝ) * (kernelWassersteinEDist T S).toReal := by
  have hne : (L : ℝ≥0∞) * kernelWassersteinEDist T S ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hfin
  have h := (ENNReal.ofReal_le_iff_le_toReal hne).1
    (kernelFunDist_ofReal_le_mul_wassersteinEDist hf hT hS)
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at h

end WassersteinDiscrepancy

section DualExchange

/-- Dual exchange-of-suprema characterization of `kernelWassersteinEDist` on a compact
pseudometric space: `d_{W_1}(T, S) = ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f), d_f(T, S)`. -/
theorem kernelWassersteinEDist_eq_iSup_kernelFunDist_of_compactSpace {X U : Type*}
    [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace U] (T S : Kernel (X × U) X) [IsMarkovKernel T] [IsMarkovKernel S] :
    kernelWassersteinEDist T S =
      ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f), ENNReal.ofReal (kernelFunDist f T S) := by
  refine le_antisymm ?_ ?_
  · rw [kernelWassersteinEDist_le_iff]
    intro p
    rw [TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
    refine iSup₂_le fun f hf ↦ ?_
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
    have hbdd : ∃ M' : ℝ, ∀ y, |f y| ≤ M' := ⟨M, fun y ↦ by
      simpa [Real.norm_eq_abs] using hM y (mem_univ y)⟩
    refine le_iSup₂_of_le f hf (ENNReal.ofReal_le_ofReal ?_)
    exact (le_abs_self _).trans (abs_integral_sub_le_kernelFunDist_of_bdd hbdd p)
  · refine iSup₂_le fun f hf ↦ ?_
    have hint : ∀ (μ : Measure X) [IsProbabilityMeasure μ], Integrable f μ := fun μ _ ↦
      hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    simpa only [ENNReal.coe_one, one_mul] using
      kernelFunDist_ofReal_le_mul_wassersteinEDist hf (fun p ↦ hint (T p)) (fun p ↦ hint (S p))

private lemma lipschitzWith_clamp {X : Type*} [PseudoMetricSpace X] {f : X → ℝ}
    (hf : LipschitzWith 1 f) (K : ℝ) :
    LipschitzWith 1 (fun y : X ↦ max (-K) (min K (f y))) :=
  ((hf.const_min K).const_max (-K))

/-- Dual exchange-of-suprema characterization of `kernelWassersteinEDist` on a second-countable
standard Borel pseudometric space for kernels with finite first moments. -/
theorem kernelWassersteinEDist_eq_iSup_kernelFunDist {X U : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] [StandardBorelSpace X] [MeasurableSpace U]
    (T S : Kernel (X × U) X) [IsMarkovKernel T] [IsMarkovKernel S]
    (hT : ∀ p, TauCeti.HasFiniteMoment 1 (T p)) (hS : ∀ p, TauCeti.HasFiniteMoment 1 (S p)) :
    kernelWassersteinEDist T S =
      ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f), ENNReal.ofReal (kernelFunDist f T S) := by
  refine le_antisymm ?_ ?_
  · rw [kernelWassersteinEDist_le_iff]
    intro p
    rw [TauCeti.wassersteinEDist_one_eq_iSup (hT p) (hS p)]
    refine iSup₂_le fun f hf ↦ ?_
    have hfT : Integrable f (T p) := (hT p).integrable_of_lipschitzWith hf
    have hfS : Integrable f (S p) := (hS p).integrable_of_lipschitzWith hf
    let F : ℕ → X → ℝ := fun n y ↦ max (-(n : ℝ)) (min (n : ℝ) (f y))
    have hFlip : ∀ n, LipschitzWith 1 (F n) := fun n ↦ lipschitzWith_clamp hf n
    have hFbound : ∀ n y, |F n y| ≤ (n : ℝ) := fun n y ↦ by
      rw [abs_le]
      refine ⟨le_max_left _ _, max_le (neg_le_self (Nat.cast_nonneg n)) (min_le_left _ _)⟩
    have hFdom : ∀ n y, ‖F n y‖ ≤ ‖f y‖ := fun n y ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      constructor
      · exact le_max_of_le_right (le_min (by linarith [abs_nonneg (f y)]) (neg_abs_le (f y)))
      · exact max_le (by linarith [abs_nonneg (f y)]) ((min_le_right _ _).trans (le_abs_self (f y)))
    have hFtend : ∀ y, Tendsto (fun n : ℕ ↦ F n y) atTop (𝓝 (f y)) := fun y ↦ by
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |f y|) fun n hn ↦ ?_
      have hle : |f y| ≤ (n : ℝ) := (Nat.le_ceil |f y|).trans (Nat.cast_le.2 hn)
      have h1 : min (n : ℝ) (f y) = f y := min_eq_right ((le_abs_self _).trans hle)
      have h2 : max (-(n : ℝ)) (f y) = f y := max_eq_right (by linarith [(abs_le.1 hle).1])
      simp only [F, h1, h2]
    have hTlim : Tendsto (fun n ↦ ∫ y, F n y ∂(T p)) atTop (𝓝 (∫ y, f y ∂(T p))) :=
      tendsto_integral_of_dominated_convergence (fun y ↦ ‖f y‖)
        (fun n ↦ (hFlip n).continuous.aestronglyMeasurable) hfT.norm
        (fun n ↦ ae_of_all _ (hFdom n)) (ae_of_all _ hFtend)
    have hSlim : Tendsto (fun n ↦ ∫ y, F n y ∂(S p)) atTop (𝓝 (∫ y, f y ∂(S p))) :=
      tendsto_integral_of_dominated_convergence (fun y ↦ ‖f y‖)
        (fun n ↦ (hFlip n).continuous.aestronglyMeasurable) hfS.norm
        (fun n ↦ ae_of_all _ (hFdom n)) (ae_of_all _ hFtend)
    have hlim : Tendsto (fun n ↦ ENNReal.ofReal (∫ y, F n y ∂(T p) - ∫ y, F n y ∂(S p)))
        atTop (𝓝 (ENNReal.ofReal (∫ y, f y ∂(T p) - ∫ y, f y ∂(S p)))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (hTlim.sub hSlim)
    refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    exact (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
      (abs_integral_sub_le_kernelFunDist_of_bdd ⟨(n : ℝ), hFbound n⟩ p))).trans
      (le_iSup₂ (f := fun (g : X → ℝ) (_ : LipschitzWith 1 g) ↦
        ENNReal.ofReal (kernelFunDist g T S)) (F n) (hFlip n))
  · refine iSup₂_le fun f hf ↦ ?_
    simpa only [ENNReal.coe_one, one_mul] using
      kernelFunDist_ofReal_le_mul_wassersteinEDist hf
        (fun p ↦ (hT p).integrable_of_lipschitzWith hf)
        (fun p ↦ (hS p).integrable_of_lipschitzWith hf)

end DualExchange

end Discrepancies

/-! ### 4. MDP Regularity, Wasserstein, Minorization, and Equicontinuity Assumptions -/

section Assumptions

/-- Bounded measurable MDP regularity (used for piecewise-constant discretized models). -/
structure BoundedMeasurableMDP {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (c : X × U → ℝ) (T : Kernel (X × U) X) : Prop where
  /-- `T` is a controlled Markov transition kernel. -/
  isMarkov : IsMarkovKernel T := by infer_instance
  /-- The one-stage cost function is nonnegative. -/
  cost_nonneg : ∀ p, 0 ≤ c p
  /-- The one-stage cost function is uniformly bounded. -/
  cost_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M
  /-- The one-stage cost function is measurable. -/
  cost_measurable : Measurable c

/-- Characterization of `BoundedMeasurableMDP`. -/
@[simp, grind =]
theorem boundedMeasurableMDP_iff {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (c : X × U → ℝ) (T : Kernel (X × U) X) :
    BoundedMeasurableMDP c T ↔
      IsMarkovKernel T ∧ (∀ p, 0 ≤ c p) ∧ (∃ M : ℝ, ∀ p, |c p| ≤ M) ∧ Measurable c :=
  ⟨fun h ↦ ⟨h.isMarkov, h.cost_nonneg, h.cost_bdd, h.cost_measurable⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Basic MDP regularity: nonnegative bounded continuous cost and weakly continuous controlled
transition kernel (ambient spaces are Polish `X` and compact `U` with Borel σ-algebras). -/
structure BasicRegularity {X U : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace U] [MeasurableSpace U]
    (c : X × U → ℝ) (T : Kernel (X × U) X) : Prop where
  /-- The one-stage cost function is nonnegative. -/
  cost_nonneg : ∀ p, 0 ≤ c p
  /-- The one-stage cost function is uniformly bounded. -/
  cost_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M
  /-- The one-stage cost function is jointly continuous on `X × U`. -/
  cost_continuous : Continuous c
  /-- The transition kernel is weakly continuous on `X × U`. -/
  kernel_weaklyContinuous : ∀ v : X →ᵇ ℝ, Continuous (fun p : X × U ↦ ∫ y, v y ∂(T p))

/-- Characterization of `BasicRegularity`. -/
@[simp, grind =]
theorem basicRegularity_iff {X U : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace U] [MeasurableSpace U]
    (c : X × U → ℝ) (T : Kernel (X × U) X) :
    BasicRegularity c T ↔
      (∀ p, 0 ≤ c p) ∧ (∃ M : ℝ, ∀ p, |c p| ≤ M) ∧ Continuous c ∧
        (∀ v : X →ᵇ ℝ, Continuous (fun p : X × U ↦ ∫ y, v y ∂(T p))) :=
  ⟨fun h ↦ ⟨h.cost_nonneg, h.cost_bdd, h.cost_continuous, h.kernel_weaklyContinuous⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Every MDP satisfying `BasicRegularity` with a Markov kernel and open-measurable product
σ-algebra is a `BoundedMeasurableMDP`. -/
theorem BasicRegularity.toBoundedMeasurableMDP {X U : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [TopologicalSpace U] [MeasurableSpace U] [OpensMeasurableSpace (X × U)]
    {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T] (h : BasicRegularity c T) :
    BoundedMeasurableMDP c T :=
  ⟨inferInstance, h.cost_nonneg, h.cost_bdd, h.cost_continuous.measurable⟩

/-- Wasserstein-regular discounted MDP: basic regularity together with `β ∈ (0, 1)`, statewise
`Lc`-Lipschitz cost, statewise `LT`-Wasserstein-1-Lipschitz kernel, and contraction condition
`β * LT < 1`. -/
structure WassersteinRegular {X U : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [TopologicalSpace U] [MeasurableSpace U]
    (c : X × U → ℝ) (T : Kernel (X × U) X) (β : ℝ) (Lc LT : ℝ≥0) : Prop extends
    BasicRegularity c T where
  /-- The discount factor is strictly positive. -/
  beta_pos : 0 < β
  /-- The discount factor is strictly less than `1`. -/
  beta_lt_one : β < 1
  /-- For each action `u`, `x ↦ c (x, u)` is `Lc`-Lipschitz. -/
  cost_lipschitz_x : ∀ u : U, LipschitzWith Lc (fun x ↦ c (x, u))
  /-- For each action `u`, `x ↦ T (x, u)` is `LT`-Lipschitz in Wasserstein-1 distance. -/
  kernel_lipschitz_x : ∀ u : U, ∀ x y : X,
    TauCeti.wassersteinEDist 1 (T (x, u)) (T (y, u)) ≤ (LT : ℝ≥0∞) * edist x y
  /-- Discounted Wasserstein contraction condition `β * LT < 1`. -/
  beta_mul_LT_lt_one : β * (LT : ℝ) < 1

/-- Characterization of `WassersteinRegular`. -/
@[simp, grind =]
theorem wassersteinRegular_iff {X U : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [TopologicalSpace U] [MeasurableSpace U]
    (c : X × U → ℝ) (T : Kernel (X × U) X) (β : ℝ) (Lc LT : ℝ≥0) :
    WassersteinRegular c T β Lc LT ↔
      BasicRegularity c T ∧ 0 < β ∧ β < 1 ∧
        (∀ u : U, LipschitzWith Lc (fun x ↦ c (x, u))) ∧
        (∀ u : U, ∀ x y : X,
          TauCeti.wassersteinEDist 1 (T (x, u)) (T (y, u)) ≤ (LT : ℝ≥0∞) * edist x y) ∧
        β * (LT : ℝ) < 1 :=
  ⟨fun h ↦ ⟨h.toBasicRegularity, h.beta_pos, h.beta_lt_one, h.cost_lipschitz_x,
      h.kernel_lipschitz_x, h.beta_mul_LT_lt_one⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Minorization condition for a controlled transition kernel `T` with minorant probability measure
`ρ` and positive constant `ε`: `ε * ρ(A) ≤ T(A | x, u)` for all measurable sets `A`. -/
structure Minorization {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (T : Kernel (X × U) X) (ρ : Measure X) (ε : ℝ) : Prop where
  /-- The minorizing measure `ρ` is a probability measure. -/
  rho_prob : IsProbabilityMeasure ρ
  /-- The minorization constant `ε` is strictly positive. -/
  eps_pos : 0 < ε
  /-- Uniform lower bound `ε * ρ(A) ≤ T(A | x, u)` on measurable sets. -/
  minorize : ∀ (x : X) (u : U) (A : Set X), MeasurableSet A →
    ENNReal.ofReal ε * ρ A ≤ T (x, u) A

/-- Characterization of `Minorization`. -/
@[simp, grind =]
theorem minorization_iff {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (T : Kernel (X × U) X) (ρ : Measure X) (ε : ℝ) :
    Minorization T ρ ε ↔
      IsProbabilityMeasure ρ ∧ 0 < ε ∧
        ∀ (x : X) (u : U) (A : Set X), MeasurableSet A →
          ENNReal.ofReal ε * ρ A ≤ T (x, u) A :=
  ⟨fun h ↦ ⟨h.rho_prob, h.eps_pos, h.minorize⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Measure-order form of minorization: `ENNReal.ofReal ε • ρ ≤ T (x, u)`. -/
theorem Minorization.smul_le {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    {T : Kernel (X × U) X} {ρ : Measure X} {ε : ℝ} (h : Minorization T ρ ε) (x : X) (u : U) :
    ENNReal.ofReal ε • ρ ≤ T (x, u) :=
  Measure.le_iff.2 fun A hA ↦ h.minorize x u A hA

/-- For a Markov kernel on a nonempty action space, any minorization constant satisfies `ε ≤ 1`. -/
theorem Minorization.eps_le_one {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [Nonempty U] {T : Kernel (X × U) X} [IsMarkovKernel T] {ρ : Measure X} {ε : ℝ}
    (h : Minorization T ρ ε) : ε ≤ 1 := by
  have : IsProbabilityMeasure ρ := h.rho_prob
  obtain ⟨x⟩ := Measure.nonempty_of_neZero ρ
  obtain ⟨u⟩ := ‹Nonempty U›
  have h1 := h.minorize x u univ MeasurableSet.univ
  simp only [measure_univ, mul_one] at h1
  rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h1

/-- Monotonicity of minorization in the constant `ε`: decreasing `ε` while staying positive
preserves minorization. -/
theorem Minorization.mono {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    {T : Kernel (X × U) X} {ρ : Measure X} {ε ε' : ℝ} (h : Minorization T ρ ε)
    (hε' : 0 < ε') (hle : ε' ≤ ε) : Minorization T ρ ε' where
  rho_prob := h.rho_prob
  eps_pos := hε'
  minorize x u A hA :=
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) (ρ A)).trans (h.minorize x u A hA)

/-- Average-cost Wasserstein-regular MDP: basic regularity together with statewise `Lc`-Lipschitz
cost and a strict Wasserstein-1 contraction kernel (`LT < 1`). -/
structure AverageWassersteinRegular {X U : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [TopologicalSpace U] [MeasurableSpace U]
    (c : X × U → ℝ) (T : Kernel (X × U) X) (Lc LT : ℝ≥0) : Prop extends
    BasicRegularity c T where
  /-- For each action `u`, `x ↦ c (x, u)` is `Lc`-Lipschitz. -/
  cost_lipschitz_x : ∀ u : U, LipschitzWith Lc (fun x ↦ c (x, u))
  /-- For each action `u`, `x ↦ T (x, u)` is `LT`-Lipschitz in Wasserstein-1 distance. -/
  kernel_lipschitz_x : ∀ u : U, ∀ x y : X,
    TauCeti.wassersteinEDist 1 (T (x, u)) (T (y, u)) ≤ (LT : ℝ≥0∞) * edist x y
  /-- Strict Wasserstein-1 contraction condition `LT < 1`. -/
  LT_lt_one : (LT : ℝ) < 1

/-- Characterization of `AverageWassersteinRegular`. -/
@[simp, grind =]
theorem averageWassersteinRegular_iff {X U : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [TopologicalSpace U] [MeasurableSpace U]
    (c : X × U → ℝ) (T : Kernel (X × U) X) (Lc LT : ℝ≥0) :
    AverageWassersteinRegular c T Lc LT ↔
      BasicRegularity c T ∧
        (∀ u : U, LipschitzWith Lc (fun x ↦ c (x, u))) ∧
        (∀ u : U, ∀ x y : X,
          TauCeti.wassersteinEDist 1 (T (x, u)) (T (y, u)) ≤ (LT : ℝ≥0∞) * edist x y) ∧
        (LT : ℝ) < 1 :=
  ⟨fun h ↦ ⟨h.toBasicRegularity, h.cost_lipschitz_x, h.kernel_lipschitz_x, h.LT_lt_one⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- An average-cost Wasserstein-regular MDP is discounted Wasserstein-regular for every
discount factor `β ∈ (0, 1)`. -/
theorem AverageWassersteinRegular.toWassersteinRegular {X U : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] [TopologicalSpace U] [MeasurableSpace U]
    {c : X × U → ℝ} {T : Kernel (X × U) X} {Lc LT : ℝ≥0}
    (h : AverageWassersteinRegular c T Lc LT) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    WassersteinRegular c T β Lc LT where
  toBasicRegularity := h.toBasicRegularity
  beta_pos := hβ0
  beta_lt_one := hβ1
  cost_lipschitz_x := h.cost_lipschitz_x
  kernel_lipschitz_x := h.kernel_lipschitz_x
  beta_mul_LT_lt_one := by
    have hLT0 : (0 : ℝ) ≤ LT := NNReal.coe_nonneg LT
    nlinarith [h.LT_lt_one]

/-- Uniform Lipschitz equicontinuity of optimal discounted value functions as `β → 1⁻`
(used together with `[CompactSpace X]` for the vanishing-discount approach to the ACOE). -/
structure EquicontinuousAssump {X U : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [MeasurableSpace U] (c : X × U → ℝ) (T : Kernel (X × U) X) [IsMarkovKernel T]
    (L : ℝ≥0) : Prop where
  /-- There exists `βStar ∈ (0, 1)` such that `optDiscountedValue c T β` is `L`-Lipschitz for all
  `β ∈ [βStar, 1)`. -/
  exists_betaStar : ∃ βStar : ℝ, 0 < βStar ∧ βStar < 1 ∧
    ∀ β : ℝ, βStar ≤ β → β < 1 → LipschitzWith L (optDiscountedValue c T β)

/-- Characterization of `EquicontinuousAssump`. -/
@[simp, grind =]
theorem equicontinuousAssump_iff {X U : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [MeasurableSpace U] (c : X × U → ℝ) (T : Kernel (X × U) X) [IsMarkovKernel T] (L : ℝ≥0) :
    EquicontinuousAssump c T L ↔
      ∃ βStar : ℝ, 0 < βStar ∧ βStar < 1 ∧
        ∀ β : ℝ, βStar ≤ β → β < 1 → LipschitzWith L (optDiscountedValue c T β) :=
  ⟨fun h ↦ h.exists_betaStar, fun h ↦ ⟨h⟩⟩

/-- Joint Wasserstein-1 Lipschitz regularity of a transition kernel on `X × U`:
`W_1(T (x, u), T (y, u')) ≤ Ltilde * (edist x y + edist u u')`. -/
def KernelJointWassersteinLipschitz {X U : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace U]
    [MeasurableSpace X] [MeasurableSpace U] (T : Kernel (X × U) X) (Ltilde : ℝ≥0) : Prop :=
  ∀ (x y : X) (u u' : U),
    TauCeti.wassersteinEDist 1 (T (x, u)) (T (y, u')) ≤
      (Ltilde : ℝ≥0∞) * (edist x y + edist u u')

/-- Definitional unfolding of `KernelJointWassersteinLipschitz`. -/
theorem kernelJointWassersteinLipschitz_def {X U : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace U] [MeasurableSpace X] [MeasurableSpace U]
    (T : Kernel (X × U) X) (Ltilde : ℝ≥0) :
    KernelJointWassersteinLipschitz T Ltilde =
      ∀ (x y : X) (u u' : U),
        TauCeti.wassersteinEDist 1 (T (x, u)) (T (y, u')) ≤
          (Ltilde : ℝ≥0∞) * (edist x y + edist u u') := by
  rw [KernelJointWassersteinLipschitz]

/-- Characterization of `KernelJointWassersteinLipschitz`. -/
@[simp, grind =]
theorem kernelJointWassersteinLipschitz_iff {X U : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace U] [MeasurableSpace X] [MeasurableSpace U]
    (T : Kernel (X × U) X) (Ltilde : ℝ≥0) :
    KernelJointWassersteinLipschitz T Ltilde ↔
      ∀ (x y : X) (u u' : U),
        TauCeti.wassersteinEDist 1 (T (x, u)) (T (y, u')) ≤
          (Ltilde : ℝ≥0∞) * (edist x y + edist u u') := Iff.rfl

end Assumptions

end Papers.arxiv_2410_14116
