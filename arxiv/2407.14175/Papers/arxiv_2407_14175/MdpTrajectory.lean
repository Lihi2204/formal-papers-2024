module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On Policy Evaluation Algorithms in Distributional Reinforcement Learning",
   arXiv:2407.14175 (v1), https://arxiv.org/abs/2407.14175. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14175.MdpBellman
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.BorelCantelli

/-!
# MDP Trajectory Space, Markov Decomposition, and Return Distributions

This module constructs the canonical state-action-next-state-reward trajectory probability space
for a `DistributionalMDP S A` using Ionescu–Tulcea (`ProbabilityTheory.Kernel.trajMeasure`) and
infinite product kernels (`Measure.infinitePi`), establishes its one-step Markov decomposition,
proves almost-sure convergence of the discounted return $G^* = \sum_{t=0}^{\infty} \gamma^t R^{(t)}$
under `(A1)`, and defines the state-return distribution vector
$\eta^* = [\mathcal{L}(G^* \mid S^{(0)} = s) : s \in \mathcal{S}]$.

## Main declarations

- `Papers.«arxiv-2407.14175».MdpTransition`: discrete measurable type of one-step MDP
  transitions `(S^{(t)}, A^{(t)}, S^{(t+1)})`.
- `Papers.«arxiv-2407.14175».DistributionalMDP.stateChainMeasure`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.fullStateChainMeasure`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.rewardChainKernel`: trajectory Markov chain and
  conditional independent reward kernel.
- `Papers.«arxiv-2407.14175».DistributionalMDP.mdpPathMeasure`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.fullMdpMeasure`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.mdpPathMeasure_decompose`: joint trajectory law and
  one-step Markov–Bellman product decomposition.
- `Papers.«arxiv-2407.14175».DistributionalMDP.ae_summable_returnRV`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.returnRV`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.returnDist`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.cond_fullMdpMeasure_returnRV`: almost-sure
  convergence under `(A1)` and state-conditional return distributions $\eta^*$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.14175v1`, Section 2,
`\label{sec:mdp}`, full MDP $(S^{(t)}, A^{(t)}, R^{(t)})_{t \in \mathbb{N}_0}$, $G^*$, and
$\eta^* = [\eta^*_s : s \in \mathcal{S}]$).

## Formalization notes

None for Section 2.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2407_14175

/-- A single transition step `(S^{(t)}, A^{(t)}, S^{(t+1)})` of an MDP trajectory, equipped with
the discrete measurable structure. -/
@[ext]
structure MdpTransition (S A : Type*) where
  /-- Current state $S^{(t)}$. -/
  state : S
  /-- Chosen action $A^{(t)}$. -/
  action : A
  /-- Successor state $S^{(t+1)}$. -/
  nextState : S
  deriving DecidableEq

instance instMeasurableSpace_mdpTransition (S A : Type*) :
    MeasurableSpace (MdpTransition S A) := ⊤

instance instDiscreteMeasurableSpace_mdpTransition (S A : Type*) :
    DiscreteMeasurableSpace (MdpTransition S A) :=
  ⟨fun _ ↦ trivial⟩

instance instFintype_mdpTransition (S A : Type*) [Fintype S] [Fintype A] :
    Fintype (MdpTransition S A) :=
  Fintype.ofEquiv (S × A × S)
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun t ↦ (t.state, t.action, t.nextState)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Tail-shift map `x ↦ (fun t ↦ x (t + 1))` on sequences indexed by `ℕ`. -/
def shiftPath {α : Type*} (x : ℕ → α) : ℕ → α := fun t ↦ x (t + 1)

lemma shiftPath_def {α : Type*} (x : ℕ → α) (t : ℕ) : shiftPath x t = x (t + 1) := by
  unfold shiftPath
  rfl

lemma measurable_shiftPath {α : Type*} [MeasurableSpace α] :
    Measurable (shiftPath : (ℕ → α) → ℕ → α) :=
  measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (t + 1)

/-- Decompose a trajectory `(sas, r)` into its initial transition `sas 0`, initial reward `r 0`,
and shifted tail trajectory `(shiftPath sas, shiftPath r)`. -/
def decomposeStep {S A : Type*} (ω : (ℕ → MdpTransition S A) × (ℕ → ℝ)) :
    MdpTransition S A × (ℝ × ((ℕ → MdpTransition S A) × (ℕ → ℝ))) :=
  (ω.1 0, (ω.2 0, (shiftPath ω.1, shiftPath ω.2)))

lemma decomposeStep_def {S A : Type*} (ω : (ℕ → MdpTransition S A) × (ℕ → ℝ)) :
    decomposeStep ω = (ω.1 0, (ω.2 0, (shiftPath ω.1, shiftPath ω.2))) := by
  unfold decomposeStep
  rfl

lemma measurable_decomposeStep {S A : Type*} :
    Measurable (decomposeStep : (ℕ → MdpTransition S A) × (ℕ → ℝ) → _) :=
  ((measurable_pi_apply 0).comp measurable_fst).prodMk
    (((measurable_pi_apply 0).comp measurable_snd).prodMk
      ((measurable_shiftPath.comp measurable_fst).prodMk
        (measurable_shiftPath.comp measurable_snd)))

namespace DistributionalMDP

section Trajectory

variable {S A : Type*} [Fintype S] [Fintype A] (mdp : DistributionalMDP S A)

/-- Cons a head element `x₀` onto an infinite sequence `tail : ℕ → α`. -/
private def consPath {α : Type*} (x₀ : α) (tail : ℕ → α) : ℕ → α
  | 0 => x₀
  | n + 1 => tail n

private lemma measurable_consPath {α : Type*} [MeasurableSpace α] (x₀ : α) :
    Measurable (consPath x₀ : (ℕ → α) → ℕ → α) := by
  refine measurable_pi_iff.mpr fun n ↦ ?_
  cases n with
  | zero => exact measurable_const
  | succ k => exact measurable_pi_apply k

/-- One-step joint distribution of `(s, A, S')` starting from state `s`. -/
def stepTransitionMeasure (s : S) : Measure (MdpTransition S A) :=
  ∑ a : A, ∑ s' : S, mdp.transitionEWeight s a s' • Measure.dirac ⟨s, a, s'⟩

lemma stepTransitionMeasure_def (s : S) :
    mdp.stepTransitionMeasure s =
      ∑ a : A, ∑ s' : S, mdp.transitionEWeight s a s' • Measure.dirac ⟨s, a, s'⟩ := by
  unfold stepTransitionMeasure
  rfl

instance instIsProbabilityMeasure_stepTransitionMeasure (s : S) :
    IsProbabilityMeasure (mdp.stepTransitionMeasure s) := by
  refine ⟨?_⟩
  rw [stepTransitionMeasure_def]
  simp only [sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact mdp.sum_transitionEWeight s

lemma stepTransitionMeasure_singleton [DecidableEq S] (s : S) (t : MdpTransition S A) :
    mdp.stepTransitionMeasure s {t} =
      if t.state = s then mdp.transitionEWeight s t.action t.nextState else 0 := by
  classical
  rw [stepTransitionMeasure_def]
  simp only [sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero]
  by_cases hst : t.state = s
  · simp only [hst, ↓reduceIte]
    rw [Finset.sum_eq_single t.action]
    · rw [Finset.sum_eq_single t.nextState]
      · have heq : (⟨s, t.action, t.nextState⟩ : MdpTransition S A) = t := by
          ext <;> simp [hst]
        simp [heq]
      · intro s' _ hs'
        have hne : (⟨s, t.action, s'⟩ : MdpTransition S A) ≠ t := fun h ↦
          hs' (congrArg MdpTransition.nextState h)
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ t.nextState) h
    · intro a _ ha
      rw [Finset.sum_eq_zero]
      intro s' _
      have hne : (⟨s, a, s'⟩ : MdpTransition S A) ≠ t := fun h ↦
        ha (congrArg MdpTransition.action h)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ t.action) h
  · simp only [hst, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro a _
    rw [Finset.sum_eq_zero]
    intro s' _
    have hne : (⟨s, a, s'⟩ : MdpTransition S A) ≠ t := fun h ↦
      hst (congrArg MdpTransition.state h).symm
    simp [hne]

/-- Markov transition kernel from steps `0..n` to step `n + 1` in `MdpTransition S A`. -/
def stepTransitionKernel (n : ℕ) :
    ProbabilityTheory.Kernel ((_ : Finset.Iic n) → MdpTransition S A) (MdpTransition S A) where
  toFun h := mdp.stepTransitionMeasure (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).nextState
  measurable' :=
    (measurable_from_top : Measurable fun t : MdpTransition S A ↦
      mdp.stepTransitionMeasure t.nextState).comp
      (measurable_pi_apply (⟨n, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic n))

instance instIsMarkovKernel_stepTransitionKernel (n : ℕ) :
    ProbabilityTheory.IsMarkovKernel (mdp.stepTransitionKernel n) :=
  ⟨fun h ↦ by
    change IsProbabilityMeasure
      (mdp.stepTransitionMeasure (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).nextState)
    infer_instance⟩

/-- Distribution of the state-action-next-state trajectory `(S^{(t)}, A^{(t)}, S^{(t+1)})_{t ≥ 0}`
starting from initial state `s₀`, constructed via Ionescu–Tulcea. -/
def stateChainMeasure (s₀ : S) : Measure (ℕ → MdpTransition S A) :=
  ProbabilityTheory.Kernel.trajMeasure (mdp.stepTransitionMeasure s₀) mdp.stepTransitionKernel

instance instIsProbabilityMeasure_stateChainMeasure (s₀ : S) :
    IsProbabilityMeasure (mdp.stateChainMeasure s₀) := by
  unfold stateChainMeasure
  infer_instance

/-- Uniform initial transition distribution when `S` is nonempty. -/
def uniformStepTransitionMeasure : Measure (MdpTransition S A) :=
  ((Fintype.card S : ℝ≥0∞)⁻¹) • ∑ s : S, mdp.stepTransitionMeasure s

instance instIsProbabilityMeasure_uniformStepTransitionMeasure [Nonempty S] :
    IsProbabilityMeasure mdp.uniformStepTransitionMeasure := by
  refine ⟨?_⟩
  unfold uniformStepTransitionMeasure
  simp only [smul_apply, sum_apply, smul_eq_mul, measure_univ, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

/-- Full state-action-next-state chain with uniform initial state $S^{(0)}$. -/
def fullStateChainMeasure : Measure (ℕ → MdpTransition S A) :=
  ProbabilityTheory.Kernel.trajMeasure mdp.uniformStepTransitionMeasure mdp.stepTransitionKernel

instance instIsProbabilityMeasure_fullStateChainMeasure [Nonempty S] :
    IsProbabilityMeasure mdp.fullStateChainMeasure := by
  unfold fullStateChainMeasure
  infer_instance

private lemma stateChainMeasure_eq_bind (s₀ : S) :
    mdp.stateChainMeasure s₀ =
      (mdp.stepTransitionMeasure s₀).bind
        (fun x₀ ↦ (mdp.stateChainMeasure x₀.nextState).map (consPath x₀)) := by
  let rhs : S → Measure (ℕ → MdpTransition S A) := fun s ↦
    (mdp.stepTransitionMeasure s).bind
      (fun x₀ ↦ (mdp.stateChainMeasure x₀.nextState).map (consPath x₀))
  have hrhs_meas : ∀ _s : S, Measurable (fun x₀ : MdpTransition S A ↦
      (mdp.stateChainMeasure x₀.nextState).map (consPath x₀)) :=
    fun _ ↦ measurable_from_top
  have hprob_rhs : ∀ s, IsProbabilityMeasure (rhs s) := fun s ↦ by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ (hrhs_meas s).aemeasurable]
    have hmap_prob : ∀ x₀ : MdpTransition S A,
        ((mdp.stateChainMeasure x₀.nextState).map (consPath x₀)) Set.univ = 1 := fun x₀ ↦ by
      rw [Measure.map_apply (measurable_consPath x₀) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
    simp_rw [hmap_prob]
    simp
  have hprefix : ∀ (N : ℕ) (s : S),
      (mdp.stateChainMeasure s).map (Preorder.frestrictLe N) =
        (rhs s).map (Preorder.frestrictLe N) := by
    intro N
    induction N with
    | zero =>
      intro s
      have hlhs : (mdp.stateChainMeasure s).map (Preorder.frestrictLe 0) =
          (mdp.stepTransitionMeasure s).map (MeasurableEquiv.piUnique _).symm := by
        rw [stateChainMeasure, Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop),
          Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
      have hrhs : (rhs s).map (Preorder.frestrictLe 0) =
          (mdp.stepTransitionMeasure s).map (MeasurableEquiv.piUnique _).symm := by
        classical
        ext B hB
        rw [Measure.map_apply (Preorder.measurable_frestrictLe 0) hB,
          Measure.map_apply (by fun_prop) hB,
          Measure.bind_apply (hB.preimage (Preorder.measurable_frestrictLe 0))
            (hrhs_meas s).aemeasurable,
          ← lintegral_indicator_one (hB.preimage (MeasurableEquiv.piUnique _).symm.measurable)]
        refine lintegral_congr fun x₀ ↦ ?_
        rw [Measure.map_apply (measurable_consPath x₀)
          (hB.preimage (Preorder.measurable_frestrictLe 0))]
        have h0_all : ∀ tail, Preorder.frestrictLe 0 (consPath x₀ tail) =
            (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ MdpTransition S A)).symm x₀ := by
          intro tail
          refine funext fun ⟨i, hi⟩ ↦ ?_
          have hi0 : i = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp hi)
          subst hi0
          rfl
        by_cases hx : x₀ ∈ ((MeasurableEquiv.piUnique _).symm ⁻¹' B)
        · have hconst : consPath x₀ ⁻¹' (Preorder.frestrictLe 0 ⁻¹' B) = Set.univ := by
            ext tail
            rw [Set.mem_preimage, Set.mem_preimage, h0_all tail]
            simpa using hx
          rw [hconst, measure_univ, Set.indicator_of_mem hx, Pi.one_apply]
        · have hconst : consPath x₀ ⁻¹' (Preorder.frestrictLe 0 ⁻¹' B) = ∅ := by
            ext tail
            rw [Set.mem_preimage, Set.mem_preimage, h0_all tail]
            simpa using hx
          rw [hconst, measure_empty, Set.indicator_of_notMem hx]
      rw [hlhs, hrhs]
    | succ N ih =>
      intro s
      let stepUp : (Π _ : Finset.Iic N, MdpTransition S A) × MdpTransition S A →
          Π _ : Finset.Iic (N + 1), MdpTransition S A :=
        fun p i ↦ if hi : i.1 ≤ N then p.1 ⟨i.1, Finset.mem_Iic.mpr hi⟩ else p.2
      have hstepUp_eq : ∀ x : ℕ → MdpTransition S A,
          stepUp (Preorder.frestrictLe N x, x (N + 1)) = Preorder.frestrictLe (N + 1) x := by
        intro x
        refine funext fun ⟨i, hi⟩ ↦ ?_
        rw [Finset.mem_Iic] at hi
        by_cases hle : i ≤ N
        · simp [stepUp, hle, Preorder.frestrictLe]
        · have hi_eq : i = N + 1 := by omega
          subst hi_eq
          simp [stepUp, hle, Preorder.frestrictLe]
      have hLHS_comp :
          (mdp.stateChainMeasure s).map (Preorder.frestrictLe (N + 1)) =
            ((mdp.stateChainMeasure s).map (Preorder.frestrictLe N) ⊗ₘ
              mdp.stepTransitionKernel N).map stepUp := by
        rw [stateChainMeasure, Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
          Measure.map_map (measurable_of_countable _) (by fun_prop)]
        congr 1
        funext x
        exact (hstepUp_eq x).symm
      let pairFn : (ℕ → MdpTransition S A) →
          (Π _ : Finset.Iic N, MdpTransition S A) × MdpTransition S A :=
        fun x ↦ (Preorder.frestrictLe N x, x (N + 1))
      have hRHS_comp :
          (rhs s).map pairFn =
            (rhs s).map (Preorder.frestrictLe N) ⊗ₘ mdp.stepTransitionKernel N := by
        have hprob_comp : IsProbabilityMeasure
            ((rhs s).map (Preorder.frestrictLe N) ⊗ₘ mdp.stepTransitionKernel N) := by
          have := hprob_rhs s
          infer_instance
        ext S_set hmeas_S
        have hmeas_pair : Measurable pairFn :=
          (Preorder.measurable_frestrictLe N).prodMk (measurable_pi_apply (N + 1))
        rw [Measure.map_apply hmeas_pair hmeas_S,
          Measure.bind_apply (hmeas_S.preimage hmeas_pair) (hrhs_meas s).aemeasurable]
        rw [Measure.compProd_apply hmeas_S]
        have hsplit : (∫⁻ (a : Π _ : Finset.Iic N, MdpTransition S A),
            mdp.stepTransitionKernel N a (Prod.mk a ⁻¹' S_set)
              ∂(rhs s).map (Preorder.frestrictLe N)) =
            ∫⁻ (x : ℕ → MdpTransition S A),
              mdp.stepTransitionKernel N (Preorder.frestrictLe N x)
                (Prod.mk (Preorder.frestrictLe N x) ⁻¹' S_set) ∂(rhs s) :=
          MeasureTheory.lintegral_map (f := fun a ↦
            mdp.stepTransitionKernel N a (Prod.mk a ⁻¹' S_set))
            (measurable_of_countable _) (Preorder.measurable_frestrictLe N)
        have hmeas_ker_x : Measurable (fun x : ℕ → MdpTransition S A ↦
            mdp.stepTransitionKernel N (Preorder.frestrictLe N x)
              (Prod.mk (Preorder.frestrictLe N x) ⁻¹' S_set)) :=
          (measurable_of_countable fun a : Π _ : Finset.Iic N, MdpTransition S A ↦
            mdp.stepTransitionKernel N a (Prod.mk a ⁻¹' S_set)).comp
            (Preorder.measurable_frestrictLe N)
        rw [hsplit, Measure.lintegral_bind (hrhs_meas s).aemeasurable hmeas_ker_x.aemeasurable]
        refine lintegral_congr fun x₀ ↦ ?_
        rw [Measure.map_apply (measurable_consPath x₀) (hmeas_S.preimage hmeas_pair),
          MeasureTheory.lintegral_map hmeas_ker_x (measurable_consPath x₀)]
        cases N with
        | zero =>
          let h₀ : Π _ : Finset.Iic 0, MdpTransition S A :=
            (MeasurableEquiv.piUnique _).symm x₀
          have hfre_eq : ∀ tail : ℕ → MdpTransition S A,
              Preorder.frestrictLe 0 (consPath x₀ tail) = h₀ := fun tail ↦ by
            refine funext fun ⟨i, hi⟩ ↦ ?_
            have hi0 : i = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp hi)
            subst hi0
            rfl
          have hker_rw : ∀ tail : ℕ → MdpTransition S A,
              mdp.stepTransitionKernel 0 (Preorder.frestrictLe 0 (consPath x₀ tail))
                (Prod.mk (Preorder.frestrictLe 0 (consPath x₀ tail)) ⁻¹' S_set) =
              mdp.stepTransitionKernel 0 h₀ (Prod.mk h₀ ⁻¹' S_set) := fun tail ↦ by
            rw [hfre_eq tail]
          have hpre_rw : consPath x₀ ⁻¹' (pairFn ⁻¹' S_set) =
              (fun tail : ℕ → MdpTransition S A ↦ tail 0) ⁻¹' (Prod.mk h₀ ⁻¹' S_set) := by
            ext tail
            simp [pairFn, hfre_eq tail, consPath]
          simp_rw [hker_rw, hpre_rw]
          have htail0 : (mdp.stateChainMeasure x₀.nextState).map (fun tail ↦ tail 0) =
              mdp.stepTransitionMeasure x₀.nextState := by
            have h0eq : (fun tail : ℕ → MdpTransition S A ↦ tail 0) =
                (MeasurableEquiv.piUnique
                  (fun _ : Finset.Iic 0 ↦ MdpTransition S A)) ∘ Preorder.frestrictLe 0 := rfl
            have hm_uni : Measurable (MeasurableEquiv.piUnique
                (fun _ : Finset.Iic 0 ↦ MdpTransition S A)) :=
              (MeasurableEquiv.piUnique _).measurable
            have hm_symm : Measurable (MeasurableEquiv.piUnique
                (fun _ : Finset.Iic 0 ↦ MdpTransition S A)).symm :=
              (MeasurableEquiv.piUnique _).symm.measurable
            rw [h0eq, ← Measure.map_map hm_uni (Preorder.measurable_frestrictLe 0),
              stateChainMeasure, Kernel.trajMeasure,
              Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
              Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
              Measure.map_map hm_uni hm_symm]
            have hcomp : ((MeasurableEquiv.piUnique
                  (fun _ : Finset.Iic 0 ↦ MdpTransition S A)) ∘
                (MeasurableEquiv.piUnique _).symm) = id := funext fun _ ↦ by simp
            rw [hcomp, Measure.map_id]
          have hker0 : mdp.stepTransitionKernel 0 h₀ = mdp.stepTransitionMeasure x₀.nextState := by
            simp [stepTransitionKernel, h₀]
          rw [lintegral_const, measure_univ, mul_one, hker0, ← htail0,
            Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete]
        | succ m =>
          let consPrefix (p : Π _ : Finset.Iic m, MdpTransition S A) :
              Π _ : Finset.Iic (m + 1), MdpTransition S A :=
            fun j ↦ match hj_eq : j.1 with
              | 0 => x₀
              | k + 1 => p ⟨k, Finset.mem_Iic.mpr (by
                  have hj := Finset.mem_Iic.mp j.2; omega)⟩
          have hfre_eq : ∀ tail : ℕ → MdpTransition S A,
              Preorder.frestrictLe (m + 1) (consPath x₀ tail) =
                consPrefix (Preorder.frestrictLe m tail) := fun tail ↦ by
            refine funext fun ⟨i, hi⟩ ↦ ?_
            cases i with
            | zero => rfl
            | succ k => rfl
          have hker_eq : ∀ p : Π _ : Finset.Iic m, MdpTransition S A,
              mdp.stepTransitionKernel (m + 1) (consPrefix p) =
                mdp.stepTransitionKernel m p := fun p ↦ rfl
          have hLHS_tail :
              (mdp.stateChainMeasure x₀.nextState)
                {tail : ℕ → MdpTransition S A |
                  (consPrefix (Preorder.frestrictLe m tail), tail (m + 1)) ∈ S_set} =
              ((mdp.stateChainMeasure x₀.nextState).map
                (fun tail ↦ (Preorder.frestrictLe m tail, tail (m + 1))))
                {q | (consPrefix q.1, q.2) ∈ S_set} := by
            rw [Measure.map_apply
              ((Preorder.measurable_frestrictLe m).prodMk (measurable_pi_apply (m + 1)))
              (MeasurableSet.of_discrete)]
            rfl
          have hcons_tail : ∀ tail : ℕ → MdpTransition S A,
              consPath x₀ tail (m + 1 + 1) = tail (m + 1) := fun _ ↦ rfl
          have hpre_rw : consPath x₀ ⁻¹' (pairFn ⁻¹' S_set) =
              {tail : ℕ → MdpTransition S A |
                (consPrefix (Preorder.frestrictLe m tail), tail (m + 1)) ∈ S_set} := by
            ext tail
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, pairFn]
            rw [hfre_eq tail, hcons_tail tail]
          have hker_rw : ∀ tail : ℕ → MdpTransition S A,
              mdp.stepTransitionKernel (m + 1) (Preorder.frestrictLe (m + 1) (consPath x₀ tail))
                (Prod.mk (Preorder.frestrictLe (m + 1) (consPath x₀ tail)) ⁻¹' S_set) =
              mdp.stepTransitionKernel m (Preorder.frestrictLe m tail)
                {y | (consPrefix (Preorder.frestrictLe m tail), y) ∈ S_set} := fun tail ↦ by
            rw [hfre_eq tail, hker_eq]
            rfl
          rw [hpre_rw]
          simp_rw [hker_rw]
          rw [hLHS_tail, stateChainMeasure,
            ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
            Measure.compProd_apply (MeasurableSet.of_discrete),
            ← MeasureTheory.lintegral_map
              (f := fun p ↦ (mdp.stepTransitionKernel m p) {y | (consPrefix p, y) ∈ S_set})
              (measurable_of_countable _) (Preorder.measurable_frestrictLe m)]
          rfl
      have hRHS_map :
          (rhs s).map (Preorder.frestrictLe (N + 1)) =
            ((rhs s).map (Preorder.frestrictLe N) ⊗ₘ mdp.stepTransitionKernel N).map stepUp := by
        rw [← hRHS_comp, Measure.map_map (measurable_of_countable stepUp)
          ((Preorder.measurable_frestrictLe N).prodMk (measurable_pi_apply (N + 1)))]
        congr 1
        funext x
        exact (hstepUp_eq x).symm
      rw [hLHS_comp, hRHS_map, ih s]
  refine MeasureTheory.ext_of_generate_finite (measurableCylinders _)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ (by
      have := hprob_rhs s₀
      rw [measure_univ, measure_univ])
  intro t ht
  rw [measurableCylinders_nat] at ht
  rcases Set.mem_iUnion.mp ht with ⟨N, ht⟩
  rcases Set.mem_iUnion.mp ht with ⟨C, ht⟩
  rcases Set.mem_iUnion.mp ht with ⟨hC, ht⟩
  have ht_eq : t = Preorder.frestrictLe N ⁻¹' C := by
    simpa [cylinder, Preorder.frestrictLe] using ht
  rw [ht_eq, ← Measure.map_apply (Preorder.measurable_frestrictLe N) hC,
    ← Measure.map_apply (Preorder.measurable_frestrictLe N) hC, hprefix N s₀]

/-- Conditional product kernel generating the independent reward sequence $(R^{(t)})_{t \ge 0}$
given the trajectory $(S^{(t)}, A^{(t)}, S^{(t+1)})_{t \ge 0}$. -/
def rewardChainKernel :
    ProbabilityTheory.Kernel (ℕ → MdpTransition S A) (ℕ → ℝ) where
  toFun sas := Measure.infinitePi (fun t ↦
    mdp.rewardMeasure (sas t).state (sas t).action (sas t).nextState)
  measurable' := by
    have : ∀ sas : ℕ → MdpTransition S A, IsProbabilityMeasure
        (Measure.infinitePi fun t ↦
          mdp.rewardMeasure (sas t).state (sas t).action (sas t).nextState) :=
      fun sas ↦ inferInstance
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders fun c hc ↦ ?_
    obtain ⟨I, C, hC, rfl⟩ := (mem_measurableCylinders c).1 hc
    have heq : ∀ sas : ℕ → MdpTransition S A,
        Measure.infinitePi (fun t ↦
          mdp.rewardMeasure (sas t).state (sas t).action (sas t).nextState)
          (cylinder I C) =
          Measure.pi (fun i : I ↦
            mdp.rewardMeasure (sas i.1).state (sas i.1).action (sas i.1).nextState) C :=
      fun sas ↦ Measure.infinitePi_cylinder _ hC
    simp_rw [heq]
    let proj : (ℕ → MdpTransition S A) → (I → MdpTransition S A) := fun sas i ↦ sas i.1
    have hproj : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    let g : (I → MdpTransition S A) → ℝ≥0∞ :=
      fun x ↦ Measure.pi (fun i : I ↦ mdp.rewardMeasure (x i).state (x i).action (x i).nextState) C
    have hg : Measurable g := measurable_of_countable g
    exact hg.comp hproj

instance instIsMarkovKernel_rewardChainKernel :
    ProbabilityTheory.IsMarkovKernel mdp.rewardChainKernel :=
  ⟨fun sas ↦ by
    change IsProbabilityMeasure (Measure.infinitePi fun t ↦
      mdp.rewardMeasure (sas t).state (sas t).action (sas t).nextState)
    infer_instance⟩

lemma rewardChainKernel_apply (sas : ℕ → MdpTransition S A) :
    mdp.rewardChainKernel sas =
      Measure.infinitePi (fun t ↦
        mdp.rewardMeasure (sas t).state (sas t).action (sas t).nextState) := by
  unfold rewardChainKernel
  rfl

lemma infinitePi_cons_map (μ : ℕ → Measure ℝ) [∀ t, IsProbabilityMeasure (μ t)] :
    (Measure.infinitePi μ).map (fun r : ℕ → ℝ ↦ (r 0, shiftPath r)) =
      (μ 0).prod (Measure.infinitePi (fun t ↦ μ (t + 1))) := by
  refine (Measure.ext_prod fun {s} {t} hs ht ↦ ?_).symm
  have hmeas : Measurable (fun r : ℕ → ℝ ↦ (r 0, shiftPath r)) :=
    (measurable_pi_apply 0).prodMk measurable_shiftPath
  rw [Measure.prod_prod, Measure.map_apply hmeas (hs.prod ht)]
  let C : ℕ → Set (Set ℝ) := fun _ ↦ {u : Set ℝ | MeasurableSet u}
  have hgen : (inferInstance : MeasurableSpace (ℕ → ℝ)) =
      MeasurableSpace.generateFrom (squareCylinders C) :=
    generateFrom_squareCylinders.symm
  have hpi : IsPiSystem (squareCylinders C) :=
    isPiSystem_squareCylinders (fun _ _ hs' _ ht' _ ↦ Set.mem_ofPred_eq.mpr (hs'.inter ht'))
      fun _ ↦ Set.mem_ofPred_eq.mpr MeasurableSet.univ
  suffices hmain : ∀ u : Set (ℕ → ℝ), MeasurableSet u → ∀ s : Set ℝ, MeasurableSet s →
      (μ 0 s) * (Measure.infinitePi (fun k ↦ μ (k + 1)) u) =
        Measure.infinitePi μ ((fun r ↦ r 0) ⁻¹' s ∩ shiftPath ⁻¹' u) by
    exact hmain t ht s hs
  intro u hu
  refine MeasurableSpace.induction_on_inter
    (C := fun u _ ↦ ∀ s : Set ℝ, MeasurableSet s →
      (μ 0 s) * (Measure.infinitePi (fun k ↦ μ (k + 1)) u) =
        Measure.infinitePi μ ((fun r ↦ r 0) ⁻¹' s ∩ shiftPath ⁻¹' u))
    hgen hpi (fun s hs ↦ by simp) ?_ ?_ ?_ u hu
  · intro u hu s hs
    rw [squareCylinders_eq_iUnion_image] at hu
    rcases Set.mem_iUnion.mp hu with ⟨I, T, hT, rfl⟩
    let T' : ℕ → Set ℝ := fun n ↦ match n with
      | 0 => s
      | k + 1 => if k ∈ I then T k else Set.univ
    let J : Finset ℕ := insert 0 (I.image (· + 1))
    have hpre : (fun r ↦ r 0) ⁻¹' s ∩ shiftPath ⁻¹' ((I : Set ℕ).pi T) = (J : Set ℕ).pi T' := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.mem_coe, shiftPath,
        J, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro ⟨hr0, hrI⟩ n hn
        rcases hn with rfl | ⟨k, hk, rfl⟩
        · exact hr0
        · simp [T', hk, hrI k hk]
      · intro hJ
        refine ⟨hJ 0 (Or.inl rfl), fun k hk ↦ ?_⟩
        have hmem := hJ (k + 1) (Or.inr ⟨k, hk, rfl⟩)
        simpa [T', hk] using hmem
    have hmT : ∀ k ∈ I, MeasurableSet (T k) := fun k _ ↦ hT k (Set.mem_univ k)
    have hmT' : ∀ n ∈ J, MeasurableSet (T' n) := by
      intro n _
      cases n with
      | zero => exact hs
      | succ k =>
        by_cases hk : k ∈ I
        · simp [T', hk, hmT k hk]
        · simp [T', hk]
    rw [hpre, Measure.infinitePi_pi _ hmT, Measure.infinitePi_pi _ hmT']
    rw [Finset.prod_insert (by simp), Finset.prod_image (fun a _ b _ h ↦ Nat.succ_inj.mp h)]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    simp [T', hk]
  · intro u hu ih s hs
    have huc' : MeasurableSet (shiftPath ⁻¹' uᶜ) := hu.compl.preimage measurable_shiftPath
    have hs' : MeasurableSet ((fun r : ℕ → ℝ ↦ r 0) ⁻¹' s) :=
      hs.preimage (measurable_pi_apply 0)
    have hmarg0 : Measure.infinitePi μ ((fun r : ℕ → ℝ ↦ r 0) ⁻¹' s) = μ 0 s := by
      rw [← Measure.map_apply (measurable_pi_apply 0) hs, Measure.infinitePi_map_eval]
    have hdisj : Disjoint ((fun r ↦ r 0) ⁻¹' s ∩ shiftPath ⁻¹' u)
        ((fun r ↦ r 0) ⁻¹' s ∩ shiftPath ⁻¹' uᶜ) := by
      rw [Set.disjoint_left]
      rintro r ⟨_, h1⟩ ⟨_, h2⟩
      exact h2 h1
    have hunion : ((fun r ↦ r 0) ⁻¹' s ∩ shiftPath ⁻¹' u) ∪
        ((fun r ↦ r 0) ⁻¹' s ∩ shiftPath ⁻¹' uᶜ) = (fun r ↦ r 0) ⁻¹' s := by
      ext r
      simp
    have hsum_rhs : Measure.infinitePi μ ((fun r ↦ r 0) ⁻¹' s ∩ shiftPath ⁻¹' u) +
        Measure.infinitePi μ ((fun r ↦ r 0) ⁻¹' s ∩ shiftPath ⁻¹' uᶜ) = μ 0 s := by
      rw [← measure_union hdisj (hs'.inter huc'), hunion, hmarg0]
    have hsum_lhs : (μ 0 s) * (Measure.infinitePi (fun k ↦ μ (k + 1)) u) +
        (μ 0 s) * (Measure.infinitePi (fun k ↦ μ (k + 1)) uᶜ) = μ 0 s := by
      rw [← mul_add, measure_add_measure_compl hu, measure_univ, mul_one]
    rw [← ih s hs] at hsum_rhs
    exact (ENNReal.add_right_inj
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
      (hsum_lhs.trans hsum_rhs.symm)
  · intro f hf_disj hf_meas ih s hs
    have hdisj_pre : Pairwise fun i j ↦
        Disjoint ((fun r ↦ r 0) ⁻¹' s ∩ shiftPath ⁻¹' f i)
          ((fun r ↦ r 0) ⁻¹' s ∩ shiftPath ⁻¹' f j) := fun i j hij ↦ by
      change Disjoint ((fun r ↦ r 0) ⁻¹' s ∩ shiftPath ⁻¹' f i)
        ((fun r ↦ r 0) ⁻¹' s ∩ shiftPath ⁻¹' f j)
      rw [Set.disjoint_left]
      rintro r ⟨_, h1⟩ ⟨_, h2⟩
      exact (hf_disj hij).le_bot ⟨h1, h2⟩
    have hm_pre : ∀ i, MeasurableSet ((fun r ↦ r 0) ⁻¹' s ∩ shiftPath ⁻¹' f i) := fun i ↦
      (hs.preimage (measurable_pi_apply 0)).inter ((hf_meas i).preimage measurable_shiftPath)
    have hunion : (fun r ↦ r 0) ⁻¹' s ∩ shiftPath ⁻¹' (⋃ i, f i) =
        ⋃ i, ((fun r ↦ r 0) ⁻¹' s ∩ shiftPath ⁻¹' f i) := by
      ext r
      simp
    rw [measure_iUnion hf_disj hf_meas, ← ENNReal.tsum_mul_left, hunion,
      measure_iUnion hdisj_pre hm_pre]
    refine tsum_congr fun i ↦ ih i s hs

/-- Joint probability measure of `(sas, r)` starting from initial state `s₀`. -/
def mdpPathMeasure (s₀ : S) : Measure ((ℕ → MdpTransition S A) × (ℕ → ℝ)) :=
  (mdp.stateChainMeasure s₀) ⊗ₘ mdp.rewardChainKernel

lemma mdpPathMeasure_def (s₀ : S) :
    mdp.mdpPathMeasure s₀ = (mdp.stateChainMeasure s₀) ⊗ₘ mdp.rewardChainKernel := by
  unfold mdpPathMeasure
  rfl

instance instIsProbabilityMeasure_mdpPathMeasure (s₀ : S) :
    IsProbabilityMeasure (mdp.mdpPathMeasure s₀) := by
  rw [mdpPathMeasure_def]
  infer_instance

/-- Joint probability measure of the full MDP `(S^{(t)}, A^{(t)}, R^{(t)})_{t ≥ 0}` with
uniform initial state $S^{(0)}$. -/
def fullMdpMeasure : Measure ((ℕ → MdpTransition S A) × (ℕ → ℝ)) :=
  mdp.fullStateChainMeasure ⊗ₘ mdp.rewardChainKernel

lemma fullMdpMeasure_def :
    mdp.fullMdpMeasure = mdp.fullStateChainMeasure ⊗ₘ mdp.rewardChainKernel := by
  unfold fullMdpMeasure
  rfl

instance instIsProbabilityMeasure_fullMdpMeasure [Nonempty S] :
    IsProbabilityMeasure mdp.fullMdpMeasure := by
  rw [fullMdpMeasure_def]
  infer_instance

private lemma lintegral_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (I : Finset ι) (f : α → ℝ≥0∞) (μ : ι → Measure α) :
    ∫⁻ a, f a ∂(∑ i ∈ I, μ i) = ∑ i ∈ I, ∫⁻ a, f a ∂(μ i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, lintegral_add_measure, ih]

/-- One-step Markov–Bellman decomposition of `mdpPathMeasure s₀`. -/
theorem mdpPathMeasure_decompose (s₀ : S) :
    (mdp.mdpPathMeasure s₀).map decomposeStep =
      ∑ a : A, ∑ s' : S, mdp.transitionEWeight s₀ a s' •
        ((Measure.dirac ⟨s₀, a, s'⟩).prod
          ((mdp.rewardMeasure s₀ a s').prod (mdp.mdpPathMeasure s'))) := by
  classical
  have hprob_lhs : IsProbabilityMeasure ((mdp.mdpPathMeasure s₀).map decomposeStep) :=
    ⟨by rw [Measure.map_apply measurable_decomposeStep MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  refine Measure.ext_prod₃ fun {U} {V} {W} hU hV hW ↦ ?_
  let proj22 : MdpTransition S A × (ℝ × ((ℕ → MdpTransition S A) × (ℕ → ℝ))) →
      (ℕ → MdpTransition S A) × (ℕ → ℝ) := fun p ↦ p.2.2
  have hproj22 : Measurable proj22 := measurable_snd.comp measurable_snd
  let μL : Measure ((ℕ → MdpTransition S A) × (ℕ → ℝ)) :=
    (((mdp.mdpPathMeasure s₀).map decomposeStep).restrict (U ×ˢ V ×ˢ Set.univ)).map proj22
  let rhsM : Measure (MdpTransition S A × (ℝ × ((ℕ → MdpTransition S A) × (ℕ → ℝ)))) :=
    ∑ a : A, ∑ s' : S, mdp.transitionEWeight s₀ a s' •
      ((Measure.dirac ⟨s₀, a, s'⟩).prod
        ((mdp.rewardMeasure s₀ a s').prod (mdp.mdpPathMeasure s')))
  let μR : Measure ((ℕ → MdpTransition S A) × (ℕ → ℝ)) :=
    (rhsM.restrict (U ×ˢ V ×ˢ Set.univ)).map proj22
  have hμL_eq : ∀ T : Set ((ℕ → MdpTransition S A) × (ℕ → ℝ)), MeasurableSet T →
      μL T = ((mdp.mdpPathMeasure s₀).map decomposeStep) (U ×ˢ V ×ˢ T) := by
    intro T hT
    dsimp only [μL]
    rw [Measure.map_apply hproj22 hT, Measure.restrict_apply (hT.preimage hproj22)]
    congr 1
    ext ⟨x, y, z⟩
    simp [proj22, Set.mem_prod]
    tauto
  have hμR_eq : ∀ T : Set ((ℕ → MdpTransition S A) × (ℕ → ℝ)), MeasurableSet T →
      μR T = rhsM (U ×ˢ V ×ˢ T) := by
    intro T hT
    dsimp only [μR]
    rw [Measure.map_apply hproj22 hT, Measure.restrict_apply (hT.preimage hproj22)]
    congr 1
    ext ⟨x, y, z⟩
    simp [proj22, Set.mem_prod]
    tauto
  suffices hμ_eq : μL = μR by
    have hW_eq := congrArg (fun m : Measure ((ℕ → MdpTransition S A) × (ℕ → ℝ)) ↦ m W) hμ_eq
    rw [hμL_eq W hW, hμR_eq W hW] at hW_eq
    exact hW_eq
  have hfin_L : IsFiniteMeasure μL := by
    change IsFiniteMeasure (Measure.map proj22 _)
    infer_instance
  refine Measure.ext_prod fun {W₁} {W₂} hW₁ hW₂ ↦ ?_
  rw [hμL_eq (W₁ ×ˢ W₂) (hW₁.prod hW₂), hμR_eq (W₁ ×ˢ W₂) (hW₁.prod hW₂)]
  rw [Measure.map_apply measurable_decomposeStep (hU.prod (hV.prod (hW₁.prod hW₂))),
    mdpPathMeasure_def, Measure.compProd_apply
      ((hU.prod (hV.prod (hW₁.prod hW₂))).preimage measurable_decomposeStep)]
  have hinner : ∀ sas : ℕ → MdpTransition S A,
      (mdp.rewardChainKernel sas)
        (Prod.mk sas ⁻¹' (decomposeStep ⁻¹' (U ×ˢ V ×ˢ (W₁ ×ˢ W₂)))) =
      Set.indicator {sas : ℕ → MdpTransition S A | sas 0 ∈ U ∧ shiftPath sas ∈ W₁}
        (fun sas ↦ mdp.rewardMeasure (sas 0).state (sas 0).action (sas 0).nextState V *
          mdp.rewardChainKernel (shiftPath sas) W₂) sas := by
    intro sas
    by_cases hsas : sas 0 ∈ U ∧ shiftPath sas ∈ W₁
    · rw [Set.indicator_of_mem hsas]
      have hset : Prod.mk sas ⁻¹' (decomposeStep ⁻¹' (U ×ˢ V ×ˢ (W₁ ×ˢ W₂))) =
          (fun r : ℕ → ℝ ↦ (r 0, shiftPath r)) ⁻¹' (V ×ˢ W₂) := by
        ext r
        simp [decomposeStep, hsas.1, hsas.2]
      rw [hset, ← Measure.map_apply ((measurable_pi_apply 0).prodMk measurable_shiftPath)
          (hV.prod hW₂),
        rewardChainKernel_apply, infinitePi_cons_map, Measure.prod_prod]
      rfl
    · rw [Set.indicator_of_notMem hsas]
      have hset : Prod.mk sas ⁻¹' (decomposeStep ⁻¹' (U ×ˢ V ×ˢ (W₁ ×ˢ W₂))) = ∅ := by
        ext r
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_empty_iff_false, iff_false,
          decomposeStep]
        rintro ⟨h1, _, h3, _⟩
        exact hsas ⟨h1, h3⟩
      rw [hset, measure_empty]
  simp_rw [hinner]
  have hmeas_sas : Measurable fun sas : ℕ → MdpTransition S A ↦
      Set.indicator {sas : ℕ → MdpTransition S A | sas 0 ∈ U ∧ shiftPath sas ∈ W₁}
        (fun sas ↦ mdp.rewardMeasure (sas 0).state (sas 0).action (sas 0).nextState V *
          mdp.rewardChainKernel (shiftPath sas) W₂) sas := by
    refine Measurable.indicator ?_ ?_
    · refine Measurable.mul ?_ ?_
      · exact (measurable_from_top : Measurable fun t : MdpTransition S A ↦
          mdp.rewardMeasure t.state t.action t.nextState V).comp (measurable_pi_apply 0)
      · exact (mdp.rewardChainKernel.measurable_coe hW₂).comp measurable_shiftPath
    · exact ((hU.preimage (measurable_pi_apply 0))).inter (hW₁.preimage measurable_shiftPath)
  rw [mdp.stateChainMeasure_eq_bind s₀,
    Measure.lintegral_bind (measurable_from_top : Measurable fun x₀ : MdpTransition S A ↦
      (mdp.stateChainMeasure x₀.nextState).map (consPath x₀)).aemeasurable
      hmeas_sas.aemeasurable]
  have hstep_bind : ∀ x₀ : MdpTransition S A,
      (∫⁻ sas, Set.indicator {sas : ℕ → MdpTransition S A | sas 0 ∈ U ∧ shiftPath sas ∈ W₁}
          (fun sas ↦ mdp.rewardMeasure (sas 0).state (sas 0).action (sas 0).nextState V *
            mdp.rewardChainKernel (shiftPath sas) W₂) sas
          ∂((mdp.stateChainMeasure x₀.nextState).map (consPath x₀))) =
        if x₀ ∈ U then
          mdp.rewardMeasure x₀.state x₀.action x₀.nextState V *
            mdp.mdpPathMeasure x₀.nextState (W₁ ×ˢ W₂)
        else 0 := by
    intro x₀
    rw [MeasureTheory.lintegral_map hmeas_sas (measurable_consPath x₀)]
    have hcons0 : ∀ tail : ℕ → MdpTransition S A, consPath x₀ tail 0 = x₀ := fun _ ↦ rfl
    have hcons_shift : ∀ tail : ℕ → MdpTransition S A,
        shiftPath (consPath x₀ tail) = tail := fun _ ↦ rfl
    by_cases hx₀ : x₀ ∈ U
    · simp only [hx₀, ↓reduceIte]
      have hind : ∀ tail : ℕ → MdpTransition S A,
          Set.indicator {sas : ℕ → MdpTransition S A | sas 0 ∈ U ∧ shiftPath sas ∈ W₁}
            (fun sas ↦ mdp.rewardMeasure (sas 0).state (sas 0).action (sas 0).nextState V *
              mdp.rewardChainKernel (shiftPath sas) W₂) (consPath x₀ tail) =
            mdp.rewardMeasure x₀.state x₀.action x₀.nextState V *
              Set.indicator W₁ (fun tail ↦ mdp.rewardChainKernel tail W₂) tail := by
        intro tail
        by_cases htail : tail ∈ W₁
        · simp [hcons0 tail, hcons_shift tail, hx₀, htail]
        · simp [hcons0 tail, hcons_shift tail, hx₀, htail]
      simp_rw [hind]
      rw [lintegral_const_mul _ ((mdp.rewardChainKernel.measurable_coe hW₂).indicator hW₁),
        mdpPathMeasure_def, Measure.compProd_apply (hW₁.prod hW₂)]
      congr 1
      refine lintegral_congr fun tail ↦ ?_
      by_cases htail : tail ∈ W₁
      · have hpre : Prod.mk tail ⁻¹' (W₁ ×ˢ W₂) = W₂ := by
          ext r
          simp [htail]
        simp [htail, hpre]
      · have hpre : Prod.mk tail ⁻¹' (W₁ ×ˢ W₂) = ∅ := by
          ext r
          simp [htail]
        simp [htail, hpre]
    · simp only [hx₀, ↓reduceIte]
      have hzero : ∀ tail : ℕ → MdpTransition S A,
          Set.indicator {sas : ℕ → MdpTransition S A | sas 0 ∈ U ∧ shiftPath sas ∈ W₁}
            (fun sas ↦ mdp.rewardMeasure (sas 0).state (sas 0).action (sas 0).nextState V *
              mdp.rewardChainKernel (shiftPath sas) W₂) (consPath x₀ tail) = 0 := by
        intro tail
        simp [hcons0 tail, hx₀]
      simp_rw [hzero, lintegral_zero]
  simp_rw [hstep_bind]
  rw [stepTransitionMeasure_def, lintegral_finset_sum_measure]
  dsimp only [rhsM]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [lintegral_finset_sum_measure]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_from_top)]
  simp only [smul_eq_mul, Measure.prod_prod, Measure.dirac_apply' _ hU, Set.indicator_apply,
    Pi.one_apply]
  split_ifs with hmem
  · simp
  · simp

/-- Almost sure summability of the absolute discounted reward series $\sum_{t=0}^\infty \gamma^t
|R^{(t)}|$ under the logarithmic moment condition `(A1)`. -/
theorem ae_summable_abs_returnRV (hlog : mdp.HasLogMoment) (s₀ : S) :
    ∀ᵐ ω ∂(mdp.mdpPathMeasure s₀), Summable (fun t : ℕ ↦ mdp.γ ^ t * |ω.2 t|) := by
  rw [hasLogMoment_iff] at hlog
  let q : ℝ := (mdp.γ + 1) / 2
  have hγq : mdp.γ < q := by dsimp [q]; linarith [mdp.γ_lt_one]
  have hq1 : q < 1 := by dsimp [q]; linarith [mdp.γ_lt_one]
  have hq0 : 0 ≤ q := by dsimp [q]; linarith [mdp.γ_pos]
  let δ : ℝ := Real.log (q / mdp.γ)
  have hq_div : 1 < q / mdp.γ := (one_lt_div mdp.γ_pos).mpr hγq
  have hδ : 0 < δ := Real.log_pos hq_div
  have hexpδ : Real.exp δ = q / mdp.γ := Real.exp_log (lt_trans zero_lt_one hq_div)
  have hγexpδ : mdp.γ * Real.exp δ = q := by
    rw [hexpδ, mul_div_cancel₀ _ mdp.γ_pos.ne']
  let bad : ℕ → Set ((ℕ → MdpTransition S A) × (ℕ → ℝ)) :=
    fun t ↦ {ω | δ * (t : ℝ) ≤ Real.log (max 1 |ω.2 t|)}
  have hbad_meas : ∀ t : ℕ, MeasurableSet (bad t) := fun t ↦
    measurableSet_le measurable_const
      ((Measurable.log (measurable_const.max continuous_abs.measurable)).comp
        ((measurable_pi_apply t).comp measurable_snd))
  let singleBad : ℕ → Set ℝ := fun t ↦ {x : ℝ | δ * (t : ℝ) ≤ Real.log (max 1 |x|)}
  have hsingle_meas : ∀ t : ℕ, MeasurableSet (singleBad t) := fun t ↦
    measurableSet_le measurable_const
      (Measurable.log (measurable_const.max continuous_abs.measurable))
  have hterm_le : ∀ t : ℕ,
      mdp.mdpPathMeasure s₀ (bad t) ≤
        ∑ k : MdpTransition S A, mdp.rewardMeasure k.state k.action k.nextState (singleBad t) := by
    intro t
    rw [mdpPathMeasure_def, Measure.compProd_apply (hbad_meas t)]
    have hsub : ∀ sas : ℕ → MdpTransition S A,
        mdp.rewardChainKernel sas (Prod.mk sas ⁻¹' bad t) =
          mdp.rewardMeasure (sas t).state (sas t).action (sas t).nextState (singleBad t) := by
      intro sas
      have hpre : Prod.mk sas ⁻¹' bad t = (fun r : ℕ → ℝ ↦ r t) ⁻¹' singleBad t := rfl
      rw [hpre, ← Measure.map_apply (measurable_pi_apply t) (hsingle_meas t),
        rewardChainKernel_apply, Measure.infinitePi_map_eval]
    simp_rw [hsub]
    calc
      ∫⁻ sas, mdp.rewardMeasure (sas t).state (sas t).action (sas t).nextState (singleBad t)
          ∂(mdp.stateChainMeasure s₀)
      _ ≤ ∫⁻ (_ : ℕ → MdpTransition S A),
            ∑ k : MdpTransition S A, mdp.rewardMeasure k.state k.action k.nextState (singleBad t)
            ∂(mdp.stateChainMeasure s₀) := by
          refine lintegral_mono fun sas ↦ ?_
          refine Finset.single_le_sum
            (f := fun k : MdpTransition S A ↦
              mdp.rewardMeasure k.state k.action k.nextState (singleBad t))
            (fun _ _ ↦ zero_le) (Finset.mem_univ (sas t))
      _ = ∑ k : MdpTransition S A, mdp.rewardMeasure k.state k.action k.nextState (singleBad t) :=
          by rw [lintegral_const, measure_univ, mul_one]
  have hsum_k_lt : ∀ k : MdpTransition S A,
      (∑' t : ℕ, mdp.rewardMeasure k.state k.action k.nextState (singleBad t)) < ∞ := by
    intro k
    have hind_meas : ∀ t : ℕ, Measurable (fun x : ℝ ↦ (singleBad t).indicator (1 : ℝ → ℝ≥0∞) x) :=
      fun t ↦ measurable_const.indicator (hsingle_meas t)
    have htsum_eq :
        (∑' t : ℕ, mdp.rewardMeasure k.state k.action k.nextState (singleBad t)) =
          ∫⁻ x : ℝ, ∑' t : ℕ, (singleBad t).indicator (1 : ℝ → ℝ≥0∞) x
            ∂(mdp.rewardMeasure k.state k.action k.nextState) := by
      simp_rw [← lintegral_indicator_one (hsingle_meas _)]
      exact (lintegral_tsum fun t ↦ (hind_meas t).aemeasurable).symm
    rw [htsum_eq]
    have hpt_le : ∀ x : ℝ,
        (∑' t : ℕ, (singleBad t).indicator (1 : ℝ → ℝ≥0∞) x) ≤
          ENNReal.ofReal (Real.log (max 1 |x|) / δ + 1) := by
      intro x
      let N : ℕ := Nat.floor (Real.log (max 1 |x|) / δ) + 1
      have hzero_above : ∀ t : ℕ, N ≤ t →
          (singleBad t).indicator (1 : ℝ → ℝ≥0∞) x = 0 := by
        intro t ht
        have ht' : (Nat.floor (Real.log (max 1 |x|) / δ) : ℝ) + 1 ≤ (t : ℝ) := by
          exact_mod_cast ht
        have hlt : Real.log (max 1 |x|) / δ < (t : ℝ) := by
          have hfloor := Nat.lt_floor_add_one (Real.log (max 1 |x|) / δ)
          exact lt_of_lt_of_le hfloor ht'
        have hnot : ¬ δ * (t : ℝ) ≤ Real.log (max 1 |x|) := by
          rw [not_le]
          calc Real.log (max 1 |x|) = δ * (Real.log (max 1 |x|) / δ) := by
                field_simp [hδ.ne']
            _ < δ * (t : ℝ) := mul_lt_mul_of_pos_left hlt hδ
        simp [singleBad, hnot]
      have hsum_fin : (∑' t : ℕ, (singleBad t).indicator (1 : ℝ → ℝ≥0∞) x) =
          ∑ t ∈ Finset.range N, (singleBad t).indicator (1 : ℝ → ℝ≥0∞) x := by
        refine tsum_eq_sum fun t ht ↦ ?_
        rw [Finset.mem_range, not_lt] at ht
        exact hzero_above t ht
      rw [hsum_fin]
      calc (∑ t ∈ Finset.range N, (singleBad t).indicator (1 : ℝ → ℝ≥0∞) x)
        _ ≤ ∑ _t ∈ Finset.range N, (1 : ℝ≥0∞) :=
            Finset.sum_le_sum fun t _ ↦ by
              by_cases h : x ∈ singleBad t
              · simp [h]
              · simp [h]
        _ = (N : ℝ≥0∞) := by simp
        _ = ENNReal.ofReal (N : ℝ) := by rw [ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (Real.log (max 1 |x|) / δ + 1) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hlog_nn : 0 ≤ Real.log (max 1 |x|) := Real.log_nonneg (le_max_left _ _)
            have hdiv_nn : 0 ≤ Real.log (max 1 |x|) / δ := div_nonneg hlog_nn hδ.le
            have hfl := Nat.floor_le hdiv_nn
            dsimp only [N]
            push_cast
            linarith
    have hint : Integrable (fun x : ℝ ↦ Real.log (max 1 |x|) / δ + 1)
        (mdp.rewardMeasure k.state k.action k.nextState) := by
      have hlogk := hlog k.state k.action k.nextState
      rw [rewardMeasure_def]
      exact (hlogk.div_const δ).add (integrable_const 1)
    have hlint_lt :
        (∫⁻ x : ℝ, ENNReal.ofReal (Real.log (max 1 |x|) / δ + 1)
          ∂(mdp.rewardMeasure k.state k.action k.nextState)) < ∞ := by
      have hnn : ∀ x : ℝ, 0 ≤ Real.log (max 1 |x|) / δ + 1 := fun x ↦
        add_nonneg (div_nonneg (Real.log_nonneg (le_max_left _ _)) hδ.le) zero_le_one
      have heq : (fun x : ℝ ↦ ENNReal.ofReal (Real.log (max 1 |x|) / δ + 1)) =
          fun x ↦ ‖Real.log (max 1 |x|) / δ + 1‖ₑ := by
        ext x
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn x)]
      rw [heq]
      exact hint.hasFiniteIntegral
    exact lt_of_le_of_lt (lintegral_mono hpt_le) hlint_lt
  have htsum_bad : (∑' t : ℕ, mdp.mdpPathMeasure s₀ (bad t)) ≠ ∞ := by
    have hle : (∑' t : ℕ, mdp.mdpPathMeasure s₀ (bad t)) ≤
        ∑ k : MdpTransition S A, ∑' t : ℕ,
          mdp.rewardMeasure k.state k.action k.nextState (singleBad t) := by
      calc (∑' t : ℕ, mdp.mdpPathMeasure s₀ (bad t))
        _ ≤ ∑' t : ℕ, ∑ k : MdpTransition S A,
              mdp.rewardMeasure k.state k.action k.nextState (singleBad t) :=
            tsum_le_tsum hterm_le
        _ = ∑ k : MdpTransition S A, ∑' t : ℕ,
              mdp.rewardMeasure k.state k.action k.nextState (singleBad t) :=
            Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)
    have hfin_rhs :
        (∑ k : MdpTransition S A, ∑' t : ℕ,
          mdp.rewardMeasure k.state k.action k.nextState (singleBad t)) < ∞ :=
      ENNReal.sum_lt_top.mpr fun k _ ↦ hsum_k_lt k
    exact (lt_of_le_of_lt hle hfin_rhs).ne
  have hlimsup : mdp.mdpPathMeasure s₀ (Filter.limsup bad atTop) = 0 :=
    MeasureTheory.measure_limsup_atTop_eq_zero htsum_bad
  have hae_not : ∀ᵐ ω ∂(mdp.mdpPathMeasure s₀), ω ∉ Filter.limsup bad atTop := by
    rw [ae_iff]
    simpa [Set.compl_def] using hlimsup
  filter_upwards [hae_not] with ω hω
  rw [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter] at hω
  simp only [Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq,
    not_forall, not_exists, not_le, bad] at hω
  rcases hω with ⟨N, hN⟩
  refine Summable.of_norm_bounded_eventually (g := fun t ↦ q ^ t)
    (summable_geometric_of_lt_one hq0 hq1) ?_
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
  refine ⟨N, fun t ht ↦ ?_⟩
  have hlt := hN t ht
  have hmax_pos : 0 < max 1 |ω.2 t| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hexp_lt : max 1 |ω.2 t| < Real.exp (δ * (t : ℝ)) := by
    rw [← Real.exp_log hmax_pos]
    exact Real.exp_lt_exp.mpr hlt
  have hpow_eq : Real.exp (δ * (t : ℝ)) = (Real.exp δ) ^ t := by
    rw [mul_comm δ _, Real.exp_nat_mul]
  have habs_le : |ω.2 t| ≤ (Real.exp δ) ^ t := by
    linarith [le_max_right 1 |ω.2 t|, hexp_lt, hpow_eq]
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg mdp.γ_nonneg _) (abs_nonneg _))]
  calc mdp.γ ^ t * |ω.2 t|
    _ ≤ mdp.γ ^ t * (Real.exp δ) ^ t :=
        mul_le_mul_of_nonneg_left habs_le (pow_nonneg mdp.γ_nonneg _)
    _ = (mdp.γ * Real.exp δ) ^ t := (mul_pow _ _ _).symm
    _ = q ^ t := by rw [hγexpδ]

/-- Almost sure summability of the discounted return series $\sum_{t=0}^\infty \gamma^t R^{(t)}$
under `(A1)`. -/
theorem ae_summable_returnRV (hlog : mdp.HasLogMoment) (s₀ : S) :
    ∀ᵐ ω ∂(mdp.mdpPathMeasure s₀), Summable (fun t : ℕ ↦ mdp.γ ^ t * ω.2 t) := by
  filter_upwards [mdp.ae_summable_abs_returnRV hlog s₀] with ω hω
  refine Summable.of_norm ?_
  have hnorm : (fun t : ℕ ↦ ‖mdp.γ ^ t * ω.2 t‖) = fun t ↦ mdp.γ ^ t * |ω.2 t| := by
    ext t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg mdp.γ_nonneg _)]
  rw [hnorm]
  exact hω

/-- Return random variable $G^*(\omega) = \sum_{t=0}^\infty \gamma^t R^{(t)}(\omega)$ on the MDP
trajectory space. -/
def returnRV (ω : (ℕ → MdpTransition S A) × (ℕ → ℝ)) : ℝ :=
  ∑' t : ℕ, mdp.γ ^ t * ω.2 t

lemma returnRV_def (ω : (ℕ → MdpTransition S A) × (ℕ → ℝ)) :
    mdp.returnRV ω = ∑' t : ℕ, mdp.γ ^ t * ω.2 t := by
  unfold returnRV
  rfl

lemma measurable_returnRV :
    Measurable (mdp.returnRV : (ℕ → MdpTransition S A) × (ℕ → ℝ) → ℝ) := by
  change Measurable (fun ω : (ℕ → MdpTransition S A) × (ℕ → ℝ) ↦ ∑' t : ℕ, mdp.γ ^ t * ω.2 t)
  exact Measurable.tsum fun t ↦
    measurable_const.mul ((measurable_pi_apply t).comp measurable_snd)

/-- State-conditional return distribution $\eta^*_s = \mathcal{L}(G^* \mid S^{(0)} = s)$
as a family in `ProbabilityMeasure ℝ`. -/
def returnDist (s₀ : S) : ProbabilityMeasure ℝ :=
  ⟨(mdp.mdpPathMeasure s₀).map mdp.returnRV,
    ⟨by rw [Measure.map_apply mdp.measurable_returnRV MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩⟩

lemma returnDist_def (s₀ : S) :
    (mdp.returnDist s₀ : Measure ℝ) = (mdp.mdpPathMeasure s₀).map mdp.returnRV := by
  unfold returnDist
  rfl

/-- Compatibility between `fullMdpMeasure` conditioned on $\{S^{(0)} = s₀\}$ and `returnDist s₀`.
-/
theorem cond_fullMdpMeasure_returnRV [Nonempty S] (s₀ : S) {B : Set ℝ} (hB : MeasurableSet B) :
    mdp.fullMdpMeasure {ω | (ω.1 0).state = s₀} = (Fintype.card S : ℝ≥0∞)⁻¹ ∧
      mdp.fullMdpMeasure {ω | (ω.1 0).state = s₀ ∧ mdp.returnRV ω ∈ B} /
          mdp.fullMdpMeasure {ω | (ω.1 0).state = s₀} =
        (mdp.returnDist s₀ : Measure ℝ) B := by
  classical
  have hstate_full :
      mdp.fullStateChainMeasure =
        ((Fintype.card S : ℝ≥0∞)⁻¹) • ∑ s : S, mdp.stateChainMeasure s := by
    rw [fullStateChainMeasure, Kernel.trajMeasure]
    let e := (MeasurableEquiv.piUnique
      (fun _ : Finset.Iic 0 ↦ MdpTransition S A)).symm
    have he : Measurable e := (MeasurableEquiv.piUnique _).symm.measurable
    have hmap_u :
        Measure.map e mdp.uniformStepTransitionMeasure =
          ((Fintype.card S : ℝ≥0∞)⁻¹) • ∑ s : S, Measure.map e (mdp.stepTransitionMeasure s) := by
      ext D hD
      rw [Measure.map_apply he hD, uniformStepTransitionMeasure]
      simp [Measure.map_apply he hD]
    ext C hC
    rw [hmap_u,
      Measure.bind_apply hC (Kernel.traj mdp.stepTransitionKernel 0).measurable.aemeasurable,
      lintegral_smul_measure, lintegral_finset_sum_measure]
    simp only [smul_apply, sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [stateChainMeasure, Kernel.trajMeasure,
      Measure.bind_apply hC (Kernel.traj mdp.stepTransitionKernel 0).measurable.aemeasurable]
  have hfull_eq :
      mdp.fullMdpMeasure =
        ((Fintype.card S : ℝ≥0∞)⁻¹) • ∑ s : S, mdp.mdpPathMeasure s := by
    rw [fullMdpMeasure_def, hstate_full]
    ext C hC
    rw [Measure.compProd_apply hC, lintegral_smul_measure, lintegral_finset_sum_measure]
    simp only [smul_apply, sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [mdpPathMeasure_def, Measure.compProd_apply hC]
  have hae_s : ∀ s : S,
      mdp.mdpPathMeasure s {ω | (ω.1 0).state ≠ s} = 0 := by
    intro s
    have hm_set : MeasurableSet {ω : (ℕ → MdpTransition S A) × (ℕ → ℝ) | (ω.1 0).state ≠ s} :=
      (MeasurableSet.of_discrete : MeasurableSet {t : MdpTransition S A | t.state ≠ s}).preimage
        ((measurable_pi_apply 0).comp measurable_fst)
    rw [mdpPathMeasure_def, Measure.compProd_apply hm_set]
    let f_ind : MdpTransition S A → ℝ≥0∞ := fun t ↦ if t.state ≠ s then 1 else 0
    have hf_meas : Measurable (fun sas : ℕ → MdpTransition S A ↦ f_ind (sas 0)) :=
      (measurable_from_top : Measurable f_ind).comp (measurable_pi_apply 0)
    have hzero : ∀ sas : ℕ → MdpTransition S A,
        mdp.rewardChainKernel sas (Prod.mk sas ⁻¹' {ω | (ω.1 0).state ≠ s}) =
          f_ind (sas 0) := by
      intro sas
      dsimp only [f_ind]
      by_cases hne : (sas 0).state ≠ s
      · have hpre : Prod.mk sas ⁻¹' {ω : (ℕ → MdpTransition S A) × (ℕ → ℝ) | (ω.1 0).state ≠ s} =
            Set.univ := by
          ext r
          simp [hne]
        rw [hpre, measure_univ]
        simp [hne]
      · have hpre : Prod.mk sas ⁻¹' {ω : (ℕ → MdpTransition S A) × (ℕ → ℝ) | (ω.1 0).state ≠ s} =
            ∅ := by
          ext r
          simp [hne]
        rw [hpre, measure_empty]
        simp [hne]
    simp_rw [hzero]
    rw [mdp.stateChainMeasure_eq_bind s,
      Measure.lintegral_bind (measurable_from_top : Measurable fun x₀ : MdpTransition S A ↦
        (mdp.stateChainMeasure x₀.nextState).map (consPath x₀)).aemeasurable
        hf_meas.aemeasurable]
    have hinner0 : ∀ x₀ : MdpTransition S A,
        (∫⁻ sas, f_ind (sas 0)
            ∂((mdp.stateChainMeasure x₀.nextState).map (consPath x₀))) = f_ind x₀ := by
      intro x₀
      rw [MeasureTheory.lintegral_map hf_meas (measurable_consPath x₀)]
      have h0 : ∀ tail : ℕ → MdpTransition S A, consPath x₀ tail 0 = x₀ := fun _ ↦ rfl
      simp_rw [h0, lintegral_const, measure_univ, mul_one]
    simp_rw [hinner0]
    rw [stepTransitionMeasure_def, lintegral_finset_sum_measure]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [lintegral_finset_sum_measure]
    refine Finset.sum_eq_zero fun s' _ ↦ ?_
    rw [lintegral_smul_measure, lintegral_dirac' _ measurable_from_top]
    simp [f_ind]
  have hpart : ∀ (E : Set ((ℕ → MdpTransition S A) × (ℕ → ℝ))) (s : S),
      E ⊆ {ω | (ω.1 0).state = s₀} →
      s ≠ s₀ →
      mdp.mdpPathMeasure s E = 0 := by
    intro E s hsub hs
    refine measure_mono_null (fun ω hω ↦ ?_) (hae_s s)
    intro heq
    exact hs (heq.symm.trans (hsub hω))
  have hS0 : mdp.fullMdpMeasure {ω | (ω.1 0).state = s₀} = (Fintype.card S : ℝ≥0∞)⁻¹ := by
    rw [hfull_eq, smul_apply, sum_apply, smul_eq_mul]
    rw [Finset.sum_eq_single s₀]
    · have h1 : mdp.mdpPathMeasure s₀ {ω | (ω.1 0).state = s₀} = 1 := by
        have hcomp := measure_compl
          (s := {ω : (ℕ → MdpTransition S A) × (ℕ → ℝ) | (ω.1 0).state ≠ s₀})
          ((MeasurableSet.of_discrete :
              MeasurableSet {t : MdpTransition S A | t.state ≠ s₀}).preimage
            ((measurable_pi_apply 0).comp measurable_fst))
          (measure_ne_top (mdp.mdpPathMeasure s₀) _)
        rw [hae_s s₀, measure_univ] at hcomp
        have heq_set : ({ω : (ℕ → MdpTransition S A) × (ℕ → ℝ) | (ω.1 0).state ≠ s₀})ᶜ =
            {ω | (ω.1 0).state = s₀} := by
          ext ω
          simp
        rw [heq_set] at hcomp
        simpa using hcomp
      rw [h1, mul_one]
    · intro s _ hs
      exact hpart _ s (fun _ h ↦ h) hs
    · intro h
      exact absurd (Finset.mem_univ s₀) h
  refine ⟨hS0, ?_⟩
  have hnum : mdp.fullMdpMeasure {ω | (ω.1 0).state = s₀ ∧ mdp.returnRV ω ∈ B} =
      (Fintype.card S : ℝ≥0∞)⁻¹ * mdp.mdpPathMeasure s₀ (mdp.returnRV ⁻¹' B) := by
    rw [hfull_eq, smul_apply, sum_apply, smul_eq_mul]
    rw [Finset.sum_eq_single s₀]
    · congr 1
      have hm_inter : mdp.mdpPathMeasure s₀ {ω | (ω.1 0).state = s₀ ∧ mdp.returnRV ω ∈ B} =
          mdp.mdpPathMeasure s₀ (mdp.returnRV ⁻¹' B) := by
        refine le_antisymm (measure_mono fun ω hω ↦ hω.2) ?_
        calc mdp.mdpPathMeasure s₀ (mdp.returnRV ⁻¹' B)
          _ ≤ mdp.mdpPathMeasure s₀
                ({ω | (ω.1 0).state = s₀ ∧ mdp.returnRV ω ∈ B} ∪ {ω | (ω.1 0).state ≠ s₀}) :=
              measure_mono fun ω hω ↦ by
                by_cases hs : (ω.1 0).state = s₀
                · exact Or.inl ⟨hs, hω⟩
                · exact Or.inr hs
          _ ≤ mdp.mdpPathMeasure s₀ {ω | (ω.1 0).state = s₀ ∧ mdp.returnRV ω ∈ B} +
                mdp.mdpPathMeasure s₀ {ω | (ω.1 0).state ≠ s₀} := measure_union_le _ _
          _ = mdp.mdpPathMeasure s₀ {ω | (ω.1 0).state = s₀ ∧ mdp.returnRV ω ∈ B} := by
              rw [hae_s s₀, add_zero]
      exact hm_inter
    · intro s _ hs
      exact hpart _ s (fun _ h ↦ h.1) hs
    · intro h
      exact absurd (Finset.mem_univ s₀) h
  have hc0 : (Fintype.card S : ℝ≥0∞)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hctop : (Fintype.card S : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [hnum, hS0, div_eq_mul_inv, mul_assoc, mul_comm (mdp.mdpPathMeasure s₀ _), ← mul_assoc,
    ENNReal.mul_inv_cancel hc0 hctop, one_mul, returnDist_def,
    Measure.map_apply mdp.measurable_returnRV hB]

end Trajectory

end DistributionalMDP

end Papers.arxiv_2407_14175
