module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Verleijsdonk, Collin Drent, Stella
   Kapodistria, Willem van Jaarsveld, "Maintenance Optimization for Asset Networks with Unknown
   Degradation Parameters", arXiv:2410.18246v3, https://arxiv.org/abs/2410.18246. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18246.UnderlyingMDPOpt
public import Papers.arxiv_2410_18246.BayesianUpdate

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import TauCeti.Probability.Distributions.Beta.Measurability
import TauCeti.Probability.Distributions.Gamma.Measurability
import TauCeti.Probability.Distributions.Geometric.Measurability
import TauCeti.Probability.Kernel.ProbabilityMeasure

/-!
# Bayesian MDP Formulation, Control-Limit Heuristics, and DCL Feature Representations

Formalizes the Bayesian Markov decision process (BMDP) under information level $\mathbf{L}_1$,
the two-threshold and reactive control-limit heuristics with $\mathbf{L}_2$-vs-$\mathbf{L}_1$
dominance bounds, heuristic-restricted action sets, sequential deep controlled learning (DCL)
action selection, and the feature vectors $f_1^{\mathbf{L}_2}$, $f_2^{\mathbf{L}_1}$, and
$f_3^{\mathbf{L}_1}$ from Sections 3.2, 3.4, and 4 of `arXiv:2410.18246v3` (2026-04-20 revision),
under standard Lean axioms.

## Main declarations

* `BMDPState`, `bmdpMachineActionSet`, `bmdpActionSet`, `bmdpCost`, `bmdpPostActionState`,
  `seqBMDPPostActionState`, `seqBMDPPostActionState_eq`: BMDP state space, feasible actions,
  costs, and permutation-invariant Stage 1 deterministic reset.
* `bmdpMachineDegradationKernel`, `bmdpStepKernel`, `bmdpTransitionKernel`, `BMDPPolicy`,
  `IsAdmissibleBMDPPolicy`, `bmdpTrajMeasure`, `bmdpFiniteHorizonCost`, `bmdpDiscountedCost`,
  `tendsto_bmdpFiniteHorizonCost`, `compoundPoissonJointKernel`, `compoundPoissonPosteriorKernel`,
  `gammaBetaBeliefKernel`, `geomUnitShockKernel`, `gammaBetaGeomPredKernel`: Stage 2 predictive
  kernels, Gamma–Beta–geometric instantiation, trajectory measure, and discounted BMDP objective.
* `twoThresholdAction`, `reactiveAction`, `twoThresholdAction_eq_reactiveAction`,
  `twoThresholdAction_mono`, `liftDegPolicy`, `twoThresholdPolicy`, `reactivePolicy`,
  `mdpOptimalValue_le_twoThresholdPolicy_cost`, `mdpOptimalValue_le_reactivePolicy_cost`:
  two-threshold and reactive heuristics and full-information dominance bounds.
* `restrictedMachineActionSet`, `restrictedNetworkActionSet`, `dclAssetDecision`,
  `dclSequentialAction`, `opmOpportunityIndicator`, `fullInfoFeatureVec`, `openLoopFeatureVec`,
  `paperOpenLoopFeatureVec`, `geomOpenLoopFeatureVec`, `bmdpFeatureVec`,
  `openLoopFeatureVec_eq_fullInfoFeatureVec`: restricted action sets, sequential DCL rule, and
  exact-dimension feature vectors with open-loop substitution identity.

## Source correspondence

* `3_model_formulation.tex` (Section 3.2, lines 31–46; Section 3.4, lines 115–121) and
  `4_heuristics.tex` (lines 1–82).

## Formalization notes

`gammaBetaBeliefKernel` uses the exact repaired Beta–geometric posterior `Beta(a + k, b + x)`
rather than the swapped hyperparameters `(a + x, b + k)` written in
`3_model_formulation.tex:108–115`, and both the paper's formula (`paperOpenLoopFeatureVec`) and
the exact posterior mean (`geomOpenLoopFeatureVec`) are provided for Eq. (9)
(`4_heuristics.tex:66`). See `README.md#formalization-notes` for details and counterexample.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology Papers.arxiv_2410_18246

namespace Papers.arxiv_2410_18246

/-! ### BMDP State Space, Actions, Costs, and Stage 1 Resets -/

section BMDPModel

variable {M : ℕ}

/-- BMDP state space for `M` assets: each asset `m` records `(x_m, k_m, t_m)`. -/
abbrev BMDPState (M : ℕ) : Type := Fin M → ℝ × ℕ × ℝ

/-- State-dependent feasible action set for asset `m` in BMDP state `h`. -/
noncomputable def bmdpMachineActionSet (ξ : Fin M → ℝ) (h : BMDPState M) (m : Fin M) : Set Bool :=
  if (h m).1 < ξ m then Set.univ else {true}

/-- Equational unfolding of `bmdpMachineActionSet`. -/
theorem bmdpMachineActionSet_def (ξ : Fin M → ℝ) (h : BMDPState M) (m : Fin M) :
    bmdpMachineActionSet ξ h m = if (h m).1 < ξ m then Set.univ else {true} := by rfl

/-- Membership characterization for `bmdpMachineActionSet`. -/
@[simp, grind =] theorem mem_bmdpMachineActionSet_iff {ξ : Fin M → ℝ} {h : BMDPState M}
    {m : Fin M} {b : Bool} : b ∈ bmdpMachineActionSet ξ h m ↔ (ξ m ≤ (h m).1 → b = true) := by
  rw [bmdpMachineActionSet_def]; split_ifs with hlt
  · simp [not_le.mpr hlt]
  · simp [not_lt.mp hlt]

/-- Joint state-dependent feasible action set for the `M`-asset BMDP. -/
def bmdpActionSet (ξ : Fin M → ℝ) (h : BMDPState M) : Set (Fin M → Bool) :=
  {a | ∀ m, ξ m ≤ (h m).1 → a m = true}

/-- Equational unfolding of `bmdpActionSet`. -/
theorem bmdpActionSet_def (ξ : Fin M → ℝ) (h : BMDPState M) :
    bmdpActionSet ξ h = {a | ∀ m, ξ m ≤ (h m).1 → a m = true} := by rfl

/-- Membership characterization for `bmdpActionSet`. -/
@[simp, grind =] theorem mem_bmdpActionSet_iff {ξ : Fin M → ℝ} {h : BMDPState M}
    {a : Fin M → Bool} : a ∈ bmdpActionSet ξ h ↔ ∀ m, ξ m ≤ (h m).1 → a m = true := by rfl

/-- Coordinatewise product form `bmdpActionSet ξ h = Set.univ.pi (bmdpMachineActionSet ξ h)`. -/
theorem bmdpActionSet_eq_pi (ξ : Fin M → ℝ) (h : BMDPState M) :
    bmdpActionSet ξ h = Set.univ.pi (bmdpMachineActionSet ξ h) := by ext a; simp

section BMDPCost

variable (ξ cPM cCM : Fin M → ℝ) (cST : ℝ)

/-- One-epoch BMDP network maintenance and setup cost. -/
noncomputable def bmdpCost (h : BMDPState M) (a : Fin M → Bool) : ℝ :=
  (if ∃ m, a m = true then cST else 0) +
    ∑ m : Fin M, if a m = true then (if ξ m ≤ (h m).1 then cCM m else cPM m) else 0

/-- Equational unfolding of `bmdpCost`. -/
theorem bmdpCost_def : bmdpCost ξ cPM cCM cST = fun h a ↦ (if ∃ m, a m = true then cST else 0) +
    ∑ m : Fin M, if a m = true then (if ξ m ≤ (h m).1 then cCM m else cPM m) else 0 := by rfl

/-- Pointwise evaluation of `bmdpCost`. -/
@[simp, grind =] theorem bmdpCost_apply (h : BMDPState M) (a : Fin M → Bool) :
    bmdpCost ξ cPM cCM cST h a = (if ∃ m, a m = true then cST else 0) +
      ∑ m : Fin M, if a m = true then (if ξ m ≤ (h m).1 then cCM m else cPM m) else 0 := by rfl

/-- Borel measurability of `h ↦ bmdpCost ξ cPM cCM cST h a` for fixed `a`. -/
@[fun_prop] theorem measurable_bmdpCost (a : Fin M → Bool) :
    Measurable (fun h : BMDPState M ↦ bmdpCost ξ cPM cCM cST h a) := by
  classical
  refine measurable_const.add (Finset.measurable_sum Finset.univ fun m _ ↦ ?_)
  by_cases ha : a m = true
  · simp only [ha, ↓reduceIte]
    have hset : MeasurableSet ((fun h : BMDPState M ↦ (h m).1) ⁻¹' Set.Ici (ξ m)) :=
      measurableSet_Ici.preimage (measurable_fst.comp (measurable_pi_apply m))
    exact Measurable.ite hset measurable_const measurable_const
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]; exact measurable_const

/-- Joint Borel measurability of `(h, a) ↦ bmdpCost ξ cPM cCM cST h a`. -/
@[fun_prop] theorem measurable_bmdpCost_uncurry :
    Measurable (Function.uncurry (bmdpCost ξ cPM cCM cST)) := by
  have heq : Function.uncurry (bmdpCost ξ cPM cCM cST) = fun p : BMDPState M × (Fin M → Bool) ↦
      ∑ a₀ : Fin M → Bool, if p.2 = a₀ then bmdpCost ξ cPM cCM cST p.1 a₀ else 0 := by
    ext ⟨h, a⟩; simp
  rw [heq]; exact Finset.measurable_sum Finset.univ fun a₀ _ ↦ Measurable.ite
    ((measurableSet_singleton a₀).preimage measurable_snd)
    ((measurable_bmdpCost ξ cPM cCM cST a₀).comp measurable_fst) measurable_const

/-- Uniform absolute bound on `bmdpCost` across all BMDP states and actions. -/
theorem abs_bmdpCost_le (h : BMDPState M) (a : Fin M → Bool) :
    |bmdpCost ξ cPM cCM cST h a| ≤ |cST| + ∑ m : Fin M, max |cPM m| |cCM m| := by
  refine (abs_add_le _ _).trans (add_le_add (by split_ifs <;> simp) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  split_ifs <;> first | exact le_max_right _ _ | exact le_max_left _ _ | simp

/-- Nonnegativity of `bmdpCost` under nonnegative setup, preventive, and corrective costs. -/
theorem bmdpCost_nonneg {ξ cPM cCM : Fin M → ℝ} {cST : ℝ}
    (hcST : 0 ≤ cST) (hcPM : ∀ m, 0 ≤ cPM m) (hcCM : ∀ m, 0 ≤ cCM m)
    (h : BMDPState M) (a : Fin M → Bool) : 0 ≤ bmdpCost ξ cPM cCM cST h a := by
  refine add_nonneg (by split_ifs <;> linarith) (Finset.sum_nonneg fun m _ ↦ ?_)
  split_ifs <;> first | exact hcCM m | exact hcPM m | exact le_rfl

end BMDPCost

/-- Stage 1 deterministic BMDP reset: maintained assets reset `(x_m, k_m, t_m)` to `(0, 0, 0)`. -/
def bmdpPostActionState (h : BMDPState M) (a : Fin M → Bool) : BMDPState M :=
  fun m ↦ if a m = true then (0, 0, 0) else h m

/-- Equational unfolding of `bmdpPostActionState`. -/
theorem bmdpPostActionState_def :
    @bmdpPostActionState M = fun h a m ↦ if a m = true then (0, 0, 0) else h m := by rfl

/-- Pointwise evaluation of `bmdpPostActionState`. -/
@[simp, grind =] theorem bmdpPostActionState_apply (h : BMDPState M) (a : Fin M → Bool)
    (m : Fin M) : bmdpPostActionState h a m = if a m = true then (0, 0, 0) else h m := by rfl

/-- Borel measurability of `h ↦ bmdpPostActionState h a`. -/
@[fun_prop] theorem measurable_bmdpPostActionState (a : Fin M → Bool) :
    Measurable (fun h : BMDPState M ↦ bmdpPostActionState h a) := by
  rw [measurable_pi_iff]; intro m; cases ha : a m
  · simpa [bmdpPostActionState_apply, ha] using measurable_pi_apply m
  · simp [bmdpPostActionState_apply, ha]

/-- Sequential Stage 1 BMDP state after processing the first `k` assets along permutation `σ`. -/
def seqBMDPPostActionPrefix (h : BMDPState M) (σ : Equiv.Perm (Fin M)) (a : Fin M → Bool) :
    ℕ → BMDPState M
  | 0 => h
  | k + 1 => if hk : k < M then
      let prev := seqBMDPPostActionPrefix h σ a k
      let m := σ ⟨k, hk⟩
      Function.update prev m (if a m = true then (0, 0, 0) else prev m)
    else seqBMDPPostActionPrefix h σ a k

/-- Full sequential Stage 1 BMDP post-action state along permutation `σ : Equiv.Perm (Fin M)`. -/
def seqBMDPPostActionState (h : BMDPState M) (σ : Equiv.Perm (Fin M)) (a : Fin M → Bool) :
    BMDPState M := seqBMDPPostActionPrefix h σ a M

private lemma seqBMDPPostActionPrefix_apply (h : BMDPState M) (σ : Equiv.Perm (Fin M))
    (a : Fin M → Bool) : ∀ k ≤ M, ∀ m : Fin M, seqBMDPPostActionPrefix h σ a k m =
      if (σ.symm m).1 < k then (if a m = true then (0, 0, 0) else h m) else h m
  | 0, _, m => by simp [seqBMDPPostActionPrefix]
  | k + 1, hkM, m => by
    have hk : k < M := Nat.lt_of_succ_le hkM
    change (if hk' : k < M then Function.update (seqBMDPPostActionPrefix h σ a k) (σ ⟨k, hk'⟩)
        (if a (σ ⟨k, hk'⟩) = true then (0, 0, 0) else seqBMDPPostActionPrefix h σ a k (σ ⟨k, hk'⟩))
      else seqBMDPPostActionPrefix h σ a k) m = _
    simp only [hk, ↓reduceDIte]
    by_cases hm : m = σ ⟨k, hk⟩
    · subst hm; simp [seqBMDPPostActionPrefix_apply h σ a k hk.le (σ ⟨k, hk⟩)]
    · have hne : (σ.symm m).1 ≠ k := fun heq ↦ hm (by
        simpa [eq_comm] using congrArg σ (Fin.ext heq : σ.symm m = ⟨k, hk⟩))
      have hlt : (σ.symm m).1 < k + 1 ↔ (σ.symm m).1 < k :=
        ⟨fun h ↦ Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hne, Nat.lt_succ_of_lt⟩
      simp only [Function.update_of_ne hm, seqBMDPPostActionPrefix_apply h σ a k hk.le m, hlt]

/-- Exact permutation invariance of Stage 1 deterministic BMDP resets. -/
@[simp, grind =] theorem seqBMDPPostActionState_eq (h : BMDPState M) (σ : Equiv.Perm (Fin M))
    (a : Fin M → Bool) : seqBMDPPostActionState h σ a = bmdpPostActionState h a := by
  funext m
  simp [seqBMDPPostActionState, seqBMDPPostActionPrefix_apply h σ a M le_rfl m, (σ.symm m).2]

/-! ### Stage 2 Bayesian Predictive Kernel and BMDP Trajectory Objective -/

section BMDPKernels

variable (predInc : ∀ _ : Fin M, Kernel (ℝ × ℕ × ℝ) (ℝ × ℕ)) [∀ m, IsMarkovKernel (predInc m)]

/-- Single-asset Stage 2 BMDP degradation kernel mapping `(x, k, t)` to `(x + Z, k + K, t + 1)`. -/
noncomputable def bmdpMachineDegradationKernel (κ : Kernel (ℝ × ℕ × ℝ) (ℝ × ℕ))
    [IsMarkovKernel κ] : Kernel (ℝ × ℕ × ℝ) (ℝ × ℕ × ℝ) where
  toFun s := (κ s).map (fun p : ℝ × ℕ ↦ (s.1 + p.1, s.2.1 + p.2, s.2.2 + 1))
  measurable' := by
    let f : (ℝ × ℕ × ℝ) × (ℝ × ℕ) → ℝ × ℕ × ℝ :=
      fun q ↦ (q.1.1 + q.2.1, q.1.2.1 + q.2.2, q.1.2.2 + 1)
    have hf : Measurable f :=
      ((measurable_fst.comp measurable_fst).add (measurable_fst.comp measurable_snd)).prodMk
        (((measurable_fst.comp (measurable_snd.comp measurable_fst)).add
          (measurable_snd.comp measurable_snd)).prodMk
          ((measurable_snd.comp (measurable_snd.comp measurable_fst)).add measurable_const))
    have heq : (fun s : ℝ × ℕ × ℝ ↦
        (κ s).map (fun p : ℝ × ℕ ↦ (s.1 + p.1, s.2.1 + p.2, s.2.2 + 1))) =
        ((Kernel.id ×ₖ κ).map f) := by
      funext s; rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
        Measure.map_map hf measurable_prodMk_left]; rfl
    rw [heq]; exact ((Kernel.id ×ₖ κ).map f).measurable

/-- Pointwise evaluation of `bmdpMachineDegradationKernel`. -/
@[simp, grind =] theorem bmdpMachineDegradationKernel_apply (κ : Kernel (ℝ × ℕ × ℝ) (ℝ × ℕ))
    [IsMarkovKernel κ] (s : ℝ × ℕ × ℝ) : bmdpMachineDegradationKernel κ s =
      (κ s).map (fun p : ℝ × ℕ ↦ (s.1 + p.1, s.2.1 + p.2, s.2.2 + 1)) := by rfl

/-- `bmdpMachineDegradationKernel κ` is a Markov kernel whenever `κ` is Markov. -/
instance instIsMarkovKernelBmdpMachineDegradationKernel (κ : Kernel (ℝ × ℕ × ℝ) (ℝ × ℕ))
    [IsMarkovKernel κ] : IsMarkovKernel (bmdpMachineDegradationKernel κ) :=
  ⟨fun _ ↦ (Measure.isProbabilityMeasure_map_iff
    ((measurable_const.add measurable_fst).prodMk
      ((measurable_const.add measurable_snd).prodMk measurable_const)).aemeasurable).mpr
    inferInstance⟩

/-- One-epoch BMDP network transition kernel composing Stage 1 resets with independent Stage 2
degradation. -/
noncomputable def bmdpStepKernel (a : Fin M → Bool) : Kernel (BMDPState M) (BMDPState M) :=
  (piMarkovKernel fun m ↦ (bmdpMachineDegradationKernel (predInc m)).comap
      (fun h : BMDPState M ↦ h m) (measurable_pi_apply m)).comap
    (fun h ↦ bmdpPostActionState h a) (measurable_bmdpPostActionState a)

/-- Pointwise product evaluation of `bmdpStepKernel`. -/
@[simp, grind =] theorem bmdpStepKernel_apply (a : Fin M → Bool) (h : BMDPState M) :
    bmdpStepKernel predInc a h =
      Measure.pi (fun m ↦ bmdpMachineDegradationKernel (predInc m) (bmdpPostActionState h a m)) :=
  by simp [bmdpStepKernel]

/-- `bmdpStepKernel predInc a` is a Markov kernel. -/
instance instIsMarkovKernelBmdpStepKernel (a : Fin M → Bool) :
    IsMarkovKernel (bmdpStepKernel predInc a) := by unfold bmdpStepKernel; infer_instance

/-- Joint state-action BMDP transition kernel `(h, a) ↦ bmdpStepKernel predInc a h`. -/
noncomputable def bmdpTransitionKernel : Kernel (BMDPState M × (Fin M → Bool)) (BMDPState M) where
  toFun p := bmdpStepKernel predInc p.2 p.1
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun p : BMDPState M × (Fin M → Bool) ↦ bmdpStepKernel predInc p.2 p.1 s) =
        fun p ↦ ∑ a₀ : Fin M → Bool,
          if p.2 = a₀ then bmdpStepKernel predInc a₀ p.1 s else 0 := by funext ⟨h, a⟩; simp
    rw [heq]; exact Finset.measurable_sum Finset.univ fun a₀ _ ↦ Measurable.ite
      ((measurableSet_singleton a₀).preimage measurable_snd)
      ((Kernel.measurable_coe (bmdpStepKernel predInc a₀) hs).comp measurable_fst) measurable_const

/-- Pointwise evaluation of `bmdpTransitionKernel`. -/
@[simp, grind =] theorem bmdpTransitionKernel_apply (p : BMDPState M × (Fin M → Bool)) :
    bmdpTransitionKernel predInc p = bmdpStepKernel predInc p.2 p.1 := by rfl

/-- `bmdpTransitionKernel predInc` is a Markov kernel. -/
instance instIsMarkovKernelBmdpTransitionKernel :
    IsMarkovKernel (bmdpTransitionKernel predInc) :=
  ⟨fun p ↦ by rw [bmdpTransitionKernel_apply]; infer_instance⟩

/-- Nonstationary randomized BMDP policy under information level $\mathbf{L}_1$. -/
abbrev BMDPPolicy (M : ℕ) : Type := ℕ → Kernel (BMDPState M) (Fin M → Bool)

/-- Admissibility of a BMDP policy: each epoch kernel puts zero mass outside `bmdpActionSet`. -/
def IsAdmissibleBMDPPolicy (ξ : Fin M → ℝ) (π : BMDPPolicy M) : Prop :=
  (∀ t, IsMarkovKernel (π t)) ∧ ∀ t h, π t h (bmdpActionSet ξ h)ᶜ = 0

/-- Characterization of `IsAdmissibleBMDPPolicy`. -/
@[simp, grind =] theorem isAdmissibleBMDPPolicy_iff {ξ : Fin M → ℝ} {π : BMDPPolicy M} :
    IsAdmissibleBMDPPolicy ξ π ↔
      ((∀ t, IsMarkovKernel (π t)) ∧ ∀ t h, π t h (bmdpActionSet ξ h)ᶜ = 0) := by rfl

/-- Every epoch decision rule of an admissible BMDP policy is a Markov kernel. -/
theorem IsAdmissibleBMDPPolicy.isMarkovKernel {ξ : Fin M → ℝ} {π : BMDPPolicy M}
    (hπ : IsAdmissibleBMDPPolicy ξ π) (t : ℕ) : IsMarkovKernel (π t) :=
  (isAdmissibleBMDPPolicy_iff.mp hπ).1 t

/-- Stationary deterministic BMDP policy induced by a Borel-measurable selector `d`. -/
noncomputable def stationaryBMDPPolicy (d : BMDPState M → (Fin M → Bool)) (hd : Measurable d) :
    BMDPPolicy M := fun _ ↦ Kernel.deterministic d hd

/-- Pointwise evaluation of `stationaryBMDPPolicy`. -/
@[simp, grind =] theorem stationaryBMDPPolicy_apply (d : BMDPState M → (Fin M → Bool))
    (hd : Measurable d) (t : ℕ) (h : BMDPState M) :
    stationaryBMDPPolicy d hd t h = Measure.dirac (d h) := by rfl

/-- A stationary deterministic BMDP policy is admissible whenever `d h ∈ bmdpActionSet ξ h`. -/
theorem isAdmissibleBMDPPolicy_stationary {ξ : Fin M → ℝ} {d : BMDPState M → (Fin M → Bool)}
    (hd : Measurable d) (hmem : ∀ h, d h ∈ bmdpActionSet ξ h) :
    IsAdmissibleBMDPPolicy ξ (stationaryBMDPPolicy d hd) := by
  refine ⟨fun _ ↦ inferInstanceAs (IsMarkovKernel (Kernel.deterministic d hd)), fun _ h ↦ ?_⟩
  rw [stationaryBMDPPolicy_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete]; simp [hmem h]

private noncomputable def bmdpTrajStepKernel (π : BMDPPolicy M) (t : ℕ) :
    Kernel (Π _ : Finset.Iic t, BMDPState M × (Fin M → Bool)) (BMDPState M × (Fin M → Bool)) :=
  ((Kernel.id ×ₖ π (t + 1)) ∘ₖ bmdpTransitionKernel predInc).comap
    (fun hist ↦ hist ⟨t, Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply (⟨t, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic t))

private lemma isMarkov_bmdpTrajStep (π : BMDPPolicy M) (hπ : ∀ t, IsMarkovKernel (π t)) (t : ℕ) :
    IsMarkovKernel (bmdpTrajStepKernel predInc π t) := by
  let _ := hπ (t + 1); unfold bmdpTrajStepKernel; infer_instance

/-- Ionescu–Tulcea trajectory probability measure for the BMDP initialized at `h₀` under `π`. -/
noncomputable def bmdpTrajMeasure (π : BMDPPolicy M) (hπ : ∀ t, IsMarkovKernel (π t))
    (h₀ : BMDPState M) : Measure (ℕ → BMDPState M × (Fin M → Bool)) :=
  let _ := hπ; let _ := isMarkov_bmdpTrajStep predInc π hπ
  Kernel.trajMeasure ((Measure.dirac h₀) ⊗ₘ π 0) (bmdpTrajStepKernel predInc π)

/-- `bmdpTrajMeasure` is a probability measure. -/
instance instIsProbabilityMeasureBmdpTrajMeasure (π : BMDPPolicy M)
    (hπ : ∀ t, IsMarkovKernel (π t)) (h₀ : BMDPState M) :
    IsProbabilityMeasure (bmdpTrajMeasure predInc π hπ h₀) := by
  let _ := hπ; let _ := isMarkov_bmdpTrajStep predInc π hπ; unfold bmdpTrajMeasure; infer_instance

section BMDPObjective

variable (ξ cPM cCM : Fin M → ℝ) (cST γ : ℝ) (π : BMDPPolicy M) (hπ : ∀ t, IsMarkovKernel (π t))

/-- Finite-horizon expected discounted BMDP cost over epochs `t = 0, ..., T`. -/
noncomputable def bmdpFiniteHorizonCost (T : ℕ) (h₀ : BMDPState M) : ℝ :=
  ∫ ω, ∑ t ∈ Finset.range (T + 1), γ ^ t * bmdpCost ξ cPM cCM cST (ω t).1 (ω t).2
    ∂bmdpTrajMeasure predInc π hπ h₀

/-- Infinite-horizon expected discounted BMDP objective (Eq. `\ref{eq:objectiveBMDP}`). -/
noncomputable def bmdpDiscountedCost (h₀ : BMDPState M) : ℝ :=
  ∑' t : ℕ, ∫ ω, γ ^ t * bmdpCost ξ cPM cCM cST (ω t).1 (ω t).2
    ∂bmdpTrajMeasure predInc π hπ h₀

private lemma integrable_bmdp_traj_cost (h₀ : BMDPState M) (t : ℕ) :
    Integrable (fun ω : ℕ → BMDPState M × (Fin M → Bool) ↦
        γ ^ t * bmdpCost ξ cPM cCM cST (ω t).1 (ω t).2)
      (bmdpTrajMeasure predInc π hπ h₀) := by
  have hm : Measurable (fun ω : ℕ → BMDPState M × (Fin M → Bool) ↦
      γ ^ t * bmdpCost ξ cPM cCM cST (ω t).1 (ω t).2) :=
    measurable_const.mul ((measurable_bmdpCost_uncurry ξ cPM cCM cST).comp (measurable_pi_apply t))
  refine (integrable_const (|γ| ^ t * (|cST| + ∑ m : Fin M, max |cPM m| |cCM m|))).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (abs_bmdpCost_le ξ cPM cCM cST _ _) (pow_nonneg (abs_nonneg γ) t)

/-- Convergence of finite-horizon expected discounted BMDP costs to `bmdpDiscountedCost`. -/
theorem tendsto_bmdpFiniteHorizonCost {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (h₀ : BMDPState M) :
    Tendsto (fun T ↦ bmdpFiniteHorizonCost predInc ξ cPM cCM cST γ π hπ T h₀)
      atTop (𝓝 (bmdpDiscountedCost predInc ξ cPM cCM cST γ π hπ h₀)) := by
  let _ := hπ; let μ := bmdpTrajMeasure predInc π hπ h₀
  let C₀ : ℝ := |cST| + ∑ m : Fin M, max |cPM m| |cCM m|
  have hsum : Summable fun t : ℕ ↦
      ∫ ω, γ ^ t * bmdpCost ξ cPM cCM cST (ω t).1 (ω t).2 ∂μ := by
    refine ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right C₀).of_norm_bounded fun t ↦ ?_
    rw [Real.norm_eq_abs]
    calc |∫ ω, γ ^ t * bmdpCost ξ cPM cCM cST (ω t).1 (ω t).2 ∂μ|
        ≤ ∫ ω, |γ ^ t * bmdpCost ξ cPM cCM cST (ω t).1 (ω t).2| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _, γ ^ t * C₀ ∂μ := integral_mono
          (integrable_bmdp_traj_cost predInc ξ cPM cCM cST γ π hπ h₀ t).abs (integrable_const _)
          fun ω ↦ by
            rw [abs_mul, abs_pow, abs_of_nonneg hγ₀]
            exact mul_le_mul_of_nonneg_left (abs_bmdpCost_le ξ cPM cCM cST _ _) (pow_nonneg hγ₀ t)
      _ = γ ^ t * C₀ := by simp [μ]
  have hfin : ∀ T : ℕ, bmdpFiniteHorizonCost predInc ξ cPM cCM cST γ π hπ T h₀ =
      ∑ t ∈ Finset.range (T + 1), ∫ ω, γ ^ t * bmdpCost ξ cPM cCM cST (ω t).1 (ω t).2 ∂μ :=
    fun T ↦ integral_finsetSum _ fun t _ ↦
      integrable_bmdp_traj_cost predInc ξ cPM cCM cST γ π hπ h₀ t
  simp_rw [hfin]; exact hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

end BMDPObjective

end BMDPKernels

/-! ### Concrete Compound Poisson Posterior Predictive Increment Kernel -/

section ConcretePredictiveKernel

/-- Joint one-epoch compound Poisson increment law `(Z, K)` drawing `K ~ Poisson(r)` and
`Z ~ (ν ϕ)^{*K}`. -/
noncomputable def compoundPoissonJointKernel {Ψ : Type*} [MeasurableSpace Ψ]
    (ν : Kernel Ψ ℝ) [IsMarkovKernel ν] : Kernel (ℝ≥0 × Ψ) (ℝ × ℕ) where
  toFun p := (poissonMeasure p.1).bind fun k ↦ ((ν p.2).convolutionPower k).map (fun z ↦ (z, k))
  measurable' := by
    refine Measure.measurable_measure.2 fun s hs ↦ ?_
    have heq : (fun p : ℝ≥0 × Ψ ↦
        ((poissonMeasure p.1).bind fun k ↦ ((ν p.2).convolutionPower k).map (fun z ↦ (z, k))) s) =
        fun p ↦ ∑' k : ℕ,
          ENNReal.ofReal (Real.exp (-(p.1 : ℝ)) * (p.1 : ℝ) ^ k / (k.factorial : ℝ)) *
            ((ν p.2).convolutionPower k) ((fun z : ℝ ↦ (z, k)) ⁻¹' s) := by
      funext p
      rw [Measure.bind_apply hs Measurable.of_discrete.aemeasurable, poissonMeasure,
        lintegral_sum_measure]
      refine tsum_congr fun k ↦ ?_
      have hmk : Measurable (fun z : ℝ ↦ (z, k)) := measurable_id.prodMk measurable_const
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, Measure.map_apply hmk hs]
    rw [heq]; refine Measurable.tsum fun k ↦ ?_
    have hs_k : MeasurableSet ((fun z : ℝ ↦ (z, k)) ⁻¹' s) :=
      hs.preimage (measurable_id.prodMk measurable_const)
    have hcoeff : Measurable (fun p : ℝ≥0 × Ψ ↦
        ENNReal.ofReal (Real.exp (-(p.1 : ℝ)) * (p.1 : ℝ) ^ k / (k.factorial : ℝ))) :=
      ENNReal.measurable_ofReal.comp
        (((Real.continuous_exp.measurable.comp
          (NNReal.continuous_coe.measurable.comp measurable_fst).neg).mul
          ((NNReal.continuous_coe.measurable.comp measurable_fst).pow_const k)).div_const _)
    have hconv : Measurable (fun p : ℝ≥0 × Ψ ↦
        ((ν p.2).convolutionPower k) ((fun z : ℝ ↦ (z, k)) ⁻¹' s)) := by
      have h1 : Measurable (fun p : ℝ≥0 × Ψ ↦
          ((ν.probabilityMeasure p.2 : Measure ℝ).convolutionPower k)
            ((fun z : ℝ ↦ (z, k)) ⁻¹' s)) :=
        (Measure.measurable_coe hs_k).comp ((Measure.measurable_convolutionPower k).comp
          (ν.measurable_probabilityMeasure.comp measurable_snd))
      simpa only [Kernel.probabilityMeasure_toMeasure] using h1
    exact hcoeff.mul hconv

/-- Pointwise evaluation of `compoundPoissonJointKernel`. -/
@[simp, grind =] theorem compoundPoissonJointKernel_apply {Ψ : Type*} [MeasurableSpace Ψ]
    (ν : Kernel Ψ ℝ) [IsMarkovKernel ν] (p : ℝ≥0 × Ψ) : compoundPoissonJointKernel ν p =
      (poissonMeasure p.1).bind fun k ↦ ((ν p.2).convolutionPower k).map (fun z ↦ (z, k)) := by rfl

/-- `compoundPoissonJointKernel ν` is a Markov kernel whenever `ν` is Markov. -/
instance instIsMarkovKernelCompoundPoissonJointKernel {Ψ : Type*} [MeasurableSpace Ψ]
    (ν : Kernel Ψ ℝ) [IsMarkovKernel ν] : IsMarkovKernel (compoundPoissonJointKernel ν) :=
  ⟨fun p ↦ by
    rw [compoundPoissonJointKernel_apply]
    exact MeasureTheory.isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
      (ae_of_all _ fun k ↦ (Measure.isProbabilityMeasure_map_iff
        (measurable_id.prodMk measurable_const).aemeasurable).mpr inferInstance)⟩

/-- Posterior predictive increment kernel composing a belief kernel with
`compoundPoissonJointKernel ν`. -/
noncomputable def compoundPoissonPosteriorKernel {Ψ : Type*} [MeasurableSpace Ψ]
    (belief : Kernel (ℝ × ℕ × ℝ) (ℝ≥0 × Ψ)) (ν : Kernel Ψ ℝ) [IsMarkovKernel ν] :
    Kernel (ℝ × ℕ × ℝ) (ℝ × ℕ) :=
  compoundPoissonJointKernel ν ∘ₖ belief

/-- `compoundPoissonPosteriorKernel belief ν` is a Markov kernel when `belief` and `ν` are. -/
instance instIsMarkovKernelCompoundPoissonPosteriorKernel {Ψ : Type*} [MeasurableSpace Ψ]
    (belief : Kernel (ℝ × ℕ × ℝ) (ℝ≥0 × Ψ)) [IsMarkovKernel belief]
    (ν : Kernel Ψ ℝ) [IsMarkovKernel ν] :
    IsMarkovKernel (compoundPoissonPosteriorKernel belief ν) := by
  unfold compoundPoissonPosteriorKernel; infer_instance

private noncomputable def gammaRateBeliefKernel (α β : ℝ) : Kernel (ℝ × ℕ × ℝ) ℝ≥0 where
  toFun s := (gammaMeasure (α + (s.2.1 : ℝ)) (β + max s.2.2 0)).map Real.toNNReal
  measurable' := (Measure.measurable_map Real.toNNReal measurable_real_toNNReal).comp
    (Measurable.comp (g := fun p : ℝ × ℝ ↦ gammaMeasure p.1 p.2)
      (f := fun s : ℝ × ℕ × ℝ ↦ (α + (s.2.1 : ℝ), β + max s.2.2 0))
      TauCeti.Probability.measurable_gammaMeasure
      ((measurable_const.add (Measurable.of_discrete.comp
        (measurable_fst.comp measurable_snd))).prodMk
        (measurable_const.add ((measurable_snd.comp measurable_snd).max measurable_const))))

private noncomputable def betaShockBeliefKernel (a b : ℝ) : Kernel (ℝ × ℕ × ℝ) unitInterval where
  toFun s := (betaMeasure (a + (s.2.1 : ℝ)) (b + max s.1 0)).map (Set.projIcc (0 : ℝ) 1 zero_le_one)
  measurable' := (Measure.measurable_map (Set.projIcc (0 : ℝ) 1 zero_le_one)
      continuous_projIcc.measurable).comp
    (Measurable.comp (g := fun p : ℝ × ℝ ↦ betaMeasure p.1 p.2)
      (f := fun s : ℝ × ℕ × ℝ ↦ (a + (s.2.1 : ℝ), b + max s.1 0))
      TauCeti.Probability.measurable_betaMeasure
      ((measurable_const.add (Measurable.of_discrete.comp (measurable_fst.comp measurable_snd)))
        |>.prodMk (measurable_const.add (measurable_fst.max measurable_const))))

private lemma isMarkov_gammaRate {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsMarkovKernel (gammaRateBeliefKernel α β) := ⟨fun s ↦ by
  let _ := isProbabilityMeasure_gammaMeasure (add_pos_of_pos_of_nonneg hα (Nat.cast_nonneg s.2.1))
    (add_pos_of_pos_of_nonneg hβ (le_max_right s.2.2 0))
  exact (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr
    inferInstance⟩

private lemma isMarkov_betaShock {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsMarkovKernel (betaShockBeliefKernel a b) := ⟨fun s ↦ by
  let _ := isProbabilityMeasureBeta (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg s.2.1))
    (add_pos_of_pos_of_nonneg hb (le_max_right s.1 0))
  exact (Measure.isProbabilityMeasure_map_iff continuous_projIcc.measurable.aemeasurable).mpr
    inferInstance⟩

section GammaBetaGeom

variable (α β a b : ℝ) (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a) (hb : 0 < b)

/-- Concrete Gamma–Beta posterior belief kernel on `ℝ≥0 × unitInterval`. -/
noncomputable def gammaBetaBeliefKernel : Kernel (ℝ × ℕ × ℝ) (ℝ≥0 × unitInterval) :=
  let _ := isMarkov_gammaRate hα hβ; let _ := isMarkov_betaShock ha hb
  gammaRateBeliefKernel α β ×ₖ betaShockBeliefKernel a b

/-- `gammaBetaBeliefKernel` is a Markov kernel for positive prior hyperparameters. -/
instance instIsMarkovKernelGammaBetaBeliefKernel :
    IsMarkovKernel (gammaBetaBeliefKernel α β a b hα hβ ha hb) := by
  let _ := isMarkov_gammaRate hα hβ; let _ := isMarkov_betaShock ha hb
  unfold gammaBetaBeliefKernel; infer_instance

/-- Pointwise evaluation of `gammaBetaBeliefKernel`. -/
@[simp, grind =] theorem gammaBetaBeliefKernel_apply (s : ℝ × ℕ × ℝ) :
    gammaBetaBeliefKernel α β a b hα hβ ha hb s =
      ((gammaMeasure (α + (s.2.1 : ℝ)) (β + max s.2.2 0)).map Real.toNNReal).prod
        ((betaMeasure (a + (s.2.1 : ℝ)) (b + max s.1 0)).map
          (Set.projIcc (0 : ℝ) 1 zero_le_one)) := by
  let _ := isMarkov_gammaRate hα hβ; let _ := isMarkov_betaShock ha hb
  exact Kernel.prod_apply (gammaRateBeliefKernel α β) (betaShockBeliefKernel a b) s

/-- Geometric shock-size Markov kernel on `ℝ` indexed by success probability `p : unitInterval`. -/
noncomputable def geomUnitShockKernel : Kernel unitInterval ℝ where
  toFun p := (geometricMeasure p).map Nat.cast
  measurable' := (Measure.measurable_map _ Measurable.of_discrete).comp
    TauCeti.Probability.measurable_geometricMeasure

/-- Equational unfolding of `geomUnitShockKernel`. -/
theorem geomUnitShockKernel_def (p : unitInterval) :
    geomUnitShockKernel p = (geometricMeasure p).map (Nat.cast : ℕ → ℝ) := by rfl

/-- Pointwise evaluation of `geomUnitShockKernel`. -/
@[simp, grind =] theorem geomUnitShockKernel_apply (p : unitInterval) :
    geomUnitShockKernel p = (geometricMeasure p).map (Nat.cast : ℕ → ℝ) := by rfl

/-- `geomUnitShockKernel` is a Markov kernel. -/
instance instIsMarkovKernelGeomUnitShockKernel : IsMarkovKernel geomUnitShockKernel :=
  ⟨fun _ ↦ (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
    inferInstance⟩

/-- Concrete Gamma–Beta–geometric posterior predictive increment kernel. -/
noncomputable def gammaBetaGeomPredKernel : Kernel (ℝ × ℕ × ℝ) (ℝ × ℕ) :=
  compoundPoissonPosteriorKernel (gammaBetaBeliefKernel α β a b hα hβ ha hb) geomUnitShockKernel

/-- `gammaBetaGeomPredKernel` is a Markov kernel. -/
instance instIsMarkovKernelGammaBetaGeomPredKernel :
    IsMarkovKernel (gammaBetaGeomPredKernel α β a b hα hβ ha hb) := by
  unfold gammaBetaGeomPredKernel; infer_instance

end GammaBetaGeom

end ConcretePredictiveKernel

end BMDPModel

/-! ### Two-Threshold Control Limit and Reactive Heuristics -/

section Heuristics

variable {M : ℕ} {Φ : Fin M → Set ℝ}

/-- Two-threshold control-limit rule ($\pi_\mathcal{N}^{\mathbf{L}_1}$): maintains asset `m` iff
`ξ m ≤ x m` or some asset triggers maintenance while `τOPM m ≤ x m`. -/
noncomputable def twoThresholdAction (ξ τPM τOPM : Fin M → ℝ) (x : Fin M → ℝ) : Fin M → Bool :=
  fun m ↦ @decide (ξ m ≤ x m ∨ ((∃ j, ξ j ≤ x j ∨ τPM j ≤ x j) ∧ τOPM m ≤ x m))
    (Classical.propDecidable _)

/-- Characterization of when `twoThresholdAction` selects maintenance (`true`). -/
@[simp, grind =] theorem twoThresholdAction_apply_eq_true_iff (ξ τPM τOPM x : Fin M → ℝ)
    (m : Fin M) : twoThresholdAction ξ τPM τOPM x m = true ↔
      ξ m ≤ x m ∨ ((∃ j, ξ j ≤ x j ∨ τPM j ≤ x j) ∧ τOPM m ≤ x m) :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Reactive heuristic rule ($\pi_\mathcal{R}^{\mathbf{L}_1}$): maintains `m` iff `ξ m ≤ x m`. -/
noncomputable def reactiveAction (ξ : Fin M → ℝ) (x : Fin M → ℝ) : Fin M → Bool :=
  fun m ↦ @decide (ξ m ≤ x m) (Classical.propDecidable _)

/-- Characterization of when `reactiveAction` selects maintenance (`true`). -/
@[simp, grind =] theorem reactiveAction_apply_eq_true_iff (ξ x : Fin M → ℝ) (m : Fin M) :
    reactiveAction ξ x m = true ↔ ξ m ≤ x m := @decide_eq_true_iff _ (Classical.propDecidable _)

/-- `twoThresholdAction` unconditionally produces a feasible action in `networkActionSet`. -/
theorem twoThresholdAction_mem_networkActionSet (ξ τPM τOPM : Fin M → ℝ) (h : AssetState Φ) :
    twoThresholdAction ξ τPM τOPM (fun m ↦ (h m).1) ∈ networkActionSet ξ h := by
  rw [mem_networkActionSet_iff]; intro m hxm; simp [hxm]

/-- `reactiveAction` unconditionally produces a feasible action in `networkActionSet`. -/
theorem reactiveAction_mem_networkActionSet (ξ : Fin M → ℝ) (h : AssetState Φ) :
    reactiveAction ξ (fun m ↦ (h m).1) ∈ networkActionSet ξ h := by
  rw [mem_networkActionSet_iff]; intro m hxm; simp [hxm]

/-- Under `τOPM ≤ τPM ≤ ξ`, `twoThresholdAction` maintains `m` iff some asset reaches `τPM` and
asset `m` reaches `τOPM`. -/
theorem twoThresholdAction_eq_of_le_xi {ξ τPM τOPM : Fin M → ℝ}
    (hOPM : ∀ m, τOPM m ≤ τPM m) (hPM : ∀ m, τPM m ≤ ξ m) (x : Fin M → ℝ) (m : Fin M) :
    twoThresholdAction ξ τPM τOPM x m = true ↔ (∃ j, τPM j ≤ x j) ∧ τOPM m ≤ x m := by
  rw [twoThresholdAction_apply_eq_true_iff]; constructor
  · rintro (hxm | ⟨⟨j, hj⟩, hm⟩)
    · exact ⟨⟨m, (hPM m).trans hxm⟩, (hOPM m).trans ((hPM m).trans hxm)⟩
    · exact ⟨⟨j, hj.elim (fun h ↦ (hPM j).trans h) id⟩, hm⟩
  · rintro ⟨⟨j, hj⟩, hm⟩; exact Or.inr ⟨⟨j, Or.inr hj⟩, hm⟩

/-- Setting `ξ m ≤ τOPM m` for all `m` reduces `twoThresholdAction` to `reactiveAction`. -/
theorem twoThresholdAction_eq_reactiveAction {ξ τPM τOPM : Fin M → ℝ}
    (hge : ∀ m, ξ m ≤ τOPM m) (x : Fin M → ℝ) :
    twoThresholdAction ξ τPM τOPM x = reactiveAction ξ x := by
  funext m; refine Bool.eq_iff_iff.mpr ?_
  rw [twoThresholdAction_apply_eq_true_iff, reactiveAction_apply_eq_true_iff]
  exact ⟨fun h ↦ h.elim id fun h' ↦ (hge m).trans h'.2, Or.inl⟩

/-- Monotonicity of `twoThresholdAction` in degradation levels `x`. -/
theorem twoThresholdAction_mono (ξ τPM τOPM : Fin M → ℝ) {x y : Fin M → ℝ} (hxy : x ≤ y) :
    twoThresholdAction ξ τPM τOPM x ≤ twoThresholdAction ξ τPM τOPM y := by
  intro m; cases hx : twoThresholdAction ξ τPM τOPM x m
  · exact Bool.false_le _
  · rw [(twoThresholdAction_apply_eq_true_iff ξ τPM τOPM y m).mpr ?_]
    rcases (twoThresholdAction_apply_eq_true_iff ξ τPM τOPM x m).mp hx with hxm | ⟨⟨j, hj⟩, hm⟩
    · exact Or.inl (hxm.trans (hxy m))
    · exact Or.inr ⟨⟨j, hj.elim (fun h ↦ Or.inl (h.trans (hxy j)))
        (fun h ↦ Or.inr (h.trans (hxy j)))⟩, hm.trans (hxy m)⟩

/-- Monotonicity of `reactiveAction` in degradation levels `x`. -/
theorem reactiveAction_mono (ξ : Fin M → ℝ) {x y : Fin M → ℝ} (hxy : x ≤ y) :
    reactiveAction ξ x ≤ reactiveAction ξ y := by
  intro m; cases hx : reactiveAction ξ x m
  · exact Bool.false_le _
  · rw [(reactiveAction_apply_eq_true_iff ξ y m).mpr
      (((reactiveAction_apply_eq_true_iff ξ x m).mp hx).trans (hxy m))]

private lemma measurable_bool_of_eq_true {α : Type*} [MeasurableSpace α]
    {f : α → Bool} (hf : MeasurableSet {x | f x = true}) : Measurable f := by
  classical
  have hfun : f = fun x ↦ if x ∈ {x | f x = true} then true else false := by
    funext x; split_ifs with hx
    · exact hx
    · exact Bool.eq_false_iff.mpr hx
  rw [hfun]; exact Measurable.ite hf measurable_const measurable_const

/-- Borel measurability of `twoThresholdAction ξ τPM τOPM`. -/
@[fun_prop] theorem measurable_twoThresholdAction (ξ τPM τOPM : Fin M → ℝ) :
    Measurable (twoThresholdAction ξ τPM τOPM) := by
  rw [measurable_pi_iff]; intro m; refine measurable_bool_of_eq_true ?_
  have heq : {x : Fin M → ℝ | twoThresholdAction ξ τPM τOPM x m = true} =
      ((fun x : Fin M → ℝ ↦ x m) ⁻¹' Set.Ici (ξ m)) ∪
        ((⋃ j : Fin M, ((fun x : Fin M → ℝ ↦ x j) ⁻¹' Set.Ici (ξ j)) ∪
            ((fun x : Fin M → ℝ ↦ x j) ⁻¹' Set.Ici (τPM j))) ∩
          ((fun x : Fin M → ℝ ↦ x m) ⁻¹' Set.Ici (τOPM m))) := by ext x; simp
  rw [heq]; exact (measurableSet_Ici.preimage (measurable_pi_apply m)).union
    ((MeasurableSet.iUnion fun j ↦ (measurableSet_Ici.preimage (measurable_pi_apply j)).union
        (measurableSet_Ici.preimage (measurable_pi_apply j))).inter
      (measurableSet_Ici.preimage (measurable_pi_apply m)))

/-- Borel measurability of `reactiveAction ξ`. -/
@[fun_prop] theorem measurable_reactiveAction (ξ : Fin M → ℝ) : Measurable (reactiveAction ξ) := by
  rw [measurable_pi_iff]; intro m; refine measurable_bool_of_eq_true ?_
  have heq : {x : Fin M → ℝ | reactiveAction ξ x m = true} =
      (fun x : Fin M → ℝ ↦ x m) ⁻¹' Set.Ici (ξ m) := by ext x; simp
  rw [heq]; exact measurableSet_Ici.preimage (measurable_pi_apply m)

/-- Lift a measurable degradation-based decision rule to a stationary `MDPPolicy M Φ`. -/
noncomputable def liftDegPolicy (d : (Fin M → ℝ) → (Fin M → Bool)) (hd : Measurable d) :
    MDPPolicy M Φ :=
  stationaryMDPPolicy (fun h : AssetState Φ ↦ d (fun m ↦ (h m).1))
    (hd.comp (measurable_pi_iff.mpr fun m ↦ measurable_fst.comp (measurable_pi_apply m)))

/-- `liftDegPolicy d hd` is admissible whenever `d` respects mandatory failures. -/
theorem isAdmissibleMDPPolicy_liftDegPolicy {ξ : Fin M → ℝ} {d : (Fin M → ℝ) → (Fin M → Bool)}
    (hd : Measurable d) (hfeas : ∀ x m, ξ m ≤ x m → d x m = true) :
    IsAdmissibleMDPPolicy ξ (liftDegPolicy (Φ := Φ) d hd) :=
  isAdmissibleMDPPolicy_stationary _ fun h ↦ by
    rw [mem_networkActionSet_iff]; exact fun m hxm ↦ hfeas (fun j ↦ (h j).1) m hxm

/-- Lift a measurable degradation-based decision rule to a stationary `BMDPPolicy M`. -/
noncomputable def liftDegBMDPPolicy (d : (Fin M → ℝ) → (Fin M → Bool)) (hd : Measurable d) :
    BMDPPolicy M :=
  stationaryBMDPPolicy (fun h : BMDPState M ↦ d (fun m ↦ (h m).1))
    (hd.comp (measurable_pi_iff.mpr fun m ↦ measurable_fst.comp (measurable_pi_apply m)))

/-- `liftDegBMDPPolicy d hd` is admissible whenever `d` respects mandatory failures. -/
theorem isAdmissibleBMDPPolicy_liftDegBMDPPolicy {ξ : Fin M → ℝ} {d : (Fin M → ℝ) → (Fin M → Bool)}
    (hd : Measurable d) (hfeas : ∀ x m, ξ m ≤ x m → d x m = true) :
    IsAdmissibleBMDPPolicy ξ (liftDegBMDPPolicy d hd) :=
  isAdmissibleBMDPPolicy_stationary _ fun h ↦ by
    rw [mem_bmdpActionSet_iff]; exact fun m hxm ↦ hfeas (fun j ↦ (h j).1) m hxm

/-- Stationary MDP policy induced by the two-threshold control-limit heuristic. -/
noncomputable def twoThresholdPolicy (ξ τPM τOPM : Fin M → ℝ) : MDPPolicy M Φ :=
  liftDegPolicy (twoThresholdAction ξ τPM τOPM) (measurable_twoThresholdAction ξ τPM τOPM)

/-- Stationary MDP policy induced by the reactive heuristic. -/
noncomputable def reactivePolicy (ξ : Fin M → ℝ) : MDPPolicy M Φ :=
  liftDegPolicy (reactiveAction ξ) (measurable_reactiveAction ξ)

/-- Stationary BMDP policy induced by the two-threshold control-limit heuristic. -/
noncomputable def twoThresholdBMDPPolicy (ξ τPM τOPM : Fin M → ℝ) : BMDPPolicy M :=
  liftDegBMDPPolicy (twoThresholdAction ξ τPM τOPM) (measurable_twoThresholdAction ξ τPM τOPM)

/-- Stationary BMDP policy induced by the reactive heuristic. -/
noncomputable def reactiveBMDPPolicy (ξ : Fin M → ℝ) : BMDPPolicy M :=
  liftDegBMDPPolicy (reactiveAction ξ) (measurable_reactiveAction ξ)

/-- Admissibility of `twoThresholdPolicy`. -/
theorem isAdmissibleMDPPolicy_twoThresholdPolicy (ξ τPM τOPM : Fin M → ℝ) :
    IsAdmissibleMDPPolicy ξ (twoThresholdPolicy (Φ := Φ) ξ τPM τOPM) :=
  isAdmissibleMDPPolicy_liftDegPolicy (measurable_twoThresholdAction ξ τPM τOPM) fun x m hxm ↦
    (twoThresholdAction_apply_eq_true_iff ξ τPM τOPM x m).mpr (Or.inl hxm)

/-- Admissibility of `reactivePolicy`. -/
theorem isAdmissibleMDPPolicy_reactivePolicy (ξ : Fin M → ℝ) :
    IsAdmissibleMDPPolicy ξ (reactivePolicy (Φ := Φ) ξ) :=
  isAdmissibleMDPPolicy_liftDegPolicy (measurable_reactiveAction ξ) fun x m hxm ↦
    (reactiveAction_apply_eq_true_iff ξ x m).mpr hxm

/-- Admissibility of `twoThresholdBMDPPolicy`. -/
theorem isAdmissibleBMDPPolicy_twoThresholdBMDPPolicy (ξ τPM τOPM : Fin M → ℝ) :
    IsAdmissibleBMDPPolicy ξ (twoThresholdBMDPPolicy ξ τPM τOPM) :=
  isAdmissibleBMDPPolicy_liftDegBMDPPolicy (measurable_twoThresholdAction ξ τPM τOPM) fun x m hxm ↦
    (twoThresholdAction_apply_eq_true_iff ξ τPM τOPM x m).mpr (Or.inl hxm)

/-- Admissibility of `reactiveBMDPPolicy`. -/
theorem isAdmissibleBMDPPolicy_reactiveBMDPPolicy (ξ : Fin M → ℝ) :
    IsAdmissibleBMDPPolicy ξ (reactiveBMDPPolicy ξ) :=
  isAdmissibleBMDPPolicy_liftDegBMDPPolicy (measurable_reactiveAction ξ) fun x m hxm ↦
    (reactiveAction_apply_eq_true_iff ξ x m).mpr hxm

section DominanceBounds

variable (ξ cPM cCM : Fin M → ℝ) (cST : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
variable (ν : ∀ m, Kernel (Φ m) ℝ) [∀ m, IsMarkovKernel (ν m)]
variable (Λ : Fin M → Measure ℝ≥0) [∀ m, IsProbabilityMeasure (Λ m)]
variable (priorPhi : ∀ m, Measure (Φ m)) [∀ m, IsProbabilityMeasure (priorPhi m)]

/-- Information-level dominance: $\mathbf{L}_2$ optimal value lower-bounds any lifted feasible
degradation-based policy. -/
theorem mdpOptimalValue_le_liftDegPolicy_cost {d : (Fin M → ℝ) → (Fin M → Bool)}
    (hd : Measurable d) (hfeas : ∀ x m, ξ m ≤ x m → d x m = true) (h₀ : AssetState Φ) :
    mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h₀ ≤
      mdpDiscountedCost ν Λ priorPhi ξ cPM cCM cST γ (liftDegPolicy d hd)
        (isAdmissibleMDPPolicy_liftDegPolicy hd hfeas).isMarkovKernel h₀ :=
  mdpOptimalValue_le_mdpDiscountedCost ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi
    (isAdmissibleMDPPolicy_liftDegPolicy hd hfeas) h₀

/-- Full-information ($\mathbf{L}_2$) optimal value lower-bounds the two-threshold heuristic. -/
theorem mdpOptimalValue_le_twoThresholdPolicy_cost (τPM τOPM : Fin M → ℝ) (h₀ : AssetState Φ) :
    mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h₀ ≤
      mdpDiscountedCost ν Λ priorPhi ξ cPM cCM cST γ (twoThresholdPolicy ξ τPM τOPM)
        (isAdmissibleMDPPolicy_twoThresholdPolicy ξ τPM τOPM).isMarkovKernel h₀ :=
  mdpOptimalValue_le_mdpDiscountedCost ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi
    (isAdmissibleMDPPolicy_twoThresholdPolicy ξ τPM τOPM) h₀

/-- Full-information ($\mathbf{L}_2$) optimal value lower-bounds the reactive heuristic. -/
theorem mdpOptimalValue_le_reactivePolicy_cost (h₀ : AssetState Φ) :
    mdpOptimalValue ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi h₀ ≤
      mdpDiscountedCost ν Λ priorPhi ξ cPM cCM cST γ (reactivePolicy ξ)
        (isAdmissibleMDPPolicy_reactivePolicy ξ).isMarkovKernel h₀ :=
  mdpOptimalValue_le_mdpDiscountedCost ξ cPM cCM cST hγ₀ hγ₁ ν Λ priorPhi
    (isAdmissibleMDPPolicy_reactivePolicy ξ) h₀

end DominanceBounds

end Heuristics

/-! ### Restricted Action Sets, Sequential DCL Decisions, and Feature Vectors -/

section DCLAndFeatures

variable {M : ℕ} {Φ : Fin M → Set ℝ}

/-- Heuristic-restricted individual action set $\tilde{\mathcal{U}}_m(h)$. -/
noncomputable def restrictedMachineActionSet (τPM τOPM δ ζ : Fin M → ℝ)
    (x : Fin M → ℝ) (m : Fin M) : Set Bool :=
  if x m ≤ δ m * τOPM m then {false} else if ζ m * τPM m ≤ x m then {true} else Set.univ

/-- Equational unfolding of `restrictedMachineActionSet`. -/
theorem restrictedMachineActionSet_def (τPM τOPM δ ζ x : Fin M → ℝ) (m : Fin M) :
    restrictedMachineActionSet τPM τOPM δ ζ x m =
      if x m ≤ δ m * τOPM m then {false}
      else if ζ m * τPM m ≤ x m then {true}
      else Set.univ := by rfl

/-- Heuristic-restricted joint action set $\tilde{\mathcal{U}}(h)$. -/
noncomputable def restrictedNetworkActionSet (τPM τOPM δ ζ : Fin M → ℝ) (x : Fin M → ℝ) :
    Set (Fin M → Bool) := Set.univ.pi (restrictedMachineActionSet τPM τOPM δ ζ x)

/-- Membership characterization for `restrictedNetworkActionSet`. -/
@[simp, grind =] theorem mem_restrictedNetworkActionSet_iff {τPM τOPM δ ζ x : Fin M → ℝ}
    {a : Fin M → Bool} : a ∈ restrictedNetworkActionSet τPM τOPM δ ζ x ↔
      ∀ m, a m ∈ restrictedMachineActionSet τPM τOPM δ ζ x m := by simp [restrictedNetworkActionSet]

/-- Under `δ m * τOPM m < ξ m` and `ζ m * τPM m ≤ ξ m`, the restricted individual action set is
contained in `machineActionSet ξ h m`. -/
theorem restrictedMachineActionSet_subset_machineActionSet {ξ τPM τOPM δ ζ : Fin M → ℝ}
    {h : AssetState Φ} {m : Fin M} (hlo : δ m * τOPM m < ξ m) (hhi : ζ m * τPM m ≤ ξ m) :
    restrictedMachineActionSet τPM τOPM δ ζ (fun j ↦ (h j).1) m ⊆ machineActionSet ξ h m := by
  intro b hb; rw [mem_machineActionSet_iff]; intro hξ; rw [restrictedMachineActionSet_def] at hb
  split_ifs at hb with h1 h2
  · linarith
  · simpa using hb
  · exact absurd (hhi.trans hξ) h2

/-- Network-wide inclusion `restrictedNetworkActionSet ⊆ networkActionSet`. -/
theorem restrictedNetworkActionSet_subset_networkActionSet {ξ τPM τOPM δ ζ : Fin M → ℝ}
    {h : AssetState Φ} (hlo : ∀ m, δ m * τOPM m < ξ m) (hhi : ∀ m, ζ m * τPM m ≤ ξ m) :
    restrictedNetworkActionSet τPM τOPM δ ζ (fun j ↦ (h j).1) ⊆ networkActionSet ξ h := by
  intro a ha; rw [mem_networkActionSet_iff_forall_machineActionSet]; intro m
  exact restrictedMachineActionSet_subset_machineActionSet (hlo m) (hhi m)
    ((mem_restrictedNetworkActionSet_iff.mp ha) m)

/-- Every restricted joint action set is nonempty. -/
theorem restrictedNetworkActionSet_nonempty (τPM τOPM δ ζ : Fin M → ℝ) (x : Fin M → ℝ) :
    (restrictedNetworkActionSet τPM τOPM δ ζ x).Nonempty := by
  refine ⟨fun m ↦ if x m ≤ δ m * τOPM m then false else true, ?_⟩
  rw [mem_restrictedNetworkActionSet_iff]; intro m; rw [restrictedMachineActionSet_def]
  split_ifs <;> simp

/-- Under `δ m * τOPM m < ζ m * τPM m`, reaching `ζ m * τPM m` forces maintenance `{true}`. -/
theorem restrictedMachineActionSet_of_ge {τPM τOPM δ ζ : Fin M → ℝ} {x : Fin M → ℝ} {m : Fin M}
    (hsep : δ m * τOPM m < ζ m * τPM m) (hge : ζ m * τPM m ≤ x m) :
    restrictedMachineActionSet τPM τOPM δ ζ x m = {true} := by
  have hnot : ¬ x m ≤ δ m * τOPM m := by linarith
  rw [restrictedMachineActionSet_def]; simp [hnot, hge]

/-- Single-asset DCL argmax decision rule over `machineActionSet`. -/
noncomputable def dclAssetDecision (ξ : Fin M → ℝ) (m : Fin M) (x_m : ℝ)
    (score : Bool → ℝ) : Bool :=
  if ξ m ≤ x_m then true else if score false < score true then true else false

/-- `dclAssetDecision` always belongs to the feasible individual action set. -/
theorem dclAssetDecision_mem_machineActionSet (ξ : Fin M → ℝ) (h : AssetState Φ) (m : Fin M)
    (score : Bool → ℝ) : dclAssetDecision ξ m (h m).1 score ∈ machineActionSet ξ h m := by
  rw [mem_machineActionSet_iff]; intro hξ; simp [dclAssetDecision, hξ]

/-- `dclAssetDecision` maximizes `score` over `machineActionSet ξ h m`. -/
theorem le_dclAssetDecision_score (ξ : Fin M → ℝ) (h : AssetState Φ) (m : Fin M)
    (score : Bool → ℝ) {b : Bool} (hb : b ∈ machineActionSet ξ h m) :
    score b ≤ score (dclAssetDecision ξ m (h m).1 score) := by
  rw [mem_machineActionSet_iff] at hb; unfold dclAssetDecision
  split_ifs with hξ hlt
  · rw [hb hξ]
  · cases b <;> [exact hlt.le; exact le_rfl]
  · cases b <;> [exact le_rfl; exact not_lt.mp hlt]

/-- Prefix of the sequential DCL decision rule selecting actions for `σ 0, ..., σ (k - 1)`. -/
noncomputable def dclSequentialPrefix (ξ x : Fin M → ℝ) (σ : Equiv.Perm (Fin M))
    (score : Fin M → (Fin M → Bool) → Bool → ℝ) : ℕ → (Fin M → Bool)
  | 0 => fun _ ↦ false
  | k + 1 => if hk : k < M then
      let prev := dclSequentialPrefix ξ x σ score k
      let m := σ ⟨k, hk⟩
      Function.update prev m (dclAssetDecision ξ m (x m) (score m prev))
    else dclSequentialPrefix ξ x σ score k

/-- Full sequential DCL action vector along permutation `σ : Equiv.Perm (Fin M)`. -/
noncomputable def dclSequentialAction (ξ x : Fin M → ℝ) (σ : Equiv.Perm (Fin M))
    (score : Fin M → (Fin M → Bool) → Bool → ℝ) : Fin M → Bool :=
  dclSequentialPrefix ξ x σ score M

private lemma dclSequentialPrefix_eq_true_of_le (ξ x : Fin M → ℝ) (σ : Equiv.Perm (Fin M))
    (score : Fin M → (Fin M → Bool) → Bool → ℝ) :
    ∀ k ≤ M, ∀ m : Fin M, (σ.symm m).1 < k → ξ m ≤ x m →
      dclSequentialPrefix ξ x σ score k m = true
  | 0, _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | k + 1, hkM, m, hlt, hξ => by
    have hk : k < M := Nat.lt_of_succ_le hkM
    change (if hk' : k < M then Function.update (dclSequentialPrefix ξ x σ score k) (σ ⟨k, hk'⟩)
        (dclAssetDecision ξ (σ ⟨k, hk'⟩) (x (σ ⟨k, hk'⟩))
          (score (σ ⟨k, hk'⟩) (dclSequentialPrefix ξ x σ score k)))
      else dclSequentialPrefix ξ x σ score k) m = true
    simp only [hk, ↓reduceDIte]
    by_cases hm : m = σ ⟨k, hk⟩
    · subst hm; simp [dclAssetDecision, hξ]
    · rw [Function.update_of_ne hm]
      have hne : (σ.symm m).1 ≠ k := fun heq ↦ hm (by
        simpa [eq_comm] using congrArg σ (Fin.ext heq : σ.symm m = ⟨k, hk⟩))
      exact dclSequentialPrefix_eq_true_of_le ξ x σ score k hk.le m
        (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hne) hξ

/-- Sequential DCL action selection produces a feasible joint action in `networkActionSet`. -/
theorem dclSequentialAction_mem_networkActionSet (ξ : Fin M → ℝ) (h : AssetState Φ)
    (σ : Equiv.Perm (Fin M)) (score : Fin M → (Fin M → Bool) → Bool → ℝ) :
    dclSequentialAction ξ (fun m ↦ (h m).1) σ score ∈ networkActionSet ξ h := by
  rw [mem_networkActionSet_iff]; intro m hxm
  exact dclSequentialPrefix_eq_true_of_le ξ (fun j ↦ (h j).1) σ score M le_rfl m (σ.symm m).2 hxm

/-- Sequential DCL action selection produces a feasible joint action in `bmdpActionSet`. -/
theorem dclSequentialAction_mem_bmdpActionSet (ξ : Fin M → ℝ) (h : BMDPState M)
    (σ : Equiv.Perm (Fin M)) (score : Fin M → (Fin M → Bool) → Bool → ℝ) :
    dclSequentialAction ξ (fun m ↦ (h m).1) σ score ∈ bmdpActionSet ξ h := by
  rw [mem_bmdpActionSet_iff]; intro m hxm
  exact dclSequentialPrefix_eq_true_of_le ξ (fun j ↦ (h j).1) σ score M le_rfl m (σ.symm m).2 hxm

/-- Opportunistic preventive maintenance indicator `η` (1 if mandatory or already selected). -/
noncomputable def opmOpportunityIndicator (ξ x : Fin M → ℝ) (selected : Fin M → Bool) : ℝ :=
  if (∃ m, ξ m ≤ x m) ∨ (∃ m, selected m = true) then 1 else 0

/-- Full-information ($\mathbf{L}_2$) feature vector $f_1^{\mathbf{L}_2}(h) \in \mathbb{R}^{4M+1}$
with blocks `(x_m, λ_m, p_m, ι_m)` followed by `η`. -/
noncomputable def fullInfoFeatureVec (ξ x lam p : Fin M → ℝ) (focus : Fin M)
    (selected : Fin M → Bool) : Fin (4 * M + 1) → ℝ := fun idx ↦
  if hlt : idx.1 < 4 * M then
    let m : Fin M := ⟨idx.1 / 4, by omega⟩
    match idx.1 % 4 with | 0 => x m | 1 => lam m | 2 => p m | _ => if m = focus then 1 else 0
  else opmOpportunityIndicator ξ x selected

/-- Last entry (`4 * M`) of `fullInfoFeatureVec` is the OPM indicator `η`. -/
@[simp, grind =] theorem fullInfoFeatureVec_last (ξ x lam p : Fin M → ℝ) (focus : Fin M)
    (selected : Fin M → Bool) :
    fullInfoFeatureVec ξ x lam p focus selected ⟨4 * M, Nat.lt_succ_self _⟩ =
      opmOpportunityIndicator ξ x selected := by simp [fullInfoFeatureVec]

/-- Block entries `(x_m, λ_m, p_m, ι_m)` of `fullInfoFeatureVec` at offsets `4 * m + 0..3`. -/
theorem fullInfoFeatureVec_block (ξ x lam p : Fin M → ℝ) (focus : Fin M)
    (selected : Fin M → Bool) (m : Fin M) :
    fullInfoFeatureVec ξ x lam p focus selected ⟨4 * m.1, by omega⟩ = x m ∧
    fullInfoFeatureVec ξ x lam p focus selected ⟨4 * m.1 + 1, by omega⟩ = lam m ∧
    fullInfoFeatureVec ξ x lam p focus selected ⟨4 * m.1 + 2, by omega⟩ = p m ∧
    fullInfoFeatureVec ξ x lam p focus selected ⟨4 * m.1 + 3, by omega⟩ =
      (if m = focus then 1 else 0) := by
  have hb : ∀ r < 4, 4 * m.1 + r < 4 * M ∧ (4 * m.1 + r) / 4 = m.1 ∧ (4 * m.1 + r) % 4 = r :=
    fun r hr ↦ by omega
  refine ⟨by simp [fullInfoFeatureVec], ?_, ?_, ?_⟩
  · simp [fullInfoFeatureVec, (hb 1 (by omega)).1, (hb 1 (by omega)).2.1, (hb 1 (by omega)).2.2]
  · simp [fullInfoFeatureVec, (hb 2 (by omega)).1, (hb 2 (by omega)).2.1, (hb 2 (by omega)).2.2]
  · simp [fullInfoFeatureVec, (hb 3 (by omega)).1, (hb 3 (by omega)).2.1, (hb 3 (by omega)).2.2]

/-- Open-loop feedback feature vector $f_2^{\mathbf{L}_1}(\tilde{h}) \in \mathbb{R}^{4M+1}$
substituting a per-asset Bayesian point estimator `est` into `fullInfoFeatureVec`. -/
noncomputable def openLoopFeatureVec (ξ : Fin M → ℝ) (est : Fin M → ℝ × ℕ × ℝ → ℝ × ℝ)
    (h : BMDPState M) (focus : Fin M) (selected : Fin M → Bool) : Fin (4 * M + 1) → ℝ :=
  fullInfoFeatureVec ξ (fun m ↦ (h m).1) (fun m ↦ (est m (h m)).1) (fun m ↦ (est m (h m)).2)
    focus selected

/-- Open-loop substitution identity: `f_2^{L_1}` equals `f_1^{L_2}` evaluated at the Bayesian point
estimates `(est m (h m)).1` and `(est m (h m)).2`. -/
@[simp, grind =] theorem openLoopFeatureVec_eq_fullInfoFeatureVec (ξ : Fin M → ℝ)
    (est : Fin M → ℝ × ℕ × ℝ → ℝ × ℝ) (h : BMDPState M) (focus : Fin M) (selected : Fin M → Bool) :
    openLoopFeatureVec ξ est h focus selected =
      fullInfoFeatureVec ξ (fun m ↦ (h m).1) (fun m ↦ (est m (h m)).1) (fun m ↦ (est m (h m)).2)
        focus selected := by rfl

/-- Open-loop feature vector instantiated with the paper's `paperBayesPointEstimate`. -/
noncomputable def paperOpenLoopFeatureVec (ξ α β a b : Fin M → ℝ) (h : BMDPState M)
    (focus : Fin M) (selected : Fin M → Bool) : Fin (4 * M + 1) → ℝ :=
  openLoopFeatureVec ξ
    (fun m s ↦ paperBayesPointEstimate (α m) (β m) (a m) (b m) s.1 s.2.1 s.2.2) h focus selected

/-- Open-loop feature vector instantiated with the exact Beta–geometric posterior mean
`geomBayesPosteriorMean` (with integer damage count `⌊s.1⌋₊`). -/
noncomputable def geomOpenLoopFeatureVec (ξ α β a b : Fin M → ℝ) (h : BMDPState M)
    (focus : Fin M) (selected : Fin M → Bool) : Fin (4 * M + 1) → ℝ :=
  openLoopFeatureVec ξ
    (fun m s ↦ geomBayesPosteriorMean (α m) (β m) (a m) (b m) s.2.1 ⌊s.1⌋₊ s.2.2) h focus selected

/-- Full BMDP feature vector $f_3^{\mathbf{L}_1}(\tilde{h}) \in \mathbb{R}^{6M+1}$ extending
$f_2^{\mathbf{L}_1}(\tilde{h})$ with shock counts `k_m(t)` and operational ages `t_m(t)`. -/
noncomputable def bmdpFeatureVec (ξ : Fin M → ℝ) (est : Fin M → ℝ × ℕ × ℝ → ℝ × ℝ)
    (h : BMDPState M) (focus : Fin M) (selected : Fin M → Bool) : Fin (6 * M + 1) → ℝ :=
  fun idx ↦
    if hlt : idx.1 < 6 * M then
      let m : Fin M := ⟨idx.1 / 6, by omega⟩
      match idx.1 % 6 with
      | 0 => (h m).1 | 1 => (est m (h m)).1 | 2 => (est m (h m)).2
      | 3 => ((h m).2.1 : ℝ) | 4 => (h m).2.2 | _ => if m = focus then 1 else 0
    else opmOpportunityIndicator ξ (fun m ↦ (h m).1) selected

/-- Last entry (`6 * M`) of `bmdpFeatureVec` is the OPM indicator `η`. -/
@[simp, grind =] theorem bmdpFeatureVec_last (ξ : Fin M → ℝ) (est : Fin M → ℝ × ℕ × ℝ → ℝ × ℝ)
    (h : BMDPState M) (focus : Fin M) (selected : Fin M → Bool) :
    bmdpFeatureVec ξ est h focus selected ⟨6 * M, Nat.lt_succ_self _⟩ =
      opmOpportunityIndicator ξ (fun m ↦ (h m).1) selected := by simp [bmdpFeatureVec]

/-- Block entries `(x_m, λ̂_m, p̂_m, k_m, t_m, ι_m)` of `bmdpFeatureVec` at offsets `6 * m + 0..5`.
-/
theorem bmdpFeatureVec_block (ξ : Fin M → ℝ) (est : Fin M → ℝ × ℕ × ℝ → ℝ × ℝ)
    (h : BMDPState M) (focus : Fin M) (selected : Fin M → Bool) (m : Fin M) :
    bmdpFeatureVec ξ est h focus selected ⟨6 * m.1, by omega⟩ = (h m).1 ∧
    bmdpFeatureVec ξ est h focus selected ⟨6 * m.1 + 1, by omega⟩ = (est m (h m)).1 ∧
    bmdpFeatureVec ξ est h focus selected ⟨6 * m.1 + 2, by omega⟩ = (est m (h m)).2 ∧
    bmdpFeatureVec ξ est h focus selected ⟨6 * m.1 + 3, by omega⟩ = ((h m).2.1 : ℝ) ∧
    bmdpFeatureVec ξ est h focus selected ⟨6 * m.1 + 4, by omega⟩ = (h m).2.2 ∧
    bmdpFeatureVec ξ est h focus selected ⟨6 * m.1 + 5, by omega⟩ =
      (if m = focus then 1 else 0) := by
  have hb : ∀ r < 6, 6 * m.1 + r < 6 * M ∧ (6 * m.1 + r) / 6 = m.1 ∧ (6 * m.1 + r) % 6 = r :=
    fun r hr ↦ by omega
  refine ⟨by simp [bmdpFeatureVec], ?_, ?_, ?_, ?_, ?_⟩
  · simp [bmdpFeatureVec, (hb 1 (by omega)).1, (hb 1 (by omega)).2.1, (hb 1 (by omega)).2.2]
  · simp [bmdpFeatureVec, (hb 2 (by omega)).1, (hb 2 (by omega)).2.1, (hb 2 (by omega)).2.2]
  · simp [bmdpFeatureVec, (hb 3 (by omega)).1, (hb 3 (by omega)).2.1, (hb 3 (by omega)).2.2]
  · simp [bmdpFeatureVec, (hb 4 (by omega)).1, (hb 4 (by omega)).2.1, (hb 4 (by omega)).2.2]
  · simp [bmdpFeatureVec, (hb 5 (by omega)).1, (hb 5 (by omega)).2.1, (hb 5 (by omega)).2.2]

end DCLAndFeatures

end Papers.arxiv_2410_18246
