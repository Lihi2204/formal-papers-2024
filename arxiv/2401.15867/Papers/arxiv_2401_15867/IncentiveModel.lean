module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heyang Gong, "An Information Aggregation Operator", arXiv:2401.15867 (v2),
https://arxiv.org/abs/2401.15867. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2401_15867.DiscoSCM

import Mathlib.Algebra.BigOperators.Field

/-!
# Personalized Incentive Causal Graph, DiscoSCM Instance, and Two InfoAgg Dimensions

This module formalizes Section 2.2 (Example 2.4 and Figure 1) of
`arXiv:2401.15867v2`:
1. The 5-node causal diagram `IncentiveNode` (`S`, `U`, `X`, `T`, `Y`) and its directed graph
   `incentiveDigraph` with the exact 6 edges `{S → T, U → T, U → X, U → Y, T → Y, X → T}`,
   together with a topological bijection to `Fin 5` proving `incentiveDigraph.IsAcyclic`.
2. A full `DiscoSCM` construction (`incentiveDiscoSCM`) realizing the three experiment groups
   ($S = 0$ random uniform allocation, $S = 1$ deterministic feature-based pure strategy, $S = 2$
   stochastic mixed strategy), pre-treatment features $\mathbf{X}$, binary treatment
   $T \in \{0, 1\}$, and outcome $Y$, proving Distribution-Consistency (`P(y_t; u) = P(y | t; u)`),
   individual-level valuation equality, and population-level Abduction–Valuation–Reduction.
3. The two InfoAgg dimensions in personalized decision-making:
   - Dimension 1: evidence abduction `incentiveAbductPosterior` ($U(e)$) over finite population $U$
     with uniform prior and multiplicative evidence updates $U(e_1, e_2) = U(e_1) \cupplus U(e_2)$.
   - Dimension 2: personalized treatment allocation `personalizedTreatmentDist`
     ($P^c(\cdot) \cupplus P(\cdot \mid U = u)$) combining treatment prior $P^c$ with unit-level
     policy adjustment $P(\cdot \mid U = u)$.
4. A concrete non-degenerate numerical witness `concrete_incentive_witness` on a 2-unit,
   2-feature, binary-outcome population verifying all causal, group-assignment, valuation, and
   InfoAgg properties simultaneously.

## Main declarations

* `Papers.arxiv_2401_15867.IncentiveNode`, `Papers.arxiv_2401_15867.incentiveParents`,
  `Papers.arxiv_2401_15867.incentiveDigraph`,
  `Papers.arxiv_2401_15867.incentiveDigraph_isAcyclic`: 5-node causal DAG and proof of
  directed acyclicity.
* `Papers.arxiv_2401_15867.incentiveDiscoSCM`,
  `Papers.arxiv_2401_15867.incentiveDiscoSCM_isAcyclic`,
  `Papers.arxiv_2401_15867.incentiveDiscoSCM_random_group_uniform`,
  `Papers.arxiv_2401_15867.incentiveDiscoSCM_pure_group_deterministic`,
  `Papers.arxiv_2401_15867.incentiveDiscoSCM_mixed_group`,
  `Papers.arxiv_2401_15867.incentiveDiscoSCM_layer2Prob_eq_sum`,
  `Papers.arxiv_2401_15867.incentiveDiscoSCM_distribution_consistent`,
  `Papers.arxiv_2401_15867.incentiveDiscoSCM_layer2_eq_layer1Cond`,
  `Papers.arxiv_2401_15867.incentiveDiscoSCM_isDistributionConsistent`:
  concrete DiscoSCM realizing all three experiment arms and Distribution-Consistency.
* `Papers.arxiv_2401_15867.incentiveAbductPosterior`,
  `Papers.arxiv_2401_15867.incentiveAbductPosterior_indep_eq_infoAgg`,
  `Papers.arxiv_2401_15867.personalizedTreatmentDist`,
  `Papers.arxiv_2401_15867.concrete_incentive_witness`: the two InfoAgg dimensions and explicit
  intended-domain witness.

## Source correspondence

* Section 2.2 (`arXiv:2401.15867v2`, `main.tex`, lines 228–285):
  - Figure 1 and Example 2.4:
    `Papers.arxiv_2401_15867.IncentiveNode`, `Papers.arxiv_2401_15867.incentiveDigraph`,
    `Papers.arxiv_2401_15867.incentiveDigraph_isAcyclic`,
    `Papers.arxiv_2401_15867.incentiveDiscoSCM`,
    `Papers.arxiv_2401_15867.incentiveDiscoSCM_random_group_uniform`,
    `Papers.arxiv_2401_15867.incentiveDiscoSCM_pure_group_deterministic`,
    `Papers.arxiv_2401_15867.incentiveDiscoSCM_mixed_group`,
    `Papers.arxiv_2401_15867.incentiveDiscoSCM_layer2Prob_eq_sum`,
    `Papers.arxiv_2401_15867.incentiveDiscoSCM_distribution_consistent`,
    `Papers.arxiv_2401_15867.incentiveDiscoSCM_layer2_eq_layer1Cond`,
    `Papers.arxiv_2401_15867.incentiveDiscoSCM_isDistributionConsistent`.
  - Two InfoAgg dimensions (lines 268–271):
    `Papers.arxiv_2401_15867.incentiveAbductPosterior`,
    `Papers.arxiv_2401_15867.incentiveAbductPosterior_indep_eq_infoAgg`,
    `Papers.arxiv_2401_15867.personalizedTreatmentDist`.

## Formalization Notes

* Realizes Example 2.4 and Figure 1 over finite population `U`, feature type `Feat`, outcome type
  `Out`, and explicit discrete noise space `IncentiveNoise = Fin 3 × Fin 2 × Fin 4 × Fin 2`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2401_15867

/-! ### 1. Causal Diagram of Personalized Incentives (`S, U, X, T, Y`) -/

section CausalDiagram

/-- The five nodes of the personalized incentive causal diagram: experiment group `S`, unit
representation `U`, pre-treatment features `X`, binary incentive treatment `T`, and outcome `Y`. -/
inductive IncentiveNode : Type
  | S
  | U
  | X
  | T
  | Y
  deriving DecidableEq, Repr

/-- Explicit topological bijection `IncentiveNode ≃ Fin 5` ordering `U < S < X < T < Y`. -/
@[expose]
def incentiveNodeEquivFin : IncentiveNode ≃ Fin 5 where
  toFun
    | .U => 0
    | .S => 1
    | .X => 2
    | .T => 3
    | .Y => 4
  invFun
    | ⟨0, _⟩ => .U
    | ⟨1, _⟩ => .S
    | ⟨2, _⟩ => .X
    | ⟨3, _⟩ => .T
    | ⟨4, _⟩ => .Y
  left_inv v := by cases v <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance for `IncentiveNode` via `incentiveNodeEquivFin`. -/
scoped instance instFintypeIncentiveNode : Fintype IncentiveNode :=
  Fintype.ofEquiv (Fin 5) incentiveNodeEquivFin.symm

/-- Parent sets of each node in `IncentiveNode`:
- `S`: `∅`
- `U`: `∅`
- `X`: `{U}`
- `T`: `{S, U, X}`
- `Y`: `{U, T}` -/
@[expose]
def incentiveParents : IncentiveNode → Finset IncentiveNode
  | .S => ∅
  | .U => ∅
  | .X => {.U}
  | .T => {.S, .U, .X}
  | .Y => {.U, .T}

/-- The 5-node directed causal graph `incentiveDigraph` on `IncentiveNode`. -/
@[expose]
def incentiveDigraph : Digraph IncentiveNode where
  Adj j i := j ∈ incentiveParents i

/-- Exact 6-edge characterization `{S → T, U → T, U → X, U → Y, T → Y, X → T}` of
`incentiveDigraph`. -/
theorem incentiveDigraph_adj_iff (j i : IncentiveNode) :
    incentiveDigraph.Adj j i ↔
      (j = .S ∧ i = .T) ∨
      (j = .U ∧ i = .T) ∨
      (j = .U ∧ i = .X) ∨
      (j = .U ∧ i = .Y) ∨
      (j = .T ∧ i = .Y) ∨
      (j = .X ∧ i = .T) := by
  cases j <;> cases i <;> simp [incentiveDigraph, incentiveParents]

/-- **Acyclicity of the personalized incentive causal diagram**: `incentiveDigraph` is a DAG
(`Digraph.IsAcyclic`), witnessed by the topological numbering `U ↦ 0, S ↦ 1, X ↦ 2, T ↦ 3,
Y ↦ 4`. -/
theorem incentiveDigraph_isAcyclic : incentiveDigraph.IsAcyclic := by
  refine Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨incentiveNodeEquivFin, fun j i hij ↦ ?_⟩
  cases j <;> cases i <;> simp [incentiveDigraph, incentiveParents] at hij <;>
    decide

end CausalDiagram

/-! ### 2. Personalized Incentive DiscoSCM Realization -/

section IncentiveDiscoSCM

universe u₁ u₂ u₃

/-- Value domain `IncentiveDom U Feat Out` assigned to each node of `IncentiveNode`:
- `S ↦ ULift (Fin 3)` (experiment groups `0` random, `1` pure strategy, `2` mixed strategy)
- `U ↦ ULift U` (unit representation)
- `X ↦ ULift Feat` (pre-treatment features)
- `T ↦ ULift (Fin 2)` (binary incentive treatment)
- `Y ↦ ULift Out` (outcome variable), uniformly lifted to `Type (max u₁ u₂ u₃)`. -/
@[expose, reducible]
def IncentiveDom (U : Type u₁) (Feat : Type u₂) (Out : Type u₃) :
    IncentiveNode → Type (max u₁ u₂ u₃)
  | .S => ULift.{max u₁ u₂ u₃, 0} (Fin 3)
  | .U => ULift.{max u₂ u₃, u₁} U
  | .X => ULift.{max u₁ u₃, u₂} Feat
  | .T => ULift.{max u₁ u₂ u₃, 0} (Fin 2)
  | .Y => ULift.{max u₁ u₂, u₃} Out

/-- `DecidableEq` instance for each node's value domain `IncentiveDom U Feat Out v`. -/
scoped instance instDecidableEqIncentiveDom (U : Type u₁) (Feat : Type u₂) (Out : Type u₃)
    [DecidableEq U] [DecidableEq Feat] [DecidableEq Out] (v : IncentiveNode) :
    DecidableEq (IncentiveDom U Feat Out v) := by
  cases v <;> dsimp [IncentiveDom] <;> infer_instance

/-- Exogenous noise space `IncentiveNoise` for the personalized incentive DiscoSCM:
`(sNoise, randBit, mixBit, yNoise)` where `sNoise : Fin 3` drives group assignment,
`randBit : Fin 2` provides uniform randomization in group `0`, `mixBit : Fin 4` provides
exploratory randomness in group `2`, and `yNoise : Fin 2` drives individual outcome response. -/
abbrev IncentiveNoise : Type := Fin 3 × Fin 2 × Fin 4 × Fin 2

/-- Uniform noise distribution on `IncentiveNoise` (`Fin 3 × Fin 2 × Fin 4 × Fin 2`), under which
`sNoise`, `randBit`, `mixBit`, and `yNoise` are mutually independent uniform random variables. -/
@[expose]
noncomputable def incentiveNoiseDist : ProbDist IncentiveNoise :=
  uniformProbDist IncentiveNoise

/-- Structural equations for the personalized incentive `DiscoSCM`:
- `S`: assigned from `⟨e.1⟩ : ULift (Fin 3)`
- `U`: unit representation `⟨u⟩ : ULift U`
- `X`: pre-treatment features `⟨featFn u⟩ : ULift Feat`
- `T`:
  - for `S = ⟨0⟩` (random group): uniform coin flip `⟨e.2.1⟩ : ULift (Fin 2)`
  - for `S = ⟨1⟩` (pure strategy group): deterministic policy `purePolicy (parents ⟨.X, _⟩).down`
  - for `S = ⟨2⟩` (mixed strategy group): `mixPolicy (parents ⟨.X, _⟩).down e.2.2.1`
- `Y`: outcome `outcomeFn u (parents ⟨.T, _⟩).down e.2.2.2` determined by unit `u`, treatment `T`,
  and outcome noise `e.2.2.2`. -/
@[expose]
noncomputable def incentiveDiscoSCM {U : Type u₁} {Feat : Type u₂} {Out : Type u₃}
    [Fintype U] [Nonempty U]
    (unitDist : ProbDist U) (featFn : U → Feat) (purePolicy : Feat → Fin 2)
    (mixPolicy : Feat → Fin 4 → Fin 2) (outcomeFn : U → Fin 2 → Fin 2 → Out) :
    DiscoSCM U IncentiveNode IncentiveNoise (IncentiveDom U Feat Out) where
  unitDist := unitDist
  noiseDist := incentiveNoiseDist
  pa := incentiveParents
  mech
    | .S, _, e, _ => ⟨e.1⟩
    | .U, u, _, _ => ⟨u⟩
    | .X, u, _, _ => ⟨featFn u⟩
    | .T, _, e, parents =>
        let s : Fin 3 := (parents ⟨.S, by simp [incentiveParents]⟩).down
        let x : Feat := (parents ⟨.X, by simp [incentiveParents]⟩).down
        ⟨if s = 0 then e.2.1
         else if s = 1 then purePolicy x
         else mixPolicy x e.2.2.1⟩
    | .Y, u, e, parents =>
        let t : Fin 2 := (parents ⟨.T, by simp [incentiveParents]⟩).down
        ⟨outcomeFn u t e.2.2.2⟩

private lemma incentiveNoiseDist_apply (e : IncentiveNoise) :
    incentiveNoiseDist.1 e = (1 / 48 : ℝ) := by
  rw [incentiveNoiseDist, uniformProbDist_apply]
  simp only [Fintype.card_prod, Fintype.card_fin]
  norm_num

/-- The parent digraph of `incentiveDiscoSCM` equals `incentiveDigraph` and is acyclic. -/
theorem incentiveDiscoSCM_isAcyclic {U : Type u₁} {Feat : Type u₂} {Out : Type u₃}
    [Fintype U] [Nonempty U]
    (unitDist : ProbDist U) (featFn : U → Feat) (purePolicy : Feat → Fin 2)
    (mixPolicy : Feat → Fin 4 → Fin 2) (outcomeFn : U → Fin 2 → Fin 2 → Out) :
    (incentiveDiscoSCM unitDist featFn purePolicy mixPolicy outcomeFn).IsAcyclic :=
  incentiveDigraph_isAcyclic

private lemma incentive_outcome_eval {U : Type u₁} {Feat : Type u₂} {Out : Type u₃}
    [Fintype U] [Nonempty U]
    (unitDist : ProbDist U) (featFn : U → Feat) (purePolicy : Feat → Fin 2)
    (mixPolicy : Feat → Fin 4 → Fin 2) (outcomeFn : U → Fin 2 → Fin 2 → Out)
    (u : U) (e : IncentiveNoise) :
    ((incentiveDiscoSCM unitDist featFn purePolicy mixPolicy outcomeFn).outcome
      (incentiveDiscoSCM_isAcyclic unitDist featFn purePolicy mixPolicy outcomeFn)
      u e .S).down = e.1 ∧
    ((incentiveDiscoSCM unitDist featFn purePolicy mixPolicy outcomeFn).outcome
      (incentiveDiscoSCM_isAcyclic unitDist featFn purePolicy mixPolicy outcomeFn)
      u e .U).down = u ∧
    ((incentiveDiscoSCM unitDist featFn purePolicy mixPolicy outcomeFn).outcome
      (incentiveDiscoSCM_isAcyclic unitDist featFn purePolicy mixPolicy outcomeFn)
      u e .X).down = featFn u ∧
    ((incentiveDiscoSCM unitDist featFn purePolicy mixPolicy outcomeFn).outcome
      (incentiveDiscoSCM_isAcyclic unitDist featFn purePolicy mixPolicy outcomeFn)
      u e .T).down =
      (if e.1 = 0 then e.2.1 else if e.1 = 1 then purePolicy (featFn u)
       else mixPolicy (featFn u) e.2.2.1) ∧
    ((incentiveDiscoSCM unitDist featFn purePolicy mixPolicy outcomeFn).outcome
      (incentiveDiscoSCM_isAcyclic unitDist featFn purePolicy mixPolicy outcomeFn)
      u e .Y).down =
      outcomeFn u
        (if e.1 = 0 then e.2.1 else if e.1 = 1 then purePolicy (featFn u)
         else mixPolicy (featFn u) e.2.2.1)
        e.2.2.2 := by
  set M := incentiveDiscoSCM unitDist featFn purePolicy mixPolicy outcomeFn
  set hacyc := incentiveDiscoSCM_isAcyclic unitDist featFn purePolicy mixPolicy outcomeFn
  have hS : (M.outcome hacyc u e .S).down = e.1 :=
    congrArg ULift.down ((M.outcome_eq hacyc u e .S).trans rfl)
  have hU : (M.outcome hacyc u e .U).down = u :=
    congrArg ULift.down ((M.outcome_eq hacyc u e .U).trans rfl)
  have hX : (M.outcome hacyc u e .X).down = featFn u :=
    congrArg ULift.down ((M.outcome_eq hacyc u e .X).trans rfl)
  have hT : (M.outcome hacyc u e .T).down =
      (if e.1 = 0 then e.2.1 else if e.1 = 1 then purePolicy (featFn u)
       else mixPolicy (featFn u) e.2.2.1) := by
    have eqT := congrArg ULift.down (M.outcome_eq hacyc u e .T)
    rw [show (M.mech .T u e (fun j ↦ M.outcome hacyc u e j.1)).down =
      if (M.outcome hacyc u e .S).down = 0 then e.2.1
      else if (M.outcome hacyc u e .S).down = 1 then purePolicy (M.outcome hacyc u e .X).down
      else mixPolicy (M.outcome hacyc u e .X).down e.2.2.1 from rfl, hS, hX] at eqT
    exact eqT
  have hY : (M.outcome hacyc u e .Y).down =
      outcomeFn u
        (if e.1 = 0 then e.2.1 else if e.1 = 1 then purePolicy (featFn u)
         else mixPolicy (featFn u) e.2.2.1)
        e.2.2.2 := by
    have eqY := congrArg ULift.down (M.outcome_eq hacyc u e .Y)
    rw [show (M.mech .Y u e (fun j ↦ M.outcome hacyc u e j.1)).down =
      outcomeFn u (M.outcome hacyc u e .T).down e.2.2.2 from rfl, hT] at eqY
    exact eqY
  exact ⟨hS, hU, hX, hT, hY⟩

/-- Dependent assignment on a singleton node set `{v}` mapping its unique element to `val`. -/
@[expose, reducible]
def singletonDom (U : Type u₁) (Feat : Type u₂) (Out : Type u₃)
    (v : IncentiveNode) (val : IncentiveDom U Feat Out v) :
    ∀ i : ({v} : Finset IncentiveNode), IncentiveDom U Feat Out i.1 :=
  fun i ↦ cast (congrArg (IncentiveDom U Feat Out) (Finset.mem_singleton.mp i.2).symm) val

@[simp]
theorem singletonDom_mk (U : Type u₁) (Feat : Type u₂) (Out : Type u₃)
    (v : IncentiveNode) (val : IncentiveDom U Feat Out v)
    (h : v ∈ ({v} : Finset IncentiveNode)) :
    singletonDom U Feat Out v val ⟨v, h⟩ = val :=
  cast_eq _ val

private lemma factualOutcome_singleton_eq_iff {U : Type u₁} {Feat : Type u₂} {Out : Type u₃}
    [Fintype U] [Nonempty U]
    (M : DiscoSCM U IncentiveNode IncentiveNoise (IncentiveDom U Feat Out))
    (hacyc : M.IsAcyclic) (v : IncentiveNode) (val : IncentiveDom U Feat Out v)
    (u : U) (e : IncentiveNoise) :
    M.factualOutcome hacyc {v} u e = singletonDom U Feat Out v val ↔
      M.outcome hacyc u e v = val := by
  constructor
  · intro h
    have hi := congrArg (fun g : ∀ i : ({v} : Finset IncentiveNode),
      IncentiveDom U Feat Out i.1 ↦ g ⟨v, Finset.mem_singleton_self v⟩) h
    simp only [DiscoSCM.factualOutcome_apply, singletonDom_mk] at hi
    exact hi
  · intro h
    ext ⟨w, hw⟩
    rcases Finset.mem_singleton.mp hw with rfl
    rw [DiscoSCM.factualOutcome_apply, singletonDom_mk]
    exact h

/-- Counterfactual evaluation of outcome `Y` under `do(T = t)` in `incentiveDiscoSCM`:
`Y^d(t)(u, e) = outcomeFn u t e.2.2.2`, completely independent of group `S` and randomization
bits `(e.1, e.2.1, e.2.2.1)`. -/
theorem incentiveDiscoSCM_cf_Y {U : Type u₁} {Feat : Type u₂} {Out : Type u₃}
    [Fintype U] [Nonempty U]
    (unitDist : ProbDist U) (featFn : U → Feat) (purePolicy : Feat → Fin 2)
    (mixPolicy : Feat → Fin 4 → Fin 2) (outcomeFn : U → Fin 2 → Fin 2 → Out)
    (t : Fin 2) (u : U) (e : IncentiveNoise) :
    let M := incentiveDiscoSCM unitDist featFn purePolicy mixPolicy outcomeFn
    let hacyc := incentiveDiscoSCM_isAcyclic unitDist featFn purePolicy mixPolicy outcomeFn
    (M.counterfactualOutcome hacyc {.T} (singletonDom U Feat Out .T ⟨t⟩) {.Y} u e
        ⟨IncentiveNode.Y, Finset.mem_singleton_self _⟩).down =
      outcomeFn u t e.2.2.2 := by
  intro M hacyc
  rw [DiscoSCM.counterfactualOutcome_apply]
  set M' := M.intervene {.T} (singletonDom U Feat Out .T ⟨t⟩)
  have hacyc' := M.intervene_isAcyclic {.T} (singletonDom U Feat Out .T ⟨t⟩) hacyc
  have eqT := M'.outcome_eq hacyc' u e .T
  have hmemT : (IncentiveNode.T : IncentiveNode) ∈ ({IncentiveNode.T} : Finset IncentiveNode) :=
    Finset.mem_singleton_self _
  have hT_val : (M'.outcome hacyc' u e .T).down = t := by
    rw [DiscoSCM.intervene_mech_of_mem M {.T} (singletonDom U Feat Out .T ⟨t⟩) hmemT,
      singletonDom_mk] at eqT
    exact congrArg ULift.down eqT
  have eqY := M'.outcome_eq hacyc' u e .Y
  have hnot : (IncentiveNode.Y : IncentiveNode) ∉ ({IncentiveNode.T} : Finset IncentiveNode) := by
    decide
  rw [DiscoSCM.intervene_mech_of_notMem M {.T} (singletonDom U Feat Out .T ⟨t⟩) hnot] at eqY
  exact (congrArg ULift.down eqY).trans (by
    rw [show (M.mech .Y u e (fun j ↦ M'.outcome hacyc' u e j.1)).down =
      outcomeFn u (M'.outcome hacyc' u e .T).down e.2.2.2 from rfl, hT_val])

/-- **Random Group (`S = 0`)**: conditional on `S = 0`, treatment `T` is distributed uniformly
(`1 / 2` for each `t ∈ {0, 1}`) for every individual `u`. -/
theorem incentiveDiscoSCM_random_group_uniform {U : Type u₁} {Feat : Type u₂} {Out : Type u₃}
    [Fintype U] [Nonempty U] [DecidableEq U] [DecidableEq Feat] [DecidableEq Out]
    (unitDist : ProbDist U) (featFn : U → Feat) (purePolicy : Feat → Fin 2)
    (mixPolicy : Feat → Fin 4 → Fin 2) (outcomeFn : U → Fin 2 → Fin 2 → Out)
    (u : U) (t : Fin 2) :
    let M := incentiveDiscoSCM unitDist featFn purePolicy mixPolicy outcomeFn
    let hacyc := incentiveDiscoSCM_isAcyclic unitDist featFn purePolicy mixPolicy outcomeFn
    M.layer1CondProb hacyc {.T} (singletonDom U Feat Out .T ⟨t⟩)
      {.S} (singletonDom U Feat Out .S ⟨0⟩) u = 1 / 2 := by
  intro M hacyc
  rw [DiscoSCM.layer1CondProb_def]
  have hev := fun e ↦ incentive_outcome_eval unitDist featFn purePolicy mixPolicy outcomeFn u e
  have hS_iff : ∀ e, (M.factualOutcome hacyc {.S} u e = singletonDom U Feat Out .S ⟨0⟩) ↔
      e.1 = 0 := fun e ↦
    (factualOutcome_singleton_eq_iff M hacyc .S ⟨0⟩ u e).trans
      ⟨fun h ↦ (hev e).1.symm.trans (congrArg ULift.down h),
        fun h ↦ ULift.ext ((hev e).1.trans h)⟩
  have hT_iff : ∀ e, (M.factualOutcome hacyc {.T} u e = singletonDom U Feat Out .T ⟨t⟩) ↔
      (if e.1 = 0 then e.2.1 else if e.1 = 1 then purePolicy (featFn u)
       else mixPolicy (featFn u) e.2.2.1) = t := fun e ↦
    (factualOutcome_singleton_eq_iff M hacyc .T ⟨t⟩ u e).trans
      ⟨fun h ↦ (hev e).2.2.2.1.symm.trans (congrArg ULift.down h),
        fun h ↦ ULift.ext ((hev e).2.2.2.1.trans h)⟩
  have hnum_eq : (∑ e : IncentiveNoise,
      if M.factualOutcome hacyc {.T} u e = singletonDom U Feat Out .T ⟨t⟩ ∧
          M.factualOutcome hacyc {.S} u e = singletonDom U Feat Out .S ⟨0⟩
      then M.noiseDist.1 e else 0) =
      (∑ e : IncentiveNoise, if e.1 = 0 ∧ e.2.1 = t then (1 / 48 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp_rw [hS_iff e, hT_iff e]
    change (if _ then incentiveNoiseDist.1 e else 0) = _
    rw [incentiveNoiseDist_apply e]
    by_cases hs : e.1 = 0 <;> by_cases ht : e.2.1 = t <;> simp [hs, ht]
  have hden_eq : (∑ e : IncentiveNoise,
      if M.factualOutcome hacyc {.S} u e = singletonDom U Feat Out .S ⟨0⟩
      then M.noiseDist.1 e else 0) =
      (∑ e : IncentiveNoise, if e.1 = 0 then (1 / 48 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp_rw [hS_iff e]
    change (if _ then incentiveNoiseDist.1 e else 0) = _
    rw [incentiveNoiseDist_apply e]
  rw [hnum_eq, hden_eq]
  fin_cases t <;> simp [Fintype.sum_prod_type, Fin.sum_univ_three] <;> norm_num

/-- **Pure Strategy Group (`S = 1`)**: conditional on `S = 1`, treatment `T` is a deterministic
function `purePolicy (featFn u)` of the user's pre-treatment features `X`. -/
theorem incentiveDiscoSCM_pure_group_deterministic {U : Type u₁} {Feat : Type u₂} {Out : Type u₃}
    [Fintype U] [Nonempty U] [DecidableEq U] [DecidableEq Feat] [DecidableEq Out]
    (unitDist : ProbDist U) (featFn : U → Feat) (purePolicy : Feat → Fin 2)
    (mixPolicy : Feat → Fin 4 → Fin 2) (outcomeFn : U → Fin 2 → Fin 2 → Out)
    (u : U) :
    let M := incentiveDiscoSCM unitDist featFn purePolicy mixPolicy outcomeFn
    let hacyc := incentiveDiscoSCM_isAcyclic unitDist featFn purePolicy mixPolicy outcomeFn
    M.layer1CondProb hacyc {.T} (singletonDom U Feat Out .T ⟨purePolicy (featFn u)⟩)
      {.S} (singletonDom U Feat Out .S ⟨1⟩) u = 1 := by
  intro M hacyc
  rw [DiscoSCM.layer1CondProb_def]
  have hev := fun e ↦ incentive_outcome_eval unitDist featFn purePolicy mixPolicy outcomeFn u e
  have hS_iff : ∀ e, (M.factualOutcome hacyc {.S} u e = singletonDom U Feat Out .S ⟨1⟩) ↔
      e.1 = 1 := fun e ↦
    (factualOutcome_singleton_eq_iff M hacyc .S ⟨1⟩ u e).trans
      ⟨fun h ↦ (hev e).1.symm.trans (congrArg ULift.down h),
        fun h ↦ ULift.ext ((hev e).1.trans h)⟩
  have hT_iff : ∀ e,
      (M.factualOutcome hacyc {.T} u e = singletonDom U Feat Out .T ⟨purePolicy (featFn u)⟩) ↔
        (if e.1 = 0 then e.2.1 else if e.1 = 1 then purePolicy (featFn u)
         else mixPolicy (featFn u) e.2.2.1) = purePolicy (featFn u) := fun e ↦
    (factualOutcome_singleton_eq_iff M hacyc .T ⟨purePolicy (featFn u)⟩ u e).trans
      ⟨fun h ↦ (hev e).2.2.2.1.symm.trans (congrArg ULift.down h),
        fun h ↦ ULift.ext ((hev e).2.2.2.1.trans h)⟩
  have hnum_eq : (∑ e : IncentiveNoise,
      if M.factualOutcome hacyc {.T} u e = singletonDom U Feat Out .T ⟨purePolicy (featFn u)⟩ ∧
          M.factualOutcome hacyc {.S} u e = singletonDom U Feat Out .S ⟨1⟩
      then M.noiseDist.1 e else 0) =
      ∑ e : IncentiveNoise,
        if M.factualOutcome hacyc {.S} u e = singletonDom U Feat Out .S ⟨1⟩
        then M.noiseDist.1 e else 0 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp_rw [hS_iff e, hT_iff e]
    by_cases hs : e.1 = 1 <;> simp [hs]
  have hden_pos : 0 < ∑ e : IncentiveNoise,
      if M.factualOutcome hacyc {.S} u e = singletonDom U Feat Out .S ⟨1⟩
      then M.noiseDist.1 e else 0 := by
    have heq : (∑ e : IncentiveNoise,
        if M.factualOutcome hacyc {.S} u e = singletonDom U Feat Out .S ⟨1⟩
        then M.noiseDist.1 e else 0) =
        ∑ e : IncentiveNoise, if e.1 = 1 then (1 / 48 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp_rw [hS_iff e]
      change (if _ then incentiveNoiseDist.1 e else 0) = _
      rw [incentiveNoiseDist_apply e]
    rw [heq]
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Fin.sum_univ_three]
    norm_num
  rw [hnum_eq, div_self hden_pos.ne']

/-- **Mixed Strategy Group (`S = 2`)**: conditional on `S = 2`, treatment `T` follows the
feature-dependent stochastic policy `mixPolicy (featFn u)` over `Fin 4`:
`P(T = t | S = 2; u) = ∑ b : Fin 4, if mixPolicy (featFn u) b = t then (1 / 4 : ℝ) else 0`. -/
theorem incentiveDiscoSCM_mixed_group {U : Type u₁} {Feat : Type u₂} {Out : Type u₃}
    [Fintype U] [Nonempty U] [DecidableEq U] [DecidableEq Feat] [DecidableEq Out]
    (unitDist : ProbDist U) (featFn : U → Feat) (purePolicy : Feat → Fin 2)
    (mixPolicy : Feat → Fin 4 → Fin 2) (outcomeFn : U → Fin 2 → Fin 2 → Out)
    (u : U) (t : Fin 2) :
    let M := incentiveDiscoSCM unitDist featFn purePolicy mixPolicy outcomeFn
    let hacyc := incentiveDiscoSCM_isAcyclic unitDist featFn purePolicy mixPolicy outcomeFn
    M.layer1CondProb hacyc {.T} (singletonDom U Feat Out .T ⟨t⟩)
      {.S} (singletonDom U Feat Out .S ⟨2⟩) u =
      ∑ b : Fin 4, if mixPolicy (featFn u) b = t then (1 / 4 : ℝ) else 0 := by
  intro M hacyc
  rw [DiscoSCM.layer1CondProb_def]
  have hev := fun e ↦ incentive_outcome_eval unitDist featFn purePolicy mixPolicy outcomeFn u e
  have hS_iff : ∀ e, (M.factualOutcome hacyc {.S} u e = singletonDom U Feat Out .S ⟨2⟩) ↔
      e.1 = 2 := fun e ↦
    (factualOutcome_singleton_eq_iff M hacyc .S ⟨2⟩ u e).trans
      ⟨fun h ↦ (hev e).1.symm.trans (congrArg ULift.down h),
        fun h ↦ ULift.ext ((hev e).1.trans h)⟩
  have hT_iff : ∀ e, (M.factualOutcome hacyc {.T} u e = singletonDom U Feat Out .T ⟨t⟩) ↔
      (if e.1 = 0 then e.2.1 else if e.1 = 1 then purePolicy (featFn u)
       else mixPolicy (featFn u) e.2.2.1) = t := fun e ↦
    (factualOutcome_singleton_eq_iff M hacyc .T ⟨t⟩ u e).trans
      ⟨fun h ↦ (hev e).2.2.2.1.symm.trans (congrArg ULift.down h),
        fun h ↦ ULift.ext ((hev e).2.2.2.1.trans h)⟩
  have hnum_eq : (∑ e : IncentiveNoise,
      if M.factualOutcome hacyc {.T} u e = singletonDom U Feat Out .T ⟨t⟩ ∧
          M.factualOutcome hacyc {.S} u e = singletonDom U Feat Out .S ⟨2⟩
      then M.noiseDist.1 e else 0) =
      ∑ b : Fin 4, if mixPolicy (featFn u) b = t then (1 / 12 : ℝ) else 0 := by
    have h1 : (∑ e : IncentiveNoise,
        if M.factualOutcome hacyc {.T} u e = singletonDom U Feat Out .T ⟨t⟩ ∧
            M.factualOutcome hacyc {.S} u e = singletonDom U Feat Out .S ⟨2⟩
        then M.noiseDist.1 e else 0) =
        ∑ e : IncentiveNoise,
          if e.1 = 2 ∧ mixPolicy (featFn u) e.2.2.1 = t then (1 / 48 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp_rw [hS_iff e, hT_iff e]
      change (if _ then incentiveNoiseDist.1 e else 0) = _
      rw [incentiveNoiseDist_apply e]
      rcases eq_or_ne e.1 2 with hs | hs
      · simp [hs, and_comm]
      · simp [hs]
    rw [h1]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
    have h0 : (∑ x : Fin 2, ∑ x_1 : Fin 4, ∑ x_2 : Fin 2,
        if (0 : Fin 3) = 2 ∧ mixPolicy (featFn u) x_1 = t then (1 / 48 : ℝ) else 0) = 0 := by
      simp
    have h1' : (∑ x : Fin 2, ∑ x_1 : Fin 4, ∑ x_2 : Fin 2,
        if (1 : Fin 3) = 2 ∧ mixPolicy (featFn u) x_1 = t then (1 / 48 : ℝ) else 0) = 0 := by
      simp
    rw [h0, h1', zero_add, zero_add]
    simp only [true_and, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> norm_num
  have hden_eq : (∑ e : IncentiveNoise,
      if M.factualOutcome hacyc {.S} u e = singletonDom U Feat Out .S ⟨2⟩
      then M.noiseDist.1 e else 0) = (1 / 3 : ℝ) := by
    have h1 : (∑ e : IncentiveNoise,
        if M.factualOutcome hacyc {.S} u e = singletonDom U Feat Out .S ⟨2⟩
        then M.noiseDist.1 e else 0) =
        ∑ e : IncentiveNoise, if e.1 = 2 then (1 / 48 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp_rw [hS_iff e]
      change (if _ then incentiveNoiseDist.1 e else 0) = _
      rw [incentiveNoiseDist_apply e]
    rw [h1]
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Fin.sum_univ_three]
    norm_num
  rw [hnum_eq, hden_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> norm_num

/-- **Interventional outcome law in `incentiveDiscoSCM`**: for every individual `u` and
treatment `t ∈ {0, 1}`, `P(Y^d(t) = y; u)` equals the explicit structural sum over `e.2.2.2`. -/
theorem incentiveDiscoSCM_layer2Prob_eq_sum {U : Type u₁} {Feat : Type u₂} {Out : Type u₃}
    [Fintype U] [Nonempty U] [DecidableEq U] [DecidableEq Feat] [DecidableEq Out]
    (unitDist : ProbDist U) (featFn : U → Feat) (purePolicy : Feat → Fin 2)
    (mixPolicy : Feat → Fin 4 → Fin 2) (outcomeFn : U → Fin 2 → Fin 2 → Out)
    (u : U) (t : Fin 2) (y : Out) :
    let M := incentiveDiscoSCM unitDist featFn purePolicy mixPolicy outcomeFn
    let hacyc := incentiveDiscoSCM_isAcyclic unitDist featFn purePolicy mixPolicy outcomeFn
    M.layer2Prob hacyc {.T} (singletonDom U Feat Out .T ⟨t⟩)
      {.Y} (singletonDom U Feat Out .Y ⟨y⟩) u =
      (∑ e : IncentiveNoise, if outcomeFn u t e.2.2.2 = y then M.noiseDist.1 e else 0) := by
  intro M hacyc
  rw [DiscoSCM.layer2Prob_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hcf := incentiveDiscoSCM_cf_Y unitDist featFn purePolicy mixPolicy outcomeFn t u e
  have heq : (M.counterfactualOutcome hacyc {.T} (singletonDom U Feat Out .T ⟨t⟩)
      {.Y} u e = singletonDom U Feat Out .Y ⟨y⟩) ↔ outcomeFn u t e.2.2.2 = y := by
    constructor
    · intro h
      have hi := congrArg (fun f : ∀ i : ({IncentiveNode.Y} : Finset IncentiveNode),
        IncentiveDom U Feat Out i.1 ↦ (f ⟨IncentiveNode.Y, Finset.mem_singleton_self _⟩).down) h
      simp only [DiscoSCM.counterfactualOutcome_apply] at hi
      exact hcf.symm.trans hi
    · intro h
      ext ⟨w, hw⟩
      rcases Finset.mem_singleton.mp hw with rfl
      rw [DiscoSCM.counterfactualOutcome_apply, singletonDom_mk]
      exact ULift.ext (hcf.trans h)
  simp [heq]

private lemma incentiveDiscoSCM_layer2_Y_eq {U : Type u₁} {Feat : Type u₂} {Out : Type u₃}
    [Fintype U] [Nonempty U] [DecidableEq U] [DecidableEq Feat] [DecidableEq Out]
    (unitDist : ProbDist U) (featFn : U → Feat) (purePolicy : Feat → Fin 2)
    (mixPolicy : Feat → Fin 4 → Fin 2) (outcomeFn : U → Fin 2 → Fin 2 → Out)
    (u : U) (t : Fin 2) (y : Out) :
    let M := incentiveDiscoSCM unitDist featFn purePolicy mixPolicy outcomeFn
    let hacyc := incentiveDiscoSCM_isAcyclic unitDist featFn purePolicy mixPolicy outcomeFn
    M.layer2Prob hacyc {.T} (singletonDom U Feat Out .T ⟨t⟩)
      {.Y} (singletonDom U Feat Out .Y ⟨y⟩) u =
      ∑ b : Fin 2, if outcomeFn u t b = y then (1 / 2 : ℝ) else 0 := by
  intro M hacyc
  rw [incentiveDiscoSCM_layer2Prob_eq_sum]
  have h1 : (∑ e : IncentiveNoise, if outcomeFn u t e.2.2.2 = y then M.noiseDist.1 e else 0) =
      ∑ e : IncentiveNoise, if outcomeFn u t e.2.2.2 = y then (1 / 48 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    change (if _ then incentiveNoiseDist.1 e else 0) = _
    rw [incentiveNoiseDist_apply e]
  rw [h1]
  rw [Fintype.sum_equiv
    { toFun := fun e : IncentiveNoise ↦ (e.2.2.2, (e.1, e.2.1, e.2.2.1))
      invFun := fun p ↦ (p.2.1, p.2.2.1, p.2.2.2, p.1)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _, _⟩⟩ ↦ rfl }
    (fun e ↦ if outcomeFn u t e.2.2.2 = y then (1 / 48 : ℝ) else 0)
    (fun p ↦ if outcomeFn u t p.1 = y then (1 / 48 : ℝ) else 0) (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hy : outcomeFn u t b = y
  · simp [hy]
    norm_num
  · simp [hy]

/-- Conditioning `Y` on `(T = t, U = u)` in `incentiveDiscoSCM` whenever `P(T = t; u) > 0`
recovers `layer2Prob`, establishing Distribution-Consistency `P(y_t; u) = P(y | t; u)`. -/
theorem incentiveDiscoSCM_distribution_consistent {U : Type u₁} {Feat : Type u₂} {Out : Type u₃}
    [Fintype U] [Nonempty U] [DecidableEq U] [DecidableEq Feat] [DecidableEq Out]
    (unitDist : ProbDist U) (featFn : U → Feat) (purePolicy : Feat → Fin 2)
    (mixPolicy : Feat → Fin 4 → Fin 2) (outcomeFn : U → Fin 2 → Fin 2 → Out)
    (u : U) (t : Fin 2) (y : Out)
    (ht_pos : 0 < (incentiveDiscoSCM unitDist featFn purePolicy mixPolicy outcomeFn).layer1Prob
      (incentiveDiscoSCM_isAcyclic unitDist featFn purePolicy mixPolicy outcomeFn)
      {.T} (singletonDom U Feat Out .T ⟨t⟩) u) :
    let M := incentiveDiscoSCM unitDist featFn purePolicy mixPolicy outcomeFn
    let hacyc := incentiveDiscoSCM_isAcyclic unitDist featFn purePolicy mixPolicy outcomeFn
    M.layer2Prob hacyc {.T} (singletonDom U Feat Out .T ⟨t⟩)
      {.Y} (singletonDom U Feat Out .Y ⟨y⟩) u =
      M.layer1CondProb hacyc {.Y} (singletonDom U Feat Out .Y ⟨y⟩)
        {.T} (singletonDom U Feat Out .T ⟨t⟩) u := by
  intro M hacyc
  rw [incentiveDiscoSCM_layer2Prob_eq_sum, DiscoSCM.layer1CondProb_def]
  have hev := fun e ↦ incentive_outcome_eval unitDist featFn purePolicy mixPolicy outcomeFn u e
  let tSched : Fin 3 × Fin 2 × Fin 4 → Fin 2 := fun q ↦
    if q.1 = 0 then q.2.1 else if q.1 = 1 then purePolicy (featFn u)
    else mixPolicy (featFn u) q.2.2
  have hsplit : ∀ f : IncentiveNoise → ℝ,
      (∑ e : IncentiveNoise, f e) =
        ∑ q : Fin 3 × Fin 2 × Fin 4, ∑ b : Fin 2, f (q.1, q.2.1, q.2.2, b) := fun f ↦ by
    rw [← Fintype.sum_prod_type (f := fun p : (Fin 3 × Fin 2 × Fin 4) × Fin 2 ↦
      f (p.1.1, p.1.2.1, p.1.2.2, p.2))]
    exact Fintype.sum_equiv
      { toFun := fun e ↦ ((e.1, e.2.1, e.2.2.1), e.2.2.2)
        invFun := fun p ↦ (p.1.1, p.1.2.1, p.1.2.2, p.2)
        left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl } f _ fun _ ↦ rfl
  have hnoise : ∀ e : IncentiveNoise, M.noiseDist.1 e = (1 / 48 : ℝ) := fun e ↦
    incentiveNoiseDist_apply e
  have hY_iff : ∀ e, (M.factualOutcome hacyc {.Y} u e = singletonDom U Feat Out .Y ⟨y⟩) ↔
      outcomeFn u (tSched (e.1, e.2.1, e.2.2.1)) e.2.2.2 = y := fun e ↦
    (factualOutcome_singleton_eq_iff M hacyc .Y ⟨y⟩ u e).trans
      ⟨fun h ↦ (hev e).2.2.2.2.symm.trans (congrArg ULift.down h),
        fun h ↦ ULift.ext ((hev e).2.2.2.2.trans h)⟩
  have hT_iff : ∀ e, (M.factualOutcome hacyc {.T} u e = singletonDom U Feat Out .T ⟨t⟩) ↔
      tSched (e.1, e.2.1, e.2.2.1) = t := fun e ↦
    (factualOutcome_singleton_eq_iff M hacyc .T ⟨t⟩ u e).trans
      ⟨fun h ↦ (hev e).2.2.2.1.symm.trans (congrArg ULift.down h),
        fun h ↦ ULift.ext ((hev e).2.2.2.1.trans h)⟩
  have hL : (∑ e : IncentiveNoise, if outcomeFn u t e.2.2.2 = y then M.noiseDist.1 e else 0) =
      24 * (∑ b : Fin 2, if outcomeFn u t b = y then (1 / 48 : ℝ) else 0) := by
    rw [hsplit]
    simp_rw [hnoise]
    rw [Finset.sum_comm]
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    split_ifs <;> norm_num
  have hnum : (∑ e : IncentiveNoise,
      if M.factualOutcome hacyc {.Y} u e = singletonDom U Feat Out .Y ⟨y⟩ ∧
          M.factualOutcome hacyc {.T} u e = singletonDom U Feat Out .T ⟨t⟩
      then M.noiseDist.1 e else 0) =
      (∑ q : Fin 3 × Fin 2 × Fin 4, if tSched q = t then (1 : ℝ) else 0) *
        (∑ b : Fin 2, if outcomeFn u t b = y then (1 / 48 : ℝ) else 0) := by
    rw [hsplit, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp_rw [hY_iff, hT_iff, hnoise]
    by_cases hqt : tSched q = t <;> by_cases hyb : outcomeFn u t b = y <;>
      simp [hqt, hyb]
  have hden : (∑ e : IncentiveNoise,
      if M.factualOutcome hacyc {.T} u e = singletonDom U Feat Out .T ⟨t⟩
      then M.noiseDist.1 e else 0) =
      (∑ q : Fin 3 × Fin 2 × Fin 4, if tSched q = t then (1 : ℝ) else 0) * (1 / 24 : ℝ) := by
    rw [hsplit, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp_rw [hT_iff, hnoise]
    by_cases hqt : tSched q = t
    · simp [hqt]
      norm_num
    · simp [hqt]
  have hq_pos : 0 < ∑ q : Fin 3 × Fin 2 × Fin 4, if tSched q = t then (1 : ℝ) else 0 := by
    rw [DiscoSCM.layer1Prob_def] at ht_pos
    have ht_pos' : 0 < ∑ e : IncentiveNoise,
        if M.factualOutcome hacyc {.T} u e = singletonDom U Feat Out .T ⟨t⟩
        then M.noiseDist.1 e else 0 := ht_pos
    rw [hden] at ht_pos'
    linarith
  rw [hL, hnum, hden]
  have hq_ne : (∑ q : Fin 3 × Fin 2 × Fin 4, if tSched q = t then (1 : ℝ) else 0) ≠ 0 :=
    hq_pos.ne'
  field_simp

/-- Alias for `incentiveDiscoSCM_distribution_consistent`: under `P(T = t; u) > 0`, Layer 2
interventional probability equals Layer 1 conditional probability. -/
theorem incentiveDiscoSCM_layer2_eq_layer1Cond {U : Type u₁} {Feat : Type u₂} {Out : Type u₃}
    [Fintype U] [Nonempty U] [DecidableEq U] [DecidableEq Feat] [DecidableEq Out]
    (unitDist : ProbDist U) (featFn : U → Feat) (purePolicy : Feat → Fin 2)
    (mixPolicy : Feat → Fin 4 → Fin 2) (outcomeFn : U → Fin 2 → Fin 2 → Out)
    (u : U) (t : Fin 2) (y : Out)
    (ht_pos : 0 < (incentiveDiscoSCM unitDist featFn purePolicy mixPolicy outcomeFn).layer1Prob
      (incentiveDiscoSCM_isAcyclic unitDist featFn purePolicy mixPolicy outcomeFn)
      {.T} (singletonDom U Feat Out .T ⟨t⟩) u) :
    let M := incentiveDiscoSCM unitDist featFn purePolicy mixPolicy outcomeFn
    let hacyc := incentiveDiscoSCM_isAcyclic unitDist featFn purePolicy mixPolicy outcomeFn
    M.layer2Prob hacyc {.T} (singletonDom U Feat Out .T ⟨t⟩)
      {.Y} (singletonDom U Feat Out .Y ⟨y⟩) u =
      M.layer1CondProb hacyc {.Y} (singletonDom U Feat Out .Y ⟨y⟩)
        {.T} (singletonDom U Feat Out .T ⟨t⟩) u :=
  incentiveDiscoSCM_distribution_consistent unitDist featFn purePolicy mixPolicy outcomeFn
    u t y ht_pos

/-- `incentiveDiscoSCM` satisfies `DiscoSCM.IsDistributionConsistent` for treatment `{.T}` and
outcome `{.Y}` across all individuals `u : U`. -/
theorem incentiveDiscoSCM_isDistributionConsistent {U : Type u₁} {Feat : Type u₂} {Out : Type u₃}
    [Fintype U] [Nonempty U] [DecidableEq U] [DecidableEq Feat] [DecidableEq Out]
    (unitDist : ProbDist U) (featFn : U → Feat) (purePolicy : Feat → Fin 2)
    (mixPolicy : Feat → Fin 4 → Fin 2) (outcomeFn : U → Fin 2 → Fin 2 → Out) :
    let M := incentiveDiscoSCM unitDist featFn purePolicy mixPolicy outcomeFn
    let hacyc := incentiveDiscoSCM_isAcyclic unitDist featFn purePolicy mixPolicy outcomeFn
    M.IsDistributionConsistent hacyc {.T} {.Y} := by
  intro M hacyc u x y hx_pos
  have hx_eq : x = singletonDom U Feat Out .T (x ⟨.T, Finset.mem_singleton_self _⟩) := by
    ext ⟨w, hw⟩
    rcases Finset.mem_singleton.mp hw with rfl
    rfl
  have hy_eq : y = singletonDom U Feat Out .Y (y ⟨.Y, Finset.mem_singleton_self _⟩) := by
    ext ⟨w, hw⟩
    rcases Finset.mem_singleton.mp hw with rfl
    rfl
  have hx_pos' : 0 < M.layer1Prob hacyc {.T}
      (singletonDom U Feat Out .T ⟨(x ⟨.T, Finset.mem_singleton_self _⟩).down⟩) u := by
    rwa [← hx_eq]
  have hgoal := incentiveDiscoSCM_distribution_consistent unitDist featFn purePolicy mixPolicy
    outcomeFn u (x ⟨.T, Finset.mem_singleton_self _⟩).down
    (y ⟨.Y, Finset.mem_singleton_self _⟩).down hx_pos'
  rwa [← hx_eq, ← hy_eq] at hgoal

end IncentiveDiscoSCM

/-! ### 3. Two InfoAgg Dimensions and Concrete Intended-Domain Witness -/

section TwoInfoAggDimensions

/-- **First InfoAgg dimension (Evidence Abduction over population `U`)**: given uniform prior on
`U` and evidence likelihood `L : U → ℝ`, the abducted posterior $U(e)$ is `bayesPosterior`. -/
@[expose]
noncomputable def incentiveAbductPosterior {U : Type*} [Fintype U] [Nonempty U]
    (L : U → ℝ) (hL : ∀ u, 0 ≤ L u)
    (hpos : 0 < ∑ u, (uniformProbDist U).1 u * L u) : ProbDist U :=
  bayesPosterior (uniformProbDist U) L hL hpos

/-- Definitional unfolding of `incentiveAbductPosterior`. -/
theorem incentiveAbductPosterior_def {U : Type*} [Fintype U] [Nonempty U]
    (L : U → ℝ) (hL : ∀ u, 0 ≤ L u)
    (hpos : 0 < ∑ u, (uniformProbDist U).1 u * L u) :
    incentiveAbductPosterior L hL hpos = bayesPosterior (uniformProbDist U) L hL hpos :=
  rfl

/-- For two conditionally independent evidence traces $e_1, e_2$ given unit $U = u$, the joint
abducted posterior $U(e_1, e_2)$ equals the InfoAgg combination $U(e_1) \cupplus U(e_2)$. -/
theorem incentiveAbductPosterior_indep_eq_infoAgg {U : Type*} [Fintype U] [Nonempty U]
    (L₁ L₂ : U → ℝ) (hL₁ : ∀ u, 0 ≤ L₁ u) (hL₂ : ∀ u, 0 ≤ L₂ u)
    (hpos₁ : 0 < ∑ u, (uniformProbDist U).1 u * L₁ u)
    (hpos₂ : 0 < ∑ u, (uniformProbDist U).1 u * L₂ u)
    (hpos₁₂ : 0 < ∑ u, (uniformProbDist U).1 u * (L₁ u * L₂ u)) :
    incentiveAbductPosterior (fun u ↦ L₁ u * L₂ u) (fun u ↦ mul_nonneg (hL₁ u) (hL₂ u)) hpos₁₂ =
      infoAgg (incentiveAbductPosterior L₁ hL₁ hpos₁)
        (incentiveAbductPosterior L₂ hL₂ hpos₂) := by
  have hcard_pos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hZ₁_pos : 0 < ∑ u, L₁ u := by
    simp only [uniformProbDist_apply, one_div, ← Finset.mul_sum] at hpos₁
    exact pos_of_mul_pos_right hpos₁ (by positivity)
  have hZ₂_pos : 0 < ∑ u, L₂ u := by
    simp only [uniformProbDist_apply, one_div, ← Finset.mul_sum] at hpos₂
    exact pos_of_mul_pos_right hpos₂ (by positivity)
  have hZ₁₂_pos : 0 < ∑ u, L₁ u * L₂ u := by
    simp only [uniformProbDist_apply, one_div, ← Finset.mul_sum] at hpos₁₂
    exact pos_of_mul_pos_right hpos₁₂ (by positivity)
  have hov : 0 < overlapMass (incentiveAbductPosterior L₁ hL₁ hpos₁)
      (incentiveAbductPosterior L₂ hL₂ hpos₂) := by
    rw [overlapMass_def]
    have hterm : ∀ u,
        (incentiveAbductPosterior L₁ hL₁ hpos₁).1 u *
          (incentiveAbductPosterior L₂ hL₂ hpos₂).1 u =
        (L₁ u * L₂ u) / ((∑ v, L₁ v) * (∑ v, L₂ v)) := fun u ↦ by
      simp only [incentiveAbductPosterior, bayesPosterior_apply, uniformProbDist_apply, one_div,
        ← Finset.mul_sum]
      have hcard_ne : (Fintype.card U : ℝ) ≠ 0 := hcard_pos.ne'
      field_simp
    simp_rw [hterm, ← Finset.sum_div]
    exact div_pos hZ₁₂_pos (mul_pos hZ₁_pos hZ₂_pos)
  ext u
  rw [infoAgg_apply_of_overlap_pos hov u, overlapMass_def]
  simp only [incentiveAbductPosterior, bayesPosterior_apply, uniformProbDist_apply, one_div,
    ← Finset.mul_sum]
  have hcard_ne : (Fintype.card U : ℝ) ≠ 0 := hcard_pos.ne'
  have hZ₁_ne : (∑ v, L₁ v) ≠ 0 := hZ₁_pos.ne'
  have hZ₂_ne : (∑ v, L₂ v) ≠ 0 := hZ₂_pos.ne'
  have hZ₁₂_ne : (∑ v, L₁ v * L₂ v) ≠ 0 := hZ₁₂_pos.ne'
  have hsum_prod : (∑ v, ((Fintype.card U : ℝ)⁻¹ * L₁ v / ((Fintype.card U : ℝ)⁻¹ * ∑ w, L₁ w)) *
      ((Fintype.card U : ℝ)⁻¹ * L₂ v / ((Fintype.card U : ℝ)⁻¹ * ∑ w, L₂ w))) =
      (∑ v, L₁ v * L₂ v) / ((∑ w, L₁ w) * (∑ w, L₂ w)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    field_simp
  rw [hsum_prod]
  field_simp

/-- **Second InfoAgg dimension (Personalized Incentive Allocation Strategy)**: combining the
treatment prior $P^c \in \mathrm{ProbDist}(\mathrm{Fin}\,2)$ with individual treatment
preference information $P(\cdot \mid U = u) \in \mathrm{ProbDist}(\mathrm{Fin}\,2)$ yields
$P^c(\cdot) \cupplus P(\cdot \mid U = u)$. -/
noncomputable def personalizedTreatmentDist (priorT : ProbDist (Fin 2))
    (unitPref : ProbDist (Fin 2)) : ProbDist (Fin 2) :=
  infoAgg priorT unitPref

/-- Definitional unfolding of `personalizedTreatmentDist`. -/
theorem personalizedTreatmentDist_def (priorT unitPref : ProbDist (Fin 2)) :
    personalizedTreatmentDist priorT unitPref = infoAgg priorT unitPref := by
  rfl

/-- Concrete non-degenerate intended-domain witness on a 2-unit, 2-feature, binary-outcome
personalized incentive DiscoSCM verifying:
1. Acyclicity of the 5-node DAG (`incentiveDigraph.IsAcyclic`);
2. Distinct behavior across all three experiment arms (`S = 0` random `1/2`, `S = 1` deterministic
   `1` or `0`, `S = 2` non-uniform mixed `3/4` vs `1/4`);
3. Full Distribution-Consistency `M.IsDistributionConsistent hacyc {.T} {.Y}`, Individual-Level
   Valuation equality across Layers 1–3 (`M.individual_valuation_eq`), and Population-Level
   Abduction–Valuation–Reduction (`M.population_valuation_eq`) on random-group and pure-strategy
   traces (`3/4` vs `1`);
4. Personalized treatment allocation `P^c ∪plus P(· | u₀)` evaluating to `(3/4, 1/4)`. -/
theorem concrete_incentive_witness :
    let unitDist := uniformProbDist (Fin 2)
    let featFn : Fin 2 → Fin 2 := fun u ↦ u
    let purePolicy : Fin 2 → Fin 2 := fun x ↦ x
    let mixPolicy : Fin 2 → Fin 4 → Fin 2 := fun x b ↦
      if x = 0 then (if b = 0 then 0 else 1) else (if b = 0 then 1 else 0)
    let outcomeFn : Fin 2 → Fin 2 → Fin 2 → Fin 2 := fun u t b ↦
      if u = 0 then (if t = 1 then b else 0) else 1
    let M := incentiveDiscoSCM unitDist featFn purePolicy mixPolicy outcomeFn
    let hacyc := incentiveDiscoSCM_isAcyclic unitDist featFn purePolicy mixPolicy outcomeFn
    let t1 := singletonDom (Fin 2) (Fin 2) (Fin 2) .T ⟨1⟩
    let y1 := singletonDom (Fin 2) (Fin 2) (Fin 2) .Y ⟨1⟩
    let evRand : Fin 2 → IncentiveNoise → Prop := fun _ e ↦ e.1 = 0
    let evPure : Fin 2 → IncentiveNoise → Prop := fun u e ↦
      M.factualOutcome hacyc {.S} u e = singletonDom (Fin 2) (Fin 2) (Fin 2) .S ⟨1⟩ ∧
      M.factualOutcome hacyc {.T} u e = t1
    M.IsAcyclic ∧
    M.layer1CondProb hacyc {.T} t1 {.S} (singletonDom (Fin 2) (Fin 2) (Fin 2) .S ⟨0⟩) 0 = 1 / 2 ∧
    M.layer1CondProb hacyc {.T} (singletonDom (Fin 2) (Fin 2) (Fin 2) .T ⟨0⟩)
      {.S} (singletonDom (Fin 2) (Fin 2) (Fin 2) .S ⟨1⟩) 0 = 1 ∧
    M.layer1CondProb hacyc {.T} t1 {.S} (singletonDom (Fin 2) (Fin 2) (Fin 2) .S ⟨2⟩) 0 = 3 / 4 ∧
    M.layer1CondProb hacyc {.T} t1 {.S} (singletonDom (Fin 2) (Fin 2) (Fin 2) .S ⟨2⟩) 1 = 1 / 4 ∧
    M.IsDistributionConsistent hacyc {.T} {.Y} ∧
    (∃ noisePair : ProbDist (IncentiveNoise × IncentiveNoise),
      (∀ e e_x, noisePair.1 (e, e_x) = M.noiseDist.1 e * M.noiseDist.1 e_x) ∧
      M.condCounterfactualProb hacyc {.T} t1 {.Y} y1 (evRand 0) noisePair 0 =
        M.layer2Prob hacyc {.T} t1 {.Y} y1 0 ∧
      M.layer2Prob hacyc {.T} t1 {.Y} y1 0 = M.layer1CondProb hacyc {.Y} y1 {.T} t1 0 ∧
      M.layer2Prob hacyc {.T} t1 {.Y} y1 0 = 1 / 2) ∧
    M.populationCounterfactualCondProb hacyc {.T} t1 {.Y} y1 evRand = 3 / 4 ∧
    M.populationCounterfactualCondProb hacyc {.T} t1 {.Y} y1 evPure = 1 ∧
    ∃ (priorT unitPref : PosProbDist (Fin 2)),
      (personalizedTreatmentDist (priorT : ProbDist (Fin 2)) (unitPref : ProbDist (Fin 2))).1 1 =
        3 / 4 := by
  intro unitDist featFn purePolicy mixPolicy outcomeFn M hacyc t1 y1 evRand evPure
  have hdc : M.IsDistributionConsistent hacyc {.T} {.Y} :=
    incentiveDiscoSCM_isDistributionConsistent unitDist featFn purePolicy mixPolicy outcomeFn
  have ht0_pos : 0 < M.layer1Prob hacyc {.T} t1 0 := by
    rw [DiscoSCM.layer1Prob_def]
    have hev := fun e ↦ incentive_outcome_eval unitDist featFn purePolicy mixPolicy outcomeFn 0 e
    have hmem : ((0 : Fin 3), (1 : Fin 2), (0 : Fin 4), (0 : Fin 2)) ∈ Finset.univ :=
      Finset.mem_univ _
    have hle : (1 / 48 : ℝ) ≤ ∑ e : IncentiveNoise,
        if M.factualOutcome hacyc {.T} 0 e = t1 then M.noiseDist.1 e else 0 := by
      refine le_trans ?_ (Finset.single_le_sum (fun e _ ↦ by
        split_ifs <;> [exact M.noiseDist.nonneg e; exact le_rfl]) hmem)
      have hT : M.factualOutcome hacyc {.T} 0 (0, 1, 0, 0) = t1 :=
        (factualOutcome_singleton_eq_iff M hacyc .T ⟨1⟩ 0 (0, 1, 0, 0)).mpr
          (ULift.ext (by simpa using (hev (0, 1, 0, 0)).2.2.2.1))
      have hnoise : M.noiseDist.1 (0, 1, 0, 0) = (1 / 48 : ℝ) :=
        incentiveNoiseDist_apply (0, 1, 0, 0)
      rw [hT]
      simp [hnoise]
    linarith
  have hL2_0 : M.layer2Prob hacyc {.T} t1 {.Y} y1 0 = 1 / 2 := by
    rw [incentiveDiscoSCM_layer2_Y_eq]
    simp [outcomeFn]
  have hL2_1 : M.layer2Prob hacyc {.T} t1 {.Y} y1 1 = 1 := by
    rw [incentiveDiscoSCM_layer2_Y_eq]
    simp [outcomeFn]
  have hevRand_sum : ∀ u : Fin 2,
      (∑ e : IncentiveNoise, if evRand u e then M.noiseDist.1 e else 0) = 1 / 3 := fun u ↦ by
    have h1 : (∑ e : IncentiveNoise, if evRand u e then M.noiseDist.1 e else 0) =
        ∑ e : IncentiveNoise, if e.1 = 0 then (1 / 48 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      change (if e.1 = 0 then incentiveNoiseDist.1 e else 0) = _
      rw [incentiveNoiseDist_apply e]
    rw [h1]
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Fin.sum_univ_three]
    norm_num
  have hevRand_pos : 0 < M.evidenceMarginalProb evRand := by
    rw [DiscoSCM.evidenceMarginalProb_def]
    simp_rw [hevRand_sum]
    simp [M, incentiveDiscoSCM, unitDist, uniformProbDist_apply]
  have hevPure_0 :
      (∑ e : IncentiveNoise, if evPure 0 e then M.noiseDist.1 e else 0) = 0 := by
    have hev := fun e ↦ incentive_outcome_eval unitDist featFn purePolicy mixPolicy outcomeFn 0 e
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hiff : evPure 0 e ↔ False := by
      rw [iff_false]
      rintro ⟨hS, hT⟩
      have hS1 : (M.outcome hacyc 0 e .S).down = 1 :=
        congrArg ULift.down ((factualOutcome_singleton_eq_iff M hacyc .S ⟨1⟩ 0 e).mp hS)
      have hT1 : (M.outcome hacyc 0 e .T).down = 1 :=
        congrArg ULift.down ((factualOutcome_singleton_eq_iff M hacyc .T ⟨1⟩ 0 e).mp hT)
      rw [(hev e).1] at hS1
      rw [(hev e).2.2.2.1, hS1] at hT1
      simp [purePolicy, featFn] at hT1
    simp [hiff]
  have hevPure_1 :
      (∑ e : IncentiveNoise, if evPure 1 e then M.noiseDist.1 e else 0) = 1 / 3 := by
    have hev := fun e ↦ incentive_outcome_eval unitDist featFn purePolicy mixPolicy outcomeFn 1 e
    have h1 : (∑ e : IncentiveNoise, if evPure 1 e then M.noiseDist.1 e else 0) =
        ∑ e : IncentiveNoise, if e.1 = 1 then (1 / 48 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hiff : evPure 1 e ↔ e.1 = 1 := by
        dsimp [evPure]
        rw [factualOutcome_singleton_eq_iff M hacyc .S ⟨1⟩ 1 e,
          factualOutcome_singleton_eq_iff M hacyc .T ⟨1⟩ 1 e]
        have hS1 : (M.outcome hacyc 1 e .S = ⟨1⟩) ↔ e.1 = 1 :=
          ⟨fun h ↦ (hev e).1.symm.trans (congrArg ULift.down h),
            fun h ↦ ULift.ext ((hev e).1.trans h)⟩
        have hT1 : (M.outcome hacyc 1 e .T = ⟨1⟩) ↔
            (if e.1 = 0 then e.2.1 else if e.1 = 1 then purePolicy (featFn 1)
             else mixPolicy (featFn 1) e.2.2.1) = 1 :=
          ⟨fun h ↦ (hev e).2.2.2.1.symm.trans (congrArg ULift.down h),
            fun h ↦ ULift.ext ((hev e).2.2.2.1.trans h)⟩
        rw [hS1, hT1]
        rcases eq_or_ne e.1 1 with hs | hs
        · simp [hs, purePolicy, featFn]
        · simp [hs]
      simp_rw [hiff]
      change (if _ then incentiveNoiseDist.1 e else 0) = _
      rw [incentiveNoiseDist_apply e]
    rw [h1]
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Fin.sum_univ_three]
    norm_num
  have hevPure_pos : 0 < M.evidenceMarginalProb evPure := by
    rw [DiscoSCM.evidenceMarginalProb_def, Fin.sum_univ_two, hevPure_0, hevPure_1]
    simp [M, incentiveDiscoSCM, unitDist, uniformProbDist_apply]
  let noisePair : ProbDist (IncentiveNoise × IncentiveNoise) :=
    ⟨fun p ↦ M.noiseDist.1 p.1 * M.noiseDist.1 p.2,
      ProbabilityTheory.isProbDist_iff.mpr
        ⟨fun p ↦ mul_nonneg (M.noiseDist.nonneg p.1) (M.noiseDist.nonneg p.2), by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, M.noiseDist.sum_eq_one, mul_one, M.noiseDist.sum_eq_one]⟩⟩
  have hindep : ∀ e e_x : IncentiveNoise,
      noisePair.1 (e, e_x) = M.noiseDist.1 e * M.noiseDist.1 e_x := fun _ _ ↦ rfl
  have hindiv := M.individual_valuation_eq hacyc {.T} t1 {.Y} y1 hdc (evRand 0) noisePair
    hindep 0 (by rw [hevRand_sum 0]; norm_num) ht0_pos
  have hpopRand : M.populationCounterfactualCondProb hacyc {.T} t1 {.Y} y1 evRand = 3 / 4 := by
    rw [M.population_valuation_eq hacyc {.T} t1 {.Y} y1 evRand hevRand_pos, Fin.sum_univ_two,
      DiscoSCM.abductPosterior_apply, DiscoSCM.abductPosterior_apply,
      DiscoSCM.evidenceMarginalProb_def, Fin.sum_univ_two, hevRand_sum 0, hL2_0, hL2_1]
    simp [M, incentiveDiscoSCM, unitDist, uniformProbDist_apply]
    norm_num
  have hpopPure : M.populationCounterfactualCondProb hacyc {.T} t1 {.Y} y1 evPure = 1 := by
    rw [M.population_valuation_eq hacyc {.T} t1 {.Y} y1 evPure hevPure_pos, Fin.sum_univ_two,
      DiscoSCM.abductPosterior_apply, DiscoSCM.abductPosterior_apply,
      DiscoSCM.evidenceMarginalProb_def, Fin.sum_univ_two, hevPure_0, hevPure_1, hL2_0, hL2_1]
    simp [M, incentiveDiscoSCM, unitDist, uniformProbDist_apply]
  refine ⟨hacyc,
    incentiveDiscoSCM_random_group_uniform unitDist featFn purePolicy mixPolicy outcomeFn 0 1,
    by simpa [purePolicy, featFn] using
      incentiveDiscoSCM_pure_group_deterministic unitDist featFn purePolicy mixPolicy outcomeFn 0,
    ?_, ?_, hdc, ⟨noisePair, hindep, hindiv.1, hindiv.2, hL2_0⟩, hpopRand, hpopPure, ?_⟩
  · rw [incentiveDiscoSCM_mixed_group]
    simp [mixPolicy, featFn, Fin.sum_univ_four]
    norm_num
  · rw [incentiveDiscoSCM_mixed_group]
    simp [mixPolicy, featFn]
  · let priorT : PosProbDist (Fin 2) := ⟨![1 / 2, 1 / 2], fun i ↦ by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_two]; norm_num⟩
    let unitPref : PosProbDist (Fin 2) := ⟨![1 / 4, 3 / 4], fun i ↦ by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_two]; norm_num⟩
    refine ⟨priorT, unitPref, ?_⟩
    rw [personalizedTreatmentDist, infoAgg_apply_of_pos_left priorT.pos]
    simp [overlapMass_def, Fin.sum_univ_two, priorT, unitPref]
    norm_num

end TwoInfoAggDimensions

end Papers.arxiv_2401_15867
