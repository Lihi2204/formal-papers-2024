module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heyang Gong, "An Information Aggregation Operator", arXiv:2401.15867 (v2),
https://arxiv.org/abs/2401.15867. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2401_15867.StochasticAgg
public import PaperLib.Combinatorics.Digraph.Acyclic

import Mathlib.Algebra.BigOperators.Field

/-!
# Distribution-Consistency Structural Causal Models (DiscoSCM)

This module formalizes Appendix A of `arXiv:2401.15867v2`:
1. Structural Causal Models (`SCM`), interventional submodels (`SCM.intervene`), unique topological
   evaluation (`SCM.solve`) for acyclic causal graphs via `Digraph.IsAcyclic`, and proof of the
   Consistency rule (`SCM.consistency_of_isAcyclic`).
2. Distribution-Consistency Structural Causal Models (`DiscoSCM`), interventional DiscoSCMs
   (`DiscoSCM.intervene`), counterfactual outcomes (`DiscoSCM.counterfactualOutcome`), and Layer 1,
   Layer 2, and Layer 3 valuations (`layer1Prob`, `layer1CondProb`, `layer2Prob`, `layer3Prob`).
3. The Distribution-Consistency property (`DiscoSCM.IsDistributionConsistent`), Individual-Level
   Valuation equivalence (`DiscoSCM.individual_valuation_eq`), Population-Level Valuation via
   Abduction–Valuation–Reduction (`DiscoSCM.population_valuation_eq`), and structural sufficiency of
   unconfoundedness given `U` (`DiscoSCM.layer2Prob_eq_layer1CondProb_of_unconfounded`).

## Main declarations

* `Papers.arxiv_2401_15867.SCM`, `Papers.arxiv_2401_15867.SCM.parentDigraph`,
  `Papers.arxiv_2401_15867.SCM.IsAcyclic`, `Papers.arxiv_2401_15867.SCM.solve`,
  `Papers.arxiv_2401_15867.SCM.intervene`,
  `Papers.arxiv_2401_15867.SCM.consistency_of_isAcyclic`: structural causal models, acyclic
  topological evaluation, interventions, and consistency.
* `Papers.arxiv_2401_15867.DiscoSCM`, `Papers.arxiv_2401_15867.DiscoSCM.outcome`,
  `Papers.arxiv_2401_15867.DiscoSCM.intervene`,
  `Papers.arxiv_2401_15867.DiscoSCM.counterfactualOutcome`: DiscoSCM carrier, interventional
  submodels, and counterfactual outcomes.
* `Papers.arxiv_2401_15867.DiscoSCM.layer1Prob`,
  `Papers.arxiv_2401_15867.DiscoSCM.layer1CondProb`,
  `Papers.arxiv_2401_15867.DiscoSCM.layer2Prob`,
  `Papers.arxiv_2401_15867.DiscoSCM.layer3Prob`,
  `Papers.arxiv_2401_15867.DiscoSCM.layer3Prob_one_eq_layer2Prob`: Layer 1, 2, and 3 causal
  valuations and single-world reduction.
* `Papers.arxiv_2401_15867.DiscoSCM.IsDistributionConsistent`,
  `Papers.arxiv_2401_15867.DiscoSCM.isDistributionConsistent_iff`,
  `Papers.arxiv_2401_15867.DiscoSCM.condCounterfactualProb`,
  `Papers.arxiv_2401_15867.DiscoSCM.condCounterfactualProb_def`,
  `Papers.arxiv_2401_15867.DiscoSCM.layer3Prob_two_div_layer1Prob_eq_condCounterfactualProb`,
  `Papers.arxiv_2401_15867.DiscoSCM.individual_valuation_eq`,
  `Papers.arxiv_2401_15867.DiscoSCM.abductPosterior`,
  `Papers.arxiv_2401_15867.DiscoSCM.population_valuation_eq`,
  `Papers.arxiv_2401_15867.DiscoSCM.layer2Prob_eq_layer1CondProb_of_unconfounded`,
  `Papers.arxiv_2401_15867.DiscoSCM.isDistributionConsistent_of_unconfounded`:
  distribution-consistency, individual-level valuation equality across Layers 1–3, population-level
  Abduction–Valuation–Reduction, and unconfoundedness sufficiency.

## Source correspondence

* Appendix A (`arXiv:2401.15867v2`, `main.tex`, lines 455–580):
  - Definition A.1 (Structural Causal Models):
    `Papers.arxiv_2401_15867.SCM`, `Papers.arxiv_2401_15867.SCM.solve`,
    `Papers.arxiv_2401_15867.SCM.solve_eq`, `Papers.arxiv_2401_15867.SCM.solve_unique`.
  - Definition A.2 (Interventional SCM):
    `Papers.arxiv_2401_15867.SCM.intervene`,
    `Papers.arxiv_2401_15867.SCM.intervene_isAcyclic`.
  - Assumption A.3 (Consistency):
    `Papers.arxiv_2401_15867.SCM.consistency_of_isAcyclic`.
  - Assumption A.4 (Distribution-consistency):
    `Papers.arxiv_2401_15867.DiscoSCM.IsDistributionConsistent`,
    `Papers.arxiv_2401_15867.DiscoSCM.layer2Prob_eq_layer1CondProb_of_unconfounded`,
    `Papers.arxiv_2401_15867.DiscoSCM.isDistributionConsistent_of_unconfounded`.
  - Definition A.5, Definition A.6 (Interventional DiscoSCM), and
    Definition A.7 (Counterfactual Outcome):
    `Papers.arxiv_2401_15867.DiscoSCM`, `Papers.arxiv_2401_15867.DiscoSCM.intervene`,
    `Papers.arxiv_2401_15867.DiscoSCM.counterfactualOutcome`.
  - Definition A.8 (Layer Valuation with DiscoSCM):
    `Papers.arxiv_2401_15867.DiscoSCM.layer1Prob`,
    `Papers.arxiv_2401_15867.DiscoSCM.layer1CondProb`,
    `Papers.arxiv_2401_15867.DiscoSCM.layer2Prob`,
    `Papers.arxiv_2401_15867.DiscoSCM.layer3Prob`.
  - Theorem A.9 (Individual-Level Valuations):
    `Papers.arxiv_2401_15867.DiscoSCM.individual_valuation_eq`.
  - Theorem A.10 (Population-Level Valuations):
    `Papers.arxiv_2401_15867.DiscoSCM.abductPosterior`,
    `Papers.arxiv_2401_15867.DiscoSCM.population_valuation_eq`.

## Formalization Notes

* `SCM` and `DiscoSCM` specialize the endogenous index set `I`, exogenous space `Exog` / noise
  space `E`, and unit population `U` to finite types while allowing arbitrary value domains `Dom i`.
* `individual_valuation_eq` (Theorem A.9) and `population_valuation_eq` (Theorem A.10) make explicit
  the standing assumptions of Distribution-Consistency, independent counterfactual noise `E(x)`
  sharing the law of `E`, and strictly positive conditioning / marginal evidence probabilities.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2401_15867

/-! ### 1. Structural Causal Models, Topological Evaluation, and Consistency -/

section StructuralCausalModels

/-- A **Structural Causal Model (SCM)** $\langle \mathbf{U}, \mathbf{V}, \mathcal{F} \rangle$
with finite endogenous index set `I`, exogenous space `Exog` carrying `exogDist`, value domains
`Dom : I → Type*`, parent sets `pa : I → Finset I`, and structural functions `mech`. -/
structure SCM (I : Type*) [Fintype I] [DecidableEq I]
    (Exog : Type*) [Fintype Exog] (Dom : I → Type*) where
  /-- Parent index set `Pa_i ⊆ I` for each endogenous variable `i`. -/
  pa : I → Finset I
  /-- Probability distribution over the exogenous background space `Exog`. -/
  exogDist : ProbDist Exog
  /-- Structural equation `v_i ← f_i(u, pa_i)` determining `V_i` from exogenous `u` and parents. -/
  mech : ∀ i : I, Exog → (∀ j : {j : I // j ∈ pa i}, Dom j.1) → Dom i

namespace SCM

variable {I : Type*} [Fintype I] [DecidableEq I]
  {Exog : Type*} [Fintype Exog] {Dom : I → Type*}

/-- The causal parent digraph on `I` with directed edge `j → i` whenever `j ∈ M.pa i`. -/
@[expose]
def parentDigraph (M : SCM I Exog Dom) : Digraph I where
  Adj j i := j ∈ M.pa i

/-- Adjacency characterization for `SCM.parentDigraph`. -/
@[simp]
theorem parentDigraph_adj (M : SCM I Exog Dom) (j i : I) :
    M.parentDigraph.Adj j i ↔ j ∈ M.pa i := by rfl

/-- An SCM is acyclic when its causal parent digraph is acyclic (`Digraph.IsAcyclic`). -/
@[expose]
def IsAcyclic (M : SCM I Exog Dom) : Prop :=
  M.parentDigraph.IsAcyclic

/-- Evaluate an SCM along an explicit topological rank function `rank : I → ℕ` making all parent
arcs strictly increasing (`j ∈ M.pa i → rank j < rank i`). -/
noncomputable def solveWithRank (M : SCM I Exog Dom) (rank : I → ℕ)
    (hrank : ∀ ⦃j i : I⦄, j ∈ M.pa i → rank j < rank i) (u : Exog) : ∀ i : I, Dom i :=
  @WellFounded.fix I Dom (InvImage (· < ·) rank) (InvImage.wf rank Nat.lt_wfRel.wf)
    (fun i rec ↦ M.mech i u fun j ↦ rec j.1 (hrank j.2))

/-- Fixed-point equation satisfied by `SCM.solveWithRank`. -/
theorem solveWithRank_eq (M : SCM I Exog Dom) (rank : I → ℕ)
    (hrank : ∀ ⦃j i : I⦄, j ∈ M.pa i → rank j < rank i) (u : Exog) (i : I) :
    M.solveWithRank rank hrank u i = M.mech i u fun j ↦ M.solveWithRank rank hrank u j.1 :=
  @WellFounded.fix_eq I Dom (InvImage (· < ·) rank) (InvImage.wf rank Nat.lt_wfRel.wf)
    (fun i rec ↦ M.mech i u fun j ↦ rec j.1 (hrank j.2)) i

/-- Uniqueness of solutions to the structural equations for any acyclic SCM. -/
theorem eq_solveWithRank (M : SCM I Exog Dom) (rank : I → ℕ)
    (hrank : ∀ ⦃j i : I⦄, j ∈ M.pa i → rank j < rank i) (u : Exog)
    {v : ∀ i : I, Dom i} (hv : ∀ i : I, v i = M.mech i u fun j ↦ v j.1) :
    v = M.solveWithRank rank hrank u := by
  ext i
  refine @WellFounded.induction I (InvImage (· < ·) rank) (InvImage.wf rank Nat.lt_wfRel.wf)
    (fun k ↦ v k = M.solveWithRank rank hrank u k) i fun k ih ↦ ?_
  rw [hv k, M.solveWithRank_eq rank hrank u k]
  congr 1
  ext j
  exact ih j.1 (hrank j.2)

/-- Canonical topological rank function extracted from an acyclic SCM. -/
noncomputable def topoRank (M : SCM I Exog Dom) (hacyc : M.IsAcyclic) : I → ℕ :=
  fun i ↦ (Classical.choose (Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc) i).val

/-- Definitional unfolding of `SCM.topoRank`. -/
theorem topoRank_def (M : SCM I Exog Dom) (hacyc : M.IsAcyclic) :
    M.topoRank hacyc =
      fun i ↦ (Classical.choose (Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc) i).val := by rfl

/-- Parent arcs strictly increase `SCM.topoRank`. -/
theorem topoRank_lt (M : SCM I Exog Dom) (hacyc : M.IsAcyclic) :
    ∀ ⦃j i : I⦄, j ∈ M.pa i → M.topoRank hacyc j < M.topoRank hacyc i :=
  fun j i hj ↦
    Classical.choose_spec (Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc)
      ((M.parentDigraph_adj j i).mpr hj)

/-- Canonical endogenous evaluation map `u ↦ V(u)` of an acyclic SCM. -/
noncomputable def solve (M : SCM I Exog Dom) (hacyc : M.IsAcyclic) (u : Exog) :
    ∀ i : I, Dom i :=
  M.solveWithRank (M.topoRank hacyc) (M.topoRank_lt hacyc) u

/-- `SCM.solve` agrees with `SCM.solveWithRank` for every compatible topological rank function. -/
theorem solve_eq_solveWithRank (M : SCM I Exog Dom) (hacyc : M.IsAcyclic)
    (rank : I → ℕ) (hrank : ∀ ⦃j i : I⦄, j ∈ M.pa i → rank j < rank i) (u : Exog) :
    M.solve hacyc u = M.solveWithRank rank hrank u :=
  M.eq_solveWithRank rank hrank u fun i ↦
    M.solveWithRank_eq (M.topoRank hacyc) (M.topoRank_lt hacyc) u i

/-- Structural equation identity `V_i(u) = f_i(u, V_{Pa_i}(u))` for `SCM.solve`. -/
theorem solve_eq (M : SCM I Exog Dom) (hacyc : M.IsAcyclic) (u : Exog) (i : I) :
    M.solve hacyc u i = M.mech i u fun j ↦ M.solve hacyc u j.1 :=
  M.solveWithRank_eq (M.topoRank hacyc) (M.topoRank_lt hacyc) u i

/-- Uniqueness of the structural solution for an acyclic SCM: any family `v` satisfying all
structural equations at `u` equals `M.solve hacyc u`. -/
theorem solve_unique (M : SCM I Exog Dom) (hacyc : M.IsAcyclic) (u : Exog)
    {v : ∀ i : I, Dom i} (hv : ∀ i : I, v i = M.mech i u fun j ↦ v j.1) :
    v = M.solve hacyc u :=
  M.eq_solveWithRank (M.topoRank hacyc) (M.topoRank_lt hacyc) u hv

/-- **Submodel — Interventional SCM** (`do(S = x)`): fixes every variable `i ∈ S` to `x i` with
empty parent set while keeping all remaining mechanisms unchanged. -/
@[expose]
def intervene (M : SCM I Exog Dom) (S : Finset I) (x : ∀ i : S, Dom i.1) :
    SCM I Exog Dom where
  pa i := if i ∈ S then ∅ else M.pa i
  exogDist := M.exogDist
  mech i u parents :=
    if hi : i ∈ S then x ⟨i, hi⟩
    else M.mech i u fun j ↦ parents ⟨j.1, by simp [hi, j.2]⟩

/-- The parent digraph of an intervened SCM is a spanning subdigraph of the original parent
digraph. -/
theorem intervene_parentDigraph_le (M : SCM I Exog Dom) (S : Finset I)
    (x : ∀ i : S, Dom i.1) :
    (M.intervene S x).parentDigraph ≤ M.parentDigraph := by
  intro j i hij
  change j ∈ (if i ∈ S then (∅ : Finset I) else M.pa i) at hij
  split_ifs at hij with hi
  · exact (Finset.notMem_empty j hij).elim
  · exact hij

/-- Interventions preserve acyclicity of an SCM. -/
theorem intervene_isAcyclic (M : SCM I Exog Dom) (S : Finset I) (x : ∀ i : S, Dom i.1)
    (hacyc : M.IsAcyclic) : (M.intervene S x).IsAcyclic :=
  hacyc.anti (M.intervene_parentDigraph_le S x)

/-- **Consistency Rule (Proved for Acyclic SCMs)**: if the observed realization under exogenous
state `u` matches the intervention `x` on `S`, then the interventional potential outcome equals the
observed outcome everywhere. -/
theorem consistency_of_isAcyclic (M : SCM I Exog Dom) (hacyc : M.IsAcyclic)
    (S : Finset I) (x : ∀ i : S, Dom i.1) (u : Exog)
    (hobs : ∀ i : S, M.solve hacyc u i.1 = x i) :
    (M.intervene S x).solve (M.intervene_isAcyclic S x hacyc) u = M.solve hacyc u := by
  refine ((M.intervene S x).solve_unique (M.intervene_isAcyclic S x hacyc) u fun i ↦ ?_).symm
  change M.solve hacyc u i =
    if hi : i ∈ S then x ⟨i, hi⟩
    else M.mech i u fun j ↦ M.solve hacyc u j.1
  split_ifs with hi
  · exact hobs ⟨i, hi⟩
  · exact M.solve_eq hacyc u i

end SCM

end StructuralCausalModels

/-! ### 2. DiscoSCM, Interventional Submodels, and Layer 1–3 Valuations -/

section DiscoSCMFramework

/-- A **Distribution-Consistency Structural Causal Model (DiscoSCM)**
$\langle U, \mathbf{E}, \mathbf{V}, \mathcal{F} \rangle$, pairing a finite unit population `U`
(with unit distribution `unitDist`, uniform by default) and noise space `E` (with independent
noise distribution `noiseDist`) with unit-indexed structural equations `mech`. -/
structure DiscoSCM (U : Type*) [Fintype U] [Nonempty U]
    (I : Type*) [Fintype I] [DecidableEq I]
    (E : Type*) [Fintype E] (Dom : I → Type*) where
  /-- Probability distribution over individuals `U` (uniform by default). -/
  unitDist : ProbDist U
  /-- Probability distribution over exogenous noise `E` (independent of `U`). -/
  noiseDist : ProbDist E
  /-- Parent index set `Pa_i ⊆ I` for each endogenous variable `i`. -/
  pa : I → Finset I
  /-- Unit-dependent structural equation `v_i ← f_i(pa_i, e_i; u)`. -/
  mech : ∀ i : I, U → E → (∀ j : {j : I // j ∈ pa i}, Dom j.1) → Dom i

namespace DiscoSCM

variable {U : Type*} [Fintype U] [Nonempty U]
  {I : Type*} [Fintype I] [DecidableEq I]
  {E : Type*} [Fintype E] {Dom : I → Type*}

/-- Induced SCM on noise space `E` for a fixed individual `u : U`. -/
@[expose]
def scmAt (M : DiscoSCM U I E Dom) (u : U) : SCM I E Dom where
  pa := M.pa
  exogDist := M.noiseDist
  mech i e parents := M.mech i u e parents

/-- Causal parent digraph of a DiscoSCM on endogenous indices `I`. -/
@[expose]
def parentDigraph (M : DiscoSCM U I E Dom) : Digraph I where
  Adj j i := j ∈ M.pa i

/-- Acyclicity of a DiscoSCM's causal parent graph. -/
@[expose]
def IsAcyclic (M : DiscoSCM U I E Dom) : Prop :=
  M.parentDigraph.IsAcyclic

/-- Endogenous realization `(u, e) ↦ V(u, e)` of an acyclic DiscoSCM. -/
noncomputable def outcome (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic) (u : U) (e : E) :
    ∀ i : I, Dom i :=
  (M.scmAt u).solve hacyc e

/-- Structural equation identity for `DiscoSCM.outcome`. -/
theorem outcome_eq (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic) (u : U) (e : E) (i : I) :
    M.outcome hacyc u e i = M.mech i u e fun j ↦ M.outcome hacyc u e j.1 :=
  (M.scmAt u).solve_eq hacyc e i

/-- Evaluation of `DiscoSCM.outcome` along an explicit topological rank function `rank` on `I`. -/
theorem outcome_eq_solveWithRank (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic)
    (rank : I → ℕ) (hrank : ∀ ⦃j i : I⦄, j ∈ M.pa i → rank j < rank i)
    (u : U) (e : E) :
    M.outcome hacyc u e = (M.scmAt u).solveWithRank rank hrank e :=
  (M.scmAt u).solve_eq_solveWithRank hacyc rank hrank e

/-- **Interventional DiscoSCM** (`do(S = x)`): modifies the structural equations on `S` to
constant `x` while preserving `unitDist` and the noise law `noiseDist`. -/
@[expose]
def intervene (M : DiscoSCM U I E Dom) (S : Finset I) (x : ∀ i : S, Dom i.1) :
    DiscoSCM U I E Dom where
  unitDist := M.unitDist
  noiseDist := M.noiseDist
  pa i := if i ∈ S then ∅ else M.pa i
  mech i u e parents :=
    if hi : i ∈ S then x ⟨i, hi⟩
    else M.mech i u e fun j ↦ parents ⟨j.1, by simp [hi, j.2]⟩

/-- Mechanism of `M.intervene S x` at an intervened variable `i ∈ S`. -/
@[simp]
theorem intervene_mech_of_mem (M : DiscoSCM U I E Dom) (S : Finset I)
    (x : ∀ i : S, Dom i.1) {i : I} (hi : i ∈ S) (u : U) (e : E)
    (parents : ∀ j : {j : I // j ∈ (M.intervene S x).pa i}, Dom j.1) :
    (M.intervene S x).mech i u e parents = x ⟨i, hi⟩ := by
  rw [show (M.intervene S x).mech i u e parents =
    if h : i ∈ S then x ⟨i, h⟩
    else M.mech i u e (fun j ↦ parents ⟨j.1, by simp [intervene, h, j.2]⟩) from rfl]
  simp [hi]

/-- Mechanism of `M.intervene S x` at a non-intervened variable `i ∉ S`. -/
@[simp]
theorem intervene_mech_of_notMem (M : DiscoSCM U I E Dom) (S : Finset I)
    (x : ∀ i : S, Dom i.1) {i : I} (hi : i ∉ S) (u : U) (e : E)
    (parents : ∀ j : {j : I // j ∈ (M.intervene S x).pa i}, Dom j.1) :
    (M.intervene S x).mech i u e parents =
      M.mech i u e fun j ↦ parents ⟨j.1, by simp [intervene, hi, j.2]⟩ := by
  rw [show (M.intervene S x).mech i u e parents =
    if h : i ∈ S then x ⟨i, h⟩
    else M.mech i u e (fun j ↦ parents ⟨j.1, by simp [intervene, h, j.2]⟩) from rfl]
  simp [hi]

/-- Acyclicity is preserved under interventions on a DiscoSCM. -/
theorem intervene_isAcyclic (M : DiscoSCM U I E Dom) (S : Finset I) (x : ∀ i : S, Dom i.1)
    (hacyc : M.IsAcyclic) : (M.intervene S x).IsAcyclic :=
  (M.scmAt (Classical.arbitrary U)).intervene_isAcyclic S x hacyc

/-- **Counterfactual Outcome** $Y^d(x)$ for target variable subset `Y : Finset I` under
intervention `do(S = x)`. -/
@[expose]
noncomputable def counterfactualOutcome (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic)
    (S : Finset I) (x : ∀ i : S, Dom i.1) (Y : Finset I) (u : U) (e : E) :
    ∀ i : Y, Dom i.1 :=
  fun i ↦ (M.intervene S x).outcome (M.intervene_isAcyclic S x hacyc) u e i.1

/-- Pointwise evaluation of `DiscoSCM.counterfactualOutcome`. -/
@[simp]
theorem counterfactualOutcome_apply (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic)
    (S : Finset I) (x : ∀ i : S, Dom i.1) (Y : Finset I) (u : U) (e : E) (i : Y) :
    M.counterfactualOutcome hacyc S x Y u e i =
      (M.intervene S x).outcome (M.intervene_isAcyclic S x hacyc) u e i.1 :=
  rfl

/-- Factual (un-intervened) outcome $Y^d$ for target subset `Y : Finset I`. -/
@[expose]
noncomputable def factualOutcome (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic)
    (Y : Finset I) (u : U) (e : E) : ∀ i : Y, Dom i.1 :=
  fun i ↦ M.outcome hacyc u e i.1

/-- Pointwise evaluation of `DiscoSCM.factualOutcome`. -/
@[simp]
theorem factualOutcome_apply (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic)
    (Y : Finset I) (u : U) (e : E) (i : Y) :
    M.factualOutcome hacyc Y u e i = M.outcome hacyc u e i.1 :=
  rfl

/-- Under an empty intervention (`S = ∅`), `counterfactualOutcome` reduces to `factualOutcome`. -/
theorem counterfactualOutcome_empty (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic)
    (x : ∀ i : (∅ : Finset I), Dom i.1) (Y : Finset I) (u : U) (e : E) :
    M.counterfactualOutcome hacyc ∅ x Y u e = M.factualOutcome hacyc Y u e := by
  have hfull : ∀ k : I,
      (M.intervene ∅ x).outcome (M.intervene_isAcyclic ∅ x hacyc) u e k =
        M.outcome hacyc u e k := by
    intro k
    refine @WellFounded.induction I (InvImage (· < ·) ((M.scmAt u).topoRank hacyc))
      (InvImage.wf _ Nat.lt_wfRel.wf)
      (fun m ↦ (M.intervene ∅ x).outcome (M.intervene_isAcyclic ∅ x hacyc) u e m =
        M.outcome hacyc u e m) k fun m ih ↦ ?_
    rw [(M.intervene ∅ x).outcome_eq (M.intervene_isAcyclic ∅ x hacyc) u e m,
      M.outcome_eq hacyc u e m]
    simp only [intervene, Finset.notMem_empty, ↓reduceDIte]
    congr 1
  ext i
  exact hfull i.1

section LayerValuations

variable [∀ i, DecidableEq (Dom i)]

/-- **Layer 1 marginal valuation** $P(Y = y; u)$ for individual `u`. -/
@[expose]
noncomputable def layer1Prob (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic)
    (Y : Finset I) (y : ∀ i : Y, Dom i.1) (u : U) : ℝ :=
  ∑ e : E, if M.factualOutcome hacyc Y u e = y then M.noiseDist.1 e else 0

/-- Definitional unfolding of `DiscoSCM.layer1Prob`. -/
theorem layer1Prob_def (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic)
    (Y : Finset I) (y : ∀ i : Y, Dom i.1) (u : U) :
    M.layer1Prob hacyc Y y u =
      ∑ e : E, if M.factualOutcome hacyc Y u e = y then M.noiseDist.1 e else 0 :=
  rfl

/-- **Layer 1 conditional valuation** $P(Y = y \mid X = x; u)$ for individual `u`. -/
@[expose]
noncomputable def layer1CondProb (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic)
    (Y : Finset I) (y : ∀ i : Y, Dom i.1)
    (X : Finset I) (x : ∀ i : X, Dom i.1) (u : U) : ℝ :=
  (∑ e : E, if M.factualOutcome hacyc Y u e = y ∧ M.factualOutcome hacyc X u e = x
      then M.noiseDist.1 e else 0) /
    (∑ e : E, if M.factualOutcome hacyc X u e = x then M.noiseDist.1 e else 0)

/-- Definitional unfolding of `DiscoSCM.layer1CondProb`. -/
theorem layer1CondProb_def (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic)
    (Y : Finset I) (y : ∀ i : Y, Dom i.1)
    (X : Finset I) (x : ∀ i : X, Dom i.1) (u : U) :
    M.layer1CondProb hacyc Y y X x u =
      (∑ e : E, if M.factualOutcome hacyc Y u e = y ∧ M.factualOutcome hacyc X u e = x
          then M.noiseDist.1 e else 0) /
        (∑ e : E, if M.factualOutcome hacyc X u e = x then M.noiseDist.1 e else 0) :=
  rfl

/-- **Layer 2 interventional valuation** $P(y_x; u) = P(Y^d(x) = y; u)$ under `do(S = x)`. -/
@[expose]
noncomputable def layer2Prob (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic)
    (S : Finset I) (x : ∀ i : S, Dom i.1)
    (Y : Finset I) (y : ∀ i : Y, Dom i.1) (u : U) : ℝ :=
  ∑ e : E, if M.counterfactualOutcome hacyc S x Y u e = y then M.noiseDist.1 e else 0

/-- Definitional unfolding of `DiscoSCM.layer2Prob`. -/
theorem layer2Prob_def (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic)
    (S : Finset I) (x : ∀ i : S, Dom i.1)
    (Y : Finset I) (y : ∀ i : Y, Dom i.1) (u : U) :
    M.layer2Prob hacyc S x Y y u =
      ∑ e : E, if M.counterfactualOutcome hacyc S x Y u e = y then M.noiseDist.1 e else 0 :=
  rfl

/-- **Layer 3 counterfactual joint valuation** $P(y_{x_1}, \dots, z_{x_k}; u)$ across `k`
counterfactual worlds under joint counterfactual noise distribution `noiseJoint`. -/
@[expose]
noncomputable def layer3Prob (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic) (k : ℕ)
    (S : Fin k → Finset I) (x : ∀ r : Fin k, ∀ i : S r, Dom i.1)
    (Y : Fin k → Finset I) (y : ∀ r : Fin k, ∀ i : Y r, Dom i.1)
    (noiseJoint : ProbDist (Fin k → E)) (u : U) : ℝ :=
  ∑ e : Fin k → E,
    if (∀ r : Fin k, M.counterfactualOutcome hacyc (S r) (x r) (Y r) u (e r) = y r)
    then noiseJoint.1 e else 0

/-- Definitional unfolding of `DiscoSCM.layer3Prob`. -/
theorem layer3Prob_def (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic) (k : ℕ)
    (S : Fin k → Finset I) (x : ∀ r : Fin k, ∀ i : S r, Dom i.1)
    (Y : Fin k → Finset I) (y : ∀ r : Fin k, ∀ i : Y r, Dom i.1)
    (noiseJoint : ProbDist (Fin k → E)) (u : U) :
    M.layer3Prob hacyc k S x Y y noiseJoint u =
      ∑ e : Fin k → E,
        if (∀ r : Fin k, M.counterfactualOutcome hacyc (S r) (x r) (Y r) u (e r) = y r)
        then noiseJoint.1 e else 0 := by rfl

/-- For `k = 1`, when `noiseJoint` has marginal equal to `M.noiseDist`, Layer 3 valuation reduces
identically to Layer 2 valuation. -/
theorem layer3Prob_one_eq_layer2Prob [DecidableEq E] (M : DiscoSCM U I E Dom)
    (hacyc : M.IsAcyclic) (S : Finset I) (x : ∀ i : S, Dom i.1)
    (Y : Finset I) (y : ∀ i : Y, Dom i.1) (noiseJoint : ProbDist (Fin 1 → E))
    (hmarg : ∀ e₀ : E, (∑ e : Fin 1 → E, if e 0 = e₀ then noiseJoint.1 e else 0) =
      M.noiseDist.1 e₀) (u : U) :
    M.layer3Prob hacyc 1 (fun _ ↦ S) (fun _ ↦ x) (fun _ ↦ Y) (fun _ ↦ y) noiseJoint u =
      M.layer2Prob hacyc S x Y y u := by
  rw [layer3Prob, layer2Prob]
  have heq : (∑ e : Fin 1 → E,
      if (∀ r : Fin 1, M.counterfactualOutcome hacyc S x Y u (e r) = y)
      then noiseJoint.1 e else 0) =
      ∑ e₀ : E, ∑ e : Fin 1 → E,
        if e 0 = e₀ then
          (if M.counterfactualOutcome hacyc S x Y u e₀ = y then noiseJoint.1 e else 0)
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Fin.forall_fin_one]
    rw [Finset.sum_ite_eq Finset.univ (e 0)]
    simp
  rw [heq]
  refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
  by_cases hy : M.counterfactualOutcome hacyc S x Y u e₀ = y
  · simp [hy, hmarg e₀]
  · simp [hy]

/-- When `S = ∅`, Layer 2 valuation equals Layer 1 marginal valuation. -/
theorem layer2Prob_empty_eq_layer1Prob (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic)
    (x : ∀ i : (∅ : Finset I), Dom i.1) (Y : Finset I) (y : ∀ i : Y, Dom i.1) (u : U) :
    M.layer2Prob hacyc ∅ x Y y u = M.layer1Prob hacyc Y y u := by
  simp [layer2Prob, layer1Prob, M.counterfactualOutcome_empty hacyc x Y u]

/-- **Distribution-Consistency** for treatment subset `S` and outcome subset `Y`: for every
unit `u`, intervention `S = x`, and outcome `Y = y` (with positive conditioning mass
`P(S = x; u) > 0`), the interventional counterfactual distribution equals the conditional observed
distribution: $P(y_x; u) = P(y \mid x; u)$. -/
@[expose]
def IsDistributionConsistent (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic)
    (S Y : Finset I) : Prop :=
  ∀ (u : U) (x : ∀ i : S, Dom i.1) (y : ∀ i : Y, Dom i.1),
    0 < M.layer1Prob hacyc S x u →
      M.layer2Prob hacyc S x Y y u = M.layer1CondProb hacyc Y y S x u

/-- Unfolding equivalence for `DiscoSCM.IsDistributionConsistent`. -/
theorem isDistributionConsistent_iff (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic)
    (S Y : Finset I) :
    M.IsDistributionConsistent hacyc S Y ↔
      ∀ (u : U) (x : ∀ i : S, Dom i.1) (y : ∀ i : Y, Dom i.1),
        0 < M.layer1Prob hacyc S x u →
          M.layer2Prob hacyc S x Y y u = M.layer1CondProb hacyc Y y S x u := by rfl

/-- Conditional counterfactual valuation $P(y_x \mid e; u)$ given a factual evidence predicate
`ev : E → Prop` under a joint distribution `noisePair : ProbDist (E × E)` on `(E, E(x))`. -/
@[expose]
noncomputable def condCounterfactualProb (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic)
    (S : Finset I) (x : ∀ i : S, Dom i.1) (Y : Finset I) (y : ∀ i : Y, Dom i.1)
    (ev : E → Prop) [DecidablePred ev] (noisePair : ProbDist (E × E)) (u : U) : ℝ :=
  (∑ p : E × E,
      if M.counterfactualOutcome hacyc S x Y u p.2 = y ∧ ev p.1 then noisePair.1 p else 0) /
    (∑ p : E × E, if ev p.1 then noisePair.1 p else 0)

/-- Definitional unfolding of `DiscoSCM.condCounterfactualProb`. -/
theorem condCounterfactualProb_def (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic)
    (S : Finset I) (x : ∀ i : S, Dom i.1) (Y : Finset I) (y : ∀ i : Y, Dom i.1)
    (ev : E → Prop) [DecidablePred ev] (noisePair : ProbDist (E × E)) (u : U) :
    M.condCounterfactualProb hacyc S x Y y ev noisePair u =
      (∑ p : E × E,
          if M.counterfactualOutcome hacyc S x Y u p.2 = y ∧ ev p.1 then noisePair.1 p else 0) /
        (∑ p : E × E, if ev p.1 then noisePair.1 p else 0) :=
  rfl

/-- When evidence `ev` is an endogenous factual observation `Obs = obs` with positive probability
`0 < M.layer1Prob hacyc Obs obs u`, the two-world Layer 3 joint probability
$P(\mathrm{obs}_{\emptyset}, y_x; u)$ divided by $P(\mathrm{obs}; u)$ equals
`condCounterfactualProb`. -/
theorem layer3Prob_two_div_layer1Prob_eq_condCounterfactualProb [DecidableEq E]
    (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic)
    (S : Finset I) (x : ∀ i : S, Dom i.1) (Y : Finset I) (y : ∀ i : Y, Dom i.1)
    (Obs : Finset I) (obs : ∀ i : Obs, Dom i.1)
    (x0 : ∀ i : (∅ : Finset I), Dom i.1)
    (noisePair : ProbDist (E × E)) (noiseJoint : ProbDist (Fin 2 → E))
    (hjoint : ∀ p : E × E, noiseJoint.1 ![p.1, p.2] = noisePair.1 p)
    (hmarg : ∀ e₀ : E, (∑ e : Fin 2 → E, if e 0 = e₀ then noiseJoint.1 e else 0) =
      M.noiseDist.1 e₀) (u : U) (_hobs_pos : 0 < M.layer1Prob hacyc Obs obs u) :
    M.layer3Prob hacyc 2 (Fin.cases (∅ : Finset I) fun _ ↦ S) (Fin.cases x0 fun _ ↦ x)
        (Fin.cases Obs fun _ ↦ Y) (Fin.cases obs fun _ ↦ y) noiseJoint u /
        M.layer1Prob hacyc Obs obs u =
      M.condCounterfactualProb hacyc S x Y y
        (fun e ↦ M.factualOutcome hacyc Obs u e = obs) noisePair u := by
  rw [layer3Prob, layer1Prob, condCounterfactualProb]
  have heq_num : (∑ e : Fin 2 → E,
      if (∀ r : Fin 2,
        M.counterfactualOutcome hacyc (Fin.cases (∅ : Finset I) (fun _ ↦ S) r)
          (Fin.cases x0 (fun _ ↦ x) r)
          (Fin.cases Obs (fun _ ↦ Y) r) u (e r) = Fin.cases obs (fun _ ↦ y) r)
      then noiseJoint.1 e else 0) =
      ∑ p : E × E,
        if M.counterfactualOutcome hacyc S x Y u p.2 = y ∧
            M.factualOutcome hacyc Obs u p.1 = obs
        then noisePair.1 p else 0 := by
    refine Fintype.sum_equiv
      { toFun := fun e ↦ (e 0, e 1)
        invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun e ↦ by ext r; fin_cases r <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl } _ _ fun e ↦ ?_
    simp only [Equiv.coe_fn_mk]
    have hη : e = ![e 0, e 1] := by ext r; fin_cases r <;> rfl
    have hnoise : noiseJoint.1 e = noisePair.1 (e 0, e 1) :=
      (congrArg noiseJoint.1 hη).trans (hjoint (e 0, e 1))
    have hcond : (∀ r : Fin 2,
        M.counterfactualOutcome hacyc (Fin.cases (∅ : Finset I) (fun _ ↦ S) r)
          (Fin.cases x0 (fun _ ↦ x) r)
          (Fin.cases Obs (fun _ ↦ Y) r) u (e r) = Fin.cases obs (fun _ ↦ y) r) ↔
        M.counterfactualOutcome hacyc S x Y u (e 1) = y ∧
          M.factualOutcome hacyc Obs u (e 0) = obs := by
      rw [Fin.forall_fin_two]
      change (M.counterfactualOutcome hacyc ∅ x0 Obs u (e 0) = obs ∧
          M.counterfactualOutcome hacyc S x Y u (e 1) = y) ↔
        M.counterfactualOutcome hacyc S x Y u (e 1) = y ∧
          M.factualOutcome hacyc Obs u (e 0) = obs
      rw [M.counterfactualOutcome_empty hacyc x0 Obs u (e 0), and_comm]
    simp_rw [hnoise, hcond]
  have heq_den : (∑ p : E × E,
      if M.factualOutcome hacyc Obs u p.1 = obs then noisePair.1 p else 0) =
      ∑ e₀ : E, if M.factualOutcome hacyc Obs u e₀ = obs then M.noiseDist.1 e₀ else 0 := by
    have hsw : (∑ p : E × E,
        if M.factualOutcome hacyc Obs u p.1 = obs then noisePair.1 p else 0) =
        ∑ e : Fin 2 → E,
          if M.factualOutcome hacyc Obs u (e 0) = obs then noiseJoint.1 e else 0 := by
      refine (Fintype.sum_equiv
        { toFun := fun e ↦ (e 0, e 1)
          invFun := fun p ↦ ![p.1, p.2]
          left_inv := fun e ↦ by ext r; fin_cases r <;> rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl } _ _ fun e ↦ ?_).symm
      simp only [Equiv.coe_fn_mk]
      have hη : e = ![e 0, e 1] := by ext r; fin_cases r <;> rfl
      calc (if M.factualOutcome hacyc Obs u (e 0) = obs then noiseJoint.1 e else 0)
          = if M.factualOutcome hacyc Obs u (e 0) = obs
            then noiseJoint.1 ![e 0, e 1] else 0 := by
              congr 2
              exact congrArg noiseJoint.1 hη
        _ = if M.factualOutcome hacyc Obs u (e 0) = obs then noisePair.1 (e 0, e 1) else 0 := by
            rw [hjoint (e 0, e 1)]
    rw [hsw]
    have hpart : (∑ e : Fin 2 → E,
        if M.factualOutcome hacyc Obs u (e 0) = obs then noiseJoint.1 e else 0) =
        ∑ e₀ : E, ∑ e : Fin 2 → E,
          if e 0 = e₀ then
            (if M.factualOutcome hacyc Obs u e₀ = obs then noiseJoint.1 e else 0)
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_ite_eq Finset.univ (e 0)]
      simp
    rw [hpart]
    refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
    by_cases hobs : M.factualOutcome hacyc Obs u e₀ = obs
    · simp [hobs, hmarg e₀]
    · simp [hobs]
  rw [heq_num, heq_den]

/-- **Individual-Level Valuations**: under Distribution-Consistency for `(S, Y)` and independent
counterfactual noise $E(x)$ sharing the law of $E$ (`noisePair (e, e_x) = P(e) P(e_x)`), for any
individual `u` and observed evidence trace `ev` with `P(ev; u) > 0` and `P(x; u) > 0`, the
Layer 3, Layer 2, and Layer 1 individual valuations coincide:
$$P(y_x \mid e; u) = P(y_x; u) = P(y \mid x; u).$$ -/
theorem individual_valuation_eq (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic)
    (S : Finset I) (x : ∀ i : S, Dom i.1) (Y : Finset I) (y : ∀ i : Y, Dom i.1)
    (hdc : M.IsDistributionConsistent hacyc S Y)
    (ev : E → Prop) [DecidablePred ev] (noisePair : ProbDist (E × E))
    (hindep : ∀ e e_x : E, noisePair.1 (e, e_x) = M.noiseDist.1 e * M.noiseDist.1 e_x)
    (u : U) (hev_pos : 0 < ∑ e : E, if ev e then M.noiseDist.1 e else 0)
    (hx_pos : 0 < M.layer1Prob hacyc S x u) :
    M.condCounterfactualProb hacyc S x Y y ev noisePair u = M.layer2Prob hacyc S x Y y u ∧
      M.layer2Prob hacyc S x Y y u = M.layer1CondProb hacyc Y y S x u := by
  have h21 : M.layer2Prob hacyc S x Y y u = M.layer1CondProb hacyc Y y S x u :=
    hdc u x y hx_pos
  refine ⟨?_, h21⟩
  rw [condCounterfactualProb, layer2Prob]
  have hnum : (∑ p : E × E,
      if M.counterfactualOutcome hacyc S x Y u p.2 = y ∧ ev p.1 then noisePair.1 p else 0) =
      (∑ e : E, if ev e then M.noiseDist.1 e else 0) *
        (∑ e_x : E, if M.counterfactualOutcome hacyc S x Y u e_x = y
          then M.noiseDist.1 e_x else 0) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e_x _ ↦ ?_
    rw [hindep e e_x]
    by_cases hev : ev e <;> by_cases hy : M.counterfactualOutcome hacyc S x Y u e_x = y <;>
      simp [hev, hy]
  have hden : (∑ p : E × E, if ev p.1 then noisePair.1 p else 0) =
      ∑ e : E, if ev e then M.noiseDist.1 e else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hev : ev e
    · simp [hev, hindep e, ← Finset.mul_sum, M.noiseDist.sum_eq_one]
    · simp [hev]
  rw [hnum, hden, mul_div_cancel_left₀ _ hev_pos.ne']

omit [∀ i, DecidableEq (Dom i)] in
/-- Marginal evidence probability `P(ev)` across population `U`. -/
@[expose]
noncomputable def evidenceMarginalProb (M : DiscoSCM U I E Dom)
    (ev : U → E → Prop) [∀ u, DecidablePred (ev u)] : ℝ :=
  ∑ u : U, M.unitDist.1 u * (∑ e : E, if ev u e then M.noiseDist.1 e else 0)

omit [∀ i, DecidableEq (Dom i)] in
/-- Definitional unfolding of `DiscoSCM.evidenceMarginalProb`. -/
theorem evidenceMarginalProb_def (M : DiscoSCM U I E Dom)
    (ev : U → E → Prop) [∀ u, DecidablePred (ev u)] :
    M.evidenceMarginalProb ev =
      ∑ u : U, M.unitDist.1 u * (∑ e : E, if ev u e then M.noiseDist.1 e else 0) :=
  rfl

omit [∀ i, DecidableEq (Dom i)] in
/-- **Abduction Posterior** $P(u \mid e)$ over population `U` given observed evidence `ev`. -/
@[expose]
noncomputable def abductPosterior (M : DiscoSCM U I E Dom)
    (ev : U → E → Prop) [∀ u, DecidablePred (ev u)]
    (hev_pos : 0 < M.evidenceMarginalProb ev) : ProbDist U :=
  bayesPosterior M.unitDist (fun u ↦ ∑ e : E, if ev u e then M.noiseDist.1 e else 0)
    (fun _ ↦ Finset.sum_nonneg fun e _ ↦ by
      split_ifs <;> [exact M.noiseDist.nonneg e; exact le_rfl])
    hev_pos

omit [∀ i, DecidableEq (Dom i)] in
/-- Definitional unfolding of `DiscoSCM.abductPosterior`. -/
theorem abductPosterior_def (M : DiscoSCM U I E Dom)
    (ev : U → E → Prop) [∀ u, DecidablePred (ev u)]
    (hev_pos : 0 < M.evidenceMarginalProb ev) :
    M.abductPosterior ev hev_pos =
      bayesPosterior M.unitDist (fun u ↦ ∑ e : E, if ev u e then M.noiseDist.1 e else 0)
        (fun _ ↦ Finset.sum_nonneg fun e _ ↦ by
          split_ifs <;> [exact M.noiseDist.nonneg e; exact le_rfl])
        hev_pos :=
  rfl

omit [∀ i, DecidableEq (Dom i)] in
/-- Pointwise evaluation of `abductPosterior`. -/
@[simp]
theorem abductPosterior_apply (M : DiscoSCM U I E Dom)
    (ev : U → E → Prop) [∀ u, DecidablePred (ev u)]
    (hev_pos : 0 < M.evidenceMarginalProb ev) (u : U) :
    (M.abductPosterior ev hev_pos).1 u =
      (M.unitDist.1 u * (∑ e : E, if ev u e then M.noiseDist.1 e else 0)) /
        M.evidenceMarginalProb ev :=
  rfl

/-- Population-level counterfactual conditional probability $P(Y(x) = y \mid e)$ under
independent counterfactual noise $E(x)$ sharing the law of $E$. -/
@[expose]
noncomputable def populationCounterfactualCondProb (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic)
    (S : Finset I) (x : ∀ i : S, Dom i.1) (Y : Finset I) (y : ∀ i : Y, Dom i.1)
    (ev : U → E → Prop) [∀ u, DecidablePred (ev u)] : ℝ :=
  (∑ u : U, M.unitDist.1 u *
      ∑ p : E × E,
        if M.counterfactualOutcome hacyc S x Y u p.2 = y ∧ ev u p.1
        then M.noiseDist.1 p.1 * M.noiseDist.1 p.2 else 0) /
    M.evidenceMarginalProb ev

/-- Definitional unfolding of `DiscoSCM.populationCounterfactualCondProb`. -/
theorem populationCounterfactualCondProb_def (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic)
    (S : Finset I) (x : ∀ i : S, Dom i.1) (Y : Finset I) (y : ∀ i : Y, Dom i.1)
    (ev : U → E → Prop) [∀ u, DecidablePred (ev u)] :
    M.populationCounterfactualCondProb hacyc S x Y y ev =
      (∑ u : U, M.unitDist.1 u *
          ∑ p : E × E,
            if M.counterfactualOutcome hacyc S x Y u p.2 = y ∧ ev u p.1
            then M.noiseDist.1 p.1 * M.noiseDist.1 p.2 else 0) /
        M.evidenceMarginalProb ev := by rfl

/-- **Population-Level Valuations (Abduction–Valuation–Reduction)**: for any observed evidence
trace `ev` with `P(ev) > 0`, the population-level counterfactual valuation $P(Y(x) = y \mid e)$
equals the abduction-weighted average of individual-level valuations:
$$P(Y(x) = y \mid e) = \sum_{u \in U} P(y_x; u) \, P(u \mid e).$$ -/
theorem population_valuation_eq (M : DiscoSCM U I E Dom) (hacyc : M.IsAcyclic)
    (S : Finset I) (x : ∀ i : S, Dom i.1) (Y : Finset I) (y : ∀ i : Y, Dom i.1)
    (ev : U → E → Prop) [∀ u, DecidablePred (ev u)]
    (hev_pos : 0 < M.evidenceMarginalProb ev) :
    M.populationCounterfactualCondProb hacyc S x Y y ev =
      ∑ u : U, M.layer2Prob hacyc S x Y y u * (M.abductPosterior ev hev_pos).1 u := by
  rw [populationCounterfactualCondProb, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hinner : (∑ p : E × E,
      if M.counterfactualOutcome hacyc S x Y u p.2 = y ∧ ev u p.1
      then M.noiseDist.1 p.1 * M.noiseDist.1 p.2 else 0) =
      (∑ e : E, if ev u e then M.noiseDist.1 e else 0) *
        M.layer2Prob hacyc S x Y y u := by
    rw [Fintype.sum_prod_type, Finset.sum_mul, layer2Prob]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e_x _ ↦ ?_
    by_cases hev : ev u e <;> by_cases hy : M.counterfactualOutcome hacyc S x Y u e_x = y <;>
      simp [hev, hy]
  rw [hinner, abductPosterior_apply, layer2Prob]
  ring

/-- **Unconfoundedness given `U` implies Distribution-Consistency**: when the noise decomposes as
`E₁ × E₂` with product distribution `p₁ × p₂` such that treatment `S` depends only on `(u, e₁)` and
outcome `Y` under `u` depends only on `(S, e₂)` (so `U` blocks all confounding between `S` and `Y`),
Layer 2 interventional probability equals Layer 1 conditional probability:
$P(y_x; u) = P(y \mid x; u)$. -/
theorem layer2Prob_eq_layer1CondProb_of_unconfounded {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂]
    (M : DiscoSCM U I (E₁ × E₂) Dom) (hacyc : M.IsAcyclic)
    (p₁ : ProbDist E₁) (p₂ : ProbDist E₂)
    (hprod : ∀ e₁ e₂, M.noiseDist.1 (e₁, e₂) = p₁.1 e₁ * p₂.1 e₂)
    (S Y : Finset I)
    (treatFn : U → E₁ → (∀ i : S, Dom i.1))
    (htreat : ∀ u e₁ e₂, M.factualOutcome hacyc S u (e₁, e₂) = treatFn u e₁)
    (outFn : U → (∀ i : S, Dom i.1) → E₂ → (∀ i : Y, Dom i.1))
    (hout_obs : ∀ u e₁ e₂, M.factualOutcome hacyc Y u (e₁, e₂) = outFn u (treatFn u e₁) e₂)
    (hout_cf : ∀ u x e₁ e₂, M.counterfactualOutcome hacyc S x Y u (e₁, e₂) = outFn u x e₂)
    (u : U) (x : ∀ i : S, Dom i.1) (y : ∀ i : Y, Dom i.1)
    (hx_pos : 0 < M.layer1Prob hacyc S x u) :
    M.layer2Prob hacyc S x Y y u = M.layer1CondProb hacyc Y y S x u := by
  have hp1_sum : ∑ e₁ : E₁, p₁.1 e₁ = 1 := p₁.sum_eq_one
  have h2 : M.layer2Prob hacyc S x Y y u = ∑ e₂ : E₂, if outFn u x e₂ = y then p₂.1 e₂ else 0 := by
    rw [layer2Prob, Fintype.sum_prod_type]
    simp_rw [hout_cf, hprod]
    calc ∑ e₁ : E₁, ∑ e₂ : E₂, (if outFn u x e₂ = y then p₁.1 e₁ * p₂.1 e₂ else 0)
        = ∑ e₁ : E₁, p₁.1 e₁ * ∑ e₂ : E₂, (if outFn u x e₂ = y then p₂.1 e₂ else 0) := by
            refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
            split_ifs <;> ring
      _ = (∑ e₁ : E₁, p₁.1 e₁) * ∑ e₂ : E₂, (if outFn u x e₂ = y then p₂.1 e₂ else 0) := by
            rw [← Finset.sum_mul]
      _ = ∑ e₂ : E₂, if outFn u x e₂ = y then p₂.1 e₂ else 0 := by rw [hp1_sum, one_mul]
  have hden : (∑ e : E₁ × E₂, if M.factualOutcome hacyc S u e = x then M.noiseDist.1 e else 0) =
      ∑ e₁ : E₁, if treatFn u e₁ = x then p₁.1 e₁ else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    simp_rw [htreat, hprod]
    by_cases htx : treatFn u e₁ = x
    · simp [htx, ← Finset.mul_sum, p₂.sum_eq_one]
    · simp [htx]
  have hnum : (∑ e : E₁ × E₂,
      if M.factualOutcome hacyc Y u e = y ∧ M.factualOutcome hacyc S u e = x
      then M.noiseDist.1 e else 0) =
      (∑ e₁ : E₁, if treatFn u e₁ = x then p₁.1 e₁ else 0) *
        (∑ e₂ : E₂, if outFn u x e₂ = y then p₂.1 e₂ else 0) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    simp_rw [htreat, hout_obs, hprod]
    by_cases htx : treatFn u e₁ = x
    · simp only [htx, ↓reduceIte, and_true]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
      split_ifs <;> ring
    · simp [htx]
  have hp1_x_pos : 0 < ∑ e₁ : E₁, if treatFn u e₁ = x then p₁.1 e₁ else 0 := by
    rw [layer1Prob] at hx_pos
    exact hden ▸ hx_pos
  rw [layer1CondProb, hnum, hden, mul_div_cancel_left₀ _ hp1_x_pos.ne', h2]

/-- Bundled `DiscoSCM.IsDistributionConsistent hacyc S Y` theorem under unconfoundedness given
`U`. -/
theorem isDistributionConsistent_of_unconfounded {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂]
    (M : DiscoSCM U I (E₁ × E₂) Dom) (hacyc : M.IsAcyclic)
    (p₁ : ProbDist E₁) (p₂ : ProbDist E₂)
    (hprod : ∀ e₁ e₂, M.noiseDist.1 (e₁, e₂) = p₁.1 e₁ * p₂.1 e₂)
    (S Y : Finset I)
    (treatFn : U → E₁ → (∀ i : S, Dom i.1))
    (htreat : ∀ u e₁ e₂, M.factualOutcome hacyc S u (e₁, e₂) = treatFn u e₁)
    (outFn : U → (∀ i : S, Dom i.1) → E₂ → (∀ i : Y, Dom i.1))
    (hout_obs : ∀ u e₁ e₂, M.factualOutcome hacyc Y u (e₁, e₂) = outFn u (treatFn u e₁) e₂)
    (hout_cf : ∀ u x e₁ e₂, M.counterfactualOutcome hacyc S x Y u (e₁, e₂) = outFn u x e₂) :
    M.IsDistributionConsistent hacyc S Y :=
  fun u x y hx_pos ↦
    M.layer2Prob_eq_layer1CondProb_of_unconfounded hacyc p₁ p₂ hprod S Y
      treatFn htreat outFn hout_obs hout_cf u x y hx_pos

end LayerValuations

end DiscoSCM

end DiscoSCMFramework

end Papers.arxiv_2401_15867
