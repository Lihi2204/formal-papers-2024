module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Li, Owen Li, "A Simple and Fast
   Algorithm for Fair Cuts", arXiv:2411.19098, https://arxiv.org/abs/2411.19098. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.EventBind
public import Mathlib.Data.Nat.Log
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2411_19098.Defs
public import Papers.arxiv_2411_19098.ResidualMaxFlow

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fair Cut Algorithm (`arXiv:2411.19098`, Section 2 and Theorem 1)

This module formalizes Section 2 and Theorem 1 of Jason Li and Owen Li, *A Simple and Fast
Algorithm for Fair Cuts* (`arXiv:2411.19098`, `main.tex:86-88, 142-224`).

## Main definitions

- `isSaturatedCutEdge`, `filteredGraph`, `restrictFlow`, `stepResidual`, `progressMeasure`,
  `cutUpdateChoice`: per-iteration saturated-arc filtering and residual progress measure
  `c_{G'_i}(∂⃗ S_i)` (`main.tex:165-183`).
- `FairCutState`, `fairCutInitState`, `fairCutApplyResult`, `fairCutStep`, `fairCutRun`:
  explicit iterative fair-cut algorithm (`main.tex:161-180`).
- `fairCutStepPMF`, `fairCutRunPMF`: monadic `PMF` composition for randomized per-iteration
  residual flow/cut subroutines (`main.tex:86-88, 144-146`).
- `convenientIterCount`, `mainIterCount`, `mainInnerEps`: explicit logarithmic iteration counts
  and rescaled inner accuracy parameter for Theorems 3 and 1.

## Main results

- `progress_flow` (**Lemma 5**, `lem:progress-flow`, `main.tex:185-195`): a flow-update iteration
  reduces `c_{G'_i}(∂⃗ S_i)` by at least a factor of `3 / 4`.
- `progress_cut` (**Lemma 6**, `lem:progress-cut`, `main.tex:197-209`): a cut-update iteration
  reduces `c_{G'_i}(∂⃗ S_i)` by at least a factor of `3 / 4`.
- `fair_cut_output_correct` (**Lemma 7**, `main.tex:212-223`): once `c_{G'_{L+1}}(∂⃗ S_{L+1}) < 4ε`
  and `(L + 4) ε ≤ 1 / 2`, the maintained cut `S_{L+1}` is `(1 + (4L + 8)ε)`-fair.
- `fairCutRunPMF_failure_le`, `fairCutRunPMF_whp`: `L`-step union bound via
  `Cslib.Probability.PMF.toOuterMeasure_bind_failure_le` giving success probability `≥ 1 - L p`
  (and `≥ 1 - 1 / n^c` when `p ≤ 1 / (L n^c)`).
- `main_convenient` (**Theorem 3**, `thm:main-convenient`, `main.tex:144-146`): computes a
  `(1 + O(ε log n))`-fair cut on any undirected graph with integral polynomial capacities in
  `O(log n)` calls to Theorem 4 (`residualFlowCutSolver`).
- `main_fair_cut` (**Theorem 1**, `thm:main`, `main.tex:86-88`): for every `ε > 0` and every
  undirected graph with integral polynomial capacities, computes a `(1 + ε)`-fair `(s, t)`-cut
  in `O(log(n / min ε 1))` calls to Theorem 4 (`O(log n)` calls when `ε ≥ 1 / poly(n)`).
- `diamond_isFairCut_one`, `diamond_not_isFairCut_three_halves`, `diamond_main_fair_cut`:
  concrete non-degenerate positive and negative sharpness witnesses on a 4-vertex graph.
-/

public section

namespace Papers.arxiv_2411_19098

open scoped BigOperators ENNReal

/-! ### 1. Filtered subgraph, restricted flow, and progress measure (`main.tex:165-183`) -/

section StepDefs

variable {V : Type*}

/-- Predicate identifying undirected edges `{u, v} ∈ ∂ S \ U` whose forward arc across `S` is
strictly more than `(1 - 4ε)`-saturated (`main.tex:165-167`). -/
public def isSaturatedCutEdge (G : UndirGraph V) (ε : ℝ) (S : Finset V) (f : V → V → ℝ)
    (u v : V) : Prop :=
  (u ∈ S ∧ v ∉ S ∧ (1 - 4 * ε) * G.cap u v < f u v) ∨
    (v ∈ S ∧ u ∉ S ∧ (1 - 4 * ε) * G.cap v u < f v u)

/-- Characterization of `isSaturatedCutEdge`. -/
public theorem isSaturatedCutEdge_iff (G : UndirGraph V) (ε : ℝ) (S : Finset V) (f : V → V → ℝ)
    (u v : V) :
    isSaturatedCutEdge G ε S f u v ↔
      (u ∈ S ∧ v ∉ S ∧ (1 - 4 * ε) * G.cap u v < f u v) ∨
        (v ∈ S ∧ u ∉ S ∧ (1 - 4 * ε) * G.cap v u < f v u) :=
  Iff.rfl

/-- `isSaturatedCutEdge` is symmetric in `(u, v)`. -/
public theorem isSaturatedCutEdge_symm {G : UndirGraph V} {ε : ℝ} {S : Finset V}
    {f : V → V → ℝ} {u v : V} :
    isSaturatedCutEdge G ε S f u v ↔ isSaturatedCutEdge G ε S f v u := by
  simp only [isSaturatedCutEdge_iff]
  exact or_comm

/-- No self-loop is a saturated cut edge. -/
public theorem not_isSaturatedCutEdge_self (G : UndirGraph V) (ε : ℝ) (S : Finset V)
    (f : V → V → ℝ) (u : V) :
    ¬ isSaturatedCutEdge G ε S f u u := by
  rw [isSaturatedCutEdge_iff]
  rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact h2 h1

/-- On a forward cut arc `(u, v) ∈ ∂⃗ S`, `isSaturatedCutEdge` reduces to
`(1 - 4ε) c_G(u, v) < f(u, v)`. -/
public theorem isSaturatedCutEdge_of_mem_not_mem {G : UndirGraph V} {ε : ℝ} {S : Finset V}
    {f : V → V → ℝ} {u v : V} (hu : u ∈ S) (hv : v ∉ S) :
    isSaturatedCutEdge G ε S f u v ↔ (1 - 4 * ε) * G.cap u v < f u v := by
  rw [isSaturatedCutEdge_iff]
  constructor
  · rintro (⟨_, _, h⟩ | ⟨hv', _, _⟩)
    · exact h
    · exact absurd hv' hv
  · intro h
    exact Or.inl ⟨hu, hv, h⟩

/-- The filtered undirected graph `G_i = G \ (∂ S_i \ U_i)` (`main.tex:167`), obtained by removing
edges in `∂ S_i` that are nearly saturated in the forward direction. -/
public noncomputable def filteredGraph (G : UndirGraph V) (ε : ℝ) (S : Finset V)
    (f : V → V → ℝ) : UndirGraph V where
  cap u v :=
    let _ := Classical.propDecidable (isSaturatedCutEdge G ε S f u v)
    if isSaturatedCutEdge G ε S f u v then 0 else G.cap u v
  cap_nonneg u v := by
    dsimp only
    split_ifs
    · exact le_rfl
    · exact G.cap_nonneg u v
  cap_symm u v := by
    dsimp only
    have hsym := isSaturatedCutEdge_symm (G := G) (ε := ε) (S := S) (f := f) (u := u) (v := v)
    by_cases h : isSaturatedCutEdge G ε S f u v
    · have h' : isSaturatedCutEdge G ε S f v u := hsym.1 h
      simp [h, h']
    · have h' : ¬ isSaturatedCutEdge G ε S f v u := fun hv ↦ h (hsym.2 hv)
      simp [h, h', G.cap_symm u v]
  cap_self u := by
    dsimp only
    simp [not_isSaturatedCutEdge_self, G.cap_self u]

/-- On a saturated cut edge, `filteredGraph` has capacity `0`. -/
public theorem filteredGraph_cap_of_sat {G : UndirGraph V} {ε : ℝ} {S : Finset V}
    {f : V → V → ℝ} {u v : V} (h : isSaturatedCutEdge G ε S f u v) :
    (filteredGraph G ε S f).cap u v = 0 := by
  unfold filteredGraph
  simp [h]

/-- On a non-saturated edge, `filteredGraph` retains the capacity of `G`. -/
public theorem filteredGraph_cap_of_not_sat {G : UndirGraph V} {ε : ℝ} {S : Finset V}
    {f : V → V → ℝ} {u v : V} (h : ¬ isSaturatedCutEdge G ε S f u v) :
    (filteredGraph G ε S f).cap u v = G.cap u v := by
  unfold filteredGraph
  simp [h]

/-- `filteredGraph G ε S f` is a subgraph of `G`. -/
public theorem filteredGraph_isSubgraph (G : UndirGraph V) (ε : ℝ) (S : Finset V)
    (f : V → V → ℝ) :
    (filteredGraph G ε S f).toDirGraph.IsSubgraph G.toDirGraph := by
  rw [DirGraph.isSubgraph_iff]
  intro u v
  simp only [UndirGraph.toDirGraph_cap]
  by_cases h : isSaturatedCutEdge G ε S f u v
  · rw [filteredGraph_cap_of_sat h]
    exact G.cap_nonneg u v
  · rw [filteredGraph_cap_of_not_sat h]

/-- The restricted flow `f|_{G_i}` (`main.tex:168`), zeroing flow on edges deleted in
`filteredGraph`. -/
public noncomputable def restrictFlow (G : UndirGraph V) (ε : ℝ) (S : Finset V)
    (f : V → V → ℝ) (u v : V) : ℝ :=
  let _ := Classical.propDecidable (isSaturatedCutEdge G ε S f u v)
  if isSaturatedCutEdge G ε S f u v then 0 else f u v

/-- On a saturated cut edge, `restrictFlow` is `0`. -/
public theorem restrictFlow_of_sat {G : UndirGraph V} {ε : ℝ} {S : Finset V}
    {f : V → V → ℝ} {u v : V} (h : isSaturatedCutEdge G ε S f u v) :
    restrictFlow G ε S f u v = 0 := by
  unfold restrictFlow
  simp [h]

/-- On a non-saturated edge, `restrictFlow` agrees with `f`. -/
public theorem restrictFlow_of_not_sat {G : UndirGraph V} {ε : ℝ} {S : Finset V}
    {f : V → V → ℝ} {u v : V} (h : ¬ isSaturatedCutEdge G ε S f u v) :
    restrictFlow G ε S f u v = f u v := by
  unfold restrictFlow
  simp [h]

/-- Restricting a feasible flow in `G` yields a feasible flow in `filteredGraph G ε S f`. -/
public theorem isFeasibleFlow_restrictFlow {G : UndirGraph V} {ε : ℝ} {S : Finset V}
    {f : V → V → ℝ} (hf : IsFeasibleFlow G.toDirGraph f) :
    IsFeasibleFlow (filteredGraph G ε S f).toDirGraph (restrictFlow G ε S f) := by
  rw [isFeasibleFlow_iff] at hf ⊢
  refine ⟨fun u v ↦ ?_, fun u v ↦ ?_⟩
  · by_cases h : isSaturatedCutEdge G ε S f u v
    · rw [restrictFlow_of_sat h]
    · rw [restrictFlow_of_not_sat h]
      exact hf.1 u v
  · simp only [UndirGraph.toDirGraph_cap]
    by_cases h : isSaturatedCutEdge G ε S f u v
    · rw [restrictFlow_of_sat h, filteredGraph_cap_of_sat h]
    · rw [restrictFlow_of_not_sat h, filteredGraph_cap_of_not_sat h]
      simpa only [UndirGraph.toDirGraph_cap] using hf.2 u v

/-- The per-iteration residual graph `G'_i` of `G_i` for the restricted flow `f_i|_{G_i}`
(`main.tex:168`). -/
public noncomputable def stepResidual (G : UndirGraph V) (ε : ℝ) (S : Finset V)
    (f : V → V → ℝ) (hf : IsFeasibleSimpleFlow G f) : DirGraph V :=
  residualGraph (filteredGraph G ε S f).toDirGraph (restrictFlow G ε S f)
    (isFeasibleFlow_restrictFlow (isFeasibleSimpleFlow_iff.1 hf).1)

/-- `stepResidual G ε S f hf` is a residual graph of `filteredGraph G ε S f`. -/
public theorem isResidualGraph_stepResidual (G : UndirGraph V) (ε : ℝ) (S : Finset V)
    (f : V → V → ℝ) (hf : IsFeasibleSimpleFlow G f) :
    IsResidualGraph (filteredGraph G ε S f) (stepResidual G ε S f hf) :=
  isResidualGraph_iff.2
    ⟨restrictFlow G ε S f, isFeasibleFlow_restrictFlow (isFeasibleSimpleFlow_iff.1 hf).1, rfl⟩

/-- On a saturated cut edge, `stepResidual` has capacity `0`. -/
public theorem stepResidual_cap_of_sat {G : UndirGraph V} {ε : ℝ} {S : Finset V}
    {f : V → V → ℝ} (hf : IsFeasibleSimpleFlow G f) {u v : V}
    (h : isSaturatedCutEdge G ε S f u v) :
    (stepResidual G ε S f hf).cap u v = 0 := by
  have hrev : isSaturatedCutEdge G ε S f v u := isSaturatedCutEdge_symm.1 h
  unfold stepResidual
  rw [residualGraph_cap, UndirGraph.toDirGraph_cap, filteredGraph_cap_of_sat h,
    restrictFlow_of_sat h, restrictFlow_of_sat hrev]
  ring

/-- On a non-saturated edge, `stepResidual` has capacity `c_G(u, v) - f(u, v) + f(v, u)`. -/
public theorem stepResidual_cap_of_not_sat {G : UndirGraph V} {ε : ℝ} {S : Finset V}
    {f : V → V → ℝ} (hf : IsFeasibleSimpleFlow G f) {u v : V}
    (h : ¬ isSaturatedCutEdge G ε S f u v) :
    (stepResidual G ε S f hf).cap u v = G.cap u v - f u v + f v u := by
  have hrev : ¬ isSaturatedCutEdge G ε S f v u := fun hv ↦ h (isSaturatedCutEdge_symm.2 hv)
  unfold stepResidual
  rw [residualGraph_cap, UndirGraph.toDirGraph_cap, filteredGraph_cap_of_not_sat h,
    restrictFlow_of_not_sat h, restrictFlow_of_not_sat hrev]

/-- Every unsaturated forward cut arc `(u, v) ∈ ∂⃗ S` has residual capacity at least
`4ε · c_{G_i}(u, v)` (`main.tex:189`). -/
public theorem four_mul_eps_mul_filteredGraph_le_stepResidual {G : UndirGraph V} {ε : ℝ}
    {S : Finset V} {f : V → V → ℝ} (hf : IsFeasibleSimpleFlow G f) {u v : V}
    (hu : u ∈ S) (hv : v ∉ S) :
    4 * ε * (filteredGraph G ε S f).cap u v ≤ (stepResidual G ε S f hf).cap u v := by
  by_cases hsat : isSaturatedCutEdge G ε S f u v
  · rw [filteredGraph_cap_of_sat hsat, stepResidual_cap_of_sat hf hsat, mul_zero]
  · rw [filteredGraph_cap_of_not_sat hsat, stepResidual_cap_of_not_sat hf hsat]
    have hnot : ¬ (1 - 4 * ε) * G.cap u v < f u v := by
      rwa [isSaturatedCutEdge_of_mem_not_mem hu hv] at hsat
    have hle : f u v ≤ (1 - 4 * ε) * G.cap u v := not_lt.1 hnot
    have hvu : 0 ≤ f v u := (isFeasibleFlow_iff.1 (isFeasibleSimpleFlow_iff.1 hf).1).1 v u
    linarith

/-- Augmenting `f` by a feasible flow `h` in `stepResidual G ε S f hf` yields a feasible simple
flow in `G`. -/
public theorem isFeasibleSimpleFlow_augment_stepResidual {G : UndirGraph V} {ε : ℝ}
    {S : Finset V} {f h : V → V → ℝ} (hf : IsFeasibleSimpleFlow G f)
    (hh : IsFeasibleFlow (stepResidual G ε S f hf) h) :
    IsFeasibleSimpleFlow G (augmentUndirFlow f h) := by
  rw [isFeasibleFlow_iff] at hh
  have hf1 := isFeasibleFlow_iff.1 (isFeasibleSimpleFlow_iff.1 hf).1
  refine isFeasibleSimpleFlow_augmentUndirFlow (isNonnegFlow_iff.2 hh.1) fun u v ↦ ?_
  have hle := hh.2 u v
  by_cases hsat : isSaturatedCutEdge G ε S f u v
  · rw [stepResidual_cap_of_sat hf hsat] at hle
    have h1 : f u v ≤ G.cap u v := by simpa [UndirGraph.toDirGraph_cap] using hf1.2 u v
    have h2 : 0 ≤ f v u := hf1.1 v u
    linarith
  · rw [stepResidual_cap_of_not_sat hf hsat] at hle
    exact hle

variable [Fintype V] [DecidableEq V]

/-- The progress measure `c_{G'_i}(∂⃗ S_i)` (`main.tex:183`). -/
public noncomputable def progressMeasure (G : UndirGraph V) (ε : ℝ) (S : Finset V)
    (f : V → V → ℝ) (hf : IsFeasibleSimpleFlow G f) : ℝ :=
  (stepResidual G ε S f hf).cutCap S

/-- The progress measure is always nonnegative. -/
public theorem progressMeasure_nonneg (G : UndirGraph V) (ε : ℝ) (S : Finset V)
    (f : V → V → ℝ) (hf : IsFeasibleSimpleFlow G f) :
    0 ≤ progressMeasure G ε S f hf :=
  (stepResidual G ε S f hf).cutCap_nonneg S

/-- Lower bound `4ε · c_{G_i}(∂ S_i) ≤ c_{G'_i}(∂⃗ S_i)` (`main.tex:189`). -/
public theorem four_mul_eps_mul_cutCap_le_progressMeasure (G : UndirGraph V) (ε : ℝ) (S : Finset V)
    (f : V → V → ℝ) (hf : IsFeasibleSimpleFlow G f) :
    4 * ε * (filteredGraph G ε S f).toDirGraph.cutCap S ≤ progressMeasure G ε S f hf := by
  unfold progressMeasure
  rw [DirGraph.cutCap_eq_sum, DirGraph.cutCap_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  have hv' : v ∉ S := (Finset.mem_sdiff.1 hv).2
  simpa only [UndirGraph.toDirGraph_cap] using
    four_mul_eps_mul_filteredGraph_le_stepResidual hf hu hv'

/-- At the zero flow, `progressMeasure G ε S 0 _ ≤ c_G(∂⃗ S)`. -/
public theorem progressMeasure_zero_le (G : UndirGraph V) (ε : ℝ) (S : Finset V) :
    progressMeasure G ε S (fun _ _ ↦ 0) (isFeasibleSimpleFlow_zero G) ≤ G.toDirGraph.cutCap S := by
  unfold progressMeasure
  refine DirGraph.cutCap_mono ?_ S
  rw [DirGraph.isSubgraph_iff]
  intro u v
  rw [UndirGraph.toDirGraph_cap]
  by_cases hsat : isSaturatedCutEdge G ε S (fun _ _ ↦ 0) u v
  · rw [stepResidual_cap_of_sat _ hsat]
    exact G.cap_nonneg u v
  · rw [stepResidual_cap_of_not_sat _ hsat]
    simp

/-- Cut-update selector (`main.tex:176`): choose whichever of `S ∪ X` or `S ∩ X` minimizes
`G'.cutCap`. -/
public noncomputable def cutUpdateChoice (G' : DirGraph V) (S X : Finset V) : Finset V :=
  if G'.cutCap (S ∪ X) ≤ G'.cutCap (S ∩ X) then S ∪ X else S ∩ X

/-- `cutUpdateChoice` preserves being an `(s, t)`-cut. -/
public theorem isSTCut_cutUpdateChoice {G' : DirGraph V} {s t : V} {S X : Finset V}
    (hS : IsSTCut s t S) (hX : IsSTCut s t X) :
    IsSTCut s t (cutUpdateChoice G' S X) := by
  unfold cutUpdateChoice
  split_ifs
  · exact hS.union hX
  · exact hS.inter hX

/-- `cutUpdateChoice` achieves the minimum of the two cut capacities. -/
public theorem cutCap_cutUpdateChoice_eq_min (G' : DirGraph V) (S X : Finset V) :
    G'.cutCap (cutUpdateChoice G' S X) = min (G'.cutCap (S ∪ X)) (G'.cutCap (S ∩ X)) := by
  unfold cutUpdateChoice
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

end StepDefs

/-! ### 2. Progress lemmas: Lemmas 5 and 6 (`main.tex:185-209`) -/

section ProgressLemmas

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 5 (`lem:progress-flow`, `main.tex:185-195`)**: If Theorem 4 returns a feasible residual
flow `h` in `G'_i` routing demand `d` whose leftover demand `τ (1_s - 1_t) - d` (for
`τ = (1 / 2) * c_{G'_i}(∂⃗ S_i)`) is routable in `G_i` with congestion `ε`, then updating
`f_{i+1} = augmentUndirFlow f_i h` and keeping `S_{i+1} = S_i` decreases the progress measure by
at least a factor of `3 / 4`. -/
public theorem progress_flow {G : UndirGraph V} {ε : ℝ} {s t : V} {S : Finset V}
    {f h : V → V → ℝ} {d : V → ℝ} (hf : IsFeasibleSimpleFlow G f) (hS : IsSTCut s t S)
    (hspec : ResidualFlowCutSpec (filteredGraph G ε S f) (stepResidual G ε S f hf) s t
      ((1 / 2) * progressMeasure G ε S f hf) ε (.flow h d)) :
    progressMeasure G ε S (augmentUndirFlow f h)
        (isFeasibleSimpleFlow_augment_stepResidual hf
          ((residualFlowCutSpec_flow_iff _ _ _ _ _ _ _ _).1 hspec).1) ≤
      (3 / 4) * progressMeasure G ε S f hf := by
  rw [residualFlowCutSpec_flow_iff] at hspec
  rcases hspec with ⟨hh, hd, r, hr, hrr⟩
  rw [routesDemand_iff] at hd hrr
  have hh' := isFeasibleFlow_iff.1 hh
  set G_i := filteredGraph G ε S f
  set G'_i := stepResidual G ε S f hf
  set Φ := progressMeasure G ε S f hf
  set f' := augmentUndirFlow f h
  have hf' : IsFeasibleSimpleFlow G f' := isFeasibleSimpleFlow_augment_stepResidual hf hh
  -- Step 1: `h + r` routes `(1/2) Φ (1_s - 1_t)`, so `netFlowAcross h S + netFlowAcross r S = Φ/2`.
  have hsum_hr : netFlowAcross h S + netFlowAcross r S = (1 / 2) * Φ := by
    rw [← sum_netOutflow_eq_netFlowAcross h S, ← sum_netOutflow_eq_netFlowAcross r S,
      ← Finset.sum_add_distrib]
    have hpt : ∀ v ∈ S, netOutflow h v + netOutflow r v = stDemand s t ((1 / 2) * Φ) v := by
      intro v _
      rw [hd v, hrr v]
      simp
    rw [Finset.sum_congr rfl hpt]
    exact sum_stDemand_of_isSTCut hS ((1 / 2) * Φ)
  -- Step 2: `|netFlowAcross r S| ≤ ε * c_{G_i}(∂ S) ≤ (1 / 4) * Φ`.
  have hr_bound : netFlowAcross r S ≤ (1 / 4) * Φ := by
    have h1 := abs_netFlowAcross_le_of_hasCongestion hr S
    have h2 : netFlowAcross r S ≤ ε * G_i.toDirGraph.cutCap S := (le_abs_self _).trans h1
    have h3 : 4 * ε * G_i.toDirGraph.cutCap S ≤ Φ :=
      four_mul_eps_mul_cutCap_le_progressMeasure G ε S f hf
    linarith
  have hh_flow : (1 / 4) * Φ ≤ netFlowAcross h S := by linarith
  -- Step 3: Termwise bound on every forward cut arc `(u, v) ∈ ∂⃗ S`:
  -- `c_{G'_{i+1}}(u, v) ≤ c_{G'_i}(u, v) - (h(u, v) - h(v, u))`.
  have hterm : ∀ u ∈ S, ∀ v ∈ Finset.univ \ S,
      (stepResidual G ε S f' hf').cap u v ≤ G'_i.cap u v - (h u v - h v u) := by
    intro u hu v hv
    have hv' : v ∉ S := (Finset.mem_sdiff.1 hv).2
    by_cases hsat : isSaturatedCutEdge G ε S f u v
    · have hrev : isSaturatedCutEdge G ε S f v u := isSaturatedCutEdge_symm.1 hsat
      have hcap0 : G'_i.cap u v = 0 := stepResidual_cap_of_sat hf hsat
      have hcap0' : G'_i.cap v u = 0 := stepResidual_cap_of_sat hf hrev
      have huv0 : h u v = 0 := le_antisymm (hcap0 ▸ hh'.2 u v) (hh'.1 u v)
      have hvu0 : h v u = 0 := le_antisymm (hcap0' ▸ hh'.2 v u) (hh'.1 v u)
      have hf'_eq : f' u v = f u v := augmentUndirFlow_eq_of_zero hf huv0 hvu0
      have hsat' : isSaturatedCutEdge G ε S f' u v := by
        rw [isSaturatedCutEdge_of_mem_not_mem hu hv'] at hsat ⊢
        rwa [hf'_eq]
      rw [stepResidual_cap_of_sat hf' hsat', hcap0, huv0, hvu0]
      linarith
    · by_cases hsat' : isSaturatedCutEdge G ε S f' u v
      · rw [stepResidual_cap_of_sat hf' hsat']
        have h1 : h u v ≤ G'_i.cap u v := hh'.2 u v
        have h2 : 0 ≤ h v u := hh'.1 v u
        linarith
      · rw [stepResidual_cap_of_not_sat hf' hsat', stepResidual_cap_of_not_sat hf hsat]
        have hsub := augmentUndirFlow_sub_rev f h u v
        change f' u v - f' v u = (f u v - f v u) + (h u v - h v u) at hsub
        linarith
  -- Step 4: Summing over `(u, v) ∈ ∂⃗ S` yields `Φ' ≤ Φ - netFlowAcross h S ≤ (3 / 4) * Φ`.
  have hsum_le : progressMeasure G ε S f' hf' ≤ Φ - netFlowAcross h S := by
    change (stepResidual G ε S f' hf').cutCap S ≤ G'_i.cutCap S - netFlowAcross h S
    rw [DirGraph.cutCap_eq_sum, DirGraph.cutCap_eq_sum, netFlowAcross_eq_sum_sub]
    calc
      ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (stepResidual G ε S f' hf').cap u v
        ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (G'_i.cap u v - (h u v - h v u)) :=
          Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hterm u hu v hv
      _ = (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, G'_i.cap u v) -
            ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (h u v - h v u) := by
          simp only [Finset.sum_sub_distrib]
  linarith

/-- **Lemma 6 (`lem:progress-cut`, `main.tex:197-209`)**: If Theorem 4 returns an `(s, t)`-cut `X`
with `c_{G'_i}(∂⃗ X) ≤ (1 / 2) c_{G'_i}(∂⃗ S_i)`, then keeping `f_{i+1} = f_i` and setting
`S_{i+1} = argmin_{T ∈ {S_i ∪ X, S_i ∩ X}} c_{G'_i}(∂⃗ T)` decreases the progress measure by at
least a factor of `3 / 4`. -/
public theorem progress_cut {G : UndirGraph V} {ε : ℝ} {S X : Finset V} {f : V → V → ℝ}
    (hf : IsFeasibleSimpleFlow G f)
    (hX_cap : (stepResidual G ε S f hf).cutCap X ≤ (1 / 2) * progressMeasure G ε S f hf) :
    progressMeasure G ε (cutUpdateChoice (stepResidual G ε S f hf) S X) f hf ≤
      (3 / 4) * progressMeasure G ε S f hf := by
  set G'_i := stepResidual G ε S f hf
  set S' := cutUpdateChoice G'_i S X
  -- Step 1: Submodularity gives `c_{G'_i}(∂⃗ S') ≤ (3 / 4) * c_{G'_i}(∂⃗ S)`.
  have hsubmod : G'_i.cutCap (S ∪ X) + G'_i.cutCap (S ∩ X) ≤ G'_i.cutCap S + G'_i.cutCap X :=
    G'_i.cutCap_submodular S X
  have hmin : G'_i.cutCap S' = min (G'_i.cutCap (S ∪ X)) (G'_i.cutCap (S ∩ X)) :=
    cutCap_cutUpdateChoice_eq_min G'_i S X
  have hS'_le : G'_i.cutCap S' ≤ (3 / 4) * progressMeasure G ε S f hf := by
    have h1 : G'_i.cutCap S' ≤ G'_i.cutCap (S ∪ X) := hmin ▸ min_le_left _ _
    have h2 : G'_i.cutCap S' ≤ G'_i.cutCap (S ∩ X) := hmin ▸ min_le_right _ _
    change G'_i.cutCap X ≤ (1 / 2) * G'_i.cutCap S at hX_cap
    change G'_i.cutCap S' ≤ (3 / 4) * G'_i.cutCap S
    linarith
  -- Step 2: `c_{G'_{i+1}}(∂⃗ S') ≤ c_{G'_i}(∂⃗ S')` because every arc `(u, v) ∈ ∂⃗ S'` present in
  -- `G'_{i+1}` is also present in `G'_i` with the exact same residual capacity.
  have hmon : (stepResidual G ε S' f hf).cutCap S' ≤ G'_i.cutCap S' := by
    rw [DirGraph.cutCap_eq_sum, DirGraph.cutCap_eq_sum]
    refine Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ ?_
    have hv' : v ∉ S' := (Finset.mem_sdiff.1 hv).2
    by_cases hsat' : isSaturatedCutEdge G ε S' f u v
    · rw [stepResidual_cap_of_sat hf hsat']
      exact G'_i.cap_nonneg u v
    · have hunsat : ¬ (1 - 4 * ε) * G.cap u v < f u v := by
        rwa [isSaturatedCutEdge_of_mem_not_mem hu hv'] at hsat'
      have hnot_sat : ¬ isSaturatedCutEdge G ε S f u v := by
        rw [isSaturatedCutEdge_iff]
        rintro (⟨_, _, hlt⟩ | ⟨hvS, huS, _⟩)
        · exact hunsat hlt
        · dsimp only [S', cutUpdateChoice] at hu hv'
          split_ifs at hu hv'
          · exact hv' (Finset.mem_union_left X hvS)
          · exact huS (Finset.mem_inter.1 hu).1
      rw [stepResidual_cap_of_not_sat hf hsat', stepResidual_cap_of_not_sat hf hnot_sat]
  exact hmon.trans hS'_le

end ProgressLemmas

/-! ### 3. Iterative fair-cut algorithm and Lemma 7 (`main.tex:161-180, 212-223`) -/

section FairCutAlgo

variable {V : Type*}

/-- State maintained across iterations of the fair-cut algorithm (`main.tex:162-179`): an
`(s, t)`-cut `cut` and a feasible simple flow `flow` in `G`. -/
public structure FairCutState (G : UndirGraph V) (s t : V) where
  /-- Maintained `(s, t)`-cut `S_i`. -/
  cut : Finset V
  /-- Maintained feasible simple flow `f_i` in `G`. -/
  flow : V → V → ℝ
  /-- Proof that `cut` is an `(s, t)`-cut. -/
  cut_isSTCut : IsSTCut s t cut
  /-- Proof that `flow` is feasible and anti-parallel-free in `G`. -/
  flow_feasible : IsFeasibleSimpleFlow G flow

/-- Initial state (`main.tex:162`): `S_1 = {s}` and `f_1 = 0`. -/
public def fairCutInitState (G : UndirGraph V) (s t : V) (hst : s ≠ t) : FairCutState G s t where
  cut := {s}
  flow := fun _ _ ↦ 0
  cut_isSTCut := isSTCut_singleton hst
  flow_feasible := isFeasibleSimpleFlow_zero G

/-- Initial cut is `{s}`. -/
@[simp]
public theorem fairCutInitState_cut (G : UndirGraph V) (s t : V) (hst : s ≠ t) :
    (fairCutInitState G s t hst).cut = {s} := by
  rfl

/-- Initial flow is the zero flow. -/
@[simp]
public theorem fairCutInitState_flow (G : UndirGraph V) (s t : V) (hst : s ≠ t) :
    (fairCutInitState G s t hst).flow = fun _ _ ↦ 0 := by
  rfl

variable [Fintype V] [DecidableEq V]

/-- Deterministic state update applying a `ResidualFlowCutResult` (`main.tex:170-177`). If a
randomized call fails to satisfy the expected feasibility/cut condition, the state is left
unchanged so the invariant on valid states remains well-typed. -/
public noncomputable def fairCutApplyResult {G : UndirGraph V} {s t : V} (ε : ℝ)
    (st : FairCutState G s t) (res : ResidualFlowCutResult V) : FairCutState G s t :=
  match res with
  | .cut X =>
      let _ := Classical.propDecidable (IsSTCut s t X)
      if hX : IsSTCut s t X then
        let G'_i := stepResidual G ε st.cut st.flow st.flow_feasible
        { cut := cutUpdateChoice G'_i st.cut X
          flow := st.flow
          cut_isSTCut := isSTCut_cutUpdateChoice st.cut_isSTCut hX
          flow_feasible := st.flow_feasible }
      else st
  | .flow h _ =>
      let G'_i := stepResidual G ε st.cut st.flow st.flow_feasible
      let _ := Classical.propDecidable (IsFeasibleFlow G'_i h)
      if hh : IsFeasibleFlow G'_i h then
        { cut := st.cut
          flow := augmentUndirFlow st.flow h
          cut_isSTCut := st.cut_isSTCut
          flow_feasible := isFeasibleSimpleFlow_augment_stepResidual st.flow_feasible hh }
      else st

/-- One deterministic iteration of the Section 2 fair-cut loop (`main.tex:165-177`), calling
Theorem 4 (`residualFlowCutSolver`) whenever `c_{G'_i}(∂⃗ S_i) > 0`. -/
public noncomputable def fairCutStep {G : UndirGraph V} {s t : V} (ε : ℝ) (hε : 0 < ε)
    (st : FairCutState G s t) : FairCutState G s t :=
  let Φ := progressMeasure G ε st.cut st.flow st.flow_feasible
  if hΦ : 0 < Φ then
    let G_i := filteredGraph G ε st.cut st.flow
    let G'_i := stepResidual G ε st.cut st.flow st.flow_feasible
    let res := residualFlowCutSolver G_i G'_i
      (isResidualGraph_stepResidual G ε st.cut st.flow st.flow_feasible)
      s t ((1 / 2) * Φ) ε (by positivity) hε
    fairCutApplyResult ε st res
  else st

/-- `L` iterations of the Section 2 fair-cut algorithm (`main.tex:161-180`). -/
public noncomputable def fairCutRun (G : UndirGraph V) (s t : V) (hst : s ≠ t)
    (ε : ℝ) (hε : 0 < ε) : ℕ → FairCutState G s t
  | 0 => fairCutInitState G s t hst
  | k + 1 => fairCutStep ε hε (fairCutRun G s t hst ε hε k)

/-- Inductive analysis invariant after `k` iterations:
1. `c_{G'_{k+1}}(∂⃗ S_{k+1}) ≤ (3 / 4)^k * c_G(∂⃗ {s})`;
2. there exists a residual error flow `R` in `G` of congestion `k * ε` such that `f_{k+1} + R` is
   an `(s, t)`-flow (`main.tex:216-218`). -/
public def FairCutInv (G : UndirGraph V) (s t : V) (ε : ℝ) (k : ℕ)
    (st : FairCutState G s t) : Prop :=
  progressMeasure G ε st.cut st.flow st.flow_feasible ≤
      (3 / 4 : ℝ) ^ k * G.toDirGraph.cutCap {s} ∧
    ∃ R : V → V → ℝ, HasCongestion G.toDirGraph ((k : ℝ) * ε) R ∧
      IsSTFlow s t (fun u v ↦ st.flow u v + R u v)

/-- Characterization of `FairCutInv`. -/
public theorem fairCutInv_iff (G : UndirGraph V) (s t : V) (ε : ℝ) (k : ℕ)
    (st : FairCutState G s t) :
    FairCutInv G s t ε k st ↔
      progressMeasure G ε st.cut st.flow st.flow_feasible ≤
          (3 / 4 : ℝ) ^ k * G.toDirGraph.cutCap {s} ∧
        ∃ R : V → V → ℝ, HasCongestion G.toDirGraph ((k : ℝ) * ε) R ∧
          IsSTFlow s t (fun u v ↦ st.flow u v + R u v) :=
  Iff.rfl

/-- Base case of `FairCutInv` at `k = 0`. -/
public theorem fairCutInv_init (G : UndirGraph V) (s t : V) (hst : s ≠ t) (ε : ℝ) :
    FairCutInv G s t ε 0 (fairCutInitState G s t hst) := by
  refine ⟨?_, fun _ _ ↦ 0, ?_, ?_⟩
  · simpa using progressMeasure_zero_le G ε {s}
  · simpa using hasCongestion_zero G.toDirGraph
  · rw [isSTFlow_iff]
    refine ⟨0, ?_⟩
    rw [isSTFlowOfValue_iff, routesDemand_iff]
    intro v
    simp [netOutflow_eq]

/-- Single-step invariant preservation whenever `res` satisfies `ResidualFlowCutSpec` (when
`progressMeasure > 0`). -/
public theorem fairCutInv_applyResult {G : UndirGraph V} {s t : V} {ε : ℝ} (hε : 0 < ε)
    {k : ℕ} {st : FairCutState G s t} (hinv : FairCutInv G s t ε k st)
    {res : ResidualFlowCutResult V}
    (hres : 0 < progressMeasure G ε st.cut st.flow st.flow_feasible →
      ResidualFlowCutSpec (filteredGraph G ε st.cut st.flow)
        (stepResidual G ε st.cut st.flow st.flow_feasible)
        s t ((1 / 2) * progressMeasure G ε st.cut st.flow st.flow_feasible) ε res) :
    FairCutInv G s t ε (k + 1)
      (if 0 < progressMeasure G ε st.cut st.flow st.flow_feasible then
        fairCutApplyResult ε st res
      else st) := by
  rcases hinv with ⟨hprog, R, hR, hst_flow⟩
  rw [isSTFlow_iff] at hst_flow
  rcases hst_flow with ⟨τ_acc, hst_acc⟩
  rw [isSTFlowOfValue_iff, routesDemand_iff] at hst_acc
  have hcast : (((k + 1 : ℕ) : ℝ) * ε) = (k : ℝ) * ε + ε := by
    push_cast
    ring
  split_ifs with hΦ
  · have hspec := hres hΦ
    cases res with
    | cut X =>
      rw [residualFlowCutSpec_cut_iff] at hspec
      rcases hspec with ⟨hXst, hXlt⟩
      have hnext : fairCutApplyResult ε st (.cut X) =
          { cut := cutUpdateChoice (stepResidual G ε st.cut st.flow st.flow_feasible) st.cut X
            flow := st.flow
            cut_isSTCut := isSTCut_cutUpdateChoice st.cut_isSTCut hXst
            flow_feasible := st.flow_feasible } := by
        unfold fairCutApplyResult
        simp [hXst]
      rw [hnext]
      refine ⟨?_, R, ?_, isSTFlow_iff.2 ⟨τ_acc, isSTFlowOfValue_iff.2 (routesDemand_iff.2 hst_acc)⟩⟩
      · have hcut := progress_cut st.flow_feasible (le_of_lt hXlt)
        calc
          progressMeasure G ε
              (cutUpdateChoice (stepResidual G ε st.cut st.flow st.flow_feasible) st.cut X)
              st.flow st.flow_feasible
            ≤ (3 / 4) * progressMeasure G ε st.cut st.flow st.flow_feasible := hcut
          _ ≤ (3 / 4) * ((3 / 4 : ℝ) ^ k * G.toDirGraph.cutCap {s}) := by gcongr
          _ = (3 / 4 : ℝ) ^ (k + 1) * G.toDirGraph.cutCap {s} := by rw [pow_succ']; ring
      · exact hR.mono_congestion (by rw [hcast]; linarith)
    | flow h d =>
      have hspec' := hspec
      rw [residualFlowCutSpec_flow_iff] at hspec'
      rcases hspec' with ⟨hh, hd, r, hr, hrr⟩
      rw [routesDemand_iff] at hd hrr
      have hnext : fairCutApplyResult ε st (.flow h d) =
          { cut := st.cut
            flow := augmentUndirFlow st.flow h
            cut_isSTCut := st.cut_isSTCut
            flow_feasible := isFeasibleSimpleFlow_augment_stepResidual st.flow_feasible hh } := by
        unfold fairCutApplyResult
        simp [hh]
      rw [hnext]
      refine ⟨?_, fun u v ↦ R u v + r u v, ?_, isSTFlow_iff.2
        ⟨τ_acc + (1 / 2) * progressMeasure G ε st.cut st.flow st.flow_feasible,
          isSTFlowOfValue_iff.2 (routesDemand_iff.2 fun v ↦ ?_)⟩⟩
      · have hfl := progress_flow st.flow_feasible st.cut_isSTCut hspec
        calc
          progressMeasure G ε st.cut (augmentUndirFlow st.flow h)
              (isFeasibleSimpleFlow_augment_stepResidual st.flow_feasible hh)
            ≤ (3 / 4) * progressMeasure G ε st.cut st.flow st.flow_feasible := hfl
          _ ≤ (3 / 4) * ((3 / 4 : ℝ) ^ k * G.toDirGraph.cutCap {s}) := by gcongr
          _ = (3 / 4 : ℝ) ^ (k + 1) * G.toDirGraph.cutCap {s} := by rw [pow_succ']; ring
      · rw [hcast]
        exact hR.add (hr.mono_graph (filteredGraph_isSubgraph G ε st.cut st.flow))
      · dsimp only
        have h1 : netOutflow (fun u w ↦ augmentUndirFlow st.flow h u w + (R u w + r u w)) v =
            netOutflow (fun u w ↦ st.flow u w + R u w) v + (netOutflow h v + netOutflow r v) := by
          rw [netOutflow_add, netOutflow_augmentUndirFlow, netOutflow_add, netOutflow_add]
          ring
        rw [h1, hst_acc v, hd v, hrr v]
        simp only [Pi.sub_apply, stDemand_apply]
        split_ifs <;> ring
  · have hΦ0 : progressMeasure G ε st.cut st.flow st.flow_feasible = 0 :=
      le_antisymm (not_lt.1 hΦ) (progressMeasure_nonneg G ε st.cut st.flow st.flow_feasible)
    refine ⟨?_, R, hR.mono_congestion (by rw [hcast]; linarith),
      isSTFlow_iff.2 ⟨τ_acc, isSTFlowOfValue_iff.2 (routesDemand_iff.2 hst_acc)⟩⟩
    rw [hΦ0]
    exact mul_nonneg (by positivity) (G.toDirGraph.cutCap_nonneg {s})

/-- `fairCutRun` maintains `FairCutInv` for every iteration count `k : ℕ`. -/
public theorem fairCutRun_inv (G : UndirGraph V) (s t : V) (hst : s ≠ t)
    (ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    FairCutInv G s t ε k (fairCutRun G s t hst ε hε k) := by
  induction k with
  | zero => exact fairCutInv_init G s t hst ε
  | succ k ih =>
    unfold fairCutRun fairCutStep
    dsimp only
    split_ifs with hΦ
    · have hstep := fairCutInv_applyResult hε ih (res := residualFlowCutSolver
        (filteredGraph G ε (fairCutRun G s t hst ε hε k).cut (fairCutRun G s t hst ε hε k).flow)
        (stepResidual G ε (fairCutRun G s t hst ε hε k).cut (fairCutRun G s t hst ε hε k).flow
          (fairCutRun G s t hst ε hε k).flow_feasible)
        (isResidualGraph_stepResidual _ _ _ _ _) s t
        ((1 / 2) * progressMeasure G ε (fairCutRun G s t hst ε hε k).cut
          (fairCutRun G s t hst ε hε k).flow (fairCutRun G s t hst ε hε k).flow_feasible)
        ε (by positivity) hε) (fun _ ↦ residualFlowCutSolver_spec _ _ _ _ _ _ _ _ _)
      simpa [hΦ] using hstep
    · have hstep := fairCutInv_applyResult hε ih (res := .cut {s}) (fun h ↦ absurd h hΦ)
      simpa [hΦ] using hstep

/-- **Lemma 7 (`main.tex:212-223`)**: If `G` has minimum positive capacity at least `1`,
`0 < ε`, `(L + 4) ε ≤ 1 / 2`, and `st` satisfies `FairCutInv G s t ε L st` together with
`c_{G'_{L+1}}(∂⃗ S_{L+1}) < 4ε`, then `st.cut` is a `(1 + (4L + 8)ε)`-fair `(s, t)`-cut. -/
public theorem fair_cut_output_correct {G : UndirGraph V} {s t : V} {ε : ℝ} {L : ℕ}
    {st : FairCutState G s t} (hmin : G.HasMinCapOne) (hε : 0 < ε)
    (hsmall : ((L : ℝ) + 4) * ε ≤ 1 / 2)
    (hinv : FairCutInv G s t ε L st)
    (hprog_lt : progressMeasure G ε st.cut st.flow st.flow_feasible < 4 * ε) :
    IsFairCut G s t (1 + (4 * (L : ℝ) + 8) * ε) st.cut := by
  rw [UndirGraph.hasMinCapOne_iff] at hmin
  rcases hinv with ⟨_, R, hR, hst_flow⟩
  rw [isSTFlow_iff] at hst_flow
  rcases hst_flow with ⟨τ, hτ⟩
  rw [isSTFlowOfValue_iff, routesDemand_iff] at hτ
  have hR' := hasCongestion_iff.1 hR
  set S := st.cut
  set f := st.flow
  have hf := st.flow_feasible
  have hf_pair := isFeasibleSimpleFlow_iff.1 hf
  have hf1 := isFeasibleFlow_iff.1 hf_pair.1
  have hf2 := isAntiParallelFree_iff.1 hf_pair.2
  -- Step 1: No arc `(u, v) ∈ ∂⃗ S` can be unsaturated (else residual cap ≥ 4ε > progressMeasure).
  have hsat_all : ∀ u ∈ S, ∀ v ∉ S, (1 - 4 * ε) * G.cap u v ≤ f u v := by
    intro u hu v hv
    rcases hmin u v with h0 | h1
    · rw [h0, mul_zero]
      exact hf1.1 u v
    · by_contra hlt
      push Not at hlt
      have hnot_sat : ¬ isSaturatedCutEdge G ε S f u v := by
        rw [isSaturatedCutEdge_of_mem_not_mem hu hv]
        linarith
      have harc : 4 * ε ≤ (stepResidual G ε S f hf).cap u v := by
        have h4 := four_mul_eps_mul_filteredGraph_le_stepResidual (ε := ε) hf hu hv
        rw [filteredGraph_cap_of_not_sat hnot_sat] at h4
        nlinarith
      have hle_sum : (stepResidual G ε S f hf).cap u v ≤ progressMeasure G ε S f hf := by
        unfold progressMeasure
        rw [DirGraph.cutCap_eq_sum]
        have hv' : v ∈ Finset.univ \ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hv⟩
        have hinner : (stepResidual G ε S f hf).cap u v ≤
            ∑ w ∈ Finset.univ \ S, (stepResidual G ε S f hf).cap u w :=
          Finset.single_le_sum (fun w _ ↦ (stepResidual G ε S f hf).cap_nonneg u w) hv'
        have houter : (∑ w ∈ Finset.univ \ S, (stepResidual G ε S f hf).cap u w) ≤
            ∑ a ∈ S, ∑ w ∈ Finset.univ \ S, (stepResidual G ε S f hf).cap a w :=
          Finset.single_le_sum
            (fun a _ ↦ Finset.sum_nonneg fun w _ ↦ (stepResidual G ε S f hf).cap_nonneg a w) hu
        exact hinner.trans houter
      linarith
  -- Step 2: Because `4ε < 1` and `f` is anti-parallel-free, `f v u = 0` for all `(u, v) ∈ ∂⃗ S`.
  have hrev_zero : ∀ u ∈ S, ∀ v ∉ S, f v u = 0 := by
    intro u hu v hv
    rcases hmin u v with h0 | h1
    · have h0' : G.toDirGraph.cap v u = 0 := by
        rw [UndirGraph.toDirGraph_cap, G.cap_symm]
        exact h0
      exact le_antisymm (h0' ▸ hf1.2 v u) (hf1.1 v u)
    · have hpos : 0 < f u v := by
        have h4 : 4 * ε ≤ 1 / 2 := by
          have hL : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
          nlinarith
        have hle := hsat_all u hu v hv
        nlinarith
      rcases hf2 u v with hfz | hrz
      · linarith
      · exact hrz
  -- Step 3: Scale `f' = f + R` by `1 / (1 + L ε)` to obtain a feasible `(s, t)`-flow in `G`.
  have hdenom_pos : 0 < 1 + (L : ℝ) * ε := by positivity
  let c : ℝ := 1 / (1 + (L : ℝ) * ε)
  have hc_pos : 0 < c := one_div_pos.2 hdenom_pos
  let f_scaled : V → V → ℝ := fun u v ↦ c * (f u v + R u v)
  rw [isFairCut_iff_netFlow]
  refine ⟨st.cut_isSTCut,
    by linarith [show (0 : ℝ) ≤ (4 * (L : ℝ) + 8) * ε by positivity],
    f_scaled, ?_, ?_, fun u hu v hv ↦ ?_⟩
  · rw [isFeasibleFlow_iff]
    refine ⟨fun u v ↦ mul_nonneg (le_of_lt hc_pos)
        (add_nonneg (hf1.1 u v) (isNonnegFlow_iff.1 hR'.2.1 u v)), fun u v ↦ ?_⟩
    dsimp only [f_scaled, c]
    have h1 := hf1.2 u v
    have h2 := hR'.2.2 u v
    rw [one_div_mul_eq_div, div_le_iff₀ hdenom_pos]
    linarith
  · rw [isSTFlow_iff]
    refine ⟨c * τ, isSTFlowOfValue_iff.2 (routesDemand_iff.2 fun v ↦ ?_)⟩
    dsimp only [f_scaled]
    rw [netOutflow_smul, hτ v]
    simp only [stDemand_apply]
    split_ifs <;> ring
  · -- Exact fairness inequality:
    -- `1 / (1 + (4L + 8)ε) ≤ (1 - (L + 4)ε) / (1 + Lε) ≤ (f_scaled u v - f_scaled v u) / c(u,v)`.
    have hnet : (1 - ((L : ℝ) + 4) * ε) * G.cap u v ≤
        (f u v + R u v) - (f v u + R v u) := by
      have hfuv := hsat_all u hu v hv
      have hfvu := hrev_zero u hu v hv
      have hRuv : 0 ≤ R u v := isNonnegFlow_iff.1 hR'.2.1 u v
      have hRvu : R v u ≤ (L : ℝ) * ε * G.cap u v := by
        simpa [UndirGraph.toDirGraph_cap, G.cap_symm v u] using hR'.2.2 v u
      linarith
    have hscaled : ((1 - ((L : ℝ) + 4) * ε) / (1 + (L : ℝ) * ε)) * G.cap u v ≤
        f_scaled u v - f_scaled v u := by
      dsimp only [f_scaled, c]
      have h1 : 1 / (1 + (L : ℝ) * ε) * ((1 - ((L : ℝ) + 4) * ε) * G.cap u v) ≤
          1 / (1 + (L : ℝ) * ε) * ((f u v + R u v) - (f v u + R v u)) :=
        mul_le_mul_of_nonneg_left hnet (le_of_lt hc_pos)
      calc
        ((1 - ((L : ℝ) + 4) * ε) / (1 + (L : ℝ) * ε)) * G.cap u v
          = 1 / (1 + (L : ℝ) * ε) * ((1 - ((L : ℝ) + 4) * ε) * G.cap u v) := by ring
        _ ≤ 1 / (1 + (L : ℝ) * ε) * ((f u v + R u v) - (f v u + R v u)) := h1
        _ = 1 / (1 + (L : ℝ) * ε) * (f u v + R u v) -
              1 / (1 + (L : ℝ) * ε) * (f v u + R v u) := by ring
    have hratio : 1 / (1 + (4 * (L : ℝ) + 8) * ε) ≤
        (1 - ((L : ℝ) + 4) * ε) / (1 + (L : ℝ) * ε) := by
      have hden2 : 0 < 1 + (4 * (L : ℝ) + 8) * ε := by positivity
      rw [div_le_div_iff₀ hden2 hdenom_pos]
      have hid : (1 - ((L : ℝ) + 4) * ε) * (1 + (4 * (L : ℝ) + 8) * ε) -
          1 * (1 + (L : ℝ) * ε) =
          (2 * (L : ℝ) + 4) * ε * (1 - 2 * (((L : ℝ) + 4) * ε)) := by ring
      have hnonneg : 0 ≤ (2 * (L : ℝ) + 4) * ε * (1 - 2 * (((L : ℝ) + 4) * ε)) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    exact (mul_le_mul_of_nonneg_right hratio (G.cap_nonneg u v)).trans hscaled

end FairCutAlgo

/-! ### 4. Randomized `PMF` composition and high-probability union bound -/

section RandomizedUnionBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single randomized fair-cut iteration obtained by binding a `PMF`-valued per-iteration
residual flow/cut subroutine `oracle` with `fairCutApplyResult`. -/
public noncomputable def fairCutStepPMF {G : UndirGraph V} {s t : V} (ε : ℝ)
    (oracle : FairCutState G s t → PMF (ResidualFlowCutResult V))
    (st : FairCutState G s t) : PMF (FairCutState G s t) :=
  if 0 < progressMeasure G ε st.cut st.flow st.flow_feasible then
    (oracle st).map (fairCutApplyResult ε st)
  else
    PMF.pure st

/-- `L`-iteration randomized fair-cut distribution obtained by `L`-fold monadic `PMF.bind`. -/
public noncomputable def fairCutRunPMF (G : UndirGraph V) (s t : V) (hst : s ≠ t) (ε : ℝ)
    (oracle : FairCutState G s t → PMF (ResidualFlowCutResult V)) :
    ℕ → PMF (FairCutState G s t)
  | 0 => PMF.pure (fairCutInitState G s t hst)
  | k + 1 => (fairCutRunPMF G s t hst ε oracle k).bind (fairCutStepPMF ε oracle)

/-- Union bound over `L` randomized iterations (via
`Cslib.Probability.PMF.toOuterMeasure_bind_failure_le`): if each per-iteration call fails
`ResidualFlowCutSpec` with probability at most `p`, then after `L` iterations
`FairCutInv G s t ε L` fails with probability at most `L * p`. -/
public theorem fairCutRunPMF_failure_le (G : UndirGraph V) (s t : V) (hst : s ≠ t)
    {ε : ℝ} (hε : 0 < ε) (oracle : FairCutState G s t → PMF (ResidualFlowCutResult V))
    (p : ℝ≥0∞)
    (horacle : ∀ st : FairCutState G s t,
      0 < progressMeasure G ε st.cut st.flow st.flow_feasible →
      (oracle st).toOuterMeasure
        {res | ¬ ResidualFlowCutSpec (filteredGraph G ε st.cut st.flow)
          (stepResidual G ε st.cut st.flow st.flow_feasible)
          s t ((1 / 2) * progressMeasure G ε st.cut st.flow st.flow_feasible) ε res} ≤ p)
    (L : ℕ) :
    (fairCutRunPMF G s t hst ε oracle L).toOuterMeasure {st | ¬ FairCutInv G s t ε L st} ≤
      (L : ℝ≥0∞) * p := by
  induction L with
  | zero =>
    unfold fairCutRunPMF
    rw [PMF.toOuterMeasure_pure_apply]
    have hinit := fairCutInv_init G s t hst ε
    simp [hinit]
  | succ k ih =>
    unfold fairCutRunPMF
    have hstep := Cslib.Probability.PMF.toOuterMeasure_bind_failure_le
      (fairCutRunPMF G s t hst ε oracle k)
      (fairCutStepPMF ε oracle)
      {st | FairCutInv G s t ε k st}
      {st | ¬ FairCutInv G s t ε (k + 1) st}
      p
      (fun st _ hinv ↦ by
        classical
        unfold fairCutStepPMF
        split_ifs with hΦ
        · rw [← PMF.bind_pure_comp, PMF.toOuterMeasure_bind_apply]
          set badSet : Set (ResidualFlowCutResult V) :=
            {res | ¬ ResidualFlowCutSpec (filteredGraph G ε st.cut st.flow)
              (stepResidual G ε st.cut st.flow st.flow_feasible) s t
              ((1 / 2) * progressMeasure G ε st.cut st.flow st.flow_feasible) ε res}
          calc
            ∑' res, oracle st res *
                (PMF.pure (fairCutApplyResult ε st res)).toOuterMeasure
                  {st' | ¬ FairCutInv G s t ε (k + 1) st'}
              ≤ ∑' res, badSet.indicator (oracle st) res := by
                refine tsum_le_tsum (fun res ↦ ?_)
                rw [PMF.toOuterMeasure_pure_apply]
                by_cases hok : ResidualFlowCutSpec (filteredGraph G ε st.cut st.flow)
                    (stepResidual G ε st.cut st.flow st.flow_feasible) s t
                    ((1 / 2) * progressMeasure G ε st.cut st.flow st.flow_feasible) ε res
                · have hnext := fairCutInv_applyResult hε hinv (res := res) (fun _ ↦ hok)
                  simp only [hΦ, ↓reduceIte] at hnext
                  simp [hnext]
                · have hmem : res ∈ badSet := hok
                  rw [Set.indicator_of_mem hmem]
                  by_cases hinv' : FairCutInv G s t ε (k + 1) (fairCutApplyResult ε st res)
                  · simp [hinv']
                  · simp [hinv']
            _ = (oracle st).toOuterMeasure badSet :=
                (PMF.toOuterMeasure_apply (oracle st) badSet).symm
            _ ≤ p := horacle st hΦ
        · rw [PMF.toOuterMeasure_pure_apply]
          have hnext := fairCutInv_applyResult hε hinv (res := .cut {s}) (fun h ↦ absurd h hΦ)
          simp only [hΦ, ↓reduceIte] at hnext
          simp [hnext])
    calc
      ((fairCutRunPMF G s t hst ε oracle k).bind (fairCutStepPMF ε oracle)).toOuterMeasure
          {st | ¬ FairCutInv G s t ε (k + 1) st}
        ≤ (fairCutRunPMF G s t hst ε oracle k).toOuterMeasure
            {st | FairCutInv G s t ε k st}ᶜ + p := hstep
      _ = (fairCutRunPMF G s t hst ε oracle k).toOuterMeasure
            {st | ¬ FairCutInv G s t ε k st} + p := rfl
      _ ≤ (k : ℝ≥0∞) * p + p := add_le_add ih le_rfl
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * p := by push_cast; ring

/-- High-probability correctness of `fairCutRunPMF`: if each call fails with probability at most
`p`, `(L + 4) ε ≤ 1 / 2`, and `(3 / 4)^L c_G(∂⃗ {s}) < 4ε`, then the output fails to be a
`(1 + (4L + 8)ε)`-fair cut with probability at most `L * p`. -/
public theorem fairCutRunPMF_whp (G : UndirGraph V) (s t : V) (hst : s ≠ t)
    {ε : ℝ} (hmin : G.HasMinCapOne) (hε : 0 < ε)
    (oracle : FairCutState G s t → PMF (ResidualFlowCutResult V))
    (p : ℝ≥0∞)
    (horacle : ∀ st : FairCutState G s t,
      0 < progressMeasure G ε st.cut st.flow st.flow_feasible →
      (oracle st).toOuterMeasure
        {res | ¬ ResidualFlowCutSpec (filteredGraph G ε st.cut st.flow)
          (stepResidual G ε st.cut st.flow st.flow_feasible)
          s t ((1 / 2) * progressMeasure G ε st.cut st.flow st.flow_feasible) ε res} ≤ p)
    {L : ℕ} (hsmall : ((L : ℝ) + 4) * ε ≤ 1 / 2)
    (hdecay : (3 / 4 : ℝ) ^ L * G.toDirGraph.cutCap {s} < 4 * ε) :
    (fairCutRunPMF G s t hst ε oracle L).toOuterMeasure
        {st | ¬ IsFairCut G s t (1 + (4 * (L : ℝ) + 8) * ε) st.cut} ≤
      (L : ℝ≥0∞) * p := by
  have hsub : {st : FairCutState G s t |
      ¬ IsFairCut G s t (1 + (4 * (L : ℝ) + 8) * ε) st.cut} ⊆
      {st : FairCutState G s t | ¬ FairCutInv G s t ε L st} := by
    intro st hnot hinv
    exact hnot (fair_cut_output_correct hmin hε hsmall hinv (lt_of_le_of_lt hinv.1 hdecay))
  exact ((fairCutRunPMF G s t hst ε oracle L).toOuterMeasure.mono hsub).trans
    (fairCutRunPMF_failure_le G s t hst hε oracle p horacle L)

end RandomizedUnionBound

/-! ### 5. Theorems 3 and 1 (`thm:main-convenient` and `thm:main`, `main.tex:86-88, 144-146`) -/

section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem three_quarters_pow_three_mul_le (k : ℕ) :
    (3 / 4 : ℝ) ^ (3 * k) ≤ (1 / 2 : ℝ) ^ k := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) k

private theorem linear_le_two_pow_add_six (a : ℕ) : 6 * a + 20 ≤ 2 ^ (a + 6) := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    have hpow : 2 ^ (a + 1 + 6) = 2 * 2 ^ (a + 6) := by
      rw [show a + 1 + 6 = (a + 6) + 1 by omega, pow_succ']
    omega

/-- Polynomial-capacity upper bound on the initial singleton cut capacity:
`c_G(∂⃗ {s}) ≤ n^(d + 1)`. -/
public theorem cutCap_singleton_le_pow {W : V → V → ℕ} (hW : Cslib.WeightedCut.IsMultigraph W)
    {d : ℕ} (hpoly : HasPolyCaps W d) (s : V) :
    (UndirGraph.ofNat W hW).toDirGraph.cutCap {s} ≤ (Fintype.card V : ℝ) ^ (d + 1) := by
  rw [hasPolyCaps_iff] at hpoly
  rw [DirGraph.cutCap_eq_sum, Finset.sum_singleton]
  calc
    ∑ v ∈ Finset.univ \ {s}, (UndirGraph.ofNat W hW).toDirGraph.cap s v
      ≤ ∑ _v ∈ Finset.univ \ {s}, (Fintype.card V : ℝ) ^ d := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        rw [UndirGraph.toDirGraph_cap, UndirGraph.ofNat_cap]
        exact_mod_cast hpoly s v
    _ = ((Finset.univ \ {s} : Finset V).card : ℝ) * (Fintype.card V : ℝ) ^ d := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ d := by
        gcongr
        exact_mod_cast Finset.card_le_univ (Finset.univ \ {s})
    _ = (Fintype.card V : ℝ) ^ (d + 1) := by rw [pow_succ']

/-- Explicit `O(log n)` iteration count `L = 3 * (d + 1 + d') * (Nat.log 2 n + 1)` for
Theorem 3 (`thm:main-convenient`) when capacities are bounded by `n^d` and `ε ≥ 1 / n^{d'}`. -/
public def convenientIterCount (n d d' : ℕ) : ℕ :=
  3 * ((d + 1 + d') * (Nat.log 2 n + 1))

/-- **Theorem 3 (`thm:main-convenient`, `main.tex:144-146`)**: On any undirected graph with
integral capacities bounded by `n^d`, given `s ≠ t` and `ε ≥ 1 / n^{d'}` with
`(L + 4) ε ≤ 1 / 2` where `L = 3 * (d + 1 + d') * (Nat.log 2 n + 1) = O(log n)`, running
`fairCutRun` for `L` iterations returns a `(1 + (4L + 8)ε)`-fair `(s, t)`-cut (i.e. a
`(1 + O(ε log n))`-fair cut). -/
public theorem main_convenient {W : V → V → ℕ} (hW : Cslib.WeightedCut.IsMultigraph W)
    {d d' : ℕ} (hpoly : HasPolyCaps W d) {s t : V} (hst : s ≠ t)
    {ε : ℝ} (hε : 0 < ε)
    (hε_lb : 1 / (Fintype.card V : ℝ) ^ d' ≤ ε)
    (hsmall : ((convenientIterCount (Fintype.card V) d d' : ℝ) + 4) * ε ≤ 1 / 2) :
    IsFairCut (UndirGraph.ofNat W hW) s t
      (1 + (4 * (convenientIterCount (Fintype.card V) d d' : ℝ) + 8) * ε)
      (fairCutRun (UndirGraph.ofNat W hW) s t hst ε hε
        (convenientIterCount (Fintype.card V) d d')).cut := by
  set n := Fintype.card V
  set G := UndirGraph.ofNat W hW
  set k := (d + 1 + d') * (Nat.log 2 n + 1)
  set L := convenientIterCount n d d'
  have hn_ge_two : 2 ≤ n := Fintype.one_lt_card_iff.2 ⟨s, t, hst⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_lt : n < 2 ^ (Nat.log 2 n + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) n
  have hpow_lt_nat : n ^ (d + 1 + d') < 2 ^ k := by
    calc
      n ^ (d + 1 + d') < (2 ^ (Nat.log 2 n + 1)) ^ (d + 1 + d') :=
        Nat.pow_lt_pow_left hlog_lt (by omega)
      _ = 2 ^ ((Nat.log 2 n + 1) * (d + 1 + d')) := (pow_mul 2 _ _).symm
      _ = 2 ^ k := by rw [Nat.mul_comm]
  have hpow_lt : (n : ℝ) ^ (d + 1 + d') < (2 : ℝ) ^ k := by exact_mod_cast hpow_lt_nat
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdecay : (3 / 4 : ℝ) ^ L * G.toDirGraph.cutCap {s} < 4 * ε := by
    have hcap := cutCap_singleton_le_pow hW hpoly s
    have h34 : (3 / 4 : ℝ) ^ L ≤ (1 / 2 : ℝ) ^ k := three_quarters_pow_three_mul_le k
    have h12 : (1 / 2 : ℝ) ^ k * (n : ℝ) ^ (d + 1) < 1 / (n : ℝ) ^ d' := by
      have hnd'_pos : (0 : ℝ) < (n : ℝ) ^ d' := by positivity
      rw [one_div_pow, one_div_mul_eq_div, div_lt_div_iff₀ h2k_pos hnd'_pos]
      simpa [pow_add] using hpow_lt
    calc
      (3 / 4 : ℝ) ^ L * G.toDirGraph.cutCap {s}
        ≤ (1 / 2 : ℝ) ^ k * (n : ℝ) ^ (d + 1) :=
          mul_le_mul h34 hcap (G.toDirGraph.cutCap_nonneg {s}) (by positivity)
      _ < 1 / (n : ℝ) ^ d' := h12
      _ ≤ ε := hε_lb
      _ < 4 * ε := by linarith
  have hinv := fairCutRun_inv G s t hst ε hε L
  exact fair_cut_output_correct (UndirGraph.hasMinCapOne_ofNat W hW) hε hsmall hinv
    (lt_of_le_of_lt hinv.1 hdecay)

/-- Explicit iteration count `L = 6 * Nat.log 2 (⌈n^(d+1) / min ε 1⌉₊ + 1) + 24` for Theorem 1
(`thm:main`). -/
public noncomputable def mainIterCount (n d : ℕ) (ε : ℝ) : ℕ :=
  let δ := min ε 1
  let M := Nat.ceil ((n : ℝ) ^ (d + 1) / δ) + 1
  3 * (2 * (Nat.log 2 M + 1) + 6)

/-- Rescaled inner accuracy parameter `ε₀ = min ε 1 / (4L + 8)` used in the reduction from
Theorem 1 (`thm:main`) to Theorem 3 (`thm:main-convenient`, `main.tex:143`). -/
public noncomputable def mainInnerEps (n d : ℕ) (ε : ℝ) : ℝ :=
  min ε 1 / (4 * (mainIterCount n d ε : ℝ) + 8)

/-- Positivity of `mainInnerEps` for `ε > 0`. -/
public theorem mainInnerEps_pos (n d : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < mainInnerEps n d ε := by
  unfold mainInnerEps
  have hδ : 0 < min ε 1 := lt_min hε zero_lt_one
  positivity

/-- Explicit logarithmic iteration bound for `mainIterCount`: when `ε ≥ 1 / n^{d'}` and `n ≥ 2`,
`mainIterCount n d ε ≤ 6 * (d + 1 + d') * (Nat.log 2 n + 1) + 30`. -/
public theorem mainIterCount_le_log_bound {n d d' : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε_lb : 1 / (n : ℝ) ^ d' ≤ ε) :
    mainIterCount n d ε ≤ 6 * (d + 1 + d') * (Nat.log 2 n + 1) + 30 := by
  unfold mainIterCount
  set δ := min ε 1
  set M := Nat.ceil ((n : ℝ) ^ (d + 1) / δ) + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnd'_ge : (1 : ℝ) ≤ (n : ℝ) ^ d' := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
  have hδ_lb : 1 / (n : ℝ) ^ d' ≤ δ := le_min hε_lb (div_le_one_of_le₀ hnd'_ge (by positivity))
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lb
  have hdiv_le : (n : ℝ) ^ (d + 1) / δ ≤ (n : ℝ) ^ (d + 1 + d') := by
    rw [div_le_iff₀ hδ_pos]
    have h1 : 1 ≤ δ * (n : ℝ) ^ d' := by
      rwa [div_le_iff₀ (by positivity)] at hδ_lb
    calc
      (n : ℝ) ^ (d + 1) = (n : ℝ) ^ (d + 1) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) ^ (d + 1) * (δ * (n : ℝ) ^ d') := by gcongr
      _ = (n : ℝ) ^ (d + 1 + d') * δ := by rw [pow_add]; ring
  have hceil_le : Nat.ceil ((n : ℝ) ^ (d + 1) / δ) ≤ n ^ (d + 1 + d') :=
    Nat.ceil_le.2 (by exact_mod_cast hdiv_le)
  have hlog_lt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hM_lt : M < 2 ^ ((d + 1 + d') * (Nat.log 2 n + 1) + 1) := by
    have hpow : n ^ (d + 1 + d') < 2 ^ ((d + 1 + d') * (Nat.log 2 n + 1)) := by
      calc
        n ^ (d + 1 + d') < (2 ^ (Nat.log 2 n + 1)) ^ (d + 1 + d') :=
          Nat.pow_lt_pow_left hlog_lt (by omega)
        _ = 2 ^ ((Nat.log 2 n + 1) * (d + 1 + d')) := (pow_mul 2 _ _).symm
        _ = 2 ^ ((d + 1 + d') * (Nat.log 2 n + 1)) := by rw [Nat.mul_comm]
    have hpos_pow : 1 ≤ 2 ^ ((d + 1 + d') * (Nat.log 2 n + 1)) :=
      Nat.one_le_pow _ _ (by norm_num)
    have hpow2 : 2 ^ ((d + 1 + d') * (Nat.log 2 n + 1) + 1) =
        2 ^ ((d + 1 + d') * (Nat.log 2 n + 1)) + 2 ^ ((d + 1 + d') * (Nat.log 2 n + 1)) := by
      rw [pow_succ, mul_two]
    omega
  have hlogM : Nat.log 2 M ≤ (d + 1 + d') * (Nat.log 2 n + 1) := by
    have hlt := Nat.log_lt_of_lt_pow (by omega : M ≠ 0) hM_lt
    omega
  change 3 * (2 * (Nat.log 2 M + 1) + 6) ≤ 6 * (d + 1 + d') * (Nat.log 2 n + 1) + 30
  have hmul : 6 * (d + 1 + d') * (Nat.log 2 n + 1) = 6 * ((d + 1 + d') * (Nat.log 2 n + 1)) := by
    ring
  omega

/-- **Theorem 1 (`thm:main`, `main.tex:86-88`)**: For every undirected graph with integral
capacities bounded by `n^d`, every pair of distinct terminals `s ≠ t`, and every `ε > 0`, running
`fairCutRun` with inner accuracy `ε₀ = mainInnerEps n d ε` for `L = mainIterCount n d ε`
iterations (with `L = O(log n)` when `ε ≥ 1 / poly(n)`, `mainIterCount_le_log_bound`) outputs a
`(1 + ε)`-fair `(s, t)`-cut. -/
public theorem main_fair_cut {W : V → V → ℕ} (hW : Cslib.WeightedCut.IsMultigraph W)
    {d : ℕ} (hpoly : HasPolyCaps W d) {s t : V} (hst : s ≠ t) {ε : ℝ} (hε : 0 < ε) :
    IsFairCut (UndirGraph.ofNat W hW) s t (1 + ε)
      (fairCutRun (UndirGraph.ofNat W hW) s t hst
        (mainInnerEps (Fintype.card V) d ε) (mainInnerEps_pos (Fintype.card V) d hε)
        (mainIterCount (Fintype.card V) d ε)).cut := by
  set n := Fintype.card V
  set G := UndirGraph.ofNat W hW
  set δ := min ε 1
  set M := Nat.ceil ((n : ℝ) ^ (d + 1) / δ) + 1
  set a := Nat.log 2 M + 1
  set k := 2 * a + 6
  set L := mainIterCount n d ε
  set ε₀ := mainInnerEps n d ε
  have hδ_pos : 0 < δ := lt_min hε zero_lt_one
  have hδ_le_one : δ ≤ 1 := min_le_right ε 1
  have hδ_le_eps : δ ≤ ε := min_le_left ε 1
  have hε₀_pos : 0 < ε₀ := mainInnerEps_pos n d hε
  have hL_eq : L = 3 * k := rfl
  -- Condition 1: `(L + 4) * ε₀ ≤ 1 / 2`.
  have hsmall : ((L : ℝ) + 4) * ε₀ ≤ 1 / 2 := by
    have hden : (0 : ℝ) < 4 * (L : ℝ) + 8 := by positivity
    change ((L : ℝ) + 4) * (δ / (4 * (L : ℝ) + 8)) ≤ 1 / 2
    rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    nlinarith
  -- Condition 2: `(3 / 4)^L * c_G(∂⃗ {s}) < 4 * ε₀`.
  have hdecay : (3 / 4 : ℝ) ^ L * G.toDirGraph.cutCap {s} < 4 * ε₀ := by
    have hcap := cutCap_singleton_le_pow hW hpoly s
    have h34 : (3 / 4 : ℝ) ^ L ≤ (1 / 2 : ℝ) ^ k := by
      rw [hL_eq]
      exact three_quarters_pow_three_mul_le k
    have hM_gt : (n : ℝ) ^ (d + 1) / δ < (M : ℝ) := by
      have h1 : (n : ℝ) ^ (d + 1) / δ ≤ (Nat.ceil ((n : ℝ) ^ (d + 1) / δ) : ℝ) :=
        Nat.le_ceil _
      push_cast [M]
      linarith
    have hM_lt_pow : M < 2 ^ a := Nat.lt_pow_succ_log_self (by norm_num) M
    have hlin : L + 2 ≤ 2 ^ (a + 6) := by
      have h1 := linear_le_two_pow_add_six a
      have h2 : L + 2 = 6 * a + 20 := by omega
      omega
    have hprod_lt_nat : (L + 2) * M < 2 ^ k := by
      calc
        (L + 2) * M < 2 ^ (a + 6) * 2 ^ a :=
          Nat.mul_lt_mul_of_le_of_lt hlin hM_lt_pow (by positivity)
        _ = 2 ^ k := by rw [← pow_add]; congr 1; omega
    have hprod_lt : ((L : ℝ) + 2) * (M : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast hprod_lt_nat
    have hkey : ((L : ℝ) + 2) * ((n : ℝ) ^ (d + 1) / δ) < (2 : ℝ) ^ k := by
      have hL2_pos : (0 : ℝ) < (L : ℝ) + 2 := by positivity
      exact lt_trans (mul_lt_mul_of_pos_left hM_gt hL2_pos) hprod_lt
    have h12_lt : (1 / 2 : ℝ) ^ k * (n : ℝ) ^ (d + 1) < 4 * ε₀ := by
      have h4e : 4 * ε₀ = δ / ((L : ℝ) + 2) := by
        dsimp only [ε₀, mainInnerEps]
        have hden : (4 * (L : ℝ) + 8) ≠ 0 := by positivity
        have hden' : ((L : ℝ) + 2) ≠ 0 := by positivity
        field_simp
        ring
      rw [h4e, one_div_pow, one_div_mul_eq_div,
        div_lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)
          (by positivity : (0 : ℝ) < (L : ℝ) + 2)]
      have hkey' : ((L : ℝ) + 2) * (n : ℝ) ^ (d + 1) < (2 : ℝ) ^ k * δ := by
        have := mul_lt_mul_of_pos_right hkey hδ_pos
        rwa [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hδ_pos)] at this
      linarith
    calc
      (3 / 4 : ℝ) ^ L * G.toDirGraph.cutCap {s}
        ≤ (1 / 2 : ℝ) ^ k * (n : ℝ) ^ (d + 1) :=
          mul_le_mul h34 hcap (G.toDirGraph.cutCap_nonneg {s}) (by positivity)
      _ < 4 * ε₀ := h12_lt
  have hinv := fairCutRun_inv G s t hst ε₀ hε₀_pos L
  have hfair := fair_cut_output_correct (UndirGraph.hasMinCapOne_ofNat W hW) hε₀_pos hsmall hinv
    (lt_of_le_of_lt hinv.1 hdecay)
  have hα_le : 1 + (4 * (L : ℝ) + 8) * ε₀ ≤ 1 + ε := by
    have hmul : (4 * (L : ℝ) + 8) * ε₀ = δ := by
      dsimp only [ε₀, mainInnerEps]
      exact mul_div_cancel₀ δ (by positivity)
    linarith
  exact hfair.mono hα_le

end MainTheorems

/-! ### 6. Non-degenerate concrete witnesses and sharpness test (`Fin 4` diamond) -/

section ConcreteWitnesses

/-- Concrete 4-vertex integral-capacity diamond graph (`s = 0`, `t = 3`):
capacities `c(0, 1) = 2`, `c(0, 2) = 1`, `c(1, 2) = 1`, `c(1, 3) = 1`, `c(2, 3) = 2`. -/
public def diamondWeight : Fin 4 → Fin 4 → ℕ
  | 0, 1 => 2
  | 1, 0 => 2
  | 0, 2 => 1
  | 2, 0 => 1
  | 1, 2 => 1
  | 2, 1 => 1
  | 1, 3 => 1
  | 3, 1 => 1
  | 2, 3 => 2
  | 3, 2 => 2
  | _, _ => 0

/-- `diamondWeight` is a valid undirected multigraph (`Cslib.WeightedCut.IsMultigraph`). -/
public theorem diamondWeight_isMultigraph : Cslib.WeightedCut.IsMultigraph diamondWeight := by
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · fin_cases u <;> fin_cases v <;> rfl
  · fin_cases u <;> rfl

/-- `diamondWeight` has polynomial capacities with `d = 1` (`W u v ≤ 4^1`). -/
public theorem diamondWeight_hasPolyCaps : HasPolyCaps diamondWeight 1 := by
  rw [hasPolyCaps_iff]
  intro u v
  fin_cases u <;> fin_cases v <;> decide

/-- Concrete feasible simple `(0, 3)`-flow of value `3` saturating `{0}` and `{0, 1}` in the
4-vertex diamond graph. -/
public def diamondMaxFlow : Fin 4 → Fin 4 → ℝ
  | 0, 1 => 2
  | 0, 2 => 1
  | 1, 2 => 1
  | 1, 3 => 1
  | 2, 3 => 2
  | _, _ => 0

/-- Positive witness: `{0}` is a `1`-fair `(0, 3)`-cut in the 4-vertex diamond graph. -/
public theorem diamond_isFairCut_one :
    IsFairCut (UndirGraph.ofNat diamondWeight diamondWeight_isMultigraph) (0 : Fin 4) (3 : Fin 4)
      1 ({0} : Finset (Fin 4)) := by
  rw [isFairCut_iff]
  refine ⟨isSTCut_singleton (by decide), le_rfl, diamondMaxFlow, ?_, ?_, ?_⟩
  · rw [isFeasibleSimpleFlow_iff, isFeasibleFlow_iff, isAntiParallelFree_iff]
    refine ⟨⟨fun u v ↦ ?_, fun u v ↦ ?_⟩, fun u v ↦ ?_⟩
    · fin_cases u <;> fin_cases v <;> simp [diamondMaxFlow]
    · fin_cases u <;> fin_cases v <;> simp [diamondMaxFlow, diamondWeight]
    · fin_cases u <;> fin_cases v <;> simp [diamondMaxFlow]
  · rw [isSTFlow_iff]
    refine ⟨3, isSTFlowOfValue_iff.2 (routesDemand_iff.2 fun v ↦ ?_)⟩
    fin_cases v <;>
      simp [netOutflow_eq, diamondMaxFlow, Fin.sum_univ_four] <;> norm_num
  · intro u hu v hv
    have hu0 : u = 0 := Finset.mem_singleton.1 hu
    subst hu0
    fin_cases v <;> simp [diamondMaxFlow, diamondWeight] at hv ⊢

/-- Negative sharpness witness: the non-minimal cut `{0, 2}` (capacity `5`, versus min-cut `3`) is
NOT `(3 / 2)`-fair, confirming non-degeneracy of `IsFairCut`. -/
public theorem diamond_not_isFairCut_three_halves :
    ¬ IsFairCut (UndirGraph.ofNat diamondWeight diamondWeight_isMultigraph) (0 : Fin 4) (3 : Fin 4)
        (3 / 2) ({0, 2} : Finset (Fin 4)) := by
  intro hfair
  have hle := hfair.cutCap_le_mul_cutCap (T := ({0} : Finset (Fin 4)))
    (isSTCut_singleton (by decide))
  have h1 : (UndirGraph.ofNat diamondWeight diamondWeight_isMultigraph).toDirGraph.cutCap
      ({0, 2} : Finset (Fin 4)) = 5 := by
    rw [UndirGraph.cutCap_ofNat]
    have hnat : Cslib.WeightedCut.cutWeight diamondWeight ({0, 2} : Finset (Fin 4)) = 5 := by
      decide
    exact_mod_cast hnat
  have h2 : (UndirGraph.ofNat diamondWeight diamondWeight_isMultigraph).toDirGraph.cutCap
      ({0} : Finset (Fin 4)) = 3 := by
    rw [UndirGraph.cutCap_ofNat]
    have hnat : Cslib.WeightedCut.cutWeight diamondWeight ({0} : Finset (Fin 4)) = 3 := by
      decide
    exact_mod_cast hnat
  linarith

/-- Joint end-to-end witness instantiating Theorem 1 (`main_fair_cut`) on the 4-vertex diamond
graph with `ε = 1 / 2`. -/
public theorem diamond_main_fair_cut :
    ∃ S : Finset (Fin 4),
      IsFairCut (UndirGraph.ofNat diamondWeight diamondWeight_isMultigraph)
        (0 : Fin 4) (3 : Fin 4) (1 + 1 / 2) S :=
  ⟨_, main_fair_cut diamondWeight_isMultigraph diamondWeight_hasPolyCaps
    (s := (0 : Fin 4)) (t := (3 : Fin 4)) (by decide) (by norm_num)⟩

end ConcreteWitnesses

end Papers.arxiv_2411_19098
