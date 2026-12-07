module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Sun, Yihong Zhang, Haobin Ni,
   "E-Graphs as Circuits, and Optimal Extraction via Treewidth", arXiv:2408.17042,
   https://arxiv.org/abs/2408.17042. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_17042.Circuit
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Setoid.Partition

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# E-Graphs, Extractions, and Equivalence with Monotone Circuits

This module formalizes Definitions 2.4–2.5, Proposition 2.6 (`prop:equiv`), and the
Appendix A proof (`sec:appendix`) of "E-Graphs as Circuits, and Optimal Extraction via
Treewidth" (`arXiv:2408.17042`, `main.tex:181-206`, `main.tex:445-523`).

## Main definitions

* `Papers.arxiv_2408_17042.EGraph`: an e-graph `G = (N, C, E, C_out, c)` whose e-classes
  form a partition of the e-nodes `N` via a surjection `eclass : N → C`.
* `Papers.arxiv_2408_17042.EGraph.IsExtraction`, `IsSatisfyingExtraction`,
  `IsMinimalSatisfyingExtraction`, `IsAcyclicExtraction`, `extractionCost`:
  extraction semantics (Definition 2.5, `main.tex:184-186`).
* `Papers.arxiv_2408_17042.EGraphCircuitVertex`, `EGraph.toCircuit`:
  the translation of an e-graph into a weighted cyclic monotone circuit (`main.tex:447-458`).

## Main results

* `Papers.arxiv_2408_17042.EGraph.minSatisfyingEquiv`: Proposition 2.6 & Appendix A
  (`main.tex:199-203, 446-523`): explicit bijection between minimal satisfying extractions
  of `G` and minimal satisfying evaluations of `G.toCircuit`.
* `Papers.arxiv_2408_17042.EGraph.extractionToEval_acyclic_iff` and
  `Papers.arxiv_2408_17042.EGraph.extractionToEval_cost`: the bijection preserves both
  acyclicity and cost.
* `Papers.arxiv_2408_17042.EGraph.exists_optimalAcyclicExtraction_iff_circuit`:
  for finite e-graphs with nonnegative costs, optimal acyclic extraction reduces to optimal
  acyclic monotone circuit satisfiability.
-/

public section

namespace Papers.arxiv_2408_17042

/-- An e-graph `G = (N, C, E, C_out, c)` (Definition 2.4, `main.tex:181-183`).
The e-classes `C` partition the set of e-nodes `N` into nonempty disjoint fibers of the
surjective map `eclass : N → C`. -/
@[ext]
structure EGraph (N C : Type*) where
  /-- The e-class containing each e-node. -/
  eclass : N → C
  /-- Every e-class is nonempty, ensuring the fibers form a genuine partition of `N`. -/
  eclass_surjective : Function.Surjective eclass
  /-- Directed dependency relation `E ⊆ N × C` from e-nodes to their argument e-classes. -/
  edges : Set (N × C)
  /-- Output e-classes `C_out ⊆ C`. -/
  outClasses : Set C
  /-- Cost function `c : N → ℝ` on e-nodes. -/
  cost : N → ℝ

namespace EGraph

variable {N C : Type*}

/-- Predicate form of the dependency edge relation `(u, c) ∈ G.edges`. -/
def edge (G : EGraph N C) (u : N) (c : C) : Prop :=
  (u, c) ∈ G.edges

theorem edge_iff (G : EGraph N C) {u : N} {c : C} :
    G.edge u c ↔ (u, c) ∈ G.edges :=
  by rfl

/-- The fiber of e-nodes belonging to e-class `c`. -/
def classSet (G : EGraph N C) (c : C) : Set N :=
  {u : N | G.eclass u = c}

/-- The e-class fibers `{ {u | G.eclass u = c} | c : C }` form a `Setoid.IsPartition` of `N`. -/
theorem isPartition_classSet (G : EGraph N C) :
    Setoid.IsPartition (Set.range G.classSet) := by
  refine ⟨?_, fun u ↦ ⟨G.classSet (G.eclass u), ⟨⟨G.eclass u, rfl⟩, rfl⟩, ?_⟩⟩
  · rintro ⟨c, hc⟩
    obtain ⟨u, hu⟩ := G.eclass_surjective c
    have hmem : u ∈ G.classSet c := hu
    rw [hc] at hmem
    exact hmem
  · rintro S ⟨⟨c, rfl⟩, hu⟩
    exact congrArg G.classSet hu.symm

/-- The cost `c(M) = ∑ u ∈ M, c(u)` of a finite set of e-nodes `M`. -/
def nodeSetCost (G : EGraph N C) (M : Finset N) : ℝ :=
  ∑ u ∈ M, G.cost u

/-- Domain `dom(φ) ⊆ C` of a partial choice function `φ : C → Option N`. -/
def extractionDom (φ : C → Option N) : Set C :=
  {c : C | (φ c).isSome}

theorem mem_extractionDom_iff {φ : C → Option N} {c : C} :
    c ∈ extractionDom φ ↔ ∃ u : N, φ c = some u := by
  simp only [extractionDom, Set.mem_ofPred_eq, Option.isSome_iff_exists]

/-- Restriction `φ|_A` of a partial choice function to a subset `A ⊆ C`
(Definition 2.5, `main.tex:185`). -/
noncomputable def extractionRestrict (φ : C → Option N) (A : Set C) : C → Option N := by
  classical
  exact fun c ↦ if c ∈ A then φ c else none

theorem extractionRestrict_of_mem {φ : C → Option N} {A : Set C} {c : C} (hc : c ∈ A) :
    extractionRestrict φ A c = φ c := by
  classical
  simp [extractionRestrict, hc]

theorem extractionRestrict_of_notMem {φ : C → Option N} {A : Set C} {c : C} (hc : c ∉ A) :
    extractionRestrict φ A c = none := by
  classical
  simp [extractionRestrict, hc]

theorem extractionRestrict_eq_some_iff {φ : C → Option N} {A : Set C} {c : C} {u : N} :
    extractionRestrict φ A c = some u ↔ c ∈ A ∧ φ c = some u := by
  classical
  by_cases hc : c ∈ A <;> simp [extractionRestrict, hc]

theorem extractionDom_restrict (φ : C → Option N) (A : Set C) :
    extractionDom (extractionRestrict φ A) = A ∩ extractionDom φ := by
  ext c
  simp only [mem_extractionDom_iff, extractionRestrict_eq_some_iff, Set.mem_inter_iff]
  exact ⟨fun ⟨u, hc, hu⟩ ↦ ⟨hc, u, hu⟩, fun ⟨hc, u, hu⟩ ↦ ⟨u, hc, hu⟩⟩

theorem extractionRestrict_restrict (φ : C → Option N) (A B : Set C) :
    extractionRestrict (extractionRestrict φ A) B = extractionRestrict φ (B ∩ A) := by
  classical
  funext c
  by_cases hB : c ∈ B <;> by_cases hA : c ∈ A <;> simp [extractionRestrict, hB, hA]

/-- An extraction of `G` is a partial choice function `φ : C → Option N` selecting an e-node
from each e-class in `dom(φ)` such that all dependency classes of selected e-nodes also lie
in `dom(φ)` (Definition 2.5, `main.tex:184-185`). -/
def IsExtraction (G : EGraph N C) (φ : C → Option N) : Prop :=
  (∀ c u, φ c = some u → G.eclass u = c) ∧
    ∀ c u c', φ c = some u → G.edge u c' → c' ∈ extractionDom φ

theorem isExtraction_iff (G : EGraph N C) (φ : C → Option N) :
    G.IsExtraction φ ↔
      (∀ c u, φ c = some u → G.eclass u = c) ∧
        ∀ c u c', φ c = some u → G.edge u c' → c' ∈ extractionDom φ :=
  by rfl

/-- An extraction `φ` is satisfying if every output class lies in `dom(φ)`
(Definition 2.5, `main.tex:185`). -/
def IsSatisfyingExtraction (G : EGraph N C) (φ : C → Option N) : Prop :=
  G.IsExtraction φ ∧ ∀ c ∈ G.outClasses, c ∈ extractionDom φ

theorem isSatisfyingExtraction_iff (G : EGraph N C) (φ : C → Option N) :
    G.IsSatisfyingExtraction φ ↔
      G.IsExtraction φ ∧ ∀ c ∈ G.outClasses, c ∈ extractionDom φ :=
  by rfl

/-- `φ` is a minimal satisfying extraction if no proper subset `A ⊂ dom(φ)` gives a
satisfying extraction `φ|_A` (Definition 2.5, `main.tex:185`). -/
def IsMinimalSatisfyingExtraction (G : EGraph N C) (φ : C → Option N) : Prop :=
  G.IsSatisfyingExtraction φ ∧
    ∀ A : Set C, A ⊂ extractionDom φ → ¬ G.IsSatisfyingExtraction (extractionRestrict φ A)

theorem isMinimalSatisfyingExtraction_iff (G : EGraph N C) (φ : C → Option N) :
    G.IsMinimalSatisfyingExtraction φ ↔
      G.IsSatisfyingExtraction φ ∧
        ∀ A : Set C, A ⊂ extractionDom φ → ¬ G.IsSatisfyingExtraction (extractionRestrict φ A) :=
  by rfl

/-- One-step selected dependency relation `(φ(c₁), c₂) ∈ E` between e-classes. -/
def selectedEdge (G : EGraph N C) (φ : C → Option N) (c₁ c₂ : C) : Prop :=
  ∃ u : N, φ c₁ = some u ∧ G.edge u c₂

theorem selectedEdge_iff (G : EGraph N C) (φ : C → Option N) {c₁ c₂ : C} :
    G.selectedEdge φ c₁ c₂ ↔ ∃ u : N, φ c₁ = some u ∧ G.edge u c₂ :=
  by rfl

/-- A finite list `C₁, …, C_k` of e-classes is a selected path in `φ` if `(φ(C_i), C_{i+1}) ∈ E`
for all `1 ≤ i < k` (Definition 2.5, `main.tex:185-186`). -/
def IsSelectedPath (G : EGraph N C) (φ : C → Option N) : List C → Prop
  | [] => True
  | [_] => True
  | c₁ :: c₂ :: rest => G.selectedEdge φ c₁ c₂ ∧ G.IsSelectedPath φ (c₂ :: rest)

/-- An extraction `φ` is acyclic if there is no nonempty selected path from an e-class to itself
(Definition 2.5, `main.tex:186`). -/
def IsAcyclicExtraction (G : EGraph N C) (φ : C → Option N) : Prop :=
  Relation.Acyclic (G.selectedEdge φ)

theorem isAcyclicExtraction_iff (G : EGraph N C) (φ : C → Option N) :
    G.IsAcyclicExtraction φ ↔ ∀ c : C, ¬ Relation.TransGen (G.selectedEdge φ) c c :=
  ⟨fun h c ↦ h.irrefl c, fun h ↦ ⟨h⟩⟩

private theorem transGen_of_isSelectedPath {G : EGraph N C} {φ : C → Option N}
    {c₁ c₂ : C} {rest : List C} (hpath : G.IsSelectedPath φ (c₁ :: c₂ :: rest)) :
    Relation.TransGen (G.selectedEdge φ) c₁ ((c₂ :: rest).getLast (List.cons_ne_nil _ _)) := by
  induction rest generalizing c₁ c₂ with
  | nil =>
    exact Relation.TransGen.single hpath.1
  | cons c₃ tl ih =>
    exact Relation.TransGen.head hpath.1 (ih hpath.2)

private theorem exists_isSelectedPath_of_transGen {G : EGraph N C} {φ : C → Option N}
    {a b : C} (h : Relation.TransGen (G.selectedEdge φ) a b) :
    ∃ (l : List C) (hl : l ≠ []),
      2 ≤ l.length ∧ l.head hl = a ∧ l.getLast hl = b ∧ G.IsSelectedPath φ l := by
  induction h with
  | @single b' hab =>
    exact ⟨[a, b'], by simp, by simp, rfl, rfl, ⟨hab, trivial⟩⟩
  | @tail b' c _ hbc ih =>
    obtain ⟨l, hl, hlen, hhead, hlast, hpath⟩ := ih
    refine ⟨l ++ [c], by simp, by simp; omega, ?_, by simp, ?_⟩
    · rw [List.head_append_of_ne_nil hl, hhead]
    · clear hlen hhead
      induction l with
      | nil => exact absurd rfl hl
      | cons x xs ihxs =>
        cases xs with
        | nil =>
          simp only [List.getLast_singleton] at hlast
          subst hlast
          exact ⟨hbc, trivial⟩
        | cons y ys =>
          refine ⟨hpath.1, ihxs (List.cons_ne_nil _ _) ?_ hpath.2⟩
          simpa using hlast

/-- Acyclicity via `Relation.Acyclic` agrees verbatim with having no nontrivial selected path
from an e-class back to itself (Definition 2.5, `main.tex:185-186`). -/
theorem isAcyclicExtraction_iff_no_selected_cycle (G : EGraph N C) (φ : C → Option N) :
    G.IsAcyclicExtraction φ ↔
      ∀ (l : List C) (hl : l ≠ []), 2 ≤ l.length → G.IsSelectedPath φ l →
        l.head hl ≠ l.getLast hl := by
  rw [isAcyclicExtraction_iff]
  constructor
  · intro hacyc l hl hlen hpath heq
    cases l with
    | nil => exact absurd rfl hl
    | cons c₁ tl =>
      cases tl with
      | nil => simp at hlen
      | cons c₂ rest =>
        have ht := transGen_of_isSelectedPath hpath
        have hlast : (c₂ :: rest).getLast (List.cons_ne_nil _ _) = c₁ := by
          simpa using heq.symm
        rw [hlast] at ht
        exact hacyc c₁ ht
  · intro hno c hcc
    obtain ⟨l, hl, hlen, hhead, hlast, hpath⟩ := exists_isSelectedPath_of_transGen hcc
    exact hno l hl hlen hpath (hhead.trans hlast.symm)

theorem IsAcyclicExtraction.mono {G : EGraph N C} {φ ψ : C → Option N}
    (hψ : G.IsAcyclicExtraction ψ)
    (hle : ∀ c u, φ c = some u → ψ c = some u) :
    G.IsAcyclicExtraction φ := by
  rw [isAcyclicExtraction_iff] at hψ ⊢
  intro c hc
  exact hψ c (Relation.TransGen.mono
    (fun _ _ ⟨u, hu, hedge⟩ ↦ ⟨u, hle _ _ hu, hedge⟩) c c hc)

/-- Total cost of an extraction `φ`: sum of `G.cost u` over all selected e-nodes `u`. -/
noncomputable def extractionCost [Fintype N] (G : EGraph N C) (φ : C → Option N) : ℝ := by
  classical
  exact ∑ u : N, if φ (G.eclass u) = some u then G.cost u else 0

theorem extractionCost_eq_sum [Fintype N] (G : EGraph N C) (φ : C → Option N)
    [DecidablePred fun u : N ↦ φ (G.eclass u) = some u] :
    G.extractionCost φ = ∑ u : N, if φ (G.eclass u) = some u then G.cost u else 0 := by
  classical
  unfold extractionCost
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : φ (G.eclass u) = some u <;> simp [h]

theorem extractionCost_eq_sum_dom [Fintype N] [Fintype C] (G : EGraph N C) {φ : C → Option N}
    (hφ : G.IsExtraction φ) :
    G.extractionCost φ =
      ∑ c : C, match φ c with | some u => G.cost u | none => 0 := by
  classical
  unfold extractionCost
  have hpart :
      (∑ u : N, if φ (G.eclass u) = some u then G.cost u else 0) =
        ∑ c : C, ∑ u ∈ Finset.univ.filter (fun u : N ↦ G.eclass u = c),
          if φ (G.eclass u) = some u then G.cost u else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := G.eclass) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  rw [hpart]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  cases hfc : φ c with
  | none =>
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have huc : G.eclass u = c := (Finset.mem_filter.mp hu).2
    simp [huc, hfc]
  | some u₀ =>
    have hu₀ : G.eclass u₀ = c := hφ.1 c u₀ hfc
    rw [Finset.sum_eq_single u₀]
    · simp [hu₀, hfc]
    · intro u hu hne
      have huc : G.eclass u = c := (Finset.mem_filter.mp hu).2
      simp [huc, hfc, Ne.symm hne]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀⟩) hnot

theorem extractionCost_le_of_restrict [Fintype N] (G : EGraph N C) {φ : C → Option N}
    (hcost : ∀ u, 0 ≤ G.cost u) (A : Set C) :
    G.extractionCost (extractionRestrict φ A) ≤ G.extractionCost φ := by
  classical
  unfold extractionCost
  refine Finset.sum_le_sum fun u _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (extractionRestrict_eq_some_iff.mp h1).2 h2
  · exact hcost u
  · exact le_rfl

/-- An extraction `φ` is an optimal acyclic satisfying extraction of `G`. -/
def IsOptimalAcyclicExtraction [Fintype N] (G : EGraph N C) (φ : C → Option N) : Prop :=
  G.IsSatisfyingExtraction φ ∧ G.IsAcyclicExtraction φ ∧
    ∀ ψ : C → Option N, G.IsSatisfyingExtraction ψ → G.IsAcyclicExtraction ψ →
      G.extractionCost φ ≤ G.extractionCost ψ

theorem isOptimalAcyclicExtraction_iff [Fintype N] (G : EGraph N C) (φ : C → Option N) :
    G.IsOptimalAcyclicExtraction φ ↔
      G.IsSatisfyingExtraction φ ∧ G.IsAcyclicExtraction φ ∧
        ∀ ψ : C → Option N, G.IsSatisfyingExtraction ψ → G.IsAcyclicExtraction ψ →
          G.extractionCost φ ≤ G.extractionCost ψ :=
  by rfl

/-- Every satisfying extraction of a finite-class e-graph dominates a minimal satisfying
extraction. -/
theorem exists_minimalSatisfyingExtraction_le [Finite C] {G : EGraph N C} {φ : C → Option N}
    (hφ : G.IsSatisfyingExtraction φ) :
    ∃ A : Set C, A ⊆ extractionDom φ ∧
      G.IsMinimalSatisfyingExtraction (extractionRestrict φ A) := by
  classical
  have _ : Fintype C := Fintype.ofFinite C
  let P : ℕ → Prop := fun n ↦
    ∃ A : Finset C, (A : Set C) ⊆ extractionDom φ ∧ A.card = n ∧
      G.IsSatisfyingExtraction (extractionRestrict φ (A : Set C))
  have hP : ∃ n, P n := by
    refine ⟨(Finset.univ.filter fun c ↦ c ∈ extractionDom φ).card,
      Finset.univ.filter fun c ↦ c ∈ extractionDom φ, ?_, rfl, ?_⟩
    · intro c hc
      exact (Finset.mem_filter.mp hc).2
    · have heq :
          extractionRestrict φ ((Finset.univ.filter fun c ↦ c ∈ extractionDom φ : Finset C) :
            Set C) = φ := by
        funext c
        by_cases hc : c ∈ extractionDom φ
        · exact extractionRestrict_of_mem (by simp [hc])
        · rw [extractionRestrict_of_notMem (by simp [hc])]
          cases hfc : φ c with
          | none => rfl
          | some u => exact absurd (mem_extractionDom_iff.mpr ⟨u, hfc⟩) hc
      rwa [heq]
  obtain ⟨A, hAsub, hAcard, hAsat⟩ := Nat.find_spec hP
  refine ⟨(A : Set C), hAsub, hAsat, fun B hB hBsat ↦ ?_⟩
  have hBsubA : B ⊆ (A : Set C) := by
    intro c hc
    have := hB.subset hc
    rw [extractionDom_restrict] at this
    exact this.1
  have hBfin : B.Finite := A.finite_toSet.subset hBsubA
  let Bf : Finset C := hBfin.toFinset
  have hBf_coe : (Bf : Set C) = B := hBfin.coe_toFinset
  have hBf_ssub : Bf ⊂ A := by
    rw [← Finset.coe_ssubset, hBf_coe]
    refine ⟨hBsubA, fun hAB ↦ hB.2 ?_⟩
    intro c hc
    rw [extractionDom_restrict] at hc
    exact hAB hc.1
  have hlt : Bf.card < Nat.find hP := hAcard ▸ Finset.card_lt_card hBf_ssub
  refine Nat.find_min hP hlt ⟨Bf, ?_, rfl, ?_⟩
  · rw [hBf_coe]
    exact hBsubA.trans hAsub
  · rw [extractionRestrict_restrict, Set.inter_eq_left.mpr hBsubA] at hBsat
    rwa [hBf_coe]

end EGraph

/-! ### Translation from E-Graphs to Weighted Cyclic Monotone Circuits -/

/-- Vertex set `V = {x_u : u ∈ N} ∪ {∧_u : u ∈ N} ∪ {∨_C : C ∈ C}` of the monotone circuit
associated with an e-graph (Proposition 2.6 / Appendix A, `main.tex:449`). -/
inductive EGraphCircuitVertex (N C : Type*) : Type _
  | input (u : N) : EGraphCircuitVertex N C
  | andGate (u : N) : EGraphCircuitVertex N C
  | orGate (c : C) : EGraphCircuitVertex N C
  deriving DecidableEq, Repr

/-- Equivalence between `EGraphCircuitVertex N C` and `(N ⊕ N) ⊕ C`. -/
def egraphCircuitVertexEquiv (N C : Type*) : EGraphCircuitVertex N C ≃ (N ⊕ N) ⊕ C where
  toFun
    | .input u => .inl (.inl u)
    | .andGate u => .inl (.inr u)
    | .orGate c => .inr c
  invFun
    | .inl (.inl u) => .input u
    | .inl (.inr u) => .andGate u
    | .inr c => .orGate c
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with (u | u) | c <;> rfl

instance instFintypeEGraphCircuitVertex {N C : Type*} [Fintype N] [Fintype C] :
    Fintype (EGraphCircuitVertex N C) :=
  Fintype.ofEquiv ((N ⊕ N) ⊕ C) (egraphCircuitVertexEquiv N C).symm

namespace EGraph

variable {N C : Type*}

/-- Edge relation `(⋆)` of the circuit constructed from an e-graph `G` (`main.tex:452`):
`{(∧_u, ∨_C) : u ∈ C} ∪ {(∨_C, ∧_u) : (u, C) ∈ E} ∪ {(x_u, ∧_u) : u ∈ N}`. -/
def toCircuitAdj (G : EGraph N C) :
    EGraphCircuitVertex N C → EGraphCircuitVertex N C → Prop
  | .andGate u, .orGate c => G.eclass u = c
  | .orGate c, .andGate u => G.edge u c
  | .input u, .andGate u' => u = u'
  | _, _ => False

/-- Convert an e-graph `G` into a weighted cyclic monotone circuit `G.toCircuit`
(Proposition 2.6 & Appendix A, `main.tex:199-203, 447-458`). -/
def toCircuit (G : EGraph N C) : WeightedCircuit (EGraphCircuitVertex N C) where
  graph := ⟨G.toCircuitAdj⟩
  outputs := {v | ∃ c ∈ G.outClasses, v = .orGate c}
  gate
    | .orGate _ => .or
    | .andGate _ => .and
    | .input _ => .and
  cost
    | .input u => G.cost u
    | .andGate _ => 0
    | .orGate _ => 0

theorem toCircuit_cost_input (G : EGraph N C) (u : N) :
    G.toCircuit.cost (.input u) = G.cost u := by
  cases G; rfl

theorem toCircuit_gate_orGate (G : EGraph N C) (c : C) :
    G.toCircuit.gate (.orGate c) = .or := by
  cases G; rfl

theorem toCircuit_gate_andGate (G : EGraph N C) (u : N) :
    G.toCircuit.gate (.andGate u) = .and := by
  cases G; rfl

theorem toCircuit_adj_orGate_iff (G : EGraph N C) (w : EGraphCircuitVertex N C) (c : C) :
    G.toCircuit.graph.Adj w (.orGate c) ↔ ∃ u : N, w = .andGate u ∧ G.eclass u = c := by
  unfold toCircuit toCircuitAdj
  cases w with
  | input _ => exact ⟨False.elim, fun ⟨_, h, _⟩ ↦ nomatch h⟩
  | orGate _ => exact ⟨False.elim, fun ⟨_, h, _⟩ ↦ nomatch h⟩
  | andGate u => exact ⟨fun h ↦ ⟨u, rfl, h⟩, fun ⟨_, h, he⟩ ↦ by cases h; exact he⟩

theorem toCircuit_adj_or_and_iff (G : EGraph N C) (c : C) (u : N) :
    G.toCircuit.graph.Adj (.orGate c) (.andGate u) ↔ G.edge u c := by
  cases G; rfl

theorem toCircuit_adj_input_and (G : EGraph N C) (u : N) :
    G.toCircuit.graph.Adj (.input u) (.andGate u) := by
  cases G; rfl

theorem toCircuit_mem_outputs_orGate (G : EGraph N C) {c : C} (hc : c ∈ G.outClasses) :
    .orGate c ∈ G.toCircuit.outputs := by
  unfold toCircuit
  exact ⟨c, hc, rfl⟩

theorem toCircuit_isInput_iff (G : EGraph N C) (v : EGraphCircuitVertex N C) :
    G.toCircuit.IsInput v ↔ ∃ u : N, v = .input u := by
  rw [WeightedCircuit.isInput_iff]
  cases v with
  | input u =>
    refine ⟨fun _ ↦ ⟨u, rfl⟩, fun _ w hw ↦ ?_⟩
    cases w <;> exact hw
  | andGate u =>
    refine ⟨fun hin ↦ False.elim (hin (.input u) rfl), fun ⟨_, h⟩ ↦ nomatch h⟩
  | orGate c =>
    refine ⟨fun hin ↦ ?_, fun ⟨_, h⟩ ↦ nomatch h⟩
    obtain ⟨u, hu⟩ := G.eclass_surjective c
    exact False.elim (hin (.andGate u) hu)

theorem toCircuit_not_isInput_andGate (G : EGraph N C) (u : N) :
    ¬ G.toCircuit.IsInput (.andGate u) := by
  rw [G.toCircuit_isInput_iff]
  rintro ⟨_, h⟩
  cases h

theorem toCircuit_not_isInput_orGate (G : EGraph N C) (c : C) :
    ¬ G.toCircuit.IsInput (.orGate c) := by
  rw [G.toCircuit_isInput_iff]
  rintro ⟨_, h⟩
  cases h

/-- Forward map `(†)` from extractions of `G` to evaluations of `G.toCircuit`
(`main.tex:462`): `α(x_u) = α(∧_u) = 1(φ(eclass u) = some u)` and
`α(∨_C) = 1(C ∈ dom(φ))`. -/
noncomputable def extractionToEval (G : EGraph N C) (φ : C → Option N) :
    EGraphCircuitVertex N C → Bool := by
  classical
  exact fun v ↦
    match v with
    | .input u => decide (φ (G.eclass u) = some u)
    | .andGate u => decide (φ (G.eclass u) = some u)
    | .orGate c => (φ c).isSome

theorem extractionToEval_input (G : EGraph N C) (φ : C → Option N) (u : N) :
    G.extractionToEval φ (.input u) = true ↔ φ (G.eclass u) = some u := by
  classical
  cases G
  simp [extractionToEval]

theorem extractionToEval_andGate (G : EGraph N C) (φ : C → Option N) (u : N) :
    G.extractionToEval φ (.andGate u) = true ↔ φ (G.eclass u) = some u := by
  classical
  cases G
  simp [extractionToEval]

theorem extractionToEval_orGate (G : EGraph N C) (φ : C → Option N) (c : C) :
    G.extractionToEval φ (.orGate c) = true ↔ c ∈ extractionDom φ := by
  classical
  cases G
  simp [extractionToEval, extractionDom]

/-- Inverse map from circuit evaluations of `G.toCircuit` to partial choice functions on `G`
(`main.tex:493`): `φ(c) = some u` for the unique `u ∈ c` with `α(∧_u) = true` (if any). -/
noncomputable def evalToExtraction (G : EGraph N C) (α : EGraphCircuitVertex N C → Bool) :
    C → Option N := by
  classical
  exact fun c ↦
    if h : ∃ u : N, G.eclass u = c ∧ α (.andGate u) = true then some h.choose else none

theorem evalToExtraction_mem_of_eq_some (G : EGraph N C)
    (α : EGraphCircuitVertex N C → Bool) {c : C} {u : N}
    (hcu : G.evalToExtraction α c = some u) :
    G.eclass u = c ∧ α (.andGate u) = true := by
  classical
  cases G
  unfold evalToExtraction at hcu
  split_ifs at hcu with h
  cases hcu
  exact h.choose_spec

theorem evalToExtraction_isSome_iff (G : EGraph N C)
    (α : EGraphCircuitVertex N C → Bool) (c : C) :
    (G.evalToExtraction α c).isSome ↔ ∃ u : N, G.eclass u = c ∧ α (.andGate u) = true := by
  classical
  cases G
  unfold evalToExtraction
  split_ifs with h <;> simp [h]

/-- For a valid extraction `φ`, `extractionToEval G φ` is a valid evaluation of `G.toCircuit`. -/
theorem extractionToEval_valid {G : EGraph N C} {φ : C → Option N} (hφ : G.IsExtraction φ) :
    G.toCircuit.IsValidEval (G.extractionToEval φ) := by
  rw [WeightedCircuit.isValidEval_iff]
  intro v
  rw [WeightedCircuit.isValidAt_iff]
  intro hv
  cases v with
  | input u =>
    exact absurd ((G.toCircuit_isInput_iff _).mpr ⟨u, rfl⟩) hv
  | andGate u =>
    change G.extractionToEval φ (.andGate u) = true ↔
      ∀ w, G.toCircuitAdj w (.andGate u) → G.extractionToEval φ w = true
    rw [G.extractionToEval_andGate]
    constructor
    · intro hfu w hw
      cases w with
      | input u' =>
        have : u' = u := hw
        subst this
        exact (G.extractionToEval_input φ u').mpr hfu
      | andGate _ => exact False.elim hw
      | orGate c =>
        exact (G.extractionToEval_orGate φ c).mpr (hφ.2 (G.eclass u) u c hfu hw)
    · intro hall
      exact (G.extractionToEval_input φ u).mp (hall (.input u) rfl)
  | orGate c =>
    change G.extractionToEval φ (.orGate c) = true ↔
      ∃ w, G.toCircuitAdj w (.orGate c) ∧ G.extractionToEval φ w = true
    rw [G.extractionToEval_orGate, mem_extractionDom_iff]
    constructor
    · rintro ⟨u, hu⟩
      have huc : G.eclass u = c := hφ.1 c u hu
      refine ⟨.andGate u, huc, (G.extractionToEval_andGate φ u).mpr ?_⟩
      rwa [huc]
    · rintro ⟨w, hw, hwt⟩
      cases w with
      | input _ => exact False.elim hw
      | orGate _ => exact False.elim hw
      | andGate u =>
        have huc : G.eclass u = c := hw
        have hfu := (G.extractionToEval_andGate φ u).mp hwt
        rw [huc] at hfu
        exact ⟨u, hfu⟩

/-- Forward direction of Proposition 2.6: minimal satisfying extractions map to minimal
satisfying evaluations (`main.tex:468-490`). -/
theorem extractionToEval_minimalSatisfying {G : EGraph N C} {φ : C → Option N}
    (hφ : G.IsMinimalSatisfyingExtraction φ) :
    G.toCircuit.IsMinimalSatisfyingEval (G.extractionToEval φ) := by
  have hval : G.toCircuit.IsValidEval (G.extractionToEval φ) :=
    G.extractionToEval_valid hφ.1.1
  have hsat : G.toCircuit.Satisfies (G.extractionToEval φ) := by
    rw [WeightedCircuit.satisfies_iff]
    rintro v ⟨c, hc, rfl⟩
    exact (G.extractionToEval_orGate φ c).mpr (hφ.1.2 c hc)
  rw [WeightedCircuit.isMinimalSatisfyingEval_iff]
  refine ⟨(WeightedCircuit.isSatisfyingEval_iff _ _).mpr ⟨hval, hsat⟩, fun A hA hAsat ↦ ?_⟩
  let 𝒜 : Set C :=
    {c : C | WeightedCircuit.evalRestrict (G.extractionToEval φ) A (.orGate c) = true}
  have h𝒜sub : 𝒜 ⊆ extractionDom φ := by
    intro c hc
    have h1 := (WeightedCircuit.evalRestrict_eq_true_iff.mp hc).2
    exact (G.extractionToEval_orGate φ c).mp h1
  have h𝒜ssub : 𝒜 ⊂ extractionDom φ := by
    refine ⟨h𝒜sub, fun hdom ↦ ?_⟩
    obtain ⟨v, hvtrue, hvnotA⟩ := Set.exists_of_ssubset hA
    rw [WeightedCircuit.mem_trueSet_iff] at hvtrue
    have hor_in_A : ∀ c : C, c ∈ extractionDom φ →
        WeightedCircuit.evalRestrict (G.extractionToEval φ) A (.orGate c) = true :=
      fun c hc ↦ hdom hc
    cases v with
    | orGate c =>
      have hc : c ∈ extractionDom φ := (G.extractionToEval_orGate φ c).mp hvtrue
      have h1 := hor_in_A c hc
      exact hvnotA (WeightedCircuit.evalRestrict_eq_true_iff.mp h1).1
    | andGate u =>
      have hfu : φ (G.eclass u) = some u := (G.extractionToEval_andGate φ u).mp hvtrue
      have hc : G.eclass u ∈ extractionDom φ := mem_extractionDom_iff.mpr ⟨u, hfu⟩
      have hor1 := hor_in_A (G.eclass u) hc
      have hor_valid := hAsat.valid.or_iff (G.toCircuit_not_isInput_orGate (G.eclass u)) rfl
      obtain ⟨w, hw, hwt⟩ := hor_valid.mp hor1
      cases w with
      | input _ => exact False.elim hw
      | orGate _ => exact False.elim hw
      | andGate u' =>
        have hu'c : G.eclass u' = G.eclass u := hw
        have ⟨hu'A, hu't⟩ := WeightedCircuit.evalRestrict_eq_true_iff.mp hwt
        have hfu' : φ (G.eclass u') = some u' := (G.extractionToEval_andGate φ u').mp hu't
        rw [hu'c, hfu] at hfu'
        have heq : u = u' := Option.some.inj hfu'
        exact hvnotA (heq ▸ hu'A)
    | input u =>
      have hfu : φ (G.eclass u) = some u := (G.extractionToEval_input φ u).mp hvtrue
      have hc : G.eclass u ∈ extractionDom φ := mem_extractionDom_iff.mpr ⟨u, hfu⟩
      have hor1 := hor_in_A (G.eclass u) hc
      have hor_valid := hAsat.valid.or_iff (G.toCircuit_not_isInput_orGate (G.eclass u)) rfl
      obtain ⟨w, hw, hwt⟩ := hor_valid.mp hor1
      cases w with
      | input _ => exact False.elim hw
      | orGate _ => exact False.elim hw
      | andGate u' =>
        have hu'c : G.eclass u' = G.eclass u := hw
        have ⟨_, hu't⟩ := WeightedCircuit.evalRestrict_eq_true_iff.mp hwt
        have hfu' : φ (G.eclass u') = some u' := (G.extractionToEval_andGate φ u').mp hu't
        rw [hu'c, hfu] at hfu'
        have heq : u = u' := Option.some.inj hfu'
        subst heq
        have hand_valid := hAsat.valid.and_iff (G.toCircuit_not_isInput_andGate u) rfl
        have hxu := (hand_valid.mp hwt) (.input u) rfl
        exact hvnotA (WeightedCircuit.evalRestrict_eq_true_iff.mp hxu).1
  refine hφ.2 𝒜 h𝒜ssub ⟨⟨?_, ?_⟩, ?_⟩
  · intro c u hcu
    exact hφ.1.1.1 c u (extractionRestrict_eq_some_iff.mp hcu).2
  · intro c u c' hcu hedge
    obtain ⟨hc𝒜, hφcu⟩ := extractionRestrict_eq_some_iff.mp hcu
    have hor_valid := hAsat.valid.or_iff (G.toCircuit_not_isInput_orGate c) rfl
    obtain ⟨w, hw, hwt⟩ := hor_valid.mp hc𝒜
    cases w with
    | input _ => exact False.elim hw
    | orGate _ => exact False.elim hw
    | andGate u' =>
      have hu'c : G.eclass u' = c := hw
      have ⟨_, hu't⟩ := WeightedCircuit.evalRestrict_eq_true_iff.mp hwt
      have hfu' : φ (G.eclass u') = some u' := (G.extractionToEval_andGate φ u').mp hu't
      rw [hu'c, hφcu] at hfu'
      have heq : u = u' := Option.some.inj hfu'
      subst heq
      have hand_valid := hAsat.valid.and_iff (G.toCircuit_not_isInput_andGate u) rfl
      have hc'𝒜 : c' ∈ 𝒜 := (hand_valid.mp hwt) (.orGate c') hedge
      rw [extractionDom_restrict]
      exact ⟨hc'𝒜, h𝒜sub hc'𝒜⟩
  · intro c hc
    have hc𝒜 : c ∈ 𝒜 :=
      (WeightedCircuit.satisfies_iff _ _).mp hAsat.satisfies (.orGate c) ⟨c, hc, rfl⟩
    rw [extractionDom_restrict]
    exact ⟨hc𝒜, h𝒜sub hc𝒜⟩

private theorem evalRestrict_diff_eq_self {α : EGraphCircuitVertex N C → Bool}
    {S : Set (EGraphCircuitVertex N C)} {v : EGraphCircuitVertex N C} (hv : v ∉ S) :
    WeightedCircuit.evalRestrict α (WeightedCircuit.trueSet α \ S) v = α v := by
  by_cases hα : α v = true
  · exact WeightedCircuit.evalRestrict_of_mem ⟨(WeightedCircuit.mem_trueSet_iff).mpr hα, hv⟩
  · rw [WeightedCircuit.evalRestrict_of_notMem (fun (h : v ∈ WeightedCircuit.trueSet α \ S) ↦
      hα (WeightedCircuit.mem_trueSet_iff.mp h.1))]
    cases h' : α v with
    | false => rfl
    | true => exact absurd h' hα

/-- In any minimal satisfying evaluation `α` of `G.toCircuit`, at most one e-node per e-class
has `α(∧_u) = true` (`main.tex:493`). -/
private theorem minimalSatisfying_andGate_unique {G : EGraph N C}
    {α : EGraphCircuitVertex N C → Bool} (hα : G.toCircuit.IsMinimalSatisfyingEval α)
    {u v : N} (hclass : G.eclass u = G.eclass v)
    (hu : α (.andGate u) = true) (hv : α (.andGate v) = true) :
    u = v := by
  by_contra hne
  let S : Set (EGraphCircuitVertex N C) := {.andGate u, .input u}
  let A : Set (EGraphCircuitVertex N C) := WeightedCircuit.trueSet α \ S
  have hAssub : A ⊂ WeightedCircuit.trueSet α := by
    refine ⟨Set.sdiff_subset, fun hsub ↦ ?_⟩
    have hmem : EGraphCircuitVertex.andGate u ∈ A :=
      hsub (WeightedCircuit.mem_trueSet_iff.mpr hu)
    exact hmem.2 (Or.inl rfl)
  refine hα.minimal hAssub ((WeightedCircuit.isSatisfyingEval_iff _ _).mpr ⟨?_, ?_⟩)
  · rw [WeightedCircuit.isValidEval_iff]
    intro w
    rw [WeightedCircuit.isValidAt_iff]
    intro hw
    cases w with
    | input x =>
      exact absurd ((G.toCircuit_isInput_iff _).mpr ⟨x, rfl⟩) hw
    | andGate x =>
      change WeightedCircuit.evalRestrict α A (.andGate x) = true ↔
        ∀ y, G.toCircuitAdj y (.andGate x) → WeightedCircuit.evalRestrict α A y = true
      by_cases hxu : x = u
      · subst hxu
        have hfalse_and : WeightedCircuit.evalRestrict α A (.andGate x) = false :=
          WeightedCircuit.evalRestrict_of_notMem fun h ↦ h.2 (Or.inl rfl)
        have hfalse_in : WeightedCircuit.evalRestrict α A (.input x) = false :=
          WeightedCircuit.evalRestrict_of_notMem fun h ↦ h.2 (Or.inr rfl)
        rw [hfalse_and]
        refine ⟨fun h ↦ absurd h (by decide), fun hall ↦ ?_⟩
        have h1 := hall (.input x) rfl
        rw [hfalse_in] at h1
        exact absurd h1 (by decide)
      · rw [evalRestrict_diff_eq_self (by simp [S, hxu]),
          hα.satisfying.valid.and_iff (G.toCircuit_not_isInput_andGate x) rfl]
        refine forall₂_congr fun y hy ↦ ?_
        cases y with
        | input x' =>
          have : x' = x := hy
          subst this
          rw [evalRestrict_diff_eq_self (by simp [S, hxu])]
        | andGate _ => exact False.elim hy
        | orGate c =>
          rw [evalRestrict_diff_eq_self (by simp [S])]
    | orGate c =>
      change WeightedCircuit.evalRestrict α A (.orGate c) = true ↔
        ∃ y, G.toCircuitAdj y (.orGate c) ∧ WeightedCircuit.evalRestrict α A y = true
      rw [evalRestrict_diff_eq_self (by simp [S]),
        hα.satisfying.valid.or_iff (G.toCircuit_not_isInput_orGate c) rfl]
      constructor
      · rintro ⟨y, hy, hyt⟩
        cases y with
        | input _ => exact False.elim hy
        | orGate _ => exact False.elim hy
        | andGate x =>
          by_cases hxu : x = u
          · subst hxu
            have hvc : G.eclass v = c := hclass.symm.trans hy
            refine ⟨.andGate v, hvc, ?_⟩
            rw [evalRestrict_diff_eq_self (by simp [S, Ne.symm hne])]
            exact hv
          · refine ⟨.andGate x, hy, ?_⟩
            rw [evalRestrict_diff_eq_self (by simp [S, hxu])]
            exact hyt
      · rintro ⟨y, hy, hyt⟩
        exact ⟨y, hy, (WeightedCircuit.evalRestrict_eq_true_iff.mp hyt).2⟩
  · rw [WeightedCircuit.satisfies_iff]
    rintro w ⟨c, hc, rfl⟩
    rw [evalRestrict_diff_eq_self (by simp [S])]
    exact (WeightedCircuit.satisfies_iff _ _).mp hα.satisfying.satisfies (.orGate c) ⟨c, hc, rfl⟩

/-- In any minimal satisfying evaluation `α` of `G.toCircuit`, `α(x_u) = α(∧_u)`
(`main.tex:513`). -/
private theorem minimalSatisfying_input_eq_andGate {G : EGraph N C}
    {α : EGraphCircuitVertex N C → Bool} (hα : G.toCircuit.IsMinimalSatisfyingEval α) (u : N) :
    α (.input u) = α (.andGate u) := by
  cases hand : α (.andGate u) with
  | true =>
    exact ((hα.satisfying.valid.and_iff (G.toCircuit_not_isInput_andGate u) rfl).mp hand)
      (.input u) rfl
  | false =>
    cases hin : α (.input u) with
    | false => rfl
    | true =>
      exfalso
      let S : Set (EGraphCircuitVertex N C) := {.input u}
      let A : Set (EGraphCircuitVertex N C) := WeightedCircuit.trueSet α \ S
      have hAssub : A ⊂ WeightedCircuit.trueSet α := by
        refine ⟨Set.sdiff_subset, fun hsub ↦ ?_⟩
        exact (hsub (WeightedCircuit.mem_trueSet_iff.mpr hin)).2 rfl
      refine hα.minimal hAssub ((WeightedCircuit.isSatisfyingEval_iff _ _).mpr ⟨?_, ?_⟩)
      · rw [WeightedCircuit.isValidEval_iff]
        intro w
        rw [WeightedCircuit.isValidAt_iff]
        intro hw
        cases w with
        | input x =>
          exact absurd ((G.toCircuit_isInput_iff _).mpr ⟨x, rfl⟩) hw
        | andGate x =>
          change WeightedCircuit.evalRestrict α A (.andGate x) = true ↔
            ∀ y, G.toCircuitAdj y (.andGate x) → WeightedCircuit.evalRestrict α A y = true
          rw [evalRestrict_diff_eq_self (by simp [S])]
          by_cases hxu : x = u
          · subst hxu
            rw [hand]
            refine ⟨fun h ↦ absurd h (by decide), fun hall ↦ ?_⟩
            have h1 := hall (.input x) rfl
            have hf : WeightedCircuit.evalRestrict α A (.input x) = false :=
              WeightedCircuit.evalRestrict_of_notMem fun h ↦ h.2 rfl
            rw [hf] at h1
            exact absurd h1 (by decide)
          · rw [hα.satisfying.valid.and_iff (G.toCircuit_not_isInput_andGate x) rfl]
            refine forall₂_congr fun y hy ↦ ?_
            cases y with
            | input x' =>
              have : x' = x := hy
              subst this
              rw [evalRestrict_diff_eq_self (by simp [S, hxu])]
            | andGate _ => exact False.elim hy
            | orGate c =>
              rw [evalRestrict_diff_eq_self (by simp [S])]
        | orGate c =>
          change WeightedCircuit.evalRestrict α A (.orGate c) = true ↔
            ∃ y, G.toCircuitAdj y (.orGate c) ∧ WeightedCircuit.evalRestrict α A y = true
          rw [evalRestrict_diff_eq_self (by simp [S]),
            hα.satisfying.valid.or_iff (G.toCircuit_not_isInput_orGate c) rfl]
          refine exists_congr fun y ↦ and_congr_right fun hy ↦ ?_
          cases y with
          | input _ => exact False.elim hy
          | orGate _ => exact False.elim hy
          | andGate x =>
            rw [evalRestrict_diff_eq_self (by simp [S])]
      · rw [WeightedCircuit.satisfies_iff]
        rintro w ⟨c, hc, rfl⟩
        rw [evalRestrict_diff_eq_self (by simp [S])]
        exact (WeightedCircuit.satisfies_iff _ _).mp hα.satisfying.satisfies
          (.orGate c) ⟨c, hc, rfl⟩

theorem evalToExtraction_eq_some_iff {G : EGraph N C}
    {α : EGraphCircuitVertex N C → Bool} (hα : G.toCircuit.IsMinimalSatisfyingEval α)
    {c : C} {u : N} :
    G.evalToExtraction α c = some u ↔ G.eclass u = c ∧ α (.andGate u) = true := by
  classical
  unfold evalToExtraction
  split_ifs with hex
  · constructor
    · intro h
      have heq := Option.some.inj h
      exact heq ▸ hex.choose_spec
    · rintro ⟨huc, hau⟩
      exact congrArg some (minimalSatisfying_andGate_unique hα
        (hex.choose_spec.1.trans huc.symm) hex.choose_spec.2 hau)
  · constructor
    · intro h; cases h
    · intro h; exact absurd ⟨u, h⟩ hex

/-- Backward direction of Proposition 2.6: minimal satisfying evaluations of `G.toCircuit`
map to minimal satisfying extractions of `G` (`main.tex:493-510`). -/
theorem evalToExtraction_minimalSatisfying {G : EGraph N C}
    {α : EGraphCircuitVertex N C → Bool} (hα : G.toCircuit.IsMinimalSatisfyingEval α) :
    G.IsMinimalSatisfyingExtraction (G.evalToExtraction α) := by
  have hdom_iff : ∀ c : C, c ∈ extractionDom (G.evalToExtraction α) ↔ α (.orGate c) = true := by
    intro c
    rw [mem_extractionDom_iff,
      hα.satisfying.valid.or_iff (G.toCircuit_not_isInput_orGate c) rfl]
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨huc, hau⟩ := (evalToExtraction_eq_some_iff hα).mp hu
      exact ⟨.andGate u, huc, hau⟩
    · rintro ⟨w, hw, hwt⟩
      cases w with
      | input _ => exact False.elim hw
      | orGate _ => exact False.elim hw
      | andGate u => exact ⟨u, (evalToExtraction_eq_some_iff hα).mpr ⟨hw, hwt⟩⟩
  have hextr : G.IsExtraction (G.evalToExtraction α) := by
    refine ⟨fun c u hu ↦ ((evalToExtraction_eq_some_iff hα).mp hu).1, fun c u c' hu hedge ↦ ?_⟩
    have hau := ((evalToExtraction_eq_some_iff hα).mp hu).2
    have hc' := ((hα.satisfying.valid.and_iff (G.toCircuit_not_isInput_andGate u) rfl).mp hau)
      (.orGate c') hedge
    exact (hdom_iff c').mpr hc'
  have hsat : G.IsSatisfyingExtraction (G.evalToExtraction α) :=
    ⟨hextr, fun c hc ↦ (hdom_iff c).mpr
      ((WeightedCircuit.satisfies_iff _ _).mp hα.satisfying.satisfies (.orGate c) ⟨c, hc, rfl⟩)⟩
  refine ⟨hsat, fun 𝒜 h𝒜 h𝒜sat ↦ ?_⟩
  let A : Set (EGraphCircuitVertex N C) :=
    {v | match v with
      | .input u => G.eclass u ∈ 𝒜 ∧ α (.andGate u) = true
      | .andGate u => G.eclass u ∈ 𝒜 ∧ α (.andGate u) = true
      | .orGate c => c ∈ 𝒜}
  have hAsub : A ⊆ WeightedCircuit.trueSet α := by
    intro v hv
    rw [WeightedCircuit.mem_trueSet_iff]
    cases v with
    | input u =>
      rw [minimalSatisfying_input_eq_andGate hα u]
      exact hv.2
    | andGate u =>
      exact hv.2
    | orGate c =>
      exact (hdom_iff c).mp (h𝒜.subset hv)
  have hAssub : A ⊂ WeightedCircuit.trueSet α := by
    refine ⟨hAsub, fun hsub ↦ ?_⟩
    obtain ⟨c, hcdom, hcnot⟩ := Set.exists_of_ssubset h𝒜
    have hor_true : EGraphCircuitVertex.orGate c ∈ WeightedCircuit.trueSet α :=
      WeightedCircuit.mem_trueSet_iff.mpr ((hdom_iff c).mp hcdom)
    exact hcnot (hsub hor_true)
  refine hα.minimal hAssub ((WeightedCircuit.isSatisfyingEval_iff _ _).mpr ⟨?_, ?_⟩)
  · rw [WeightedCircuit.isValidEval_iff]
    intro v
    rw [WeightedCircuit.isValidAt_iff]
    intro hv
    cases v with
    | input u =>
      exact absurd ((G.toCircuit_isInput_iff _).mpr ⟨u, rfl⟩) hv
    | andGate u =>
      change WeightedCircuit.evalRestrict α A (.andGate u) = true ↔
        ∀ w, G.toCircuitAdj w (.andGate u) → WeightedCircuit.evalRestrict α A w = true
      rw [WeightedCircuit.evalRestrict_eq_true_iff]
      constructor
      · rintro ⟨⟨hu𝒜, hau⟩, _⟩ w hw
        cases w with
        | input u' =>
          have : u' = u := hw
          subst this
          rw [WeightedCircuit.evalRestrict_eq_true_iff]
          exact ⟨⟨hu𝒜, hau⟩, by rw [minimalSatisfying_input_eq_andGate hα u']; exact hau⟩
        | andGate _ => exact False.elim hw
        | orGate c' =>
          have hfu : extractionRestrict (G.evalToExtraction α) 𝒜 (G.eclass u) = some u :=
            extractionRestrict_eq_some_iff.mpr
              ⟨hu𝒜, (evalToExtraction_eq_some_iff hα).mpr ⟨rfl, hau⟩⟩
          have hc'dom := h𝒜sat.1.2 (G.eclass u) u c' hfu hw
          rw [extractionDom_restrict] at hc'dom
          rw [WeightedCircuit.evalRestrict_eq_true_iff]
          exact ⟨hc'dom.1, (hdom_iff c').mp hc'dom.2⟩
      · intro hall
        have hin := WeightedCircuit.evalRestrict_eq_true_iff.mp (hall (.input u) rfl)
        exact ⟨hin.1, hin.1.2⟩
    | orGate c =>
      change WeightedCircuit.evalRestrict α A (.orGate c) = true ↔
        ∃ w, G.toCircuitAdj w (.orGate c) ∧ WeightedCircuit.evalRestrict α A w = true
      rw [WeightedCircuit.evalRestrict_eq_true_iff]
      constructor
      · rintro ⟨hc𝒜, _⟩
        obtain ⟨u, hu⟩ := mem_extractionDom_iff.mp (h𝒜.subset hc𝒜)
        obtain ⟨huc, hau⟩ := (evalToExtraction_eq_some_iff hα).mp hu
        refine ⟨.andGate u, huc, ?_⟩
        rw [WeightedCircuit.evalRestrict_eq_true_iff]
        exact ⟨⟨huc.symm ▸ hc𝒜, hau⟩, hau⟩
      · rintro ⟨w, hw, hwt⟩
        cases w with
        | input _ => exact False.elim hw
        | orGate _ => exact False.elim hw
        | andGate u =>
          obtain ⟨⟨hu𝒜, hau⟩, _⟩ := WeightedCircuit.evalRestrict_eq_true_iff.mp hwt
          have huc : G.eclass u = c := hw
          rw [huc] at hu𝒜
          exact ⟨hu𝒜, (hdom_iff c).mp (h𝒜.subset hu𝒜)⟩
  · rw [WeightedCircuit.satisfies_iff]
    rintro v ⟨c, hc, rfl⟩
    have hcdom := h𝒜sat.2 c hc
    rw [extractionDom_restrict] at hcdom
    rw [WeightedCircuit.evalRestrict_eq_true_iff]
    exact ⟨hcdom.1, (hdom_iff c).mp hcdom.2⟩

/-- **Proposition 2.6 (`prop:equiv`) & Appendix A** (`main.tex:199-203, 446-523`):
Explicit bijection between minimal satisfying extractions of an e-graph `G` and minimal
satisfying evaluations of its associated monotone circuit `G.toCircuit`. -/
noncomputable def minSatisfyingEquiv (G : EGraph N C) :
    {φ : C → Option N // G.IsMinimalSatisfyingExtraction φ} ≃
      {α : EGraphCircuitVertex N C → Bool // G.toCircuit.IsMinimalSatisfyingEval α} where
  toFun φ := ⟨G.extractionToEval φ.1, G.extractionToEval_minimalSatisfying φ.2⟩
  invFun α := ⟨G.evalToExtraction α.1, G.evalToExtraction_minimalSatisfying α.2⟩
  left_inv φ := by
    apply Subtype.ext
    funext c
    cases hfc : φ.1 c with
    | none =>
      cases hev : G.evalToExtraction (G.extractionToEval φ.1) c with
      | none => exact hev
      | some u =>
        exfalso
        have hspec := (evalToExtraction_eq_some_iff
          (G.extractionToEval_minimalSatisfying φ.2)).mp hev
        have hfu := (G.extractionToEval_andGate φ.1 u).mp hspec.2
        rw [hspec.1, hfc] at hfu
        cases hfu
    | some u =>
      refine (evalToExtraction_eq_some_iff
        (G.extractionToEval_minimalSatisfying φ.2)).mpr ?_
      have huc : G.eclass u = c := φ.2.1.1.1 c u hfc
      exact ⟨huc, (G.extractionToEval_andGate φ.1 u).mpr (by rwa [huc])⟩
  right_inv α := by
    apply Subtype.ext
    funext v
    apply Bool.eq_iff_iff.mpr
    cases v with
    | input u =>
      rw [G.extractionToEval_input, evalToExtraction_eq_some_iff α.2,
        minimalSatisfying_input_eq_andGate α.2 u]
      simp
    | andGate u =>
      rw [G.extractionToEval_andGate, evalToExtraction_eq_some_iff α.2]
      simp
    | orGate c =>
      rw [G.extractionToEval_orGate, mem_extractionDom_iff,
        α.2.satisfying.valid.or_iff (G.toCircuit_not_isInput_orGate c) rfl]
      constructor
      · rintro ⟨u, hu⟩
        obtain ⟨huc, hau⟩ := (evalToExtraction_eq_some_iff α.2).mp hu
        exact ⟨.andGate u, huc, hau⟩
      · rintro ⟨w, hw, hwt⟩
        cases w with
        | input _ => exact False.elim hw
        | orGate _ => exact False.elim hw
        | andGate u => exact ⟨u, (evalToExtraction_eq_some_iff α.2).mpr ⟨hw, hwt⟩⟩

private theorem transGen_toCircuit_orGate_of_selected {G : EGraph N C} {φ : C → Option N}
    (hφ : G.IsExtraction φ) {c₁ c₂ : C}
    (h : Relation.TransGen (G.selectedEdge φ) c₁ c₂) :
    Relation.TransGen (G.toCircuit.inducedEdge (G.extractionToEval φ))
      (.orGate c₂) (.orGate c₁) := by
  induction h with
  | @single c₂' hstep =>
    obtain ⟨u, hu, hedge⟩ := hstep
    have huc₁ : G.eclass u = c₁ := hφ.1 c₁ u hu
    have hc₂dom : c₂' ∈ extractionDom φ := hφ.2 c₁ u c₂' hu hedge
    have hc₁dom : c₁ ∈ extractionDom φ := mem_extractionDom_iff.mpr ⟨u, hu⟩
    have hand_t : G.extractionToEval φ (.andGate u) = true :=
      (G.extractionToEval_andGate φ u).mpr (by rwa [huc₁])
    have hor₁_t : G.extractionToEval φ (.orGate c₁) = true :=
      (G.extractionToEval_orGate φ c₁).mpr hc₁dom
    have hor₂_t : G.extractionToEval φ (.orGate c₂') = true :=
      (G.extractionToEval_orGate φ c₂').mpr hc₂dom
    exact Relation.TransGen.head
      ((WeightedCircuit.inducedEdge_iff _ _).mpr ⟨hor₂_t, hand_t, hedge⟩)
      (Relation.TransGen.single
        ((WeightedCircuit.inducedEdge_iff _ _).mpr ⟨hand_t, hor₁_t, huc₁⟩))
  | @tail b c _ hbc ih =>
    obtain ⟨u, hu, hedge⟩ := hbc
    have hub : G.eclass u = b := hφ.1 b u hu
    have hcdom : c ∈ extractionDom φ := hφ.2 b u c hu hedge
    have hbdom : b ∈ extractionDom φ := mem_extractionDom_iff.mpr ⟨u, hu⟩
    have hand_t : G.extractionToEval φ (.andGate u) = true :=
      (G.extractionToEval_andGate φ u).mpr (by rwa [hub])
    have horb_t : G.extractionToEval φ (.orGate b) = true :=
      (G.extractionToEval_orGate φ b).mpr hbdom
    have horc_t : G.extractionToEval φ (.orGate c) = true :=
      (G.extractionToEval_orGate φ c).mpr hcdom
    have hstep2 : Relation.TransGen (G.toCircuit.inducedEdge (G.extractionToEval φ))
        (.orGate c) (.orGate b) :=
      Relation.TransGen.head
        ((WeightedCircuit.inducedEdge_iff _ _).mpr ⟨horc_t, hand_t, hedge⟩)
        (Relation.TransGen.single
          ((WeightedCircuit.inducedEdge_iff _ _).mpr ⟨hand_t, horb_t, hub⟩))
    exact hstep2.trans ih

private def selectedReachRel (G : EGraph N C) (φ : C → Option N) :
    EGraphCircuitVertex N C → EGraphCircuitVertex N C → Prop
  | _, .input _ => False
  | .input _, _ => True
  | .orGate c₁, .orGate c₂ => Relation.TransGen (G.selectedEdge φ) c₂ c₁
  | .orGate c₁, .andGate u₂ => Relation.TransGen (G.selectedEdge φ) (G.eclass u₂) c₁
  | .andGate u₁, .orGate c₂ => Relation.ReflTransGen (G.selectedEdge φ) c₂ (G.eclass u₁)
  | .andGate u₁, .andGate u₂ => Relation.TransGen (G.selectedEdge φ) (G.eclass u₂) (G.eclass u₁)

private theorem selected_of_transGen_toCircuit {G : EGraph N C} {φ : C → Option N}
    {v w : EGraphCircuitVertex N C}
    (h : Relation.TransGen (G.toCircuit.inducedEdge (G.extractionToEval φ)) v w) :
    G.selectedReachRel φ v w := by
  induction h with
  | @single w' hstep =>
    obtain ⟨_, hw, hadj⟩ := (WeightedCircuit.inducedEdge_iff _ _).mp hstep
    cases v with
    | input _ =>
      cases w' with
      | input _ => exact False.elim hadj
      | andGate _ => trivial
      | orGate _ => trivial
    | andGate u₁ =>
      cases w' with
      | input _ => exact False.elim hadj
      | andGate _ => exact False.elim hadj
      | orGate c₂ =>
        have huc : G.eclass u₁ = c₂ := hadj
        dsimp only [selectedReachRel]
        rw [huc]
    | orGate c₁ =>
      cases w' with
      | input _ => exact False.elim hadj
      | orGate _ => exact False.elim hadj
      | andGate u₂ =>
        have hfu₂ : φ (G.eclass u₂) = some u₂ := (G.extractionToEval_andGate φ u₂).mp hw
        exact Relation.TransGen.single ⟨u₂, hfu₂, hadj⟩
  | @tail b d _ hbd ih =>
    obtain ⟨_, hd, hadj⟩ := (WeightedCircuit.inducedEdge_iff _ _).mp hbd
    cases b with
    | input _ => exact False.elim ih
    | orGate cb =>
      cases d with
      | input _ => exact False.elim hadj
      | orGate _ => exact False.elim hadj
      | andGate ud =>
        have hfud : φ (G.eclass ud) = some ud := (G.extractionToEval_andGate φ ud).mp hd
        have hstep : G.selectedEdge φ (G.eclass ud) cb := ⟨ud, hfud, hadj⟩
        cases v with
        | input _ => trivial
        | orGate c₁ => exact Relation.TransGen.head hstep ih
        | andGate u₁ => exact Relation.TransGen.head' hstep ih
    | andGate ub =>
      cases d with
      | input _ => exact False.elim hadj
      | andGate _ => exact False.elim hadj
      | orGate cd =>
        have hubcd : G.eclass ub = cd := hadj
        cases v with
        | input _ => trivial
        | orGate c₁ =>
          dsimp only [selectedReachRel] at ih ⊢
          rwa [← hubcd]
        | andGate u₁ =>
          dsimp only [selectedReachRel] at ih ⊢
          rw [← hubcd]
          exact ih.to_reflTransGen

/-- **Proposition 2.6 & Appendix A (acyclicity preservation)** (`main.tex:202, 464, 516-520`):
`extractionToEval G φ` is acyclic if and only if the extraction `φ` is acyclic. -/
theorem extractionToEval_acyclic_iff {G : EGraph N C} {φ : C → Option N} (hφ : G.IsExtraction φ) :
    G.toCircuit.IsAcyclicEval (G.extractionToEval φ) ↔ G.IsAcyclicExtraction φ := by
  rw [WeightedCircuit.isAcyclicEval_iff, G.isAcyclicExtraction_iff]
  constructor
  · intro hacyc c hcc
    exact hacyc (.orGate c) (transGen_toCircuit_orGate_of_selected hφ hcc)
  · intro hacyc v hvv
    have hsel := selected_of_transGen_toCircuit hvv
    cases v with
    | input _ => exact hsel
    | orGate c => exact hacyc c hsel
    | andGate u => exact hacyc (G.eclass u) hsel

/-- **Proposition 2.6 & Appendix A (cost preservation)** (`main.tex:464, 522`):
the circuit evaluation `extractionToEval G φ` has the same cost as the extraction `φ`. -/
theorem extractionToEval_cost [Fintype N] [Fintype C] (G : EGraph N C) (φ : C → Option N) :
    G.toCircuit.evalCost (G.extractionToEval φ) = G.extractionCost φ := by
  classical
  rw [G.toCircuit.evalCost_eq_sum_ite (G.extractionToEval φ)]
  unfold extractionCost
  have hsub :
      (∑ v : EGraphCircuitVertex N C,
        if G.toCircuit.IsInput v ∧ G.extractionToEval φ v = true then G.toCircuit.cost v else 0) =
      ∑ v ∈ Finset.univ.image (EGraphCircuitVertex.input (C := C)),
        if G.toCircuit.IsInput v ∧ G.extractionToEval φ v = true then
          G.toCircuit.cost v
        else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
    cases v with
    | input u =>
      exact absurd (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩) hv
    | andGate u =>
      simp [G.toCircuit_not_isInput_andGate u]
    | orGate c =>
      simp [G.toCircuit_not_isInput_orGate c]
  rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ EGraphCircuitVertex.input.inj h)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hin : G.toCircuit.IsInput (.input u) := (G.toCircuit_isInput_iff _).mpr ⟨u, rfl⟩
  simp only [hin, true_and, G.extractionToEval_input]
  rfl

/-- End-to-end equivalence of optimal acyclic extraction and optimal acyclic monotone circuit
satisfiability for finite e-graphs with nonnegative costs (`main.tex:205`). -/
theorem exists_optimalAcyclicExtraction_iff_circuit [Fintype N] [Fintype C] {G : EGraph N C}
    (hcost : ∀ u : N, 0 ≤ G.cost u) {c : ℝ} :
    (∃ φ, G.IsOptimalAcyclicExtraction φ ∧ G.extractionCost φ = c) ↔
      (∃ α, G.toCircuit.IsOptimalAcyclicEval α ∧ G.toCircuit.evalCost α = c) := by
  have hGcost : ∀ v : EGraphCircuitVertex N C, G.toCircuit.IsInput v → 0 ≤ G.toCircuit.cost v := by
    intro v hv
    obtain ⟨u, rfl⟩ := (G.toCircuit_isInput_iff v).mp hv
    exact hcost u
  rw [WeightedCircuit.exists_optimalAcyclicEval_iff_minimal hGcost]
  constructor
  · rintro ⟨φ, hopt, rfl⟩
    obtain ⟨A, _, hAmin⟩ := exists_minimalSatisfyingExtraction_le hopt.1
    let φ' := extractionRestrict φ A
    have hφ'acyc : G.IsAcyclicExtraction φ' :=
      hopt.2.1.mono fun _ _ h ↦ (extractionRestrict_eq_some_iff.mp h).2
    have hle1 : G.extractionCost φ' ≤ G.extractionCost φ :=
      G.extractionCost_le_of_restrict hcost A
    have hle2 : G.extractionCost φ ≤ G.extractionCost φ' :=
      hopt.2.2 φ' hAmin.1 hφ'acyc
    have hcost_eq : G.extractionCost φ' = G.extractionCost φ := le_antisymm hle1 hle2
    refine ⟨G.extractionToEval φ',
      (WeightedCircuit.isOptimalMinimalAcyclicEval_iff _ _).mpr
        ⟨G.extractionToEval_minimalSatisfying hAmin,
          (G.extractionToEval_acyclic_iff hAmin.1.1).mpr hφ'acyc,
          fun β hβmin hβacyc ↦ ?_⟩, ?_⟩
    · let ψ := (G.minSatisfyingEquiv.symm ⟨β, hβmin⟩).1
      have hψmin : G.IsMinimalSatisfyingExtraction ψ := (G.minSatisfyingEquiv.symm ⟨β, hβmin⟩).2
      have hβeq : G.extractionToEval ψ = β :=
        congrArg Subtype.val (G.minSatisfyingEquiv.apply_symm_apply ⟨β, hβmin⟩)
      have hψacyc : G.IsAcyclicExtraction ψ :=
        (G.extractionToEval_acyclic_iff hψmin.1.1).mp (hβeq ▸ hβacyc)
      rw [G.extractionToEval_cost φ', ← hβeq, G.extractionToEval_cost ψ, hcost_eq]
      exact hopt.2.2 ψ hψmin.1 hψacyc
    · rw [G.extractionToEval_cost φ', hcost_eq]
  · rintro ⟨α, hopt, hc⟩
    let φ := (G.minSatisfyingEquiv.symm ⟨α, hopt.minimal⟩).1
    have hφmin : G.IsMinimalSatisfyingExtraction φ :=
      (G.minSatisfyingEquiv.symm ⟨α, hopt.minimal⟩).2
    have hαeq : G.extractionToEval φ = α :=
      congrArg Subtype.val (G.minSatisfyingEquiv.apply_symm_apply ⟨α, hopt.minimal⟩)
    have hφacyc : G.IsAcyclicExtraction φ :=
      (G.extractionToEval_acyclic_iff hφmin.1.1).mp (hαeq ▸ hopt.acyclic)
    have hφcost : G.extractionCost φ = c := by
      rw [← G.extractionToEval_cost φ, hαeq, hc]
    refine ⟨φ, ⟨hφmin.1, hφacyc, fun ψ hψsat hψacyc ↦ ?_⟩, hφcost⟩
    obtain ⟨A, _, hAmin⟩ := exists_minimalSatisfyingExtraction_le hψsat
    let ψ' := extractionRestrict ψ A
    have hψ'acyc : G.IsAcyclicExtraction ψ' :=
      hψacyc.mono fun _ _ h ↦ (extractionRestrict_eq_some_iff.mp h).2
    have hle1 : G.toCircuit.evalCost α ≤ G.toCircuit.evalCost (G.extractionToEval ψ') :=
      hopt.le_cost (G.extractionToEval_minimalSatisfying hAmin)
        ((G.extractionToEval_acyclic_iff hAmin.1.1).mpr hψ'acyc)
    rw [← hαeq, G.extractionToEval_cost φ, G.extractionToEval_cost ψ'] at hle1
    exact hle1.trans (G.extractionCost_le_of_restrict hcost A)

/-- Concrete Figure 2 (`fig:equiv`, `main.tex:193`) witness for Proposition 2.6:
an e-graph with 3 e-classes (`0 = A`, `1 = B`, `2 = C`) and 4 e-nodes
(`0 = √`, `1 = +`, `2 = 2`, `3 = 0`) exhibiting both an acyclic minimal extraction
(`A ↦ √, B ↦ 2`) and a cyclic minimal extraction (`A ↦ +, C ↦ 0`), plus a non-minimal
all-true circuit evaluation. -/
theorem witness_figure_2_egraph :
    ∃ (G : EGraph (Fin 4) (Fin 3)) (φAcyc φCyc : Fin 3 → Option (Fin 4)),
      G.IsMinimalSatisfyingExtraction φAcyc ∧ G.IsAcyclicExtraction φAcyc ∧
      G.IsMinimalSatisfyingExtraction φCyc ∧ ¬ G.IsAcyclicExtraction φCyc ∧
      G.toCircuit.IsAcyclicEval (G.extractionToEval φAcyc) ∧
      ¬ G.toCircuit.IsAcyclicEval (G.extractionToEval φCyc) ∧
      G.toCircuit.IsSatisfyingEval (fun _ ↦ true) ∧
      ¬ G.toCircuit.IsMinimalSatisfyingEval (fun _ ↦ true) := by
  let G : EGraph (Fin 4) (Fin 3) :=
    { eclass := fun u ↦
        match u with
        | 0 => 0
        | 1 => 0
        | 2 => 1
        | 3 => 2
      eclass_surjective := fun c ↦ by
        fin_cases c
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      edges := {p | (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ (p.2 = 0 ∨ p.2 = 2))}
      outClasses := {0}
      cost := fun u ↦ if u = 0 then 2 else 1 }
  let φAcyc : Fin 3 → Option (Fin 4) := fun c ↦
    match c with
    | 0 => some 0
    | 1 => some 2
    | 2 => none
  let φCyc : Fin 3 → Option (Fin 4) := fun c ↦
    match c with
    | 0 => some 1
    | 1 => none
    | 2 => some 3
  have hAcyc_ext : G.IsExtraction φAcyc := by
    refine ⟨fun c u hu ↦ ?_, fun c u c' hu hedge ↦ ?_⟩
    · fin_cases c <;> dsimp only [φAcyc] at hu <;> cases hu <;> rfl
    · fin_cases c <;> dsimp only [φAcyc] at hu <;> cases hu
      · rcases hedge with ⟨_, rfl⟩ | ⟨h, _⟩
        · exact mem_extractionDom_iff.mpr ⟨2, rfl⟩
        · exact absurd h (by simp)
      · rcases hedge with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by simp)
  have hAcyc_sat : G.IsSatisfyingExtraction φAcyc := by
    refine ⟨hAcyc_ext, fun c hc ↦ ?_⟩
    simp only [G, Set.mem_singleton_iff] at hc
    subst hc
    exact mem_extractionDom_iff.mpr ⟨0, rfl⟩
  have hAcyc_min : G.IsMinimalSatisfyingExtraction φAcyc := by
    refine ⟨hAcyc_sat, fun A hA hAsat ↦ ?_⟩
    have h0 : (0 : Fin 3) ∈ A := by
      have := hAsat.2 0 (by simp [G])
      rw [extractionDom_restrict] at this
      exact this.1
    have h1 : (1 : Fin 3) ∈ A := by
      have h0some : extractionRestrict φAcyc A 0 = some 0 :=
        extractionRestrict_eq_some_iff.mpr ⟨h0, rfl⟩
      have h1dom := hAsat.1.2 0 0 1 h0some (Or.inl ⟨rfl, rfl⟩)
      rw [extractionDom_restrict] at h1dom
      exact h1dom.1
    apply hA.2
    intro c hc
    fin_cases c
    · exact h0
    · exact h1
    · simp [extractionDom, φAcyc] at hc
  have hAcyc_ac : G.IsAcyclicExtraction φAcyc := by
    rw [isAcyclicExtraction_iff]
    intro c hcc
    have hstep : ∀ a b : Fin 3, G.selectedEdge φAcyc a b → a = 0 ∧ b = 1 := by
      rintro a b ⟨u, hu, hedge⟩
      fin_cases a <;> dsimp only [φAcyc] at hu <;> cases hu
      · rcases hedge with ⟨_, rfl⟩ | ⟨h, _⟩
        · exact ⟨rfl, rfl⟩
        · exact absurd h (by simp)
      · rcases hedge with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by simp)
    have htr : ∀ a b : Fin 3, Relation.TransGen (G.selectedEdge φAcyc) a b → a = 0 ∧ b = 1 := by
      intro a b hab
      induction hab with
      | single h => exact hstep _ _ h
      | tail _ h ih =>
        have h' := hstep _ _ h
        exact absurd (ih.2.symm.trans h'.1) (by decide)
    have h01 := htr c c hcc
    exact absurd (h01.1.symm.trans h01.2) (by decide)
  have hCyc_ext : G.IsExtraction φCyc := by
    refine ⟨fun c u hu ↦ ?_, fun c u c' hu hedge ↦ ?_⟩
    · fin_cases c <;> dsimp only [φCyc] at hu <;> cases hu <;> rfl
    · fin_cases c <;> dsimp only [φCyc] at hu <;> cases hu
      · rcases hedge with ⟨h, _⟩ | ⟨_, rfl | rfl⟩
        · exact absurd h (by simp)
        · exact mem_extractionDom_iff.mpr ⟨1, rfl⟩
        · exact mem_extractionDom_iff.mpr ⟨3, rfl⟩
      · rcases hedge with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by simp)
  have hCyc_sat : G.IsSatisfyingExtraction φCyc := by
    refine ⟨hCyc_ext, fun c hc ↦ ?_⟩
    simp only [G, Set.mem_singleton_iff] at hc
    subst hc
    exact mem_extractionDom_iff.mpr ⟨1, rfl⟩
  have hCyc_min : G.IsMinimalSatisfyingExtraction φCyc := by
    refine ⟨hCyc_sat, fun A hA hAsat ↦ ?_⟩
    have h0 : (0 : Fin 3) ∈ A := by
      have := hAsat.2 0 (by simp [G])
      rw [extractionDom_restrict] at this
      exact this.1
    have h2 : (2 : Fin 3) ∈ A := by
      have h0some : extractionRestrict φCyc A 0 = some 1 :=
        extractionRestrict_eq_some_iff.mpr ⟨h0, rfl⟩
      have h2dom := hAsat.1.2 0 1 2 h0some (Or.inr ⟨rfl, Or.inr rfl⟩)
      rw [extractionDom_restrict] at h2dom
      exact h2dom.1
    apply hA.2
    intro c hc
    fin_cases c
    · exact h0
    · simp [extractionDom, φCyc] at hc
    · exact h2
  have hCyc_not_ac : ¬ G.IsAcyclicExtraction φCyc := by
    rw [isAcyclicExtraction_iff]
    intro h
    exact h 0 (Relation.TransGen.single ⟨1, rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩)
  have hall_sat : G.toCircuit.IsSatisfyingEval (fun _ ↦ true) := by
    rw [WeightedCircuit.isSatisfyingEval_iff, WeightedCircuit.isValidEval_iff,
      WeightedCircuit.satisfies_iff]
    refine ⟨fun v ↦ ?_, fun _ _ ↦ rfl⟩
    rw [WeightedCircuit.isValidAt_iff]
    intro hv
    cases v with
    | input u => exact absurd ((G.toCircuit_isInput_iff _).mpr ⟨u, rfl⟩) hv
    | andGate u =>
      change true = true ↔ ∀ w, G.toCircuitAdj w (.andGate u) → true = true
      simp
    | orGate c =>
      change true = true ↔ ∃ w, G.toCircuitAdj w (.orGate c) ∧ true = true
      obtain ⟨u, hu⟩ := G.eclass_surjective c
      exact ⟨fun _ ↦ ⟨.andGate u, hu, rfl⟩, fun _ ↦ rfl⟩
  have hall_not_min : ¬ G.toCircuit.IsMinimalSatisfyingEval (fun _ ↦ true) := by
    intro hmin
    have hsub : WeightedCircuit.trueSet (G.extractionToEval φAcyc) ⊂
        WeightedCircuit.trueSet (fun _ : EGraphCircuitVertex (Fin 4) (Fin 3) ↦ true) := by
      refine ⟨fun _ _ ↦ WeightedCircuit.mem_trueSet_iff.mpr rfl, fun h ↦ ?_⟩
      have hmem : EGraphCircuitVertex.orGate 2 ∈
          WeightedCircuit.trueSet (G.extractionToEval φAcyc) :=
        h (WeightedCircuit.mem_trueSet_iff.mpr rfl)
      have hdom := (G.extractionToEval_orGate φAcyc 2).mp (WeightedCircuit.mem_trueSet_iff.mp hmem)
      simp [extractionDom, φAcyc] at hdom
    have heq : WeightedCircuit.evalRestrict (fun _ ↦ true)
        (WeightedCircuit.trueSet (G.extractionToEval φAcyc)) = G.extractionToEval φAcyc := by
      funext v
      apply Bool.eq_iff_iff.mpr
      rw [WeightedCircuit.evalRestrict_eq_true_iff, WeightedCircuit.mem_trueSet_iff]
      simp
    refine hmin.minimal hsub ?_
    rw [heq]
    exact (G.extractionToEval_minimalSatisfying hAcyc_min).satisfying
  exact ⟨G, φAcyc, φCyc, hAcyc_min, hAcyc_ac, hCyc_min, hCyc_not_ac,
    (G.extractionToEval_acyclic_iff hAcyc_ext).mpr hAcyc_ac,
    fun h ↦ hCyc_not_ac ((G.extractionToEval_acyclic_iff hCyc_ext).mp h),
    hall_sat, hall_not_min⟩

end EGraph

end Papers.arxiv_2408_17042
