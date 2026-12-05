module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Wang, "A Qualitative Analysis of
   Kernel Extension for Higher Order Proof Checking", arXiv:2412.20973,
   https://arxiv.org/abs/2412.20973. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Prod
public import Papers.arxiv_2412_20973.Syntax
import Mathlib.Data.Finset.Card

/-!
# Connective Dependency Graphs for HOL Light and HOLALA

Formalization of Figure 1 (`fg:logicdependency`, `main.tex:1165-1230`) and the dependency-depth
analysis in Section 3 (`main.tex:1285, 1291`) of Shuai Wang,
*A Qualitative Analysis of Kernel Extension for Higher Order Proof Checking* (`arXiv:2412.20973`).

Rather than hardcoding Figure 1's edges separately, the directed dependency graphs
`holLightDepGraph` and `holalaDepGraph` are extracted directly as Mathlib `Digraph Connective`
objects from the syntactic connective occurrences in Table 1 (`holLightDef` and `holalaDef`), and
proved to match Figure 1 edge for edge.

## Main definitions

- `depDigraph`: Mathlib `Digraph Connective` extracted from any partial connective definition table.
- `holLightDepGraph` and `holalaDepGraph`: the HOL Light and HOLALA connective dependency graphs.
- `DirectedPath`, `IsAcyclic`, and `HasMaxDepth`: graph-theoretic directed paths, acyclicity, and
  exact longest-path depth.
- `edgeCount`: cardinality of the directed edge set of a finite `Digraph`.

## Main results

- `holLightDepGraph_adj_iff` and `holalaDepGraph_adj_iff`: exact edge-for-edge correspondence with
  Figure 1 (`main.tex:1186-1199` and `main.tex:1212-1222`).
- `holLightDepGraph_isAcyclic` and `holalaDepGraph_isAcyclic`: both dependency graphs are DAGs.
- `holLightDepGraph_hasMaxDepth` and `holalaDepGraph_hasMaxDepth`: exact longest-path dependency
  depth of every connective in HOL Light (max depth 4) and HOLALA (max depth 2).
- `holala_depDepth_le_holLight`, `holala_maxDepDepth_lt_holLight`, and
  `holala_edgeCount_lt_holLight`: HOLALA reduces edge count from 14 to 11, halves maximum
  dependency depth from 4 to 2, and never increases any connective's depth.
-/

public section

namespace Papers.arxiv_2412_20973

/-- Extract the connective dependency digraph directly from a partial definition table
`defs : Connective → Option HolTerm`: there is a directed edge `u → v` iff `u` is a defined
connective whose defining term syntactically references `v`. -/
def depDigraph (defs : Connective → Option HolTerm) : Digraph Connective where
  Adj u v := ∃ M : HolTerm, defs u = some M ∧ v ∈ M.connectives

/-- Connective dependency digraph of HOL Light (`fg:logicdependency`, left;
`main.tex:1173-1199`). -/
def holLightDepGraph : Digraph Connective :=
  depDigraph holLightDef

/-- Connective dependency digraph of HOLALA (`fg:logicdependency`, right;
`main.tex:1202-1222`). -/
def holalaDepGraph : Digraph Connective :=
  depDigraph holalaDef

/-- Boolean adjacency predicate matching the 14 edges of HOL Light in Figure 1. -/
def holLightAdjBool : Connective → Connective → Bool
  | .top, .eq => true
  | .and, .eq => true
  | .and, .top => true
  | .imp, .and => true
  | .imp, .eq => true
  | .forall_, .eq => true
  | .forall_, .top => true
  | .exists_, .imp => true
  | .exists_, .forall_ => true
  | .or, .imp => true
  | .or, .forall_ => true
  | .bot, .forall_ => true
  | .not, .bot => true
  | .not, .imp => true
  | _, _ => false

/-- Boolean adjacency predicate matching the 11 edges of HOLALA in Figure 1. -/
def holalaAdjBool : Connective → Connective → Bool
  | .top, .forall_ => true
  | .top, .imp => true
  | .or, .forall_ => true
  | .or, .imp => true
  | .and, .imp => true
  | .and, .forall_ => true
  | .exists_, .imp => true
  | .exists_, .forall_ => true
  | .bot, .forall_ => true
  | .not, .imp => true
  | .not, .bot => true
  | _, _ => false

/-- Equivalence between `holLightDepGraph.Adj` and its boolean decision procedure. -/
theorem holLightDepGraph_adj_iff_bool (u v : Connective) :
    holLightDepGraph.Adj u v ↔ holLightAdjBool u v = true := by
  cases u <;> cases v <;>
    simp [holLightDepGraph, depDigraph, holLightAdjBool]

/-- Equivalence between `holalaDepGraph.Adj` and its boolean decision procedure. -/
theorem holalaDepGraph_adj_iff_bool (u v : Connective) :
    holalaDepGraph.Adj u v ↔ holalaAdjBool u v = true := by
  cases u <;> cases v <;>
    simp [holalaDepGraph, depDigraph, holalaAdjBool]

/-- Decidable adjacency for `holLightDepGraph`. -/
instance instDecidableRelHolLightDepGraph : DecidableRel holLightDepGraph.Adj := fun u v ↦
  decidable_of_iff (holLightAdjBool u v = true) (holLightDepGraph_adj_iff_bool u v).symm

/-- Decidable adjacency for `holalaDepGraph`. -/
instance instDecidableRelHolalaDepGraph : DecidableRel holalaDepGraph.Adj := fun u v ↦
  decidable_of_iff (holalaAdjBool u v = true) (holalaDepGraph_adj_iff_bool u v).symm

/-- Exact 14-edge characterization of the HOL Light dependency graph in Figure 1
(`fg:logicdependency`, `main.tex:1186-1199`). -/
theorem holLightDepGraph_adj_iff (u v : Connective) :
    holLightDepGraph.Adj u v ↔
      (u = .top ∧ v = .eq) ∨
      (u = .and ∧ v = .eq) ∨
      (u = .and ∧ v = .top) ∨
      (u = .imp ∧ v = .and) ∨
      (u = .imp ∧ v = .eq) ∨
      (u = .forall_ ∧ v = .eq) ∨
      (u = .forall_ ∧ v = .top) ∨
      (u = .exists_ ∧ v = .imp) ∨
      (u = .exists_ ∧ v = .forall_) ∨
      (u = .or ∧ v = .imp) ∨
      (u = .or ∧ v = .forall_) ∨
      (u = .bot ∧ v = .forall_) ∨
      (u = .not ∧ v = .bot) ∨
      (u = .not ∧ v = .imp) := by
  rw [holLightDepGraph_adj_iff_bool]
  cases u <;> cases v <;> decide

/-- Exact 11-edge characterization of the HOLALA dependency graph in Figure 1
(`fg:logicdependency`, `main.tex:1212-1222`). -/
theorem holalaDepGraph_adj_iff (u v : Connective) :
    holalaDepGraph.Adj u v ↔
      (u = .top ∧ v = .forall_) ∨
      (u = .top ∧ v = .imp) ∨
      (u = .or ∧ v = .forall_) ∨
      (u = .or ∧ v = .imp) ∨
      (u = .and ∧ v = .imp) ∨
      (u = .and ∧ v = .forall_) ∨
      (u = .exists_ ∧ v = .imp) ∨
      (u = .exists_ ∧ v = .forall_) ∨
      (u = .bot ∧ v = .forall_) ∨
      (u = .not ∧ v = .imp) ∨
      (u = .not ∧ v = .bot) := by
  rw [holalaDepGraph_adj_iff_bool]
  cases u <;> cases v <;> decide

/-- Directed walk of length `n` from `u` to `v` in a `Digraph`. -/
inductive DirectedPath {V : Type*} (G : Digraph V) : V → V → Nat → Prop where
  /-- Length-0 trivial path at a vertex. -/
  | nil (u : V) : DirectedPath G u u 0
  /-- Prepend a single directed edge `u → w` to a length-`n` path `w ⇝ v`. -/
  | cons {u w v : V} {n : Nat} : G.Adj u w → DirectedPath G w v n → DirectedPath G u v (n + 1)

/-- A digraph is acyclic (a DAG) if it has no nonempty closed directed walk. -/
def IsAcyclic {V : Type*} (G : Digraph V) : Prop :=
  ∀ (u : V) (n : Nat), 0 < n → ¬ DirectedPath G u u n

/-- `d` is the exact maximum length of a directed path starting at vertex `u` in `G`. -/
def HasMaxDepth {V : Type*} (G : Digraph V) (u : V) (d : Nat) : Prop :=
  (∃ v : V, DirectedPath G u v d) ∧ (∀ (v : V) (n : Nat), DirectedPath G u v n → n ≤ d)

/-- Any function that strictly decreases along every directed edge bounds all path lengths
and implies acyclicity. -/
theorem directedPath_le_of_rank {V : Type*} {G : Digraph V} (r : V → Nat)
    (hstep : ∀ u v, G.Adj u v → r v + 1 ≤ r u) {u v : V} {n : Nat}
    (hp : DirectedPath G u v n) : r v + n ≤ r u := by
  induction hp with
  | nil _ => exact Nat.le_refl _
  | cons hadj _ ih =>
    have h1 := hstep _ _ hadj
    omega

theorem isAcyclic_of_rank {V : Type*} {G : Digraph V} (r : V → Nat)
    (hstep : ∀ u v, G.Adj u v → r v + 1 ≤ r u) : IsAcyclic G := by
  intro u n hn hp
  have hle := directedPath_le_of_rank r hstep hp
  omega

/-- Exact longest-path dependency depth of each connective in HOL Light. -/
def holLightDepDepth : Connective → Nat
  | .eq => 0
  | .top => 1
  | .and => 2
  | .forall_ => 2
  | .imp => 3
  | .bot => 3
  | .exists_ => 4
  | .or => 4
  | .not => 4

/-- Exact longest-path dependency depth of each connective in HOLALA. -/
def holalaDepDepth : Connective → Nat
  | .eq => 0
  | .imp => 0
  | .forall_ => 0
  | .top => 1
  | .and => 1
  | .or => 1
  | .exists_ => 1
  | .bot => 1
  | .not => 2

private theorem holLightDepDepth_step (u v : Connective) (h : holLightDepGraph.Adj u v) :
    holLightDepDepth v + 1 ≤ holLightDepDepth u := by
  rw [holLightDepGraph_adj_iff_bool] at h
  cases u <;> cases v <;> simp_all [holLightAdjBool, holLightDepDepth]

private theorem holalaDepDepth_step (u v : Connective) (h : holalaDepGraph.Adj u v) :
    holalaDepDepth v + 1 ≤ holalaDepDepth u := by
  rw [holalaDepGraph_adj_iff_bool] at h
  cases u <;> cases v <;> simp_all [holalaAdjBool, holalaDepDepth]

/-- The HOL Light connective dependency graph is acyclic (a DAG). -/
theorem holLightDepGraph_isAcyclic : IsAcyclic holLightDepGraph :=
  isAcyclic_of_rank holLightDepDepth holLightDepDepth_step

/-- The HOLALA connective dependency graph is acyclic (a DAG). -/
theorem holalaDepGraph_isAcyclic : IsAcyclic holalaDepGraph :=
  isAcyclic_of_rank holalaDepDepth holalaDepDepth_step

private theorem holLightDepGraph_exists_path (u : Connective) :
    ∃ v : Connective, DirectedPath holLightDepGraph u v (holLightDepDepth u) := by
  have hte : holLightDepGraph.Adj .top .eq := (holLightDepGraph_adj_iff_bool .top .eq).mpr rfl
  have hat : holLightDepGraph.Adj .and .top := (holLightDepGraph_adj_iff_bool .and .top).mpr rfl
  have hft : holLightDepGraph.Adj .forall_ .top :=
    (holLightDepGraph_adj_iff_bool .forall_ .top).mpr rfl
  have hia : holLightDepGraph.Adj .imp .and := (holLightDepGraph_adj_iff_bool .imp .and).mpr rfl
  have hbf : holLightDepGraph.Adj .bot .forall_ :=
    (holLightDepGraph_adj_iff_bool .bot .forall_).mpr rfl
  have hei : holLightDepGraph.Adj .exists_ .imp :=
    (holLightDepGraph_adj_iff_bool .exists_ .imp).mpr rfl
  have hoi : holLightDepGraph.Adj .or .imp := (holLightDepGraph_adj_iff_bool .or .imp).mpr rfl
  have hni : holLightDepGraph.Adj .not .imp := (holLightDepGraph_adj_iff_bool .not .imp).mpr rfl
  cases u
  · exact ⟨.eq, .nil Connective.eq⟩
  · exact ⟨.eq, .cons hte (.nil Connective.eq)⟩
  · exact ⟨.eq, .cons hat (.cons hte (.nil Connective.eq))⟩
  · exact ⟨.eq, .cons hia (.cons hat (.cons hte (.nil Connective.eq)))⟩
  · exact ⟨.eq, .cons hft (.cons hte (.nil Connective.eq))⟩
  · exact ⟨.eq, .cons hbf (.cons hft (.cons hte (.nil Connective.eq)))⟩
  · exact ⟨.eq, .cons hoi (.cons hia (.cons hat (.cons hte (.nil Connective.eq))))⟩
  · exact ⟨.eq, .cons hei (.cons hia (.cons hat (.cons hte (.nil Connective.eq))))⟩
  · exact ⟨.eq, .cons hni (.cons hia (.cons hat (.cons hte (.nil Connective.eq))))⟩

private theorem holalaDepGraph_exists_path (u : Connective) :
    ∃ v : Connective, DirectedPath holalaDepGraph u v (holalaDepDepth u) := by
  have htf : holalaDepGraph.Adj .top .forall_ :=
    (holalaDepGraph_adj_iff_bool .top .forall_).mpr rfl
  have haf : holalaDepGraph.Adj .and .forall_ :=
    (holalaDepGraph_adj_iff_bool .and .forall_).mpr rfl
  have hof : holalaDepGraph.Adj .or .forall_ :=
    (holalaDepGraph_adj_iff_bool .or .forall_).mpr rfl
  have hef : holalaDepGraph.Adj .exists_ .forall_ :=
    (holalaDepGraph_adj_iff_bool .exists_ .forall_).mpr rfl
  have hbf : holalaDepGraph.Adj .bot .forall_ :=
    (holalaDepGraph_adj_iff_bool .bot .forall_).mpr rfl
  have hnb : holalaDepGraph.Adj .not .bot :=
    (holalaDepGraph_adj_iff_bool .not .bot).mpr rfl
  cases u
  · exact ⟨.eq, .nil Connective.eq⟩
  · exact ⟨.forall_, .cons htf (.nil Connective.forall_)⟩
  · exact ⟨.forall_, .cons haf (.nil Connective.forall_)⟩
  · exact ⟨.imp, .nil Connective.imp⟩
  · exact ⟨.forall_, .nil Connective.forall_⟩
  · exact ⟨.forall_, .cons hbf (.nil Connective.forall_)⟩
  · exact ⟨.forall_, .cons hof (.nil Connective.forall_)⟩
  · exact ⟨.forall_, .cons hef (.nil Connective.forall_)⟩
  · exact ⟨.forall_, .cons hnb (.cons hbf (.nil Connective.forall_))⟩

/-- Exact longest-path dependency depth for every connective in HOL Light (`fg:logicdependency`). -/
theorem holLightDepGraph_hasMaxDepth (u : Connective) :
    HasMaxDepth holLightDepGraph u (holLightDepDepth u) :=
  ⟨holLightDepGraph_exists_path u, fun _ _ hp ↦ by
    have hle := directedPath_le_of_rank holLightDepDepth holLightDepDepth_step hp
    omega⟩

/-- Exact longest-path dependency depth for every connective in HOLALA (`fg:logicdependency`). -/
theorem holalaDepGraph_hasMaxDepth (u : Connective) :
    HasMaxDepth holalaDepGraph u (holalaDepDepth u) :=
  ⟨holalaDepGraph_exists_path u, fun _ _ hp ↦ by
    have hle := directedPath_le_of_rank holalaDepDepth holalaDepDepth_step hp
    omega⟩

/-- Every connective has weakly smaller dependency depth in HOLALA than in HOL Light
(`main.tex:1285, 1291`). -/
theorem holala_depDepth_le_holLight (u : Connective) :
    holalaDepDepth u ≤ holLightDepDepth u := by
  cases u <;> decide

/-- Seven of the nine connectives (`∧, →, ∀, ⊥, ∨, ∃, ¬`) have strictly smaller dependency depth
in HOLALA than in HOL Light. -/
theorem holala_depDepth_lt_holLight {u : Connective} (h : u ≠ .eq ∧ u ≠ .top) :
    holalaDepDepth u < holLightDepDepth u := by
  cases u <;> simp_all [holalaDepDepth, holLightDepDepth]

/-- Maximum directed-path depth across all connectives in HOL Light is `4`. -/
theorem holLight_maxDepDepth :
    (∃ u v : Connective, DirectedPath holLightDepGraph u v 4) ∧
    (∀ (u v : Connective) (n : Nat), DirectedPath holLightDepGraph u v n → n ≤ 4) := by
  constructor
  · obtain ⟨v, hp⟩ := (holLightDepGraph_hasMaxDepth .not).1
    exact ⟨.not, v, hp⟩
  · intro u v n hp
    have h1 := (holLightDepGraph_hasMaxDepth u).2 v n hp
    have h2 : holLightDepDepth u ≤ 4 := by cases u <;> decide
    omega

/-- Maximum directed-path depth across all connectives in HOLALA is `2`. -/
theorem holala_maxDepDepth :
    (∃ u v : Connective, DirectedPath holalaDepGraph u v 2) ∧
    (∀ (u v : Connective) (n : Nat), DirectedPath holalaDepGraph u v n → n ≤ 2) := by
  constructor
  · obtain ⟨v, hp⟩ := (holalaDepGraph_hasMaxDepth .not).1
    exact ⟨.not, v, hp⟩
  · intro u v n hp
    have h1 := (holalaDepGraph_hasMaxDepth u).2 v n hp
    have h2 : holalaDepDepth u ≤ 2 := by cases u <;> decide
    omega

/-- Directed edge count of a finite decidable `Digraph`. -/
def edgeCount {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] : Nat :=
  ((Finset.univ ×ˢ (Finset.univ : Finset V)).filter fun p ↦ G.Adj p.1 p.2).card

/-- HOL Light's connective dependency graph in Figure 1 has 14 directed edges. -/
theorem holLight_edgeCount : edgeCount holLightDepGraph = 14 := by
  rw [edgeCount, Connective.univ_eq]
  have h :
      (({.eq, .top, .and, .imp, .forall_, .bot, .or, .exists_, .not} ×ˢ
        ({.eq, .top, .and, .imp, .forall_, .bot, .or, .exists_, .not} : Finset Connective)).filter
        fun p ↦ holLightDepGraph.Adj p.1 p.2) =
      {(.top, .eq), (.and, .eq), (.and, .top), (.imp, .and), (.imp, .eq),
       (.forall_, .eq), (.forall_, .top), (.exists_, .imp), (.exists_, .forall_),
       (.or, .imp), (.or, .forall_), (.bot, .forall_), (.not, .bot), (.not, .imp)} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      holLightDepGraph_adj_iff_bool]
    cases u <;> cases v <;> decide
  rw [h]
  decide

/-- HOLALA's connective dependency graph in Figure 1 has 11 directed edges. -/
theorem holala_edgeCount : edgeCount holalaDepGraph = 11 := by
  rw [edgeCount, Connective.univ_eq]
  have h :
      (({.eq, .top, .and, .imp, .forall_, .bot, .or, .exists_, .not} ×ˢ
        ({.eq, .top, .and, .imp, .forall_, .bot, .or, .exists_, .not} : Finset Connective)).filter
        fun p ↦ holalaDepGraph.Adj p.1 p.2) =
      {(.top, .forall_), (.top, .imp), (.or, .forall_), (.or, .imp),
       (.and, .imp), (.and, .forall_), (.exists_, .imp), (.exists_, .forall_),
       (.bot, .forall_), (.not, .imp), (.not, .bot)} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      holalaDepGraph_adj_iff_bool]
    cases u <;> cases v <;> decide
  rw [h]
  decide

/-- HOLALA strictly reduces the number of connective dependency edges (`11 < 14`). -/
theorem holala_edgeCount_lt_holLight :
    edgeCount holalaDepGraph < edgeCount holLightDepGraph := by
  rw [holala_edgeCount, holLight_edgeCount]
  omega

end Papers.arxiv_2412_20973
