module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Bökler, Markus Chimani, Henning
   Jasper, Mirko H. Wagner, "Exact Minimum Weight Spanners via Column Generation",
   arXiv:2406.19164 (v1), https://arxiv.org/abs/2406.19164v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2406_19164.PathFormulation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arc-Based Multicommodity Flow Formulation and Exactness

Formalization of the arc-based multicommodity flow ILP `(AB)`, variable fixing rules,
Kirchhoff/stretch decompositions of simple paths, single-commodity orientation/automorphism
symmetries, and exactness for minimum-weight spanners under standard Lean axioms:

1. **Directed walk traversal and indicators**: `dirEdgeInWalk`, `walkArcIndicator`,
   `walk_kirchhoff_ind`, `walk_outflow_le_ind`, and `abFlowStretch_walk_indicator`.
2. **Arc-based formulation `(AB)`**: `abFlowStretch`, `IsABFractionalFeasible`,
   `IsABIntegralFeasible`, `IsABUnreachableFixed`, `IsABMandatoryEdgeDir`, `IsABCommodityFlow`,
   and `IsABCommodityUnreachableFixed`.
3. **Exactness and variable fixing**: `exists_isABIntegralFeasible_iff_isWeightedMultSpanner`,
   `ab_adjTerminalPairs_eq_allTerminalPairs`, `ab_opt_eq_totalEdgeWeight_of_isMinWeightSpanner`,
   `ab_unreachable_fixing_sound`, and `ab_mandatory_var_fixing`.
4. **Single-commodity symmetries and path-combination constructors**:
   `isABFractionalFeasible_of_commodityFlows`, `IsABCommodityFlow.reverse`,
   `IsABCommodityUnreachableFixed.reverse`, `isABFractionalFeasible_orient_iff`,
   `IsABCommodityFlow.map_iso`, `IsABCommodityUnreachableFixed.map_iso`,
   `isABCommodityFlow_convexCombPaths`, and `isABCommodityUnreachableFixed_convexCombPaths`.

## Source correspondence

Formalizes the `(AB)` model and preprocessing rules in Section 4 (lines 364–399) of
`paper.tex` (`arXiv:2406.19164v1`).

## Formalization Notes

None for the general `(AB)` formulation and exactness theorems in this module; see
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2406_19164

open SimpleGraph

variable {V : Type*}

/-! ### Directed edge membership on walks, indicators, and `(AB)` formulation -/

section ArcDefinitions

/-- `dirEdgeInWalk i j p` holds when walk `p` traverses the directed arc `(i, j)`. -/
def dirEdgeInWalk {G : SimpleGraph V} (i j : V) {a b : V} (p : G.Walk a b) : Prop :=
  ∃ h : G.Adj i j, ⟨(i, j), h⟩ ∈ p.darts

/-- Definitional expansion of `dirEdgeInWalk`. -/
lemma dirEdgeInWalk_def {G : SimpleGraph V} (i j : V) {a b : V} (p : G.Walk a b) :
    dirEdgeInWalk i j p = ∃ h : G.Adj i j, ⟨(i, j), h⟩ ∈ p.darts := rfl

/-- `dirEdgeInWalk` never holds on the empty walk `Walk.nil`. -/
@[simp]
lemma dirEdgeInWalk_nil {G : SimpleGraph V} (i j u : V) :
    ¬ dirEdgeInWalk i j (Walk.nil : G.Walk u u) := by
  rintro ⟨_, hd⟩
  simp at hd

/-- Characterization of `dirEdgeInWalk` on `Walk.cons`. -/
@[simp, grind =]
lemma dirEdgeInWalk_cons {G : SimpleGraph V} (i j : V) {u v w : V} (h : G.Adj u v)
    (q : G.Walk v w) :
    dirEdgeInWalk i j (Walk.cons h q) ↔ (u = i ∧ v = j) ∨ dirEdgeInWalk i j q := by
  simp only [dirEdgeInWalk_def, Walk.darts_cons, List.mem_cons]
  constructor
  · rintro ⟨hadj, heq | hd⟩
    · have hfst : i = u := by simpa using congrArg (fun d : G.Dart ↦ d.fst) heq
      have hsnd : j = v := by simpa using congrArg (fun d : G.Dart ↦ d.snd) heq
      exact Or.inl ⟨hfst.symm, hsnd.symm⟩
    · exact Or.inr ⟨hadj, hd⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hadj, hd⟩)
    · exact ⟨h, Or.inl rfl⟩
    · exact ⟨hadj, Or.inr hd⟩

/-- A directed arc `(i, j)` appearing in a walk `p` induces an undirected edge `s(i, j)` in
`p.edges`. -/
lemma dirEdgeInWalk_mem_edges {G : SimpleGraph V} {i j : V} {a b : V} {p : G.Walk a b}
    (h : dirEdgeInWalk i j p) : s(i, j) ∈ p.edges := by
  obtain ⟨_, hd⟩ := h
  rw [Walk.edges_eq_map_darts]
  exact List.mem_map_of_mem hd

/-- Characterization of undirected edge membership in `p.edges` via `dirEdgeInWalk`. -/
lemma mem_edges_iff_dirEdgeInWalk {G : SimpleGraph V} {i j : V} {a b : V} (p : G.Walk a b) :
    s(i, j) ∈ p.edges ↔ dirEdgeInWalk i j p ∨ dirEdgeInWalk j i p := by
  induction p with
  | nil => simp
  | @cons u v w huv q ih =>
    rw [Walk.edges_cons, List.mem_cons, ih, dirEdgeInWalk_cons, dirEdgeInWalk_cons,
      Sym2.eq_iff]
    tauto

/-- On any trail `p` (in particular, any simple path), an edge cannot be traversed in both
directions `(i, j)` and `(j, i)`. -/
lemma not_both_dirEdgeInWalk_of_isTrail {G : SimpleGraph V} {i j : V} {a b : V}
    {p : G.Walk a b} (ht : p.IsTrail) :
    ¬ (dirEdgeInWalk i j p ∧ dirEdgeInWalk j i p) := by
  rintro ⟨⟨h1, hd1⟩, ⟨h2, hd2⟩⟩
  have hne : (⟨(i, j), h1⟩ : G.Dart) ≠ ⟨(j, i), h2⟩ := by
    intro heq
    have hfst : i = j := congrArg (fun d : G.Dart ↦ d.fst) heq
    exact G.ne_of_adj h1 hfst
  have hnodup : p.edges.Nodup := ht.edges_nodup
  rw [Walk.edges_eq_map_darts] at hnodup
  have hinj := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hnodup)).mp hnodup
  exact hne (hinj ⟨(i, j), h1⟩ hd1 ⟨(j, i), h2⟩ hd2 (by simp [Dart.edge, Sym2.eq_swap]))

/-- Bypassing cycles in a walk preserves a subset of directed arcs. -/
lemma dirEdgeInWalk_bypass {G : SimpleGraph V} [DecidableEq V] {i j : V} {a b : V}
    {q : G.Walk a b} (h : dirEdgeInWalk i j q.bypass) : dirEdgeInWalk i j q := by
  obtain ⟨hadj, hd⟩ := h
  exact ⟨hadj, q.darts_bypass_subset_darts hd⟩

/-- Directed-arc indicator for a walk `p`: `1` if `p` traverses `(i, j)` and `0` otherwise. -/
noncomputable def walkArcIndicator {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (i j : V) : ℝ := by
  classical exact if dirEdgeInWalk i j p then 1 else 0

/-- Definitional expansion of `walkArcIndicator`. -/
lemma walkArcIndicator_def {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (i j : V) :
    walkArcIndicator p i j = by classical exact if dirEdgeInWalk i j p then 1 else 0 := rfl

/-- Evaluation of `walkArcIndicator` when `p` traverses `(i, j)`. -/
lemma walkArcIndicator_of_pos {G : SimpleGraph V} {a b : V} {p : G.Walk a b} {i j : V}
    (h : dirEdgeInWalk i j p) : walkArcIndicator p i j = 1 := by
  classical
  change (if dirEdgeInWalk i j p then (1 : ℝ) else 0) = 1
  exact ite_eq_left h

/-- Evaluation of `walkArcIndicator` when `p` does not traverse `(i, j)`. -/
lemma walkArcIndicator_of_neg {G : SimpleGraph V} {a b : V} {p : G.Walk a b} {i j : V}
    (h : ¬ dirEdgeInWalk i j p) : walkArcIndicator p i j = 0 := by
  classical
  change (if dirEdgeInWalk i j p then (1 : ℝ) else 0) = 0
  exact ite_eq_right h

@[simp]
lemma walkArcIndicator_nil {G : SimpleGraph V} (u i j : V) :
    walkArcIndicator (Walk.nil : G.Walk u u) i j = 0 :=
  walkArcIndicator_of_neg (dirEdgeInWalk_nil i j u)

lemma walkArcIndicator_nonneg {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (i j : V) :
    0 ≤ walkArcIndicator p i j := by
  by_cases h : dirEdgeInWalk i j p
  · simp [walkArcIndicator_of_pos h]
  · simp [walkArcIndicator_of_neg h]

lemma walkArcIndicator_le_one {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (i j : V) :
    walkArcIndicator p i j ≤ 1 := by
  by_cases h : dirEdgeInWalk i j p
  · simp [walkArcIndicator_of_pos h]
  · simp [walkArcIndicator_of_neg h]

/-- For a trail `p`, the symmetric indicator sum `walkArcIndicator p i j + walkArcIndicator p j i`
equals `1` if `s(i, j) ∈ p.edges`. -/
lemma walkArcIndicator_add_symm_of_mem {G : SimpleGraph V} {a b : V} {p : G.Walk a b}
    (ht : p.IsTrail) {i j : V} (hmem : s(i, j) ∈ p.edges) :
    walkArcIndicator p i j + walkArcIndicator p j i = 1 := by
  rcases (mem_edges_iff_dirEdgeInWalk p).mp hmem with h1 | h2
  · have h2 : ¬ dirEdgeInWalk j i p := fun h ↦ not_both_dirEdgeInWalk_of_isTrail ht ⟨h1, h⟩
    rw [walkArcIndicator_of_pos h1, walkArcIndicator_of_neg h2, add_zero]
  · have h1 : ¬ dirEdgeInWalk i j p := fun h ↦ not_both_dirEdgeInWalk_of_isTrail ht ⟨h, h2⟩
    rw [walkArcIndicator_of_neg h1, walkArcIndicator_of_pos h2, zero_add]

/-- When `s(i, j) ∉ p.edges`, both directed indicators vanish. -/
lemma walkArcIndicator_add_symm_of_notMem {G : SimpleGraph V} {a b : V} {p : G.Walk a b}
    {i j : V} (hnot : s(i, j) ∉ p.edges) :
    walkArcIndicator p i j + walkArcIndicator p j i = 0 := by
  have hdisj : ¬ (dirEdgeInWalk i j p ∨ dirEdgeInWalk j i p) :=
    fun h ↦ hnot ((mem_edges_iff_dirEdgeInWalk p).mpr h)
  push Not at hdisj
  rw [walkArcIndicator_of_neg hdisj.1, walkArcIndicator_of_neg hdisj.2, add_zero]

private lemma weightedDist_cons_le {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {a c i : V} (hac : G.Adj a c)
    (hreach : G.Reachable c i) :
    G.weightedDist w a i ≤ w a c + G.weightedDist w c i := by
  obtain ⟨r₀⟩ := hreach
  have hne_ci : {r : ℝ | ∃ q : G.Walk c i, q.weight w = r}.Nonempty :=
    ⟨r₀.weight w, r₀, rfl⟩
  have hstep : G.weightedDist w a i - w a c ≤ G.weightedDist w c i := by
    refine le_csInf hne_ci ?_
    rintro _ ⟨q, rfl⟩
    have hle := weightedDist_le_weight hw (Walk.cons hac q)
    rw [Walk.weight_cons] at hle
    linarith
  linarith

/-- Start-vertex reachability from a walk traversing `(i, j)`. -/
lemma reachable_of_dirEdgeInWalk {G : SimpleGraph V} {i j : V} :
    ∀ {a b : V} (p : G.Walk a b), dirEdgeInWalk i j p → G.Reachable a i
  | a, _, .nil, h => False.elim ((dirEdgeInWalk_nil i j a) h)
  | a, b, .cons (v := c) hac q, h => by
    rw [dirEdgeInWalk_cons] at h
    rcases h with ⟨rfl, rfl⟩ | hq
    · exact Reachable.refl a
    · exact hac.reachable.trans (reachable_of_dirEdgeInWalk q hq)

/-- Target-vertex reachability from a walk traversing `(i, j)`. -/
lemma reachable_snd_of_dirEdgeInWalk {G : SimpleGraph V} {i j : V} :
    ∀ {a b : V} (p : G.Walk a b), dirEdgeInWalk i j p → G.Reachable j b
  | a, _, .nil, h => False.elim ((dirEdgeInWalk_nil i j a) h)
  | _, _, .cons _ q, h => by
    rw [dirEdgeInWalk_cons] at h
    rcases h with ⟨rfl, rfl⟩ | hq
    · exact ⟨q⟩
    · exact reachable_snd_of_dirEdgeInWalk q hq

/-- Any walk traversing `(i, j)` decomposes at weight at least `d_G(a, i) + w i j + d_G(j, b)`
under nonnegative edge weights. -/
lemma weightedDist_add_weight_add_weightedDist_le_of_dirEdgeInWalk
    {G : SimpleGraph V} {w : V → V → ℝ} (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y)
    {i j : V} :
    ∀ {a b : V} (p : G.Walk a b), dirEdgeInWalk i j p →
      G.weightedDist w a i + w i j + G.weightedDist w j b ≤ p.weight w
  | a, _, .nil, h => False.elim ((dirEdgeInWalk_nil i j a) h)
  | a, b, .cons (v := c) hac q, h => by
    rw [dirEdgeInWalk_cons] at h
    rcases h with ⟨rfl, rfl⟩ | hq
    · have ha : G.weightedDist w a a = 0 := weightedDist_self hw a
      have hqb : G.weightedDist w c b ≤ q.weight w := weightedDist_le_weight hw q
      rw [Walk.weight_cons, ha, zero_add]
      linarith
    · have ih := weightedDist_add_weight_add_weightedDist_le_of_dirEdgeInWalk hw q hq
      have hreach : G.Reachable c i := reachable_of_dirEdgeInWalk q hq
      have htri := weightedDist_cons_le hw hac hreach
      rw [Walk.weight_cons]
      linarith

/-- Total stretch weight `\sum_{\{i,j\} \in E} w_{i,j} (f^k_{i,j} + f^k_{j,i})` of commodity flow
`f k` in `(AB)`. -/
def abFlowStretch (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x)
    (f : Sym2 V → V → V → ℝ) (k : Sym2 V) : ℝ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j ↦ w i j * (f k i j + f k j i),
    fun i j ↦ by simp only [hw i j, add_comm]⟩ e

/-- Definitional expansion of `abFlowStretch`. -/
lemma abFlowStretch_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x)
    (f : Sym2 V → V → V → ℝ) (k : Sym2 V) :
    abFlowStretch G w hw f k =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j ↦ w i j * (f k i j + f k j i),
        fun i j ↦ by simp only [hw i j, add_comm]⟩ e := rfl

/-- Fractional LP relaxation feasibility for the arc-based multicommodity flow formulation `(AB)`.
Includes box bounds `x, f ∈ [0, 1]`, Kirchhoff flow conservation, edge-arc coupling, stretch
constraint, and the strengthened outflow bound `≤ 1_{i ≠ v}`. -/
def IsABFractionalFeasible (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (α : ℝ)
    (K : Finset (Sym2 V)) (x : Sym2 V → ℝ) (f : Sym2 V → V → V → ℝ) : Prop :=
  (∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1) ∧
  (∀ k ∈ K, ∀ i j : V, G.Adj i j → 0 ≤ f k i j ∧ f k i j ≤ 1) ∧
  (∀ k ∈ K, ∀ i : V,
    (∑ j ∈ G.neighborFinset i, (f k i j - f k j i)) =
      (if i = k.out.1 then (1 : ℝ) else 0) - (if i = k.out.2 then (1 : ℝ) else 0)) ∧
  (∀ k ∈ K, ∀ i j : V, G.Adj i j → f k i j + f k j i ≤ x s(i, j)) ∧
  (∀ k ∈ K, abFlowStretch G w hw f k ≤ α * G.weightedDist w k.out.1 k.out.2) ∧
  (∀ k ∈ K, ∀ i : V, (∑ j ∈ G.neighborFinset i, f k i j) ≤ if i ≠ k.out.2 then (1 : ℝ) else 0)

/-- Definitional expansion of `IsABFractionalFeasible`. -/
lemma isABFractionalFeasible_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (α : ℝ)
    (K : Finset (Sym2 V)) (x : Sym2 V → ℝ) (f : Sym2 V → V → V → ℝ) :
    IsABFractionalFeasible G w hw α K x f =
      ((∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1) ∧
      (∀ k ∈ K, ∀ i j : V, G.Adj i j → 0 ≤ f k i j ∧ f k i j ≤ 1) ∧
      (∀ k ∈ K, ∀ i : V,
        (∑ j ∈ G.neighborFinset i, (f k i j - f k j i)) =
          (if i = k.out.1 then (1 : ℝ) else 0) - (if i = k.out.2 then (1 : ℝ) else 0)) ∧
      (∀ k ∈ K, ∀ i j : V, G.Adj i j → f k i j + f k j i ≤ x s(i, j)) ∧
      (∀ k ∈ K, abFlowStretch G w hw f k ≤ α * G.weightedDist w k.out.1 k.out.2) ∧
      (∀ k ∈ K, ∀ i : V,
        (∑ j ∈ G.neighborFinset i, f k i j) ≤ if i ≠ k.out.2 then (1 : ℝ) else 0)) := rfl

/-- Logical characterization of `IsABFractionalFeasible`. -/
lemma isABFractionalFeasible_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (α : ℝ)
    (K : Finset (Sym2 V)) (x : Sym2 V → ℝ) (f : Sym2 V → V → V → ℝ) :
    IsABFractionalFeasible G w hw α K x f ↔
      (∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1) ∧
      (∀ k ∈ K, ∀ i j : V, G.Adj i j → 0 ≤ f k i j ∧ f k i j ≤ 1) ∧
      (∀ k ∈ K, ∀ i : V,
        (∑ j ∈ G.neighborFinset i, (f k i j - f k j i)) =
          (if i = k.out.1 then (1 : ℝ) else 0) - (if i = k.out.2 then (1 : ℝ) else 0)) ∧
      (∀ k ∈ K, ∀ i j : V, G.Adj i j → f k i j + f k j i ≤ x s(i, j)) ∧
      (∀ k ∈ K, abFlowStretch G w hw f k ≤ α * G.weightedDist w k.out.1 k.out.2) ∧
      (∀ k ∈ K, ∀ i : V,
        (∑ j ∈ G.neighborFinset i, f k i j) ≤ if i ≠ k.out.2 then (1 : ℝ) else 0) := Iff.rfl

/-- Integral feasibility for the arc-based multicommodity flow ILP `(AB)`. -/
def IsABIntegralFeasible (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (α : ℝ)
    (K : Finset (Sym2 V)) (x : Sym2 V → ℝ) (f : Sym2 V → V → V → ℝ) : Prop :=
  IsABFractionalFeasible G w hw α K x f ∧
  (∀ e ∈ G.edgeFinset, x e = 0 ∨ x e = 1) ∧
  (∀ k ∈ K, ∀ i j : V, G.Adj i j → f k i j = 0 ∨ f k i j = 1)

/-- Definitional expansion of `IsABIntegralFeasible`. -/
lemma isABIntegralFeasible_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (α : ℝ)
    (K : Finset (Sym2 V)) (x : Sym2 V → ℝ) (f : Sym2 V → V → V → ℝ) :
    IsABIntegralFeasible G w hw α K x f =
      (IsABFractionalFeasible G w hw α K x f ∧
      (∀ e ∈ G.edgeFinset, x e = 0 ∨ x e = 1) ∧
      (∀ k ∈ K, ∀ i j : V, G.Adj i j → f k i j = 0 ∨ f k i j = 1)) := rfl

/-- Logical characterization of `IsABIntegralFeasible`. -/
lemma isABIntegralFeasible_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (α : ℝ)
    (K : Finset (Sym2 V)) (x : Sym2 V → ℝ) (f : Sym2 V → V → V → ℝ) :
    IsABIntegralFeasible G w hw α K x f ↔
      IsABFractionalFeasible G w hw α K x f ∧
      (∀ e ∈ G.edgeFinset, x e = 0 ∨ x e = 1) ∧
      (∀ k ∈ K, ∀ i j : V, G.Adj i j → f k i j = 0 ∨ f k i j = 1) := Iff.rfl

/-- **Unreachable variable fixing** for `(AB)`: whenever `d_G(u, i) + w_{i,j} + d_G(j, v) >
α * d_G(u, v)` (including when `i` is unreachable from `u` or `v` is unreachable from `j`, so
the shortest-path distance is `∞`) for `(u, v) = (k.out.1, k.out.2)`, the flow variable `f k i j`
is fixed to `0`. -/
def IsABUnreachableFixed (G : SimpleGraph V) (w : V → V → ℝ) (α : ℝ)
    (K : Finset (Sym2 V)) (f : Sym2 V → V → V → ℝ) : Prop :=
  ∀ k ∈ K, ∀ i j : V, G.Adj i j →
    (¬ G.Reachable k.out.1 i ∨ ¬ G.Reachable j k.out.2 ∨
      G.weightedDist w k.out.1 i + w i j + G.weightedDist w j k.out.2 >
        α * G.weightedDist w k.out.1 k.out.2) →
    f k i j = 0

/-- Definitional expansion of `IsABUnreachableFixed`. -/
lemma isABUnreachableFixed_def (G : SimpleGraph V) (w : V → V → ℝ) (α : ℝ)
    (K : Finset (Sym2 V)) (f : Sym2 V → V → V → ℝ) :
    IsABUnreachableFixed G w α K f =
      (∀ k ∈ K, ∀ i j : V, G.Adj i j →
        (¬ G.Reachable k.out.1 i ∨ ¬ G.Reachable j k.out.2 ∨
          G.weightedDist w k.out.1 i + w i j + G.weightedDist w j k.out.2 >
            α * G.weightedDist w k.out.1 k.out.2) →
        f k i j = 0) := rfl

/-- Logical characterization of `IsABUnreachableFixed`. -/
lemma isABUnreachableFixed_iff (G : SimpleGraph V) (w : V → V → ℝ) (α : ℝ)
    (K : Finset (Sym2 V)) (f : Sym2 V → V → V → ℝ) :
    IsABUnreachableFixed G w α K f ↔
      ∀ k ∈ K, ∀ i j : V, G.Adj i j →
        (¬ G.Reachable k.out.1 i ∨ ¬ G.Reachable j k.out.2 ∨
          G.weightedDist w k.out.1 i + w i j + G.weightedDist w j k.out.2 >
            α * G.weightedDist w k.out.1 k.out.2) →
        f k i j = 0 := Iff.rfl

/-- On a preconnected graph, `IsABUnreachableFixed` reduces to the finite weighted-distance
threshold inequality. -/
lemma isABUnreachableFixed_iff_of_preconnected {G : SimpleGraph V} (hG : G.Preconnected)
    (w : V → V → ℝ) (α : ℝ) (K : Finset (Sym2 V)) (f : Sym2 V → V → V → ℝ) :
    IsABUnreachableFixed G w α K f ↔
      ∀ k ∈ K, ∀ i j : V, G.Adj i j →
        G.weightedDist w k.out.1 i + w i j + G.weightedDist w j k.out.2 >
          α * G.weightedDist w k.out.1 k.out.2 →
        f k i j = 0 := by
  simp [isABUnreachableFixed_iff, hG _ _]

/-- **Mandatory directed edge predicate**: `(i, j)` is mandatory for commodity `k` at stretch `α`
if `G.Adj i j` and every stretch-feasible simple `k.out.1`–`k.out.2`-path traverses `(i, j)`. -/
def IsABMandatoryEdgeDir (G : SimpleGraph V) (w : V → V → ℝ) (α : ℝ)
    (k : Sym2 V) (i j : V) : Prop :=
  G.Adj i j ∧ ∀ p : G.Path k.out.1 k.out.2,
    p.val.weight w ≤ α * G.weightedDist w k.out.1 k.out.2 → dirEdgeInWalk i j p.val

/-- Definitional expansion of `IsABMandatoryEdgeDir`. -/
lemma isABMandatoryEdgeDir_def (G : SimpleGraph V) (w : V → V → ℝ) (α : ℝ)
    (k : Sym2 V) (i j : V) :
    IsABMandatoryEdgeDir G w α k i j =
      (G.Adj i j ∧ ∀ p : G.Path k.out.1 k.out.2,
        p.val.weight w ≤ α * G.weightedDist w k.out.1 k.out.2 →
        dirEdgeInWalk i j p.val) := rfl

/-- Single-commodity fractional `(AB)` unit-flow predicate for routing one unit from `u` to `v`
under edge capacities `x`, symmetric edge weights `w`, and stretch factor `α`. -/
def IsABCommodityFlow (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (α : ℝ) (x : Sym2 V → ℝ)
    (u v : V) (g : V → V → ℝ) : Prop :=
  (∀ i j : V, G.Adj i j → 0 ≤ g i j ∧ g i j ≤ 1) ∧
  (∀ i : V, (∑ j ∈ G.neighborFinset i, (g i j - g j i)) =
    (if i = u then (1 : ℝ) else 0) - (if i = v then (1 : ℝ) else 0)) ∧
  (∀ i j : V, G.Adj i j → g i j + g j i ≤ x s(i, j)) ∧
  (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j ↦ w i j * (g i j + g j i),
    fun i j ↦ by simp only [hw i j, add_comm]⟩ e) ≤ α * G.weightedDist w u v ∧
  (∀ i : V, (∑ j ∈ G.neighborFinset i, g i j) ≤ if i ≠ v then (1 : ℝ) else 0)

/-- Definitional expansion of `IsABCommodityFlow`. -/
lemma isABCommodityFlow_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (α : ℝ) (x : Sym2 V → ℝ)
    (u v : V) (g : V → V → ℝ) :
    IsABCommodityFlow G w hw α x u v g = ((∀ i j : V, G.Adj i j → 0 ≤ g i j ∧ g i j ≤ 1) ∧
      (∀ i : V, (∑ j ∈ G.neighborFinset i, (g i j - g j i)) =
        (if i = u then (1 : ℝ) else 0) - (if i = v then (1 : ℝ) else 0)) ∧
      (∀ i j : V, G.Adj i j → g i j + g j i ≤ x s(i, j)) ∧
      (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j ↦ w i j * (g i j + g j i),
        fun i j ↦ by simp only [hw i j, add_comm]⟩ e) ≤ α * G.weightedDist w u v ∧
      (∀ i : V, (∑ j ∈ G.neighborFinset i, g i j) ≤ if i ≠ v then (1 : ℝ) else 0)) := rfl

/-- Logical characterization of `IsABCommodityFlow`. -/
lemma isABCommodityFlow_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (α : ℝ) (x : Sym2 V → ℝ)
    (u v : V) (g : V → V → ℝ) :
    IsABCommodityFlow G w hw α x u v g ↔ (∀ i j : V, G.Adj i j → 0 ≤ g i j ∧ g i j ≤ 1) ∧
      (∀ i : V, (∑ j ∈ G.neighborFinset i, (g i j - g j i)) =
        (if i = u then (1 : ℝ) else 0) - (if i = v then (1 : ℝ) else 0)) ∧
      (∀ i j : V, G.Adj i j → g i j + g j i ≤ x s(i, j)) ∧
      (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j ↦ w i j * (g i j + g j i),
        fun i j ↦ by simp only [hw i j, add_comm]⟩ e) ≤ α * G.weightedDist w u v ∧
      (∀ i : V, (∑ j ∈ G.neighborFinset i, g i j) ≤ if i ≠ v then (1 : ℝ) else 0) := Iff.rfl

/-- Single-commodity unreachable-arc variable fixing predicate for routing from `u` to `v`. -/
def IsABCommodityUnreachableFixed (G : SimpleGraph V) (w : V → V → ℝ) (α : ℝ)
    (u v : V) (g : V → V → ℝ) : Prop :=
  ∀ i j : V, G.Adj i j →
    (¬ G.Reachable u i ∨ ¬ G.Reachable j v ∨
      G.weightedDist w u i + w i j + G.weightedDist w j v > α * G.weightedDist w u v) →
    g i j = 0

/-- Definitional expansion of `IsABCommodityUnreachableFixed`. -/
lemma isABCommodityUnreachableFixed_def (G : SimpleGraph V) (w : V → V → ℝ) (α : ℝ)
    (u v : V) (g : V → V → ℝ) :
    IsABCommodityUnreachableFixed G w α u v g = (∀ i j : V, G.Adj i j →
      (¬ G.Reachable u i ∨ ¬ G.Reachable j v ∨
        G.weightedDist w u i + w i j + G.weightedDist w j v > α * G.weightedDist w u v) →
      g i j = 0) := rfl

/-- Logical characterization of `IsABCommodityUnreachableFixed`. -/
lemma isABCommodityUnreachableFixed_iff (G : SimpleGraph V) (w : V → V → ℝ) (α : ℝ)
    (u v : V) (g : V → V → ℝ) :
    IsABCommodityUnreachableFixed G w α u v g ↔ ∀ i j : V, G.Adj i j →
      (¬ G.Reachable u i ∨ ¬ G.Reachable j v ∨
        G.weightedDist w u i + w i j + G.weightedDist w j v > α * G.weightedDist w u v) →
      g i j = 0 := Iff.rfl

end ArcDefinitions

/-! ### Path flow helpers, exactness of `(AB)`, and variable fixing -/

section WalkHelpers

private lemma map_walk_darts_weight {G H : SimpleGraph V} (hHG : H ≤ G) (w : V → V → ℝ) :
    ∀ {a b : V} (q : H.Walk a b), (q.map (Hom.ofLE hHG)).weight w = q.weight w
  | _, _, .nil => rfl
  | _, _, .cons _ q => by simp [Walk.map_cons, Walk.weight_cons, map_walk_darts_weight hHG w q]

private lemma lift_walk_of_edges_subset_H {G H : SimpleGraph V} (w : V → V → ℝ) :
    ∀ {a b : V} (q : G.Walk a b), (∀ e ∈ q.edges, e ∈ H.edgeSet) →
      ∃ q' : H.Walk a b, q'.weight w = q.weight w
  | _, _, .nil, _ => ⟨.nil, rfl⟩
  | a, b, .cons (v := c) _ q, hE => by
    have hacH : H.Adj a c := hE s(a, c) (by simp)
    obtain ⟨q', hwt⟩ := lift_walk_of_edges_subset_H w q fun e he ↦ hE e (by simp [he])
    exact ⟨.cons hacH q', by rw [Walk.weight_cons, Walk.weight_cons, hwt]⟩

private lemma pbObjective_indicator_eq_total (G H : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) (hHG : H ≤ G) :
    pbObjective G w hw (fun e ↦ by classical exact if e ∈ H.edgeSet then (1 : ℝ) else 0) =
      H.totalEdgeWeight (Sym2.lift ⟨w, hw⟩) := by
  classical
  rw [pbObjective_def, totalEdgeWeight_eq_sum]
  have hsub : H.edgeFinset ⊆ G.edgeFinset := fun e he ↦
    mem_edgeFinset.mpr (edgeSet_mono hHG (mem_edgeFinset.mp he))
  have hite :
      (∑ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw⟩ e *
          (by classical exact if e ∈ H.edgeSet then (1 : ℝ) else 0)) =
        ∑ e ∈ G.edgeFinset, if e ∈ H.edgeFinset then Sym2.lift ⟨w, hw⟩ e else 0 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : e ∈ H.edgeSet
    · have he' : e ∈ H.edgeFinset := mem_edgeFinset.mpr he
      simp [he, he']
    · have he' : e ∉ H.edgeFinset := fun h ↦ he (mem_edgeFinset.mp h)
      simp [he, he']
  rw [hite, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h ↦ hsub h

private lemma walk_weight_copy {G : SimpleGraph V} (w : V → V → ℝ) {a b a' b' : V}
    (p : G.Walk a b) (ha : a = a') (hb : b = b') :
    (p.copy ha hb).weight w = p.weight w := by
  subst ha hb; rfl

end WalkHelpers

section ArcExactness

variable (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Kirchhoff flow conservation satisfied by the unit flow along any simple path `p`. -/
lemma walk_kirchhoff_ind {a b : V} (p : G.Walk a b) (hp : p.IsPath) (i : V) :
    (∑ j ∈ G.neighborFinset i, (walkArcIndicator p i j - walkArcIndicator p j i)) =
      (if i = a then (1 : ℝ) else 0) - (if i = b then (1 : ℝ) else 0) := by
  induction p with
  | nil => simp
  | @cons u v w huv q ih =>
    have hq : q.IsPath := hp.of_cons
    have hu_not : u ∉ q.support := by
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have ih_q := ih hq
    have huv_ne : u ≠ v := G.ne_of_adj huv
    have h_not_q_u_out : ∀ j, ¬ dirEdgeInWalk u j q := fun j ⟨_, hd⟩ ↦
      hu_not (Walk.dart_fst_mem_support_of_mem_darts q hd)
    have h_not_q_u_in : ∀ j, ¬ dirEdgeInWalk j u q := fun j ⟨_, hd⟩ ↦
      hu_not (Walk.dart_snd_mem_support_of_mem_darts q hd)
    have hsum_split :
        (∑ j ∈ G.neighborFinset i,
          (walkArcIndicator (Walk.cons huv q) i j -
            walkArcIndicator (Walk.cons huv q) j i)) =
        (∑ j ∈ G.neighborFinset i,
          ((if i = u ∧ j = v then (1 : ℝ) else 0) -
            (if j = u ∧ i = v then (1 : ℝ) else 0))) +
        (∑ j ∈ G.neighborFinset i, (walkArcIndicator q i j - walkArcIndicator q j i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h1 : i = u ∧ j = v
      · rcases h1 with ⟨rfl, rfl⟩
        have hc1 : dirEdgeInWalk i j (Walk.cons huv q) :=
          (dirEdgeInWalk_cons i j huv q).mpr (Or.inl ⟨rfl, rfl⟩)
        have hc2 : ¬ dirEdgeInWalk j i (Walk.cons huv q) := by
          rw [dirEdgeInWalk_cons]; rintro (⟨hji, _⟩ | hq')
          · exact huv_ne hji
          · exact h_not_q_u_in j hq'
        rw [walkArcIndicator_of_pos hc1, walkArcIndicator_of_neg hc2,
          walkArcIndicator_of_neg (h_not_q_u_out j),
          walkArcIndicator_of_neg (h_not_q_u_in j)]
        simp [huv_ne]
      · by_cases h2 : j = u ∧ i = v
        · rcases h2 with ⟨rfl, rfl⟩
          have hc1 : ¬ dirEdgeInWalk i j (Walk.cons huv q) := by
            rw [dirEdgeInWalk_cons]; rintro (⟨hij, _⟩ | hq')
            · exact huv_ne hij
            · exact h_not_q_u_in i hq'
          have hc2 : dirEdgeInWalk j i (Walk.cons huv q) :=
            (dirEdgeInWalk_cons j i huv q).mpr (Or.inl ⟨rfl, rfl⟩)
          rw [walkArcIndicator_of_neg hc1, walkArcIndicator_of_pos hc2,
            walkArcIndicator_of_neg (h_not_q_u_in i),
            walkArcIndicator_of_neg (h_not_q_u_out i)]
          simp [huv_ne.symm]
        · have heq1 : walkArcIndicator (Walk.cons huv q) i j = walkArcIndicator q i j := by
            by_cases hq1 : dirEdgeInWalk i j q
            · rw [walkArcIndicator_of_pos hq1,
                walkArcIndicator_of_pos ((dirEdgeInWalk_cons i j huv q).mpr (Or.inr hq1))]
            · have hn : ¬ dirEdgeInWalk i j (Walk.cons huv q) := by
                rw [dirEdgeInWalk_cons]; rintro (⟨rfl, rfl⟩ | h)
                · exact h1 ⟨rfl, rfl⟩
                · exact hq1 h
              rw [walkArcIndicator_of_neg hq1, walkArcIndicator_of_neg hn]
          have heq2 : walkArcIndicator (Walk.cons huv q) j i = walkArcIndicator q j i := by
            by_cases hq2 : dirEdgeInWalk j i q
            · rw [walkArcIndicator_of_pos hq2,
                walkArcIndicator_of_pos ((dirEdgeInWalk_cons j i huv q).mpr (Or.inr hq2))]
            · have hn : ¬ dirEdgeInWalk j i (Walk.cons huv q) := by
                rw [dirEdgeInWalk_cons]; rintro (⟨rfl, rfl⟩ | h)
                · exact h2 ⟨rfl, rfl⟩
                · exact hq2 h
              rw [walkArcIndicator_of_neg hq2, walkArcIndicator_of_neg hn]
          rw [heq1, heq2, ite_eq_right h1, ite_eq_right h2, sub_self, zero_add]
    rw [hsum_split, ih_q]
    by_cases hiu : i = u
    · subst hiu
      have hv_mem : v ∈ G.neighborFinset i := (mem_neighborFinset G i v).mpr huv
      have hterm :
          (∑ j ∈ G.neighborFinset i,
            ((if i = i ∧ j = v then (1 : ℝ) else 0) -
              (if j = i ∧ i = v then (1 : ℝ) else 0))) = 1 := by
        rw [Finset.sum_eq_single v]
        · simp [huv_ne]
        · intro j _ hjv; simp [hjv, huv_ne]
        · intro hv; exact absurd hv_mem hv
      rw [hterm]
      simp only [↓reduceIte, huv_ne]
      ring
    · by_cases hiv : i = v
      · subst hiv
        have hu_mem : u ∈ G.neighborFinset i := (mem_neighborFinset G i u).mpr huv.symm
        have hterm :
            (∑ j ∈ G.neighborFinset i,
              ((if i = u ∧ j = i then (1 : ℝ) else 0) -
                (if j = u ∧ i = i then (1 : ℝ) else 0))) = -1 := by
          rw [Finset.sum_eq_single u]
          · simp [huv_ne]
          · intro j _ hju; simp [hju, huv_ne.symm]
          · intro hu; exact absurd hu_mem hu
        rw [hterm]
        simp only [hiu, ↓reduceIte]
        ring
      · have hterm :
            (∑ j ∈ G.neighborFinset i,
              ((if i = u ∧ j = v then (1 : ℝ) else 0) -
                (if j = u ∧ i = v then (1 : ℝ) else 0))) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [hiu, hiv]
        rw [hterm, zero_add]
        simp [hiu, hiv]

/-- Strengthened outflow bound `≤ 1_{i ≠ b}` satisfied by the unit flow along any simple path
`p : G.Walk a b`. -/
lemma walk_outflow_le_ind {a b : V} (p : G.Walk a b) (hp : p.IsPath) (i : V) :
    (∑ j ∈ G.neighborFinset i, walkArcIndicator p i j) ≤
      if i ≠ b then (1 : ℝ) else 0 := by
  induction p with
  | nil => simp only [walkArcIndicator_nil, Finset.sum_const_zero]; split_ifs <;> norm_num
  | @cons u v w huv q ih =>
    have hq : q.IsPath := hp.of_cons
    have hu_not : u ∉ q.support := by
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have ih_q := ih hq
    by_cases hiu : i = u
    · subst hiu
      have hiw : i ≠ w := fun h ↦ hu_not (h ▸ q.end_mem_support)
      have hv_mem : v ∈ G.neighborFinset i := (mem_neighborFinset G i v).mpr huv
      have h_not_q : ∀ j, ¬ dirEdgeInWalk i j q := fun j ⟨_, hd⟩ ↦
        hu_not (Walk.dart_fst_mem_support_of_mem_darts q hd)
      have hsum :
          (∑ j ∈ G.neighborFinset i, walkArcIndicator (Walk.cons huv q) i j) = 1 := by
        rw [Finset.sum_eq_single v]
        · exact walkArcIndicator_of_pos ((dirEdgeInWalk_cons i v huv q).mpr (Or.inl ⟨rfl, rfl⟩))
        · intro j _ hjv
          refine walkArcIndicator_of_neg ?_
          rw [dirEdgeInWalk_cons]; rintro (⟨_, rfl⟩ | h)
          · exact hjv rfl
          · exact h_not_q j h
        · intro hv; exact absurd hv_mem hv
      rw [hsum, ite_eq_left hiw]
    · have hsum_eq :
          (∑ j ∈ G.neighborFinset i, walkArcIndicator (Walk.cons huv q) i j) =
          (∑ j ∈ G.neighborFinset i, walkArcIndicator q i j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hq1 : dirEdgeInWalk i j q
        · rw [walkArcIndicator_of_pos hq1,
            walkArcIndicator_of_pos ((dirEdgeInWalk_cons i j huv q).mpr (Or.inr hq1))]
        · have hn : ¬ dirEdgeInWalk i j (Walk.cons huv q) := by
            rw [dirEdgeInWalk_cons]; rintro (⟨rfl, _⟩ | h)
            · exact hiu rfl
            · exact hq1 h
          rw [walkArcIndicator_of_neg hq1, walkArcIndicator_of_neg hn]
      rw [hsum_eq]
      exact ih_q

omit [DecidableEq V] in
/-- Total stretch weight of the unit flow along a simple path `p` equals `p.val.weight w`. -/
lemma abFlowStretch_walk_indicator {a b : V} (p : G.Path a b)
    (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j ↦
        w i j * (walkArcIndicator p.val i j + walkArcIndicator p.val j i),
        fun i j ↦ by simp only [hw i j, add_comm]⟩ e = p.val.weight w := by
  classical
  rw [← sum_path_edges_toFinset_eq_weight w hw p]
  have hsub : p.val.edges.toFinset ⊆ G.edgeFinset := fun e he ↦
    mem_edgeFinset.mpr (p.val.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hcongr_set :
      G.edgeFinset.filter (fun e ↦ e ∈ p.val.edges.toFinset) = p.val.edges.toFinset := by
    ext e; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h ↦ hsub h
  have hterm :
      (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j ↦
          w i j * (walkArcIndicator p.val i j + walkArcIndicator p.val j i),
          fun i j ↦ by simp only [hw i j, add_comm]⟩ e) =
      ∑ e ∈ G.edgeFinset,
        if e ∈ p.val.edges.toFinset then Sym2.lift ⟨w, hw⟩ e else 0 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ i j =>
      simp only [Sym2.lift_mk, List.mem_toFinset]
      by_cases hmem : s(i, j) ∈ p.val.edges
      · rw [ite_eq_left hmem, walkArcIndicator_add_symm_of_mem p.2.isTrail hmem, mul_one]
      · rw [ite_eq_right hmem, walkArcIndicator_add_symm_of_notMem hmem, mul_zero]
  rw [hterm, ← Finset.sum_filter, hcongr_set]

/-- Every weighted multiplicative `α`-spanner `H` of `(G, w)` induces an integral feasible
solution `(x, f)` of `(AB)` (with unreachable variables fixed) having objective value equal to
`H.totalEdgeWeight (Sym2.lift ⟨w, hw.symm⟩)`, provided all terminal pairs in `K` are
`G`-reachable. -/
theorem exists_isABIntegralFeasible_of_isWeightedMultSpanner
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {α : ℝ} {K : Finset (Sym2 V)}
    {H : SimpleGraph V} (hH : G.IsWeightedMultSpanner w α H)
    (hreach : ∀ k ∈ K, G.Reachable k.out.1 k.out.2) :
    ∃ (x : Sym2 V → ℝ) (f : Sym2 V → V → V → ℝ),
      IsABIntegralFeasible G w hw.symm α K x f ∧ IsABUnreachableFixed G w α K f ∧
      pbObjective G w hw.symm x = H.totalEdgeWeight (Sym2.lift ⟨w, hw.symm⟩) := by
  classical
  have hpath_ex : ∀ k (hk : k ∈ K), ∃ p : G.Path k.out.1 k.out.2,
      p.val.weight w ≤ α * G.weightedDist w k.out.1 k.out.2 ∧
      ∀ e ∈ p.val.edges, e ∈ H.edgeSet := fun k hk ↦ by
    obtain ⟨hrH, hdistH⟩ := hH.2 k.out.1 k.out.2 (hreach k hk)
    obtain ⟨pH, hpH_wt⟩ :=
      exists_isPath_weight_eq_weightedDist H (fun _ _ hadj ↦ hw.nonneg (hH.le hadj)) hrH
    let pG : G.Walk k.out.1 k.out.2 := pH.val.map (Hom.ofLE hH.le)
    have hpG_path : pG.IsPath :=
      Walk.IsPath.mk' (by rw [Walk.support_map]; simp [pH.2.support_nodup])
    have hpG_wt : pG.weight w ≤ α * G.weightedDist w k.out.1 k.out.2 :=
      (map_walk_darts_weight hH.le w pH.val).trans_le (hpH_wt.le.trans hdistH)
    refine ⟨⟨pG, hpG_path⟩, hpG_wt, fun e he ↦ ?_⟩
    rw [Walk.edges_map, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    simp [pH.val.edges_subset_edgeSet he']
  let x : Sym2 V → ℝ := fun e ↦ if e ∈ H.edgeSet then 1 else 0
  let f : Sym2 V → V → V → ℝ := fun k i j ↦
    if hk : k ∈ K then walkArcIndicator (Classical.choose (hpath_ex k hk)).val i j else 0
  have hf_eq : ∀ k (hk : k ∈ K) a b,
      f k a b = walkArcIndicator (Classical.choose (hpath_ex k hk)).val a b :=
    fun k hk a b ↦ dite_eq_left hk
  refine ⟨x, f, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_,
    pbObjective_indicator_eq_total G H hw.symm hH.le⟩
  · intro e _; dsimp only [x]; split_ifs <;> norm_num
  · intro k hk i j _
    rw [hf_eq k hk]
    exact ⟨walkArcIndicator_nonneg _ _ _, walkArcIndicator_le_one _ _ _⟩
  · intro k hk i
    have hsum :
        (∑ j ∈ G.neighborFinset i, (f k i j - f k j i)) =
          ∑ j ∈ G.neighborFinset i,
            (walkArcIndicator (Classical.choose (hpath_ex k hk)).val i j -
              walkArcIndicator (Classical.choose (hpath_ex k hk)).val j i) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hf_eq k hk, hf_eq k hk]
    rw [hsum]
    exact walk_kirchhoff_ind G _ (Classical.choose (hpath_ex k hk)).2 i
  · intro k hk i j _
    let p := Classical.choose (hpath_ex k hk)
    have hp_spec := Classical.choose_spec (hpath_ex k hk)
    rw [hf_eq k hk, hf_eq k hk]; dsimp only [x]
    by_cases h1 : dirEdgeInWalk i j p.val <;> by_cases h2 : dirEdgeInWalk j i p.val
    · exact absurd ⟨h1, h2⟩ (not_both_dirEdgeInWalk_of_isTrail p.2.isTrail)
    · have he : s(i, j) ∈ H.edgeSet := hp_spec.2 _ (dirEdgeInWalk_mem_edges h1)
      rw [walkArcIndicator_of_pos h1, walkArcIndicator_of_neg h2, add_zero, ite_eq_left he]
    · have he : s(i, j) ∈ H.edgeSet :=
        hp_spec.2 _ (by simpa [Sym2.eq_swap] using dirEdgeInWalk_mem_edges h2)
      rw [walkArcIndicator_of_neg h1, walkArcIndicator_of_pos h2, zero_add, ite_eq_left he]
    · rw [walkArcIndicator_of_neg h1, walkArcIndicator_of_neg h2, add_zero]
      split_ifs <;> norm_num
  · intro k hk
    let p := Classical.choose (hpath_ex k hk)
    have hp_spec := Classical.choose_spec (hpath_ex k hk)
    have hstretch : abFlowStretch G w hw.symm f k = p.val.weight w := by
      rw [abFlowStretch_def]
      have hcongr :
          (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j ↦ w i j * (f k i j + f k j i),
            fun i j ↦ by simp only [hw.symm i j, add_comm]⟩ e) =
          ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j ↦
            w i j * (walkArcIndicator p.val i j + walkArcIndicator p.val j i),
            fun i j ↦ by simp only [hw.symm i j, add_comm]⟩ e := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ i j => simp only [Sym2.lift_mk, hf_eq k hk]; rfl
      rw [hcongr]
      exact abFlowStretch_walk_indicator G p w hw.symm
    exact hstretch.le.trans hp_spec.1
  · intro k hk i
    have hsum :
        (∑ j ∈ G.neighborFinset i, f k i j) =
          ∑ j ∈ G.neighborFinset i,
            walkArcIndicator (Classical.choose (hpath_ex k hk)).val i j :=
      Finset.sum_congr rfl fun j _ ↦ hf_eq k hk i j
    rw [hsum]
    exact walk_outflow_le_ind G _ (Classical.choose (hpath_ex k hk)).2 i
  · intro e _; dsimp only [x]; split_ifs <;> simp
  · intro k hk i j _
    rw [hf_eq k hk]
    by_cases hdir : dirEdgeInWalk i j (Classical.choose (hpath_ex k hk)).val
    · exact Or.inr (walkArcIndicator_of_pos hdir)
    · exact Or.inl (walkArcIndicator_of_neg hdir)
  · intro k hk i j _ hgt
    let p := Classical.choose (hpath_ex k hk)
    have hp_spec := Classical.choose_spec (hpath_ex k hk)
    rw [hf_eq k hk]
    by_cases hdir : dirEdgeInWalk i j p.val
    · rcases hgt with hnr1 | hnr2 | hgt
      · exact absurd (reachable_of_dirEdgeInWalk p.val hdir) hnr1
      · exact absurd (reachable_snd_of_dirEdgeInWalk p.val hdir) hnr2
      · have hle := weightedDist_add_weight_add_weightedDist_le_of_dirEdgeInWalk
          (fun _ _ h ↦ hw.nonneg h) p.val hdir
        linarith [hp_spec.1]
    · exact walkArcIndicator_of_neg hdir

private lemma exists_path_in_subgraph_of_integral_flow
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {α : ℝ} {K : Finset (Sym2 V)}
    {x : Sym2 V → ℝ} {f : Sym2 V → V → V → ℝ}
    (hfeas : IsABIntegralFeasible G w hw.symm α K x f)
    {k : Sym2 V} (hk : k ∈ K) :
    let H : SimpleGraph V := SimpleGraph.fromEdgeSet ({e ∈ G.edgeFinset | x e = 1} : Set (Sym2 V))
    ∃ p : G.Path k.out.1 k.out.2,
      p.val.weight w ≤ α * G.weightedDist w k.out.1 k.out.2 ∧
      (∀ d ∈ p.val.darts, f k d.fst d.snd = 1) ∧
      (∀ e ∈ p.val.edges, e ∈ H.edgeSet) := by
  classical
  dsimp only
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet ({e ∈ G.edgeFinset | x e = 1} : Set (Sym2 V))
  let step : V → V → Prop := fun a b ↦ G.Adj a b ∧ f k a b = 1
  let ReachF : V → Prop := Relation.ReflTransGen step k.out.1
  have h_reach_walk : ∀ z, ReachF z →
      ∃ q : G.Walk k.out.1 z, ∀ d ∈ q.darts, f k d.fst d.snd = 1 := by
    intro z hz
    induction hz with
    | refl => exact ⟨Walk.nil, fun _ h ↦ by simp at h⟩
    | @tail b c _ hbc ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨q.concat hbc.1, fun d hd ↦ ?_⟩
      rw [Walk.darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hd
      rcases hd with hd' | rfl
      · exact hq d hd'
      · exact hbc.2
  have hv_reach : ReachF k.out.2 := by
    by_contra hnot
    let S : Finset V := Finset.univ.filter ReachF
    have hnet :
        (∑ i ∈ S, ∑ j ∈ G.neighborFinset i, (f k i j - f k j i)) ≤ 0 := by
      have hrewrite :
          (∑ i ∈ S, ∑ j ∈ G.neighborFinset i, (f k i j - f k j i)) =
            (∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then f k i j - f k j i else 0) +
            (∑ i ∈ S, ∑ j ∈ Finset.univ \ S, if G.Adj i j then f k i j - f k j i else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hnb : (∑ j ∈ G.neighborFinset i, (f k i j - f k j i)) =
            ∑ j : V, if G.Adj i j then f k i j - f k j i else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext j; simp [mem_neighborFinset]
        rw [hnb, ← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
      have hss_zero :
          (∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then f k i j - f k j i else 0) = 0 := by
        have hneg :
            (∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then f k i j - f k j i else 0) =
              -(∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then f k i j - f k j i else 0) := by
          conv_lhs => rw [Finset.sum_comm]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : G.Adj i j
          · simp [hij, hij.symm]
          · have hji : ¬ G.Adj j i := fun h ↦ hij h.symm
            simp [hij, hji]
        linarith
      have hcut_nonpos :
          (∑ i ∈ S, ∑ j ∈ Finset.univ \ S, if G.Adj i j then f k i j - f k j i else 0) ≤ 0 := by
        refine Finset.sum_nonpos fun i hi ↦ Finset.sum_nonpos fun j hj ↦ ?_
        split_ifs with hij
        · have hiR : ReachF i := (Finset.mem_filter.mp hi).2
          have hj_not : ¬ ReachF j := fun h ↦ (Finset.mem_sdiff.mp hj).2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          have hfij : f k i j = 0 := by
            rcases hfeas.2.2 k hk i j hij with h0 | h1
            · exact h0
            · exact absurd (Relation.ReflTransGen.tail hiR ⟨hij, h1⟩) hj_not
          have hfji : 0 ≤ f k j i := (hfeas.1.2.1 k hk j i hij.symm).1
          linarith
        · exact le_rfl
      linarith
    have hrhs :
        (∑ i ∈ S, ∑ j ∈ G.neighborFinset i, (f k i j - f k j i)) = 1 := by
      have hcongr :
          (∑ i ∈ S, ∑ j ∈ G.neighborFinset i, (f k i j - f k j i)) =
            ∑ i ∈ S, ((if i = k.out.1 then (1 : ℝ) else 0) -
              (if i = k.out.2 then (1 : ℝ) else 0)) :=
        Finset.sum_congr rfl fun i _ ↦ hfeas.1.2.2.1 k hk i
      rw [hcongr, Finset.sum_sub_distrib]
      have huS : k.out.1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      have hvS : k.out.2 ∉ S := fun h ↦ hnot (Finset.mem_filter.mp h).2
      have hs1 : (∑ i ∈ S, if i = k.out.1 then (1 : ℝ) else 0) = 1 := by simp [huS]
      have hs2 : (∑ i ∈ S, if i = k.out.2 then (1 : ℝ) else 0) = 0 := by simp [hvS]
      rw [hs1, hs2, sub_zero]
    linarith
  obtain ⟨q, hq_darts⟩ := h_reach_walk k.out.2 hv_reach
  let p : G.Path k.out.1 k.out.2 := ⟨q.bypass, q.bypass_isPath⟩
  have hp_darts : ∀ d ∈ p.val.darts, f k d.fst d.snd = 1 := fun d hd ↦
    hq_darts d (q.darts_bypass_subset_darts hd)
  have hp_edges : ∀ e ∈ p.val.edges, e ∈ H.edgeSet := by
    intro e he
    rw [Walk.edges_eq_map_darts, List.mem_map] at he
    obtain ⟨d, hd, rfl⟩ := he
    have hf1 : f k d.fst d.snd = 1 := hp_darts d hd
    have hle_x : f k d.fst d.snd + f k d.snd d.fst ≤ x d.edge :=
      hfeas.1.2.2.2.1 k hk d.fst d.snd d.adj
    have hge0 : 0 ≤ f k d.snd d.fst := (hfeas.1.2.1 k hk d.snd d.fst d.adj.symm).1
    have heG : d.edge ∈ G.edgeFinset := mem_edgeFinset.mpr d.adj
    have hx1 : x d.edge = 1 := le_antisymm (hfeas.1.1 d.edge heG).2 (by linarith)
    rw [edgeSet_fromEdgeSet]
    exact ⟨⟨heG, hx1⟩, G.not_isDiag_of_mem_edgeSet d.adj⟩
  have hp_wt : p.val.weight w ≤ α * G.weightedDist w k.out.1 k.out.2 := by
    rw [← sum_path_edges_toFinset_eq_weight w hw.symm p]
    have hsub : p.val.edges.toFinset ⊆ G.edgeFinset := fun e he ↦
      mem_edgeFinset.mpr (p.val.edges_subset_edgeSet (List.mem_toFinset.mp he))
    have hle_terms : ∀ e ∈ p.val.edges.toFinset,
        Sym2.lift ⟨w, hw.symm⟩ e ≤ Sym2.lift ⟨fun i j ↦ w i j * (f k i j + f k j i),
          fun i j ↦ by simp only [hw.symm i j, add_comm]⟩ e := by
      intro e he
      rw [List.mem_toFinset, Walk.edges_eq_map_darts, List.mem_map] at he
      obtain ⟨d, hd, rfl⟩ := he
      have hd1 : f k d.fst d.snd = 1 := hp_darts d hd
      have hd2 : 0 ≤ f k d.snd d.fst := (hfeas.1.2.1 k hk d.snd d.fst d.adj.symm).1
      have hwpos : 0 ≤ w d.fst d.snd := hw.nonneg d.adj
      simp only [Dart.edge, Sym2.lift_mk]
      nlinarith
    have hnonneg : ∀ e ∈ G.edgeFinset, 0 ≤ Sym2.lift ⟨fun i j ↦ w i j * (f k i j + f k j i),
        fun i j ↦ by simp only [hw.symm i j, add_comm]⟩ e := by
      intro e he
      induction e using Sym2.ind with
      | _ i j =>
        rw [mem_edgeFinset, mem_edgeSet] at he
        have hw0 : 0 ≤ w i j := hw.nonneg he
        have h1 : 0 ≤ f k i j := (hfeas.1.2.1 k hk i j he).1
        have h2 : 0 ≤ f k j i := (hfeas.1.2.1 k hk j i he.symm).1
        simp only [Sym2.lift_mk]; positivity
    calc ∑ e ∈ p.val.edges.toFinset, Sym2.lift ⟨w, hw.symm⟩ e
        ≤ ∑ e ∈ p.val.edges.toFinset,
            Sym2.lift ⟨fun i j ↦ w i j * (f k i j + f k j i),
              fun i j ↦ by simp only [hw.symm i j, add_comm]⟩ e :=
            Finset.sum_le_sum hle_terms
      _ ≤ abFlowStretch G w hw.symm f k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦ hnonneg e he
      _ ≤ α * G.weightedDist w k.out.1 k.out.2 := hfeas.1.2.2.2.2.1 k hk
  exact ⟨p, hp_wt, hp_darts, hp_edges⟩

/-- Every integral feasible solution `(x, f)` of `(AB)` induces the subgraph
`H = SimpleGraph.fromEdgeSet {e ∈ G.edgeFinset | x e = 1}` of `G`, which is a weighted
multiplicative `α`-spanner of `(G, w)` with `totalEdgeWeight` equal to `pbObjective`. -/
theorem isWeightedMultSpanner_of_isABIntegralFeasible
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {α : ℝ} {K : Finset (Sym2 V)}
    (hα : 1 ≤ α) (hEK : adjTerminalPairs G ⊆ K)
    {x : Sym2 V → ℝ} {f : Sym2 V → V → V → ℝ}
    (hfeas : IsABIntegralFeasible G w hw.symm α K x f) :
    let H : SimpleGraph V := SimpleGraph.fromEdgeSet ({e ∈ G.edgeFinset | x e = 1} : Set (Sym2 V))
    H ≤ G ∧ G.IsWeightedMultSpanner w α H ∧
      H.totalEdgeWeight (Sym2.lift ⟨w, hw.symm⟩) = pbObjective G w hw.symm x := by
  classical
  dsimp only
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet ({e ∈ G.edgeFinset | x e = 1} : Set (Sym2 V))
  have hHG : H ≤ G := fun _ _ hab ↦ by
    rw [fromEdgeSet_adj] at hab; exact mem_edgeFinset.mp hab.1.1
  have hH_span : G.IsWeightedMultSpanner w α H := by
    rw [isWeightedMultSpanner_iff_forall_adj hα (fun _ _ h ↦ hw.nonneg h)]
    refine ⟨hHG, fun u v huv ↦ ?_⟩
    have huvK : s(u, v) ∈ K := hEK (mem_edgeFinset.mpr huv)
    obtain ⟨p, hp_wt, _, hp_edges⟩ :=
      exists_path_in_subgraph_of_integral_flow G hw hfeas huvK
    have hout_eq : s(s(u, v).out.1, s(u, v).out.2) = s(u, v) := Quot.out_eq s(u, v)
    rcases Sym2.eq_iff.mp hout_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · let p' : G.Walk u v := p.val.copy h1 h2
      have hp'_wt : p'.weight w ≤ α * G.weightedDist w u v := by
        rw [walk_weight_copy w p.val h1 h2]
        simpa [h1, h2] using hp_wt
      have hp'_edges : ∀ e ∈ p'.edges, e ∈ H.edgeSet := by
        intro e he; rw [Walk.edges_copy] at he; exact hp_edges e he
      obtain ⟨pH, hpH_wt⟩ := lift_walk_of_edges_subset_H w p' hp'_edges
      exact ⟨⟨pH⟩, (weightedDist_le_weight (fun _ _ hadj ↦ hw.nonneg (hHG hadj)) pH).trans
        (hpH_wt.le.trans hp'_wt)⟩
    · let p' : G.Walk u v := p.val.reverse.copy h2 h1
      have hp'_wt : p'.weight w ≤ α * G.weightedDist w u v := by
        rw [walk_weight_copy w p.val.reverse h2 h1, Walk.weight_reverse hw.symm]
        have hwt : p.val.weight w ≤ α * G.weightedDist w v u := by
          simpa [h1, h2] using hp_wt
        rwa [weightedDist_symm hw.symm v u] at hwt
      have hp'_edges : ∀ e ∈ p'.edges, e ∈ H.edgeSet := by
        intro e he
        rw [Walk.edges_copy, Walk.edges_reverse, List.mem_reverse] at he
        exact hp_edges e he
      obtain ⟨pH, hpH_wt⟩ := lift_walk_of_edges_subset_H w p' hp'_edges
      exact ⟨⟨pH⟩, (weightedDist_le_weight (fun _ _ hadj ↦ hw.nonneg (hHG hadj)) pH).trans
        (hpH_wt.le.trans hp'_wt)⟩
  refine ⟨hHG, hH_span, ?_⟩
  rw [totalEdgeWeight_eq_sum, pbObjective_def]
  have hH_fin : H.edgeFinset = G.edgeFinset.filter (fun e ↦ x e = 1) := by
    ext e; simp only [H, mem_edgeFinset, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_filter,
      Set.mem_sep_iff]
    exact ⟨fun ⟨h1, _⟩ ↦ h1, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, G.not_isDiag_of_mem_edgeSet h1⟩⟩
  rw [hH_fin, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e heG ↦ ?_
  rcases hfeas.2.1 e heG with h | h <;> simp [h]

/-- Exact equivalence between achievable objective values of integral `(AB)` solutions and total
edge weights of weighted multiplicative `α`-spanners (even with unreachable fixing). -/
theorem exists_isABIntegralFeasible_iff_isWeightedMultSpanner
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {α : ℝ} {K : Finset (Sym2 V)}
    (hα : 1 ≤ α) (hEK : adjTerminalPairs G ⊆ K)
    (hreach : ∀ k ∈ K, G.Reachable k.out.1 k.out.2) (c : ℝ) :
    (∃ (x : Sym2 V → ℝ) (f : Sym2 V → V → V → ℝ),
        IsABIntegralFeasible G w hw.symm α K x f ∧ pbObjective G w hw.symm x = c) ↔
      (∃ H : SimpleGraph V, G.IsWeightedMultSpanner w α H ∧
        H.totalEdgeWeight (Sym2.lift ⟨w, hw.symm⟩) = c) := by
  constructor
  · rintro ⟨x, f, hfeas, rfl⟩
    obtain ⟨_, hspan, hobj⟩ := isWeightedMultSpanner_of_isABIntegralFeasible G hw hα hEK hfeas
    exact ⟨_, hspan, hobj⟩
  · rintro ⟨H, hspan, rfl⟩
    obtain ⟨x, f, hfeas, _, hobj⟩ :=
      exists_isABIntegralFeasible_of_isWeightedMultSpanner G hw hspan hreach
    exact ⟨x, f, hfeas, hobj⟩

/-- On a preconnected finite graph with `1 ≤ α` and positive symmetric edge weights, the optimal
integer objective value of `(AB)` with adjacent terminal pairs `K = E` equals that with all
terminal pairs `K = \binom{V}{2}`. -/
theorem ab_adjTerminalPairs_eq_allTerminalPairs
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {α : ℝ} (hα : 1 ≤ α)
    (hG : G.Preconnected) :
    sInf {c : ℝ | ∃ (x : Sym2 V → ℝ) (f : Sym2 V → V → V → ℝ),
      IsABIntegralFeasible G w hw.symm α (adjTerminalPairs G) x f ∧
        pbObjective G w hw.symm x = c} =
    sInf {c : ℝ | ∃ (x : Sym2 V → ℝ) (f : Sym2 V → V → V → ℝ),
      IsABIntegralFeasible G w hw.symm α (allTerminalPairs V) x f ∧
        pbObjective G w hw.symm x = c} := by
  congr 1; ext c
  exact (exists_isABIntegralFeasible_iff_isWeightedMultSpanner G hw hα Finset.Subset.rfl
      (fun _ hk ↦ reachable_of_mem_adjTerminalPairs G hk) c).trans
    (exists_isABIntegralFeasible_iff_isWeightedMultSpanner G hw hα
      (adjTerminalPairs_subset_allTerminalPairs G) (fun k _ ↦ hG k.out.1 k.out.2) c).symm

/-- For any minimum-weight `α`-spanner `H` of `(G, w)`, the optimal integer objective value of
`(AB)` over `adjTerminalPairs G` equals `H.totalEdgeWeight`. -/
theorem ab_opt_eq_totalEdgeWeight_of_isMinWeightSpanner
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {α : ℝ} (hα : 1 ≤ α)
    {H : SimpleGraph V} (hH : G.IsMinWeightSpanner w hw.symm α H) :
    sInf {c : ℝ | ∃ (x : Sym2 V → ℝ) (f : Sym2 V → V → V → ℝ),
      IsABIntegralFeasible G w hw.symm α (adjTerminalPairs G) x f ∧
        pbObjective G w hw.symm x = c} =
    H.totalEdgeWeight (Sym2.lift ⟨w, hw.symm⟩) := by
  have hequiv := exists_isABIntegralFeasible_iff_isWeightedMultSpanner G hw hα Finset.Subset.rfl
    (fun _ hk ↦ reachable_of_mem_adjTerminalPairs G hk)
  have hmem : H.totalEdgeWeight (Sym2.lift ⟨w, hw.symm⟩) ∈
      {c : ℝ | ∃ (x : Sym2 V → ℝ) (f : Sym2 V → V → V → ℝ),
        IsABIntegralFeasible G w hw.symm α (adjTerminalPairs G) x f ∧
          pbObjective G w hw.symm x = c} :=
    (hequiv (H.totalEdgeWeight (Sym2.lift ⟨w, hw.symm⟩))).mpr
      ⟨H, hH.isWeightedMultSpanner, rfl⟩
  have hle : ∀ c ∈ {c : ℝ | ∃ (x : Sym2 V → ℝ) (f : Sym2 V → V → V → ℝ),
      IsABIntegralFeasible G w hw.symm α (adjTerminalPairs G) x f ∧
        pbObjective G w hw.symm x = c},
      H.totalEdgeWeight (Sym2.lift ⟨w, hw.symm⟩) ≤ c := by
    rintro c hc; obtain ⟨H', hH', rfl⟩ := (hequiv c).mp hc; exact hH.le_totalEdgeWeight hH'
  exact le_antisymm
    (csInf_le ⟨H.totalEdgeWeight (Sym2.lift ⟨w, hw.symm⟩), hle⟩ hmem) (le_csInf ⟨_, hmem⟩ hle)

/-- **Soundness of unreachable variable fixing in `(AB)`**: enforcing `IsABUnreachableFixed`
preserves the exact set of achievable integral objective values (and hence the ILP optimum). -/
theorem ab_unreachable_fixing_sound
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {α : ℝ} {K : Finset (Sym2 V)}
    (hα : 1 ≤ α) (hEK : adjTerminalPairs G ⊆ K)
    (hreach : ∀ k ∈ K, G.Reachable k.out.1 k.out.2) (c : ℝ) :
    (∃ (x : Sym2 V → ℝ) (f : Sym2 V → V → V → ℝ),
        IsABIntegralFeasible G w hw.symm α K x f ∧ IsABUnreachableFixed G w α K f ∧
          pbObjective G w hw.symm x = c) ↔
      (∃ H : SimpleGraph V, G.IsWeightedMultSpanner w α H ∧
        H.totalEdgeWeight (Sym2.lift ⟨w, hw.symm⟩) = c) := by
  constructor
  · rintro ⟨x, f, hfeas, _, rfl⟩
    obtain ⟨_, hspan, hobj⟩ := isWeightedMultSpanner_of_isABIntegralFeasible G hw hα hEK hfeas
    exact ⟨_, hspan, hobj⟩
  · rintro ⟨H, hspan, rfl⟩
    exact exists_isABIntegralFeasible_of_isWeightedMultSpanner G hw hspan hreach

/-- **Mandatory variable fixing in `(AB)`**: if directed arc `(i, j)` is mandatory for commodity
`k ∈ K`, then every integral feasible solution `(x, f)` of `(AB)` satisfies `f k i j = 1` and
`x s(i, j) = 1`. -/
theorem ab_mandatory_var_fixing
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {α : ℝ} {K : Finset (Sym2 V)}
    {x : Sym2 V → ℝ} {f : Sym2 V → V → V → ℝ}
    (hfeas : IsABIntegralFeasible G w hw.symm α K x f)
    {k : Sym2 V} (hk : k ∈ K) {i j : V}
    (hmand : IsABMandatoryEdgeDir G w α k i j) :
    f k i j = 1 ∧ x s(i, j) = 1 := by
  obtain ⟨p, hp_wt, hp_darts, _⟩ :=
    exists_path_in_subgraph_of_integral_flow G hw hfeas hk
  obtain ⟨hdir, hd⟩ := hmand.2 p hp_wt
  have hf1 : f k i j = 1 := hp_darts ⟨(i, j), hdir⟩ hd
  have hle_x := hfeas.1.2.2.2.1 k hk i j hdir
  have hf0 : 0 ≤ f k j i := (hfeas.1.2.1 k hk j i hdir.symm).1
  have heG : s(i, j) ∈ G.edgeFinset := mem_edgeFinset.mpr hdir
  exact ⟨hf1, le_antisymm (hfeas.1.1 s(i, j) heG).2 (by linarith)⟩

end ArcExactness

/-! ### Single-commodity flows, orientation invariance, and path combinations -/

section CommodityFlows

private lemma map_walk_iso_weight {G : SimpleGraph V} (φ : G ≃g G) {w : V → V → ℝ}
    (hwφ : ∀ a b, w (φ a) (φ b) = w a b) :
    ∀ {a b : V} (q : G.Walk a b), (q.map φ.toHom).weight w = q.weight w
  | _, _, .nil => rfl
  | _, _, .cons _ q => by
    simp [Walk.map_cons, Walk.weight_cons, hwφ, map_walk_iso_weight φ hwφ q]

private lemma weightedDist_map_iso {G : SimpleGraph V} (φ : G ≃g G) {w : V → V → ℝ}
    (hwφ : ∀ a b, w (φ a) (φ b) = w a b) (a b : V) :
    G.weightedDist w (φ a) (φ b) = G.weightedDist w a b := by
  have hwφ_symm : ∀ x y, w (φ.symm x) (φ.symm y) = w x y := fun x y ↦ by
    simpa using (hwφ (φ.symm x) (φ.symm y)).symm
  rw [weightedDist_def, weightedDist_def]; congr 1; ext r
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(p.map φ.symm.toHom).copy (φ.symm_apply_apply a) (φ.symm_apply_apply b), by
      rw [walk_weight_copy, map_walk_iso_weight φ.symm hwφ_symm]⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p.map φ.toHom, map_walk_iso_weight φ hwφ p⟩

private lemma sum_neighborFinset_iso {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (φ : G ≃g G) (i : V) (h : V → ℝ) :
    (∑ j ∈ G.neighborFinset i, h (φ.symm j)) = ∑ j' ∈ G.neighborFinset (φ.symm i), h j' :=
  Finset.sum_nbij' (fun j ↦ φ.symm j) (fun j' ↦ φ j')
    (fun _ hj ↦ (mem_neighborFinset G _ _).mpr
      (φ.symm.map_rel_iff.mpr ((mem_neighborFinset G _ _).mp hj)))
    (fun _ hj' ↦ (mem_neighborFinset G _ _).mpr
      (by simpa using φ.map_rel_iff.mpr ((mem_neighborFinset G _ _).mp hj')))
    (fun j _ ↦ φ.apply_symm_apply j) (fun j' _ ↦ φ.symm_apply_apply j') (fun _ _ ↦ rfl)

/-- `IsABUnreachableFixed` decomposes commodity-by-commodity into
`IsABCommodityUnreachableFixed`. -/
lemma isABUnreachableFixed_iff_commodityFlows {G : SimpleGraph V} (w : V → V → ℝ) (α : ℝ)
    (K : Finset (Sym2 V)) (f : Sym2 V → V → V → ℝ) :
    IsABUnreachableFixed G w α K f ↔
      ∀ k ∈ K, IsABCommodityUnreachableFixed G w α k.out.1 k.out.2 (f k) := Iff.rfl

/-- Reversing all directed arcs preserves `IsABCommodityUnreachableFixed` for symmetric weights. -/
lemma IsABCommodityUnreachableFixed.reverse {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ x y, w x y = w y x) {α : ℝ} {u v : V} {g : V → V → ℝ}
    (hfix : IsABCommodityUnreachableFixed G w α u v g) :
    IsABCommodityUnreachableFixed G w α v u (fun i j ↦ g j i) := by
  intro i j hij hcond
  refine hfix j i hij.symm ?_
  rcases hcond with hnr1 | hnr2 | hgt
  · exact Or.inr (Or.inl (fun h ↦ hnr1 h.symm))
  · exact Or.inl (fun h ↦ hnr2 h.symm)
  · right; right
    rw [weightedDist_symm hw u j, hw j i, weightedDist_symm hw i v, weightedDist_symm hw u v]
    linarith

/-- Pushing a commodity flow forward along a weight-preserving graph automorphism preserves
`IsABCommodityUnreachableFixed`. -/
lemma IsABCommodityUnreachableFixed.map_iso {G : SimpleGraph V} {w : V → V → ℝ} {α : ℝ}
    {u v : V} {g : V → V → ℝ} (hfix : IsABCommodityUnreachableFixed G w α u v g)
    (φ : G ≃g G) (hwφ : ∀ a b, w (φ a) (φ b) = w a b) :
    IsABCommodityUnreachableFixed G w α (φ u) (φ v) (fun i j ↦ g (φ.symm i) (φ.symm j)) := by
  intro i j hij hcond
  refine hfix (φ.symm i) (φ.symm j) (φ.symm.map_rel_iff.mpr hij) ?_
  rcases hcond with hnr1 | hnr2 | hgt
  · left; rintro ⟨q⟩; exact hnr1 ⟨(q.map φ.toHom).copy rfl (φ.apply_symm_apply i)⟩
  · right; left; rintro ⟨q⟩; exact hnr2 ⟨(q.map φ.toHom).copy (φ.apply_symm_apply j) rfl⟩
  · right; right
    have h1 : G.weightedDist w (φ u) i = G.weightedDist w u (φ.symm i) := by
      simpa using weightedDist_map_iso φ hwφ u (φ.symm i)
    have h2 : w i j = w (φ.symm i) (φ.symm j) := by simpa using hwφ (φ.symm i) (φ.symm j)
    have h3 : G.weightedDist w j (φ v) = G.weightedDist w (φ.symm j) v := by
      simpa using weightedDist_map_iso φ hwφ (φ.symm j) v
    have h4 := weightedDist_map_iso φ hwφ u v
    rwa [h1, h2, h3, h4] at hgt

/-- A convex combination of simple `u`–`v`-path flows satisfies
`IsABCommodityUnreachableFixed` whenever every arc `(i, j)` traversed by any path obeys
`d_G(u, i) + w i j + d_G(j, v) ≤ α * d_G(u, v)`. -/
theorem isABCommodityUnreachableFixed_convexCombPaths {G : SimpleGraph V}
    {w : V → V → ℝ} {α : ℝ} {u v : V} {m : ℕ}
    (μ : Fin m → ℝ) (ps : Fin m → G.Path u v)
    (harc : ∀ t : Fin m, ∀ i j : V, dirEdgeInWalk i j (ps t).val →
      G.weightedDist w u i + w i j + G.weightedDist w j v ≤ α * G.weightedDist w u v) :
    IsABCommodityUnreachableFixed G w α u v
      (fun i j ↦ ∑ t : Fin m, μ t * walkArcIndicator (ps t).val i j) := by
  intro i j _ hcond
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  by_cases hdir : dirEdgeInWalk i j (ps t).val
  · rcases hcond with hnr1 | hnr2 | hgt
    · exact absurd (reachable_of_dirEdgeInWalk (ps t).val hdir) hnr1
    · exact absurd (reachable_snd_of_dirEdgeInWalk (ps t).val hdir) hnr2
    · linarith [harc t i j hdir]
  · rw [walkArcIndicator_of_neg hdir, mul_zero]

/-- Reversing all directed arcs turns a `u`-to-`v` commodity flow into a `v`-to-`u` commodity
flow with identical undirected edge usage and stretch. -/
theorem IsABCommodityFlow.reverse {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {w : V → V → ℝ} {hw : ∀ x y, w x y = w y x} {α : ℝ}
    {x : Sym2 V → ℝ} {u v : V} {g : V → V → ℝ}
    (hflow : IsABCommodityFlow G w hw α x u v g) :
    IsABCommodityFlow G w hw α x v u (fun i j ↦ g j i) := by
  refine ⟨fun i j hij ↦ hflow.1 j i hij.symm, fun i ↦ ?_, fun i j hij ↦ ?_, ?_, fun i ↦ ?_⟩
  · have hneg : (∑ j ∈ G.neighborFinset i, (g j i - g i j)) =
        -(∑ j ∈ G.neighborFinset i, (g i j - g j i)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hneg, hflow.2.1 i]; ring
  · rw [add_comm]; exact hflow.2.2.1 i j hij
  · have hsum :
        (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j ↦ w i j * (g j i + g i j),
          fun i j ↦ by simp only [hw i j, add_comm]⟩ e) =
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j ↦ w i j * (g i j + g j i),
          fun i j ↦ by simp only [hw i j, add_comm]⟩ e :=
      Finset.sum_congr rfl fun e _ ↦ by
        induction e using Sym2.ind with | _ a b => simp only [Sym2.lift_mk]; rw [add_comm]
    rw [hsum, weightedDist_symm hw v u]; exact hflow.2.2.2.1
  · have hkirch := hflow.2.1 i
    have hout := hflow.2.2.2.2 i
    rw [Finset.sum_sub_distrib] at hkirch
    by_cases hiu : i = u <;> by_cases hiv : i = v
    · rw [ite_eq_left hiu, ite_eq_left hiv] at hkirch
      rw [ite_eq_right (not_not.mpr hiv)] at hout
      rw [ite_eq_right (not_not.mpr hiu)]; linarith
    · rw [ite_eq_left hiu, ite_eq_right hiv] at hkirch
      rw [ite_eq_left hiv] at hout
      rw [ite_eq_right (not_not.mpr hiu)]; linarith
    · rw [ite_eq_right hiu, ite_eq_left hiv] at hkirch
      rw [ite_eq_right (not_not.mpr hiv)] at hout
      rw [ite_eq_left hiu]; linarith
    · rw [ite_eq_right hiu, ite_eq_right hiv] at hkirch
      rw [ite_eq_left hiv] at hout
      rw [ite_eq_left hiu]; linarith

/-- Pushing a commodity flow forward along a graph automorphism that preserves `w` and `x`
yields a valid commodity flow between the image endpoints `φ u` and `φ v`. -/
theorem IsABCommodityFlow.map_iso {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {w : V → V → ℝ} {hw : ∀ x y, w x y = w y x} {α : ℝ}
    {x : Sym2 V → ℝ} {u v : V} {g : V → V → ℝ}
    (hflow : IsABCommodityFlow G w hw α x u v g)
    (φ : G ≃g G) (hwφ : ∀ a b, w (φ a) (φ b) = w a b)
    (hxφ : ∀ a b, x s(φ a, φ b) = x s(a, b)) :
    IsABCommodityFlow G w hw α x (φ u) (φ v) (fun i j ↦ g (φ.symm i) (φ.symm j)) := by
  refine ⟨fun i j hij ↦ hflow.1 (φ.symm i) (φ.symm j) (φ.symm.map_rel_iff.mpr hij),
    fun i ↦ ?_, fun i j hij ↦ ?_, ?_, fun i ↦ ?_⟩
  · rw [sum_neighborFinset_iso φ i (fun j' ↦ g (φ.symm i) j' - g j' (φ.symm i)),
      hflow.2.1 (φ.symm i)]
    simp only [φ.symm_apply_eq]
  · have hcap := hflow.2.2.1 (φ.symm i) (φ.symm j) (φ.symm.map_rel_iff.mpr hij)
    have hxeq : x s(φ.symm i, φ.symm j) = x s(i, j) := by
      simpa using (hxφ (φ.symm i) (φ.symm j)).symm
    rwa [hxeq] at hcap
  · have hsum :
        (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j ↦
            w i j * (g (φ.symm i) (φ.symm j) + g (φ.symm j) (φ.symm i)),
          fun i j ↦ by simp only [hw i j, add_comm]⟩ e) =
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j ↦ w i j * (g i j + g j i),
          fun i j ↦ by simp only [hw i j, add_comm]⟩ e :=
      Finset.sum_nbij' (Sym2.map φ.symm) (Sym2.map φ)
        (fun e he ↦ by
          induction e using Sym2.ind with
          | _ a b =>
            rw [mem_edgeFinset, Sym2.map_mk, mem_edgeSet]
            exact φ.symm.map_rel_iff.mpr (mem_edgeFinset.mp he))
        (fun e he ↦ by
          induction e using Sym2.ind with
          | _ a b =>
            rw [mem_edgeFinset, Sym2.map_mk, mem_edgeSet]
            exact φ.map_rel_iff.mpr (mem_edgeFinset.mp he))
        (fun e _ ↦ by induction e using Sym2.ind with | _ a b => simp)
        (fun e _ ↦ by induction e using Sym2.ind with | _ a b => simp)
        (fun e _ ↦ by
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Sym2.map_mk, Sym2.lift_mk]
            have hw' : w (φ.symm a) (φ.symm b) = w a b := by
              simpa using (hwφ (φ.symm a) (φ.symm b)).symm
            rw [hw'])
    rw [hsum, weightedDist_map_iso φ hwφ u v]; exact hflow.2.2.2.1
  · rw [sum_neighborFinset_iso φ i (fun j' ↦ g (φ.symm i) j')]
    simpa [φ.symm_apply_eq] using hflow.2.2.2.2 (φ.symm i)

section WithFiniteGraph

variable (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Assembling per-commodity flows into a fractional feasible `(AB)` solution. -/
lemma isABFractionalFeasible_of_commodityFlows
    {w : V → V → ℝ} {hw : ∀ x y, w x y = w y x} {α : ℝ} {K : Finset (Sym2 V)}
    {x : Sym2 V → ℝ} {f : Sym2 V → V → V → ℝ}
    (hx : ∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1)
    (hf : ∀ k ∈ K, IsABCommodityFlow G w hw α x k.out.1 k.out.2 (f k)) :
    IsABFractionalFeasible G w hw α K x f :=
  ⟨hx, fun k hk ↦ (hf k hk).1, fun k hk ↦ (hf k hk).2.1, fun k hk ↦ (hf k hk).2.2.1,
    fun k hk ↦ (hf k hk).2.2.2.1, fun k hk ↦ (hf k hk).2.2.2.2⟩

/-- `IsABFractionalFeasible` decomposes into `[0, 1]` edge bounds and per-commodity flows. -/
lemma isABFractionalFeasible_iff_commodityFlows
    {w : V → V → ℝ} {hw : ∀ x y, w x y = w y x} {α : ℝ} {K : Finset (Sym2 V)}
    {x : Sym2 V → ℝ} {f : Sym2 V → V → V → ℝ} :
    IsABFractionalFeasible G w hw α K x f ↔
      (∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1) ∧
      ∀ k ∈ K, IsABCommodityFlow G w hw α x k.out.1 k.out.2 (f k) :=
  ⟨fun h ↦ ⟨h.1, fun k hk ↦
      ⟨h.2.1 k hk, h.2.2.1 k hk, h.2.2.2.1 k hk, h.2.2.2.2.1 k hk, h.2.2.2.2.2 k hk⟩⟩,
    fun h ↦ isABFractionalFeasible_of_commodityFlows G h.1 h.2⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma orient_pair_iff (P : V → V → (V → V → ℝ) → Prop)
    (hrev : ∀ {u v g}, P u v g → P v u (fun i j ↦ g j i))
    {u₁ v₁ u₂ v₂ : V} (heq : s(u₁, v₁) = s(u₂, v₂)) :
    (∃ g, P u₁ v₁ g) ↔ (∃ g, P u₂ v₂ g) := by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Iff.rfl
  · exact ⟨fun ⟨g, hg⟩ ↦ ⟨fun i j ↦ g j i, hrev hg⟩,
      fun ⟨g, hg⟩ ↦ ⟨fun i j ↦ g j i, hrev hg⟩⟩

/-- **Orientation invariance of `(AB)` (with unreachable variable fixing)**: fractional feasibility
is independent of the choice of endpoint orientation `(orient k).1 → (orient k).2` for each
terminal pair `k ∈ K`. -/
theorem isABFractionalFeasible_orient_iff
    {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) {α : ℝ} {K : Finset (Sym2 V)}
    {x : Sym2 V → ℝ} (orient : Sym2 V → V × V)
    (horient : ∀ k ∈ K, s((orient k).1, (orient k).2) = k) :
    (∃ f, IsABFractionalFeasible G w hw α K x f ∧ IsABUnreachableFixed G w α K f) ↔
      (∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1) ∧
      ∀ k ∈ K, ∃ g, IsABCommodityFlow G w hw α x (orient k).1 (orient k).2 g ∧
        IsABCommodityUnreachableFixed G w α (orient k).1 (orient k).2 g := by
  classical
  let P : V → V → (V → V → ℝ) → Prop := fun u v g ↦
    IsABCommodityFlow G w hw α x u v g ∧ IsABCommodityUnreachableFixed G w α u v g
  have hrev : ∀ {u v g}, P u v g → P v u (fun i j ↦ g j i) :=
    fun ⟨h1, h2⟩ ↦ ⟨h1.reverse, h2.reverse hw⟩
  constructor
  · rintro ⟨f, hab, hfix⟩
    rw [isABFractionalFeasible_iff_commodityFlows] at hab
    refine ⟨hab.1, fun k hk ↦ (orient_pair_iff P hrev
      ((Quot.out_eq k).trans (horient k hk).symm)).mp ⟨f k, hab.2 k hk, hfix k hk⟩⟩
  · rintro ⟨hx, hall⟩
    have h' : ∀ k ∈ K, ∃ g, P k.out.1 k.out.2 g := fun k hk ↦
      (orient_pair_iff P hrev ((Quot.out_eq k).trans (horient k hk).symm)).mpr (hall k hk)
    let f : Sym2 V → V → V → ℝ := fun k i j ↦
      if hk : k ∈ K then Classical.choose (h' k hk) i j else 0
    have hfk : ∀ k (hk : k ∈ K), f k = Classical.choose (h' k hk) := fun k hk ↦ by
      ext i j; simp [f, hk]
    exact ⟨f, isABFractionalFeasible_of_commodityFlows G hx fun k hk ↦
        (hfk k hk).symm ▸ (Classical.choose_spec (h' k hk)).1,
      fun k hk ↦ (hfk k hk).symm ▸ (Classical.choose_spec (h' k hk)).2⟩

/-- **Orientation invariance of unfixed `(AB)`**: fractional feasibility without unreachable
variable fixing is likewise independent of endpoint orientation. -/
theorem isABFractionalFeasible_unfixed_orient_iff
    {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) {α : ℝ} {K : Finset (Sym2 V)}
    {x : Sym2 V → ℝ} (orient : Sym2 V → V × V)
    (horient : ∀ k ∈ K, s((orient k).1, (orient k).2) = k) :
    (∃ f, IsABFractionalFeasible G w hw α K x f) ↔
      (∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1) ∧
      ∀ k ∈ K, ∃ g, IsABCommodityFlow G w hw α x (orient k).1 (orient k).2 g := by
  classical
  let P : V → V → (V → V → ℝ) → Prop := fun u v g ↦ IsABCommodityFlow G w hw α x u v g
  have hrev : ∀ {u v g}, P u v g → P v u (fun i j ↦ g j i) := fun h ↦ h.reverse
  constructor
  · rintro ⟨f, hab⟩
    rw [isABFractionalFeasible_iff_commodityFlows] at hab
    refine ⟨hab.1, fun k hk ↦ (orient_pair_iff P hrev
      ((Quot.out_eq k).trans (horient k hk).symm)).mp ⟨f k, hab.2 k hk⟩⟩
  · rintro ⟨hx, hall⟩
    have h' : ∀ k ∈ K, ∃ g, P k.out.1 k.out.2 g := fun k hk ↦
      (orient_pair_iff P hrev ((Quot.out_eq k).trans (horient k hk).symm)).mpr (hall k hk)
    let f : Sym2 V → V → V → ℝ := fun k i j ↦
      if hk : k ∈ K then Classical.choose (h' k hk) i j else 0
    have hfk : ∀ k (hk : k ∈ K), f k = Classical.choose (h' k hk) := fun k hk ↦ by
      ext i j; simp [f, hk]
    exact ⟨f, isABFractionalFeasible_of_commodityFlows G hx fun k hk ↦
      (hfk k hk).symm ▸ Classical.choose_spec (h' k hk)⟩

/-- A convex combination of unit flows along simple `u`–`v`-paths whose average weight is at most
`α * d_G(u, v)` and whose edge usage is at most `x e` on every `e ∈ G.edgeFinset` satisfies
`IsABCommodityFlow`. -/
theorem isABCommodityFlow_convexCombPaths
    {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) {α : ℝ} {x : Sym2 V → ℝ}
    {u v : V} {m : ℕ} (μ : Fin m → ℝ) (ps : Fin m → G.Path u v)
    (hμ_nonneg : ∀ t, 0 ≤ μ t) (hμ_sum : ∑ t, μ t = 1)
    (hstretch : (∑ t, μ t * (ps t).val.weight w) ≤ α * G.weightedDist w u v)
    (hcap : ∀ e ∈ G.edgeFinset,
      (∑ t ∈ Finset.univ.filter (fun t ↦ e ∈ (ps t).val.edges), μ t) ≤ x e) :
    IsABCommodityFlow G w hw α x u v
      (fun i j ↦ ∑ t : Fin m, μ t * walkArcIndicator (ps t).val i j) := by
  refine ⟨fun i j _ ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, ?_, fun i ↦ ?_⟩
  · exact ⟨Finset.sum_nonneg fun t _ ↦ mul_nonneg (hμ_nonneg t) (walkArcIndicator_nonneg _ _ _),
      (Finset.sum_le_sum fun t _ ↦
        mul_le_of_le_one_right (hμ_nonneg t) (walkArcIndicator_le_one _ _ _)).trans_eq hμ_sum⟩
  · have hcomm :
        (∑ j ∈ G.neighborFinset i,
          ((∑ t : Fin m, μ t * walkArcIndicator (ps t).val i j) -
            (∑ t : Fin m, μ t * walkArcIndicator (ps t).val j i))) =
        ∑ t : Fin m, μ t * ∑ j ∈ G.neighborFinset i,
          (walkArcIndicator (ps t).val i j - walkArcIndicator (ps t).val j i) := by
      simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hcomm]
    simp_rw [walk_kirchhoff_ind G _ (ps _).2 i]
    rw [← Finset.sum_mul, hμ_sum, one_mul]
  · have hsum :
        (∑ t : Fin m, μ t * walkArcIndicator (ps t).val i j) +
          (∑ t : Fin m, μ t * walkArcIndicator (ps t).val j i) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ s(i, j) ∈ (ps t).val.edges), μ t := by
      rw [← Finset.sum_add_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← mul_add]
      by_cases hmem : s(i, j) ∈ (ps t).val.edges
      · rw [walkArcIndicator_add_symm_of_mem (ps t).2.isTrail hmem, mul_one, ite_eq_left hmem]
      · rw [walkArcIndicator_add_symm_of_notMem hmem, mul_zero, ite_eq_right hmem]
    rw [hsum]; exact hcap s(i, j) (mem_edgeFinset.mpr hij)
  · let stretchEdge : Fin m → Sym2 V → ℝ := fun t ↦
      Sym2.lift ⟨fun i j ↦
        w i j * (walkArcIndicator (ps t).val i j + walkArcIndicator (ps t).val j i),
        fun i j ↦ by simp only [hw i j, add_comm]⟩
    have hcomm :
        (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j ↦
            w i j * ((∑ t : Fin m, μ t * walkArcIndicator (ps t).val i j) +
              (∑ t : Fin m, μ t * walkArcIndicator (ps t).val j i)),
          fun i j ↦ by simp only [hw i j, add_comm]⟩ e) =
        ∑ t : Fin m, μ t * ∑ e ∈ G.edgeFinset, stretchEdge t e := by
      have hterm : ∀ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun i j ↦
              w i j * ((∑ t : Fin m, μ t * walkArcIndicator (ps t).val i j) +
                (∑ t : Fin m, μ t * walkArcIndicator (ps t).val j i)),
            fun i j ↦ by simp only [hw i j, add_comm]⟩ e =
          ∑ t : Fin m, μ t * stretchEdge t e := fun e _ ↦ by
        induction e using Sym2.ind with
        | _ i j =>
          dsimp only [stretchEdge]; simp only [Sym2.lift_mk]
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ ↦ by rw [← mul_add]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hcomm]
    have hinner : (∑ t : Fin m, μ t * ∑ e ∈ G.edgeFinset, stretchEdge t e) =
        ∑ t : Fin m, μ t * (ps t).val.weight w :=
      Finset.sum_congr rfl fun t _ ↦ by
        dsimp only [stretchEdge]; rw [abFlowStretch_walk_indicator G (ps t) w hw]
    exact hinner.le.trans hstretch
  · rw [Finset.sum_comm]
    calc (∑ t : Fin m, ∑ j ∈ G.neighborFinset i, μ t * walkArcIndicator (ps t).val i j)
        = ∑ t : Fin m, μ t * ∑ j ∈ G.neighborFinset i, walkArcIndicator (ps t).val i j :=
            Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ t : Fin m, μ t * (if i ≠ v then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun t _ ↦
              mul_le_mul_of_nonneg_left (walk_outflow_le_ind G _ (ps t).2 i) (hμ_nonneg t)
      _ = if i ≠ v then 1 else 0 := by rw [← Finset.sum_mul, hμ_sum, one_mul]

end WithFiniteGraph

end CommodityFlows

end Papers.arxiv_2406_19164
