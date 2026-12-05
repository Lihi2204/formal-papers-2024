module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svein Høgemo, "Tight Approximation Bounds
   on a Simple Algorithm for Minimum Average Search Time in Trees", arXiv:2402.05560,
   https://arxiv.org/abs/2402.05560. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05560.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Augmented Trees and EPT Splitting

This module formalizes Section 3's structural tools from `arXiv:2402.05560`:
* **Augmented tree** (`main.tex:187-191`): `SubdivTree`, `augTree`, and `augEptSum`, subdividing
  the edge to the smaller-weight child of each internal node and measuring the weighted sum of leaf
  depths.
* **Lemma 1** (`lemma:augmented`, `main.tex:193-208`):
  `augEptSum w T ≤ (3 / 2) * T.eptSumWeighted w` for every full binary tree `T` and nonnegative
  vertex weights `w` (and the unweighted corollary).
* **Splitting** (`def:splitting`, `main.tex:212-214`): `restrictEPT` and `splitSide`, proved to
  agree with the lowest-ancestor characterization.
* **Observation 1** (`rmk:splitting`, `main.tex:216-221`): `splitSide_isEPTOn`.
* **Lemma 2** (`lem:splitting`, `main.tex:223-228`): `eptSumWeighted_splitSide_add_lt` and
  `eptSumUnweighted_splitEPT_add_lt`, together with the augmented splitting bounds used in
  Cases 5, 6, and 7 of Theorem 2.

## Main definitions

* `Papers.arxiv_2402_05560.SubdivTree`: rooted tree allowing unary subdivision nodes and binary
  edge-split nodes.
* `Papers.arxiv_2402_05560.augTree`, `augEptSum`: augmented tree `aug(T)` and its EPT-sum.
* `Papers.arxiv_2402_05560.restrictEPT`, `splitSide`, `splitEPT`: splitting of an EPT along an
  edge `s(u, v)`.

## Main results

* `Papers.arxiv_2402_05560.eptSum_augTree_le`: Lemma 1 (`lemma:augmented`).
* `Papers.arxiv_2402_05560.splitSide_isEPTOn`: Observation 1 (`rmk:splitting`).
* `Papers.arxiv_2402_05560.eptSumWeighted_splitSide_add_lt`,
  `Papers.arxiv_2402_05560.eptSumUnweighted_splitEPT_add_lt`: Lemma 2 (`lem:splitting`).
* `Papers.arxiv_2402_05560.augEptSum_splitSide_two_min_le`,
  `Papers.arxiv_2402_05560.augEptSum_splitSide_asym_le`: augmented splitting bounds for
  Theorem 2.
-/

public section

namespace Papers.arxiv_2402_05560

open SimpleGraph

/-! ### Augmented Trees and Lemma 1 (`main.tex:187-208`) -/

/-- A rooted tree with leaves in `V`, unary subdivision nodes, and binary internal nodes labeled
by `E` (used to represent the augmented tree `aug(T)` of Definition 3, `main.tex:187-191`). -/
inductive SubdivTree (V : Type*) (E : Type*) where
  | leaf (v : V) : SubdivTree V E
  | subdiv (child : SubdivTree V E) : SubdivTree V E
  | node (edge : E) (left right : SubdivTree V E) : SubdivTree V E
  deriving DecidableEq

namespace SubdivTree

variable {V E : Type*}

/-- Sum of vertex weights `w` over the leaves of a `SubdivTree`. -/
def weight (w : V → ℝ) : SubdivTree V E → ℝ
  | .leaf v => w v
  | .subdiv c => c.weight w
  | .node _ l r => l.weight w + r.weight w

/-- Weighted sum of leaf depths starting from accumulated depth `d`. -/
def depthSumAux (w : V → ℝ) (d : ℕ) : SubdivTree V E → ℝ
  | .leaf v => w v * (d : ℝ)
  | .subdiv c => c.depthSumAux w (d + 1)
  | .node _ l r => l.depthSumAux w (d + 1) + r.depthSumAux w (d + 1)

/-- EPT-sum of a subdivided tree, defined as the weighted sum of depths of all leaves
(`main.tex:191`). -/
def eptSum (w : V → ℝ) (t : SubdivTree V E) : ℝ :=
  t.depthSumAux w 0

theorem depthSumAux_add (w : V → ℝ) (d k : ℕ) (t : SubdivTree V E) :
    t.depthSumAux w (d + k) = t.depthSumAux w d + (k : ℝ) * t.weight w := by
  induction t generalizing d with
  | leaf v =>
    simp only [depthSumAux, weight, Nat.cast_add]
    ring
  | subdiv c ih =>
    have h1 : d + k + 1 = (d + 1) + k := by omega
    simp only [depthSumAux, weight, h1, ih]
  | node _ l r ihl ihr =>
    have h1 : d + k + 1 = (d + 1) + k := by omega
    simp only [depthSumAux, weight, h1, ihl, ihr]
    ring

@[simp]
theorem eptSum_leaf (w : V → ℝ) (v : V) : (SubdivTree.leaf v : SubdivTree V E).eptSum w = 0 := by
  simp [eptSum, depthSumAux]

@[simp]
theorem eptSum_subdiv (w : V → ℝ) (c : SubdivTree V E) :
    (SubdivTree.subdiv c).eptSum w = c.eptSum w + c.weight w := by
  have h := depthSumAux_add w 0 1 c
  simpa [eptSum, depthSumAux] using h

@[simp]
theorem eptSum_node (w : V → ℝ) (e : E) (l r : SubdivTree V E) :
    (SubdivTree.node e l r).eptSum w = l.eptSum w + r.eptSum w + (l.weight w + r.weight w) := by
  have hl := depthSumAux_add w 0 1 l
  have hr := depthSumAux_add w 0 1 r
  simp only [eptSum, depthSumAux, zero_add, Nat.cast_one, one_mul] at hl hr ⊢
  linarith

end SubdivTree

section AugmentedTree

variable {V : Type*}

/-- **Definition 3 (Augmented tree)** (`main.tex:187-189`):
Given a full binary tree `T` and vertex weights `w`, subdivide the edge from each internal node to
a child of smaller (or equal) total weight once. -/
noncomputable def augTree (w : V → ℝ) : FullEPT V → SubdivTree V (Sym2 V)
  | .leaf v => .leaf v
  | .node e l r =>
      by classical
      exact if r.weight w ≤ l.weight w then
        .node e (augTree w l) (.subdiv (augTree w r))
      else
        .node e (.subdiv (augTree w l)) (augTree w r)

/-- Total leaf weight of `augTree w T` equals `T.weight w`. -/
@[simp]
theorem weight_augTree (w : V → ℝ) (T : FullEPT V) :
    (augTree w T).weight w = T.weight w := by
  classical
  induction T with
  | leaf v => simp [augTree, SubdivTree.weight]
  | node e l r ihl ihr =>
    simp only [augTree]
    split_ifs <;> simp [SubdivTree.weight, ihl, ihr]

/-- EPT-sum of the augmented tree `aug(T)` (`main.tex:191`). -/
noncomputable def augEptSum (w : V → ℝ) (T : FullEPT V) : ℝ :=
  (augTree w T).eptSum w

@[simp]
theorem augEptSum_leaf (w : V → ℝ) (v : V) : augEptSum w (.leaf v) = 0 := by
  simp [augEptSum, augTree]

/-- Exact recurrence for `augEptSum` matching `main.tex:204`: subdividing the lighter child adds
`min(w(l), w(r))` to the root contribution `w(l) + w(r)`. -/
@[simp]
theorem augEptSum_node (w : V → ℝ) (e : Sym2 V) (l r : FullEPT V) :
    augEptSum w (.node e l r) =
      augEptSum w l + augEptSum w r + (l.weight w + r.weight w) +
        min (l.weight w) (r.weight w) := by
  classical
  simp only [augEptSum, augTree]
  split_ifs with h
  · simp only [SubdivTree.eptSum_node, SubdivTree.eptSum_subdiv, SubdivTree.weight, weight_augTree,
      min_eq_right h]
    ring
  · have hlt : l.weight w ≤ r.weight w := le_of_not_ge h
    simp only [SubdivTree.eptSum_node, SubdivTree.eptSum_subdiv, SubdivTree.weight, weight_augTree,
      min_eq_left hlt]
    ring

theorem augEptSum_swap (w : V → ℝ) (e : Sym2 V) (l r : FullEPT V) :
    augEptSum w (.node e r l) = augEptSum w (.node e l r) := by
  simp only [augEptSum_node, add_comm (r.weight w) (l.weight w),
    min_comm (r.weight w) (l.weight w)]
  ring

/-- **Lemma 1** (`lemma:augmented`, `main.tex:193-208`):
For any full binary tree `T` and real vertex weights `w`,
`EPT-sum(aug(T)) ≤ (3 / 2) * EPT-sum(T)`. -/
theorem eptSum_augTree_le {w : V → ℝ} (T : FullEPT V) :
    augEptSum w T ≤ (3 / 2 : ℝ) * T.eptSumWeighted w := by
  induction T with
  | leaf v => simp
  | node e l r ihl ihr =>
    rw [augEptSum_node, FullEPT.eptSumWeighted_node]
    have hmin : min (l.weight w) (r.weight w) ≤ (l.weight w + r.weight w) / 2 := by
      rcases le_total (l.weight w) (r.weight w) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    linarith

/-- Unweighted specialization of Lemma 1 (`lemma:augmented`, `main.tex:193-195`). -/
theorem eptSum_augTree_le_unweighted (T : FullEPT V) :
    augEptSum (fun _ ↦ 1) T ≤ (3 / 2 : ℝ) * (T.eptSumUnweighted : ℝ) := by
  rw [FullEPT.eptSumUnweighted_cast]
  exact eptSum_augTree_le T

end AugmentedTree

/-! ### Splitting of an EPT (`def:splitting`, `rmk:splitting`, `lem:splitting`, `main.tex:212-228`)
-/

section Splitting

variable {V : Type*}

/-- Restrict a full binary EPT `T` to the leaf subset `A : Set V`, retaining every internal node
whose two subtrees both intersect `A` and promoting the surviving child otherwise. -/
noncomputable def restrictEPT (A : Set V) : FullEPT V → Option (FullEPT V)
  | .leaf v => by classical exact if v ∈ A then some (.leaf v) else none
  | .node e l r =>
      match restrictEPT A l, restrictEPT A r with
      | none, none => none
      | some l', none => some l'
      | none, some r' => some r'
      | some l', some r' => some (.node e l' r')

/-- **Definition 4 (Splitting)** (`def:splitting`, `main.tex:212-214`):
The `u`-component tree `T^u` obtained by splitting `T` along the edge `s(u, v)`, retaining the
leaves in `compSide G u v` and contracting out edges outside `compSide G u v`. -/
noncomputable def splitSide (G : SimpleGraph V) (u v : V) (T : FullEPT V) : FullEPT V :=
  (restrictEPT (compSide G u v) T).getD (.leaf u)

/-- The pair `(T^u, T^v)` obtained by splitting `T` along an edge `s(u, v)` (`def:splitting`). -/
noncomputable def splitEPT (G : SimpleGraph V) (u v : V) (T : FullEPT V) : FullEPT V × FullEPT V :=
  (splitSide G u v T, splitSide G v u T)

/-- Equation lemma for `restrictEPT` on a `node`. -/
theorem restrictEPT_node (A : Set V) (e : Sym2 V) (l r : FullEPT V) :
    restrictEPT A (.node e l r) =
      match restrictEPT A l, restrictEPT A r with
      | none, none => none
      | some l', none => some l'
      | none, some r' => some r'
      | some l', some r' => some (.node e l' r') := by
  rw [restrictEPT]
  cases restrictEPT A l <;> cases restrictEPT A r <;> rfl

/-- Equation lemma relating `splitSide` to `restrictEPT`. -/
theorem splitSide_eq_getD (G : SimpleGraph V) (u v : V) (T : FullEPT V) :
    splitSide G u v T = (restrictEPT (compSide G u v) T).getD (.leaf u) := by
  simp [splitSide]

/-- If every leaf of a valid EPT `T` on `S₀` lies inside `A`, then `restrictEPT A T = some T`. -/
theorem restrictEPT_eq_some_of_subset {G : SimpleGraph V} {A S₀ : Set V} {T₀ : FullEPT V}
    (hT₀ : IsEPTOn G S₀ T₀) (hsub : S₀ ⊆ A) : restrictEPT A T₀ = some T₀ := by
  classical
  induction hT₀ with
  | leaf x =>
    have hx : x ∈ A := hsub rfl
    simp [restrictEPT, hx]
  | node _ _ _ _ _ ih1 ih2 =>
    rw [restrictEPT, ih1 (Set.inter_subset_left.trans hsub),
      ih2 (Set.inter_subset_left.trans hsub)]

theorem restrictEPT_eq_none_of_disjoint {A : Set V} {T : FullEPT V} (h : Disjoint T.leaves A) :
    restrictEPT A T = none := by
  classical
  induction T with
  | leaf v =>
    have hv : v ∉ A := Set.disjoint_left.mp h (by simp)
    simp [restrictEPT, hv]
  | node e l r ihl ihr =>
    rw [FullEPT.leaves_node] at h
    have hl : Disjoint l.leaves A := h.mono_left Set.subset_union_left
    have hr : Disjoint r.leaves A := h.mono_left Set.subset_union_right
    simp [restrictEPT, ihl hl, ihr hr]

/-- Restricting a valid EPT `T` of `G[S]` to any connected subset `A` intersecting `S` produces a
valid EPT of `G[S ∩ A]`. -/
theorem restrictEPT_eq_some_and_isEPTOn {G : SimpleGraph V} (hG : G.IsTree) {S A : Set V}
    (hA : (G.induce A).Connected) {T : FullEPT V} (hT : IsEPTOn G S T)
    (hne : (S ∩ A).Nonempty) :
    ∃ T' : FullEPT V, restrictEPT A T = some T' ∧ IsEPTOn G (S ∩ A) T' := by
  classical
  induction hT with
  | leaf v =>
    obtain ⟨x, hx1, hx2⟩ := hne
    have hxv : x = v := hx1
    rw [hxv] at hx2
    have hEq : ({v} : Set V) ∩ A = {v} := by
      ext y; simp [hx2]
    refine ⟨.leaf v, by simp [restrictEPT, hx2], ?_⟩
    rw [hEq]
    exact IsEPTOn.leaf v
  | @node S a b l r ha hb hab hl hr ihl ihr =>
    let S₁ := S ∩ compSide G a b
    let S₂ := S ∩ compSide G b a
    have hunion : S₁ ∪ S₂ = S := by
      dsimp only [S₁, S₂]
      rw [← Set.inter_union_distrib_left, union_compSide hG hab, Set.inter_univ]
    have hdisj : Disjoint S₁ S₂ :=
      (disjoint_compSide hG hab).mono Set.inter_subset_right Set.inter_subset_right
    by_cases h1 : (S₁ ∩ A).Nonempty
    · obtain ⟨l', hl_eq, hl'⟩ := ihl h1
      by_cases h2 : (S₂ ∩ A).Nonempty
      · obtain ⟨r', hr_eq, hr'⟩ := ihr h2
        obtain ⟨x, hx₁, hxA⟩ := h1
        obtain ⟨y, hy₂, hyA⟩ := h2
        obtain ⟨p, _⟩ := hA.exists_isPath ⟨x, hxA⟩ ⟨y, hyA⟩
        let pG := p.map (SimpleGraph.Embedding.induce A).toHom
        have hnot : ¬ (G.deleteEdges {s(a, b)}).Reachable x y := by
          intro hxy
          have hxb : (G.deleteEdges {s(a, b)}).Reachable a b := by
            have hyb : (G.deleteEdges {s(a, b)}).Reachable b y := by
              rw [← Sym2.eq_swap]; exact mem_compSide_iff.mp hy₂.2
            exact (mem_compSide_iff.mp hx₁.2).trans (hxy.trans hyb.symm)
          exact not_mem_compSide_other hG hab (mem_compSide_iff.mpr hxb)
        have he_mem : s(a, b) ∈ pG.edges := pG.mem_edges_of_not_reachable_deleteEdges hnot
        have haA : a ∈ A := by
          have hs := pG.fst_mem_support_of_mem_edges he_mem
          rw [SimpleGraph.Walk.support_map] at hs
          obtain ⟨⟨z, hz⟩, _, rfl⟩ := List.mem_map.mp hs
          exact hz
        have hbA : b ∈ A := by
          have hs := pG.snd_mem_support_of_mem_edges he_mem
          rw [SimpleGraph.Walk.support_map] at hs
          obtain ⟨⟨z, hz⟩, _, rfl⟩ := List.mem_map.mp hs
          exact hz
        have hEqU : (S₁ ∩ A) ∪ (S₂ ∩ A) = S ∩ A := by
          rw [← Set.union_inter_distrib_right, hunion]
        refine ⟨.node s(a, b) l' r', by simp [restrictEPT, hl_eq, hr_eq], ?_⟩
        rw [← hEqU]
        exact hl'.glue hG hr' (hdisj.mono Set.inter_subset_left Set.inter_subset_left) hab
          ⟨⟨ha, mem_compSide_self⟩, haA⟩ ⟨⟨hb, mem_compSide_self⟩, hbA⟩
      · have h2_empty : S₂ ∩ A = ∅ := Set.not_nonempty_iff_eq_empty.mp h2
        have hdisj2 : Disjoint r.leaves A := by
          rw [hr.leaves_eq hG, Set.disjoint_iff_inter_eq_empty]
          exact h2_empty
        have hr_none : restrictEPT A r = none := restrictEPT_eq_none_of_disjoint hdisj2
        have hEq1 : S₁ ∩ A = S ∩ A := by
          rw [← hunion, Set.union_inter_distrib_right, h2_empty, Set.union_empty]
        refine ⟨l', by simp [restrictEPT, hl_eq, hr_none], ?_⟩
        rw [← hEq1]
        exact hl'
    · have h1_empty : S₁ ∩ A = ∅ := Set.not_nonempty_iff_eq_empty.mp h1
      have h2 : (S₂ ∩ A).Nonempty := by
        obtain ⟨x, hxS, hxA⟩ := hne
        rw [← hunion] at hxS
        rcases hxS with hx₁ | hx₂
        · exact False.elim (h1 ⟨x, hx₁, hxA⟩)
        · exact ⟨x, hx₂, hxA⟩
      obtain ⟨r', hr_eq, hr'⟩ := ihr h2
      have hdisj1 : Disjoint l.leaves A := by
        rw [hl.leaves_eq hG, Set.disjoint_iff_inter_eq_empty]
        exact h1_empty
      have hl_none : restrictEPT A l = none := restrictEPT_eq_none_of_disjoint hdisj1
      have hEq2 : S₂ ∩ A = S ∩ A := by
        rw [← hunion, Set.union_inter_distrib_right, h1_empty, Set.empty_union]
      refine ⟨r', by simp [restrictEPT, hl_none, hr_eq], ?_⟩
      rw [← hEq2]
      exact hr'

/-- **Observation 1** (`rmk:splitting`, `main.tex:216-221`):
Splitting an EPT `T` of `G[S]` along an edge `s(u, v)` of `G[S]` yields valid EPTs of the two
components `G[S ∩ compSide G u v]` and `G[S ∩ compSide G v u]`. -/
theorem splitSide_isEPTOn {G : SimpleGraph V} (hG : G.IsTree) {S : Set V} {u v : V}
    {T : FullEPT V} (hT : IsEPTOn G S T) (hu : u ∈ S) :
    IsEPTOn G (S ∩ compSide G u v) (splitSide G u v T) := by
  have hconn : (G.induce (compSide G u v)).Connected := connected_induce_compSide hG
  obtain ⟨T', hEq, hT'⟩ :=
    restrictEPT_eq_some_and_isEPTOn hG hconn hT ⟨u, hu, mem_compSide_self⟩
  simpa [splitSide, hEq] using hT'

/-- Observation 1 (`rmk:splitting`) for full trees: `(T^u, T^v)` are EPTs of `G_u` and `G_v`. -/
theorem splitEPT_isEPT {G : SimpleGraph V} (hG : G.IsTree) {u v : V} {T : FullEPT V}
    (hT : IsEPT G T) :
    IsEPTOn G (compSide G u v) (splitEPT G u v T).1 ∧
    IsEPTOn G (compSide G v u) (splitEPT G u v T).2 := by
  have h1 := splitSide_isEPTOn hG (v := v) (isEPT_iff.mp hT) (Set.mem_univ u)
  have h2 := splitSide_isEPTOn hG (v := u) (isEPT_iff.mp hT) (Set.mem_univ v)
  simpa [splitEPT, Set.univ_inter] using And.intro h1 h2

/-- Ancestor relation on edges/nodes in a `FullEPT`: `e₁` is a strict ancestor of `e₂` if `e₂`
appears inside a proper subtree below the internal node `e₁`. -/
def IsStrictEdgeAncestor (e₁ e₂ : Sym2 V) : FullEPT V → Prop
  | .leaf _ => False
  | .node e l r =>
      (e = e₁ ∧ (e₂ ∈ l.edges ∨ e₂ ∈ r.edges)) ∨
      IsStrictEdgeAncestor e₁ e₂ l ∨
      IsStrictEdgeAncestor e₁ e₂ r

/-- **Lowest-ancestor characterization of Definition 4** (`def:splitting`, `main.tex:212-214`):
The edges of `splitSide G u v T` are precisely the edges of `G[S ∩ compSide G u v]`, and the
strict ancestor order on edges in `splitSide G u v T` is the restriction of the strict ancestor
order in `T`. Consequently, every edge's parent in `T^u` is its lowest ancestor in `T` belonging
to `G_u`. -/
theorem splitSide_edges_and_ancestor {G : SimpleGraph V} (hG : G.IsTree) {S : Set V} {u v : V}
    {T : FullEPT V} (hT : IsEPTOn G S T) (hu : u ∈ S) :
    (splitSide G u v T).edges = {e : Sym2 V | IsEdgeIn G (S ∩ compSide G u v) e} ∧
    ∀ e₁ e₂ : Sym2 V, IsEdgeIn G (S ∩ compSide G u v) e₁ → IsEdgeIn G (S ∩ compSide G u v) e₂ →
      (IsStrictEdgeAncestor e₁ e₂ (splitSide G u v T) ↔ IsStrictEdgeAncestor e₁ e₂ T) := by
  have hT' := splitSide_isEPTOn hG (v := v) hT hu
  refine ⟨hT'.edges_eq hG, ?_⟩
  suffices hgen : ∀ (A : Set V), (G.induce A).Connected → ∀ {S : Set V} {T T' : FullEPT V},
      IsEPTOn G S T → restrictEPT A T = some T' →
      ∀ e₁ e₂ : Sym2 V, IsEdgeIn G (S ∩ A) e₁ → IsEdgeIn G (S ∩ A) e₂ →
        (IsStrictEdgeAncestor e₁ e₂ T' ↔ IsStrictEdgeAncestor e₁ e₂ T) by
    obtain ⟨T', hEq, _⟩ := restrictEPT_eq_some_and_isEPTOn hG (A := compSide G u v)
      (connected_induce_compSide hG) hT ⟨u, hu, mem_compSide_self⟩
    intro e₁ e₂ he₁ he₂
    rw [splitSide, hEq, Option.getD_some]
    exact hgen (compSide G u v) (connected_induce_compSide hG) hT hEq e₁ e₂ he₁ he₂
  intro A hA S T T' hT hres
  have hanc_mem : ∀ {T₀ : FullEPT V} {a₁ a₂ : Sym2 V},
      IsStrictEdgeAncestor a₁ a₂ T₀ → a₁ ∈ T₀.edges ∧ a₂ ∈ T₀.edges := by
    intro T₀ a₁ a₂ h
    induction T₀ with
    | leaf _ => exact False.elim h
    | node e t1 t2 ih1 ih2 =>
      simp only [FullEPT.edges_node, Set.mem_union, Set.mem_singleton_iff]
      rcases h with ⟨rfl, h2 | h2⟩ | h1 | h2
      · exact ⟨Or.inl (Or.inl rfl), Or.inl (Or.inr h2)⟩
      · exact ⟨Or.inl (Or.inl rfl), Or.inr h2⟩
      · exact ⟨Or.inl (Or.inr (ih1 h1).1), Or.inl (Or.inr (ih1 h1).2)⟩
      · exact ⟨Or.inr (ih2 h2).1, Or.inr (ih2 h2).2⟩
  induction hT generalizing T' with
  | leaf x =>
    intro e₁ _ he₁ _
    obtain ⟨a, b, _, ha, hb, hab⟩ := isEdgeIn_iff.mp he₁
    have ha' : a = x := ha.1
    have hb' : b = x := hb.1
    exact False.elim (hab.ne (ha'.trans hb'.symm))
  | @node S a b l r ha hb hab hl hr ihl ihr =>
    let S₁ := S ∩ compSide G a b
    let S₂ := S ∩ compSide G b a
    have hunion : S₁ ∪ S₂ = S := by
      dsimp only [S₁, S₂]
      rw [← Set.inter_union_distrib_left, union_compSide hG hab, Set.inter_univ]
    have hdisj : Disjoint S₁ S₂ :=
      (disjoint_compSide hG hab).mono Set.inter_subset_right Set.inter_subset_right
    intro e₁ e₂ he₁ he₂
    have hEdgeDisj : ∀ {e : Sym2 V}, IsEdgeIn G S₁ e → IsEdgeIn G S₂ e → False := by
      intro e h1 h2
      obtain ⟨p, q, rfl, hp1, _, _⟩ := isEdgeIn_iff.mp h1
      obtain ⟨p', q', heq, hp2, hq2, _⟩ := isEdgeIn_iff.mp h2
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Set.disjoint_left.mp hdisj hp1 hp2
      · exact Set.disjoint_left.mp hdisj hp1 hq2
    cases hrl : restrictEPT A l with
    | none =>
      cases hrr : restrictEPT A r with
      | none => simp [restrictEPT, hrl, hrr] at hres
      | some r' =>
        simp only [restrictEPT, hrl, hrr, Option.some.injEq] at hres
        subst hres
        have hS₁_empty : S₁ ∩ A = ∅ := by
          by_contra hne
          obtain ⟨_, hsome, _⟩ :=
            restrictEPT_eq_some_and_isEPTOn hG hA hl (Set.nonempty_iff_ne_empty.mpr hne)
          simp [hrl] at hsome
        have hS₂_eq : S₂ ∩ A = S ∩ A := by
          rw [← hunion, Set.union_inter_distrib_right, hS₁_empty, Set.empty_union]
        have he₁' : IsEdgeIn G (S₂ ∩ A) e₁ := hS₂_eq.symm ▸ he₁
        have he₂' : IsEdgeIn G (S₂ ∩ A) e₂ := hS₂_eq.symm ▸ he₂
        have hne_ab : s(a, b) ≠ e₁ := by
          intro hEq
          subst hEq
          obtain ⟨p, q, hpq, hp, hq, _⟩ := isEdgeIn_iff.mp he₁'
          rcases Sym2.eq_iff.mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact not_mem_compSide_other hG hab.symm hp.1.2
          · exact not_mem_compSide_other hG hab.symm hq.1.2
        have hnot_l : ¬ IsStrictEdgeAncestor e₁ e₂ l := by
          intro hanc
          have he₁_l : e₁ ∈ l.edges := (hanc_mem hanc).1
          rw [hl.edges_eq hG] at he₁_l
          obtain ⟨p, q, rfl, hp, hq, hpq⟩ := isEdgeIn_iff.mp he₁'
          exact hEdgeDisj he₁_l (isEdgeIn_mk_iff.mpr ⟨hp.1, hq.1, hpq⟩)
        rw [ihr hrr e₁ e₂ he₁' he₂']
        simp only [IsStrictEdgeAncestor, hne_ab, false_and, hnot_l, false_or]
    | some l' =>
      cases hrr : restrictEPT A r with
      | none =>
        simp only [restrictEPT, hrl, hrr, Option.some.injEq] at hres
        subst hres
        have hS₂_empty : S₂ ∩ A = ∅ := by
          by_contra hne
          obtain ⟨_, hsome, _⟩ :=
            restrictEPT_eq_some_and_isEPTOn hG hA hr (Set.nonempty_iff_ne_empty.mpr hne)
          simp [hrr] at hsome
        have hS₁_eq : S₁ ∩ A = S ∩ A := by
          rw [← hunion, Set.union_inter_distrib_right, hS₂_empty, Set.union_empty]
        have he₁' : IsEdgeIn G (S₁ ∩ A) e₁ := hS₁_eq.symm ▸ he₁
        have he₂' : IsEdgeIn G (S₁ ∩ A) e₂ := hS₁_eq.symm ▸ he₂
        have hne_ab : s(a, b) ≠ e₁ := by
          intro hEq
          subst hEq
          obtain ⟨p, q, hpq, hp, hq, _⟩ := isEdgeIn_iff.mp he₁'
          rcases Sym2.eq_iff.mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact not_mem_compSide_other hG hab hq.1.2
          · exact not_mem_compSide_other hG hab hp.1.2
        have hnot_r : ¬ IsStrictEdgeAncestor e₁ e₂ r := by
          intro hanc
          have he₁_r : e₁ ∈ r.edges := (hanc_mem hanc).1
          rw [hr.edges_eq hG] at he₁_r
          obtain ⟨p, q, rfl, hp, hq, hpq⟩ := isEdgeIn_iff.mp he₁'
          exact hEdgeDisj (isEdgeIn_mk_iff.mpr ⟨hp.1, hq.1, hpq⟩) he₁_r
        rw [ihl hrl e₁ e₂ he₁' he₂']
        simp only [IsStrictEdgeAncestor, hne_ab, false_and, hnot_r, false_or, or_false]
      | some r' =>
        simp only [restrictEPT, hrl, hrr, Option.some.injEq] at hres
        subst hres
        have h1_ne : (S₁ ∩ A).Nonempty := by
          by_contra hempty
          have hdisj1 : Disjoint l.leaves A := by
            rw [hl.leaves_eq hG, Set.disjoint_iff_inter_eq_empty]
            exact Set.not_nonempty_iff_eq_empty.mp hempty
          rw [restrictEPT_eq_none_of_disjoint hdisj1] at hrl
          cases hrl
        have h2_ne : (S₂ ∩ A).Nonempty := by
          by_contra hempty
          have hdisj2 : Disjoint r.leaves A := by
            rw [hr.leaves_eq hG, Set.disjoint_iff_inter_eq_empty]
            exact Set.not_nonempty_iff_eq_empty.mp hempty
          rw [restrictEPT_eq_none_of_disjoint hdisj2] at hrr
          cases hrr
        obtain ⟨l'', hrl'', hl''⟩ := restrictEPT_eq_some_and_isEPTOn hG hA hl h1_ne
        obtain ⟨r'', hrr'', hr''⟩ := restrictEPT_eq_some_and_isEPTOn hG hA hr h2_ne
        have hl'_eq : l' = l'' := Option.some.inj (hrl.symm.trans hrl'')
        have hr'_eq : r' = r'' := Option.some.inj (hrr.symm.trans hrr'')
        subst hl'_eq hr'_eq
        have he₂_mem_l : e₂ ∈ l'.edges ↔ e₂ ∈ l.edges := by
          rw [hl''.edges_eq hG, hl.edges_eq hG]
          simp only [Set.mem_ofPred_eq]
          constructor
          · intro h; obtain ⟨p, q, rfl, hp, hq, hpq⟩ := isEdgeIn_iff.mp h
            exact isEdgeIn_mk_iff.mpr ⟨hp.1, hq.1, hpq⟩
          · intro h
            obtain ⟨p, q, rfl, hp, hq, hpq⟩ := isEdgeIn_iff.mp h
            obtain ⟨p', q', hpq', hpA, hqA, _⟩ := isEdgeIn_iff.mp he₂
            rcases Sym2.eq_iff.mp hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact isEdgeIn_mk_iff.mpr ⟨⟨hp, hpA.2⟩, ⟨hq, hqA.2⟩, hpq⟩
            · exact isEdgeIn_mk_iff.mpr ⟨⟨hp, hqA.2⟩, ⟨hq, hpA.2⟩, hpq⟩
        have he₂_mem_r : e₂ ∈ r'.edges ↔ e₂ ∈ r.edges := by
          rw [hr''.edges_eq hG, hr.edges_eq hG]
          simp only [Set.mem_ofPred_eq]
          constructor
          · intro h; obtain ⟨p, q, rfl, hp, hq, hpq⟩ := isEdgeIn_iff.mp h
            exact isEdgeIn_mk_iff.mpr ⟨hp.1, hq.1, hpq⟩
          · intro h
            obtain ⟨p, q, rfl, hp, hq, hpq⟩ := isEdgeIn_iff.mp h
            obtain ⟨p', q', hpq', hpA, hqA, _⟩ := isEdgeIn_iff.mp he₂
            rcases Sym2.eq_iff.mp hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact isEdgeIn_mk_iff.mpr ⟨⟨hp, hpA.2⟩, ⟨hq, hqA.2⟩, hpq⟩
            · exact isEdgeIn_mk_iff.mpr ⟨⟨hp, hqA.2⟩, ⟨hq, hpA.2⟩, hpq⟩
        have hl_iff : IsStrictEdgeAncestor e₁ e₂ l' ↔ IsStrictEdgeAncestor e₁ e₂ l := by
          constructor
          · intro h
            obtain ⟨h1', h2'⟩ := hanc_mem h
            rw [hl''.edges_eq hG] at h1' h2'
            exact (ihl hrl e₁ e₂ h1' h2').mp h
          · intro h
            obtain ⟨h1', h2'⟩ := hanc_mem h
            rw [hl.edges_eq hG] at h1' h2'
            have h1A : IsEdgeIn G (S₁ ∩ A) e₁ := by
              obtain ⟨p, q, rfl, hp, hq, hpq⟩ := isEdgeIn_iff.mp h1'
              obtain ⟨p', q', hpq', hpA, hqA, _⟩ := isEdgeIn_iff.mp he₁
              rcases Sym2.eq_iff.mp hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact isEdgeIn_mk_iff.mpr ⟨⟨hp, hpA.2⟩, ⟨hq, hqA.2⟩, hpq⟩
              · exact isEdgeIn_mk_iff.mpr ⟨⟨hp, hqA.2⟩, ⟨hq, hpA.2⟩, hpq⟩
            have h2A : IsEdgeIn G (S₁ ∩ A) e₂ := by
              obtain ⟨p, q, rfl, hp, hq, hpq⟩ := isEdgeIn_iff.mp h2'
              obtain ⟨p', q', hpq', hpA, hqA, _⟩ := isEdgeIn_iff.mp he₂
              rcases Sym2.eq_iff.mp hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact isEdgeIn_mk_iff.mpr ⟨⟨hp, hpA.2⟩, ⟨hq, hqA.2⟩, hpq⟩
              · exact isEdgeIn_mk_iff.mpr ⟨⟨hp, hqA.2⟩, ⟨hq, hpA.2⟩, hpq⟩
            exact (ihl hrl e₁ e₂ h1A h2A).mpr h
        have hr_iff : IsStrictEdgeAncestor e₁ e₂ r' ↔ IsStrictEdgeAncestor e₁ e₂ r := by
          constructor
          · intro h
            obtain ⟨h1', h2'⟩ := hanc_mem h
            rw [hr''.edges_eq hG] at h1' h2'
            exact (ihr hrr e₁ e₂ h1' h2').mp h
          · intro h
            obtain ⟨h1', h2'⟩ := hanc_mem h
            rw [hr.edges_eq hG] at h1' h2'
            have h1A : IsEdgeIn G (S₂ ∩ A) e₁ := by
              obtain ⟨p, q, rfl, hp, hq, hpq⟩ := isEdgeIn_iff.mp h1'
              obtain ⟨p', q', hpq', hpA, hqA, _⟩ := isEdgeIn_iff.mp he₁
              rcases Sym2.eq_iff.mp hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact isEdgeIn_mk_iff.mpr ⟨⟨hp, hpA.2⟩, ⟨hq, hqA.2⟩, hpq⟩
              · exact isEdgeIn_mk_iff.mpr ⟨⟨hp, hqA.2⟩, ⟨hq, hpA.2⟩, hpq⟩
            have h2A : IsEdgeIn G (S₂ ∩ A) e₂ := by
              obtain ⟨p, q, rfl, hp, hq, hpq⟩ := isEdgeIn_iff.mp h2'
              obtain ⟨p', q', hpq', hpA, hqA, _⟩ := isEdgeIn_iff.mp he₂
              rcases Sym2.eq_iff.mp hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact isEdgeIn_mk_iff.mpr ⟨⟨hp, hpA.2⟩, ⟨hq, hqA.2⟩, hpq⟩
              · exact isEdgeIn_mk_iff.mpr ⟨⟨hp, hqA.2⟩, ⟨hq, hpA.2⟩, hpq⟩
            exact (ihr hrr e₁ e₂ h1A h2A).mpr h
        simp only [IsStrictEdgeAncestor, he₂_mem_l, he₂_mem_r, hl_iff, hr_iff]

/-- Helper structural decomposition of splitting a node `T = .node s(a, b) l r` along an edge
`s(u, v)` of `G[S]`. -/
private lemma split_node_cases {G : SimpleGraph V} (hG : G.IsTree) {S : Set V} {a b u v : V}
    {l r : FullEPT V} (ha : a ∈ S) (hb : b ∈ S) (hab : G.Adj a b)
    (hl : IsEPTOn G (S ∩ compSide G a b) l) (hr : IsEPTOn G (S ∩ compSide G b a) r)
    (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v) :
    (s(a, b) = s(u, v) ∧
      ((splitSide G u v (.node s(a, b) l r) = l ∧ splitSide G v u (.node s(a, b) l r) = r ∧
        S ∩ compSide G u v = S ∩ compSide G a b ∧ S ∩ compSide G v u = S ∩ compSide G b a) ∨
       (splitSide G u v (.node s(a, b) l r) = r ∧ splitSide G v u (.node s(a, b) l r) = l ∧
        S ∩ compSide G u v = S ∩ compSide G b a ∧ S ∩ compSide G v u = S ∩ compSide G a b))) ∨
    (a ∈ compSide G u v ∧ b ∈ compSide G u v ∧
      ((u ∈ S ∩ compSide G a b ∧ v ∈ S ∩ compSide G a b ∧
        splitSide G u v (.node s(a, b) l r) = .node s(a, b) (splitSide G u v l) r ∧
        splitSide G v u (.node s(a, b) l r) = splitSide G v u l ∧
        S ∩ compSide G b a ⊆ S ∩ compSide G u v ∧
        S ∩ compSide G v u = (S ∩ compSide G a b) ∩ compSide G v u) ∨
       (u ∈ S ∩ compSide G b a ∧ v ∈ S ∩ compSide G b a ∧
        splitSide G u v (.node s(a, b) l r) = .node s(a, b) l (splitSide G u v r) ∧
        splitSide G v u (.node s(a, b) l r) = splitSide G v u r ∧
        S ∩ compSide G a b ⊆ S ∩ compSide G u v ∧
        S ∩ compSide G v u = (S ∩ compSide G b a) ∩ compSide G v u))) ∨
    (a ∈ compSide G v u ∧ b ∈ compSide G v u ∧
      ((u ∈ S ∩ compSide G a b ∧ v ∈ S ∩ compSide G a b ∧
        splitSide G u v (.node s(a, b) l r) = splitSide G u v l ∧
        splitSide G v u (.node s(a, b) l r) = .node s(a, b) (splitSide G v u l) r ∧
        S ∩ compSide G b a ⊆ S ∩ compSide G v u ∧
        S ∩ compSide G u v = (S ∩ compSide G a b) ∩ compSide G u v) ∨
       (u ∈ S ∩ compSide G b a ∧ v ∈ S ∩ compSide G b a ∧
        splitSide G u v (.node s(a, b) l r) = splitSide G u v r ∧
        splitSide G v u (.node s(a, b) l r) = .node s(a, b) l (splitSide G v u r) ∧
        S ∩ compSide G a b ⊆ S ∩ compSide G v u ∧
        S ∩ compSide G u v = (S ∩ compSide G b a) ∩ compSide G u v))) := by
  have hres_self : ∀ {A : Set V} {S₀ : Set V} {T₀ : FullEPT V},
      IsEPTOn G S₀ T₀ → S₀ ⊆ A → restrictEPT A T₀ = some T₀ := by
    classical
    intro A S₀ T₀ hT₀ hsub
    induction hT₀ with
    | leaf x =>
      have hx : x ∈ A := hsub rfl
      simp [restrictEPT, hx]
    | @node S₀ p q l₀ r₀ _ _ _ _ _ ih1 ih2 =>
      rw [restrictEPT, ih1 (Set.inter_subset_left.trans hsub),
        ih2 (Set.inter_subset_left.trans hsub)]
  rcases eq_or_ne s(a, b) s(u, v) with heq | hne
  · left
    refine ⟨heq, ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      have hl_u : restrictEPT (compSide G a b) l = some l := hres_self hl Set.inter_subset_right
      have hr_u : restrictEPT (compSide G a b) r = none :=
        restrictEPT_eq_none_of_disjoint (by
          rw [hr.leaves_eq hG]
          exact (disjoint_compSide hG hab).symm.mono_left Set.inter_subset_right)
      have hl_v : restrictEPT (compSide G b a) l = none :=
        restrictEPT_eq_none_of_disjoint (by
          rw [hl.leaves_eq hG]
          exact (disjoint_compSide hG hab).mono_left Set.inter_subset_right)
      have hr_v : restrictEPT (compSide G b a) r = some r := hres_self hr Set.inter_subset_right
      simp [splitSide, restrictEPT, hl_u, hr_u, hl_v, hr_v]
    · right
      have hl_v : restrictEPT (compSide G a b) l = some l := hres_self hl Set.inter_subset_right
      have hr_v : restrictEPT (compSide G a b) r = none :=
        restrictEPT_eq_none_of_disjoint (by
          rw [hr.leaves_eq hG]
          exact (disjoint_compSide hG hab).symm.mono_left Set.inter_subset_right)
      have hl_u : restrictEPT (compSide G b a) l = none :=
        restrictEPT_eq_none_of_disjoint (by
          rw [hl.leaves_eq hG]
          exact (disjoint_compSide hG hab).mono_left Set.inter_subset_right)
      have hr_u : restrictEPT (compSide G b a) r = some r := hres_self hr Set.inter_subset_right
      simp [splitSide, restrictEPT, hl_u, hr_u, hl_v, hr_v]
  · right
    have hab_same : (a ∈ compSide G u v ∧ b ∈ compSide G u v) ∨
        (a ∈ compSide G v u ∧ b ∈ compSide G v u) := by
      rcases mem_compSide_or_swap hG huv a with hau | hav
      · exact Or.inl ⟨hau, mem_compSide_of_adj hau hab hne⟩
      · exact Or.inr ⟨hav, mem_compSide_of_adj hav hab (fun h ↦ hne (h.trans Sym2.eq_swap))⟩
    have huv_same : (u ∈ S ∩ compSide G a b ∧ v ∈ S ∩ compSide G a b) ∨
        (u ∈ S ∩ compSide G b a ∧ v ∈ S ∩ compSide G b a) := by
      rcases mem_compSide_or_swap hG hab u with hua | hub
      · exact Or.inl ⟨⟨hu, hua⟩, ⟨hv, mem_compSide_of_adj hua huv hne.symm⟩⟩
      · exact Or.inr ⟨⟨hu, hub⟩,
          ⟨hv, mem_compSide_of_adj hub huv (fun h ↦ hne (Sym2.eq_swap.trans h.symm))⟩⟩
    rcases hab_same with ⟨hau, hbu⟩ | ⟨hav, hbv⟩
    · left
      refine ⟨hau, hbu, ?_⟩
      rcases huv_same with ⟨huL, hvL⟩ | ⟨huR, hvR⟩
      · left
        have hR_sub : S ∩ compSide G b a ⊆ compSide G u v := by
          have hconnR := hr.connected hG
          have hnot_u : u ∉ S ∩ compSide G b a :=
            fun h ↦ Set.disjoint_left.mp (disjoint_compSide hG hab) huL.2 h.2
          rcases subset_compSide_of_not_both_mem hG hconnR huv (fun h ↦ hnot_u h.1) with h | h
          · exact h
          · exfalso
            exact Set.disjoint_left.mp (disjoint_compSide hG huv) hbu (h ⟨hb, mem_compSide_self⟩)
        have hvu_sub : S ∩ compSide G v u = (S ∩ compSide G a b) ∩ compSide G v u := by
          ext x
          constructor
          · rintro ⟨hxS, hxv⟩
            rcases mem_compSide_or_swap hG hab x with hxa | hxb
            · exact ⟨⟨hxS, hxa⟩, hxv⟩
            · exfalso
              exact Set.disjoint_left.mp (disjoint_compSide hG huv) (hR_sub ⟨hxS, hxb⟩) hxv
          · rintro ⟨⟨hxS, _⟩, hxv⟩
            exact ⟨hxS, hxv⟩
        obtain ⟨l_u, hl_u, _⟩ := restrictEPT_eq_some_and_isEPTOn hG (A := compSide G u v)
          (connected_induce_compSide hG) hl ⟨u, huL, mem_compSide_self⟩
        obtain ⟨l_v, hl_v, _⟩ := restrictEPT_eq_some_and_isEPTOn hG (A := compSide G v u)
          (connected_induce_compSide hG) hl ⟨v, hvL, mem_compSide_self⟩
        have hr_u : restrictEPT (compSide G u v) r = some r := hres_self hr hR_sub
        have hr_v : restrictEPT (compSide G v u) r = none :=
          restrictEPT_eq_none_of_disjoint (by
            rw [hr.leaves_eq hG]
            exact (disjoint_compSide hG huv).mono_left hR_sub)
        refine ⟨huL, hvL, ?_, ?_, fun x hx ↦ ⟨hx.1, hR_sub hx⟩, hvu_sub⟩
        · simp [splitSide, restrictEPT, hl_u, hr_u]
        · simp [splitSide, restrictEPT, hl_v, hr_v]
      · right
        have hL_sub : S ∩ compSide G a b ⊆ compSide G u v := by
          have hconnL := hl.connected hG
          have hnot_u : u ∉ S ∩ compSide G a b :=
            fun h ↦ Set.disjoint_left.mp (disjoint_compSide hG hab) h.2 huR.2
          rcases subset_compSide_of_not_both_mem hG hconnL huv (fun h ↦ hnot_u h.1) with h | h
          · exact h
          · exfalso
            exact Set.disjoint_left.mp (disjoint_compSide hG huv) hau (h ⟨ha, mem_compSide_self⟩)
        have hvu_sub : S ∩ compSide G v u = (S ∩ compSide G b a) ∩ compSide G v u := by
          ext x
          constructor
          · rintro ⟨hxS, hxv⟩
            rcases mem_compSide_or_swap hG hab x with hxa | hxb
            · exfalso
              exact Set.disjoint_left.mp (disjoint_compSide hG huv) (hL_sub ⟨hxS, hxa⟩) hxv
            · exact ⟨⟨hxS, hxb⟩, hxv⟩
          · rintro ⟨⟨hxS, _⟩, hxv⟩
            exact ⟨hxS, hxv⟩
        obtain ⟨r_u, hr_u, _⟩ := restrictEPT_eq_some_and_isEPTOn hG (A := compSide G u v)
          (connected_induce_compSide hG) hr ⟨u, huR, mem_compSide_self⟩
        obtain ⟨r_v, hr_v, _⟩ := restrictEPT_eq_some_and_isEPTOn hG (A := compSide G v u)
          (connected_induce_compSide hG) hr ⟨v, hvR, mem_compSide_self⟩
        have hl_u : restrictEPT (compSide G u v) l = some l := hres_self hl hL_sub
        have hl_v : restrictEPT (compSide G v u) l = none :=
          restrictEPT_eq_none_of_disjoint (by
            rw [hl.leaves_eq hG]
            exact (disjoint_compSide hG huv).mono_left hL_sub)
        refine ⟨huR, hvR, ?_, ?_, fun x hx ↦ ⟨hx.1, hL_sub hx⟩, hvu_sub⟩
        · simp [splitSide, restrictEPT, hl_u, hr_u]
        · simp [splitSide, restrictEPT, hl_v, hr_v]
    · right
      refine ⟨hav, hbv, ?_⟩
      rcases huv_same with ⟨huL, hvL⟩ | ⟨huR, hvR⟩
      · left
        have hR_sub : S ∩ compSide G b a ⊆ compSide G v u := by
          have hconnR := hr.connected hG
          have hnot_u : u ∉ S ∩ compSide G b a :=
            fun h ↦ Set.disjoint_left.mp (disjoint_compSide hG hab) huL.2 h.2
          rcases subset_compSide_of_not_both_mem hG hconnR huv (fun h ↦ hnot_u h.1) with h | h
          · exfalso
            exact Set.disjoint_left.mp (disjoint_compSide hG huv) (h ⟨hb, mem_compSide_self⟩) hbv
          · exact h
        have huv_sub : S ∩ compSide G u v = (S ∩ compSide G a b) ∩ compSide G u v := by
          ext x
          constructor
          · rintro ⟨hxS, hxu⟩
            rcases mem_compSide_or_swap hG hab x with hxa | hxb
            · exact ⟨⟨hxS, hxa⟩, hxu⟩
            · exfalso
              exact Set.disjoint_left.mp (disjoint_compSide hG huv) hxu (hR_sub ⟨hxS, hxb⟩)
          · rintro ⟨⟨hxS, _⟩, hxu⟩
            exact ⟨hxS, hxu⟩
        obtain ⟨l_u, hl_u, _⟩ := restrictEPT_eq_some_and_isEPTOn hG (A := compSide G u v)
          (connected_induce_compSide hG) hl ⟨u, huL, mem_compSide_self⟩
        obtain ⟨l_v, hl_v, _⟩ := restrictEPT_eq_some_and_isEPTOn hG (A := compSide G v u)
          (connected_induce_compSide hG) hl ⟨v, hvL, mem_compSide_self⟩
        have hr_v : restrictEPT (compSide G v u) r = some r := hres_self hr hR_sub
        have hr_u : restrictEPT (compSide G u v) r = none :=
          restrictEPT_eq_none_of_disjoint (by
            rw [hr.leaves_eq hG]
            exact (disjoint_compSide hG huv).symm.mono_left hR_sub)
        refine ⟨huL, hvL, ?_, ?_, fun x hx ↦ ⟨hx.1, hR_sub hx⟩, huv_sub⟩
        · simp [splitSide, restrictEPT, hl_u, hr_u]
        · simp [splitSide, restrictEPT, hl_v, hr_v]
      · right
        have hL_sub : S ∩ compSide G a b ⊆ compSide G v u := by
          have hconnL := hl.connected hG
          have hnot_u : u ∉ S ∩ compSide G a b :=
            fun h ↦ Set.disjoint_left.mp (disjoint_compSide hG hab) h.2 huR.2
          rcases subset_compSide_of_not_both_mem hG hconnL huv (fun h ↦ hnot_u h.1) with h | h
          · exfalso
            exact Set.disjoint_left.mp (disjoint_compSide hG huv) (h ⟨ha, mem_compSide_self⟩) hav
          · exact h
        have huv_sub : S ∩ compSide G u v = (S ∩ compSide G b a) ∩ compSide G u v := by
          ext x
          constructor
          · rintro ⟨hxS, hxu⟩
            rcases mem_compSide_or_swap hG hab x with hxa | hxb
            · exfalso
              exact Set.disjoint_left.mp (disjoint_compSide hG huv) hxu (hL_sub ⟨hxS, hxa⟩)
            · exact ⟨⟨hxS, hxb⟩, hxu⟩
          · rintro ⟨⟨hxS, _⟩, hxu⟩
            exact ⟨hxS, hxu⟩
        obtain ⟨r_u, hr_u, _⟩ := restrictEPT_eq_some_and_isEPTOn hG (A := compSide G u v)
          (connected_induce_compSide hG) hr ⟨u, huR, mem_compSide_self⟩
        obtain ⟨r_v, hr_v, _⟩ := restrictEPT_eq_some_and_isEPTOn hG (A := compSide G v u)
          (connected_induce_compSide hG) hr ⟨v, hvR, mem_compSide_self⟩
        have hl_v : restrictEPT (compSide G v u) l = some l := hres_self hl hL_sub
        have hl_u : restrictEPT (compSide G u v) l = none :=
          restrictEPT_eq_none_of_disjoint (by
            rw [hl.leaves_eq hG]
            exact (disjoint_compSide hG huv).symm.mono_left hL_sub)
        refine ⟨huR, hvR, ?_, ?_, fun x hx ↦ ⟨hx.1, hL_sub hx⟩, huv_sub⟩
        · simp [splitSide, restrictEPT, hl_u, hr_u]
        · simp [splitSide, restrictEPT, hl_v, hr_v]

/-- **Lemma 2 (Weighted)** (`lem:splitting`, `main.tex:223-228`):
Splitting an EPT `T` of `G[S]` along an edge `s(u, v)` strictly decreases the total EPT-sum
whenever vertex weights are strictly positive. -/
theorem eptSumWeighted_splitSide_add_lt [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    {w : V → ℝ} (hw : ∀ x, 0 < w x) {S : Set V} {u v : V} {T : FullEPT V}
    (hT : IsEPTOn G S T) (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v) :
    (splitSide G u v T).eptSumWeighted w + (splitSide G v u T).eptSumWeighted w <
      T.eptSumWeighted w := by
  let _ : Fintype V := Fintype.ofFinite V
  have hw0 : ∀ x, 0 ≤ w x := fun x ↦ (hw x).le
  induction hT with
  | leaf x =>
    have hu' : u = x := hu
    have hv' : v = x := hv
    exact False.elim (huv.ne (hu'.trans hv'.symm))
  | @node S a b l r ha hb hab hl hr ihl ihr =>
    rcases split_node_cases hG ha hb hab hl hr hu hv huv with
      ⟨_, (⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩)⟩ |
      ⟨_, _, (⟨huL, hvL, h1, h2, _, _⟩ | ⟨huR, hvR, h1, h2, _, _⟩)⟩ |
      ⟨_, _, (⟨huL, hvL, h1, h2, _, _⟩ | ⟨huR, hvR, h1, h2, _, _⟩)⟩
    · rw [h1, h2, FullEPT.eptSumWeighted_node]
      have hpos : 0 < l.weight w + r.weight w := by
        rw [hl.weight_eq hG w, hr.weight_eq hG w, setWeight_inter_compSide_add hG w S hab]
        exact setWeight_pos_of_nonempty hw ⟨u, hu⟩
      linarith
    · rw [h1, h2, FullEPT.eptSumWeighted_node]
      have hpos : 0 < l.weight w + r.weight w := by
        rw [hl.weight_eq hG w, hr.weight_eq hG w, setWeight_inter_compSide_add hG w S hab]
        exact setWeight_pos_of_nonempty hw ⟨u, hu⟩
      linarith
    · rw [h1, h2, FullEPT.eptSumWeighted_node, FullEPT.eptSumWeighted_node]
      have hih := ihl huL hvL
      have hle : (splitSide G u v l).weight w ≤ l.weight w := by
        rw [(splitSide_isEPTOn hG hl huL).weight_eq hG w, hl.weight_eq hG w]
        exact setWeight_mono hw0 Set.inter_subset_left
      linarith
    · rw [h1, h2, FullEPT.eptSumWeighted_node, FullEPT.eptSumWeighted_node]
      have hih := ihr huR hvR
      have hle : (splitSide G u v r).weight w ≤ r.weight w := by
        rw [(splitSide_isEPTOn hG hr huR).weight_eq hG w, hr.weight_eq hG w]
        exact setWeight_mono hw0 Set.inter_subset_left
      linarith
    · rw [h1, h2, FullEPT.eptSumWeighted_node, FullEPT.eptSumWeighted_node]
      have hih := ihl huL hvL
      have hle : (splitSide G v u l).weight w ≤ l.weight w := by
        rw [(splitSide_isEPTOn hG hl hvL).weight_eq hG w, hl.weight_eq hG w]
        exact setWeight_mono hw0 Set.inter_subset_left
      linarith
    · rw [h1, h2, FullEPT.eptSumWeighted_node, FullEPT.eptSumWeighted_node]
      have hih := ihr huR hvR
      have hle : (splitSide G v u r).weight w ≤ r.weight w := by
        rw [(splitSide_isEPTOn hG hr hvR).weight_eq hG w, hr.weight_eq hG w]
        exact setWeight_mono hw0 Set.inter_subset_left
      linarith

/-- **Lemma 2 (Unweighted)** (`lem:splitting`, `main.tex:223-228`):
For a tree `G`, an EPT `T` of `G`, and an edge `s(u, v)` of `G`, the splitting `(T^u, T^v)`
satisfies `EPT-sum(G_u, T^u) + EPT-sum(G_v, T^v) < EPT-sum(G, T)`. -/
theorem eptSumUnweighted_splitEPT_add_lt [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    {u v : V} (huv : G.Adj u v) {T : FullEPT V} (hT : IsEPT G T) :
    (splitEPT G u v T).1.eptSumUnweighted + (splitEPT G u v T).2.eptSumUnweighted <
      T.eptSumUnweighted := by
  have h := eptSumWeighted_splitSide_add_lt hG (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos)
    (isEPT_iff.mp hT) (Set.mem_univ u) (Set.mem_univ v) huv
  rw [← FullEPT.eptSumUnweighted_cast, ← FullEPT.eptSumUnweighted_cast,
    ← FullEPT.eptSumUnweighted_cast] at h
  exact_mod_cast h

/-- Core algebraic inequality underlying both augmented splitting bounds:
for nonnegative `b, x₂`, `x₂ + min(a + b, x₂) ≤ x₂ + min(a, b + x₂) - min(a, b) + 2*min(b, x₂)`.
-/
private lemma aug_split_step_ineq {a b x₂ : ℝ} (hb : 0 ≤ b) (hx₂ : 0 ≤ x₂) :
    x₂ + min (a + b) x₂ ≤ x₂ + min a (b + x₂) - min a b + 2 * min b x₂ := by
  rcases le_total x₂ b with h1 | h1
  · rw [min_eq_right h1]
    have h2 : min (a + b) x₂ ≤ x₂ := min_le_right _ _
    have h3 : min a b ≤ min a (b + x₂) := min_le_min_left a (by linarith)
    linarith
  · rw [min_eq_left h1]
    rcases le_total a b with h2 | h2
    · rw [min_eq_left h2, min_eq_left (by linarith : a ≤ b + x₂)]
      have h3 : min (a + b) x₂ ≤ a + b := min_le_left _ _
      linarith
    · rw [min_eq_right h2]
      rcases le_total a (b + x₂) with h3 | h3
      · rw [min_eq_left h3]
        have h4 : min (a + b) x₂ ≤ a + b := min_le_left _ _
        linarith
      · rw [min_eq_right h3]
        have h4 : min (a + b) x₂ ≤ x₂ := min_le_right _ _
        linarith

/-- **Universal augmented splitting bound** (strengthening the splitting argument in Cases 5–6,
`main.tex:313, 324`):
For any EPT `T` of `G[S]`, edge `s(u, v)` of `G[S]`, and nonnegative vertex weights `w`,
`augEptSum w T^u + augEptSum w T^v + 2 * min(w(S_u), w(S_v)) ≤ augEptSum w T`. -/
theorem augEptSum_splitSide_two_min_le [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) {S : Set V} {u v : V} {T : FullEPT V}
    (hT : IsEPTOn G S T) (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v) :
    augEptSum w (splitSide G u v T) + augEptSum w (splitSide G v u T) +
      2 * min (setWeight w (S ∩ compSide G u v)) (setWeight w (S ∩ compSide G v u)) ≤
      augEptSum w T := by
  induction hT with
  | leaf x =>
    have hu' : u = x := hu
    have hv' : v = x := hv
    exact False.elim (huv.ne (hu'.trans hv'.symm))
  | @node S a b l r ha hb hab hl hr ihl ihr =>
    have hwl : l.weight w = setWeight w (S ∩ compSide G a b) := hl.weight_eq hG w
    have hwr : r.weight w = setWeight w (S ∩ compSide G b a) := hr.weight_eq hG w
    rcases split_node_cases hG ha hb hab hl hr hu hv huv with
      ⟨_, (⟨h1, h2, hEq1, hEq2⟩ | ⟨h1, h2, hEq1, hEq2⟩)⟩ |
      ⟨_, _, (⟨huL, hvL, h1, h2, _, hEqV⟩ | ⟨huR, hvR, h1, h2, _, hEqV⟩)⟩ |
      ⟨_, _, (⟨huL, hvL, h1, h2, _, hEqU⟩ | ⟨huR, hvR, h1, h2, _, hEqU⟩)⟩
    · rw [h1, h2, augEptSum_node, hwl, hwr, hEq1, hEq2]
      have hmin1 : min (setWeight w (S ∩ compSide G a b)) (setWeight w (S ∩ compSide G b a)) ≤
          setWeight w (S ∩ compSide G a b) := min_le_left _ _
      have hmin2 : 0 ≤ setWeight w (S ∩ compSide G b a) := setWeight_nonneg hw _
      linarith
    · rw [h1, h2, augEptSum_node, hwl, hwr, hEq1, hEq2, min_comm]
      have hmin1 : min (setWeight w (S ∩ compSide G a b)) (setWeight w (S ∩ compSide G b a)) ≤
          setWeight w (S ∩ compSide G a b) := min_le_left _ _
      have hmin2 : 0 ≤ setWeight w (S ∩ compSide G b a) := setWeight_nonneg hw _
      linarith
    · rw [h1, h2, augEptSum_node, augEptSum_node]
      have hih := ihl huL hvL
      have hlu_wt : (splitSide G u v l).weight w =
          setWeight w ((S ∩ compSide G a b) ∩ compSide G u v) :=
        (splitSide_isEPTOn hG hl huL).weight_eq hG w
      have hsplit_l := setWeight_inter_compSide_add hG w (S ∩ compSide G a b) huv
      have hsplit_S := setWeight_inter_compSide_add hG w S huv
      have hsplit_Sab := setWeight_inter_compSide_add hG w S hab
      have hSu : setWeight w (S ∩ compSide G u v) =
          setWeight w (S ∩ compSide G b a) +
            setWeight w ((S ∩ compSide G a b) ∩ compSide G u v) := by
        linarith [congrArg (setWeight w) hEqV]
      have hstep := aug_split_step_ineq (a := setWeight w (S ∩ compSide G b a))
        (setWeight_nonneg hw ((S ∩ compSide G a b) ∩ compSide G u v))
        (setWeight_nonneg hw ((S ∩ compSide G a b) ∩ compSide G v u))
      rw [hsplit_l] at hstep
      have hmin_le : min (setWeight w (S ∩ compSide G b a) +
            setWeight w ((S ∩ compSide G a b) ∩ compSide G u v))
          (setWeight w ((S ∩ compSide G a b) ∩ compSide G v u)) ≤
          setWeight w ((S ∩ compSide G a b) ∩ compSide G v u) := min_le_right _ _
      rw [hlu_wt, hwl, hwr, hSu, hEqV]
      rw [min_comm (setWeight w ((S ∩ compSide G a b) ∩ compSide G u v))
          (setWeight w (S ∩ compSide G b a)),
        min_comm (setWeight w (S ∩ compSide G a b)) (setWeight w (S ∩ compSide G b a))]
      linarith
    · rw [h1, h2, augEptSum_node, augEptSum_node]
      have hih := ihr huR hvR
      have hru_wt : (splitSide G u v r).weight w =
          setWeight w ((S ∩ compSide G b a) ∩ compSide G u v) :=
        (splitSide_isEPTOn hG hr huR).weight_eq hG w
      have hsplit_r := setWeight_inter_compSide_add hG w (S ∩ compSide G b a) huv
      have hsplit_S := setWeight_inter_compSide_add hG w S huv
      have hsplit_Sab := setWeight_inter_compSide_add hG w S hab
      have hSu : setWeight w (S ∩ compSide G u v) =
          setWeight w (S ∩ compSide G a b) +
            setWeight w ((S ∩ compSide G b a) ∩ compSide G u v) := by
        linarith [congrArg (setWeight w) hEqV]
      have hstep := aug_split_step_ineq (a := setWeight w (S ∩ compSide G a b))
        (setWeight_nonneg hw ((S ∩ compSide G b a) ∩ compSide G u v))
        (setWeight_nonneg hw ((S ∩ compSide G b a) ∩ compSide G v u))
      rw [hsplit_r] at hstep
      have hmin_le : min (setWeight w (S ∩ compSide G a b) +
            setWeight w ((S ∩ compSide G b a) ∩ compSide G u v))
          (setWeight w ((S ∩ compSide G b a) ∩ compSide G v u)) ≤
          setWeight w ((S ∩ compSide G b a) ∩ compSide G v u) := min_le_right _ _
      rw [hru_wt, hwl, hwr, hSu, hEqV]
      linarith
    · rw [h1, h2, augEptSum_node, augEptSum_node]
      have hih := ihl huL hvL
      have hlv_wt : (splitSide G v u l).weight w =
          setWeight w ((S ∩ compSide G a b) ∩ compSide G v u) :=
        (splitSide_isEPTOn hG hl hvL).weight_eq hG w
      have hsplit_l := setWeight_inter_compSide_add hG w (S ∩ compSide G a b) huv
      have hsplit_S := setWeight_inter_compSide_add hG w S huv
      have hsplit_Sab := setWeight_inter_compSide_add hG w S hab
      have hSv : setWeight w (S ∩ compSide G v u) =
          setWeight w (S ∩ compSide G b a) +
            setWeight w ((S ∩ compSide G a b) ∩ compSide G v u) := by
        linarith [congrArg (setWeight w) hEqU]
      have hstep := aug_split_step_ineq (a := setWeight w (S ∩ compSide G b a))
        (setWeight_nonneg hw ((S ∩ compSide G a b) ∩ compSide G v u))
        (setWeight_nonneg hw ((S ∩ compSide G a b) ∩ compSide G u v))
      rw [add_comm (setWeight w ((S ∩ compSide G a b) ∩ compSide G v u)), hsplit_l] at hstep
      have hmin_le : min (setWeight w (S ∩ compSide G b a) +
            setWeight w ((S ∩ compSide G a b) ∩ compSide G v u))
          (setWeight w ((S ∩ compSide G a b) ∩ compSide G u v)) ≤
          setWeight w ((S ∩ compSide G a b) ∩ compSide G u v) := min_le_right _ _
      rw [hlv_wt, hwl, hwr, hSv, hEqU]
      rw [min_comm (setWeight w ((S ∩ compSide G a b) ∩ compSide G v u))
          (setWeight w (S ∩ compSide G b a)),
        min_comm (setWeight w (S ∩ compSide G a b)) (setWeight w (S ∩ compSide G b a)),
        min_comm (setWeight w ((S ∩ compSide G a b) ∩ compSide G u v))
          (setWeight w (S ∩ compSide G b a) +
            setWeight w ((S ∩ compSide G a b) ∩ compSide G v u))]
      rw [min_comm (setWeight w ((S ∩ compSide G a b) ∩ compSide G u v))
          (setWeight w ((S ∩ compSide G a b) ∩ compSide G v u))] at hih
      linarith
    · rw [h1, h2, augEptSum_node, augEptSum_node]
      have hih := ihr huR hvR
      have hrv_wt : (splitSide G v u r).weight w =
          setWeight w ((S ∩ compSide G b a) ∩ compSide G v u) :=
        (splitSide_isEPTOn hG hr hvR).weight_eq hG w
      have hsplit_r := setWeight_inter_compSide_add hG w (S ∩ compSide G b a) huv
      have hsplit_S := setWeight_inter_compSide_add hG w S huv
      have hsplit_Sab := setWeight_inter_compSide_add hG w S hab
      have hSv : setWeight w (S ∩ compSide G v u) =
          setWeight w (S ∩ compSide G a b) +
            setWeight w ((S ∩ compSide G b a) ∩ compSide G v u) := by
        linarith [congrArg (setWeight w) hEqU]
      have hstep := aug_split_step_ineq (a := setWeight w (S ∩ compSide G a b))
        (setWeight_nonneg hw ((S ∩ compSide G b a) ∩ compSide G v u))
        (setWeight_nonneg hw ((S ∩ compSide G b a) ∩ compSide G u v))
      rw [add_comm (setWeight w ((S ∩ compSide G b a) ∩ compSide G v u)), hsplit_r] at hstep
      have hmin_le : min (setWeight w (S ∩ compSide G a b) +
            setWeight w ((S ∩ compSide G b a) ∩ compSide G v u))
          (setWeight w ((S ∩ compSide G b a) ∩ compSide G u v)) ≤
          setWeight w ((S ∩ compSide G b a) ∩ compSide G u v) := min_le_right _ _
      rw [hrv_wt, hwl, hwr, hSv, hEqU]
      rw [min_comm (setWeight w ((S ∩ compSide G b a) ∩ compSide G u v))
          (setWeight w (S ∩ compSide G a b) +
            setWeight w ((S ∩ compSide G b a) ∩ compSide G v u))]
      rw [min_comm (setWeight w ((S ∩ compSide G b a) ∩ compSide G u v))
          (setWeight w ((S ∩ compSide G b a) ∩ compSide G v u))] at hih
      linarith

/-- **Asymmetric augmented splitting bound** (used in Case 7 of Theorem 2):
When the root edge `e₀` of `T` does NOT lie inside `G[S ∩ compSide G v u]` (i.e., `e₀ = s(u, v)`
or `e₀` lies in `G[S ∩ compSide G u v]`),
`augEptSum w T^u + augEptSum w T^v + w(S_v) + min(w(S_u), w(S_v)) ≤ augEptSum w T`. -/
theorem augEptSum_splitSide_asym_le [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) {S : Set V} {u v : V} {e₀ : Sym2 V} {l r : FullEPT V}
    (hT : IsEPTOn G S (.node e₀ l r)) (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v)
    (hnotR : ¬ IsEdgeIn G (S ∩ compSide G v u) e₀) :
    augEptSum w (splitSide G u v (.node e₀ l r)) + augEptSum w (splitSide G v u (.node e₀ l r)) +
      setWeight w (S ∩ compSide G v u) +
      min (setWeight w (S ∩ compSide G u v)) (setWeight w (S ∩ compSide G v u)) ≤
      augEptSum w (.node e₀ l r) := by
  cases hT with
  | @node _ a b _ _ ha hb hab hl hr =>
    have hwl : l.weight w = setWeight w (S ∩ compSide G a b) := hl.weight_eq hG w
    have hwr : r.weight w = setWeight w (S ∩ compSide G b a) := hr.weight_eq hG w
    rcases split_node_cases hG ha hb hab hl hr hu hv huv with
      ⟨_, (⟨h1, h2, hEq1, hEq2⟩ | ⟨h1, h2, hEq1, hEq2⟩)⟩ |
      ⟨_, _, (⟨huL, hvL, h1, h2, _, hEqV⟩ | ⟨huR, hvR, h1, h2, _, hEqV⟩)⟩ |
      ⟨hav, hbv, _⟩
    · rw [h1, h2, augEptSum_node, hwl, hwr, hEq1, hEq2]
      linarith [setWeight_nonneg hw (S ∩ compSide G a b)]
    · rw [h1, h2, augEptSum_node, hwl, hwr, hEq1, hEq2, min_comm]
      linarith [setWeight_nonneg hw (S ∩ compSide G b a)]
    · rw [h1, h2, augEptSum_node, augEptSum_node]
      have hih := augEptSum_splitSide_two_min_le hG hw hl huL hvL huv
      have hlu_wt : (splitSide G u v l).weight w =
          setWeight w ((S ∩ compSide G a b) ∩ compSide G u v) :=
        (splitSide_isEPTOn hG hl huL).weight_eq hG w
      have hsplit_l := setWeight_inter_compSide_add hG w (S ∩ compSide G a b) huv
      have hsplit_S := setWeight_inter_compSide_add hG w S huv
      have hsplit_Sab := setWeight_inter_compSide_add hG w S hab
      have hSu : setWeight w (S ∩ compSide G u v) =
          setWeight w (S ∩ compSide G b a) +
            setWeight w ((S ∩ compSide G a b) ∩ compSide G u v) := by
        linarith [congrArg (setWeight w) hEqV]
      have hstep := aug_split_step_ineq (a := setWeight w (S ∩ compSide G b a))
        (setWeight_nonneg hw ((S ∩ compSide G a b) ∩ compSide G u v))
        (setWeight_nonneg hw ((S ∩ compSide G a b) ∩ compSide G v u))
      rw [hsplit_l] at hstep
      rw [hlu_wt, hwl, hwr, hSu, hEqV]
      rw [min_comm (setWeight w ((S ∩ compSide G a b) ∩ compSide G u v))
          (setWeight w (S ∩ compSide G b a)),
        min_comm (setWeight w (S ∩ compSide G a b)) (setWeight w (S ∩ compSide G b a))]
      linarith
    · rw [h1, h2, augEptSum_node, augEptSum_node]
      have hih := augEptSum_splitSide_two_min_le hG hw hr huR hvR huv
      have hru_wt : (splitSide G u v r).weight w =
          setWeight w ((S ∩ compSide G b a) ∩ compSide G u v) :=
        (splitSide_isEPTOn hG hr huR).weight_eq hG w
      have hsplit_r := setWeight_inter_compSide_add hG w (S ∩ compSide G b a) huv
      have hsplit_S := setWeight_inter_compSide_add hG w S huv
      have hsplit_Sab := setWeight_inter_compSide_add hG w S hab
      have hSu : setWeight w (S ∩ compSide G u v) =
          setWeight w (S ∩ compSide G a b) +
            setWeight w ((S ∩ compSide G b a) ∩ compSide G u v) := by
        linarith [congrArg (setWeight w) hEqV]
      have hstep := aug_split_step_ineq (a := setWeight w (S ∩ compSide G a b))
        (setWeight_nonneg hw ((S ∩ compSide G b a) ∩ compSide G u v))
        (setWeight_nonneg hw ((S ∩ compSide G b a) ∩ compSide G v u))
      rw [hsplit_r] at hstep
      rw [hru_wt, hwl, hwr, hSu, hEqV]
      linarith
    · exact False.elim (hnotR (isEdgeIn_mk_iff.mpr ⟨⟨ha, hav⟩, ⟨hb, hbv⟩, hab⟩))

end Splitting

end Papers.arxiv_2402_05560
