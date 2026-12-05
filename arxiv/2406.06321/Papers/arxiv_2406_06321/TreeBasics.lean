module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Baruch Schieber, "Optimal
   Preprocessing for Answering On-Line Product Queries", arXiv:2406.06321,
   https://arxiv.org/abs/2406.06321. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06321.Model
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rooted Tree Basics, LCA Reduction, and Parent-Rank Trees (`main.tex`, Section 3)

This module develops foundational rooted-tree machinery for Section 3 (`main.tex`, lines 811–860)
of Alon and Schieber (`arXiv:2406.06321`).

## Main definitions & results

* `Papers.arxiv_2406_06321.PrepProgram.rev`: reverses multiplication order in a straight-line
  preprocessing program so ancestor-to-descendant schemes also answer descendant-to-ancestor
  queries in non-commutative semigroups (`main.tex`, lines 850–854).
* `Papers.arxiv_2406_06321.lca`, `treeProd_lca_split`, and `treeScheme_of_ancScheme`:
  reduces general `TreeQueryScheme` (`2k` steps, size `2 * S`) to `AncTreeQueryScheme`
  (`k` steps, size `S`) (`main.tex`, lines 824–858).
* `Papers.arxiv_2406_06321.parentGraph` and `isTree_parentGraph`: general tree constructor
  from a strictly rank-decreasing parent map.
* `Papers.arxiv_2406_06321.childrenFin`, `subtreeFinset`, `subtreeSize`, `IsBinaryTree`,
  `ParentClosed`, and `subTree`: finite rooted subtree sizes and connected induced subtrees.
-/

public section

namespace Papers.arxiv_2406_06321

/-! ### Reversing Straight-Line Preprocessing Programs (`MulOpposite`) -/

/-- Reverse multiplication order in a straight-line preprocessing program, keeping identical size
and input loads. -/
@[expose] def PrepProgram.rev {V : Type*} (P : PrepProgram V) : PrepProgram V where
  size := P.size
  op t :=
    match P.op t with
    | .input v => .input v
    | .mul a b => .mul b a

/-- Reversing `P` corresponds to evaluating `P` in `MulOpposite S`. -/
theorem PrepProgram.eval_rev_op {V S : Type*} [Semigroup S] (P : PrepProgram V)
    (val : V → S) (t : Fin P.size) :
    MulOpposite.op (P.rev.eval val ⟨t.1, t.2⟩) = P.eval (MulOpposite.op ∘ val) t := by
  rcases t with ⟨k, hk⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases h : P.op ⟨k, hk⟩ with
    | input v =>
      have hrev : P.rev.op ⟨k, hk⟩ = .input v := by simp [PrepProgram.rev, h]
      have h1 : P.rev.eval val ⟨k, hk⟩ = val v := P.rev.eval_input val hrev
      have h2 : P.eval (MulOpposite.op ∘ val) ⟨k, hk⟩ = MulOpposite.op (val v) :=
        P.eval_input (MulOpposite.op ∘ val) h
      rw [h1, h2]
    | mul a b =>
      have hrev : P.rev.op ⟨k, hk⟩ = .mul b a := by simp [PrepProgram.rev, h]
      have h1 : P.rev.eval val ⟨k, hk⟩ =
          P.rev.eval val ⟨b.1, lt_trans b.2 hk⟩ * P.rev.eval val ⟨a.1, lt_trans a.2 hk⟩ :=
        P.rev.eval_mul val hrev
      have h2 : P.eval (MulOpposite.op ∘ val) ⟨k, hk⟩ =
          P.eval (MulOpposite.op ∘ val) ⟨a.1, lt_trans a.2 hk⟩ *
            P.eval (MulOpposite.op ∘ val) ⟨b.1, lt_trans b.2 hk⟩ :=
        P.eval_mul (MulOpposite.op ∘ val) h
      rw [h1, h2, MulOpposite.op_mul,
        ih a.1 a.2 (lt_trans a.2 hk), ih b.1 b.2 (lt_trans b.2 hk)]

/-- Reversing an ancestor-to-descendant query plan in `P.rev` computes the reverse path product
`treeProd hT FreeSemigroup.of v u`. -/
theorem listProd_rev_eq_treeProd {V : Type*} {T : SimpleGraph V} {hT : T.IsTree} {r : V} {k : ℕ}
    (A : AncTreeQueryScheme T hT r k) {u v : V} (h : hT.IsAncestor r u v) :
    listProd ((A.plan u v h).reverse.map fun t ↦ A.prog.rev.eval FreeSemigroup.of ⟨t.1, t.2⟩)
      (by simp [A.plan_ne_nil u v h]) = treeProd hT FreeSemigroup.of v u := by
  apply MulOpposite.op_injective
  have hne_rev : ((A.plan u v h).reverse.map fun t ↦
      A.prog.rev.eval FreeSemigroup.of ⟨t.1, t.2⟩) ≠ [] := by
    simp [A.plan_ne_nil u v h]
  rw [← treeProd_mulOpposite, ← listProd_reverse_op hne_rev]
  have hmap :
      (((A.plan u v h).reverse.map fun t ↦ A.prog.rev.eval FreeSemigroup.of ⟨t.1, t.2⟩).reverse.map
        MulOpposite.op) =
      (A.plan u v h).map (A.prog.eval (MulOpposite.op ∘ FreeSemigroup.of)) := by
    rw [← List.map_reverse, List.reverse_reverse, List.map_map]
    apply List.map_congr_left
    intro t _
    exact A.prog.eval_rev_op FreeSemigroup.of t
  rw [listProd_congr hmap _ (by simp [A.plan_ne_nil u v h])]
  exact A.correct (MulOpposite.op ∘ FreeSemigroup.of) u v h

/-! ### Ancestor-Path Properties and Lowest Common Ancestors (`main.tex`, lines 824–858) -/

/-- Any two ancestors of a common vertex `w` in a rooted tree are comparable. -/
theorem isAncestor_or_isAncestor_of_isAncestor {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {r a b w : V}
    (ha : hT.IsAncestor r a w) (hb : hT.IsAncestor r b w) :
    hT.IsAncestor r a b ∨ hT.IsAncestor r b a := by
  have hp : (hT.uniquePath r a).append (hT.uniquePath a w) = hT.uniquePath r w :=
    hT.uniquePath_append_of_mem_support ha
  have hb_mem : b ∈ (hT.uniquePath r a).support ∨ b ∈ (hT.uniquePath a w).support := by
    have hmem : b ∈ ((hT.uniquePath r a).append (hT.uniquePath a w)).support := by
      rw [hp]; exact hb
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (List.mem_of_mem_tail h2)
  rcases hb_mem with hba | hab
  · exact Or.inr hba
  · left
    have hpa : (hT.uniquePath a b).append (hT.uniquePath b w) = hT.uniquePath a w :=
      hT.uniquePath_append_of_mem_support hab
    have hcomb : ((hT.uniquePath r a).append (hT.uniquePath a b)).IsPath := by
      have hfull : (((hT.uniquePath r a).append (hT.uniquePath a b)).append
          (hT.uniquePath b w)).IsPath := by
        rw [← SimpleGraph.Walk.append_assoc, hpa, hp]
        exact hT.uniquePath_isPath r w
      exact hfull.of_append_left
    have huniq : (hT.uniquePath r a).append (hT.uniquePath a b) = hT.uniquePath r b :=
      hT.uniquePath_eq_of_isPath hcomb
    rw [hT.isAncestor_def, ← huniq, SimpleGraph.Walk.support_append, List.mem_append]
    exact Or.inl (SimpleGraph.Walk.end_mem_support _)

/-- Every vertex on `uniquePath u v` for `u` an ancestor of `v` lies in `sector r u` and is an
ancestor of `v`. -/
theorem mem_uniquePath_anc_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r u v x : V}
    (huv : hT.IsAncestor r u v) :
    x ∈ (hT.uniquePath u v).support ↔ hT.IsAncestor r u x ∧ hT.IsAncestor r x v := by
  have hp : (hT.uniquePath r u).append (hT.uniquePath u v) = hT.uniquePath r v :=
    hT.uniquePath_append_of_mem_support huv
  constructor
  · intro hx
    have hxv : hT.IsAncestor r x v := by
      rw [hT.isAncestor_def, ← hp, SimpleGraph.Walk.support_append, List.mem_append]
      rcases eq_or_ne x u with rfl | hne
      · exact Or.inl (SimpleGraph.Walk.end_mem_support _)
      · right
        have hcons : (hT.uniquePath u v).support = u :: (hT.uniquePath u v).support.tail := by
          cases hq : hT.uniquePath u v with
          | nil =>
            rw [hq] at hx
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
            exact (hne hx).elim
          | cons _ _ => rfl
        rw [hcons, List.mem_cons] at hx
        exact hx.resolve_left hne
    have hux : hT.IsAncestor r u x := by
      rcases isAncestor_or_isAncestor_of_isAncestor hT huv hxv with h | h
      · exact h
      · have hdist : T.dist r u ≤ T.dist r x := by
          have := hT.dist_add_dist_eq_of_mem_uniquePath_support huv
          have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hx
          have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hxv
          omega
        have hdist2 : T.dist r x ≤ T.dist r u := hT.vertexLength_le_of_isAncestor h
        have heq : x = u := by
          by_contra hne
          have := hT.vertexLength_lt_of_isAncestor_ne h hne
          rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this
          omega
        subst heq
        exact hT.isAncestor_refl r x
    exact ⟨hux, hxv⟩
  · rintro ⟨hux, hxv⟩
    have h1 := hT.uniquePath_append_of_mem_support hux
    have h2 := hT.uniquePath_append_of_mem_support hxv
    have h3 : (hT.uniquePath u x).append (hT.uniquePath x v) = hT.uniquePath u v := by
      apply hT.uniquePath_eq_of_isPath
      have hfull : ((hT.uniquePath r u).append
          ((hT.uniquePath u x).append (hT.uniquePath x v))).IsPath := by
        rw [SimpleGraph.Walk.append_assoc, h1, h2]
        exact hT.uniquePath_isPath r v
      exact hfull.of_append_right
    rw [← h3, SimpleGraph.Walk.support_append, List.mem_append]
    exact Or.inl (SimpleGraph.Walk.end_mem_support _)

/-- Splitting an ancestor-to-descendant `treeProd` at an edge `(w, c)` where `w` is parent of `c`
along the path from `u` to `v`. -/
theorem treeProd_anc_split_child {V S : Type*} [Semigroup S] {T : SimpleGraph V}
    (hT : T.IsTree) (val : V → S) {r u w c v : V}
    (huw : hT.IsAncestor r u w) (hwc : hT.IsChild r w c) (hcv : hT.IsAncestor r c v) :
    treeProd hT val u v = treeProd hT val u w * treeProd hT val c v := by
  apply treeProd_split_edge hT val hwc.adj
  symm
  apply hT.uniquePath_eq_of_isPath
  have hwc_path : SimpleGraph.Walk.cons hwc.adj (hT.uniquePath c v) = hT.uniquePath w v := by
    apply hT.uniquePath_eq_of_isPath
    rw [SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨hT.uniquePath_isPath c v, fun hw_mem ↦ ?_⟩
    have hcw : hT.IsAncestor r c w := ((mem_uniquePath_anc_iff hT hcv).mp hw_mem).1
    exact hwc.ne (hT.isAncestor_antisymm hwc.isAncestor hcw)
  rw [hwc_path]
  have hp1 : (hT.uniquePath r u).append (hT.uniquePath u w) = hT.uniquePath r w :=
    hT.uniquePath_append_of_mem_support huw
  have hfull : ((hT.uniquePath r u).append
      ((hT.uniquePath u w).append (hT.uniquePath w v))).IsPath := by
    rw [SimpleGraph.Walk.append_assoc, hp1,
      hT.uniquePath_append_of_mem_support (hT.isAncestor_trans hwc.isAncestor hcv)]
    exact hT.uniquePath_isPath r v
  exact hfull.of_append_right

/-- Common ancestors of `u` and `v` in `(T, r)`. -/
private noncomputable def commonAncestors {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r u v : V) : Finset V :=
  hT.ancestorFinset r u ∩ hT.ancestorFinset r v

private theorem root_mem_commonAncestors {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r u v : V) : r ∈ commonAncestors hT r u v := by
  simp [commonAncestors, hT.mem_ancestorFinset_iff]

/-- The lowest common ancestor `LCA(u, v)` of two vertices in a rooted tree `(T, r)`
(`main.tex`, lines 831–832), defined as the maximum-depth common ancestor. -/
noncomputable def lca {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r u v : V) : V :=
  (Finset.exists_max_image (commonAncestors hT r u v) (T.vertexLength r)
    ⟨r, root_mem_commonAncestors hT r u v⟩).choose

/-- `lca hT r u v` is an ancestor of `u`. -/
theorem lca_isAncestor_left {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r u v : V) : hT.IsAncestor r (lca hT r u v) u := by
  have hmem := (Finset.exists_max_image (commonAncestors hT r u v) (T.vertexLength r)
    ⟨r, root_mem_commonAncestors hT r u v⟩).choose_spec.1
  exact (hT.mem_ancestorFinset_iff).mp (Finset.mem_inter.mp hmem).1

/-- `lca hT r u v` is an ancestor of `v`. -/
theorem lca_isAncestor_right {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r u v : V) : hT.IsAncestor r (lca hT r u v) v := by
  have hmem := (Finset.exists_max_image (commonAncestors hT r u v) (T.vertexLength r)
    ⟨r, root_mem_commonAncestors hT r u v⟩).choose_spec.1
  exact (hT.mem_ancestorFinset_iff).mp (Finset.mem_inter.mp hmem).2

/-- Universal property of `lca`: `x` is an ancestor of `lca hT r u v` iff `x` is a common
ancestor of `u` and `v`. -/
theorem isAncestor_lca_iff {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r u v x : V) :
    hT.IsAncestor r x (lca hT r u v) ↔ hT.IsAncestor r x u ∧ hT.IsAncestor r x v := by
  constructor
  · intro hx
    exact ⟨hT.isAncestor_trans hx (lca_isAncestor_left hT r u v),
      hT.isAncestor_trans hx (lca_isAncestor_right hT r u v)⟩
  · rintro ⟨hxu, hxv⟩
    have hmax := (Finset.exists_max_image (commonAncestors hT r u v) (T.vertexLength r)
      ⟨r, root_mem_commonAncestors hT r u v⟩).choose_spec.2
    have hx_mem : x ∈ commonAncestors hT r u v := by
      simp [commonAncestors, hT.mem_ancestorFinset_iff, hxu, hxv]
    have hle : T.vertexLength r x ≤ T.vertexLength r (lca hT r u v) := hmax x hx_mem
    rcases isAncestor_or_isAncestor_of_isAncestor hT hxu (lca_isAncestor_left hT r u v) with
        h | h
    · exact h
    · by_cases heq : x = lca hT r u v
      · rw [heq]; exact hT.isAncestor_refl r _
      · have hlt := hT.vertexLength_lt_of_isAncestor_ne h (Ne.symm heq)
        omega

/-- LCA path-product factorization (`main.tex`, lines 830–838): if neither `u` nor `v` is an
ancestor of the other, letting `a = lca hT r u v` and `w` be the unique child of `a` that is an
ancestor of `v`, we have `treeProd hT val u v = treeProd hT val u a * treeProd hT val w v`. -/
theorem treeProd_lca_split {V S : Type*} [DecidableEq V] [Semigroup S] {T : SimpleGraph V}
    (hT : T.IsTree) (val : V → S) (r u v : V)
    (huv : ¬ hT.IsAncestor r u v) (hvu : ¬ hT.IsAncestor r v u) :
    ∃ w : V, hT.IsChild r (lca hT r u v) w ∧ hT.IsAncestor r w v ∧
      treeProd hT val u v = treeProd hT val u (lca hT r u v) * treeProd hT val w v := by
  set a : V := lca hT r u v
  have hau : hT.IsAncestor r a u := lca_isAncestor_left hT r u v
  have hav : hT.IsAncestor r a v := lca_isAncestor_right hT r u v
  have hne_u : u ≠ a := fun h ↦ huv (h ▸ hav)
  have hne_v : v ≠ a := fun h ↦ hvu (h ▸ hau)
  obtain ⟨wu, ⟨hwu_child, hwu_anc⟩, _⟩ :=
    (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨hau, hne_u⟩
  obtain ⟨wv, ⟨hwv_child, hwv_anc⟩, _⟩ :=
    (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨hav, hne_v⟩
  have hwu_ne_wv : wu ≠ wv := by
    intro heq
    subst heq
    have hanc : hT.IsAncestor r wu a :=
      (isAncestor_lca_iff hT r u v wu).mpr ⟨hwu_anc, hwv_anc⟩
    exact hwu_child.ne (hT.isAncestor_antisymm hwu_child.isAncestor hanc)
  refine ⟨wv, hwv_child, hwv_anc, ?_⟩
  apply treeProd_split_edge hT val hwv_child.adj
  symm
  apply hT.uniquePath_eq_of_isPath
  have hdisj : Disjoint (hT.sector r wu) (hT.sector r wv) :=
    hT.disjoint_sector_of_isChild_ne hwu_child hwv_child hwu_ne_wv
  have h_ua_sub : ∀ x ∈ (hT.uniquePath u a).support, x = a ∨ x ∈ hT.sector r wu := by
    intro x hx
    have hx' : x ∈ (hT.uniquePath a u).support := by
      rw [← hT.uniquePath_reverse, SimpleGraph.Walk.support_reverse, List.mem_reverse]
      exact hx
    rcases eq_or_ne x a with rfl | hxa
    · exact Or.inl rfl
    · right
      have hax : hT.IsAncestor r a x := ((mem_uniquePath_anc_iff hT hau).mp hx').1
      have hxu : hT.IsAncestor r x u := ((mem_uniquePath_anc_iff hT hau).mp hx').2
      obtain ⟨c, ⟨hc_child, hc_anc⟩, _⟩ :=
        (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨hax, hxa⟩
      have hcu : u ∈ hT.sector r c := hT.isAncestor_trans hc_anc hxu
      have hc_eq : c = wu := by
        by_contra hne
        exact Set.disjoint_left.mp
          (hT.disjoint_sector_of_isChild_ne hc_child hwu_child hne) hcu hwu_anc
      exact hc_eq ▸ hc_anc
  have h_wv_sub : ∀ x ∈ (hT.uniquePath wv v).support, x ∈ hT.sector r wv := by
    intro x hx
    exact ((mem_uniquePath_anc_iff hT hwv_anc).mp hx).1
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
    SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_append]
  refine ⟨(hT.uniquePath_isPath u a).support_nodup, (hT.uniquePath_isPath wv v).support_nodup, ?_⟩
  intro x hx₁ y hx₂ hxy
  subst hxy
  have hxw : x ∈ hT.sector r wv := h_wv_sub x hx₂
  rcases h_ua_sub x hx₁ with rfl | hxwu
  · exact hT.notMem_sector_of_isChild hwv_child hxw
  · exact Set.disjoint_left.mp hdisj hxwu hxw

/-- Reduction from general Tree Product (`2k` steps, size `2 * A.prog.size`) to
ancestor-to-descendant Tree Product (`k` steps, size `A.prog.size`) (`main.tex`, lines 824–858). -/
noncomputable def treeScheme_of_ancScheme {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {hT : T.IsTree} {r : V} {k : ℕ} (A : AncTreeQueryScheme T hT r k) :
    TreeQueryScheme T hT (2 * k) := by
  classical
  let P := A.prog.append A.prog.rev
  let liftF (t : Fin A.prog.size) : Fin P.size :=
    PrepProgram.appendLeft (P := A.prog) (Q := A.prog.rev) t
  let liftR (t : Fin A.prog.size) : Fin P.size :=
    PrepProgram.appendRight (P := A.prog) (Q := A.prog.rev) (⟨t.1, t.2⟩ : Fin A.prog.rev.size)
  have hevalF : ∀ t : Fin A.prog.size,
      P.eval FreeSemigroup.of (liftF t) = A.prog.eval FreeSemigroup.of t := fun t ↦
    PrepProgram.eval_appendLeft A.prog A.prog.rev FreeSemigroup.of t
  have hevalR : ∀ t : Fin A.prog.size,
      P.eval FreeSemigroup.of (liftR t) = A.prog.rev.eval FreeSemigroup.of ⟨t.1, t.2⟩ := fun t ↦
    PrepProgram.eval_appendRight A.prog A.prog.rev FreeSemigroup.of
      (⟨t.1, t.2⟩ : Fin A.prog.rev.size)
  have hmapF : ∀ (u v : V) (h : hT.IsAncestor r u v),
      listProd (((A.plan u v h).map liftF).map (P.eval FreeSemigroup.of))
        (by simp [A.plan_ne_nil u v h]) = treeProd hT FreeSemigroup.of u v := by
    intro u v h
    have hm : ((A.plan u v h).map liftF).map (P.eval FreeSemigroup.of) =
        (A.plan u v h).map (A.prog.eval FreeSemigroup.of) := by
      rw [List.map_map]; apply List.map_congr_left; intro t _; exact hevalF t
    rw [listProd_congr hm _ (by simp [A.plan_ne_nil u v h]), A.correct_free u v h]
  have hmapR : ∀ (u v : V) (h : hT.IsAncestor r u v),
      listProd (((A.plan u v h).reverse.map liftR).map (P.eval FreeSemigroup.of))
        (by simp [A.plan_ne_nil u v h]) = treeProd hT FreeSemigroup.of v u := by
    intro u v h
    have hm : ((A.plan u v h).reverse.map liftR).map (P.eval FreeSemigroup.of) =
        (A.plan u v h).reverse.map fun t ↦ A.prog.rev.eval FreeSemigroup.of ⟨t.1, t.2⟩ := by
      rw [List.map_map]; apply List.map_congr_left; intro t _; exact hevalR t
    rw [listProd_congr hm _ (by simp [A.plan_ne_nil u v h]), listProd_rev_eq_treeProd A h]
  refine
    { prog := P
      plan := fun u v ↦
        if huv : hT.IsAncestor r u v then (A.plan u v huv).map liftF
        else if hvu : hT.IsAncestor r v u then (A.plan v u hvu).reverse.map liftR
        else
          let a := lca hT r u v
          let hspec := treeProd_lca_split hT FreeSemigroup.of r u v huv hvu
          let w := hspec.choose
          let hw_anc : hT.IsAncestor r w v := hspec.choose_spec.2.1
          (A.plan a u (lca_isAncestor_left hT r u v)).reverse.map liftR ++
            (A.plan w v hw_anc).map liftF
      plan_ne_nil := fun u v ↦ by
        by_cases huv : hT.IsAncestor r u v
        · simp only [huv, ↓reduceDIte, ne_eq, List.map_eq_nil_iff]
          exact A.plan_ne_nil u v huv
        · by_cases hvu : hT.IsAncestor r v u
          · simp only [huv, ↓reduceDIte, hvu, ne_eq, List.map_eq_nil_iff, List.reverse_eq_nil_iff]
            exact A.plan_ne_nil v u hvu
          · simp only [huv, ↓reduceDIte, hvu, ne_eq, List.append_eq_nil_iff,
              List.map_eq_nil_iff, List.reverse_eq_nil_iff, not_and]
            intro hnil
            exact absurd hnil (A.plan_ne_nil _ _ _)
      plan_length_le := fun u v ↦ by
        by_cases huv : hT.IsAncestor r u v
        · simp only [huv, ↓reduceDIte, List.length_map]
          have := A.plan_length_le u v huv; omega
        · by_cases hvu : hT.IsAncestor r v u
          · simp only [huv, ↓reduceDIte, hvu, List.length_map, List.length_reverse]
            have := A.plan_length_le v u hvu; omega
          · simp only [huv, ↓reduceDIte, hvu, List.length_append, List.length_map,
              List.length_reverse]
            have h1 := A.plan_length_le (lca hT r u v) u (lca_isAncestor_left hT r u v)
            have hspec := treeProd_lca_split hT FreeSemigroup.of r u v huv hvu
            have h2 := A.plan_length_le hspec.choose v hspec.choose_spec.2.1
            omega
      correct_free := fun u v ↦ by
        by_cases huv : hT.IsAncestor r u v
        · simp only [huv, ↓reduceDIte]
          exact hmapF u v huv
        · by_cases hvu : hT.IsAncestor r v u
          · simp only [huv, ↓reduceDIte, hvu]
            exact hmapR v u hvu
          · simp only [huv, ↓reduceDIte, hvu, List.map_append]
            rw [listProd_append (by simp [A.plan_ne_nil]) (by simp [A.plan_ne_nil]),
              hmapR (lca hT r u v) u (lca_isAncestor_left hT r u v), hmapF]
            exact (treeProd_lca_split hT FreeSemigroup.of r u v huv hvu).choose_spec.2.2.symm }

/-- Exact size of `treeScheme_of_ancScheme`: `2 * A.prog.size`. -/
theorem treeScheme_of_ancScheme_size {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {hT : T.IsTree} {r : V} {k : ℕ} (A : AncTreeQueryScheme T hT r k) :
    (treeScheme_of_ancScheme A).prog.size = 2 * A.prog.size := by
  change A.prog.size + A.prog.size = 2 * A.prog.size
  omega

/-! ### Reusable Parent-Rank Tree Builder -/

/-- The undirected graph induced by a parent map `par : W → W`. -/
@[expose] def parentGraph {W : Type*} (par : W → W) : SimpleGraph W where
  Adj u v := u ≠ v ∧ (par u = v ∨ par v = u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `parentGraph par`. -/
theorem parentGraph_adj {W : Type*} (par : W → W) {u v : W} :
    (parentGraph par).Adj u v ↔ u ≠ v ∧ (par u = v ∨ par v = u) := by rfl

private theorem fst_edge_mem_edges {W : Type*} {G : SimpleGraph W} {u v : W}
    {p : G.Walk u v} (hp : ¬ p.Nil) : s(u, p.snd) ∈ p.edges := by
  cases p with
  | nil => exact (hp .nil).elim
  | cons _ _ => simp

/-- Any parent map `par : W → W` with a fixed root `r` and strictly decreasing rank `rk` defines
a tree (`SimpleGraph.IsTree`). -/
theorem isTree_parentGraph {W : Type*} (r : W) (par : W → W) (rk : W → ℕ)
    (hr : par r = r) (hdec : ∀ w, w ≠ r → rk (par w) < rk w) :
    (parentGraph par).IsTree := by
  classical
  have : Nonempty W := ⟨r⟩
  have hreach : ∀ w : W, (parentGraph par).Reachable w r := by
    intro w
    obtain ⟨m, hm⟩ : ∃ m, rk w = m := ⟨rk w, rfl⟩
    induction m using Nat.strongRecOn generalizing w with
    | ind m ih =>
      by_cases hwr : w = r
      · rw [hwr]
      · have hadj : (parentGraph par).Adj w (par w) := by
          refine ⟨fun heq ↦ ?_, Or.inl rfl⟩
          have hlt := hdec w hwr
          rw [← heq] at hlt
          omega
        exact hadj.reachable.trans (ih (rk (par w)) (hm ▸ hdec w hwr) (par w) rfl)
  have hconn : (parentGraph par).Connected :=
    ⟨fun u v ↦ (hreach u).trans (hreach v).symm⟩
  have hacyc : (parentGraph par).IsAcyclic := by
    intro v c hc
    have hsupp_ne : c.support.toFinset.Nonempty := ⟨v, by simp⟩
    obtain ⟨m, hm_mem, hmax⟩ := Finset.exists_max_image c.support.toFinset rk hsupp_ne
    have hm_supp : m ∈ c.support := List.mem_toFinset.mp hm_mem
    let c' : (parentGraph par).Walk m m := c.rotate m hm_supp
    have hc' : c'.IsCycle := hc.rotate hm_supp
    have hlen3 : 3 ≤ c'.length := hc'.three_le_length
    cases hce : c' with
    | nil =>
      rw [hce] at hlen3
      simp at hlen3
    | cons hadj₁ p₁ =>
      rename_i a
      have hp₁_ne : ¬ p₁.Nil := by
        intro hnil
        rw [hce] at hlen3
        have : p₁.length = 0 := SimpleGraph.Walk.length_eq_zero_iff.mpr hnil
        simp [this] at hlen3
      have hrev_ne : ¬ p₁.reverse.Nil := by
        rw [← SimpleGraph.Walk.length_eq_zero_iff, SimpleGraph.Walk.length_reverse,
          SimpleGraph.Walk.length_eq_zero_iff]
        exact hp₁_ne
      let b : W := p₁.reverse.snd
      have hadj₂ : (parentGraph par).Adj m b := p₁.reverse.adj_snd hrev_ne
      have ha_supp : a ∈ c.support := by
        have : a ∈ c'.support := by rw [hce]; simp
        exact (SimpleGraph.Walk.mem_support_rotate_iff c m hm_supp).mp this
      have hb_supp : b ∈ c.support := by
        have hb_rev : b ∈ p₁.reverse.support := p₁.reverse.getVert_mem_support 1
        have hb_p₁ : b ∈ p₁.support := by
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hb_rev
          exact hb_rev
        have : b ∈ c'.support := by rw [hce]; exact List.mem_cons_of_mem _ hb_p₁
        exact (SimpleGraph.Walk.mem_support_rotate_iff c m hm_supp).mp this
      have ha_ne_b : a ≠ b := by
        intro hab
        have hnodup := hc'.isTrail.edges_nodup
        rw [hce, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
        have hmb_mem : s(m, b) ∈ p₁.edges := by
          have h1 : s(m, b) ∈ p₁.reverse.edges := fst_edge_mem_edges hrev_ne
          rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at h1
          exact h1
        have hma_mem : s(m, a) ∈ p₁.edges := by
          have heq : s(m, a) = s(m, b) := congrArg (fun x ↦ s(m, x)) hab
          exact heq ▸ hmb_mem
        exact hnodup.1 hma_mem
      have hma : par m = a := by
        rcases hadj₁.2 with h | h
        · exact h
        · exfalso
          have har : a ≠ r := fun heq ↦ hadj₁.1 (by rw [← h, heq, hr, ← heq])
          have hlt := hdec a har
          rw [h] at hlt
          have hle := hmax a (List.mem_toFinset.mpr ha_supp)
          omega
      have hmb : par m = b := by
        rcases hadj₂.2 with h | h
        · exact h
        · exfalso
          have hbr : b ≠ r := fun heq ↦ hadj₂.1 (by rw [← h, heq, hr, ← heq])
          have hlt := hdec b hbr
          rw [h] at hlt
          have hle := hmax b (List.mem_toFinset.mpr hb_supp)
          omega
      exact ha_ne_b (hma.symm.trans hmb)
  exact ⟨hconn, hacyc⟩

/-- In `parentGraph par`, the unique `treeParent` of every vertex `w` is `par w`. -/
theorem treeParent_parentGraph {W : Type*} (r : W) (par : W → W) (rk : W → ℕ)
    (hr : par r = r) (hdec : ∀ w, w ≠ r → rk (par w) < rk w) (w : W) :
    (isTree_parentGraph r par rk hr hdec).treeParent r w = par w := by
  let hT := isTree_parentGraph r par rk hr hdec
  obtain ⟨m, hm⟩ : ∃ m, rk w = m := ⟨rk w, rfl⟩
  induction m using Nat.strongRecOn generalizing w with
  | ind m ih =>
    by_cases hwr : w = r
    · subst hwr
      rw [hT.treeParent_root, hr]
    · rw [hT.treeParent_eq_iff hwr, hT.isChild_def]
      have hadj : (parentGraph par).Adj (par w) w := by
        refine ⟨fun heq ↦ ?_, Or.inr rfl⟩
        have hlt := hdec w hwr
        rw [heq] at hlt
        omega
      refine ⟨hadj, ?_⟩
      have hnot : w ∉ (hT.uniquePath r (par w)).support := by
        intro hw_mem
        have hbound : ∀ u : W, rk u < m →
            ∀ x ∈ (hT.uniquePath r u).support, rk x ≤ rk u := by
          intro u hru
          obtain ⟨k, hk⟩ : ∃ k, rk u = k := ⟨rk u, rfl⟩
          induction k using Nat.strongRecOn generalizing u with
          | ind k ihk =>
            by_cases hur : u = r
            · subst hur
              intro x hx
              rw [hT.uniquePath_self, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
              subst hx; exact le_rfl
            · have htp : hT.treeParent r u = par u := ih k (by omega) u hk
              have hlt_pu : rk (par u) < rk u := hdec u hur
              intro x hx
              have hanc := (hT.isAncestor_iff_eq_or_isAncestor_treeParent hur).mp hx
              rw [htp] at hanc
              rcases hanc with rfl | hx_pu
              · exact le_rfl
              · exact le_trans (ihk (rk (par u)) (hk ▸ hlt_pu) (par u) (by omega) rfl x hx_pu)
                  hlt_pu.le
        have hle := hbound (par w) (hm ▸ hdec w hwr) w hw_mem
        have hlt := hdec w hwr
        omega
      have hcat : ((hT.uniquePath r (par w)).concat hadj).IsPath := by
        rw [SimpleGraph.Walk.isPath_concat]
        exact ⟨hT.uniquePath_isPath r (par w), hnot⟩
      have huniq : (hT.uniquePath r (par w)).concat hadj = hT.uniquePath r w :=
        hT.uniquePath_eq_of_isPath hcat
      rw [hT.isAncestor_def, ← huniq, SimpleGraph.Walk.support_concat, List.mem_append]
      exact Or.inl (SimpleGraph.Walk.end_mem_support _)

/-- Children characterization in `parentGraph par`. -/
theorem isChild_parentGraph_iff {W : Type*} (r : W) (par : W → W) (rk : W → ℕ)
    (hr : par r = r) (hdec : ∀ w, w ≠ r → rk (par w) < rk w) {u v : W} :
    (isTree_parentGraph r par rk hr hdec).IsChild r u v ↔ v ≠ r ∧ par v = u := by
  let hT := isTree_parentGraph r par rk hr hdec
  constructor
  · intro h
    refine ⟨h.ne_root, ?_⟩
    rw [← treeParent_parentGraph r par rk hr hdec v]
    exact hT.isAncestor_treeParent_of_isChild h
  · rintro ⟨hvr, hpar⟩
    rw [← hT.treeParent_eq_iff hvr, treeParent_parentGraph r par rk hr hdec v]
    exact hpar

/-! ### Finite Subtrees, Sizes, and Induced Connected Subtrees -/

/-- The finite set of children of `v` in a finite rooted tree `(T, r)`. -/
noncomputable def childrenFin {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) : Finset V := by
  classical
  exact Finset.univ.filter (hT.IsChild r v)

@[simp]
theorem mem_childrenFin_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r v c : V} : c ∈ childrenFin hT r v ↔ hT.IsChild r v c := by
  classical
  simp [childrenFin]

/-- The finite set of descendants of `v` (including `v`) in a finite rooted tree `(T, r)`. -/
noncomputable def subtreeFinset {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) : Finset V := by
  classical
  exact Finset.univ.filter (hT.IsAncestor r v)

@[simp]
theorem mem_subtreeFinset_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r v w : V} : w ∈ subtreeFinset hT r v ↔ hT.IsAncestor r v w := by
  classical
  simp [subtreeFinset]

/-- Number of vertices in the subtree rooted at `v` (`SIZE(v)` in `main.tex`, line 999). -/
noncomputable def subtreeSize {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) : ℕ :=
  (subtreeFinset hT r v).card

/-- `subtreeSize hT r v` equals `(subtreeFinset hT r v).card`. -/
theorem subtreeSize_eq_card {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) : subtreeSize hT r v = (subtreeFinset hT r v).card := by
  rfl

/-- Every subtree has size at most `Fintype.card V`. -/
theorem subtreeSize_le_card {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) : subtreeSize hT r v ≤ Fintype.card V := by
  exact Finset.card_le_univ _

/-- `subtreeSize` at the root equals `Fintype.card V`. -/
theorem subtreeSize_root {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) : subtreeSize hT r r = Fintype.card V := by
  classical
  unfold subtreeSize
  have heq : subtreeFinset hT r r = Finset.univ := by
    ext x; simp
  rw [heq, Finset.card_univ]

/-- Every vertex belongs to its own subtree, so `1 ≤ subtreeSize hT r v`. -/
theorem one_le_subtreeSize {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) : 1 ≤ subtreeSize hT r v :=
  Finset.one_le_card.mpr ⟨v, (mem_subtreeFinset_iff hT).mpr (hT.isAncestor_refl r v)⟩

/-- Fundamental subtree-size recurrence (`main.tex`, lines 1001–1003):
`subtreeSize hT r v = 1 + ∑ c ∈ childrenFin hT r v, subtreeSize hT r c`. -/
theorem subtreeSize_eq_one_add_sum_children {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) :
    subtreeSize hT r v = 1 + ∑ c ∈ childrenFin hT r v, subtreeSize hT r c := by
  classical
  unfold subtreeSize
  have hpart : subtreeFinset hT r v =
      insert v ((childrenFin hT r v).biUnion (subtreeFinset hT r)) := by
    ext x
    simp only [mem_subtreeFinset_iff, Finset.mem_insert, Finset.mem_biUnion, mem_childrenFin_iff]
    constructor
    · intro hx
      by_cases hxv : x = v
      · exact Or.inl hxv
      · right
        obtain ⟨c, ⟨hc, hcx⟩, _⟩ := (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨hx, hxv⟩
        exact ⟨c, hc, hcx⟩
    · rintro (rfl | ⟨c, hc, hcx⟩)
      · exact hT.isAncestor_refl r x
      · exact hT.isAncestor_trans hc.isAncestor hcx
  have hnotmem : v ∉ (childrenFin hT r v).biUnion (subtreeFinset hT r) := by
    simp only [Finset.mem_biUnion, mem_childrenFin_iff, mem_subtreeFinset_iff, not_exists, not_and]
    intro c hc
    exact hT.notMem_sector_of_isChild hc
  have hdisj : ((childrenFin hT r v : Set V)).PairwiseDisjoint (subtreeFinset hT r) := by
    intro c₁ hc₁ c₂ hc₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have h1 := (mem_childrenFin_iff hT).mp hc₁
    have h2 := (mem_childrenFin_iff hT).mp hc₂
    exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne h1 h2 hne)
      ((mem_subtreeFinset_iff hT).mp hw₁) ((mem_subtreeFinset_iff hT).mp hw₂)
  rw [hpart, Finset.card_insert_of_notMem hnotmem, Finset.card_biUnion hdisj]
  omega

/-- Every non-root vertex is a child of a unique vertex, so the sum of child counts is `|V| - 1`. -/
theorem sum_card_childrenFin {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    ∑ v : V, (childrenFin hT r v).card = Fintype.card V - 1 := by
  classical
  have hdisj : ((Finset.univ : Finset V) : Set V).PairwiseDisjoint (childrenFin hT r) := by
    intro u _ v _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hwu hwv
    exact hne (((mem_childrenFin_iff hT).mp hwu).unique_parent ((mem_childrenFin_iff hT).mp hwv))
  have hunion : Finset.univ.biUnion (childrenFin hT r) = Finset.univ.erase r := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_childrenFin_iff,
      Finset.mem_erase, and_true]
    constructor
    · rintro ⟨u, hu⟩
      exact hu.ne_root
    · intro hne
      exact ⟨hT.treeParent r w, hT.isChild_treeParent hne⟩
  rw [← Finset.card_biUnion hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ r),
    Finset.card_univ]

/-- A rooted tree `(T, r)` is binary if every vertex has at most 2 children. -/
def IsBinaryTree {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) : Prop :=
  ∀ v : V, (childrenFin hT r v).card ≤ 2

/-- Characterization of `IsBinaryTree`: every vertex has at most 2 children. -/
theorem isBinaryTree_iff {V : Type*} [Fintype V] {T : SimpleGraph V} {hT : T.IsTree} {r : V} :
    IsBinaryTree hT r ↔ ∀ v : V, (childrenFin hT r v).card ≤ 2 := by
  rfl

/-- A subset `S ⊆ V` is a rooted connected subtree above `rS ∈ S` if `rS` is an ancestor of every
vertex in `S` and every `v ∈ S \ {rS}` has its parent in `S`. -/
structure ParentClosed {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (S : Finset V) (rS : V) : Prop where
  /-- The subtree root belongs to `S`. -/
  root_mem : rS ∈ S
  /-- Every vertex in `S` is a descendant of `rS`. -/
  root_isAncestor : ∀ v ∈ S, hT.IsAncestor r rS v
  /-- Every non-root vertex in `S` has its parent in `S`. -/
  parent_mem : ∀ v ∈ S, v ≠ rS → hT.treeParent r v ∈ S

/-- Induced parent map on a `ParentClosed` subset `S`. -/
noncomputable def subPar {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {hT : T.IsTree} {r : V} {S : Finset V} {rS : V}
    (hS : ParentClosed hT r S rS) (v : {x // x ∈ S}) : {x // x ∈ S} :=
  if hv : v.1 = rS then ⟨rS, hS.root_mem⟩ else ⟨hT.treeParent r v.1, hS.parent_mem v.1 v.2 hv⟩

/-- For any non-root vertex `v` in `S`, `(subPar hS v).1 = hT.treeParent r v.1`. -/
theorem subPar_val_of_ne {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {hT : T.IsTree} {r : V} {S : Finset V} {rS : V}
    (hS : ParentClosed hT r S rS) {v : {x // x ∈ S}} (hv : v.1 ≠ rS) :
    (subPar hS v).1 = hT.treeParent r v.1 := by
  simp [subPar, hv]

/-- Induced rooted tree on a `ParentClosed` subset `S`. -/
noncomputable def subTree {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {hT : T.IsTree} {r : V} {S : Finset V} {rS : V}
    (hS : ParentClosed hT r S rS) : SimpleGraph {x // x ∈ S} :=
  parentGraph (subPar hS)

private theorem subPar_root {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {hT : T.IsTree} {r : V} {S : Finset V} {rS : V}
    (hS : ParentClosed hT r S rS) : subPar hS ⟨rS, hS.root_mem⟩ = ⟨rS, hS.root_mem⟩ := by
  simp [subPar]

private theorem subPar_rank_lt {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {hT : T.IsTree} {r : V} {S : Finset V} {rS : V}
    (hS : ParentClosed hT r S rS) (w : {x // x ∈ S}) (hw : w ≠ ⟨rS, hS.root_mem⟩) :
    T.vertexLength r (subPar hS w).1 < T.vertexLength r w.1 := by
  have hwne : w.1 ≠ rS := fun h ↦ hw (Subtype.ext h)
  have hwr : w.1 ≠ r := by
    intro h
    have hanc : hT.IsAncestor r rS r := h ▸ hS.root_isAncestor w.1 w.2
    have hrs : rS = r := (hT.isAncestor_root_iff).mp hanc
    exact hwne (h.trans hrs.symm)
  simp only [subPar, hwne, ↓reduceDIte]
  have := hT.vertexLength_treeParent_add_one hwr
  omega

/-- A `ParentClosed` subset induces a tree rooted at `⟨rS, hS.root_mem⟩`. -/
theorem isTree_subTree {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {hT : T.IsTree} {r : V} {S : Finset V} {rS : V}
    (hS : ParentClosed hT r S rS) : (subTree hS).IsTree :=
  isTree_parentGraph ⟨rS, hS.root_mem⟩ (subPar hS) (fun v ↦ T.vertexLength r v.1)
    (subPar_root hS) (subPar_rank_lt hS)

/-- `treeParent` in `subTree hS` equals `subPar hS`. -/
theorem treeParent_subTree {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {hT : T.IsTree} {r : V} {S : Finset V} {rS : V}
    (hS : ParentClosed hT r S rS) (v : {x // x ∈ S}) :
    (isTree_subTree hS).treeParent ⟨rS, hS.root_mem⟩ v = subPar hS v :=
  treeParent_parentGraph ⟨rS, hS.root_mem⟩ (subPar hS) (fun x ↦ T.vertexLength r x.1)
    (subPar_root hS) (subPar_rank_lt hS) v

/-- `IsChild` in `subTree hS` agrees with `IsChild` in `T`. -/
theorem isChild_subTree_iff {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {hT : T.IsTree} {r : V} {S : Finset V} {rS : V}
    (hS : ParentClosed hT r S rS) {u v : {x // x ∈ S}} :
    (isTree_subTree hS).IsChild ⟨rS, hS.root_mem⟩ u v ↔ hT.IsChild r u.1 v.1 := by
  change (isTree_parentGraph ⟨rS, hS.root_mem⟩ (subPar hS) (fun x ↦ T.vertexLength r x.1)
    (subPar_root hS) (subPar_rank_lt hS)).IsChild ⟨rS, hS.root_mem⟩ u v ↔ _
  rw [isChild_parentGraph_iff ⟨rS, hS.root_mem⟩ (subPar hS)
    (fun x ↦ T.vertexLength r x.1) (subPar_root hS) (subPar_rank_lt hS)]
  constructor
  · rintro ⟨hvne, hpar⟩
    have hvne' : v.1 ≠ rS := fun h ↦ hvne (Subtype.ext h)
    have hvr : v.1 ≠ r := by
      intro h
      have := (hT.isAncestor_root_iff).mp (h ▸ hS.root_isAncestor v.1 v.2)
      exact hvne' (h.trans this.symm)
    simp only [subPar, hvne', ↓reduceDIte] at hpar
    have heq : hT.treeParent r v.1 = u.1 := congrArg Subtype.val hpar
    exact (hT.treeParent_eq_iff hvr).mp heq
  · intro hc
    have hvne' : v.1 ≠ rS := by
      intro hv
      have huanc : hT.IsAncestor r rS u.1 := hS.root_isAncestor u.1 u.2
      exact hc.ne (hT.isAncestor_antisymm hc.isAncestor (hv ▸ huanc))
    refine ⟨fun h ↦ hvne' (congrArg Subtype.val h), ?_⟩
    apply Subtype.ext
    simp only [subPar, hvne', ↓reduceDIte]
    exact hT.isAncestor_treeParent_of_isChild hc

/-- `IsAncestor` in `subTree hS` agrees with `IsAncestor` in `T`. -/
theorem isAncestor_subTree_iff {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {hT : T.IsTree} {r : V} {S : Finset V} {rS : V}
    (hS : ParentClosed hT r S rS) {u v : {x // x ∈ S}} :
    (isTree_subTree hS).IsAncestor ⟨rS, hS.root_mem⟩ u v ↔ hT.IsAncestor r u.1 v.1 := by
  obtain ⟨m, hm⟩ : ∃ m, T.vertexLength r v.1 = m := ⟨T.vertexLength r v.1, rfl⟩
  induction m using Nat.strongRecOn generalizing v with
  | ind m ih =>
    by_cases hv : v = ⟨rS, hS.root_mem⟩
    · subst hv
      rw [(isTree_subTree hS).isAncestor_root_iff]
      constructor
      · rintro rfl; exact hT.isAncestor_refl r rS
      · intro h
        exact Subtype.ext (hT.isAncestor_antisymm h (hS.root_isAncestor u.1 u.2))
    · have hvrS : v.1 ≠ rS := fun h ↦ hv (Subtype.ext h)
      have hvr : v.1 ≠ r := by
        intro h
        exact hvrS (h.trans ((hT.isAncestor_root_iff).mp (h ▸ hS.root_isAncestor v.1 v.2)).symm)
      rw [(isTree_subTree hS).isAncestor_iff_eq_or_isAncestor_treeParent hv,
        hT.isAncestor_iff_eq_or_isAncestor_treeParent hvr,
        treeParent_subTree hS v]
      have hpar_val : (subPar hS v).1 = hT.treeParent r v.1 := by
        simp [subPar, hvrS]
      have hlt : T.vertexLength r (subPar hS v).1 < m := hm ▸ subPar_rank_lt hS v hv
      rw [ih (T.vertexLength r (subPar hS v).1) hlt rfl, hpar_val]
      exact ⟨fun h ↦ h.imp (congrArg Subtype.val) id, fun h ↦ h.imp Subtype.ext id⟩

/-- `treeProd` in `subTree hS` equals `treeProd` in `T` for ancestor-descendant pairs. -/
theorem treeProd_subTree_anc {V S' : Type*} [DecidableEq V] [Semigroup S'] {T : SimpleGraph V}
    {hT : T.IsTree} {r : V} {S : Finset V} {rS : V} (hS : ParentClosed hT r S rS)
    (val : V → S') {u v : {x // x ∈ S}} (huv : hT.IsAncestor r u.1 v.1) :
    treeProd (isTree_subTree hS) (fun x ↦ val x.1) u v = treeProd hT val u.1 v.1 := by
  obtain ⟨m, hm⟩ : ∃ m, T.vertexLength r v.1 = m := ⟨T.vertexLength r v.1, rfl⟩
  induction m using Nat.strongRecOn generalizing v with
  | ind m ih =>
    by_cases heq : u = v
    · subst heq; simp
    · have hne : u.1 ≠ v.1 := fun h ↦ heq (Subtype.ext h)
      have hvrS : v.1 ≠ rS := by
        intro hv
        exact hne (hT.isAncestor_antisymm huv (hv ▸ hS.root_isAncestor u.1 u.2))
      have hv_ne : v ≠ ⟨rS, hS.root_mem⟩ := fun h ↦ hvrS (congrArg Subtype.val h)
      have hvr : v.1 ≠ r := by
        intro h
        exact hvrS (h.trans ((hT.isAncestor_root_iff).mp (h ▸ hS.root_isAncestor v.1 v.2)).symm)
      set p : {x // x ∈ S} := subPar hS v
      have hp_val : p.1 = hT.treeParent r v.1 := by simp [p, subPar, hvrS]
      have hchild_sub : (isTree_subTree hS).IsChild ⟨rS, hS.root_mem⟩ p v :=
        (isChild_subTree_iff hS).mpr (by rw [hp_val]; exact hT.isChild_treeParent hvr)
      have hchild_T : hT.IsChild r p.1 v.1 := (isChild_subTree_iff hS).mp hchild_sub
      have hup_T : hT.IsAncestor r u.1 p.1 := by
        rw [hp_val]
        exact ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hvr).mp huv).resolve_left hne
      have hup_sub : (isTree_subTree hS).IsAncestor ⟨rS, hS.root_mem⟩ u p :=
        (isAncestor_subTree_iff hS).mpr hup_T
      rw [treeProd_anc_split_child (isTree_subTree hS) _ hup_sub hchild_sub
            ((isTree_subTree hS).isAncestor_refl _ _),
        treeProd_anc_split_child hT _ hup_T hchild_T (hT.isAncestor_refl _ _),
        treeProd_self, treeProd_self]
      congr 1
      exact ih (T.vertexLength r p.1) (hm ▸ subPar_rank_lt hS v hv_ne) hup_T rfl

/-- Any `ParentClosed` subset of a binary tree induces a binary tree. -/
theorem isBinary_subTree {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    {hT : T.IsTree} {r : V} {S : Finset V} {rS : V}
    (hS : ParentClosed hT r S rS) (hbin : IsBinaryTree hT r) :
    IsBinaryTree (isTree_subTree hS) ⟨rS, hS.root_mem⟩ := by
  classical
  intro u
  have hsub : (childrenFin (isTree_subTree hS) ⟨rS, hS.root_mem⟩ u).image Subtype.val ⊆
      childrenFin hT r u.1 := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨c, hc, rfl⟩
    rw [mem_childrenFin_iff] at hc ⊢
    exact (isChild_subTree_iff hS).mp hc
  calc (childrenFin (isTree_subTree hS) ⟨rS, hS.root_mem⟩ u).card
      = ((childrenFin (isTree_subTree hS) ⟨rS, hS.root_mem⟩ u).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (childrenFin hT r u.1).card := Finset.card_le_card hsub
    _ ≤ 2 := hbin u.1

/-- `subtreeFinset hT r c` is `ParentClosed` above `c`. -/
theorem parentClosed_subtreeFinset {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r c : V) :
    ParentClosed hT r (subtreeFinset hT r c) c := by
  refine ⟨(mem_subtreeFinset_iff hT).mpr (hT.isAncestor_refl r c),
    fun v hv ↦ (mem_subtreeFinset_iff hT).mp hv, fun v hv hvc ↦ ?_⟩
  have hcv : hT.IsAncestor r c v := (mem_subtreeFinset_iff hT).mp hv
  have hvr : v ≠ r := by
    intro h
    exact hvc (h.trans ((hT.isAncestor_root_iff).mp (h ▸ hcv)).symm)
  rw [mem_subtreeFinset_iff]
  exact ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hvr).mp hcv).resolve_left (Ne.symm hvc)

/-- For any non-root `c ≠ r`, the complement `Finset.univ \ subtreeFinset hT r c` is
`ParentClosed` above `r`. -/
theorem parentClosed_sdiff_subtreeFinset {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r c : V} (hc : c ≠ r) :
    ParentClosed hT r (Finset.univ \ subtreeFinset hT r c) r := by
  refine ⟨?_, fun _ _ ↦ hT.isAncestor_root r _, fun v hv hvr ↦ ?_⟩
  · rw [Finset.mem_sdiff, mem_subtreeFinset_iff]
    exact ⟨Finset.mem_univ r, fun h ↦ hc ((hT.isAncestor_root_iff).mp h)⟩
  · rw [Finset.mem_sdiff, mem_subtreeFinset_iff] at hv ⊢
    refine ⟨Finset.mem_univ _, fun hcp ↦ hv.2 ?_⟩
    exact hT.isAncestor_trans hcp (hT.treeParent_isAncestor hvr)

end Papers.arxiv_2406_06321
