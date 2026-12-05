module

public import Papers.arxiv_2408_14327.Defs
import Mathlib.Data.Finset.Sort

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunrit Chakraborty, Rayleigh Lei, XuanLong
   Nguyen, "Learning Topic Hierarchies by Tree-Directed Latent Variable Models",
   arXiv:2408.14327v1, https://arxiv.org/abs/2408.14327v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Directed Rooted Trees, Membership Counts, and Path-Set Identifiability

Structural theory of directed rooted trees (DRTs) for `arXiv:2408.14327`:
1. Path walk invariants (`DRT.pathVertexList_nodup`, `DRT.pathVertexList_head`,
   `DRT.mem_pathVertexList_iff_reflTransGen`, `DRT.pathVertexList_sublist_of_adj`,
   `DRT.pathVertexFinset_card_eq_pathLength`, `DRT.mem_pathVertexList_leaf_unique`), the
   undirected-tree characterization `isDRT_iff_isTree_isOriented_existsUnique_source`, DRT
   isomorphism equivalence and invariant preservation (`DRT.Iso.refl`, `.symm`, `.trans`,
   `DRT.mapEquiv`), and concrete non-DRT and non-realizable witnesses on `Fin 8` and `Fin 4`.
2. Leaf-count `membership` function and its root, sink, positivity, child-sum, monotonicity,
   no-branching equality, and strict-decrease properties.
3. Path-set identifiability (Lemma 2.1): forward isomorphism
   `drt_iso_of_pathVertexSetCollection_eq`, uniqueness
   `drt_eq_of_pathVertexSetCollection_eq_of_hasGeTwoChildren`, counterexample
   `exists_drt_iso_pathVertexSetCollection_ne` on `Fin 3`, and sharp permutation repair
   `drt_iso_iff_exists_perm_pathVertexSetCollection`.

## Source correspondence
- `body.tex`: Section 2.2 (Definitions 2.1–2.2, Lemma 2.1 `lemma:tree`).
- `appendix.tex`: Appendix A, Figure 7 (`drt_examples.pdf`), Appendix A.1 (`membership`),
  Proof of Lemma 2.1, and the non-realizable four-vertex path-set example.

## Source notes
- Lemma 2.1 (`body.tex:114`) states `↔` between equality of path vertex-set collections and DRT
  isomorphism on a shared vertex set `V`; the `←` direction fails whenever an isomorphism
  permutes vertex labels (witnessed by `exists_drt_iso_pathVertexSetCollection_ne` on `Fin 3`)
  and is repaired sharply up to `Equiv.Perm V` by
  `drt_iso_iff_exists_perm_pathVertexSetCollection`.
-/

public section

namespace Papers.arxiv_2408_14327

open Finset Function Relation

/-! ### 1. Path Walks, DRT Characterizations, Isomorphisms, and Concrete Witnesses -/

section PathWalks
variable {V : Type*}

private lemma reflTransGen_of_mem_arrowWalk_vertices {D : Digraph V} {s t u : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) (hu : u ∈ p.vertices) : ReflTransGen D.Adj u t := by
  induction p with
  | nil => rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hu; exact hu ▸ .refl
  | @cons _ _ q e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hu
    rcases hu with hq | rfl
    · exact (ih hq).tail e.down
    · exact .refl

section FinitePathWalks
variable [Finite V]

/-- Every root-to-vertex path vertex list of a finite DRT is nonempty. -/
theorem DRT.pathVertexList_ne_nil (T : DRT V) (v : V) : T.pathVertexList v ≠ [] :=
  List.ne_nil_of_mem (T.self_mem_pathVertexList v)

/-- Every root-to-vertex path vertex list of a finite DRT has no duplicate vertices. -/
theorem DRT.pathVertexList_nodup (T : DRT V) (v : V) : (T.pathVertexList v).Nodup := by
  rw [DRT.pathVertexList_def]
  exact (TauCeti.ArrowWalk.isPath_def (T.pathWalk v)).mp
    (T.isOutForest.isAcyclic.isPath_arrowWalk (T.pathWalk v))

/-- The head option of every root-to-vertex path vertex list is `some T.root`. -/
theorem DRT.pathVertexList_head? (T : DRT V) (v : V) :
    (T.pathVertexList v).head? = some T.root := by
  rw [DRT.pathVertexList_def]
  exact @Quiver.Path.vertices_head? V ⟨T.digraph.AdjHom⟩ T.root v (T.pathWalk v)

/-- The first vertex of every root-to-vertex path vertex list is `T.root`. -/
theorem DRT.pathVertexList_head (T : DRT V) (v : V) :
    (T.pathVertexList v).head (T.pathVertexList_ne_nil v) = T.root :=
  Option.some.inj
    ((List.head?_eq_some_head (T.pathVertexList_ne_nil v)).symm.trans (T.pathVertexList_head? v))

/-- The root belongs to every root-to-vertex path vertex list. -/
theorem DRT.root_mem_pathVertexList (T : DRT V) (v : V) : T.root ∈ T.pathVertexList v :=
  List.mem_of_mem_head? (T.pathVertexList_head? v)

/-- The last option of every root-to-vertex path vertex list is `some v`. -/
theorem DRT.pathVertexList_getLast? (T : DRT V) (v : V) :
    (T.pathVertexList v).getLast? = some v := by
  rw [DRT.pathVertexList_def]; exact (T.pathWalk v).vertices_getLast?

/-- The last vertex of every root-to-vertex path vertex list is `v`. -/
theorem DRT.pathVertexList_getLast (T : DRT V) (v : V) :
    (T.pathVertexList v).getLast (T.pathVertexList_ne_nil v) = v :=
  Option.some.inj ((List.getLast?_eq_some_getLast (T.pathVertexList_ne_nil v)).symm.trans
    (T.pathVertexList_getLast? v))

/-- Vertex `u` lies on the unique root-to-`v` walk iff `v` is reachable from `u`. -/
theorem DRT.mem_pathVertexList_iff_reflTransGen (T : DRT V) {u v : V} :
    u ∈ T.pathVertexList v ↔ ReflTransGen T.digraph.Adj u v := by
  constructor
  · intro hu; rw [DRT.pathVertexList_def] at hu
    exact reflTransGen_of_mem_arrowWalk_vertices (T.pathWalk v) hu
  · intro huv
    obtain ⟨p₁⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (T.root_reflTransGen u)
    obtain ⟨p₂⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr huv
    have heq := T.isOutForest.eq_of_arrowWalk (p₁.comp p₂) (T.pathWalk v)
    rw [DRT.pathVertexList_def, ← heq, TauCeti.ArrowWalk.vertices_comp, List.mem_append]
    exact .inr (List.mem_of_mem_head? (@Quiver.Path.vertices_head? V ⟨T.digraph.AdjHom⟩ u v p₂))

/-- Appending an arc `(u, v)` appends `v` to the root-to-`u` path vertex list. -/
theorem DRT.pathVertexList_of_adj (T : DRT V) {u v : V} (hadj : T.digraph.Adj u v) :
    T.pathVertexList v = T.pathVertexList u ++ [v] := by
  have heq := T.isOutForest.eq_of_arrowWalk ((T.pathWalk u).cons ⟨hadj⟩) (T.pathWalk v)
  rw [DRT.pathVertexList_def, ← heq, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
    DRT.pathVertexList_def]

/-- Across an arc `(u, v)`, the root-to-`u` vertex list is a sublist of the root-to-`v` list. -/
theorem DRT.pathVertexList_sublist_of_adj (T : DRT V) {u v : V} (hadj : T.digraph.Adj u v) :
    List.Sublist (T.pathVertexList u) (T.pathVertexList v) := by
  rw [T.pathVertexList_of_adj hadj]; exact List.sublist_append_left _ _

/-- Along directed reachability `u ⇝ v`, `T.pathVertexList u` is a prefix of `T.pathVertexList v`.
-/
theorem DRT.pathVertexList_isPrefix_of_reflTransGen (T : DRT V) {u v : V}
    (huv : ReflTransGen T.digraph.Adj u v) :
    List.IsPrefix (T.pathVertexList u) (T.pathVertexList v) := by
  induction huv with
  | refl => exact List.prefix_rfl
  | @tail x y _ hxy ih => exact ih.trans (T.pathVertexList_of_adj hxy ▸ List.prefix_append _ _)

/-- Along directed reachability `u ⇝ v`, `T.pathVertexList u` is a sublist of
`T.pathVertexList v`. -/
theorem DRT.pathVertexList_sublist_of_reflTransGen (T : DRT V) {u v : V}
    (huv : ReflTransGen T.digraph.Adj u v) :
    List.Sublist (T.pathVertexList u) (T.pathVertexList v) :=
  (T.pathVertexList_isPrefix_of_reflTransGen huv).sublist

/-- The root-to-`T.root` vertex list is `[T.root]`. -/
theorem DRT.pathVertexList_root (T : DRT V) : T.pathVertexList T.root = [T.root] := by
  have heq := T.isOutForest.eq_of_arrowWalk (TauCeti.ArrowWalk.nil T.root) (T.pathWalk T.root)
  rw [DRT.pathVertexList_def, ← heq, TauCeti.ArrowWalk.vertices_nil]

/-- The path length of `T.root` is `1`. -/
theorem DRT.pathLength_root (T : DRT V) : T.pathLength T.root = 1 := by
  rw [DRT.pathLength_def, T.pathVertexList_root, List.length_singleton]

/-- Across an arc `(u, v)`, `T.pathLength v = T.pathLength u + 1`. -/
theorem DRT.pathLength_of_adj (T : DRT V) {u v : V} (hadj : T.digraph.Adj u v) :
    T.pathLength v = T.pathLength u + 1 := by
  rw [DRT.pathLength_def, DRT.pathLength_def, T.pathVertexList_of_adj hadj, List.length_append,
    List.length_singleton]

/-- Along directed reachability `u ⇝ v`, `T.pathLength u ≤ T.pathLength v`. -/
theorem DRT.pathLength_le_of_reflTransGen (T : DRT V) {u v : V}
    (huv : ReflTransGen T.digraph.Adj u v) : T.pathLength u ≤ T.pathLength v := by
  rw [DRT.pathLength_def, DRT.pathLength_def]
  exact (T.pathVertexList_sublist_of_reflTransGen huv).length_le

/-- The cardinality of `T.pathVertexFinset v` equals `T.pathLength v`. -/
theorem DRT.pathVertexFinset_card_eq_pathLength (T : DRT V) (v : V) :
    (T.pathVertexFinset v).card = T.pathLength v := by
  classical
  have hfin : T.pathVertexFinset v = (T.pathVertexList v).toFinset := by ext u; simp
  rw [hfin, List.toFinset_card_of_nodup (T.pathVertexList_nodup v), DRT.pathLength_def]

/-- A sink `l` belongs to `T.pathVertexList v` if and only if `l = v`. -/
theorem DRT.mem_pathVertexList_of_isSink (T : DRT V) {l v : V} (hl : T.digraph.IsSink l) :
    l ∈ T.pathVertexList v ↔ l = v := by
  rw [T.mem_pathVertexList_iff_reflTransGen]
  exact ⟨fun h ↦ (hl.eq_of_reflTransGen h).symm, fun h ↦ h ▸ .refl⟩

/-- A leaf `l` lies on the maximal path to leaf `l'` if and only if `l = l'`. -/
theorem DRT.mem_pathVertexList_leaf_unique (T : DRT V) (l l' : T.Leaf) :
    l.1 ∈ T.pathVertexList l'.1 ↔ l = l' := by
  rw [T.mem_pathVertexList_of_isSink l.2]
  exact ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩

/-- The map sending a leaf to its path vertex set is injective. -/
theorem DRT.pathVertexFinset_inj_leaf (T : DRT V) :
    Function.Injective fun l : T.Leaf ↦ (T.pathVertexFinset l.1 : Set V) := by
  intro l₁ l₂ heq; dsimp only at heq
  have hl : l₁.1 ∈ (T.pathVertexFinset l₂.1 : Set V) := by
    rw [← heq, Finset.mem_coe, DRT.mem_pathVertexFinset_iff]; exact T.self_mem_pathVertexList l₁.1
  rwa [Finset.mem_coe, DRT.mem_pathVertexFinset_iff, T.mem_pathVertexList_leaf_unique] at hl

end FinitePathWalks

private lemma adj_toSimpleGraphInclusive_of_adj {D : Digraph V} (hOri : D.IsOriented) {u v : V}
    (h : D.Adj u v) : D.toSimpleGraphInclusive.Adj u v :=
  ⟨hOri.isLoopless.ne_of_adj h, .inl h⟩

private def arrowWalkToSimpleGraphWalk {D : Digraph V} (hOri : D.IsOriented) {s : V} :
    ∀ {t : V}, TauCeti.ArrowWalk D.AdjHom s t → D.toSimpleGraphInclusive.Walk s t
  | _, @Quiver.Path.nil _ .(_) _ => .nil
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e =>
    (arrowWalkToSimpleGraphWalk hOri p).concat (adj_toSimpleGraphInclusive_of_adj hOri e.down)

private lemma support_arrowWalkToSimpleGraphWalk {D : Digraph V} (hOri : D.IsOriented)
    {s t : V} (p : TauCeti.ArrowWalk D.AdjHom s t) :
    (arrowWalkToSimpleGraphWalk hOri p).support = p.vertices := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change ((arrowWalkToSimpleGraphWalk hOri p).concat _).support = _
    rw [SimpleGraph.Walk.support_concat, ih, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append]

private lemma length_arrowWalkToSimpleGraphWalk {D : Digraph V} (hOri : D.IsOriented)
    {s t : V} (p : TauCeti.ArrowWalk D.AdjHom s t) :
    (arrowWalkToSimpleGraphWalk hOri p).length = TauCeti.ArrowWalk.length p := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change ((arrowWalkToSimpleGraphWalk hOri p).concat _).length = TauCeti.ArrowWalk.length p + 1
    rw [SimpleGraph.Walk.length_concat, ih]

private lemma isAcyclic_of_toSimpleGraphInclusive_isAcyclic {D : Digraph V}
    (hG : D.toSimpleGraphInclusive.IsAcyclic) (hOri : D.IsOriented) : D.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_not_exists_isCycle]
  rintro ⟨v, c, hc⟩
  obtain ⟨hlen_pos, hnodup_tail⟩ := (TauCeti.ArrowWalk.isCycle_def c).mp hc
  cases c with
  | nil => exact Nat.lt_irrefl 0 hlen_pos
  | @cons u _ p e =>
    let p' : TauCeti.ArrowWalk D.AdjHom v u := p
    have hp_ne : p'.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ v u p
    have hp_head : p'.vertices = v :: p'.vertices.tail := by
      conv_lhs => rw [← List.cons_head_tail hp_ne]
      rw [@Quiver.Path.vertices_head_eq V ⟨D.AdjHom⟩ v u p hp_ne]
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
      List.tail_append_of_ne_nil hp_ne, List.nodup_append] at hnodup_tail
    have hp_nodup : p'.vertices.Nodup := by
      rw [hp_head, List.nodup_cons]
      exact ⟨fun hv ↦ hnodup_tail.2.2 v hv v (List.mem_singleton_self v) rfl, hnodup_tail.1⟩
    have hw_path : (arrowWalkToSimpleGraphWalk hOri p').IsPath := by
      rw [SimpleGraph.Walk.isPath_def, support_arrowWalkToSimpleGraphWalk hOri p']; exact hp_nodup
    have hp_len_ge_two : 2 ≤ TauCeti.ArrowWalk.length p' := by
      cases p with
      | nil => exact (hOri.isLoopless v e.down).elim
      | @cons z _ q e' =>
        cases q with
        | nil => exact (hOri.not_adj_symm e'.down e.down).elim
        | cons _ _ => change 2 ≤ TauCeti.ArrowWalk.length _ + 1 + 1; omega
    have hpath_eq : (⟨arrowWalkToSimpleGraphWalk hOri p', hw_path⟩ :
        D.toSimpleGraphInclusive.Path v u) =
        SimpleGraph.Path.singleton (adj_toSimpleGraphInclusive_of_adj hOri e.down).symm :=
      (hG.subsingleton_path v u).elim _ _
    have hlen_eq : (arrowWalkToSimpleGraphWalk hOri p').length = 1 := by
      simpa using congrArg (fun q : D.toSimpleGraphInclusive.Path v u ↦ q.1.length) hpath_eq
    rw [length_arrowWalkToSimpleGraphWalk hOri p'] at hlen_eq; omega

/-- A finite digraph `T` is a DRT if and only if its inclusive underlying simple graph is a tree,
`T` is oriented, and `T` has a unique source. -/
theorem isDRT_iff_isTree_isOriented_existsUnique_source [Finite V] {T : Digraph V} :
    IsDRT T ↔ T.toSimpleGraphInclusive.IsTree ∧ T.IsOriented ∧ ∃! r : V, T.IsSource r := by
  rw [isDRT_iff]; constructor
  · rintro ⟨hOF, huniq⟩
    let Tdrt : DRT V := ⟨T, isDRT_iff.mpr ⟨hOF, huniq⟩⟩
    have : Nonempty V := Tdrt.nonempty
    have hconn : T.toSimpleGraphInclusive.Connected := ⟨fun u v ↦ by
      have hru := Digraph.toWCC_eq_iff_reachable.mp
        (Digraph.toWCC_eq_of_reflTransGen (Tdrt.root_reflTransGen u))
      have hrv := Digraph.toWCC_eq_iff_reachable.mp
        (Digraph.toWCC_eq_of_reflTransGen (Tdrt.root_reflTransGen v))
      exact hru.symm.trans hrv⟩
    exact ⟨⟨hconn, hOF.isAcyclic_toSimpleGraphInclusive⟩, hOF.isOriented, huniq⟩
  · rintro ⟨htree, hori, ⟨r, hr, huniq⟩⟩
    refine ⟨?_, ⟨r, hr, huniq⟩⟩
    have hAcyc := isAcyclic_of_toSimpleGraphInclusive_isAcyclic htree.isAcyclic hori
    let _ : Fintype V := Fintype.ofFinite V; classical
    have harc := (Digraph.isOrientationOf_iff.mpr ⟨hori, rfl⟩).arcCount_eq_card_edgeFinset
    have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
    have hedge : Nat.card T.toSimpleGraphInclusive.edgeSet =
        #T.toSimpleGraphInclusive.edgeFinset := by
      rw [Nat.card_coe_set_eq, ← T.toSimpleGraphInclusive.coe_edgeFinset, Set.ncard_coe_finset]
    have harc_card : T.arcCount + 1 = Fintype.card V := by
      rw [harc, ← hedge, ← Nat.card_eq_fintype_card]; exact hcard
    have hsum : ∑ v ∈ Finset.univ.erase r, T.inDegree v = (Finset.univ.erase r).card := by
      have htot := T.sum_inDegree_eq_arcCount
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
        T.isSource_iff_inDegree_eq_zero.mp hr, zero_add] at htot
      have hce : (Finset.univ.erase r).card = Fintype.card V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
      omega
    have hge : ∀ v ∈ Finset.univ.erase r, 1 ≤ T.inDegree v := by
      intro v hv; rw [Finset.mem_erase] at hv; rw [Nat.succ_le_iff, T.inDegree_pos_iff]
      by_contra hnone; push Not at hnone; exact hv.1 (huniq v hnone)
    have hle : ∀ v : V, T.inDegree v ≤ 1 := by
      have hconst := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ.erase r)
        (f := fun _ ↦ 1) (g := T.inDegree) hge).mp (by simpa using hsum.symm)
      intro v; by_cases hvr : v = r
      · subst hvr; rw [T.isSource_iff_inDegree_eq_zero.mp hr]; exact zero_le_one
      · exact (hconst v (Finset.mem_erase.mpr ⟨hvr, Finset.mem_univ v⟩)).symm.le
    exact Digraph.isOutForest_iff_isAcyclic_and_inDegree_le_one.mpr ⟨hAcyc, hle⟩

/-! #### Isomorphisms and Equivalence Transport -/

section Isomorphisms
variable {W U : Type*}

/-- Reflexive DRT isomorphism. -/
def DRT.Iso.refl (T : DRT V) : T.Iso T := RelIso.refl T.digraph.Adj

/-- Symmetry of DRT isomorphisms. -/
def DRT.Iso.symm {T : DRT V} {T' : DRT W} (φ : T.Iso T') : T'.Iso T := RelIso.symm φ

/-- Transitivity of DRT isomorphisms. -/
def DRT.Iso.trans {T : DRT V} {T' : DRT W} {T'' : DRT U} (φ : T.Iso T') (ψ : T'.Iso T'') :
    T.Iso T'' := RelIso.trans φ ψ

/-- Left inverse cancellation for DRT isomorphisms. -/
@[simp] theorem DRT.Iso.symm_apply_apply {T : DRT V} {T' : DRT W} (φ : T.Iso T') (v : V) :
    φ.symm (φ v) = v := RelIso.symm_apply_apply φ v

/-- Right inverse cancellation for DRT isomorphisms. -/
@[simp] theorem DRT.Iso.apply_symm_apply {T : DRT V} {T' : DRT W} (φ : T.Iso T') (w : W) :
    φ (φ.symm w) = w := RelIso.apply_symm_apply φ w

/-- DRT isomorphisms preserve and reflect directed reachability. -/
theorem DRT.Iso.reflTransGen_iff {T : DRT V} {T' : DRT W} (φ : T.Iso T') {u v : V} :
    ReflTransGen T'.digraph.Adj (φ u) (φ v) ↔ ReflTransGen T.digraph.Adj u v := by
  constructor
  · intro h
    have hmap : ∀ {x y : W}, ReflTransGen T'.digraph.Adj x y →
        ReflTransGen T.digraph.Adj (φ.symm x) (φ.symm y) := by
      intro x y hxy; induction hxy with
      | refl => exact .refl
      | tail _ hadj ih => exact ih.tail (φ.symm.map_rel_iff.mpr hadj)
    simpa only [DRT.Iso.symm_apply_apply] using hmap h
  · intro h; induction h with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail (φ.map_rel_iff.mpr hadj)

/-- Transport a DRT along a bijection `e : V ≃ W`. -/
def DRT.mapEquiv (T : DRT V) (e : V ≃ W) : DRT W where
  digraph := T.digraph.mapEquiv e
  isDRT := by
    let φ := T.digraph.isoMapEquiv e; rw [isDRT_iff]
    refine ⟨φ.isOutForest_iff.mp T.isOutForest, e T.root,
      φ.isSource_iff.mpr T.isSource_root, fun w hw ↦ ?_⟩
    obtain ⟨u, rfl⟩ := e.surjective w
    exact congrArg e (T.eq_root_of_isSource (φ.isSource_iff.mp hw))

/-- Definitional unfolding of `(T.mapEquiv e).digraph`. -/
theorem DRT.mapEquiv_digraph (T : DRT V) (e : V ≃ W) :
    (T.mapEquiv e).digraph = T.digraph.mapEquiv e := by rfl

/-- Canonical isomorphism from `T` to `T.mapEquiv e`. -/
def DRT.isoMapEquiv (T : DRT V) (e : V ≃ W) : T.Iso (T.mapEquiv e) :=
  T.digraph.isoMapEquiv e

/-- Evaluation of `DRT.isoMapEquiv` on a vertex. -/
@[simp] theorem DRT.isoMapEquiv_apply (T : DRT V) (e : V ≃ W) (v : V) :
    T.isoMapEquiv e v = e v := by rfl

/-- Isomorphisms map root-to-`v` path vertex lists onto root-to-`φ v` path vertex lists. -/
theorem DRT.Iso.pathVertexList_map [Finite V] [Finite W] {T : DRT V} {T' : DRT W}
    (φ : T.Iso T') (v : V) : (T.pathVertexList v).map φ = T'.pathVertexList (φ v) := by
  let _ : Quiver V := ⟨T.digraph.AdjHom⟩; let _ : Quiver W := ⟨T'.digraph.AdjHom⟩
  let q : TauCeti.ArrowWalk T'.digraph.AdjHom (φ T.root) (φ v) :=
    Digraph.Hom.mapArrowWalk φ.toRelEmbedding.toRelHom (T.pathWalk v)
  have hcast : ∀ {a : W} (ha : a = T'.root) (r : TauCeti.ArrowWalk T'.digraph.AdjHom a (φ v)),
      (ha ▸ r).vertices = r.vertices := by rintro _ rfl _; rfl
  have heq := T'.isOutForest.eq_of_arrowWalk (φ.map_root ▸ q) (T'.pathWalk (φ v))
  rw [DRT.pathVertexList_def, DRT.pathVertexList_def, ← heq, hcast φ.map_root q]
  exact (Digraph.Hom.vertices_mapArrowWalk φ.toRelEmbedding.toRelHom (T.pathWalk v)).symm

/-- DRT isomorphisms preserve path lengths. -/
theorem DRT.Iso.pathLength_eq [Finite V] [Finite W] {T : DRT V} {T' : DRT W}
    (φ : T.Iso T') (v : V) : T'.pathLength (φ v) = T.pathLength v := by
  rw [DRT.pathLength_def, DRT.pathLength_def, ← φ.pathVertexList_map v, List.length_map]

/-- DRT isomorphisms map path vertex sets onto path vertex sets. -/
theorem DRT.Iso.pathVertexFinset_coe_image [Finite V] [Finite W] {T : DRT V} {T' : DRT W}
    (φ : T.Iso T') (v : V) :
    φ '' (T.pathVertexFinset v : Set V) = (T'.pathVertexFinset (φ v) : Set W) := by
  ext w; simp only [Set.mem_image, Finset.mem_coe, DRT.mem_pathVertexFinset_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩; rw [← φ.pathVertexList_map v]; exact List.mem_map_of_mem hu
  · intro hw; rw [← φ.pathVertexList_map v, List.mem_map] at hw; exact hw

/-- DRT isomorphisms map path vertex finsets onto path vertex finsets. -/
theorem DRT.Iso.pathVertexFinset_image [Finite V] [Finite W] [DecidableEq W]
    {T : DRT V} {T' : DRT W} (φ : T.Iso T') (v : V) :
    (T.pathVertexFinset v).image φ = T'.pathVertexFinset (φ v) := by
  rw [← Finset.coe_inj, Finset.coe_image]; exact φ.pathVertexFinset_coe_image v

/-- DRT isomorphisms preserve leaf counts. -/
theorem DRT.Iso.leafCount_eq {T : DRT V} {T' : DRT W} (φ : T.Iso T') :
    T'.digraph.leafCount = T.digraph.leafCount := Digraph.Iso.leafCount_eq φ

/-- DRT isomorphisms preserve depth multisets. -/
theorem DRT.Iso.depthMultiset_eq [Finite V] [Finite W] {T : DRT V} {T' : DRT W}
    (φ : T.Iso T') : T'.depthMultiset = T.depthMultiset := by
  classical
  have hmap : T.leafFinset.map φ.leafEquiv.toEmbedding = T'.leafFinset := by ext l'; simp
  rw [DRT.depthMultiset_def, DRT.depthMultiset_def, ← hmap, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun l _ ↦ ?_
  dsimp only [Function.comp_apply, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding]
  rw [DRT.Iso.leafEquiv_apply_coe]; exact φ.pathLength_eq l.1

/-- DRT isomorphisms preserve DRT sizes `(I, J, K)`. -/
theorem DRT.Iso.hasSize_iff [Fintype V] [Fintype W] {T : DRT V} {T' : DRT W}
    (φ : T.Iso T') {I : ℕ} {J : Multiset ℕ} {K : ℕ} :
    T'.HasSize I J K ↔ T.HasSize I J K := by
  rw [DRT.hasSize_iff, DRT.hasSize_iff, φ.leafCount_eq, φ.depthMultiset_eq,
    Fintype.card_congr φ.toEquiv]

end Isomorphisms

/-! #### Concrete Witnesses on `Fin 8` and `Fin 4` -/

/-- Acyclic diamond digraph on `Fin 8` with arcs `0 → 1, 0 → 2, 1 → 3, 1 → 4, 2 → 5, 2 → 6,
3 → 7, 4 → 7`, failing the unique-parent condition at vertex `7`. -/
def nonDRTDiamondDigraph : Digraph (Fin 8) :=
  Digraph.ofArcSet {(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6), (3, 7), (4, 7)}

/-- Definitional unfolding of `nonDRTDiamondDigraph`. -/
theorem nonDRTDiamondDigraph_def : nonDRTDiamondDigraph =
    Digraph.ofArcSet {(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6), (3, 7), (4, 7)} := by rfl

/-- Adjacency characterization for `nonDRTDiamondDigraph`. -/
@[simp] theorem nonDRTDiamondDigraph_adj (u v : Fin 8) :
    nonDRTDiamondDigraph.Adj u v ↔
      (u, v) ∈ ({(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6), (3, 7), (4, 7)} :
        Set (Fin 8 × Fin 8)) := by
  rw [nonDRTDiamondDigraph_def, Digraph.ofArcSet_adj]

/-- `nonDRTDiamondDigraph` is acyclic. -/
theorem nonDRTDiamondDigraph_isAcyclic : nonDRTDiamondDigraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_exists_equiv_fin]
  refine ⟨(Equiv.refl (Fin 8)).trans (finCongr (by decide)), fun u v huv ↦ ?_⟩
  rw [nonDRTDiamondDigraph_adj] at huv
  rcases huv with h | h | h | h | h | h | h | h <;>
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h <;> decide

/-- `nonDRTDiamondDigraph` has `0` as its unique source vertex. -/
theorem nonDRTDiamondDigraph_existsUnique_source :
    ∃! r : Fin 8, nonDRTDiamondDigraph.IsSource r := by
  refine ⟨0, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · rw [nonDRTDiamondDigraph_adj] at hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hu
    rcases hu with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
      exact absurd h (by decide)
  · rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact (hv 0 (by simp)).elim
    · exact (hv 0 (by simp)).elim
    · exact (hv 1 (by simp)).elim
    · exact (hv 1 (by simp)).elim
    · exact (hv 2 (by simp)).elim
    · exact (hv 2 (by simp)).elim
    · exact (hv 3 (by simp)).elim

/-- `nonDRTDiamondDigraph` is not a DRT because vertex `7` has two distinct parents `3` and `4`. -/
theorem not_isDRT_nonDRTDiamondDigraph : ¬ IsDRT nonDRTDiamondDigraph := by
  intro h; rw [isDRT_iff] at h
  exact absurd (h.1.eq_of_adj_right (by simp : nonDRTDiamondDigraph.Adj 3 7)
    (by simp : nonDRTDiamondDigraph.Adj 4 7)) (by decide)

/-- The non-realizable collection `{{0, 1, 3}, {0, 1, 2}, {0, 2}}` on `Fin 4`. -/
def nonRealizablePathCollection : Set (Set (Fin 4)) := {{0, 1, 3}, {0, 1, 2}, {0, 2}}

/-- Definitional unfolding of `nonRealizablePathCollection`. -/
theorem nonRealizablePathCollection_def :
    nonRealizablePathCollection = ({{0, 1, 3}, {0, 1, 2}, {0, 2}} : Set (Set (Fin 4))) := by rfl

end PathWalks

/-! ### 2. Membership Function on DRTs -/

section Membership
variable {V : Type*} [Finite V]

/-- Membership count of a vertex `u` in a finite DRT `T`, equal to the number of leaves
reachable from `u` (equivalently, maximal paths containing `u`). -/
noncomputable def membership (T : DRT V) (u : V) : ℕ :=
  (@Finset.filter T.Leaf (fun l ↦ u ∈ T.pathVertexList l.1)
    (fun _ ↦ Classical.propDecidable _) T.leafFinset).card

/-- Definitional unfolding of `membership`. -/
theorem membership_def (T : DRT V) (u : V) :
    membership T u = (@Finset.filter T.Leaf (fun l ↦ u ∈ T.pathVertexList l.1)
      (fun _ ↦ Classical.propDecidable _) T.leafFinset).card := by rfl

/-- Decidable `Finset.filter` formula for `membership` when `[DecidableEq V]` is available. -/
theorem membership_eq_card_filter [DecidableEq V] (T : DRT V) (u : V) :
    membership T u = (T.leafFinset.filter fun l ↦ u ∈ T.pathVertexList l.1).card := by
  rw [membership_def]; congr 1; ext l; simp

/-- `membership T u` equals the `Set.ncard` of leaves whose root-to-leaf path passes through `u`.
-/
theorem membership_eq_ncard (T : DRT V) (u : V) :
    membership T u = {l : T.Leaf | u ∈ T.pathVertexList l.1}.ncard := by
  rw [membership_def, ← Set.ncard_coe_finset]; congr 1; ext l; simp

/-- `membership T u` equals the `Set.ncard` of sinks reachable from `u`. -/
theorem membership_eq_ncard_sinks (T : DRT V) (u : V) :
    membership T u = {l : V | T.digraph.IsSink l ∧ ReflTransGen T.digraph.Adj u l}.ncard := by
  rw [membership_eq_ncard]
  refine Set.ncard_congr (fun l _ ↦ l.1)
    (fun l hl ↦ ⟨l.2, (T.mem_pathVertexList_iff_reflTransGen).mp hl⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun l ⟨hl, hul⟩ ↦
      ⟨⟨l, hl⟩, (T.mem_pathVertexList_iff_reflTransGen).mpr hul, rfl⟩

/-- The membership of the root `T.root` equals the total number of leaves `T.digraph.leafCount`. -/
theorem membership_root (T : DRT V) : membership T T.root = T.digraph.leafCount := by
  rw [membership_eq_ncard_sinks, Digraph.leafCount_def]
  congr 1; ext l
  simp only [Set.mem_ofPred_eq, Digraph.mem_leafSet_iff, and_iff_left_iff_imp]
  intro _; exact T.root_reflTransGen l

/-- Every leaf vertex has membership equal to `1`. -/
theorem membership_of_isSink (T : DRT V) {l : V} (hl : T.digraph.IsSink l) :
    membership T l = 1 := by
  rw [membership_eq_ncard]
  have hset : {l' : T.Leaf | l ∈ T.pathVertexList l'.1} = {⟨l, hl⟩} := by
    ext l'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, T.mem_pathVertexList_of_isSink hl,
      Subtype.ext_iff, eq_comm]
  rw [hset, Set.ncard_singleton]

/-- Every vertex in a finite DRT has strictly positive membership. -/
theorem membership_pos (T : DRT V) (u : V) : 0 < membership T u := by
  obtain ⟨l, hl, hul⟩ := T.isOutForest.exists_isSink_reflTransGen u
  rw [membership_eq_ncard]
  exact (Set.ncard_pos (Set.toFinite _)).mpr
    ⟨⟨l, hl⟩, (T.mem_pathVertexList_iff_reflTransGen).mpr hul⟩

/-- For any non-leaf vertex `u`, `membership T u` is the sum of memberships of its children. -/
theorem membership_eq_sum_outNeighbors (T : DRT V) {u : V} (hu : ¬ T.digraph.IsSink u) :
    membership T u =
      ∑ c ∈ (Set.toFinite (T.digraph.outNeighborSet u)).toFinset, membership T c := by
  classical
  let N := (Set.toFinite (T.digraph.outNeighborSet u)).toFinset
  let F : V → Finset T.Leaf := fun x ↦ T.leafFinset.filter fun l ↦ x ∈ T.pathVertexList l.1
  have hcard : ∀ x : V, (F x).card = membership T x := fun x ↦ by
    rw [← Set.ncard_coe_finset, membership_eq_ncard]; congr 1; ext l; simp [F]
  have hdisj : Set.PairwiseDisjoint (N : Set V) F := by
    intro c₁ hc₁ c₂ hc₂ hne; refine Finset.disjoint_left.mpr fun l hl₁ hl₂ ↦ hne ?_
    have h1 := (T.mem_pathVertexList_iff_reflTransGen).mp (Finset.mem_filter.mp hl₁).2
    have h2 := (T.mem_pathVertexList_iff_reflTransGen).mp (Finset.mem_filter.mp hl₂).2
    have hanti := T.isOutForest.isAntichain_outNeighborSet u
    have hc1N := (Set.Finite.mem_toFinset _).mp (Finset.mem_coe.mp hc₁)
    have hc2N := (Set.Finite.mem_toFinset _).mp (Finset.mem_coe.mp hc₂)
    rcases T.isOutForest.comparable_of_reflTransGen_right h1 h2 with h12 | h21
    · exact hanti.eq_of_reflTransGen hc1N hc2N h12
    · exact (hanti.eq_of_reflTransGen hc2N hc1N h21).symm
  have hunion : F u = N.biUnion F := by
    ext l
    simp only [F, Finset.mem_filter, DRT.mem_leafFinset, true_and, Finset.mem_biUnion,
      T.mem_pathVertexList_iff_reflTransGen]
    constructor
    · intro hul
      rcases ReflTransGen.cases_head hul with rfl | ⟨c, huc, hcl⟩
      · exact (hu l.2).elim
      · exact ⟨c, (Set.Finite.mem_toFinset _).mpr huc, hcl⟩
    · rintro ⟨c, hcN, hcl⟩; exact ReflTransGen.head ((Set.Finite.mem_toFinset _).mp hcN) hcl
  rw [← hcard u, hunion, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun c _ ↦ hcard c

/-- Across any arc `(u, v)`, `membership T u = membership T v` iff `u` has exactly one child. -/
theorem membership_eq_iff_outNeighbor_ncard_eq_one (T : DRT V) {u v : V}
    (huv : T.digraph.Adj u v) :
    membership T u = membership T v ↔ (T.digraph.outNeighborSet u).ncard = 1 := by
  classical
  have hu : ¬ T.digraph.IsSink u := fun hs ↦ hs v huv
  let N := (Set.toFinite (T.digraph.outNeighborSet u)).toFinset
  have hvN : v ∈ N := (Set.Finite.mem_toFinset _).mpr huv
  have hsum : membership T u = membership T v + ∑ c ∈ N.erase v, membership T c := by
    rw [membership_eq_sum_outNeighbors T hu, ← Finset.add_sum_erase N (membership T) hvN]
  have hncard : (T.digraph.outNeighborSet u).ncard = N.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext c; simp [N]
  rw [hsum, hncard]; constructor
  · intro heq
    have hrem : N.erase v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro c hc
      have hle := Finset.single_le_sum (f := membership T) (fun _ _ ↦ Nat.zero_le _) hc
      have hpos := membership_pos T c; omega
    have hpair : N = {v} := by rw [← Finset.insert_erase hvN, hrem]; rfl
    rw [hpair, Finset.card_singleton]
  · intro hcard
    have hrem : N.erase v = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hvN, hcard]
    rw [hrem, Finset.sum_empty, add_zero]

/-- Monotonicity of `membership`: if `u ⇝ v`, then `membership T v ≤ membership T u`. -/
theorem membership_antitone_of_reflTransGen (T : DRT V) {u v : V}
    (huv : ReflTransGen T.digraph.Adj u v) : membership T v ≤ membership T u := by
  rw [membership_eq_ncard, membership_eq_ncard]
  refine Set.ncard_le_ncard (fun l hl ↦ ?_) (Set.toFinite _)
  exact (T.mem_pathVertexList_iff_reflTransGen).mpr
    (huv.trans ((T.mem_pathVertexList_iff_reflTransGen).mp hl))

/-- Along `u ⇝ v`, `membership T u = membership T v` iff every vertex strictly before `v` on the
path from `u` to `v` has out-degree `1`. -/
theorem membership_eq_iff_no_branching_between (T : DRT V) {u v : V}
    (huv : ReflTransGen T.digraph.Adj u v) :
    membership T u = membership T v ↔
      ∀ w : V, (ReflTransGen T.digraph.Adj u w ∧ ReflTransGen T.digraph.Adj w v ∧ w ≠ v) →
        (T.digraph.outNeighborSet w).ncard = 1 := by
  induction huv with
  | refl =>
    simp only [true_iff]; intro w ⟨huw, hwu, hne⟩
    exact absurd (T.isOutForest.isAcyclic.eq_of_reflTransGen huw hwu).symm hne
  | @tail x y hux hxy ih =>
    have hle₁ := membership_antitone_of_reflTransGen T hux
    have hle₂ := membership_antitone_of_reflTransGen T (.single hxy)
    have hsplit : membership T u = membership T y ↔
        membership T u = membership T x ∧ membership T x = membership T y := by omega
    rw [hsplit, ih, membership_eq_iff_outNeighbor_ncard_eq_one T hxy]
    constructor
    · rintro ⟨hfor, hxdeg⟩ w ⟨huw, hwy, hne⟩
      rcases (T.isOutForest.reflTransGen_iff_of_adj hxy).mp hwy with rfl | hwx
      · exact absurd rfl hne
      · by_cases hwx_eq : w = x
        · exact hwx_eq ▸ hxdeg
        · exact hfor w ⟨huw, hwx, hwx_eq⟩
    · intro hfor
      refine ⟨fun w ⟨huw, hwx, hne⟩ ↦ hfor w ⟨huw, hwx.tail hxy, ?_⟩,
        hfor x ⟨hux, .single hxy, T.isOutForest.isLoopless.ne_of_adj hxy⟩⟩
      intro heq; rw [heq] at hwx
      exact T.isOutForest.isAcyclic x (TransGen.head' hxy hwx)

/-- Under the two-children condition, `membership` decreases strictly across every arc `(u, v)`. -/
theorem membership_lt_of_adj_of_hasGeTwoChildren (T : DRT V) (h2 : HasGeTwoChildren T.digraph)
    {u v : V} (huv : T.digraph.Adj u v) : membership T v < membership T u := by
  have hle := membership_antitone_of_reflTransGen T (.single huv)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have h1 := (membership_eq_iff_outNeighbor_ncard_eq_one T huv).mp heq.symm
  have hge := (hasGeTwoChildren_iff.mp h2) u fun hs ↦ hs v huv; omega

/-- Under the two-children condition, `membership` decreases strictly along any non-trivial
directed path `TransGen T.digraph.Adj u v`. -/
theorem membership_lt_of_transGen_of_hasGeTwoChildren (T : DRT V)
    (h2 : HasGeTwoChildren T.digraph) {u v : V} (huv : TransGen T.digraph.Adj u v) :
    membership T v < membership T u := by
  induction huv with
  | single h => exact membership_lt_of_adj_of_hasGeTwoChildren T h2 h
  | tail _ hbc ih => exact (membership_lt_of_adj_of_hasGeTwoChildren T h2 hbc).trans ih

end Membership

/-! ### 3. Path-Set Identifiability (Lemma 2.1), Counterexample, and Sharp Repair -/

section PathSetIdentifiability

section GeneralPathSets
variable {V : Type*} [Finite V]

/-- Collection `{set(φ) | φ maximal path in T}` of vertex sets of all maximal paths of `T`. -/
noncomputable def pathVertexSetCollection (T : DRT V) : Set (Set V) :=
  Set.range fun l : T.Leaf ↦ (T.pathVertexFinset l.1 : Set V)

/-- Definitional unfolding of `pathVertexSetCollection`. -/
theorem pathVertexSetCollection_def (T : DRT V) :
    pathVertexSetCollection T = Set.range fun l : T.Leaf ↦ (T.pathVertexFinset l.1 : Set V) := by
  rfl

/-- Membership characterization for `pathVertexSetCollection`. -/
@[simp] theorem mem_pathVertexSetCollection_iff (T : DRT V) {S : Set V} :
    S ∈ pathVertexSetCollection T ↔ ∃ l : T.Leaf, (T.pathVertexFinset l.1 : Set V) = S := by
  rfl

/-- The collection `{{0, 1, 3}, {0, 1, 2}, {0, 2}}` on `Fin 4` cannot arise from any DRT. -/
theorem not_exists_drt_pathVertexSetCollection_eq :
    ¬ ∃ T : DRT (Fin 4), pathVertexSetCollection T = nonRealizablePathCollection := by
  rintro ⟨T, hP⟩
  have h1 : ({0, 1, 3} : Set (Fin 4)) ∈ pathVertexSetCollection T := by
    rw [hP, nonRealizablePathCollection_def]; simp
  have h2 : ({0, 1, 2} : Set (Fin 4)) ∈ pathVertexSetCollection T := by
    rw [hP, nonRealizablePathCollection_def]; simp
  have h3 : ({0, 2} : Set (Fin 4)) ∈ pathVertexSetCollection T := by
    rw [hP, nonRealizablePathCollection_def]; simp
  obtain ⟨l1, hl1⟩ := (mem_pathVertexSetCollection_iff T).mp h1
  obtain ⟨l2, hl2⟩ := (mem_pathVertexSetCollection_iff T).mp h2
  obtain ⟨l3, hl3⟩ := (mem_pathVertexSetCollection_iff T).mp h3
  have hr1 : T.root ∈ ({0, 1, 3} : Set (Fin 4)) := by
    rw [← hl1, Finset.mem_coe, DRT.mem_pathVertexFinset_iff]; exact T.root_mem_pathVertexList _
  have hr3 : T.root ∈ ({0, 2} : Set (Fin 4)) := by
    rw [← hl3, Finset.mem_coe, DRT.mem_pathVertexFinset_iff]; exact T.root_mem_pathVertexList _
  have hroot0 : T.root = 0 := by
    rcases hr3 with h | h; · exact h
    · rw [h] at hr1; exfalso; revert hr1; decide
  have hl3_mem : l3.1 ∈ ({0, 2} : Set (Fin 4)) := by
    rw [← hl3, Finset.mem_coe, DRT.mem_pathVertexFinset_iff]; exact T.self_mem_pathVertexList _
  have hl3_eq : l3.1 = 2 := by
    rcases hl3_mem with h | h
    · exact absurd ((h ▸ l3.2).eq_of_reflTransGen (hroot0 ▸ T.root_reflTransGen 1)) (by decide)
    · exact h
  have h2_mem : (2 : Fin 4) ∈ (T.pathVertexFinset l2.1 : Set (Fin 4)) := by rw [hl2]; simp
  rw [Finset.mem_coe, DRT.mem_pathVertexFinset_iff,
    T.mem_pathVertexList_of_isSink (hl3_eq ▸ l3.2)] at h2_mem
  have h1_mem : (1 : Fin 4) ∈ ({0, 2} : Set (Fin 4)) := by rw [← hl3, hl3_eq, h2_mem, hl2]; simp
  revert h1_mem; decide

private def occ {α : Type*} (P : Set (Set α)) (v : α) : Set (Set α) := {C ∈ P | v ∈ C}

private lemma occ_nonempty (T : DRT V) (v : V) : (occ (pathVertexSetCollection T) v).Nonempty := by
  obtain ⟨l, hl, hvl⟩ := T.isOutForest.exists_isSink_reflTransGen v
  refine ⟨(T.pathVertexFinset l : Set V), ⟨⟨⟨l, hl⟩, rfl⟩, ?_⟩⟩
  rwa [Finset.mem_coe, DRT.mem_pathVertexFinset_iff, T.mem_pathVertexList_iff_reflTransGen]

private lemma occ_subset_of_reflTransGen (T : DRT V) {u v : V}
    (huv : ReflTransGen T.digraph.Adj u v) :
    occ (pathVertexSetCollection T) v ⊆ occ (pathVertexSetCollection T) u := by
  rintro C ⟨⟨l, rfl⟩, hvC⟩; refine ⟨⟨l, rfl⟩, ?_⟩
  rw [Finset.mem_coe, DRT.mem_pathVertexFinset_iff, T.mem_pathVertexList_iff_reflTransGen] at hvC ⊢
  exact huv.trans hvC

private lemma comparable_of_occ_inter_nonempty (T : DRT V) {u v : V}
    (h : (occ (pathVertexSetCollection T) u ∩ occ (pathVertexSetCollection T) v).Nonempty) :
    ReflTransGen T.digraph.Adj u v ∨ ReflTransGen T.digraph.Adj v u := by
  obtain ⟨C, ⟨⟨l, rfl⟩, huC⟩, ⟨_, hvC⟩⟩ := h
  rw [Finset.mem_coe, DRT.mem_pathVertexFinset_iff,
    T.mem_pathVertexList_iff_reflTransGen] at huC hvC
  exact T.isOutForest.comparable_of_reflTransGen_right huC hvC

private lemma reflTransGen_iff_occ_ssubset_of_ne (T : DRT V) {P : Set (Set V)}
    (hP : pathVertexSetCollection T = P) {u v : V} (hne : occ P u ≠ occ P v) :
    ReflTransGen T.digraph.Adj u v ↔ occ P v ⊂ occ P u := by
  subst hP; constructor
  · intro huv; exact ssubset_iff_subset_ne.mpr ⟨occ_subset_of_reflTransGen T huv, hne.symm⟩
  · intro hsub
    obtain ⟨C, hCv⟩ := occ_nonempty T v
    rcases comparable_of_occ_inter_nonempty T ⟨C, hsub.1 hCv, hCv⟩ with huv | hvu
    · exact huv
    · exact absurd (Set.Subset.antisymm (occ_subset_of_reflTransGen T hvu) hsub.1) hne

omit [Finite V] in
private lemma isOutForest_adj_iff_covers {F : Digraph V} (h : F.IsOutForest) {u v : V} :
    F.Adj u v ↔ ReflTransGen F.Adj u v ∧ u ≠ v ∧
      ∀ w : V, ReflTransGen F.Adj u w → ReflTransGen F.Adj w v → w = u ∨ w = v := by
  constructor
  · intro huv; refine ⟨.single huv, h.isLoopless.ne_of_adj huv, fun w huw hwv ↦ ?_⟩
    rcases (h.reflTransGen_iff_of_adj huv).mp hwv with rfl | hwu
    · exact .inr rfl
    · exact .inl (h.isAcyclic.eq_of_reflTransGen hwu huw)
  · rintro ⟨huv, hne, hcov⟩
    rcases ReflTransGen.cases_tail huv with rfl | ⟨w, huw, hwv⟩
    · exact absurd rfl hne
    · rcases hcov w huw (.single hwv) with rfl | rfl
      · exact hwv
      · exact absurd hwv (h.isLoopless.not_adj_self _)

omit [Finite V] in
private noncomputable def linearOrderEquivFin {α : Type*} [Fintype α]
    (r : α → α → Prop) (hrefl : ∀ a, r a a) (htrans : ∀ a b c, r a b → r b c → r a c)
    (hanti : ∀ a b, r a b → r b a → a = b) (htot : ∀ a b, r a b ∨ r b a) :
    {e : α ≃ Fin (Fintype.card α) // ∀ a b : α, e a ≤ e b ↔ r a b} := by
  classical
  let L : LinearOrder α :=
    { le := r, le_refl := hrefl, le_trans := htrans, le_antisymm := hanti,
      le_total := htot, toDecidableLE := Classical.decRel _ }
  let e := (@Fintype.orderIsoFinOfCardEq α L _ (Fintype.card α) rfl).symm
  exact ⟨e.toEquiv, fun a b ↦ e.map_rel_iff⟩

private noncomputable def fiberOrderData (T : DRT V) {P : Set (Set V)}
    (hP : pathVertexSetCollection T = P) (O : Set (Set V)) :
    {e : {v : V // occ P v = O} ≃
      Fin (@Fintype.card {v : V // occ P v = O} (Fintype.ofFinite _)) //
      ∀ a b : {v : V // occ P v = O}, e a ≤ e b ↔ ReflTransGen T.digraph.Adj a.1 b.1} :=
  let _ : Fintype {v : V // occ P v = O} := Fintype.ofFinite _
  linearOrderEquivFin
    (fun a b : {v : V // occ P v = O} ↦ ReflTransGen T.digraph.Adj a.1 b.1)
    (fun _ ↦ .refl) (fun _ _ _ h1 h2 ↦ h1.trans h2)
    (fun _ _ h1 h2 ↦ Subtype.ext (T.isOutForest.isAcyclic.eq_of_reflTransGen h1 h2))
    fun a b ↦ by
      have ha : (occ P a.1).Nonempty := hP ▸ occ_nonempty T a.1
      rw [a.2] at ha
      have hne : (occ (pathVertexSetCollection T) a.1 ∩
          occ (pathVertexSetCollection T) b.1).Nonempty := by
        rw [hP, a.2, b.2, Set.inter_self]; exact ha
      exact comparable_of_occ_inter_nonempty T hne

private noncomputable def fiberEquiv (T₁ T₂ : DRT V)
    (hP : pathVertexSetCollection T₁ = pathVertexSetCollection T₂) (O : Set (Set V)) :
    {v : V // occ (pathVertexSetCollection T₁) v = O} ≃
      {v : V // occ (pathVertexSetCollection T₁) v = O} :=
  (fiberOrderData T₁ rfl O).1.trans (fiberOrderData T₂ hP.symm O).1.symm

private lemma fiberEquiv_reflTransGen_iff (T₁ T₂ : DRT V)
    (hP : pathVertexSetCollection T₁ = pathVertexSetCollection T₂) (O : Set (Set V))
    (a b : {v : V // occ (pathVertexSetCollection T₁) v = O}) :
    ReflTransGen T₂.digraph.Adj (fiberEquiv T₁ T₂ hP O a).1 (fiberEquiv T₁ T₂ hP O b).1 ↔
      ReflTransGen T₁.digraph.Adj a.1 b.1 := by
  let d₁ := fiberOrderData T₁ rfl O; let d₂ := fiberOrderData T₂ hP.symm O
  change ReflTransGen T₂.digraph.Adj (d₂.1.symm (d₁.1 a)).1 (d₂.1.symm (d₁.1 b)).1 ↔
    ReflTransGen T₁.digraph.Adj a.1 b.1
  rw [← d₂.2, Equiv.apply_symm_apply, Equiv.apply_symm_apply, d₁.2]

private lemma fiberEquiv_cast {T₁ T₂ : DRT V}
    {hP : pathVertexSetCollection T₁ = pathVertexSetCollection T₂}
    {O₁ O₂ : Set (Set V)} (h : O₁ = O₂) (x : V) (hx : occ (pathVertexSetCollection T₁) x = O₁) :
    (fiberEquiv T₁ T₂ hP O₁ ⟨x, hx⟩).1 = (fiberEquiv T₁ T₂ hP O₂ ⟨x, hx.trans h⟩).1 := by
  subst h; rfl

private lemma fiberEquiv_symm_cast {T₁ T₂ : DRT V}
    {hP : pathVertexSetCollection T₁ = pathVertexSetCollection T₂}
    {O₁ O₂ : Set (Set V)} (h : O₁ = O₂) (x : V) (hx : occ (pathVertexSetCollection T₁) x = O₁) :
    ((fiberEquiv T₁ T₂ hP O₁).symm ⟨x, hx⟩).1 =
      ((fiberEquiv T₁ T₂ hP O₂).symm ⟨x, hx.trans h⟩).1 := by
  subst h; rfl

private lemma occ_ncard_eq_membership (T : DRT V) (u : V) :
    (occ (pathVertexSetCollection T) u).ncard = membership T u := by
  rw [membership_eq_ncard]; symm
  refine Set.ncard_congr (fun l _ ↦ (T.pathVertexFinset l.1 : Set V))
    (fun l hl ↦ ⟨⟨l, rfl⟩, by simpa⟩) (fun l₁ l₂ _ _ h ↦ T.pathVertexFinset_inj_leaf h) ?_
  rintro C ⟨⟨l, rfl⟩, huC⟩; exact ⟨l, by simpa using huC, rfl⟩

/-- Forward implication of path-set identifiability: if two DRTs on a finite vertex set `V`
have identical path vertex-set collections, then they are isomorphic. -/
theorem drt_iso_of_pathVertexSetCollection_eq {T₁ T₂ : DRT V}
    (hP : pathVertexSetCollection T₁ = pathVertexSetCollection T₂) :
    Nonempty (T₁.Iso T₂) := by
  let P := pathVertexSetCollection T₁
  let f : V → V := fun v ↦ (fiberEquiv T₁ T₂ hP (occ P v) ⟨v, rfl⟩).1
  let g : V → V := fun w ↦ ((fiberEquiv T₁ T₂ hP (occ P w)).symm ⟨w, rfl⟩).1
  have hf_occ : ∀ v : V, occ P (f v) = occ P v :=
    fun v ↦ (fiberEquiv T₁ T₂ hP (occ P v) ⟨v, rfl⟩).2
  have hg_occ : ∀ w : V, occ P (g w) = occ P w :=
    fun w ↦ ((fiberEquiv T₁ T₂ hP (occ P w)).symm ⟨w, rfl⟩).2
  have hleft : LeftInverse g f := fun v ↦ by
    have h1 := fiberEquiv_symm_cast (hP := hP) (hf_occ v) (f v) rfl
    have h2 : (⟨f v, (rfl : occ P (f v) = occ P (f v)).trans (hf_occ v)⟩ :
        {x : V // occ P x = occ P v}) = fiberEquiv T₁ T₂ hP (occ P v) ⟨v, rfl⟩ := Subtype.ext rfl
    change g (f v) = v; dsimp only [g]; rw [h1, h2, Equiv.symm_apply_apply]
  have hright : RightInverse g f := fun w ↦ by
    have h1 := fiberEquiv_cast (hP := hP) (hg_occ w) (g w) rfl
    have h2 : (⟨g w, (rfl : occ P (g w) = occ P (g w)).trans (hg_occ w)⟩ :
        {x : V // occ P x = occ P w}) = (fiberEquiv T₁ T₂ hP (occ P w)).symm ⟨w, rfl⟩ :=
      Subtype.ext rfl
    change f (g w) = w; dsimp only [f]; rw [h1, h2, Equiv.apply_symm_apply]
  let σ : Equiv.Perm V := ⟨f, g, hleft, hright⟩
  have hreach : ∀ u v : V,
      ReflTransGen T₂.digraph.Adj (σ u) (σ v) ↔ ReflTransGen T₁.digraph.Adj u v := by
    intro u v; by_cases heq : occ P u = occ P v
    · have hfu : σ u = (fiberEquiv T₁ T₂ hP (occ P u) ⟨u, rfl⟩).1 := rfl
      have hfv : σ v = (fiberEquiv T₁ T₂ hP (occ P u) ⟨v, heq.symm⟩).1 :=
        fiberEquiv_cast (hP := hP) heq.symm v rfl
      rw [hfu, hfv]; exact fiberEquiv_reflTransGen_iff T₁ T₂ hP (occ P u) ⟨u, rfl⟩ ⟨v, heq.symm⟩
    · have hne' : occ P (σ u) ≠ occ P (σ v) := by
        simpa only [σ, Equiv.coe_fn_mk, hf_occ] using heq
      rw [reflTransGen_iff_occ_ssubset_of_ne T₂ hP.symm hne',
        reflTransGen_iff_occ_ssubset_of_ne T₁ rfl heq]
      change occ P (f v) ⊂ occ P (f u) ↔ occ P v ⊂ occ P u; rw [hf_occ u, hf_occ v]
  refine ⟨⟨σ, fun {u v} ↦ ?_⟩⟩
  rw [isOutForest_adj_iff_covers T₁.isOutForest, isOutForest_adj_iff_covers T₂.isOutForest,
    hreach u v, σ.injective.ne_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hcov w huw hwv ↦ ?_,
    fun hcov w' huw' hw'v ↦ ?_⟩
  · rcases hcov (σ w) ((hreach u w).mpr huw) ((hreach w v).mpr hwv) with hwu | hwv'
    · exact .inl (σ.injective hwu)
    · exact .inr (σ.injective hwv')
  · obtain ⟨w, rfl⟩ := σ.surjective w'
    rcases hcov w ((hreach u w).mp huw') ((hreach w v).mp hw'v) with rfl | rfl <;> simp

/-- Uniqueness under the two-children condition: if two DRTs on `V` have identical path
vertex-set collections and at least one satisfies `HasGeTwoChildren`, then `T₁ = T₂`. -/
theorem drt_eq_of_pathVertexSetCollection_eq_of_hasGeTwoChildren {T₁ T₂ : DRT V}
    (hP : pathVertexSetCollection T₁ = pathVertexSetCollection T₂)
    (hchild : HasGeTwoChildren T₁.digraph ∨ HasGeTwoChildren T₂.digraph) : T₁ = T₂ := by
  suffices hmain : ∀ {A B : DRT V}, pathVertexSetCollection A = pathVertexSetCollection B →
      HasGeTwoChildren A.digraph → A = B by
    rcases hchild with h1 | h2
    · exact hmain hP h1
    · exact (hmain hP.symm h2).symm
  intro A B hAB h2; let P := pathVertexSetCollection A
  have hocc_inj : ∀ u v : V, occ P u = occ P v → u = v := by
    intro u v heq
    obtain ⟨C, hCu⟩ := occ_nonempty A u
    have hmem : membership A u = membership A v := by
      rw [← occ_ncard_eq_membership A u, ← occ_ncard_eq_membership A v]
      exact congrArg Set.ncard heq
    rcases comparable_of_occ_inter_nonempty A ⟨C, hCu, heq ▸ hCu⟩ with huv | hvu
    · by_contra hne
      have hlt := membership_lt_of_transGen_of_hasGeTwoChildren A h2
        ((reflTransGen_iff_eq_or_transGen.mp huv).resolve_left (Ne.symm hne)); omega
    · by_contra hne
      have hlt := membership_lt_of_transGen_of_hasGeTwoChildren A h2
        ((reflTransGen_iff_eq_or_transGen.mp hvu).resolve_left hne); omega
  have hreach : ∀ u v : V, ReflTransGen A.digraph.Adj u v ↔ ReflTransGen B.digraph.Adj u v := by
    intro u v; by_cases huv : u = v
    · subst huv; simp [ReflTransGen.refl]
    · have hne : occ P u ≠ occ P v := fun h ↦ huv (hocc_inj u v h)
      rw [reflTransGen_iff_occ_ssubset_of_ne A rfl hne,
        reflTransGen_iff_occ_ssubset_of_ne B hAB.symm hne]
  ext u v
  rw [isOutForest_adj_iff_covers A.isOutForest, isOutForest_adj_iff_covers B.isOutForest]
  simp only [hreach]

private lemma pathVertexSetCollection_image_of_iso {T₁ T₂ : DRT V} (φ : T₁.Iso T₂) :
    pathVertexSetCollection T₂ = (fun S ↦ φ '' S) '' pathVertexSetCollection T₁ := by
  ext S; simp only [mem_pathVertexSetCollection_iff, Set.mem_image]; constructor
  · rintro ⟨l', rfl⟩; obtain ⟨l, rfl⟩ := φ.leafEquiv.surjective l'
    rw [DRT.Iso.leafEquiv_apply_coe]
    exact ⟨(T₁.pathVertexFinset l.1 : Set V), ⟨l, rfl⟩, φ.pathVertexFinset_coe_image l.1⟩
  · rintro ⟨S₀, ⟨l, rfl⟩, rfl⟩; refine ⟨φ.leafEquiv l, ?_⟩
    rw [DRT.Iso.leafEquiv_apply_coe]; exact (φ.pathVertexFinset_coe_image l.1).symm

/-- Sharp permutation repair of path-set identifiability: two DRTs on `V` are isomorphic if and
only if their path vertex-set collections differ by a vertex permutation `σ : Equiv.Perm V`. -/
theorem drt_iso_iff_exists_perm_pathVertexSetCollection (T₁ T₂ : DRT V) :
    Nonempty (T₁.Iso T₂) ↔
      ∃ σ : Equiv.Perm V,
        pathVertexSetCollection T₂ = (fun S ↦ σ '' S) '' pathVertexSetCollection T₁ := by
  constructor
  · rintro ⟨φ⟩; exact ⟨φ.toEquiv, pathVertexSetCollection_image_of_iso φ⟩
  · rintro ⟨σ, hσ⟩
    let φ₁ := T₁.isoMapEquiv σ
    obtain ⟨φ₂⟩ := drt_iso_of_pathVertexSetCollection_eq
      ((pathVertexSetCollection_image_of_iso φ₁).trans hσ.symm)
    exact ⟨φ₁.trans φ₂⟩

end GeneralPathSets

/-! #### Counterexample on `Fin 3` -/

/-- Out-star DRT on `Fin 3` rooted at `0` with arcs `0 → 1` and `0 → 2`. -/
def outStarZeroDRT : DRT (Fin 3) where
  digraph := Digraph.outStarFinThree
  isDRT := by
    rw [isDRT_iff]
    refine ⟨Digraph.isOutForest_outStarFinThree, 0, fun u hu ↦ by simp at hu, fun v hv ↦ ?_⟩
    fin_cases v <;> first | rfl | exact (hv 0 (by simp)).elim

/-- Definitional unfolding of `outStarZeroDRT.digraph`. -/
theorem outStarZeroDRT_digraph : outStarZeroDRT.digraph = Digraph.outStarFinThree := by rfl

/-- Out-star DRT on `Fin 3` rooted at `1` with arcs `1 → 0` and `1 → 2`. -/
def outStarOneDRT : DRT (Fin 3) := outStarZeroDRT.mapEquiv (Equiv.swap 0 1)

/-- Definitional unfolding of `outStarOneDRT`. -/
theorem outStarOneDRT_def : outStarOneDRT = outStarZeroDRT.mapEquiv (Equiv.swap 0 1) := by rfl

private lemma outStarOneDRT_adj (u v : Fin 3) :
    outStarOneDRT.digraph.Adj u v ↔ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) := by
  rw [outStarOneDRT_def, DRT.mapEquiv_digraph, Digraph.mapEquiv_adj, outStarZeroDRT_digraph,
    Digraph.outStarFinThree_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- Counterexample on `Fin 3`: `outStarZeroDRT` and `outStarOneDRT` are isomorphic DRTs with
distinct path vertex-set collections. -/
theorem exists_drt_iso_pathVertexSetCollection_ne :
    ∃ T₁ T₂ : DRT (Fin 3), Nonempty (T₁.Iso T₂) ∧
      pathVertexSetCollection T₁ ≠ pathVertexSetCollection T₂ := by
  refine ⟨outStarZeroDRT, outStarOneDRT, ⟨outStarZeroDRT.isoMapEquiv (Equiv.swap 0 1)⟩, ?_⟩
  intro heq
  have h2_sink : outStarOneDRT.digraph.IsSink (2 : Fin 3) := fun w hw ↦ by
    rw [outStarOneDRT_adj] at hw; rcases hw with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)
  have h0_sink : outStarOneDRT.digraph.IsSink (0 : Fin 3) := fun w hw ↦ by
    rw [outStarOneDRT_adj] at hw; rcases hw with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)
  have hmem₂ : (outStarOneDRT.pathVertexFinset (2 : Fin 3) : Set (Fin 3)) ∈
      pathVertexSetCollection outStarOneDRT := ⟨⟨2, h2_sink⟩, rfl⟩
  have h0_notin : (0 : Fin 3) ∉ (outStarOneDRT.pathVertexFinset (2 : Fin 3) : Set (Fin 3)) := by
    rw [Finset.mem_coe, DRT.mem_pathVertexFinset_iff,
      outStarOneDRT.mem_pathVertexList_iff_reflTransGen]
    intro h02; exact absurd (h0_sink.eq_of_reflTransGen h02) (by decide)
  rw [← heq] at hmem₂
  obtain ⟨l, hl⟩ := (mem_pathVertexSetCollection_iff outStarZeroDRT).mp hmem₂
  have h0_in_T1 : (0 : Fin 3) ∈ (outStarZeroDRT.pathVertexFinset l.1 : Set (Fin 3)) := by
    rw [Finset.mem_coe, DRT.mem_pathVertexFinset_iff]
    have hroot0 : outStarZeroDRT.root = 0 := by
      apply Eq.symm; apply outStarZeroDRT.eq_root_of_isSource
      intro u hu; rw [outStarZeroDRT_digraph, Digraph.outStarFinThree_adj] at hu
      rcases hu with ⟨-, h⟩ | ⟨-, h⟩ <;> exact absurd h (by decide)
    exact hroot0 ▸ outStarZeroDRT.root_mem_pathVertexList l.1
  rw [hl] at h0_in_T1; exact h0_notin h0_in_T1

end PathSetIdentifiability

end Papers.arxiv_2408_14327
