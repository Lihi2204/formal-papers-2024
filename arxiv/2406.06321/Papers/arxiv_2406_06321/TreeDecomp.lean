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

public import Papers.arxiv_2406_06321.TreeBasics
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tree Binarization, Balanced Cuts, and Cluster Decompositions (`main.tex`, Section 3.1)

This module formalizes Stages 1–4 of the Tree Product decomposition (`main.tex`, lines 872–971)
of Alon and Schieber (`arXiv:2406.06321`).

## Main definitions & results

* `Papers.arxiv_2406_06321.BinVert`, `binTree`, `isTree_binTree`, `isBinary_binTree`,
  `card_binVert_le`, `binTree_anc_and_prod`, `ancScheme_of_binScheme`: Stage 1 tree binarization
  with `≤ 2|V| - 1` vertices preserving path products in `WithOne S` and lifting binary-tree
  schemes back to pure semigroup schemes via `elimWithOne` (`main.tex`, lines 872–886).
* `Papers.arxiv_2406_06321.exists_binary_balanced_subtree`, `exists_binary_third_cut`, and
  `binaryTree_four_no_strict_third_cut`: Stage 2 balanced single-edge cut (with the concrete
  4-vertex counterexample to the unrounded `[n/3, 2n/3]` remark at `main.tex`, lines 891–892,
  and the sharp `[⌊n/3⌋, ⌊(2n+1)/3⌋]` repair).
* `Papers.arxiv_2406_06321.TreeClusterDecomp`, `buildClusterDecomp`, and
  `TreeClusterDecomp.treeProd_inter_cluster`: Stage 2–4 connected `s`-cluster partition of any
  rooted binary tree into `m` clusters with `(m - 1) * ((s + 1) / 2) + 1 ≤ |W|`, quotient tree
  `contractedTree`, and exact inter-cluster product factorization (`main.tex`, lines 887–971).
-/

public section

namespace Papers.arxiv_2406_06321

/-! ### Stage 1: Tree Binarization (`main.tex`, lines 872–886) -/

/-- Number of copies of vertex `v` in the binarized tree `B`: `1` if `v` has `≤ 2` children,
and `d - 1` if `v` has `d > 2` children (`main.tex`, lines 875–879). -/
noncomputable def binCopies {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) : ℕ :=
  max 1 ((childrenFin hT r v).card - 1)

/-- Vertex type of the binarized tree `B` (`main.tex`, lines 872–886). -/
abbrev BinVert {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) : Type _ :=
  Σ v : V, Fin (binCopies hT r v)

/-- Canonical embedding of original tree vertices `V` as the `0`-th copy in `BinVert hT r`. -/
noncomputable def binEmbed {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (v : V) : BinVert hT r :=
  ⟨v, ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩⟩

private noncomputable def childrenList {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) : List V :=
  (childrenFin hT r v).toList

private theorem length_childrenList {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) :
    (childrenList hT r v).length = (childrenFin hT r v).card :=
  Finset.length_toList _

private theorem mem_childrenList_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r v c : V} :
    c ∈ childrenList hT r v ↔ hT.IsChild r v c := by
  rw [childrenList, Finset.mem_toList, mem_childrenFin_iff]

private noncomputable def childPos {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) : ℕ :=
  (childrenList hT r (hT.treeParent r v)).idxOf v

/-- Parent map for the binarized tree `B` (`main.tex`, lines 875–879). -/
noncomputable def binPar {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (x : BinVert hT r) : BinVert hT r :=
  if h0 : x.2.1 = 0 then
    if hvr : x.1 = r then binEmbed hT r r
    else
      let p := hT.treeParent r x.1
      let k := min (childPos hT r x.1) (binCopies hT r p - 1)
      ⟨p, ⟨k, by
        have hpos : 1 ≤ binCopies hT r p := le_max_left _ _
        have : k ≤ binCopies hT r p - 1 := min_le_right _ _
        omega⟩⟩
  else
    ⟨x.1, ⟨x.2.1 - 1, by have := x.2.2; omega⟩⟩

/-- The binarized tree `B` (`main.tex`, lines 872–886). -/
noncomputable def binTree {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) : SimpleGraph (BinVert hT r) :=
  parentGraph (binPar hT r)

private noncomputable def binRank {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (x : BinVert hT r) : ℕ :=
  (Fintype.card V + 1) * T.vertexLength r x.1 + x.2.1

private theorem binCopies_le_card {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r v : V) : binCopies hT r v ≤ Fintype.card V := by
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have h2 : (childrenFin hT r v).card ≤ Fintype.card V := Finset.card_le_univ _
  unfold binCopies
  omega

private theorem binPar_root {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) : binPar hT r (binEmbed hT r r) = binEmbed hT r r := by
  simp [binPar, binEmbed]

private theorem binPar_rank_lt {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (x : BinVert hT r) (hx : x ≠ binEmbed hT r r) :
    binRank hT r (binPar hT r x) < binRank hT r x := by
  by_cases h0 : x.2.1 = 0
  · have hvr : x.1 ≠ r := by
      intro h
      apply hx
      rcases x with ⟨v, ⟨k, hk⟩⟩
      dsimp only at h h0
      subst h; subst h0
      rfl
    have hpar : binPar hT r x = ⟨hT.treeParent r x.1,
        ⟨min (childPos hT r x.1) (binCopies hT r (hT.treeParent r x.1) - 1), by
          have hpos : 1 ≤ binCopies hT r (hT.treeParent r x.1) := le_max_left _ _
          have : min (childPos hT r x.1) (binCopies hT r (hT.treeParent r x.1) - 1) ≤
              binCopies hT r (hT.treeParent r x.1) - 1 := min_le_right _ _
          omega⟩⟩ := by
      simp [binPar, h0, hvr]
    rw [hpar]
    unfold binRank
    dsimp only
    have hlen := hT.vertexLength_treeParent_add_one hvr
    have hle : min (childPos hT r x.1) (binCopies hT r (hT.treeParent r x.1) - 1) ≤
        Fintype.card V := by
      have := binCopies_le_card hT r (hT.treeParent r x.1)
      exact le_trans (min_le_right _ _) (by omega)
    have hmul : (Fintype.card V + 1) * T.vertexLength r x.1 =
        (Fintype.card V + 1) * T.vertexLength r (hT.treeParent r x.1) +
          (Fintype.card V + 1) := by
      rw [← hlen]; ring
    omega
  · have hpar : binPar hT r x = ⟨x.1, ⟨x.2.1 - 1, by have := x.2.2; omega⟩⟩ := by
      simp [binPar, h0]
    rw [hpar]
    unfold binRank
    dsimp only
    omega

/-- Stage 1: the binarized graph `binTree hT r` is a tree. -/
theorem isTree_binTree {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) : (binTree hT r).IsTree :=
  isTree_parentGraph (binEmbed hT r r) (binPar hT r) (binRank hT r)
    (binPar_root hT r) (binPar_rank_lt hT r)

private theorem isChild_binTree_iff {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) {u v : BinVert hT r} :
    (isTree_binTree hT r).IsChild (binEmbed hT r r) u v ↔
      v ≠ binEmbed hT r r ∧ binPar hT r v = u :=
  isChild_parentGraph_iff (binEmbed hT r r) (binPar hT r) (binRank hT r)
    (binPar_root hT r) (binPar_rank_lt hT r)

/-- Stage 1 size bound (`main.tex`, lines 880–881): `|V(B)| ≤ 2 * |V(T)| - 1`. -/
theorem card_binVert_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    Fintype.card (BinVert hT r) ≤ 2 * Fintype.card V - 1 := by
  have hcard : Fintype.card (BinVert hT r) = ∑ v : V, binCopies hT r v := by
    simp [BinVert]
  have hle : ∀ v : V, binCopies hT r v ≤ (childrenFin hT r v).card + 1 := by
    intro v; unfold binCopies; omega
  have hsum : ∑ v : V, binCopies hT r v ≤
      ∑ v : V, ((childrenFin hT r v).card + 1) :=
    Finset.sum_le_sum fun v _ ↦ hle v
  rw [Finset.sum_add_distrib, sum_card_childrenFin hT r, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one] at hsum
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  omega

/-- Stage 1 binary degree property (`main.tex`, lines 875–879): every vertex of `binTree hT r` has
at most 2 children. -/
theorem isBinary_binTree {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) : IsBinaryTree (isTree_binTree hT r) (binEmbed hT r r) := by
  classical
  rw [isBinaryTree_iff]
  intro ⟨v, ⟨j, hj⟩⟩
  set d := (childrenFin hT r v).card
  set L := childrenList hT r v
  have hLlen : L.length = d := length_childrenList hT r v
  let S_same : Finset (BinVert hT r) :=
    if h : j + 1 < binCopies hT r v then {⟨v, ⟨j + 1, h⟩⟩} else ∅
  let S_ch0 : Finset (BinVert hT r) :=
    if h : j < L.length then {binEmbed hT r (L.get ⟨j, h⟩)} else ∅
  let S_ch1 : Finset (BinVert hT r) :=
    if h : j + 1 < L.length then {binEmbed hT r (L.get ⟨j + 1, h⟩)} else ∅
  by_cases hjlast : j + 1 < binCopies hT r v
  · have hsub : childrenFin (isTree_binTree hT r) (binEmbed hT r r) ⟨v, ⟨j, hj⟩⟩ ⊆
        S_same ∪ S_ch0 := by
      intro y hy
      rw [mem_childrenFin_iff, isChild_binTree_iff] at hy
      rcases hy with ⟨hyne, hypar⟩
      by_cases hy0 : y.2.1 = 0
      · have hyr : y.1 ≠ r := by
          intro hr
          apply hyne
          rcases y with ⟨yv, ⟨yk, hyk⟩⟩
          dsimp only at hr hy0; subst hr; subst hy0; rfl
        have hypar' := hypar
        simp only [binPar, hy0, ↓reduceDIte, hyr] at hypar'
        have hpar_v : hT.treeParent r y.1 = v := congrArg Sigma.fst hypar'
        have hmemL : y.1 ∈ L := by
          rw [mem_childrenList_iff, ← hT.treeParent_eq_iff hyr]
          exact hpar_v
        have hpos_lt : L.idxOf y.1 < L.length := List.idxOf_lt_length_of_mem hmemL
        have hk_eq : min (childPos hT r y.1) (binCopies hT r v - 1) = j := by
          have h2 : min (childPos hT r y.1) (binCopies hT r (hT.treeParent r y.1) - 1) = j :=
            congrArg (fun x : BinVert hT r ↦ x.2.1) hypar'
          rwa [hpar_v] at h2
        have hpos_eq : L.idxOf y.1 = j := by
          have hcp : childPos hT r y.1 = L.idxOf y.1 := by unfold childPos L; rw [hpar_v]
          rw [hcp] at hk_eq
          omega
        have hjL : j < L.length := hpos_eq ▸ hpos_lt
        have hy_get : L.get ⟨j, hjL⟩ = y.1 := by
          have := List.getElem_idxOf hpos_lt
          simpa [hpos_eq] using this
        apply Finset.mem_union_right
        simp only [S_ch0, hjL, ↓reduceDIte, Finset.mem_singleton]
        rcases y with ⟨yv, ⟨yk, hyk⟩⟩
        dsimp only at hy0 hy_get
        subst hy0
        exact Sigma.ext hy_get.symm (by subst hy_get; rfl)
      · have hypar' := hypar
        simp only [binPar, hy0, ↓reduceDIte] at hypar'
        have hv_eq : y.1 = v := congrArg Sigma.fst hypar'
        have hk_eq : y.2.1 - 1 = j := congrArg (fun x : BinVert hT r ↦ x.2.1) hypar'
        apply Finset.mem_union_left
        simp only [S_same, hjlast, ↓reduceDIte, Finset.mem_singleton]
        rcases y with ⟨yv, ⟨yk, hyk⟩⟩
        dsimp only at hv_eq hk_eq hy0
        subst hv_eq
        have hyk_eq : yk = j + 1 := by omega
        subst hyk_eq
        rfl
    have hc1 : S_same.card ≤ 1 := by simp [S_same, hjlast]
    have hc2 : S_ch0.card ≤ 1 := by dsimp [S_ch0]; split_ifs <;> simp
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  · have hsub : childrenFin (isTree_binTree hT r) (binEmbed hT r r) ⟨v, ⟨j, hj⟩⟩ ⊆
        S_ch0 ∪ S_ch1 := by
      intro y hy
      rw [mem_childrenFin_iff, isChild_binTree_iff] at hy
      rcases hy with ⟨hyne, hypar⟩
      by_cases hy0 : y.2.1 = 0
      · have hyr : y.1 ≠ r := by
          intro hr
          apply hyne
          rcases y with ⟨yv, ⟨yk, hyk⟩⟩
          dsimp only at hr hy0; subst hr; subst hy0; rfl
        have hypar' := hypar
        simp only [binPar, hy0, ↓reduceDIte, hyr] at hypar'
        have hpar_v : hT.treeParent r y.1 = v := congrArg Sigma.fst hypar'
        have hmemL : y.1 ∈ L := by
          rw [mem_childrenList_iff, ← hT.treeParent_eq_iff hyr]
          exact hpar_v
        have hpos_lt : L.idxOf y.1 < L.length := List.idxOf_lt_length_of_mem hmemL
        have hk_eq : min (childPos hT r y.1) (binCopies hT r v - 1) = j := by
          have h2 : min (childPos hT r y.1) (binCopies hT r (hT.treeParent r y.1) - 1) = j :=
            congrArg (fun x : BinVert hT r ↦ x.2.1) hypar'
          rwa [hpar_v] at h2
        have hcp : childPos hT r y.1 = L.idxOf y.1 := by unfold childPos L; rw [hpar_v]
        rw [hcp] at hk_eq
        have hpos_cases : L.idxOf y.1 = j ∨ L.idxOf y.1 = j + 1 := by
          have hcopies : binCopies hT r v = max 1 (d - 1) := rfl
          omega
        rcases hpos_cases with hpos_eq | hpos_eq
        · have hjL : j < L.length := hpos_eq ▸ hpos_lt
          apply Finset.mem_union_left
          simp only [S_ch0, hjL, ↓reduceDIte, Finset.mem_singleton]
          have hy_get : L.get ⟨j, hjL⟩ = y.1 := by
            have := List.getElem_idxOf hpos_lt; simpa [hpos_eq] using this
          rcases y with ⟨yv, ⟨yk, hyk⟩⟩
          dsimp only at hy0 hy_get; subst hy0
          exact Sigma.ext hy_get.symm (by subst hy_get; rfl)
        · have hjL : j + 1 < L.length := hpos_eq ▸ hpos_lt
          apply Finset.mem_union_right
          simp only [S_ch1, hjL, ↓reduceDIte, Finset.mem_singleton]
          have hy_get : L.get ⟨j + 1, hjL⟩ = y.1 := by
            have := List.getElem_idxOf hpos_lt; simpa [hpos_eq] using this
          rcases y with ⟨yv, ⟨yk, hyk⟩⟩
          dsimp only at hy0 hy_get; subst hy0
          exact Sigma.ext hy_get.symm (by subst hy_get; rfl)
      · exfalso
        have hypar' := hypar
        simp only [binPar, hy0, ↓reduceDIte] at hypar'
        have hv_eq : y.1 = v := congrArg Sigma.fst hypar'
        have hk_eq : y.2.1 - 1 = j := congrArg (fun x : BinVert hT r ↦ x.2.1) hypar'
        have hy_lt : y.2.1 < binCopies hT r v := hv_eq ▸ y.2.2
        omega
    have hc1 : S_ch0.card ≤ 1 := by dsimp [S_ch0]; split_ifs <;> simp
    have hc2 : S_ch1.card ≤ 1 := by dsimp [S_ch1]; split_ifs <;> simp
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

/-- Valuation on `BinVert hT r` assigning `WithOne.coe (val v)` to original vertices `(v, 0)`
and the adjoined unit `1` to newly created dummy vertices `(v, i)` (`i ≥ 1`) (`main.tex`,
lines 882–884). -/
@[expose] def binVal {V S : Type*} [Fintype V] {T : SimpleGraph V}
    {hT : T.IsTree} {r : V} (val : V → S) (x : BinVert hT r) : WithOne S :=
  if x.2.1 = 0 then WithOne.coe (val x.1) else 1

private theorem binTree_chain_anc {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) (v : V) (k : Fin (binCopies hT r v)) :
    (isTree_binTree hT r).IsAncestor (binEmbed hT r r) (binEmbed hT r v) ⟨v, k⟩ := by
  rcases k with ⟨m, hm⟩
  induction m with
  | zero => exact (isTree_binTree hT r).isAncestor_refl _ _
  | succ m ih =>
    have hprev := ih (lt_trans (Nat.lt_succ_self m) hm)
    have hchild : (isTree_binTree hT r).IsChild (binEmbed hT r r)
        ⟨v, ⟨m, lt_trans (Nat.lt_succ_self m) hm⟩⟩ ⟨v, ⟨m + 1, hm⟩⟩ := by
      rw [isChild_binTree_iff]
      refine ⟨fun heq ↦ ?_, by simp [binPar]⟩
      have := congrArg (fun x : BinVert hT r ↦ x.2.1) heq
      simp [binEmbed] at this
    exact (isTree_binTree hT r).isAncestor_trans hprev hchild.isAncestor

/-- Stage 1 correctness (`main.tex`, lines 872–885): `binEmbed` preserves ancestor relations and
path products in `WithOne S`. -/
theorem binTree_anc_and_prod {V S : Type*} [Fintype V] [DecidableEq V] [Semigroup S]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) (val : V → S) {u v : V}
    (huv : hT.IsAncestor r u v) :
    (isTree_binTree hT r).IsAncestor (binEmbed hT r r) (binEmbed hT r u) (binEmbed hT r v) ∧
      treeProd (isTree_binTree hT r) (binVal val) (binEmbed hT r u) (binEmbed hT r v) =
        WithOne.coe (treeProd hT val u v) := by
  obtain ⟨m, hm⟩ : ∃ m, T.vertexLength r v = m := ⟨T.vertexLength r v, rfl⟩
  induction m using Nat.strongRecOn generalizing v with
  | ind m ih =>
    by_cases heq : u = v
    · subst heq
      refine ⟨(isTree_binTree hT r).isAncestor_refl _ _, ?_⟩
      rw [treeProd_self, treeProd_self]
      simp [binVal, binEmbed]
    · have hvr : v ≠ r := by
        intro hr
        exact heq ((hT.isAncestor_root_iff).mp (hr ▸ huv))
      set p := hT.treeParent r v
      have hup : hT.IsAncestor r u p :=
        ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hvr).mp huv).resolve_left heq
      have hlt : T.vertexLength r p < m := by
        have := hT.vertexLength_treeParent_add_one hvr
        change T.vertexLength r p + 1 = T.vertexLength r v at this
        omega
      obtain ⟨hanc_p, hprod_p⟩ := ih (T.vertexLength r p) hlt hup rfl
      let k : Fin (binCopies hT r p) :=
        ⟨min (childPos hT r v) (binCopies hT r p - 1), by
          have hpos : 1 ≤ binCopies hT r p := le_max_left _ _
          have : min (childPos hT r v) (binCopies hT r p - 1) ≤ binCopies hT r p - 1 :=
            min_le_right _ _
          omega⟩
      have hanc_k := binTree_chain_anc hT r p k
      have hchild_v : (isTree_binTree hT r).IsChild (binEmbed hT r r) ⟨p, k⟩ (binEmbed hT r v) := by
        rw [isChild_binTree_iff]
        refine ⟨fun h ↦ hvr (congrArg Sigma.fst h), ?_⟩
        simp [binPar, binEmbed, hvr, p, k]
      have hanc_uk : (isTree_binTree hT r).IsAncestor (binEmbed hT r r)
          (binEmbed hT r u) ⟨p, k⟩ :=
        (isTree_binTree hT r).isAncestor_trans hanc_p hanc_k
      refine ⟨(isTree_binTree hT r).isAncestor_trans hanc_uk hchild_v.isAncestor, ?_⟩
      have hprod_chain : ∀ (km : ℕ) (hkm : km < binCopies hT r p),
          treeProd (isTree_binTree hT r) (binVal val) (binEmbed hT r u) ⟨p, ⟨km, hkm⟩⟩ =
            WithOne.coe (treeProd hT val u p) := by
        intro km
        induction km with
        | zero => intro _; exact hprod_p
        | succ km ihk =>
          intro hkm
          have hprev_lt : km < binCopies hT r p := lt_trans (Nat.lt_succ_self km) hkm
          have hch : (isTree_binTree hT r).IsChild (binEmbed hT r r)
              ⟨p, ⟨km, hprev_lt⟩⟩ ⟨p, ⟨km + 1, hkm⟩⟩ := by
            rw [isChild_binTree_iff]
            refine ⟨fun h ↦ by
              have := congrArg (fun x : BinVert hT r ↦ x.2.1) h
              simp [binEmbed] at this, by simp [binPar]⟩
          have hanc_prev : (isTree_binTree hT r).IsAncestor (binEmbed hT r r)
              (binEmbed hT r u) ⟨p, ⟨km, hprev_lt⟩⟩ :=
            (isTree_binTree hT r).isAncestor_trans hanc_p
              (binTree_chain_anc hT r p ⟨km, hprev_lt⟩)
          rw [treeProd_anc_split_child (isTree_binTree hT r) (binVal val) hanc_prev hch
                ((isTree_binTree hT r).isAncestor_refl _ _),
            ihk hprev_lt, treeProd_self]
          simp [binVal]
      have hprod_uk : treeProd (isTree_binTree hT r) (binVal val) (binEmbed hT r u) ⟨p, k⟩ =
          WithOne.coe (treeProd hT val u p) :=
        hprod_chain k.1 k.2
      rw [treeProd_anc_split_child (isTree_binTree hT r) (binVal val) hanc_uk hchild_v
            ((isTree_binTree hT r).isAncestor_refl _ _),
        hprod_uk, treeProd_self,
        treeProd_anc_split_child hT val hup (hT.isChild_treeParent hvr) (hT.isAncestor_refl _ _),
        treeProd_self, WithOne.coe_mul]
      simp [binVal, binEmbed]

/-- Compile a `PrepProgram (BinVert hT r)` into a `MonoidPrepProgram V` (mapping original vertices
`(v, 0)` to `.input v` and dummy vertices `(v, i)` with `i ≥ 1` to `.one`). -/
@[expose] def binProgToMonoid {V : Type*} [Fintype V] {T : SimpleGraph V}
    {hT : T.IsTree} {r : V} (P : PrepProgram (BinVert hT r)) : MonoidPrepProgram V where
  size := P.size
  op t :=
    match P.op t with
    | .input x => if x.2.1 = 0 then .input x.1 else .one
    | .mul a b => .mul a b

/-- `binProgToMonoid P` evaluates identically to `P` under `binVal`. -/
theorem eval_binProgToMonoid {V S : Type*} [Fintype V] [Semigroup S] {T : SimpleGraph V}
    {hT : T.IsTree} {r : V} (P : PrepProgram (BinVert hT r)) (val : V → S) (t : Fin P.size) :
    (binProgToMonoid P).eval val ⟨t.1, t.2⟩ = P.eval (binVal val) t := by
  rcases t with ⟨k, hk⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases h : P.op ⟨k, hk⟩ with
    | input x =>
      by_cases hx : x.2.1 = 0
      · have hop : (binProgToMonoid P).op ⟨k, hk⟩ = .input x.1 := by
          simp [binProgToMonoid, h, hx]
        rw [(binProgToMonoid P).eval_input val (t := ⟨k, hk⟩) hop, P.eval_input (binVal val) h]
        simp [binVal, hx]
      · have hop : (binProgToMonoid P).op ⟨k, hk⟩ = .one := by
          simp [binProgToMonoid, h, hx]
        rw [(binProgToMonoid P).eval_one val (t := ⟨k, hk⟩) hop, P.eval_input (binVal val) h]
        simp [binVal, hx]
    | mul a b =>
      have hop : (binProgToMonoid P).op ⟨k, hk⟩ = .mul a b := by
        simp [binProgToMonoid, h]
      rw [(binProgToMonoid P).eval_mul val (t := ⟨k, hk⟩) hop, P.eval_mul (binVal val) h,
        ih a.1 a.2 (lt_trans a.2 hk), ih b.1 b.2 (lt_trans b.2 hk)]

/-- Lifting any `AncTreeQueryScheme` on the binarized tree `binTree hT r` back to an
`AncTreeQueryScheme` on the original tree `T` with `≤` preprocessing size and `≤` step count
via `MonoidPrepProgram.elimWithOne` (`main.tex`, lines 882–885). -/
noncomputable def ancScheme_of_binScheme {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {hT : T.IsTree} {r : V} {k : ℕ}
    (B : AncTreeQueryScheme (binTree hT r) (isTree_binTree hT r) (binEmbed hT r r) k) :
    { A : AncTreeQueryScheme T hT r k // A.prog.size ≤ B.prog.size } := by
  let M : MonoidPrepProgram V := binProgToMonoid B.prog
  let E := M.elimWithOne
  have hcorr : ∀ (u v : V) (huv : hT.IsAncestor r u v),
      ((B.plan (binEmbed hT r u) (binEmbed hT r v)
          (binTree_anc_and_prod hT r FreeSemigroup.of huv).1).map
        fun t ↦ M.eval FreeSemigroup.of ⟨t.1, t.2⟩).prod =
        WithOne.coe (treeProd hT FreeSemigroup.of u v) := by
    intro u v huv
    let hanc := (binTree_anc_and_prod hT r FreeSemigroup.of huv).1
    have hmap : (B.plan (binEmbed hT r u) (binEmbed hT r v) hanc).map
          (fun t ↦ M.eval FreeSemigroup.of ⟨t.1, t.2⟩) =
        (B.plan (binEmbed hT r u) (binEmbed hT r v) hanc).map
          (B.prog.eval (binVal FreeSemigroup.of)) := by
      apply List.map_congr_left
      intro t _
      exact eval_binProgToMonoid B.prog FreeSemigroup.of t
    rw [hmap, ← listProd_eq_prod (by simp [B.plan_ne_nil]),
      B.correct (binVal FreeSemigroup.of) (binEmbed hT r u) (binEmbed hT r v) hanc]
    exact (binTree_anc_and_prod hT r FreeSemigroup.of huv).2
  have hcorr' : ∀ (u v : V) (huv : hT.IsAncestor r u v),
      (((B.plan (binEmbed hT r u) (binEmbed hT r v)
          (binTree_anc_and_prod hT r FreeSemigroup.of huv).1).map
          (fun t : Fin B.prog.size ↦ (⟨t.1, t.2⟩ : Fin M.size))).map
        (M.eval FreeSemigroup.of)).prod =
        WithOne.coe (treeProd hT FreeSemigroup.of u v) := by
    intro u v huv
    rw [List.map_map]
    exact hcorr u v huv
  refine ⟨{
    prog := E.prog
    plan := fun u v huv ↦
      ((B.plan (binEmbed hT r u) (binEmbed hT r v)
        (binTree_anc_and_prod hT r FreeSemigroup.of huv).1).map
        (fun t : Fin B.prog.size ↦ (⟨t.1, t.2⟩ : Fin M.size))).filterMap E.mapIdx
    plan_ne_nil := fun u v huv ↦
      (filterMap_elimWithOne_correct M _ _ (hcorr' u v huv)).choose
    plan_length_le := fun u v huv ↦ by
      have h1 := (filterMap_elimWithOne_correct M _ _ (hcorr' u v huv)).choose_spec.1
      rw [List.length_map] at h1
      exact h1.trans (B.plan_length_le _ _ _)
    correct_free := fun u v huv ↦
      (filterMap_elimWithOne_correct M _ _ (hcorr' u v huv)).choose_spec.2 }, E.size_le⟩

/-! ### Stage 2: Balanced Binary Cuts, Case-1 Counterexample, and `s`-Cluster Partition -/

/-- Greedy descent separator for rooted binary trees (`main.tex`, lines 887–896):
for any rooted binary tree `(B, r)` and any `1 ≤ s < |W|`, there exists a non-root vertex `c ≠ r`
whose subtree size lies in `[(s + 1) / 2, s]`. -/
theorem exists_binary_balanced_subtree {W : Type*} [Fintype W] {B : SimpleGraph W}
    {hB : B.IsTree} {r : W} (hbin : IsBinaryTree hB r) {s : ℕ}
    (hs1 : 1 ≤ s) (hs2 : s < Fintype.card W) :
    ∃ c : W, c ≠ r ∧ (s + 1) / 2 ≤ subtreeSize hB r c ∧ subtreeSize hB r c ≤ s := by
  classical
  let heavy : Finset W := Finset.univ.filter fun v ↦ s < subtreeSize hB r v
  have hheavy_ne : heavy.Nonempty := ⟨r, by
    simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [subtreeSize_root]; exact hs2⟩
  obtain ⟨x, hx_mem, hx_min⟩ := Finset.exists_min_image heavy (subtreeSize hB r) hheavy_ne
  have hx_gt : s < subtreeSize hB r x := (Finset.mem_filter.mp hx_mem).2
  have hch_le : ∀ c ∈ childrenFin hB r x, subtreeSize hB r c ≤ s := by
    intro c hc
    by_contra hgt
    push Not at hgt
    have hc_mem : c ∈ heavy := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hgt⟩
    have hle := hx_min c hc_mem
    have hlt : subtreeSize hB r c < subtreeSize hB r x := by
      rw [subtreeSize_eq_one_add_sum_children hB r x]
      have hsingle := Finset.single_le_sum (f := subtreeSize hB r) (fun _ _ ↦ Nat.zero_le _) hc
      omega
    omega
  have hsum_ge : s ≤ ∑ c ∈ childrenFin hB r x, subtreeSize hB r c := by
    rw [subtreeSize_eq_one_add_sum_children hB r x] at hx_gt; omega
  have hch_ne : (childrenFin hB r x).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_ge
    omega
  obtain ⟨c, hc_mem, hc_max⟩ :=
    Finset.exists_max_image (childrenFin hB r x) (subtreeSize hB r) hch_ne
  have hcard_le : (childrenFin hB r x).card ≤ 2 := isBinaryTree_iff.mp hbin x
  have hsum_le : ∑ w ∈ childrenFin hB r x, subtreeSize hB r w ≤ 2 * subtreeSize hB r c := by
    calc ∑ w ∈ childrenFin hB r x, subtreeSize hB r w
        ≤ ∑ _w ∈ childrenFin hB r x, subtreeSize hB r c :=
          Finset.sum_le_sum fun w hw ↦ hc_max w hw
      _ = (childrenFin hB r x).card * subtreeSize hB r c := by simp
      _ ≤ 2 * subtreeSize hB r c := Nat.mul_le_mul_right _ hcard_le
  exact ⟨c, ((mem_childrenFin_iff hB).mp hc_mem).ne_root, by omega, hch_le c hc_mem⟩

/-- Sharp balanced single-edge cut for rooted binary trees of size `N ≥ 2` (repairing the
unrounded `[N / 3, 2N / 3]` remark in `main.tex`, lines 891–892): there exists `c ≠ r` whose
subtree and complement both have size in `[N / 3, (2 * N + 1) / 3]` (strictly `< N`). -/
theorem exists_binary_third_cut {W : Type*} [Fintype W] {B : SimpleGraph W}
    {hB : B.IsTree} {r : W} (hbin : IsBinaryTree hB r) (hN : 2 ≤ Fintype.card W) :
    ∃ c : W, c ≠ r ∧
      Fintype.card W / 3 ≤ subtreeSize hB r c ∧
      subtreeSize hB r c ≤ (2 * Fintype.card W + 1) / 3 ∧
      Fintype.card W / 3 ≤ Fintype.card W - subtreeSize hB r c ∧
      Fintype.card W - subtreeSize hB r c ≤ (2 * Fintype.card W + 1) / 3 ∧
      subtreeSize hB r c < Fintype.card W ∧
      Fintype.card W - subtreeSize hB r c < Fintype.card W := by
  set N := Fintype.card W
  let s : ℕ := max 1 (2 * N / 3)
  have hs1 : 1 ≤ s := le_max_left _ _
  have hs2 : s < N := by dsimp only [s]; omega
  obtain ⟨c, hcr, hlo, hhi⟩ := exists_binary_balanced_subtree hbin hs1 hs2
  have hpos : 1 ≤ subtreeSize hB r c := one_le_subtreeSize hB r c
  exact ⟨c, hcr, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Concrete 4-vertex rooted binary tree `0 - 1`, `1 - 2`, `1 - 3` (parent map `0 ↦ 0, 1 ↦ 0,
2 ↦ 1, 3 ↦ 1`) witnessing that the unrounded interval `[N / 3, 2N / 3]` stated in `main.tex`,
lines 891–892 is unattainable by any single-edge cut when `N = 4` (`4 / 3 ≤ k ≤ 8 / 3` fails for
every cut `{1, 3}`). -/
def binaryTreeFourPar : Fin 4 → Fin 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1

private theorem binaryTreeFourPar_dec (w : Fin 4) (hw : w ≠ 0) :
    (binaryTreeFourPar w).1 < w.1 := by
  fin_cases w
  · exact (hw rfl).elim
  · decide
  · decide
  · decide

/-- The 4-vertex counterexample graph is a tree. -/
theorem isTree_binaryTreeFour : (parentGraph binaryTreeFourPar).IsTree :=
  isTree_parentGraph (0 : Fin 4) binaryTreeFourPar (fun x ↦ x.1) rfl binaryTreeFourPar_dec

/-- The 4-vertex counterexample tree is binary (every vertex has `≤ 2` children). -/
theorem isBinary_binaryTreeFour : IsBinaryTree isTree_binaryTreeFour (0 : Fin 4) := by
  classical
  rw [isBinaryTree_iff]
  intro v
  have hsub : childrenFin isTree_binaryTreeFour 0 v ⊆
      Finset.univ.filter fun w : Fin 4 ↦ w ≠ 0 ∧ binaryTreeFourPar w = v := by
    intro w hw
    rw [mem_childrenFin_iff] at hw
    have hw' := (isChild_parentGraph_iff (0 : Fin 4) binaryTreeFourPar (fun x ↦ x.1) rfl
      binaryTreeFourPar_dec).mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw'⟩
  calc (childrenFin isTree_binaryTreeFour 0 v).card
      ≤ (Finset.univ.filter fun w : Fin 4 ↦ w ≠ 0 ∧ binaryTreeFourPar w = v).card :=
        Finset.card_le_card hsub
    _ ≤ 2 := by fin_cases v <;> decide

/-- Case-1 counterexample (`main.tex`, lines 891–892): on the 4-vertex rooted binary tree
`parentGraph binaryTreeFourPar`, NO single-edge cut (`c ≠ 0`) produces a component of size
between `4 / 3` and `8 / 3` (i.e., `4 ≤ 3 * k ∧ 3 * k ≤ 8`). -/
theorem binaryTree_four_no_strict_third_cut :
    ∀ c : Fin 4, c ≠ 0 →
      ¬ (4 ≤ 3 * subtreeSize isTree_binaryTreeFour 0 c ∧
          3 * subtreeSize isTree_binaryTreeFour 0 c ≤ 8) := by
  classical
  have htp : ∀ w : Fin 4, isTree_binaryTreeFour.treeParent 0 w = binaryTreeFourPar w :=
    treeParent_parentGraph (0 : Fin 4) binaryTreeFourPar (fun x ↦ x.1) rfl binaryTreeFourPar_dec
  have hanc_eq : ∀ u v : Fin 4,
      isTree_binaryTreeFour.IsAncestor 0 u v ↔
        u = v ∨ u = 0 ∨ (u = 1 ∧ (v = 2 ∨ v = 3)) := by
    intro u v
    fin_cases v
    · change isTree_binaryTreeFour.IsAncestor 0 u 0 ↔ _
      rw [isTree_binaryTreeFour.isAncestor_root_iff]; fin_cases u <;> simp
    · dsimp only
      rw [isTree_binaryTreeFour.isAncestor_iff_eq_or_isAncestor_treeParent (by decide), htp]
      change u = 1 ∨ isTree_binaryTreeFour.IsAncestor 0 u 0 ↔ _
      rw [isTree_binaryTreeFour.isAncestor_root_iff]
      fin_cases u <;> simp
    · dsimp only
      rw [isTree_binaryTreeFour.isAncestor_iff_eq_or_isAncestor_treeParent (by decide), htp]
      change u = 2 ∨ isTree_binaryTreeFour.IsAncestor 0 u 1 ↔ _
      rw [isTree_binaryTreeFour.isAncestor_iff_eq_or_isAncestor_treeParent (by decide), htp]
      change u = 2 ∨ u = 1 ∨ isTree_binaryTreeFour.IsAncestor 0 u 0 ↔ _
      rw [isTree_binaryTreeFour.isAncestor_root_iff]
      fin_cases u <;> simp
    · dsimp only
      rw [isTree_binaryTreeFour.isAncestor_iff_eq_or_isAncestor_treeParent (by decide), htp]
      change u = 3 ∨ isTree_binaryTreeFour.IsAncestor 0 u 1 ↔ _
      rw [isTree_binaryTreeFour.isAncestor_iff_eq_or_isAncestor_treeParent (by decide), htp]
      change u = 3 ∨ u = 1 ∨ isTree_binaryTreeFour.IsAncestor 0 u 0 ↔ _
      rw [isTree_binaryTreeFour.isAncestor_root_iff]
      fin_cases u <;> simp
  intro c hc
  have hcard : subtreeSize isTree_binaryTreeFour 0 c =
      (Finset.univ.filter fun v : Fin 4 ↦ c = v ∨ c = 0 ∨ (c = 1 ∧ (v = 2 ∨ v = 3))).card := by
    rw [subtreeSize_eq_card]
    congr 1
    ext v
    simp [mem_subtreeFinset_iff, hanc_eq]
  rw [hcard]
  fin_cases c
  · exact (hc rfl).elim
  · decide
  · decide
  · decide

/-! ### Stage 2–4: Connected `s`-Cluster Partition & Contracted Quotient Tree -/

/-- A Stage-2 connected `s`-cluster decomposition of a finite rooted binary tree `(B, r)`
(`main.tex`, lines 887–958). -/
structure TreeClusterDecomp {W : Type*} [Fintype W] {B : SimpleGraph W}
    (hB : B.IsTree) (r : W) (s : ℕ) where
  /-- Number of connected clusters `m ≥ 1`. -/
  numClusters : ℕ
  /-- At least one cluster. -/
  numClusters_pos : 1 ≤ numClusters
  /-- Cluster assignment `C(v)` for each vertex `v`. -/
  cid : W → Fin numClusters
  /-- Root `r_C` of each cluster `C`. -/
  croot : Fin numClusters → W
  /-- Each cluster root belongs to its own cluster. -/
  cid_croot : ∀ i : Fin numClusters, cid (croot i) = i
  /-- Every vertex in cluster `i` is a descendant of `croot i`. -/
  croot_isAncestor : ∀ v : W, hB.IsAncestor r (croot (cid v)) v
  /-- Each cluster is parent-closed above its root. -/
  parent_mem : ∀ v : W, v ≠ croot (cid v) → cid (hB.treeParent r v) = cid v
  /-- Every cluster has size at most `s`. -/
  cluster_card_le : ∀ i : Fin numClusters,
    (Finset.univ.filter fun v ↦ cid v = i).card ≤ s
  /-- Sharp cluster-count bound: `(m - 1) * ((s + 1) / 2) + 1 ≤ |W|`. -/
  count_bound : (numClusters - 1) * ((s + 1) / 2) + 1 ≤ Fintype.card W

/-- Each cluster `i` in a `TreeClusterDecomp` is `ParentClosed` above `croot i`. -/
theorem TreeClusterDecomp.parentClosed_cluster {W : Type*} [Fintype W] {B : SimpleGraph W}
    {hB : B.IsTree} {r : W} {s : ℕ} (D : TreeClusterDecomp hB r s) (i : Fin D.numClusters) :
    ParentClosed hB r (Finset.univ.filter fun v ↦ D.cid v = i) (D.croot i) := by
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.cid_croot i⟩, ?_, ?_⟩
  · intro v hv
    have hci : D.cid v = i := (Finset.mem_filter.mp hv).2
    rw [← hci]
    exact D.croot_isAncestor v
  · intro v hv hne
    have hci : D.cid v = i := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hci] at hne ⊢
    exact D.parent_mem v hne

/-- The root of the root cluster `cid r` is `r`. -/
theorem TreeClusterDecomp.croot_cid_root {W : Type*} [Fintype W] {B : SimpleGraph W}
    {hB : B.IsTree} {r : W} {s : ℕ} (D : TreeClusterDecomp hB r s) :
    D.croot (D.cid r) = r :=
  (hB.isAncestor_root_iff).mp (D.croot_isAncestor r)

/-- Build a `TreeClusterDecomp hB r s` for any finite rooted binary tree `(B, r)` and any `s ≥ 1`
by iteratively peeling off a balanced subtree of size `∈ [(s + 1) / 2, s]`. -/
noncomputable def buildClusterDecomp {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} {hB : B.IsTree} {r : W}
    (hbin : IsBinaryTree hB r) {s : ℕ} (hs : 1 ≤ s) :
    TreeClusterDecomp hB r s := by
  classical
  have hmain : ∀ N : ℕ, ∀ (W : Type _) [Fintype W] [DecidableEq W]
      (B : SimpleGraph W) (hB : B.IsTree) (r : W),
      Fintype.card W = N → IsBinaryTree hB r → Nonempty (TreeClusterDecomp hB r s) := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
      intro W _ _ B hB r hcard hbinW
      by_cases hle : N ≤ s
      · refine ⟨{
          numClusters := 1
          numClusters_pos := le_rfl
          cid := fun _ ↦ 0
          croot := fun _ ↦ r
          cid_croot := fun _ ↦ Subsingleton.elim _ _
          croot_isAncestor := fun v ↦ hB.isAncestor_root r v
          parent_mem := fun _ _ ↦ rfl
          cluster_card_le := fun _ ↦ le_trans (Finset.card_le_univ _) (by omega)
          count_bound := by
            have : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨r⟩
            omega }⟩
      · have hs_lt : s < Fintype.card W := by omega
        obtain ⟨c, hcr, hclo, hchi⟩ := exists_binary_balanced_subtree hbinW hs hs_lt
        let S_rem : Finset W := Finset.univ \ subtreeFinset hB r c
        have hPC : ParentClosed hB r S_rem r := parentClosed_sdiff_subtreeFinset hB hcr
        let W' := {x : W // x ∈ S_rem}
        have hcard_sub : Fintype.card W' = N - subtreeSize hB r c := by
          rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard,
            ← subtreeSize_eq_card]
        have hlt_N : Fintype.card W' < N := by
          have : 1 ≤ subtreeSize hB r c := one_le_subtreeSize hB r c
          omega
        obtain ⟨D'⟩ := ih (Fintype.card W') hlt_N W' (subTree hPC) (isTree_subTree hPC)
          ⟨r, hPC.root_mem⟩ rfl (isBinary_subTree hPC hbinW)
        refine ⟨{
          numClusters := D'.numClusters + 1
          numClusters_pos := by omega
          cid := fun v ↦
            if hv : v ∈ S_rem then (D'.cid ⟨v, hv⟩).castSucc
            else Fin.last D'.numClusters
          croot := fun i ↦
            if hi : i.1 < D'.numClusters then (D'.croot ⟨i.1, hi⟩).1 else c
          cid_croot := fun i ↦ by
            by_cases hi : i.1 < D'.numClusters
            · simp only [hi, ↓reduceDIte]
              have hmem : (D'.croot ⟨i.1, hi⟩).1 ∈ S_rem := (D'.croot ⟨i.1, hi⟩).2
              simp only [hmem, ↓reduceDIte]
              have hcid := D'.cid_croot ⟨i.1, hi⟩
              change (D'.cid (D'.croot ⟨i.1, hi⟩)).castSucc = i
              rw [hcid]
              ext; rfl
            · have hc_not : c ∉ S_rem := by
                simp [S_rem, mem_subtreeFinset_iff]
              simp only [hi, ↓reduceDIte, hc_not]
              ext; simp [Fin.last]; omega
          croot_isAncestor := fun v ↦ by
            by_cases hv : v ∈ S_rem
            · simp only [hv, ↓reduceDIte]
              have hlt : ((D'.cid ⟨v, hv⟩).castSucc).1 < D'.numClusters := (D'.cid ⟨v, hv⟩).2
              simp only [hlt, ↓reduceDIte]
              have heq : (⟨((D'.cid ⟨v, hv⟩).castSucc).1, hlt⟩ : Fin D'.numClusters) =
                  D'.cid ⟨v, hv⟩ := by ext; rfl
              rw [heq]
              exact (isAncestor_subTree_iff hPC).mp (D'.croot_isAncestor ⟨v, hv⟩)
            · simp only [hv, ↓reduceDIte]
              have hlt : ¬ (Fin.last D'.numClusters).1 < D'.numClusters := by
                simp [Fin.last]
              simp only [hlt, ↓reduceDIte]
              have hmem : v ∈ subtreeFinset hB r c := by
                simp only [S_rem, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hv
                exact hv
              exact (mem_subtreeFinset_iff hB).mp hmem
          parent_mem := fun v hne ↦ by
            by_cases hv : v ∈ S_rem
            · simp only [hv, ↓reduceDIte] at hne ⊢
              have hlt : ((D'.cid ⟨v, hv⟩).castSucc).1 < D'.numClusters := (D'.cid ⟨v, hv⟩).2
              simp only [hlt, ↓reduceDIte] at hne
              have heq : (⟨((D'.cid ⟨v, hv⟩).castSucc).1, hlt⟩ : Fin D'.numClusters) =
                  D'.cid ⟨v, hv⟩ := by ext; rfl
              rw [heq] at hne
              have hvr : v ≠ r := by
                intro hr
                apply hne
                have hcr_eq := D'.croot_cid_root
                have hsub : (⟨v, hv⟩ : W') = ⟨r, hPC.root_mem⟩ := Subtype.ext hr
                rw [hsub, hcr_eq]
                exact hr
              have hp_mem : hB.treeParent r v ∈ S_rem := hPC.parent_mem v hv hvr
              simp only [hp_mem, ↓reduceDIte]
              congr 1
              have hne' : (⟨v, hv⟩ : W') ≠ D'.croot (D'.cid ⟨v, hv⟩) :=
                fun h ↦ hne (congrArg Subtype.val h)
              have hpm := D'.parent_mem ⟨v, hv⟩ hne'
              rw [treeParent_subTree hPC ⟨v, hv⟩] at hpm
              have hpar_eq : subPar hPC ⟨v, hv⟩ = ⟨hB.treeParent r v, hp_mem⟩ := by
                apply Subtype.ext; exact subPar_val_of_ne hPC hvr
              rw [hpar_eq] at hpm
              exact hpm
            · simp only [hv, ↓reduceDIte] at hne ⊢
              have hlt : ¬ (Fin.last D'.numClusters).1 < D'.numClusters := by simp [Fin.last]
              simp only [hlt, ↓reduceDIte] at hne
              have hv_sub : v ∈ subtreeFinset hB r c := by
                simp only [S_rem, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hv
                exact hv
              have hp_sub : hB.treeParent r v ∈ subtreeFinset hB r c :=
                (parentClosed_subtreeFinset hB r c).parent_mem v hv_sub hne
              have hp_not : hB.treeParent r v ∉ S_rem := by
                simp [S_rem, hp_sub]
              simp only [hp_not, ↓reduceDIte]
          cluster_card_le := fun i ↦ by
            by_cases hi : i.1 < D'.numClusters
            · let j : Fin D'.numClusters := ⟨i.1, hi⟩
              have hj_eq : j.castSucc = i := by ext; rfl
              have hsub : (Finset.univ.filter fun v : W ↦
                  (if hv : v ∈ S_rem then (D'.cid ⟨v, hv⟩).castSucc
                    else Fin.last D'.numClusters) = i) ⊆
                  (Finset.univ.filter fun x : W' ↦ D'.cid x = j).image Subtype.val := by
                intro v hv
                have hv' := (Finset.mem_filter.mp hv).2
                by_cases hvs : v ∈ S_rem
                · simp only [hvs, ↓reduceDIte] at hv'
                  refine Finset.mem_image.mpr ⟨⟨v, hvs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    Fin.castSucc_injective _ (hv'.trans hj_eq.symm)⟩, rfl⟩
                · simp only [hvs, ↓reduceDIte] at hv'
                  have : D'.numClusters = i.1 := congrArg Fin.val hv'
                  omega
              calc (Finset.univ.filter _).card
                  ≤ ((Finset.univ.filter fun x : W' ↦ D'.cid x = j).image Subtype.val).card :=
                    Finset.card_le_card hsub
                _ ≤ (Finset.univ.filter fun x : W' ↦ D'.cid x = j).card := Finset.card_image_le
                _ ≤ s := D'.cluster_card_le j
            · have hi_eq : i = Fin.last D'.numClusters := by ext; simp [Fin.last]; omega
              subst hi_eq
              have hsub : (Finset.univ.filter fun v : W ↦
                  (if hv : v ∈ S_rem then (D'.cid ⟨v, hv⟩).castSucc
                    else Fin.last D'.numClusters) = Fin.last D'.numClusters) ⊆
                  subtreeFinset hB r c := by
                intro v hv
                have hv' := (Finset.mem_filter.mp hv).2
                by_cases hvs : v ∈ S_rem
                · simp only [hvs, ↓reduceDIte] at hv'
                  have := congrArg Fin.val hv'
                  simp only [Fin.val_castSucc, Fin.val_last] at this
                  exact absurd this (ne_of_lt (D'.cid ⟨v, hvs⟩).2)
                · simp only [S_rem, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hvs
                  exact hvs
              rw [subtreeSize_eq_card] at hchi
              exact (Finset.card_le_card hsub).trans hchi
          count_bound := by
            have hD' := D'.count_bound
            rw [hcard_sub] at hD'
            have h1 : D'.numClusters * ((s + 1) / 2) + 1 =
                ((D'.numClusters - 1) * ((s + 1) / 2) + 1) + (s + 1) / 2 := by
              have hpos := D'.numClusters_pos
              have : D'.numClusters = (D'.numClusters - 1) + 1 := by omega
              conv_lhs => rw [this]
              ring
            have hle_N : subtreeSize hB r c ≤ N := hcard ▸ subtreeSize_le_card hB r c
            simp only [Nat.add_sub_cancel]
            omega }⟩
  exact Classical.choice (hmain (Fintype.card W) W B hB r rfl hbin)

/-- Parent map of the contracted quotient tree `B_bar` (`main.tex`, lines 923–927). -/
noncomputable def TreeClusterDecomp.qPar {W : Type*} [Fintype W] {B : SimpleGraph W}
    {hB : B.IsTree} {r : W} {s : ℕ} (D : TreeClusterDecomp hB r s)
    (i : Fin D.numClusters) : Fin D.numClusters :=
  if i = D.cid r then i else D.cid (hB.treeParent r (D.croot i))

/-- For any non-root cluster `i ≠ cid r`, `D.qPar i` is the cluster of `treeParent r (croot i)`. -/
theorem TreeClusterDecomp.qPar_of_ne_root {W : Type*} [Fintype W] {B : SimpleGraph W}
    {hB : B.IsTree} {r : W} {s : ℕ} (D : TreeClusterDecomp hB r s)
    {i : Fin D.numClusters} (hi : i ≠ D.cid r) :
    D.qPar i = D.cid (hB.treeParent r (D.croot i)) := by
  simp [TreeClusterDecomp.qPar, hi]

/-- The contracted quotient tree `B_bar` on `Fin D.numClusters` (`main.tex`, lines 923–927). -/
noncomputable def TreeClusterDecomp.contractedTree {W : Type*} [Fintype W] {B : SimpleGraph W}
    {hB : B.IsTree} {r : W} {s : ℕ} (D : TreeClusterDecomp hB r s) :
    SimpleGraph (Fin D.numClusters) :=
  parentGraph D.qPar

private theorem TreeClusterDecomp.qPar_root {W : Type*} [Fintype W] {B : SimpleGraph W}
    {hB : B.IsTree} {r : W} {s : ℕ} (D : TreeClusterDecomp hB r s) :
    D.qPar (D.cid r) = D.cid r := by
  simp [TreeClusterDecomp.qPar]

private theorem TreeClusterDecomp.qPar_rank_lt {W : Type*} [Fintype W] {B : SimpleGraph W}
    {hB : B.IsTree} {r : W} {s : ℕ} (D : TreeClusterDecomp hB r s)
    (i : Fin D.numClusters) (hi : i ≠ D.cid r) :
    B.vertexLength r (D.croot (D.qPar i)) < B.vertexLength r (D.croot i) := by
  simp only [TreeClusterDecomp.qPar, hi, ↓reduceIte]
  have hcr_ne : D.croot i ≠ r := fun h ↦ hi (by rw [← D.cid_croot i, h])
  have h1 := hB.vertexLength_le_of_isAncestor (D.croot_isAncestor (hB.treeParent r (D.croot i)))
  have h2 := hB.vertexLength_treeParent_add_one hcr_ne
  omega

/-- The contracted quotient graph `B_bar` is a tree (`main.tex`, line 923). -/
theorem TreeClusterDecomp.isTree_contractedTree {W : Type*} [Fintype W] {B : SimpleGraph W}
    {hB : B.IsTree} {r : W} {s : ℕ} (D : TreeClusterDecomp hB r s) :
    D.contractedTree.IsTree :=
  isTree_parentGraph (D.cid r) D.qPar (fun i ↦ B.vertexLength r (D.croot i))
    D.qPar_root D.qPar_rank_lt

/-- `treeParent` in `B_bar` equals `D.qPar`. -/
theorem TreeClusterDecomp.treeParent_contracted {W : Type*} [Fintype W] {B : SimpleGraph W}
    {hB : B.IsTree} {r : W} {s : ℕ} (D : TreeClusterDecomp hB r s) (i : Fin D.numClusters) :
    D.isTree_contractedTree.treeParent (D.cid r) i = D.qPar i :=
  treeParent_parentGraph (D.cid r) D.qPar (fun j ↦ B.vertexLength r (D.croot j))
    D.qPar_root D.qPar_rank_lt i

/-- `IsChild` in `B_bar` characterization. -/
theorem TreeClusterDecomp.isChild_contracted_iff {W : Type*} [Fintype W] {B : SimpleGraph W}
    {hB : B.IsTree} {r : W} {s : ℕ} (D : TreeClusterDecomp hB r s)
    {i j : Fin D.numClusters} :
    D.isTree_contractedTree.IsChild (D.cid r) i j ↔ j ≠ D.cid r ∧ D.qPar j = i :=
  isChild_parentGraph_iff (D.cid r) D.qPar (fun k ↦ B.vertexLength r (D.croot k))
    D.qPar_root D.qPar_rank_lt

/-- `cid` maps ancestor-descendant pairs in `B` to ancestor-descendant pairs in `B_bar`. -/
theorem TreeClusterDecomp.cid_isAncestor {W : Type*} [Fintype W] {B : SimpleGraph W}
    {hB : B.IsTree} {r : W} {s : ℕ} (D : TreeClusterDecomp hB r s) {u v : W}
    (huv : hB.IsAncestor r u v) :
    D.isTree_contractedTree.IsAncestor (D.cid r) (D.cid u) (D.cid v) := by
  obtain ⟨m, hm⟩ : ∃ m, B.vertexLength r v = m := ⟨B.vertexLength r v, rfl⟩
  induction m using Nat.strongRecOn generalizing v with
  | ind m ih =>
    by_cases heq : u = v
    · subst heq; exact D.isTree_contractedTree.isAncestor_refl _ _
    · have hvr : v ≠ r := fun hr ↦ heq ((hB.isAncestor_root_iff).mp (hr ▸ huv))
      have hup : hB.IsAncestor r u (hB.treeParent r v) :=
        ((hB.isAncestor_iff_eq_or_isAncestor_treeParent hvr).mp huv).resolve_left heq
      have hlt : B.vertexLength r (hB.treeParent r v) < m := by
        have := hB.vertexLength_treeParent_add_one hvr; omega
      have hrec := ih (B.vertexLength r (hB.treeParent r v)) hlt hup rfl
      by_cases hvc : v = D.croot (D.cid v)
      · have hcid_ne : D.cid v ≠ D.cid r := fun h ↦ hvr (hvc.trans (h ▸ D.croot_cid_root))
        have hch : D.isTree_contractedTree.IsChild (D.cid r)
            (D.cid (hB.treeParent r v)) (D.cid v) := by
          rw [D.isChild_contracted_iff]
          refine ⟨hcid_ne, ?_⟩
          simp [TreeClusterDecomp.qPar, hcid_ne, ← hvc]
        exact D.isTree_contractedTree.isAncestor_trans hrec hch.isAncestor
      · rw [D.parent_mem v hvc] at hrec
        exact hrec

/-- Cluster roots preserve ancestor order from `B_bar` back to `B`. -/
theorem TreeClusterDecomp.croot_isAncestor_of_contracted {W : Type*} [Fintype W]
    {B : SimpleGraph W} {hB : B.IsTree} {r : W} {s : ℕ}
    (D : TreeClusterDecomp hB r s) {X Y : Fin D.numClusters}
    (hXY : D.isTree_contractedTree.IsAncestor (D.cid r) X Y) :
    hB.IsAncestor r (D.croot X) (D.croot Y) := by
  obtain ⟨k, hk⟩ : ∃ k, D.contractedTree.vertexLength (D.cid r) Y = k :=
    ⟨D.contractedTree.vertexLength (D.cid r) Y, rfl⟩
  induction k using Nat.strongRecOn generalizing Y with
  | ind k ihk =>
    by_cases hXY_eq : X = Y
    · subst hXY_eq; exact hB.isAncestor_refl r _
    · have hY_ne : Y ≠ D.cid r := by
        intro h
        subst h
        exact hXY_eq ((D.isTree_contractedTree.isAncestor_root_iff).mp hXY)
      have hY_r : D.croot Y ≠ r := fun h ↦ hY_ne (by rw [← D.cid_croot Y, h])
      have hXY' : D.isTree_contractedTree.IsAncestor (D.cid r) X (D.qPar Y) := by
        have h1 := (D.isTree_contractedTree.isAncestor_iff_eq_or_isAncestor_treeParent hY_ne).mp
          hXY
        rw [D.treeParent_contracted Y] at h1
        exact h1.resolve_left hXY_eq
      have hk_lt : D.contractedTree.vertexLength (D.cid r) (D.qPar Y) < k := by
        have := D.isTree_contractedTree.vertexLength_treeParent_add_one hY_ne
        rw [D.treeParent_contracted Y] at this; omega
      have h1 := ihk _ hk_lt hXY' rfl
      have h2 : hB.IsAncestor r (D.croot (D.qPar Y)) (hB.treeParent r (D.croot Y)) := by
        have hc : D.cid (hB.treeParent r (D.croot Y)) = D.qPar Y := by
          simp [TreeClusterDecomp.qPar, hY_ne]
        rw [← hc]
        exact D.croot_isAncestor _
      exact hB.isAncestor_trans (hB.isAncestor_trans h1 h2) (hB.treeParent_isAncestor hY_r)

/-- Weight associated with each cluster vertex `i` of `B_bar` (`main.tex`, lines 928–933):
for `i ≠ cid r`, `treeProd hB val (croot (qPar i)) (treeParent r (croot i))` (and `val r` at the
root cluster, which is never visited by inter-cluster grandchild queries). -/
noncomputable def TreeClusterDecomp.qVal {W S : Type*} [Fintype W] [Semigroup S]
    {B : SimpleGraph W} {hB : B.IsTree} {r : W} {s : ℕ}
    (D : TreeClusterDecomp hB r s) (val : W → S) (i : Fin D.numClusters) : S :=
  if i = D.cid r then val r
  else treeProd hB val (D.croot (D.qPar i)) (hB.treeParent r (D.croot i))

/-- `qVal` at the root cluster `cid r` equals `val r`. -/
@[simp]
theorem TreeClusterDecomp.qVal_root {W S : Type*} [Fintype W] [Semigroup S]
    {B : SimpleGraph W} {hB : B.IsTree} {r : W} {s : ℕ}
    (D : TreeClusterDecomp hB r s) (val : W → S) :
    D.qVal val (D.cid r) = val r := by
  simp [TreeClusterDecomp.qVal]

/-- `qVal` at any non-root cluster `i ≠ cid r`. -/
theorem TreeClusterDecomp.qVal_of_ne_root {W S : Type*} [Fintype W] [Semigroup S]
    {B : SimpleGraph W} {hB : B.IsTree} {r : W} {s : ℕ}
    (D : TreeClusterDecomp hB r s) (val : W → S) {i : Fin D.numClusters} (hi : i ≠ D.cid r) :
    D.qVal val i = treeProd hB val (D.croot (D.qPar i)) (hB.treeParent r (D.croot i)) := by
  simp [TreeClusterDecomp.qVal, hi]

/-- Key telescoping lemma for `B_bar`: for any non-root cluster `C` and descendant cluster `E`
in `B_bar`, `treeProd B_bar qVal C E = treeProd B val (croot (qPar C)) (treeParent r (croot E))`. -/
theorem TreeClusterDecomp.treeProd_contracted_eq {W S : Type*} [Fintype W] [Semigroup S]
    {B : SimpleGraph W} {hB : B.IsTree} {r : W} {s : ℕ}
    (D : TreeClusterDecomp hB r s) (val : W → S) {C E : Fin D.numClusters}
    (hC_ne : C ≠ D.cid r) (hCE : D.isTree_contractedTree.IsAncestor (D.cid r) C E) :
    treeProd D.isTree_contractedTree (D.qVal val) C E =
      treeProd hB val (D.croot (D.qPar C)) (hB.treeParent r (D.croot E)) := by
  obtain ⟨m, hm⟩ : ∃ m, D.contractedTree.vertexLength (D.cid r) E = m :=
    ⟨D.contractedTree.vertexLength (D.cid r) E, rfl⟩
  induction m using Nat.strongRecOn generalizing E with
  | ind m ih =>
    by_cases hCE_eq : C = E
    · subst hCE_eq
      rw [treeProd_self]
      simp [TreeClusterDecomp.qVal, hC_ne]
    · have hE_ne : E ≠ D.cid r := fun h ↦ hC_ne ((D.isTree_contractedTree.isAncestor_root_iff).mp
        (h ▸ hCE))
      set P := D.qPar E
      have hch_q : D.isTree_contractedTree.IsChild (D.cid r) P E :=
        D.isChild_contracted_iff.mpr ⟨hE_ne, rfl⟩
      have hCP : D.isTree_contractedTree.IsAncestor (D.cid r) C P := by
        have h1 := (D.isTree_contractedTree.isAncestor_iff_eq_or_isAncestor_treeParent hE_ne).mp hCE
        rw [D.treeParent_contracted E] at h1
        exact h1.resolve_left hCE_eq
      have hP_ne : P ≠ D.cid r := fun h ↦ hC_ne ((D.isTree_contractedTree.isAncestor_root_iff).mp
        (h ▸ hCP))
      have hlt : D.contractedTree.vertexLength (D.cid r) P < m := by
        have := hch_q.vertexLength_eq; omega
      rw [treeProd_anc_split_child D.isTree_contractedTree (D.qVal val) hCP hch_q
            (D.isTree_contractedTree.isAncestor_refl _ _),
        ih (D.contractedTree.vertexLength (D.cid r) P) hlt hCP rfl, treeProd_self]
      simp only [TreeClusterDecomp.qVal, hE_ne, ↓reduceIte]
      have hP_croot_ne : D.croot P ≠ r := fun h ↦ hP_ne (by rw [← D.cid_croot P, h])
      have hch_B : hB.IsChild r (hB.treeParent r (D.croot P)) (D.croot P) :=
        hB.isChild_treeParent hP_croot_ne
      have hP_anc_Epar : hB.IsAncestor r (D.croot P) (hB.treeParent r (D.croot E)) := by
        have hcid_eq : D.cid (hB.treeParent r (D.croot E)) = P := by
          simp [P, TreeClusterDecomp.qPar, hE_ne]
        rw [← hcid_eq]
        exact D.croot_isAncestor (hB.treeParent r (D.croot E))
      have hqC_anc_Ppar : hB.IsAncestor r (D.croot (D.qPar C)) (hB.treeParent r (D.croot P)) := by
        have h1 : hB.IsAncestor r (D.croot (D.qPar C)) (D.croot P) :=
          D.croot_isAncestor_of_contracted (D.isTree_contractedTree.isAncestor_trans
            (D.isChild_contracted_iff.mpr ⟨hC_ne, rfl⟩).isAncestor hCP)
        have hne : D.croot (D.qPar C) ≠ D.croot P := by
          intro heq
          have hcid : D.qPar C = P := by
            have := congrArg D.cid heq
            rwa [D.cid_croot, D.cid_croot] at this
          have hchC : D.isTree_contractedTree.IsChild (D.cid r) (D.qPar C) C :=
            D.isChild_contracted_iff.mpr ⟨hC_ne, rfl⟩
          exact hchC.ne (D.isTree_contractedTree.isAncestor_antisymm hchC.isAncestor (hcid ▸ hCP))
        exact ((hB.isAncestor_iff_eq_or_isAncestor_treeParent hP_croot_ne).mp h1).resolve_left hne
      exact (treeProd_anc_split_child hB val hqC_anc_Ppar hch_B hP_anc_Epar).symm

/-- Stage 3–4 inter-cluster product factorization (`main.tex`, lines 942–958). -/
theorem TreeClusterDecomp.treeProd_inter_cluster {W S : Type*} [Fintype W] [Semigroup S]
    {B : SimpleGraph W} {hB : B.IsTree} {r : W} {s : ℕ}
    (D : TreeClusterDecomp hB r s) (val : W → S) {u v : W}
    (huv : hB.IsAncestor r u v) (hne : D.cid u ≠ D.cid v) :
    (∃ (_ : D.isTree_contractedTree.IsChild (D.cid r) (D.cid u) (D.cid v)),
      D.cid (hB.treeParent r (D.croot (D.cid v))) = D.cid u ∧
      hB.IsAncestor r u (hB.treeParent r (D.croot (D.cid v))) ∧
      treeProd hB val u v =
        treeProd hB val u (hB.treeParent r (D.croot (D.cid v))) *
          treeProd hB val (D.croot (D.cid v)) v) ∨
    (∃ (D' C : Fin D.numClusters),
      D.isTree_contractedTree.IsChild (D.cid r) (D.cid u) D' ∧
      D.isTree_contractedTree.IsChild (D.cid r) D' C ∧
      D.isTree_contractedTree.IsAncestor (D.cid r) C (D.cid v) ∧
      D.cid (hB.treeParent r (D.croot D')) = D.cid u ∧
      hB.IsAncestor r u (hB.treeParent r (D.croot D')) ∧
      treeProd hB val u v =
        treeProd hB val u (hB.treeParent r (D.croot D')) *
          treeProd D.isTree_contractedTree (D.qVal val) C (D.cid v) *
          treeProd hB val (D.croot (D.cid v)) v) := by
  have hanc_q : D.isTree_contractedTree.IsAncestor (D.cid r) (D.cid u) (D.cid v) :=
    D.cid_isAncestor huv
  obtain ⟨D', ⟨hD'_ch, hD'_anc⟩, _⟩ :=
    (D.isTree_contractedTree.mem_sector_ne_iff_existsUnique_child).mp ⟨hanc_q, hne.symm⟩
  have hD'_ne_r : D' ≠ D.cid r := hD'_ch.ne_root
  have hD'_croot_ne_r : D.croot D' ≠ r := fun h ↦ hD'_ne_r (by rw [← D.cid_croot D', h])
  have hqpar_D' : D.qPar D' = D.cid u := (D.isChild_contracted_iff.mp hD'_ch).2
  have hcid_x : D.cid (hB.treeParent r (D.croot D')) = D.cid u := by
    have : D.qPar D' = D.cid (hB.treeParent r (D.croot D')) := by
      simp [TreeClusterDecomp.qPar, hD'_ne_r]
    exact this.symm.trans hqpar_D'
  have hD'_croot_anc_v : hB.IsAncestor r (D.croot D') v :=
    hB.isAncestor_trans (D.croot_isAncestor_of_contracted hD'_anc) (D.croot_isAncestor v)
  have hu_anc_x : hB.IsAncestor r u (hB.treeParent r (D.croot D')) := by
    have hu_ne_croot : u ≠ D.croot D' := fun h ↦ hD'_ch.ne
      (by rw [h, D.cid_croot D'] : D.cid u = D')
    have hu_anc_croot : hB.IsAncestor r u (D.croot D') := by
      rcases isAncestor_or_isAncestor_of_isAncestor hB huv hD'_croot_anc_v with h | h
      · exact h
      · exfalso
        have hq := D.cid_isAncestor h
        rw [D.cid_croot D'] at hq
        exact hD'_ch.ne (D.isTree_contractedTree.isAncestor_antisymm hD'_ch.isAncestor hq)
    exact ((hB.isAncestor_iff_eq_or_isAncestor_treeParent hD'_croot_ne_r).mp
      hu_anc_croot).resolve_left hu_ne_croot
  by_cases hDv : D' = D.cid v
  · subst hDv
    left
    refine ⟨hD'_ch, hcid_x, hu_anc_x, ?_⟩
    exact treeProd_anc_split_child hB val hu_anc_x (hB.isChild_treeParent hD'_croot_ne_r)
      hD'_croot_anc_v
  · right
    obtain ⟨C, ⟨hC_ch, hC_anc⟩, _⟩ :=
      (D.isTree_contractedTree.mem_sector_ne_iff_existsUnique_child).mp ⟨hD'_anc, Ne.symm hDv⟩
    have hC_ne_r : C ≠ D.cid r := hC_ch.ne_root
    have hqpar_C : D.qPar C = D' := (D.isChild_contracted_iff.mp hC_ch).2
    have hv_ne_r : D.cid v ≠ D.cid r := fun h ↦ hC_ne_r
      ((D.isTree_contractedTree.isAncestor_root_iff).mp (h ▸ hC_anc))
    have hv_croot_ne_r : D.croot (D.cid v) ≠ r :=
      fun h ↦ hv_ne_r (by rw [← D.cid_croot (D.cid v), h])
    refine ⟨D', C, hD'_ch, hC_ch, hC_anc, hcid_x, hu_anc_x, ?_⟩
    rw [D.treeProd_contracted_eq val hC_ne_r hC_anc, hqpar_C]
    have h1 := treeProd_anc_split_child hB val hu_anc_x (hB.isChild_treeParent hD'_croot_ne_r)
      hD'_croot_anc_v
    have hD'_ne_v : D.croot D' ≠ D.croot (D.cid v) :=
      fun h ↦ hDv (by have := congrArg D.cid h; rwa [D.cid_croot, D.cid_croot] at this)
    have hD'_anc_vpar : hB.IsAncestor r (D.croot D') (hB.treeParent r (D.croot (D.cid v))) := by
      have hD'_anc_vc : hB.IsAncestor r (D.croot D') (D.croot (D.cid v)) := by
        rcases isAncestor_or_isAncestor_of_isAncestor hB hD'_croot_anc_v (D.croot_isAncestor v) with
            h | h
        · exact h
        · exfalso
          have hq := D.cid_isAncestor h
          rw [D.cid_croot, D.cid_croot] at hq
          exact hDv (D.isTree_contractedTree.isAncestor_antisymm hD'_anc hq)
      exact ((hB.isAncestor_iff_eq_or_isAncestor_treeParent hv_croot_ne_r).mp
        hD'_anc_vc).resolve_left hD'_ne_v
    have h2 := treeProd_anc_split_child hB val hD'_anc_vpar
      (hB.isChild_treeParent hv_croot_ne_r) (D.croot_isAncestor v)
    rw [h1, h2, mul_assoc]

end Papers.arxiv_2406_06321
