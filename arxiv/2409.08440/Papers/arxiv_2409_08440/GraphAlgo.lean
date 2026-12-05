module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Dempsey, Leo van Iersel, Mark Jones,
   Norbert Zeh, "A Simple 4-Approximation Algorithm for Maximum Agreement Forests on Multiple
   Unrooted Binary Trees", arXiv:2409.08440, https://arxiv.org/abs/2409.08440. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08440.Rounding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Graph Encoding & Shortest-Path Primitives

This module provides the concrete adjacency-matrix representation of finite families of unrooted
binary phylogenetic trees (`ValidAdjMat`, `ValidMAFInput`, `phyloOfAdjMat`, `treeFamilyOfInput`,
`edgeOfIdx`, `exists_validMAFInput_iso`) together with polynomial-time computable 2D table lookups
and all-pairs shortest-path distances (`distTable`) in the multi-tape Turing-machine model
(`Turing.MultiTapeTM.ComputableInPolyTime`):

* `computableInPolyTime_getD2Bool`, `computableInPolyTime_getD2Nat`: safe 2D matrix lookups.
* `distTable`, `computableInPolyTime_distTable`: Bellman–Ford all-pairs shortest-path table.
* `distTable_spec`, `distTable_eq_dist`: exact reachability and graph-distance specifications.
-/

namespace Papers.arxiv_2409_08440

open SimpleGraph Turing.MultiTapeTM

public section

/-! ### 1. Encodings and Adjacency-Matrix Tree Representation -/

/-- Encoding of a boolean adjacency matrix `List (List Bool)`. -/
abbrev encAdjMat : List (List Bool) ↪ List Bool :=
  encList (encList encBool)

/-- Encoding of a MAF input `(n, mats)` where `n` is the taxon count and `mats` is the list of
`(2n - 2) × (2n - 2)` adjacency matrices. -/
abbrev encMAFInput : ℕ × List (List (List Bool)) ↪ List Bool :=
  encPair encUnary (encList encAdjMat)

/-- Encoding of a MAF output (list of leaf-index subsets representing the forest components). -/
abbrev encMAFOutput : List (List ℕ) ↪ List Bool :=
  encList (encList encUnary)

/-- Safe 2D lookup into a `List (List ℕ)` table with default value `d`. -/
@[expose] def getD2Nat (M : List (List ℕ)) (u v d : ℕ) : ℕ :=
  (M.getD u []).getD v d

/-- Safe 2D lookup into a `List (List Bool)` adjacency matrix (defaulting to `false`). -/
@[expose] def getD2Bool (mat : List (List Bool)) (u v : ℕ) : Bool :=
  (mat.getD u []).getD v false

/-- In-bounds 2D lookup into a `List (List Bool)` matrix equals nested `getElem`. -/
theorem getD2Bool_getElem {mat : List (List Bool)} {u v : ℕ}
    (hu : u < mat.length) (hv : v < mat[u].length) :
    getD2Bool mat u v = mat[u][v] := by
  simp [getD2Bool, List.getD_eq_getElem?_getD, hu, hv]

/-- Symmetrized loopless simple graph on `Fin m` represented by a boolean adjacency matrix. -/
@[expose] def adjGraph (m : ℕ) (mat : List (List Bool)) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ (getD2Bool mat u.1 v.1 = true ∨ getD2Bool mat v.1 u.1 = true)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- A boolean matrix `mat` is a valid adjacency matrix of an unrooted binary phylogenetic tree on
`n` labelled leaves (`2 ≤ n`, vertex set `Fin (2 * n - 2)`, leaves `{0, ..., n - 1}`). -/
structure ValidAdjMat (n : ℕ) (mat : List (List Bool)) : Prop where
  /-- At least two taxa. -/
  hn : 2 ≤ n
  /-- Exact row count `2 * n - 2`. -/
  rows : mat.length = 2 * n - 2
  /-- Exact column count `2 * n - 2` in every row. -/
  cols : ∀ row ∈ mat, row.length = 2 * n - 2
  /-- Matrix symmetry. -/
  symm : ∀ u v : Fin (2 * n - 2), getD2Bool mat u.1 v.1 = getD2Bool mat v.1 u.1
  /-- Zero diagonal (loopless). -/
  loopless : ∀ u : Fin (2 * n - 2), getD2Bool mat u.1 u.1 = false
  /-- The underlying graph is a ternary tree. -/
  isTernary : (adjGraph (2 * n - 2) mat).IsTernaryTree
  /-- Vertices `0, ..., n - 1` are precisely the degree-`1` leaves. -/
  range_leaf :
    Set.range (fun x : Fin n ↦ (⟨x.1, by have := hn; omega⟩ : Fin (2 * n - 2))) =
      {v : Fin (2 * n - 2) | ((adjGraph (2 * n - 2) mat).neighborSet v).ncard = 1}

/-- Adjacency characterization for a valid adjacency matrix: `Adj u v ↔ getD2Bool mat u v`. -/
theorem ValidAdjMat.adj_iff {n : ℕ} {mat : List (List Bool)} (h : ValidAdjMat n mat)
    {u v : Fin (2 * n - 2)} :
    (adjGraph (2 * n - 2) mat).Adj u v ↔ getD2Bool mat u.1 v.1 = true := by
  constructor
  · rintro ⟨-, h1 | h2⟩
    · exact h1
    · rwa [h.symm u v]
  · intro huv
    refine ⟨?_, Or.inl huv⟩
    rintro rfl
    rw [h.loopless u] at huv
    exact Bool.false_ne_true huv

/-- The `BinaryPhyloTree (Fin n)` represented by a valid adjacency matrix `mat`. -/
@[expose] def phyloOfAdjMat (n : ℕ) (mat : List (List Bool)) (h : ValidAdjMat n mat) :
    BinaryPhyloTree (Fin n) where
  V := Fin (2 * n - 2)
  graph := adjGraph (2 * n - 2) mat
  isTernary := h.isTernary
  leaf := ⟨fun x ↦ ⟨x.1, by have := h.hn; omega⟩,
    fun _ _ heq ↦ Fin.ext (Fin.mk.inj heq)⟩
  range_leaf := h.range_leaf

/-- A valid MAF algorithm input `(n, mats)` consists of `n ≥ 2` and a nonempty list of valid
adjacency matrices of binary phylogenetic trees on `Fin n`. -/
structure ValidMAFInput (inp : ℕ × List (List (List Bool))) : Prop where
  /-- At least two taxa. -/
  hn : 2 ≤ inp.1
  /-- At least one input tree. -/
  ne_nil : inp.2 ≠ []
  /-- Every matrix is a valid binary phylogenetic tree adjacency matrix on `inp.1` leaves. -/
  valid : ∀ mat ∈ inp.2, ValidAdjMat inp.1 mat

/-- Characterization of `ValidMAFInput inp`. -/
theorem validMAFInput_iff {inp : ℕ × List (List (List Bool))} :
    ValidMAFInput inp ↔ 2 ≤ inp.1 ∧ inp.2 ≠ [] ∧ ∀ mat ∈ inp.2, ValidAdjMat inp.1 mat :=
  ⟨fun h ↦ ⟨h.hn, h.ne_nil, h.valid⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- The finite family of `BinaryPhyloTree (Fin inp.1)` represented by a valid input `inp`. -/
@[expose] def treeFamilyOfInput (inp : ℕ × List (List (List Bool))) (h : ValidMAFInput inp) :
    Fin inp.2.length → BinaryPhyloTree (Fin inp.1) := fun i ↦
  phyloOfAdjMat inp.1 inp.2[i.1] (h.valid _ (List.getElem_mem i.2))

/-- Component-wise characterization of `treeFamilyOfInput`. -/
theorem treeFamilyOfInput_eq (inp : ℕ × List (List (List Bool))) (h : ValidMAFInput inp)
    (i : Fin inp.2.length) :
    treeFamilyOfInput inp h i =
      phyloOfAdjMat inp.1 inp.2[i.1] (h.valid _ (List.getElem_mem i.2)) :=
  rfl

/-- Canonical edge bijection on `phyloOfAdjMat`: edge index `e < 2 * n - 3` corresponds to the
parent edge of vertex `e + 1` in the tree rooted at leaf `0`. -/
noncomputable def edgeOfIdx {n : ℕ} {mat : List (List Bool)} (h : ValidAdjMat n mat)
    (e : ℕ) (he : e < 2 * n - 3) : Sym2 (phyloOfAdjMat n mat h).V :=
  let T := phyloOfAdjMat n mat h
  let v : T.V := (⟨e + 1, by have := h.hn; omega⟩ : Fin (2 * n - 2))
  s(T.isTree.treeParent (T.leaf ⟨0, by have := h.hn; omega⟩) v, v)

/-- Defining formula for `edgeOfIdx`. -/
theorem edgeOfIdx_eq {n : ℕ} {mat : List (List Bool)} (h : ValidAdjMat n mat)
    (e : ℕ) (he : e < 2 * n - 3) :
    edgeOfIdx h e he =
      s((phyloOfAdjMat n mat h).isTree.treeParent
          ((phyloOfAdjMat n mat h).leaf ⟨0, by have := h.hn; omega⟩)
          (⟨e + 1, by have := h.hn; omega⟩ : Fin (2 * n - 2)),
        (⟨e + 1, by have := h.hn; omega⟩ : Fin (2 * n - 2))) := by
  rfl

/-- Every `edgeOfIdx h e he` belongs to `(phyloOfAdjMat n mat h).edges`. -/
theorem edgeOfIdx_mem_edges {n : ℕ} {mat : List (List Bool)} (h : ValidAdjMat n mat)
    {e : ℕ} (he : e < 2 * n - 3) :
    edgeOfIdx h e he ∈ (phyloOfAdjMat n mat h).edges := by
  let T := phyloOfAdjMat n mat h
  have hv : (⟨e + 1, by have := h.hn; omega⟩ : Fin (2 * n - 2)) ≠
      T.leaf ⟨0, by have := h.hn; omega⟩ := by
    intro heq
    have : e + 1 = 0 := congrArg Fin.val heq
    omega
  exact (T.mem_edges_iff).mpr (T.isTree.adj_treeParent hv)

/-- The child endpoint of `edgeOfIdx h e he` (rooted at leaf `0`) is vertex `e + 1`. -/
theorem childEnd_edgeOfIdx {n : ℕ} {mat : List (List Bool)} (h : ValidAdjMat n mat)
    {e : ℕ} (he : e < 2 * n - 3) :
    (phyloOfAdjMat n mat h).childEnd ⟨0, by have := h.hn; omega⟩ (edgeOfIdx h e he) =
      (⟨e + 1, by have := h.hn; omega⟩ : Fin (2 * n - 2)) := by
  let T := phyloOfAdjMat n mat h
  have hv : (⟨e + 1, by have := h.hn; omega⟩ : Fin (2 * n - 2)) ≠
      T.leaf ⟨0, by have := h.hn; omega⟩ := by
    intro heq
    have : e + 1 = 0 := congrArg Fin.val heq
    omega
  exact T.childEnd_parentEdge ⟨0, by have := h.hn; omega⟩ hv

/-- `edgeOfIdx` is injective on `{0, ..., 2 * n - 4}`. -/
theorem edgeOfIdx_injective {n : ℕ} {mat : List (List Bool)} (h : ValidAdjMat n mat)
    {e₁ e₂ : ℕ} (h₁ : e₁ < 2 * n - 3) (h₂ : e₂ < 2 * n - 3)
    (heq : edgeOfIdx h e₁ h₁ = edgeOfIdx h e₂ h₂) : e₁ = e₂ := by
  have hc := congrArg ((phyloOfAdjMat n mat h).childEnd ⟨0, by have := h.hn; omega⟩) heq
  rw [childEnd_edgeOfIdx h h₁, childEnd_edgeOfIdx h h₂] at hc
  have hval : e₁ + 1 = e₂ + 1 := congrArg Fin.val hc
  omega

/-- Every edge `g ∈ (phyloOfAdjMat n mat h).edges` is `edgeOfIdx h e he` for a unique
`e < 2 * n - 3`. -/
theorem exists_idx_of_mem_edges {n : ℕ} {mat : List (List Bool)} (h : ValidAdjMat n mat)
    {g : Sym2 (phyloOfAdjMat n mat h).V} (hg : g ∈ (phyloOfAdjMat n mat h).edges) :
    ∃ (e : ℕ) (he : e < 2 * n - 3), edgeOfIdx h e he = g := by
  let T := phyloOfAdjMat n mat h
  let r : Fin n := ⟨0, by have := h.hn; omega⟩
  obtain ⟨hne, hpar⟩ := T.childEnd_spec r hg
  have hv_pos : 0 < (T.childEnd r g).1 := by
    by_contra h0
    apply hne
    exact Fin.ext (show (T.childEnd r g).1 = 0 by omega)
  have hv_lt : (T.childEnd r g).1 < 2 * n - 2 := (T.childEnd r g).2
  refine ⟨(T.childEnd r g).1 - 1, by omega, ?_⟩
  have hveq : (⟨(T.childEnd r g).1 - 1 + 1, by have := h.hn; omega⟩ : Fin (2 * n - 2)) =
      T.childEnd r g := Fin.ext (by dsimp only; omega)
  dsimp only [edgeOfIdx]
  rw [hveq]
  exact hpar

/-- Completeness of the adjacency-matrix encoding: every nonempty finite family
`T : Fin k → BinaryPhyloTree (Fin n)` (`1 ≤ k`) is leaf-preserving isomorphic to
`treeFamilyOfInput inp hvalid` for some valid input `inp = (n, mats)` with `mats.length = k`. -/
theorem exists_validMAFInput_iso {k n : ℕ} (hk : 1 ≤ k) (T : Fin k → BinaryPhyloTree (Fin n)) :
    ∃ (mats : List (List (List Bool))) (h : ValidMAFInput (n, mats)) (hlen : mats.length = k),
      ∀ i : Fin k,
        (treeFamilyOfInput (n, mats) h ⟨i.1, hlen.symm ▸ i.2⟩).IsIso (T i) := by
  classical
  have hn : 2 ≤ n := by
    have h2 := (T ⟨0, by omega⟩).two_le_ncard_univ
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h2
  have hex_one : ∀ i : Fin k, ∃ (mat : List (List Bool)) (hv : ValidAdjMat n mat),
      (phyloOfAdjMat n mat hv).IsIso (T i) := by
    intro i
    let Ti := T i
    have := Ti.finite_V
    let _ : Fintype Ti.V := Fintype.ofFinite Ti.V
    have hcardV : Fintype.card Ti.V = 2 * n - 2 := by
      have h := Ti.card_V_eq
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at h
    let leafFinset : Finset Ti.V := Finset.univ.image Ti.leaf
    have hcardL : leafFinset.card = n := by
      rw [Finset.card_image_of_injective _ Ti.leaf.injective, Finset.card_univ, Fintype.card_fin]
    let intFinset : Finset Ti.V := Finset.univ \ leafFinset
    have hcardI : intFinset.card = n - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcardV, hcardL]
      omega
    let eInt : Fin (n - 2) ≃ {v : Ti.V // v ∈ intFinset} :=
      (Fintype.equivFinOfCardEq (by simp [hcardI])).symm
    let toV : Fin (2 * n - 2) → Ti.V := fun u ↦
      if hu : u.1 < n then Ti.leaf ⟨u.1, hu⟩ else (eInt ⟨u.1 - n, by omega⟩).1
    have htoV_inj : Function.Injective toV := by
      intro a b hab
      dsimp only [toV] at hab
      split_ifs at hab with ha hb hb
      · exact Fin.ext (Fin.mk.inj (Ti.leaf.injective hab))
      · exfalso
        have hmem : (eInt ⟨b.1 - n, by omega⟩).1 ∈ intFinset := (eInt _).2
        have hnot : (eInt ⟨b.1 - n, by omega⟩).1 ∉ leafFinset := (Finset.mem_sdiff.mp hmem).2
        exact hnot (hab ▸ Finset.mem_image.mpr ⟨⟨a.1, ha⟩, Finset.mem_univ _, rfl⟩)
      · exfalso
        have hmem : (eInt ⟨a.1 - n, by omega⟩).1 ∈ intFinset := (eInt _).2
        have hnot : (eInt ⟨a.1 - n, by omega⟩).1 ∉ leafFinset := (Finset.mem_sdiff.mp hmem).2
        exact hnot (hab.symm ▸ Finset.mem_image.mpr ⟨⟨b.1, hb⟩, Finset.mem_univ _, rfl⟩)
      · have heq := eInt.injective (Subtype.ext hab)
        have hval : a.1 - n = b.1 - n := congrArg Fin.val heq
        exact Fin.ext (by omega)
    let eV : Fin (2 * n - 2) ≃ Ti.V :=
      Equiv.ofBijective toV
        ((Fintype.bijective_iff_injective_and_card toV).mpr ⟨htoV_inj, by simp [hcardV]⟩)
    let mat : List (List Bool) :=
      List.ofFn fun u : Fin (2 * n - 2) ↦
        List.ofFn fun v : Fin (2 * n - 2) ↦ decide (Ti.graph.Adj (eV u) (eV v))
    have hget : ∀ u v : Fin (2 * n - 2),
        getD2Bool mat u.1 v.1 = decide (Ti.graph.Adj (eV u) (eV v)) := by
      intro u v
      simp only [getD2Bool, mat, List.getD_eq_getElem?_getD, List.getElem?_ofFn, u.2, v.2,
        ↓reduceDIte, Option.getD_some]
    let hisoG : adjGraph (2 * n - 2) mat ≃g Ti.graph :=
      { toEquiv := eV
        map_rel_iff' := by
          intro u v
          simp only [adjGraph, hget, decide_eq_true_eq]
          constructor
          · intro huv
            exact ⟨fun heq ↦ huv.ne (congrArg eV heq), Or.inl huv⟩
          · rintro ⟨-, h1 | h2⟩
            · exact h1
            · exact h2.symm }
    have hv : ValidAdjMat n mat :=
      { hn := hn
        rows := by simp [mat]
        cols := by
          intro row hrow
          obtain ⟨u, rfl⟩ := (List.mem_ofFn' _ _).mp hrow
          simp
        symm := by
          intro u v
          rw [hget u v, hget v u, decide_eq_decide]
          exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
        loopless := by
          intro u
          rw [hget u u]
          simp
        isTernary := hisoG.isTernaryTree_iff.mpr Ti.isTernary
        range_leaf := by
          ext v
          change v ∈ Set.range _ ↔ ((adjGraph (2 * n - 2) mat).neighborSet v).ncard = 1
          rw [← hisoG.ncard_neighborSet v, ← Ti.mem_range_leaf_iff]
          simp only [Set.mem_range]
          constructor
          · rintro ⟨x, rfl⟩
            refine ⟨x, ?_⟩
            change Ti.leaf x = eV ⟨x.1, by omega⟩
            simp [eV, toV, x.2]
          · rintro ⟨x, hx⟩
            refine ⟨x, eV.injective ?_⟩
            change eV ⟨x.1, by omega⟩ = eV v
            have hx' : Ti.leaf x = eV v := hx
            rw [← hx']
            simp [eV, toV, x.2] }
    refine ⟨mat, hv, BinaryPhyloTree.isIso_iff.mpr ⟨hisoG, fun x ↦ ?_⟩⟩
    change eV ⟨x.1, by omega⟩ = Ti.leaf x
    simp [eV, toV, x.2]
  choose matsFn hvFn hisoFn using hex_one
  refine ⟨List.ofFn matsFn, ⟨hn, ?_, ?_⟩, List.length_ofFn, fun i ↦ ?_⟩
  · intro hnil
    have h0 := congrArg List.length hnil
    simp at h0
    omega
  · intro mat hmat
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hmat
    exact hvFn i
  · have hEq : (List.ofFn matsFn)[i.1]'(by simp) = matsFn i := List.getElem_ofFn _
    have hT : treeFamilyOfInput (n, List.ofFn matsFn)
        ⟨hn, by intro hnil; have h0 := congrArg List.length hnil; simp at h0; omega,
          fun mat hmat ↦ by obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hmat; exact hvFn j⟩
        ⟨i.1, by simp⟩ = phyloOfAdjMat n (matsFn i) (hvFn i) := by
      dsimp only [treeFamilyOfInput]
      congr 1
    exact hT ▸ hisoFn i

/-! ### 2. Polynomial-Time Helper Primitives -/

private lemma getD_nat_eq_getElem (l : List ℕ) (i d : ℕ) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, hi]

private lemma getD_list_eq_getElem {α : Type} (l : List (List α)) (i : ℕ) (hi : i < l.length) :
    l.getD i [] = l[i] := by
  simp [List.getD, hi]

private lemma cpt_congr {α β : Type} {e₁ : α ↪ List Bool} {e₂ : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f e₁ e₂) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g e₁ e₂ := by
  have heq : f = g := funext h
  exact heq ▸ hf

private lemma length_encList_unary_le_of_all_le {c : List ℕ} {M : ℕ}
    (hc : ∀ v ∈ c, v ≤ M) :
    (encList encUnary c).length ≤ c.length * (2 * M + 1) := by
  induction c with
  | nil => simp [encList_nil]
  | cons a t ih =>
    rw [length_encList]
    simp only [List.map_cons, List.sum_cons, List.length_cons, encUnary_apply,
      List.length_replicate]
    have ha : a ≤ M := hc a (by simp)
    have ht := ih (fun v hv ↦ hc v (by simp [hv]))
    rw [length_encList] at ht
    simp only [encUnary_apply, List.length_replicate] at ht
    nlinarith

private lemma length_encList_table_le {D : List (List ℕ)} {m : ℕ}
    (hlen : D.length = m) (hrow : ∀ row ∈ D, row.length = m ∧ ∀ v ∈ row, v ≤ m) :
    (encList (encList encUnary) D).length ≤ m * (2 * (m * (2 * m + 1)) + 1) := by
  suffices h : ∀ (L : List (List ℕ)), (∀ row ∈ L, row.length = m ∧ ∀ v ∈ row, v ≤ m) →
      (encList (encList encUnary) L).length ≤ L.length * (2 * (m * (2 * m + 1)) + 1) by
    simpa only [hlen] using h D hrow
  intro L
  induction L with
  | nil => intro _; simp [encList_nil]
  | cons r t ih =>
    intro hr
    rw [length_encList]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    obtain ⟨hrLen, hrLe⟩ := hr r (by simp)
    have h1 := length_encList_unary_le_of_all_le hrLe
    rw [hrLen] at h1
    have h2 := ih (fun row hmem ↦ hr row (by simp [hmem]))
    rw [length_encList] at h2
    nlinarith

/-- Safe 2D boolean adjacency-matrix lookup `getD2Bool` is computable in polynomial time. -/
theorem computableInPolyTime_getD2Bool :
    ComputableInPolyTime (fun p : List (List Bool) × (ℕ × ℕ) ↦ getD2Bool p.1 p.2.1 p.2.2)
      (encPair encAdjMat (encPair encUnary encUnary)) encBool := by
  let encIn := encPair encAdjMat (encPair encUnary encUnary)
  have hmat : ComputableInPolyTime (fun p : List (List Bool) × (ℕ × ℕ) ↦ p.1) encIn encAdjMat :=
    ComputableInPolyTime.fst _ _
  have hu : ComputableInPolyTime (fun p : List (List Bool) × (ℕ × ℕ) ↦ p.2.1) encIn encUnary :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)) (fun _ ↦ rfl)
  have hv : ComputableInPolyTime (fun p : List (List Bool) × (ℕ × ℕ) ↦ p.2.2) encIn encUnary :=
    cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)) (fun _ ↦ rfl)
  have hrow := ComputableInPolyTime.listGetDWithInput hmat hu []
  exact cpt_congr (ComputableInPolyTime.listGetDWithInput hrow hv false) (fun _ ↦ rfl)

/-- Safe 2D natural-number table lookup `getD2Nat` is computable in polynomial time. -/
theorem computableInPolyTime_getD2Nat :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × (ℕ × ℕ)) × ℕ ↦ getD2Nat p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encList (encList encUnary)) (encPair encUnary encUnary)) encUnary)
      encUnary := by
  let encIn := encPair (encPair (encList (encList encUnary)) (encPair encUnary encUnary)) encUnary
  have hM : ComputableInPolyTime (fun p : (List (List ℕ) × (ℕ × ℕ)) × ℕ ↦ p.1.1)
      encIn (encList (encList encUnary)) :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
  have hu : ComputableInPolyTime (fun p : (List (List ℕ) × (ℕ × ℕ)) × ℕ ↦ p.1.2.1)
      encIn encUnary :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
  have hv : ComputableInPolyTime (fun p : (List (List ℕ) × (ℕ × ℕ)) × ℕ ↦ p.1.2.2)
      encIn encUnary :=
    cpt_congr ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
  have hd : ComputableInPolyTime (fun p : (List (List ℕ) × (ℕ × ℕ)) × ℕ ↦ p.2)
      encIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hrow := ComputableInPolyTime.listGetDWithInput hM hu []
  have hlen : ComputableInPolyTime (fun p : (List (List ℕ) × (ℕ × ℕ)) × ℕ ↦
      (p.1.1.getD p.1.2.1 []).length) encIn encUnary :=
    cpt_congr ((ComputableInPolyTime.length_list encUnary).comp hrow) (fun _ ↦ rfl)
  have hlt := ComputableInPolyTime.unary_lt' hv hlen
  have hget := ComputableInPolyTime.listGetDWithInput hrow hv 0
  refine cpt_congr (ComputableInPolyTime.ite' hlt hget hd) (fun p ↦ ?_)
  let row := p.1.1.getD p.1.2.1 []
  change (if decide (p.1.2.2 < row.length) = true then row.getD p.1.2.2 0 else p.2) =
    row.getD p.1.2.2 p.2
  by_cases h : p.1.2.2 < row.length <;> simp [h, List.getD]

/-! ### 3. All-Pairs Shortest-Path Table `distTable` -/

/-- Initial `m × m` distance table: `0` on the diagonal and `m` off-diagonal. -/
@[expose] def distInit (m : ℕ) : List (List ℕ) :=
  (List.range m).map fun u ↦
    (List.range m).map fun v ↦ if u == v then 0 else m

/-- Single relaxation step for entry `(u, v)` over intermediate neighbor `w`. -/
@[expose] def distRelax (p : ((ℕ × List (List Bool)) × List (List ℕ)) × (ℕ × ℕ))
    (acc w : ℕ) : ℕ :=
  let m := p.1.1.1
  let mat := p.1.1.2
  let D := p.1.2
  let u := p.2.1
  let v := p.2.2
  if getD2Bool mat u w then min acc (getD2Nat D w v m + 1) else acc

/-- One full Bellman–Ford relaxation pass updating all `(u, v) ∈ [0, m) × [0, m)`. -/
@[expose] def distStep (p : ℕ × List (List Bool)) (D : List (List ℕ)) : List (List ℕ) :=
  let m := p.1
  (List.range m).map fun u ↦
    (List.range m).map fun v ↦
      (List.range m).foldl (distRelax ((p, D), (u, v))) (getD2Nat D u v m)

/-- All-pairs shortest-path distance table (`m` relaxation passes starting from `distInit m`). -/
@[expose] def distTable (m : ℕ) (mat : List (List Bool)) : List (List ℕ) :=
  (distStep (m, mat))^[m] (distInit m)

private theorem computableInPolyTime_distInit :
    ComputableInPolyTime distInit encUnary (encList (encList encUnary)) := by
  have hinner : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (List.range p.1).map fun v ↦ if p.2 == v then 0 else p.1)
      (encPair encUnary encUnary) (encList encUnary) := by
    have hbody : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ ↦ if q.1.2 == q.2 then 0 else q.1.1)
        (encPair (encPair encUnary encUnary) encUnary) encUnary := by
      let encQ := encPair (encPair encUnary encUnary) encUnary
      have hm : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1) encQ encUnary :=
        cpt_congr ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
          (fun _ ↦ rfl)
      have hu : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2) encQ encUnary :=
        cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
          (fun _ ↦ rfl)
      have hv : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ ↦ q.2) encQ encUnary :=
        ComputableInPolyTime.snd _ _
      exact ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq hu hv)
        (ComputableInPolyTime.const 0) hm
    exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
      (ComputableInPolyTime.unary_range' (ComputableInPolyTime.fst _ _))
  exact cpt_congr (ComputableInPolyTime.mapWith hinner ComputableInPolyTime.id'
    (ComputableInPolyTime.unary_range' ComputableInPolyTime.id')) (fun _ ↦ rfl)

private theorem computableInPolyTime_distRelax :
    ComputableInPolyTime
      (fun q : ((((ℕ × List (List Bool)) × List (List ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ ↦
        distRelax q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair (encPair (encPair encUnary encAdjMat)
        (encList (encList encUnary))) (encPair encUnary encUnary)) encUnary) encUnary)
      encUnary := by
  let encP := encPair (encPair (encPair encUnary encAdjMat)
    (encList (encList encUnary))) (encPair encUnary encUnary)
  let encQ := encPair (encPair encP encUnary) encUnary
  have hm : ComputableInPolyTime (fun q : ((((ℕ × List (List Bool)) × List (List ℕ)) ×
      (ℕ × ℕ)) × ℕ) × ℕ ↦ q.1.1.1.1.1) encQ encUnary :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))))) (fun _ ↦ rfl)
  have hmat : ComputableInPolyTime (fun q : ((((ℕ × List (List Bool)) × List (List ℕ)) ×
      (ℕ × ℕ)) × ℕ) × ℕ ↦ q.1.1.1.1.2) encQ encAdjMat :=
    cpt_congr ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))))) (fun _ ↦ rfl)
  have hD : ComputableInPolyTime (fun q : ((((ℕ × List (List Bool)) × List (List ℕ)) ×
      (ℕ × ℕ)) × ℕ) × ℕ ↦ q.1.1.1.2) encQ (encList (encList encUnary)) :=
    cpt_congr ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))) (fun _ ↦ rfl)
  have hu : ComputableInPolyTime (fun q : ((((ℕ × List (List Bool)) × List (List ℕ)) ×
      (ℕ × ℕ)) × ℕ) × ℕ ↦ q.1.1.2.1) encQ encUnary :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))) (fun _ ↦ rfl)
  have hv : ComputableInPolyTime (fun q : ((((ℕ × List (List Bool)) × List (List ℕ)) ×
      (ℕ × ℕ)) × ℕ) × ℕ ↦ q.1.1.2.2) encQ encUnary :=
    cpt_congr ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))) (fun _ ↦ rfl)
  have hacc : ComputableInPolyTime (fun q : ((((ℕ × List (List Bool)) × List (List ℕ)) ×
      (ℕ × ℕ)) × ℕ) × ℕ ↦ q.1.2) encQ encUnary :=
    cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
  have hw : ComputableInPolyTime (fun q : ((((ℕ × List (List Bool)) × List (List ℕ)) ×
      (ℕ × ℕ)) × ℕ) × ℕ ↦ q.2) encQ encUnary :=
    ComputableInPolyTime.snd _ _
  have hadj := cpt_congr (computableInPolyTime_getD2Bool.comp (hmat.prod (hu.prod hw)))
    (fun _ ↦ rfl)
  have hdwv := cpt_congr (computableInPolyTime_getD2Nat.comp ((hD.prod (hw.prod hv)).prod hm))
    (fun _ ↦ rfl)
  have hmin := cpt_congr (ComputableInPolyTime.unary_min.comp
    (hacc.prod (ComputableInPolyTime.unary_add' hdwv (ComputableInPolyTime.const 1))))
    (fun _ ↦ rfl)
  exact cpt_congr (ComputableInPolyTime.ite' hadj hmin hacc) (fun _ ↦ rfl)

private theorem computableInPolyTime_distStep :
    ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × List (List ℕ) ↦ distStep q.1 q.2)
      (encPair (encPair encUnary encAdjMat) (encList (encList encUnary)))
      (encList (encList encUnary)) := by
  let encA := encPair (encPair encUnary encAdjMat) (encList (encList encUnary))
  let encUV := encPair encA (encPair encUnary encUnary)
  have hentry : ComputableInPolyTime
      (fun r : ((ℕ × List (List Bool)) × List (List ℕ)) × (ℕ × ℕ) ↦
        (List.range r.1.1.1).foldl (distRelax r) (getD2Nat r.1.2 r.2.1 r.2.2 r.1.1.1))
      encUV encUnary := by
    have hm : ComputableInPolyTime (fun r : ((ℕ × List (List Bool)) × List (List ℕ)) × (ℕ × ℕ) ↦
        r.1.1.1) encUV encUnary :=
      cpt_congr ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
    have hD : ComputableInPolyTime (fun r : ((ℕ × List (List Bool)) × List (List ℕ)) × (ℕ × ℕ) ↦
        r.1.2) encUV (encList (encList encUnary)) :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
    have huv : ComputableInPolyTime (fun r : ((ℕ × List (List Bool)) × List (List ℕ)) × (ℕ × ℕ) ↦
        r.2) encUV (encPair encUnary encUnary) :=
      ComputableInPolyTime.snd _ _
    have hinit : ComputableInPolyTime
        (fun r : ((ℕ × List (List Bool)) × List (List ℕ)) × (ℕ × ℕ) ↦
          getD2Nat r.1.2 r.2.1 r.2.2 r.1.1.1) encUV encUnary :=
      cpt_congr (computableInPolyTime_getD2Nat.comp ((hD.prod huv).prod hm)) (fun _ ↦ rfl)
    have hlist := ComputableInPolyTime.unary_range' hm
    have hsize : PolyBounded (fun r ↦ (encUV r).length)
        (fun r ↦ (encUnary (getD2Nat r.1.2 r.2.1 r.2.2 r.1.1.1)).length) :=
      hinit.polyBounded_length
    exact (ComputableInPolyTime.foldlWith_spec
      (par := fun r ↦ r) (list := fun r ↦ List.range r.1.1.1)
      (init := fun r ↦ getD2Nat r.1.2 r.2.1 r.2.2 r.1.1.1)
      (step := distRelax)
      ComputableInPolyTime.id' hlist hinit computableInPolyTime_distRelax
      (fun r _ acc ↦ acc ≤ getD2Nat r.1.2 r.2.1 r.2.2 r.1.1.1)
      (fun _ ↦ le_rfl)
      (fun _ _ acc _ _ hle ↦ by
        dsimp only [distRelax]; split_ifs
        · exact (Nat.min_le_left _ _).trans hle
        · exact hle)
      hsize
      (fun _ _ acc _ hle ↦ by
        simp only [encUnary_apply, List.length_replicate]; exact hle)).1
  have hrow : ComputableInPolyTime
      (fun s : ((ℕ × List (List Bool)) × List (List ℕ)) × ℕ ↦
        (List.range s.1.1.1).map fun v ↦
          (List.range s.1.1.1).foldl (distRelax (s.1, (s.2, v)))
            (getD2Nat s.1.2 s.2 v s.1.1.1))
      (encPair encA encUnary) (encList encUnary) := by
    let encT := encPair (encPair encA encUnary) encUnary
    have ht11 : ComputableInPolyTime
        (fun t : (((ℕ × List (List Bool)) × List (List ℕ)) × ℕ) × ℕ ↦ t.1.1) encT encA :=
      cpt_congr ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
    have ht12 : ComputableInPolyTime
        (fun t : (((ℕ × List (List Bool)) × List (List ℕ)) × ℕ) × ℕ ↦ t.1.2) encT encUnary :=
      cpt_congr ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
    have ht2 : ComputableInPolyTime
        (fun t : (((ℕ × List (List Bool)) × List (List ℕ)) × ℕ) × ℕ ↦ t.2) encT encUnary :=
      ComputableInPolyTime.snd _ _
    have hpair : ComputableInPolyTime
        (fun t : (((ℕ × List (List Bool)) × List (List ℕ)) × ℕ) × ℕ ↦ (t.1.1, (t.1.2, t.2)))
        encT encUV := ht11.prod (ht12.prod ht2)
    have hbody := cpt_congr (hentry.comp hpair) (fun _ ↦ rfl)
    have hm : ComputableInPolyTime
        (fun s : ((ℕ × List (List Bool)) × List (List ℕ)) × ℕ ↦ s.1.1.1)
        (encPair encA encUnary) encUnary :=
      cpt_congr ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) (fun _ ↦ rfl)
    exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
      (ComputableInPolyTime.unary_range' hm)
  have hm : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × List (List ℕ) ↦ q.1.1) encA encUnary :=
    cpt_congr ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)) (fun _ ↦ rfl)
  exact cpt_congr (ComputableInPolyTime.mapWith hrow ComputableInPolyTime.id'
    (ComputableInPolyTime.unary_range' hm)) (fun _ ↦ rfl)

private def distTableInv (m : ℕ) (D : List (List ℕ)) : Prop :=
  D.length = m ∧ ∀ row ∈ D, row.length = m ∧ ∀ v ∈ row, v ≤ m

private lemma distTableInv_init (m : ℕ) : distTableInv m (distInit m) := by
  refine ⟨by simp [distInit], fun row hrow ↦ ?_⟩
  simp only [distInit, List.mem_map, List.mem_range] at hrow
  rcases hrow with ⟨u, _, rfl⟩
  refine ⟨by simp, fun v hv ↦ ?_⟩
  simp only [List.mem_map, List.mem_range] at hv
  rcases hv with ⟨w, _, rfl⟩
  split_ifs <;> omega

private lemma distTableInv_step (p : ℕ × List (List Bool)) (D : List (List ℕ))
    (hD : distTableInv p.1 D) : distTableInv p.1 (distStep p D) := by
  refine ⟨by simp [distStep], fun row hrow ↦ ?_⟩
  simp only [distStep, List.mem_map, List.mem_range] at hrow
  rcases hrow with ⟨u, _, rfl⟩
  refine ⟨by simp, fun val hval ↦ ?_⟩
  simp only [List.mem_map, List.mem_range] at hval
  rcases hval with ⟨v, _, rfl⟩
  have hinit_le : getD2Nat D u v p.1 ≤ p.1 := by
    dsimp only [getD2Nat]
    by_cases hu : u < D.length
    · rw [getD_list_eq_getElem D u hu]
      by_cases hv : v < D[u].length
      · rw [getD_nat_eq_getElem _ v p.1 hv]
        exact (hD.2 _ (List.getElem_mem hu)).2 _ (List.getElem_mem hv)
      · simp [List.getD, hv]
    · simp [List.getD, hu]
  have hfold_le : ∀ (l : List ℕ) (acc : ℕ), acc ≤ p.1 →
      l.foldl (distRelax ((p, D), (u, v))) acc ≤ p.1 := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons w t ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      refine ih _ ?_
      dsimp only [distRelax]
      split_ifs
      · exact (Nat.min_le_left _ _).trans hacc
      · exact hacc
  exact hfold_le _ _ hinit_le

/-- `distTable` is computable in polynomial time. -/
theorem computableInPolyTime_distTable :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ distTable p.1 p.2)
      (encPair encUnary encAdjMat) (encList (encList encUnary)) := by
  let encIn := encPair encUnary encAdjMat
  have hm : ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ p.1) encIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hinit : ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ distInit p.1)
      encIn (encList (encList encUnary)) :=
    cpt_congr (computableInPolyTime_distInit.comp hm) (fun _ ↦ rfl)
  let sizeFn : ℕ × List (List Bool) → ℕ :=
    fun p ↦ p.1 * (2 * (p.1 * (2 * p.1 + 1)) + 1)
  have hsize_comp : ComputableInPolyTime sizeFn encIn encUnary := by
    have h2m1 := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hm)
      (ComputableInPolyTime.const 1)
    have hinner := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.unary_mul' hm h2m1))
      (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.unary_mul' hm hinner
  exact (ComputableInPolyTime.iterateWith_spec
    (par := fun p ↦ p) (count := fun p ↦ p.1) (init := fun p ↦ distInit p.1) (step := distStep)
    ComputableInPolyTime.id' hm hinit computableInPolyTime_distStep
    (fun p _ D ↦ distTableInv p.1 D)
    (fun p ↦ distTableInv_init p.1)
    (fun p _ D _ hinv ↦ distTableInv_step p D hinv)
    hsize_comp.polyBounded
    (fun p _ D _ hinv ↦ length_encList_table_le hinv.1 hinv.2)).1

private lemma getD2Nat_distStep {m : ℕ} {mat : List (List Bool)} {D : List (List ℕ)}
    {u v : Fin m} :
    getD2Nat (distStep (m, mat) D) u.1 v.1 m =
      (List.range m).foldl (distRelax (((m, mat), D), (u.1, v.1))) (getD2Nat D u.1 v.1 m) := by
  dsimp only [getD2Nat, distStep]
  rw [getD_list_eq_getElem _ u.1 (by simp [u.2])]
  simp only [List.getElem_map, List.getElem_range]
  rw [getD_nat_eq_getElem _ v.1 m (by simp [v.2])]
  simp only [List.getElem_map, List.getElem_range]

private lemma foldl_distRelax_le_init {p : ((ℕ × List (List Bool)) × List (List ℕ)) × (ℕ × ℕ)}
    (l : List ℕ) (acc : ℕ) : l.foldl (distRelax p) acc ≤ acc := by
  induction l generalizing acc with
  | nil => exact le_rfl
  | cons w t ih =>
    simp only [List.foldl_cons]
    refine (ih _).trans ?_
    dsimp only [distRelax]
    split_ifs
    · exact Nat.min_le_left _ _
    · exact le_rfl

private lemma foldl_distRelax_le_mem {m : ℕ} {mat : List (List Bool)} {D : List (List ℕ)}
    {u v w : ℕ} (l : List ℕ) (acc : ℕ) (hw : w ∈ l) (hadj : getD2Bool mat u w = true) :
    l.foldl (distRelax (((m, mat), D), (u, v))) acc ≤ getD2Nat D w v m + 1 := by
  induction l generalizing acc with
  | nil => cases hw
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hw with rfl | hwt
    · refine (foldl_distRelax_le_init t _).trans ?_
      simp only [distRelax, hadj, ↓reduceIte]
      exact Nat.min_le_right _ _
    · exact ih _ hwt

private lemma foldl_distRelax_cases {m : ℕ} {mat : List (List Bool)} {D : List (List ℕ)}
    {u v : ℕ} (l : List ℕ) (acc : ℕ) :
    l.foldl (distRelax (((m, mat), D), (u, v))) acc = acc ∨
      ∃ w ∈ l, getD2Bool mat u w = true ∧
        l.foldl (distRelax (((m, mat), D), (u, v))) acc = getD2Nat D w v m + 1 := by
  induction l generalizing acc with
  | nil => left; rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases ih (distRelax (((m, mat), D), (u, v)) acc a) with h1 | ⟨w, hw, hadj, hval⟩
    · rw [h1]
      dsimp only [distRelax]
      split_ifs with ha
      · rcases le_total acc (getD2Nat D a v m + 1) with hle | hle
        · left; exact Nat.min_eq_left hle
        · right; exact ⟨a, List.mem_cons_self, ha, Nat.min_eq_right hle⟩
      · left; rfl
    · right; exact ⟨w, List.mem_cons_of_mem _ hw, hadj, hval⟩

/-- Exact graph-distance and reachability specification of `distTable m mat` for any symmetric
loopless adjacency matrix `mat`:
1. `getD2Nat (distTable m mat) u v m ≤ m`,
2. `getD2Nat (distTable m mat) u v m < m ↔ (adjGraph m mat).Reachable u v`, and
3. whenever `(adjGraph m mat).Reachable u v`,
   `getD2Nat (distTable m mat) u v m = (adjGraph m mat).dist u v`. -/
theorem distTable_spec {m : ℕ} {mat : List (List Bool)}
    (hsymm : ∀ u v : Fin m, getD2Bool mat u.1 v.1 = getD2Bool mat v.1 u.1)
    (hloop : ∀ u : Fin m, getD2Bool mat u.1 u.1 = false) (u v : Fin m) :
    getD2Nat (distTable m mat) u.1 v.1 m ≤ m ∧
      (getD2Nat (distTable m mat) u.1 v.1 m < m ↔ (adjGraph m mat).Reachable u v) ∧
      ((adjGraph m mat).Reachable u v →
        getD2Nat (distTable m mat) u.1 v.1 m = (adjGraph m mat).dist u v) := by
  let G := adjGraph m mat
  have hadj_iff : ∀ a b : Fin m, G.Adj a b ↔ getD2Bool mat a.1 b.1 = true := by
    intro a b
    constructor
    · rintro ⟨-, h1 | h2⟩
      · exact h1
      · rwa [hsymm a b]
    · intro hab
      refine ⟨?_, Or.inl hab⟩
      rintro rfl
      rw [hloop a] at hab
      exact Bool.false_ne_true hab
  let stepD : ℕ → List (List ℕ) := fun k ↦ (distStep (m, mat))^[k] (distInit m)
  have hinv : ∀ k, distTableInv m (stepD k) := by
    intro k
    induction k with
    | zero => exact distTableInv_init m
    | succ k ih =>
      simp only [stepD, Function.iterate_succ_apply']
      exact distTableInv_step (m, mat) (stepD k) ih
  have hle_m : ∀ k (a b : Fin m), getD2Nat (stepD k) a.1 b.1 m ≤ m := by
    intro k a b
    have hk := hinv k
    dsimp only [getD2Nat]
    have ha_len : a.1 < (stepD k).length := by rw [hk.1]; exact a.2
    rw [getD_list_eq_getElem _ a.1 ha_len]
    have hrow := hk.2 _ (List.getElem_mem ha_len)
    have hb_len : b.1 < (stepD k)[a.1].length := by rw [hrow.1]; exact b.2
    rw [getD_nat_eq_getElem _ b.1 m hb_len]
    exact hrow.2 _ (List.getElem_mem hb_len)
  have hstep_eq : ∀ k, stepD (k + 1) = distStep (m, mat) (stepD k) := fun k ↦
    Function.iterate_succ_apply' (distStep (m, mat)) k (distInit m)
  have hmono : ∀ k (a b : Fin m),
      getD2Nat (stepD (k + 1)) a.1 b.1 m ≤ getD2Nat (stepD k) a.1 b.1 m := by
    intro k a b
    rw [hstep_eq, getD2Nat_distStep]
    exact foldl_distRelax_le_init _ _
  have hmono_le : ∀ {k₁ k₂} (a b : Fin m), k₁ ≤ k₂ →
      getD2Nat (stepD k₂) a.1 b.1 m ≤ getD2Nat (stepD k₁) a.1 b.1 m := by
    intro k₁ k₂ a b hle
    induction hle with
    | refl => exact le_rfl
    | step _ ih => exact (hmono _ a b).trans ih
  have hwalk_le : ∀ {a b : Fin m} (p : G.Walk a b),
      getD2Nat (stepD p.length) a.1 b.1 m ≤ p.length := by
    intro a b p
    induction p with
    | @nil a =>
      simp only [Walk.length_nil, stepD, Function.iterate_zero, id_eq, getD2Nat, distInit]
      rw [getD_list_eq_getElem _ a.1 (by simp [a.2])]
      simp only [List.getElem_map, List.getElem_range]
      rw [getD_nat_eq_getElem _ a.1 m (by simp [a.2])]
      simp
    | @cons a w b haw q ih =>
      rw [Walk.length_cons, hstep_eq, getD2Nat_distStep]
      have h1 := foldl_distRelax_le_mem (m := m) (mat := mat) (D := stepD q.length)
        (u := a.1) (v := b.1) (w := w.1) (List.range m) (getD2Nat (stepD q.length) a.1 b.1 m)
        (List.mem_range.mpr w.2) ((hadj_iff a w).mp haw)
      omega
  have hlb : ∀ k (a b : Fin m), getD2Nat (stepD k) a.1 b.1 m < m →
      G.Reachable a b ∧ G.dist a b ≤ getD2Nat (stepD k) a.1 b.1 m := by
    intro k
    induction k with
    | zero =>
      intro a b hlt
      simp only [stepD, Function.iterate_zero, id_eq, getD2Nat, distInit] at hlt ⊢
      rw [getD_list_eq_getElem _ a.1 (by simp [a.2])] at hlt ⊢
      simp only [List.getElem_map, List.getElem_range] at hlt ⊢
      rw [getD_nat_eq_getElem _ b.1 m (by simp [b.2])] at hlt ⊢
      simp only [List.getElem_map, List.getElem_range, beq_iff_eq] at hlt ⊢
      by_cases hab : a.1 = b.1
      · have heq : a = b := Fin.ext hab
        subst heq
        simp
      · simp [hab] at hlt
    | succ k ih =>
      intro a b hlt
      rw [hstep_eq, getD2Nat_distStep] at hlt ⊢
      rcases foldl_distRelax_cases (m := m) (mat := mat) (D := stepD k) (u := a.1) (v := b.1)
          (List.range m) (getD2Nat (stepD k) a.1 b.1 m) with hstay | ⟨w, hw, hadj, hupd⟩
      · rw [hstay] at hlt ⊢
        exact ih a b hlt
      · rw [hupd] at hlt ⊢
        have hw_lt : w < m := List.mem_range.mp hw
        let wf : Fin m := ⟨w, hw_lt⟩
        have haw : G.Adj a wf := (hadj_iff a wf).mpr hadj
        obtain ⟨hreach_wb, hdist_wb⟩ := ih wf b (by dsimp only [wf]; omega)
        refine ⟨haw.reachable.trans hreach_wb, ?_⟩
        obtain ⟨q, hq⟩ := hreach_wb.exists_walk_length_eq_dist
        have hle_ab : G.dist a b ≤ (Walk.cons haw q).length := G.dist_le (Walk.cons haw q)
        rw [Walk.length_cons, hq] at hle_ab
        dsimp only [wf] at hdist_wb hle_ab
        omega
  have hreach_lt : G.Reachable u v → G.dist u v < m := by
    intro hreach
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    have hpath := p.toPath
    have hle1 : G.dist u v ≤ hpath.1.length := G.dist_le hpath.1
    have hnd : hpath.1.support.Nodup := hpath.2.support_nodup
    have hcard : hpath.1.support.length ≤ Fintype.card (Fin m) := hnd.length_le_card
    rw [Walk.length_support, Fintype.card_fin] at hcard
    omega
  refine ⟨hle_m m u v, ⟨fun hlt ↦ (hlb m u v hlt).1, fun hreach ↦ ?_⟩, fun hreach ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    have hlt : p.length < m := hp.symm ▸ hreach_lt hreach
    have h1 : getD2Nat (distTable m mat) u.1 v.1 m ≤ getD2Nat (stepD p.length) u.1 v.1 m :=
      hmono_le u v hlt.le
    exact (h1.trans (hwalk_le p)).trans_lt hlt
  · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    have hlt : p.length < m := hp.symm ▸ hreach_lt hreach
    have hup : getD2Nat (distTable m mat) u.1 v.1 m ≤ G.dist u v :=
      ((hmono_le u v hlt.le).trans (hwalk_le p)).trans_eq hp
    have hdn : G.dist u v ≤ getD2Nat (distTable m mat) u.1 v.1 m :=
      (hlb m u v (hup.trans_lt (hreach_lt hreach))).2
    exact le_antisymm hup hdn

/-- On any valid binary phylogenetic tree matrix `mat`, `distTable (2 * n - 2) mat` computes the
exact tree graph distance `(phyloOfAdjMat n mat h).graph.dist u v`. -/
theorem distTable_eq_dist {n : ℕ} {mat : List (List Bool)} (h : ValidAdjMat n mat)
    (u v : Fin (2 * n - 2)) :
    getD2Nat (distTable (2 * n - 2) mat) u.1 v.1 (2 * n - 2) =
      (phyloOfAdjMat n mat h).graph.dist u v :=
  (distTable_spec h.symm h.loopless u v).2.2 ((phyloOfAdjMat n mat h).isTree.connected u v)

end

end Papers.arxiv_2409_08440
