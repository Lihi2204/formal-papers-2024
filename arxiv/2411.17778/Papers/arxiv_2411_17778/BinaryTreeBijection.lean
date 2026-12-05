module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Ulfarsson, "BiSC: An algorithm for
   discovering generalized permutation patterns", arXiv:2411.17778,
   https://arxiv.org/abs/2411.17778v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17778.BiSC
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree

/-!
# Bijection Between `231`-Avoiding Permutations and Binary Trees

Formalization in Lean under standard Lean axioms of the canonical bijection between
`231`-avoiding permutations and binary trees used in Section 2.2 ("Forbidden tree patterns") of
Ulfarsson's `BiSC` paper (`arXiv:2411.17778v1`), together with structural subtree-embedding APIs
for `BinaryTreeWilf.lean`.

## Main declarations

- **Forward & inverse maps**: `treeToOneLine`, `treeFinList`, `treeToFinPerm`, `maxPos`,
  `leftSplitEmb`, `rightSplitEmb`, `finPermToTree`.
- **Subtree embedding & value bounds**: `val_lt_left_of_lt`, `left_le_and_lt_root_of_gt`,
  `val_lt_root_of_ne`, `ne_numNodes_of_perm_lt`, `nodeRootIdx`, `nodeLeftEmb`, `nodeRightEmb`,
  `mkLeftIdx`, `mkRightIdx`, `subpermAt_nodeLeftEmb`, `subpermAt_nodeRightEmb`,
  `perm_nodeLeftEmb_lt_iff`, `perm_nodeRightEmb_lt_iff`, `mkRightIdx_lt`, `perm_mkLeftIdx_lt`,
  `perm_mkRightIdx_lt`.
- **Bijection & Catalan enumeration**: `avoidsClassical_treeToFinPerm`,
  `finPermToTree_treeToFinPerm`, `treeToFinPerm_finPermToTree`, `avoids231EquivBinaryTree`,
  `card_permsOfLen_avoidsClassical_perm231`.

## Source correspondence

Corresponds to `bisc_subm.tex` (`arXiv:2411.17778v1`), Section 2.2
("Forbidden tree patterns", lines 578–584): the classical bijection between `Av(231)_n` and
`n`-node binary trees (`avoids231EquivBinaryTree`, `card_permsOfLen_avoidsClassical_perm231`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_17778

open scoped BinaryTree

/-! ### 1. Bijection Between `231`-Avoiding Permutations and Binary Trees -/

/-- Canonical recursive 0-based one-line word (`0 .. T.numNodes - 1`) of a binary tree `T`, placing
all values of the left subtree below all shifted values of the right subtree and the maximum value
`L.numNodes + R.numNodes` at the root position `L.numNodes`. -/
@[expose] def treeToOneLine : BinaryTree Unit → List ℕ
  | .nil => []
  | .node () L R =>
    treeToOneLine L ++ [L.numNodes + R.numNodes] ++ (treeToOneLine R).map (· + L.numNodes)

@[simp] theorem treeToOneLine_nil : treeToOneLine .nil = [] := rfl
@[simp] theorem treeToOneLine_node (L R : BinaryTree Unit) :
    treeToOneLine (L △ R) =
      treeToOneLine L ++ [L.numNodes + R.numNodes] ++ (treeToOneLine R).map (· + L.numNodes) := rfl

@[simp] theorem length_treeToOneLine (T : BinaryTree Unit) :
    (treeToOneLine T).length = T.numNodes := by
  induction T using BinaryTree.unitRecOn with
  | base => rfl
  | ind L R ihL ihR => simp [ihL, ihR]; omega

/-- Every entry of `treeToOneLine T` is strictly less than `T.numNodes`. -/
theorem mem_treeToOneLine_lt {T : BinaryTree Unit} {x : ℕ} (hx : x ∈ treeToOneLine T) :
    x < T.numNodes := by
  induction T using BinaryTree.unitRecOn generalizing x with
  | base => simp at hx
  | ind L R ihL ihR =>
    simp only [treeToOneLine_node, List.mem_append, List.mem_singleton, List.mem_map] at hx
    change x < L.numNodes + R.numNodes + 1
    rcases hx with (hxL | rfl) | ⟨y, hyR, rfl⟩ <;>
      [have := ihL hxL; skip; have := ihR hyR] <;> omega

/-- `treeToOneLine T` contains `x` if and only if `x < T.numNodes`. -/
theorem mem_treeToOneLine_iff {T : BinaryTree Unit} {x : ℕ} :
    x ∈ treeToOneLine T ↔ x < T.numNodes := by
  refine ⟨mem_treeToOneLine_lt, ?_⟩
  induction T using BinaryTree.unitRecOn generalizing x with
  | base => simp
  | ind L R ihL ihR =>
    intro hx; change x < L.numNodes + R.numNodes + 1 at hx
    simp only [treeToOneLine_node, List.mem_append, List.mem_singleton, List.mem_map]
    by_cases hxL : x < L.numNodes; · exact Or.inl (Or.inl (ihL hxL))
    · by_cases hxMax : x = L.numNodes + R.numNodes; · exact Or.inl (Or.inr hxMax)
      · exact Or.inr ⟨x - L.numNodes, ihR (by omega), by omega⟩

/-- `treeToOneLine T` is duplicate-free. -/
theorem nodup_treeToOneLine (T : BinaryTree Unit) : (treeToOneLine T).Nodup := by
  induction T using BinaryTree.unitRecOn with
  | base => exact List.nodup_nil
  | ind L R ihL ihR =>
    rw [treeToOneLine_node, List.nodup_append]
    refine ⟨List.nodup_append.mpr ⟨ihL, List.nodup_singleton _, fun x hxL y hy ↦ ?_⟩,
      ihR.map (add_left_injective L.numNodes), fun x hx y hy ↦ ?_⟩
    · rw [List.mem_singleton] at hy; subst hy; have := mem_treeToOneLine_lt hxL; omega
    · rcases List.mem_map.mp hy with ⟨z, hzR, rfl⟩; have := mem_treeToOneLine_lt hzR
      rcases List.mem_append.mp hx with hxL | hxM
      · have := mem_treeToOneLine_lt hxL; omega
      · rw [List.mem_singleton] at hxM; subst hxM; omega

/-- Entry list of `treeToOneLine T` bundled in `Fin T.numNodes`. -/
@[expose] def treeFinList (T : BinaryTree Unit) : List (Fin T.numNodes) :=
  (treeToOneLine T).attach.map fun ⟨x, hx⟩ ↦ ⟨x, mem_treeToOneLine_lt hx⟩

/-- Length of `treeFinList T`. -/
theorem length_treeFinList (T : BinaryTree Unit) : (treeFinList T).length = T.numNodes := by
  simp [treeFinList]

/-- `treeFinList T` is duplicate-free. -/
theorem nodup_treeFinList (T : BinaryTree Unit) : (treeFinList T).Nodup :=
  ((nodup_treeToOneLine T).attach).map fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Fin.mk.inj h)

/-- Convert a binary tree `T : BinaryTree Unit` into its corresponding `231`-avoiding `FinPerm`
of length `T.numNodes`. -/
@[expose] def treeToFinPerm (T : BinaryTree Unit) : FinPerm :=
  FinPerm.ofFinList (treeFinList T) (length_treeFinList T) (nodup_treeFinList T)

@[simp] theorem len_treeToFinPerm (T : BinaryTree Unit) : (treeToFinPerm T).len = T.numNodes := rfl
@[simp] theorem treeToFinPerm_nil : treeToFinPerm .nil = epsilon :=
  eq_epsilon_iff_len_eq_zero.mpr rfl

/-- Pointwise 0-based value of `(treeToFinPerm T).perm` via `treeToOneLine T`. -/
theorem val_perm_treeToFinPerm (T : BinaryTree Unit) (i : Fin (treeToFinPerm T).len) :
    ((treeToFinPerm T).perm i).val = (treeToOneLine T)[i.val]'(i.isLt.trans_eq
      ((len_treeToFinPerm T).trans (length_treeToOneLine T).symm)) := by
  change ((treeFinList T)[i.val]'(i.isLt.trans_eq
    ((len_treeToFinPerm T).trans (length_treeFinList T).symm))).val = _; simp [treeFinList]

/-- Values of `treeToFinPerm (L △ R)` in the left block `i.val < L.numNodes`. -/
theorem val_perm_treeToFinPerm_left (L R : BinaryTree Unit) {i : Fin (treeToFinPerm (L △ R)).len}
    (hi : i.val < L.numNodes) :
    ((treeToFinPerm (L △ R)).perm i).val =
      ((treeToFinPerm L).perm ⟨i.val, hi.trans_eq (len_treeToFinPerm L).symm⟩).val := by
  rw [val_perm_treeToFinPerm, val_perm_treeToFinPerm]; simp only [treeToOneLine_node]
  have hi1 : i.val < (treeToOneLine L).length := hi.trans_eq (length_treeToOneLine L).symm
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi1]

/-- Value of `treeToFinPerm (L △ R)` at the root index `i.val = L.numNodes`. -/
theorem val_perm_treeToFinPerm_root (L R : BinaryTree Unit) {i : Fin (treeToFinPerm (L △ R)).len}
    (hi : i.val = L.numNodes) :
    ((treeToFinPerm (L △ R)).perm i).val = L.numNodes + R.numNodes := by
  rw [val_perm_treeToFinPerm]; simp only [treeToOneLine_node]; have hlenL := length_treeToOneLine L
  rw [List.getElem_append_left (by simp [hlenL, hi]), List.getElem_append_right (by omega)]
  simp [hlenL, hi]

/-- Values of `treeToFinPerm (L △ R)` in the right block `L.numNodes < i.val`. -/
theorem val_perm_treeToFinPerm_right (L R : BinaryTree Unit) {i : Fin (treeToFinPerm (L △ R)).len}
    (hi : L.numNodes < i.val) :
    ((treeToFinPerm (L △ R)).perm i).val = ((treeToFinPerm R).perm ⟨i.val - (L.numNodes + 1), by
      have hlt := i.isLt; simp only [len_treeToFinPerm, BinaryTree.numNodes] at hlt ⊢; omega⟩).val +
        L.numNodes := by
  rw [val_perm_treeToFinPerm, val_perm_treeToFinPerm]; simp only [treeToOneLine_node]
  have hlenL := length_treeToOneLine L
  rw [List.getElem_append_right (by simp [hlenL]; omega), List.getElem_map]; congr 2; simp [hlenL]

/-- Entries in the left subtree block of `treeToFinPerm (L △ R)` have values `< L.numNodes`. -/
theorem val_lt_left_of_lt (L R : BinaryTree Unit) {i : Fin (treeToFinPerm (L △ R)).len}
    (hi : i.val < L.numNodes) : ((treeToFinPerm (L △ R)).perm i).val < L.numNodes := by
  rw [val_perm_treeToFinPerm_left L R hi]
  exact ((treeToFinPerm L).perm ⟨i.val, hi.trans_eq (len_treeToFinPerm L).symm⟩).isLt.trans_eq
    (len_treeToFinPerm L)

/-- Entries in the right subtree block of `treeToFinPerm (L △ R)` have values in
`[L.numNodes, L.numNodes + R.numNodes)`. -/
theorem left_le_and_lt_root_of_gt (L R : BinaryTree Unit)
    {i : Fin (treeToFinPerm (L △ R)).len} (hi : L.numNodes < i.val) :
    L.numNodes ≤ ((treeToFinPerm (L △ R)).perm i).val ∧
      ((treeToFinPerm (L △ R)).perm i).val < L.numNodes + R.numNodes := by
  rw [val_perm_treeToFinPerm_right L R hi]
  let jR : Fin (treeToFinPerm R).len := ⟨i.val - (L.numNodes + 1), by
    have := i.isLt; simp only [len_treeToFinPerm, BinaryTree.numNodes] at this ⊢; omega⟩
  have := ((treeToFinPerm R).perm jR).isLt.trans_eq (len_treeToFinPerm R)
  change L.numNodes ≤ ((treeToFinPerm R).perm jR).val + L.numNodes ∧
    ((treeToFinPerm R).perm jR).val + L.numNodes < L.numNodes + R.numNodes; omega

/-- Every non-root index `i ≠ L.numNodes` of `treeToFinPerm (L △ R)` has value
`< L.numNodes + R.numNodes`. -/
theorem val_lt_root_of_ne (L R : BinaryTree Unit) {i : Fin (treeToFinPerm (L △ R)).len}
    (hi : i.val ≠ L.numNodes) :
    ((treeToFinPerm (L △ R)).perm i).val < L.numNodes + R.numNodes := by
  rcases lt_trichotomy i.val L.numNodes with hlt | hEq | hgt
  · have := val_lt_left_of_lt L R hlt; omega
  · exact absurd hEq hi
  · exact (left_le_and_lt_root_of_gt L R hgt).2

/-- If the value at `x` is strictly less than the value at `y` in `treeToFinPerm (L △ R)`, then
`x` is not the root index `L.numNodes`. -/
theorem ne_numNodes_of_perm_lt {L R : BinaryTree Unit}
    {x y : Fin (treeToFinPerm (L △ R)).len}
    (h : (treeToFinPerm (L △ R)).perm x < (treeToFinPerm (L △ R)).perm y) :
    x.val ≠ L.numNodes := fun hEq ↦ by
  have := val_perm_treeToFinPerm_root L R hEq
  have hlt := ((treeToFinPerm (L △ R)).perm y).isLt
  simp only [len_treeToFinPerm, BinaryTree.numNodes] at hlt
  exact absurd (Fin.lt_def.mp h) (by omega)

/-- The root index `L.numNodes` in `Fin (treeToFinPerm (L △ R)).len`. -/
@[expose] def nodeRootIdx (L R : BinaryTree Unit) : Fin (treeToFinPerm (L △ R)).len :=
  ⟨L.numNodes, by simp only [len_treeToFinPerm, BinaryTree.numNodes]; omega⟩

/-- Canonical order embedding of the left subtree positions into `treeToFinPerm (L △ R)`. -/
@[expose] def nodeLeftEmb (L R : BinaryTree Unit) :
    Fin (treeToFinPerm L).len ↪o Fin (treeToFinPerm (L △ R)).len :=
  OrderEmbedding.ofStrictMono (fun i ↦ ⟨i.val, by
    have := i.isLt; simp only [len_treeToFinPerm, BinaryTree.numNodes] at this ⊢; omega⟩)
    fun _ _ h ↦ h

/-- Canonical order embedding of the right subtree positions into `treeToFinPerm (L △ R)`. -/
@[expose] def nodeRightEmb (L R : BinaryTree Unit) :
    Fin (treeToFinPerm R).len ↪o Fin (treeToFinPerm (L △ R)).len :=
  OrderEmbedding.ofStrictMono (fun j ↦ ⟨L.numNodes + 1 + j.val, by
    have := j.isLt; simp only [len_treeToFinPerm, BinaryTree.numNodes] at this ⊢; omega⟩)
    fun _ _ h ↦ by change L.numNodes + 1 + _ < L.numNodes + 1 + _; omega

/-- Project an index `x < L.numNodes` into `Fin (treeToFinPerm L).len`. -/
@[expose] def mkLeftIdx (L R : BinaryTree Unit) {x : Fin (treeToFinPerm (L △ R)).len}
    (hx : x.val < L.numNodes) : Fin (treeToFinPerm L).len :=
  ⟨x.val, hx.trans_eq (len_treeToFinPerm L).symm⟩

/-- Project an index `L.numNodes < x` into `Fin (treeToFinPerm R).len`. -/
@[expose] def mkRightIdx (L R : BinaryTree Unit) {x : Fin (treeToFinPerm (L △ R)).len}
    (hx : L.numNodes < x.val) : Fin (treeToFinPerm R).len :=
  ⟨x.val - (L.numNodes + 1), by
    have := x.isLt; simp only [len_treeToFinPerm, BinaryTree.numNodes] at this ⊢; omega⟩

private lemma nodeLeftEmb_mkLeftIdx (L R : BinaryTree Unit)
    {x : Fin (treeToFinPerm (L △ R)).len} (hx : x.val < L.numNodes) :
    nodeLeftEmb L R (mkLeftIdx L R hx) = x := Fin.ext rfl

/-- `nodeRightEmb L R` is left-inverse to `mkRightIdx L R`. -/
theorem nodeRightEmb_mkRightIdx (L R : BinaryTree Unit)
    {x : Fin (treeToFinPerm (L △ R)).len} (hx : L.numNodes < x.val) :
    nodeRightEmb L R (mkRightIdx L R hx) = x :=
  Fin.ext (by change L.numNodes + 1 + (x.val - (L.numNodes + 1)) = x.val; omega)

/-- The subpermutation of `treeToFinPerm (L △ R)` along `nodeLeftEmb L R` is `treeToFinPerm L`. -/
theorem subpermAt_nodeLeftEmb (L R : BinaryTree Unit) :
    (treeToFinPerm (L △ R)).subpermAt (nodeLeftEmb L R) = treeToFinPerm L := by
  refine (flattenTuple_eq_of_isOrderIsomorphic
    ((treeToFinPerm (L △ R)).perm.injective.comp (nodeLeftEmb L R).injective) rfl fun i j ↦ ?_).symm
  change ((treeToFinPerm L).perm i).val < ((treeToFinPerm L).perm j).val ↔
    ((treeToFinPerm (L △ R)).perm (nodeLeftEmb L R i)).val <
      ((treeToFinPerm (L △ R)).perm (nodeLeftEmb L R j)).val
  rw [val_perm_treeToFinPerm_left L R (i.isLt.trans_eq (len_treeToFinPerm L)),
      val_perm_treeToFinPerm_left L R (j.isLt.trans_eq (len_treeToFinPerm L))]; rfl

/-- The subpermutation of `treeToFinPerm (L △ R)` along `nodeRightEmb L R` is
`treeToFinPerm R`. -/
theorem subpermAt_nodeRightEmb (L R : BinaryTree Unit) :
    (treeToFinPerm (L △ R)).subpermAt (nodeRightEmb L R) = treeToFinPerm R := by
  refine (flattenTuple_eq_of_isOrderIsomorphic
    ((treeToFinPerm (L △ R)).perm.injective.comp (nodeRightEmb L R).injective) rfl fun i j ↦
      ?_).symm
  have hgt : ∀ k, L.numNodes < (nodeRightEmb L R k).val := fun k ↦ by
    change L.numNodes < L.numNodes + 1 + k.val; omega
  have hmk : ∀ k, mkRightIdx L R (hgt k) = k := fun k ↦
    Fin.ext (by change (L.numNodes + 1 + k.val) - (L.numNodes + 1) = k.val; omega)
  change ((treeToFinPerm R).perm i).val < ((treeToFinPerm R).perm j).val ↔
    ((treeToFinPerm (L △ R)).perm (nodeRightEmb L R i)).val <
      ((treeToFinPerm (L △ R)).perm (nodeRightEmb L R j)).val
  rw [val_perm_treeToFinPerm_right L R (hgt i), val_perm_treeToFinPerm_right L R (hgt j)]
  change _ ↔ ((treeToFinPerm R).perm (mkRightIdx L R (hgt i))).val + L.numNodes <
    ((treeToFinPerm R).perm (mkRightIdx L R (hgt j))).val + L.numNodes
  rw [hmk i, hmk j]; exact Nat.add_lt_add_iff_right.symm

/-- Order-comparison preservation under `nodeLeftEmb L R`. -/
theorem perm_nodeLeftEmb_lt_iff (L R : BinaryTree Unit) (a b : Fin (treeToFinPerm L).len) :
    (treeToFinPerm (L △ R)).perm (nodeLeftEmb L R a) <
      (treeToFinPerm (L △ R)).perm (nodeLeftEmb L R b) ↔
    (treeToFinPerm L).perm a < (treeToFinPerm L).perm b :=
  isOrderIsomorphic_of_subpermAt_eq (nodeLeftEmb L R) (subpermAt_nodeLeftEmb L R) a b

/-- Order-comparison preservation under `nodeRightEmb L R`. -/
theorem perm_nodeRightEmb_lt_iff (L R : BinaryTree Unit) (a b : Fin (treeToFinPerm R).len) :
    (treeToFinPerm (L △ R)).perm (nodeRightEmb L R a) <
      (treeToFinPerm (L △ R)).perm (nodeRightEmb L R b) ↔
    (treeToFinPerm R).perm a < (treeToFinPerm R).perm b :=
  isOrderIsomorphic_of_subpermAt_eq (nodeRightEmb L R) (subpermAt_nodeRightEmb L R) a b

/-- Strict monotonicity of `mkRightIdx L R`. -/
theorem mkRightIdx_lt {L R : BinaryTree Unit} {x y : Fin (treeToFinPerm (L △ R)).len}
    (hx : L.numNodes < x.val) (hy : L.numNodes < y.val) (h : x < y) :
    mkRightIdx L R hx < mkRightIdx L R hy := (nodeRightEmb L R).lt_iff_lt.mp <| by
  rw [nodeRightEmb_mkRightIdx, nodeRightEmb_mkRightIdx]; exact h

/-- Projection of value inequalities to the left subtree along `mkLeftIdx`. -/
theorem perm_mkLeftIdx_lt {L R : BinaryTree Unit} {x y : Fin (treeToFinPerm (L △ R)).len}
    (hx : x.val < L.numNodes) (hy : y.val < L.numNodes)
    (h : (treeToFinPerm (L △ R)).perm x < (treeToFinPerm (L △ R)).perm y) :
    (treeToFinPerm L).perm (mkLeftIdx L R hx) < (treeToFinPerm L).perm (mkLeftIdx L R hy) :=
  (perm_nodeLeftEmb_lt_iff L R _ _).mp
    (by rw [nodeLeftEmb_mkLeftIdx, nodeLeftEmb_mkLeftIdx]; exact h)

/-- Projection of value inequalities to the right subtree along `mkRightIdx`. -/
theorem perm_mkRightIdx_lt {L R : BinaryTree Unit} {x y : Fin (treeToFinPerm (L △ R)).len}
    (hx : L.numNodes < x.val) (hy : L.numNodes < y.val)
    (h : (treeToFinPerm (L △ R)).perm x < (treeToFinPerm (L △ R)).perm y) :
    (treeToFinPerm R).perm (mkRightIdx L R hx) < (treeToFinPerm R).perm (mkRightIdx L R hy) :=
  (perm_nodeRightEmb_lt_iff L R _ _).mp
    (by rw [nodeRightEmb_mkRightIdx, nodeRightEmb_mkRightIdx]; exact h)

private lemma subpermAt_of_subpermAt_eq {π p : FinPerm} {k : ℕ} (f : Fin p.len ↪o Fin π.len)
    (hf : π.subpermAt f = p) (d : Fin k ↪o Fin p.len) : p.subpermAt d = π.subpermAt (d.trans f) :=
  flattenTuple_eq_of_isOrderIsomorphic (π.perm.injective.comp (d.trans f).injective) rfl
    fun r₁ r₂ ↦ (isOrderIsomorphic_subpermAt p d r₁ r₂).trans
      ((isOrderIsomorphic_of_subpermAt_eq f hf (d r₁) (d r₂)).symm)

/-- Every permutation `treeToFinPerm T` avoids `231`. -/
theorem avoidsClassical_treeToFinPerm (T : BinaryTree Unit) :
    AvoidsClassical (treeToFinPerm T) perm231 := by
  induction T using BinaryTree.unitRecOn with
  | base => rw [avoidsClassical_iff]; intro hc; have hle := hc.len_le; simp at hle
  | ind L R ihL ihR =>
    rw [avoidsClassical_iff, containsClassical_def]; rintro ⟨e, hsub⟩
    let r0 : Fin perm231.len := ⟨0, by decide⟩; let r1 : Fin perm231.len := ⟨1, by decide⟩
    let r2 : Fin perm231.len := ⟨2, by decide⟩; have h := isOrderIsomorphic_of_subpermAt_eq e hsub
    have hv20 : ((treeToFinPerm (L △ R)).perm (e r2)).val <
        ((treeToFinPerm (L △ R)).perm (e r0)).val := (h r2 r0).mpr (by decide)
    have hv01 : ((treeToFinPerm (L △ R)).perm (e r0)).val <
        ((treeToFinPerm (L △ R)).perm (e r1)).val := (h r0 r1).mpr (by decide)
    by_cases hleft : (e r2).val < L.numNodes
    · have hlt : ∀ r : Fin perm231.len, (e r).val < L.numNodes := fun r ↦
        (Fin.le_iff_val_le_val.mp (e.monotone (show r ≤ r2 by revert r; decide))).trans_lt hleft
      let eL : Fin perm231.len ↪o Fin (treeToFinPerm L).len :=
        OrderEmbedding.ofStrictMono (fun r ↦ mkLeftIdx L R (hlt r)) fun _ _ h ↦ e.strictMono h
      have he_eq : eL.trans (nodeLeftEmb L R) = e := DFunLike.ext _ _ fun _ ↦ Fin.ext rfl
      exact avoidsClassical_iff.mp ihL ((containsClassical_def _ _).mpr ⟨eL,
        (subpermAt_of_subpermAt_eq _ (subpermAt_nodeLeftEmb L R) eL).trans (he_eq.symm ▸ hsub)⟩)
    · by_cases hright : L.numNodes < (e r0).val
      · have hgt : ∀ r : Fin perm231.len, L.numNodes < (e r).val := fun r ↦
          hright.trans_le (Fin.le_iff_val_le_val.mp (e.monotone (show r0 ≤ r by revert r; decide)))
        let eR : Fin perm231.len ↪o Fin (treeToFinPerm R).len := OrderEmbedding.ofStrictMono
          (fun r ↦ mkRightIdx L R (hgt r))
          fun a b hab ↦ mkRightIdx_lt (hgt a) (hgt b) (e.strictMono hab)
        have he_eq : eR.trans (nodeRightEmb L R) = e :=
          DFunLike.ext _ _ fun r ↦ nodeRightEmb_mkRightIdx L R (hgt r)
        exact avoidsClassical_iff.mp ihR ((containsClassical_def _ _).mpr ⟨eR,
          (subpermAt_of_subpermAt_eq _ (subpermAt_nodeRightEmb L R) eR).trans (he_eq.symm ▸ hsub)⟩)
      · have := ne_numNodes_of_perm_lt (Fin.lt_def.mpr hv01)
        have := ne_numNodes_of_perm_lt (Fin.lt_def.mpr hv20)
        have := val_lt_left_of_lt L R (show (e r0).val < L.numNodes by omega)
        have := (left_le_and_lt_root_of_gt L R (show L.numNodes < (e r2).val by omega)).1; omega

/-- Index of the maximum value `π.len - 1` in a nonempty permutation `π`. -/
def maxPos (π : FinPerm) (h : 0 < π.len) : Fin π.len :=
  π.perm.symm ⟨π.len - 1, Nat.sub_lt h Nat.one_pos⟩
private lemma val_perm_maxPos (π : FinPerm) (h : 0 < π.len) :
    (π.perm (maxPos π h)).val = π.len - 1 := by simp [maxPos]
private lemma val_perm_lt_max_of_ne {π : FinPerm} (h : 0 < π.len) {x : Fin π.len}
    (hx : x ≠ maxPos π h) : (π.perm x).val < π.len - 1 := by
  have hlt := (π.perm x).isLt
  have hne : (π.perm x).val ≠ π.len - 1 := fun hEq ↦
    hx (π.perm.injective (Fin.ext (hEq.trans (val_perm_maxPos π h).symm)))
  omega

/-- Order embedding of the prefix `0 .. (maxPos π h).val - 1` into `Fin π.len`. -/
def leftSplitEmb (π : FinPerm) (h : 0 < π.len) : Fin (maxPos π h).val ↪o Fin π.len :=
  OrderEmbedding.ofStrictMono (fun i ↦ ⟨i.val, i.isLt.trans (maxPos π h).isLt⟩) fun _ _ hr ↦ hr

/-- Order embedding of the suffix `(maxPos π h).val + 1 .. π.len - 1` into `Fin π.len`. -/
def rightSplitEmb (π : FinPerm) (h : 0 < π.len) :
    Fin (π.len - 1 - (maxPos π h).val) ↪o Fin π.len :=
  OrderEmbedding.ofStrictMono
    (fun j ↦ ⟨(maxPos π h).val + 1 + j.val, by have := (maxPos π h).isLt; have := j.isLt; omega⟩)
    fun _ _ hr ↦ by change (maxPos π h).val + 1 + _ < (maxPos π h).val + 1 + _; omega

/-- Inverse map splitting a finite permutation `π` recursively at its maximum entry into left and
right subpermutations. -/
def finPermToTree (π : FinPerm) : BinaryTree Unit :=
  if h : 0 < π.len then BinaryTree.node ()
    (finPermToTree (π.subpermAt (leftSplitEmb π h)))
    (finPermToTree (π.subpermAt (rightSplitEmb π h)))
  else BinaryTree.nil
termination_by π.len
decreasing_by · exact (maxPos π h).isLt
              · simp only [len_subpermAt]; omega

@[simp] theorem finPermToTree_epsilon : finPermToTree epsilon = .nil := by rw [finPermToTree]; simp

@[simp] theorem numNodes_finPermToTree (π : FinPerm) : (finPermToTree π).numNodes = π.len := by
  induction hlen : π.len using Nat.strong_induction_on generalizing π with
  | _ n ih =>
    rw [finPermToTree]; split_ifs with h
    · have hl := ih (maxPos π h).val (by subst hlen; exact (maxPos π h).isLt)
        (π.subpermAt (leftSplitEmb π h)) (len_subpermAt _ _)
      have hr := ih (n - 1 - (maxPos π h).val) (by subst hlen; omega)
        (π.subpermAt (rightSplitEmb π h)) (by simp [hlen])
      simp only [BinaryTree.numNodes, hl, hr]; have := (maxPos π h).isLt; omega
    · simp; omega

private lemma maxPos_treeToFinPerm_node (L R : BinaryTree Unit) :
    maxPos (treeToFinPerm (L △ R))
      (by simp only [len_treeToFinPerm, BinaryTree.numNodes]; omega) = nodeRootIdx L R := by
  apply (treeToFinPerm (L △ R)).perm.injective; ext
  rw [val_perm_maxPos, val_perm_treeToFinPerm_root L R rfl]
  simp only [len_treeToFinPerm, BinaryTree.numNodes]; omega
private lemma subpermAt_castOrderIso {p : FinPerm} {m : ℕ} (hm : m = p.len) :
    p.subpermAt (Fin.castOrderIso hm).toOrderEmbedding = p :=
  (flattenTuple_eq_of_isOrderIsomorphic
    (p.perm.injective.comp (Fin.castOrderIso hm).injective) hm.symm fun _ _ ↦ Iff.rfl).symm
private lemma perm_lt_iff_of_eq {σ τ : FinPerm} (h : σ = τ) (i j : Fin σ.len) :
    (σ.perm i).val < (σ.perm j).val ↔
      (τ.perm (i.cast (congrArg FinPerm.len h))).val <
        (τ.perm (j.cast (congrArg FinPerm.len h))).val := by subst h; rfl

/-- Left-inverse law: `finPermToTree (treeToFinPerm T) = T` for every binary tree `T`. -/
@[simp] theorem finPermToTree_treeToFinPerm (T : BinaryTree Unit) :
    finPermToTree (treeToFinPerm T) = T := by
  induction T using BinaryTree.unitRecOn with
  | base => simp
  | ind L R ihL ihR =>
    have hpos : 0 < (treeToFinPerm (L △ R)).len := by
      simp only [len_treeToFinPerm, BinaryTree.numNodes]; omega
    rw [finPermToTree]; simp only [hpos, ↓reduceDIte]
    have hm : (maxPos (treeToFinPerm (L △ R)) hpos).val = L.numNodes :=
      congrArg Fin.val (maxPos_treeToFinPerm_node L R)
    have hm' := hm.trans (len_treeToFinPerm L).symm
    have hL_eq : (treeToFinPerm (L △ R)).subpermAt (leftSplitEmb (treeToFinPerm (L △ R)) hpos) =
        treeToFinPerm L := by
      rw [show leftSplitEmb (treeToFinPerm (L △ R)) hpos =
          (Fin.castOrderIso hm').toOrderEmbedding.trans (nodeLeftEmb L R) from
          DFunLike.ext _ _ fun _ ↦ Fin.ext rfl,
        ← subpermAt_of_subpermAt_eq _ (subpermAt_nodeLeftEmb L R) _, subpermAt_castOrderIso hm']
    have hR_len : (treeToFinPerm (L △ R)).len - 1 - (maxPos (treeToFinPerm (L △ R)) hpos).val =
        (treeToFinPerm R).len := by simp only [hm, len_treeToFinPerm, BinaryTree.numNodes]; omega
    have hR_eq : (treeToFinPerm (L △ R)).subpermAt (rightSplitEmb (treeToFinPerm (L △ R)) hpos) =
        treeToFinPerm R := by
      rw [show rightSplitEmb (treeToFinPerm (L △ R)) hpos =
          (Fin.castOrderIso hR_len).toOrderEmbedding.trans (nodeRightEmb L R) from
          DFunLike.ext _ _ fun j ↦ Fin.ext (congrArg (· + 1 + j.val) hm),
        ← subpermAt_of_subpermAt_eq _ (subpermAt_nodeRightEmb L R) _, subpermAt_castOrderIso hR_len]
    rw [hL_eq, hR_eq, ihL, ihR]

/-- `treeToFinPerm` is injective on `BinaryTree Unit`. -/
theorem treeToFinPerm_injective : Function.Injective treeToFinPerm := fun _ _ h ↦ by
  simpa using congrArg finPermToTree h

/-- Lift an order-equivalence hypothesis restricted to `x < y` across two injective maps `f, g`
to all pairs `x, y : α`. -/
theorem lt_iff_of_lt_lt {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]
    {f : α → β} {g : α → γ} (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ x y : α, x < y → (f x < f y ↔ g x < g y)) (x y : α) : f x < f y ↔ g x < g y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact h x y hxy
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
  · refine ⟨fun hn ↦ by_contra fun hc ↦ lt_asymm hn ((h y x hyx).mpr
        (lt_of_le_of_ne (le_of_not_gt hc) fun e ↦ hyx.ne (hg e))),
      fun hn ↦ by_contra fun hc ↦ lt_asymm hn ((h y x hyx).mp
        (lt_of_le_of_ne (le_of_not_gt hc) fun e ↦ hyx.ne (hf e)))⟩

private def tripleEmb_231 {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c) : Fin 3 ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun r : Fin 3 ↦ if r.val = 0 then a else if r.val = 1 then b else c)
    fun r₁ r₂ hr ↦ by fin_cases r₁ <;> fin_cases r₂ <;> simp_all [hab.trans hbc]
private lemma val_lt_of_avoids231_split {π : FinPerm} (hpos : 0 < π.len)
    (hav : AvoidsClassical π perm231) {i j : Fin π.len}
    (hi : i < maxPos π hpos) (hj : maxPos π hpos < j) : (π.perm i).val < (π.perm j).val := by
  by_contra hge
  have hvne : (π.perm i).val ≠ (π.perm j).val :=
    Fin.val_ne_of_ne fun hEq ↦ (hi.trans hj).ne (π.perm.injective hEq)
  have hvji : π.perm j < π.perm i := Fin.lt_def.mpr (by omega)
  have hvim : π.perm i < π.perm (maxPos π hpos) := Fin.lt_def.mpr <| by
    rw [val_perm_maxPos]; exact val_perm_lt_max_of_ne hpos hi.ne
  apply avoidsClassical_iff.mp hav; rw [containsClassical_def]
  let e : Fin perm231.len ↪o Fin π.len := tripleEmb_231 hi hj
  have h01 : perm231.perm ⟨0, by decide⟩ < perm231.perm ⟨1, by decide⟩ := by decide
  have h02 : ¬ perm231.perm ⟨0, by decide⟩ < perm231.perm ⟨2, by decide⟩ := by decide
  have h12 : ¬ perm231.perm ⟨1, by decide⟩ < perm231.perm ⟨2, by decide⟩ := by decide
  refine ⟨e, (flattenTuple_eq_of_isOrderIsomorphic (π.perm.injective.comp e.injective) rfl
    fun r s ↦ (lt_iff_of_lt_lt (f := fun u : Fin perm231.len ↦ perm231.perm u)
      (g := fun u : Fin perm231.len ↦ π.perm (e u)) perm231.perm.injective
      (π.perm.injective.comp e.injective) (fun u v huv ↦ by
        have hlen3 : perm231.len = 3 := rfl
        have hu := u.isLt; have hv := v.isLt; have hlt : u.val < v.val := huv
        rcases (by omega : u.val = 0 ∧ v.val = 1 ∨ u.val = 0 ∧ v.val = 2 ∨
            u.val = 1 ∧ v.val = 2) with ⟨hu0, hv1⟩ | ⟨hu0, hv2⟩ | ⟨hu1, hv2⟩
        · rw [show u = ⟨0, by decide⟩ from Fin.ext hu0,
              show v = ⟨1, by decide⟩ from Fin.ext hv1]
          exact ⟨fun _ ↦ hvim, fun _ ↦ h01⟩
        · rw [show u = ⟨0, by decide⟩ from Fin.ext hu0,
              show v = ⟨2, by decide⟩ from Fin.ext hv2]
          exact ⟨fun h ↦ absurd h h02,
            fun h ↦ absurd (show π.perm i < π.perm j from h) (not_lt_of_gt hvji)⟩
        · rw [show u = ⟨1, by decide⟩ from Fin.ext hu1,
              show v = ⟨2, by decide⟩ from Fin.ext hv2]
          exact ⟨fun h ↦ absurd h h12,
            fun h ↦ absurd (show π.perm (maxPos π hpos) < π.perm j from h)
              (not_lt_of_gt (hvji.trans hvim))⟩) r s)).symm⟩
private lemma avoidsClassical_subpermAt {π p : FinPerm} {k : ℕ} (e : Fin k ↪o Fin π.len)
    (hav : AvoidsClassical π p) : AvoidsClassical (π.subpermAt e) p := by
  rw [avoidsClassical_iff, containsClassical_def]; rintro ⟨d, hd⟩
  exact avoidsClassical_iff.mp hav
    ((containsClassical_def _ _).mpr ⟨d.trans e, by rwa [← subpermAt_trans π d e]⟩)

/-- Right-inverse law on `Av(231)`: `treeToFinPerm (finPermToTree π) = π` for every `231`-avoiding
permutation `π`. -/
theorem treeToFinPerm_finPermToTree {π : FinPerm} (hav : AvoidsClassical π perm231) :
    treeToFinPerm (finPermToTree π) = π := by
  induction hlen : π.len using Nat.strong_induction_on generalizing π with
  | _ n ih =>
    by_cases hpos : 0 < π.len
    · set πL := π.subpermAt (leftSplitEmb π hpos); set πR := π.subpermAt (rightSplitEmb π hpos)
      set TL := finPermToTree πL; set TR := finPermToTree πR
      have ihL : treeToFinPerm TL = πL := ih (maxPos π hpos).val
        (by subst hlen; exact (maxPos π hpos).isLt) (avoidsClassical_subpermAt _ hav)
        (len_subpermAt _ _)
      have ihR : treeToFinPerm TR = πR := ih (n - 1 - (maxPos π hpos).val) (by subst hlen; omega)
        (avoidsClassical_subpermAt _ hav) (by simp [πR, hlen])
      have hT_eq : finPermToTree π = TL △ TR := by rw [finPermToTree]; simp [hpos, TL, TR, πL, πR]
      rw [hT_eq]
      have hTL_nodes : TL.numNodes = (maxPos π hpos).val :=
        (numNodes_finPermToTree πL).trans (len_subpermAt _ _)
      have hTR_nodes : TR.numNodes = π.len - 1 - (maxPos π hpos).val :=
        (numNodes_finPermToTree πR).trans (len_subpermAt _ _)
      have htot_len : (treeToFinPerm (TL △ TR)).len = π.len := by
        simp only [len_treeToFinPerm, BinaryTree.numNodes]; have := (maxPos π hpos).isLt; omega
      refine (flattenTuple_eq_of_isOrderIsomorphic π.perm.injective htot_len (lt_iff_of_lt_lt
        (f := fun i : Fin π.len ↦ (treeToFinPerm (TL △ TR)).perm (i.cast htot_len.symm))
        (g := π.perm) (fun _ _ h ↦ Fin.cast_injective htot_len.symm
          ((treeToFinPerm (TL △ TR)).perm.injective h)) π.perm.injective fun x y hxy ↦ ?_)).trans
        (flattenTuple_perm π)
      change ((treeToFinPerm (TL △ TR)).perm (x.cast htot_len.symm)).val <
          ((treeToFinPerm (TL △ TR)).perm (y.cast htot_len.symm)).val ↔
        (π.perm x).val < (π.perm y).val
      by_cases hyL : y.val < TL.numNodes
      · have hxL : x.val < TL.numNodes := (Fin.lt_def.mp hxy).trans hyL
        rw [val_perm_treeToFinPerm_left TL TR (show (x.cast _).val < TL.numNodes from hxL),
            val_perm_treeToFinPerm_left TL TR (show (y.cast _).val < TL.numNodes from hyL)]
        exact (perm_lt_iff_of_eq ihL _ _).trans (isOrderIsomorphic_subpermAt π (leftSplitEmb π hpos)
          (Fin.cast (len_subpermAt _ _).symm ⟨x.val, hTL_nodes ▸ hxL⟩)
          (Fin.cast (len_subpermAt _ _).symm ⟨y.val, hTL_nodes ▸ hyL⟩))
      · by_cases hxR : TL.numNodes < x.val
        · have hyR : TL.numNodes < y.val := hxR.trans (Fin.lt_def.mp hxy)
          rw [val_perm_treeToFinPerm_right TL TR (show TL.numNodes < (x.cast _).val from hxR),
              val_perm_treeToFinPerm_right TL TR (show TL.numNodes < (y.cast _).val from hyR)]
          let ux : Fin (treeToFinPerm TR).len :=
            ⟨x.val - (TL.numNodes + 1), by have := x.isLt; simp only [len_treeToFinPerm]; omega⟩
          let uy : Fin (treeToFinPerm TR).len :=
            ⟨y.val - (TL.numNodes + 1), by have := y.isLt; simp only [len_treeToFinPerm]; omega⟩
          change ((treeToFinPerm TR).perm ux).val + TL.numNodes <
              ((treeToFinPerm TR).perm uy).val + TL.numNodes ↔ _; rw [Nat.add_lt_add_iff_right]
          let vx : Fin (π.len - 1 - (maxPos π hpos).val) :=
            ⟨x.val - (TL.numNodes + 1), by have := x.isLt; omega⟩
          let vy : Fin (π.len - 1 - (maxPos π hpos).val) :=
            ⟨y.val - (TL.numNodes + 1), by have := y.isLt; omega⟩
          have hx_eq : rightSplitEmb π hpos vx = x := Fin.ext (by
            change (maxPos π hpos).val + 1 + (x.val - (TL.numNodes + 1)) = x.val
            rw [← hTL_nodes]; omega)
          have hy_eq : rightSplitEmb π hpos vy = y := Fin.ext (by
            change (maxPos π hpos).val + 1 + (y.val - (TL.numNodes + 1)) = y.val
            rw [← hTL_nodes]; omega)
          refine ((perm_lt_iff_of_eq ihR ux uy).trans (isOrderIsomorphic_subpermAt π
            (rightSplitEmb π hpos) (vx.cast (len_subpermAt _ _).symm)
            (vy.cast (len_subpermAt _ _).symm))).trans ?_
          change (π.perm (rightSplitEmb π hpos vx)).val <
            (π.perm (rightSplitEmb π hpos vy)).val ↔ _; rw [hx_eq, hy_eq]
        · by_cases hxEq : x.val = TL.numNodes
          · have hy_ne : (y.cast htot_len.symm).val ≠ TL.numNodes := by
              have : x.val < y.val := Fin.lt_def.mp hxy; change y.val ≠ TL.numNodes; omega
            rw [val_perm_treeToFinPerm_root TL TR (show (x.cast _).val = TL.numNodes from hxEq)]
            have := val_lt_root_of_ne TL TR hy_ne
            have hx_max : x = maxPos π hpos := Fin.ext (hxEq.trans hTL_nodes)
            have := val_perm_lt_max_of_ne hpos (hx_max ▸ hxy.ne')
            rw [hx_max, val_perm_maxPos]; omega
          · by_cases hyEq : y.val = TL.numNodes
            · rw [val_perm_treeToFinPerm_root TL TR (show (y.cast _).val = TL.numNodes from hyEq)]
              have := val_lt_root_of_ne TL TR (i := x.cast htot_len.symm) hxEq
              have hy_max : y = maxPos π hpos := Fin.ext (hyEq.trans hTL_nodes)
              have := val_perm_lt_max_of_ne hpos (hy_max ▸ hxy.ne)
              rw [hy_max, val_perm_maxPos]; omega
            · have hxL : (x.cast htot_len.symm).val < TL.numNodes := by
                change x.val < TL.numNodes; omega
              have hyR : TL.numNodes < (y.cast htot_len.symm).val := by
                change TL.numNodes < y.val; omega
              have := val_lt_left_of_lt TL TR hxL
              have := (left_le_and_lt_root_of_gt TL TR hyR).1
              have := val_lt_of_avoids231_split hpos hav
                (Fin.lt_def.mpr (hTL_nodes ▸ (show x.val < TL.numNodes from hxL)))
                (Fin.lt_def.mpr (hTL_nodes ▸ (show TL.numNodes < y.val from hyR)))
              omega
    · subst_vars; rw [eq_epsilon_iff_len_eq_zero.mpr (by omega : π.len = 0)]; simp

/-- Explicit equivalence between `231`-avoiding permutations of length `n` and `n`-node binary
trees for all `n : ℕ`. -/
def avoids231EquivBinaryTree (n : ℕ) :
    {π : FinPerm // π.len = n ∧ AvoidsClassical π perm231} ≃
      {T : BinaryTree Unit // T.numNodes = n} where
  toFun π := ⟨finPermToTree π.1, (numNodes_finPermToTree π.1).trans π.2.1⟩
  invFun T := ⟨treeToFinPerm T.1, T.2, avoidsClassical_treeToFinPerm T.1⟩
  left_inv π := Subtype.ext (treeToFinPerm_finPermToTree π.2.2)
  right_inv T := Subtype.ext (finPermToTree_treeToFinPerm T.1)

@[simp] theorem avoids231EquivBinaryTree_apply (n : ℕ)
    (π : {π : FinPerm // π.len = n ∧ AvoidsClassical π perm231}) :
    (avoids231EquivBinaryTree n π).1 = finPermToTree π.1 := by
  dsimp only [avoids231EquivBinaryTree]; rfl
@[simp] theorem avoids231EquivBinaryTree_symm_apply (n : ℕ)
    (T : {T : BinaryTree Unit // T.numNodes = n}) :
    ((avoids231EquivBinaryTree n).symm T).1 = treeToFinPerm T.1 := by
  dsimp only [avoids231EquivBinaryTree]; rfl

/-- Catalan enumeration of `Av(231)_n` via `avoids231EquivBinaryTree`. -/
theorem card_permsOfLen_avoidsClassical_perm231 (n : ℕ) :
    ((permsOfLen n).filter (fun π ↦ AvoidsClassical π perm231)).card = catalan n := by
  rw [← BinaryTree.treesOfNumNodesEq_card_eq_catalan n]
  refine Finset.card_bij (fun π _ ↦ finPermToTree π)
    (fun π hπ ↦ BinaryTree.mem_treesOfNumNodesEq.mpr
      ((numNodes_finPermToTree π).trans (mem_permsOfLen.mp (Finset.mem_filter.mp hπ).1)))
    (fun π₁ h₁ π₂ h₂ hEq ↦ (treeToFinPerm_finPermToTree (Finset.mem_filter.mp h₁).2).symm.trans
      ((congrArg treeToFinPerm hEq).trans
        (treeToFinPerm_finPermToTree (Finset.mem_filter.mp h₂).2)))
    fun T hT ↦ ⟨treeToFinPerm T, Finset.mem_filter.mpr
      ⟨mem_permsOfLen.mpr (BinaryTree.mem_treesOfNumNodesEq.mp hT),
        avoidsClassical_treeToFinPerm T⟩, finPermToTree_treeToFinPerm T⟩

end Papers.arxiv_2411_17778
