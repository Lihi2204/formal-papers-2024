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

public import Papers.arxiv_2411_17778.BinaryTreeBijection

/-!
# Forbidden Tree Patterns and Catalan-Many Wilf-Equivalences

Formalization in Lean under standard Lean axioms of the binary tree minor and Figure 3 results of
Section 2.2 ("Forbidden tree patterns") of Ulfarsson's `BiSC` paper (`arXiv:2411.17778v1`),
building on the `Av(231)`–`BinaryTree Unit` bijection in `BinaryTreeBijection.lean`:

1. **Binary tree minors and Catalan-many Wilf-equivalences**: defines `TreeContainsMinor` and
   `TreeAvoidsMinor`, proves partial-order laws on `BinaryTree Unit`, and establishes via integer
   Cauchy-convolution generating functions that equal-size binary tree patterns have identical
   minor-avoidance counts at every `n`, giving `catalan k` distinct Wilf-equivalent subclasses of
   `Av(231)` for every `k ≥ 1`.
2. **Figure 3 correspondence**: proves on `Av(231)` that `combTree6` corresponds to `654321` and
   `figBinTree` corresponds to `figBinTreeMesh = (126345, {(1, 6), (4, 5), (4, 6)})`, deducing
   all-`n` Wilf-equivalence of `Av(231, 654321)` and `Av(231, figBinTreeMesh)`.

## Main declarations

- **Binary tree minors and Wilf-equivalence**: `TreeContainsMinor`, `TreeAvoidsMinor`,
  `treeAvoidsFinset`, `card_treesOfNumNodesEq_filter_treeAvoidsMinor_eq`,
  `card_treeAvoidsFinset_eq_of_numNodes_eq`, `treeAvoidsPermSet`, `treeAvoidsPermSet_injective`,
  `catalan_tree_wilf_classes`.
- **Figure 3 correspondence**: `perm654321`, `perm126345`, `figBinTreeMesh`, `rightCombTree`,
  `combTree6`, `figBinTree`, `decreasingFinPerm`, `treeContainsMinor_rightCombTree_iff`,
  `treeContainsMinor_combTree6_iff`, `treeContainsMinor_figBinTree_iff`,
  `card_avoids_231_654321_eq_card_avoids_231_figBinTreeMesh`.

## Source correspondence

Corresponds to `bisc_subm.tex` (`arXiv:2411.17778v1`):
- Section 2.2 (lines 578–584): `TreeContainsMinor`, `TreeAvoidsMinor`,
  `card_treesOfNumNodesEq_filter_treeAvoidsMinor_eq`, `catalan_tree_wilf_classes` (with the
  `Av(231)`–`BinaryTree Unit` bijection formalized in `BinaryTreeBijection.lean`).
- Section 2.2, Figure 3 (`\label{fig:bintree}`, lines 582–628): `combTree6`, `figBinTree`,
  `figBinTreeMesh`, `treeContainsMinor_combTree6_iff`, `treeContainsMinor_figBinTree_iff`,
  `card_avoids_231_654321_eq_card_avoids_231_figBinTreeMesh`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_17778

open scoped BinaryTree

/-! ### 1. Noncontiguous Binary Tree Minors and Catalan-Many Wilf-Equivalences -/

/-- Noncontiguous binary tree minor containment: `P` occurs in `T` either at the root (`TL`
contains `pL` and `TR` contains `pR`) or inside `TL` or `TR`. -/
def TreeContainsMinor : BinaryTree Unit → BinaryTree Unit → Prop
  | _, .nil => True
  | .nil, .node () _ _ => False
  | .node () TL TR, .node () pL pR =>
    (TreeContainsMinor TL pL ∧ TreeContainsMinor TR pR) ∨
      TreeContainsMinor TL (.node () pL pR) ∨ TreeContainsMinor TR (.node () pL pR)

/-- Avoidance of a binary tree minor `P` by `T`. -/
def TreeAvoidsMinor (T P : BinaryTree Unit) : Prop := ¬ TreeContainsMinor T P

theorem treeAvoidsMinor_def (T P : BinaryTree Unit) :
    TreeAvoidsMinor T P ↔ ¬ TreeContainsMinor T P := Iff.rfl
@[simp] theorem treeAvoidsMinor_iff {T P : BinaryTree Unit} :
    TreeAvoidsMinor T P ↔ ¬ TreeContainsMinor T P := Iff.rfl
@[simp] theorem treeContainsMinor_nil (T : BinaryTree Unit) : TreeContainsMinor T .nil := by
  cases T <;> trivial
@[simp] theorem nil_treeContainsMinor_node (pL pR : BinaryTree Unit) :
    ¬ TreeContainsMinor .nil (pL △ pR) := id
@[simp] theorem node_treeContainsMinor_node (TL TR pL pR : BinaryTree Unit) :
    TreeContainsMinor (TL △ TR) (pL △ pR) ↔ (TreeContainsMinor TL pL ∧ TreeContainsMinor TR pR) ∨
      TreeContainsMinor TL (pL △ pR) ∨ TreeContainsMinor TR (pL △ pR) := Iff.rfl
theorem treeAvoidsMinor_nil (T : BinaryTree Unit) : ¬ TreeAvoidsMinor T .nil :=
  not_not.mpr (treeContainsMinor_nil T)
theorem nil_treeAvoidsMinor_node (pL pR : BinaryTree Unit) :
    TreeAvoidsMinor .nil (pL △ pR) := id

/-- Kernel-computable boolean checker for `TreeContainsMinor`. -/
def treeContainsMinorBool : BinaryTree Unit → BinaryTree Unit → Bool
  | _, .nil => true
  | .nil, .node () _ _ => false
  | .node () TL TR, .node () pL pR =>
    (treeContainsMinorBool TL pL && treeContainsMinorBool TR pR) ||
      treeContainsMinorBool TL (.node () pL pR) || treeContainsMinorBool TR (.node () pL pR)

theorem treeContainsMinorBool_eq_true_iff {T P : BinaryTree Unit} :
    treeContainsMinorBool T P = true ↔ TreeContainsMinor T P := by
  induction T using BinaryTree.unitRecOn generalizing P with
  | base => rcases P with _ | ⟨⟨⟩, _, _⟩ <;> simp [treeContainsMinorBool]
  | ind TL TR ihL ihR =>
    rcases P with _ | ⟨⟨⟩, _, _⟩; · simp [treeContainsMinorBool]
    · simp only [treeContainsMinorBool, Bool.or_eq_true, Bool.and_eq_true, or_assoc,
        node_treeContainsMinor_node, ihL, ihR]

instance instDecidableRelTreeContainsMinor : DecidableRel TreeContainsMinor := fun T P ↦
  decidable_of_iff (treeContainsMinorBool T P = true) treeContainsMinorBool_eq_true_iff
instance instDecidableRelTreeAvoidsMinor : DecidableRel TreeAvoidsMinor := fun T P ↦
  inferInstanceAs (Decidable (¬ TreeContainsMinor T P))

@[refl] theorem TreeContainsMinor.refl (T : BinaryTree Unit) : TreeContainsMinor T T := by
  induction T using BinaryTree.unitRecOn with
  | base => trivial | ind L R ihL ihR => exact Or.inl ⟨ihL, ihR⟩

/-- Node-count monotonicity of `TreeContainsMinor`. -/
theorem TreeContainsMinor.numNodes_le {T P : BinaryTree Unit} (h : TreeContainsMinor T P) :
    P.numNodes ≤ T.numNodes := by
  induction T using BinaryTree.unitRecOn generalizing P with
  | base => rcases P with _ | ⟨⟨⟩, _, _⟩ <;> [exact le_rfl; exact False.elim h]
  | ind TL TR ihL ihR =>
    rcases P with _ | ⟨⟨⟩, _, _⟩; · exact Nat.zero_le _
    · rcases h with ⟨hL, hR⟩ | hTL | hTR
      · have := ihL hL; have := ihR hR; simp only [BinaryTree.numNodes]; omega
      · have := ihL hTL; simp only [BinaryTree.numNodes] at this ⊢; omega
      · have := ihR hTR; simp only [BinaryTree.numNodes] at this ⊢; omega

/-- Transitivity of `TreeContainsMinor`. -/
theorem TreeContainsMinor.trans {T Q P : BinaryTree Unit} (hTQ : TreeContainsMinor T Q)
    (hQP : TreeContainsMinor Q P) : TreeContainsMinor T P := by
  induction T using BinaryTree.unitRecOn generalizing Q P with
  | base =>
    rcases Q with _ | ⟨⟨⟩, _, _⟩
    · rcases P with _ | ⟨⟨⟩, _, _⟩ <;> [trivial; exact False.elim hQP]
    · exact False.elim hTQ
  | ind TL TR ihL ihR =>
    rcases P with _ | ⟨⟨⟩, _, _⟩; · trivial
    · rcases Q with _ | ⟨⟨⟩, _, _⟩; · exact False.elim hQP
      · rcases hTQ with ⟨hLq, hRq⟩ | hTLQ | hTRQ
        · rcases hQP with ⟨hqLp, hqRp⟩ | hqLP | hqRP
          · exact Or.inl ⟨ihL hLq hqLp, ihR hRq hqRp⟩
          · exact Or.inr (Or.inl (ihL hLq hqLP))
          · exact Or.inr (Or.inr (ihR hRq hqRP))
        · exact Or.inr (Or.inl (ihL hTLQ hQP))
        · exact Or.inr (Or.inr (ihR hTRQ hQP))

/-- Left-child monotonicity: if `T` contains `pL △ pR`, then `T` contains `pL`. -/
theorem TreeContainsMinor.of_node_left {T pL pR : BinaryTree Unit}
    (h : TreeContainsMinor T (pL △ pR)) : TreeContainsMinor T pL :=
  h.trans (by rcases pL with _ | ⟨⟨⟩, _, _⟩ <;> [trivial; exact Or.inr (Or.inl (.refl _))])

/-- Right-child monotonicity: if `T` contains `pL △ pR`, then `T` contains `pR`. -/
theorem TreeContainsMinor.of_node_right {T pL pR : BinaryTree Unit}
    (h : TreeContainsMinor T (pL △ pR)) : TreeContainsMinor T pR :=
  h.trans (by rcases pR with _ | ⟨⟨⟩, _, _⟩ <;> [trivial; exact Or.inr (Or.inr (.refl _))])

private lemma eq_of_treeContainsMinor_of_numNodes_eq {T P : BinaryTree Unit}
    (h : TreeContainsMinor T P) (hn : T.numNodes = P.numNodes) : T = P := by
  induction T using BinaryTree.unitRecOn generalizing P with
  | base => rcases P with _ | ⟨⟨⟩, _, _⟩ <;> [rfl; exact False.elim h]
  | ind TL TR ihL ihR =>
    rcases P with _ | ⟨⟨⟩, _, _⟩; · simp at hn
    · rcases h with ⟨hL, hR⟩ | hTL | hTR
      · have := hL.numNodes_le; have := hR.numNodes_le
        simp only [BinaryTree.numNodes] at hn; rw [ihL hL (by omega), ihR hR (by omega)]
      · have := hTL.numNodes_le; simp only [BinaryTree.numNodes] at this hn; omega
      · have := hTR.numNodes_le; simp only [BinaryTree.numNodes] at this hn; omega

/-- Antisymmetry of `TreeContainsMinor` on `BinaryTree Unit`. -/
theorem TreeContainsMinor.antisymm {T P : BinaryTree Unit} (h₁ : TreeContainsMinor T P)
    (h₂ : TreeContainsMinor P T) : T = P :=
  eq_of_treeContainsMinor_of_numNodes_eq h₁ (le_antisymm h₂.numNodes_le h₁.numNodes_le)

/-- Finset of `n`-node binary trees avoiding the tree minor `t`. -/
def treeAvoidsFinset (n : ℕ) (t : BinaryTree Unit) : Finset (BinaryTree Unit) :=
  (BinaryTree.treesOfNumNodesEq n).filter fun T ↦ TreeAvoidsMinor T t

@[simp] theorem mem_treeAvoidsFinset {n : ℕ} {t T : BinaryTree Unit} :
    T ∈ treeAvoidsFinset n t ↔ T.numNodes = n ∧ TreeAvoidsMinor T t := by simp [treeAvoidsFinset]

private def seqDelta0 : ℕ → ℤ | 0 => 1 | _ + 1 => 0
private def shiftX (f : ℕ → ℤ) : ℕ → ℤ | 0 => 0 | n + 1 => f n
private def seqConv (f g : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ Finset.range (n + 1), f i * g (n - i)
private lemma seqConv_comm (f g : ℕ → ℤ) : seqConv f g = seqConv g f := by
  ext n; dsimp only [seqConv]
  refine Finset.sum_bij (fun i _ ↦ n - i) (fun _ hi ↦ by simp_all [Finset.mem_range])
    (fun _ h₁ _ h₂ _ ↦ by rw [Finset.mem_range] at h₁ h₂; omega)
    (fun j hj ↦ ⟨n - j, Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega),
      by rw [Finset.mem_range] at hj; omega⟩)
    fun i hi ↦ by rw [Finset.mem_range] at hi; rw [show n - (n - i) = i by omega, mul_comm]
private lemma seqConv_assoc (f g h : ℕ → ℤ) :
    seqConv (seqConv f g) h = seqConv f (seqConv g h) := by
  ext n; dsimp only [seqConv]; simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [← Finset.sum_sigma (Finset.range (n + 1)) (fun i ↦ Finset.range (i + 1))
        (fun p ↦ f p.2 * (g (p.1 - p.2) * h (n - p.1))),
      ← Finset.sum_sigma (Finset.range (n + 1)) (fun j ↦ Finset.range (n - j + 1))
        (fun q ↦ f q.1 * (g q.2 * h (n - q.1 - q.2)))]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 - p.2⟩)
    (fun ⟨i, j⟩ hp ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega)
    (fun ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ hEq ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have h1 : j₁ = j₂ := (Sigma.mk.inj hEq).1
      have h2 : i₁ - j₁ = i₂ - j₂ := eq_of_heq (Sigma.mk.inj hEq).2
      simp only [Sigma.mk.inj_iff, heq_eq_eq]; omega)
    (fun ⟨j, k⟩ hq ↦ ⟨⟨j + k, j⟩, by
      simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega, Sigma.ext rfl (by simp)⟩)
    fun ⟨i, j⟩ hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      rw [show n - j - (i - j) = n - i by omega]
private lemma seqConv_add (f g h : ℕ → ℤ) : seqConv f (g + h) = seqConv f g + seqConv f h := by
  ext n; simp [seqConv, mul_add, Finset.sum_add_distrib]
private lemma add_seqConv (f g h : ℕ → ℤ) : seqConv (f + g) h = seqConv f h + seqConv g h := by
  rw [seqConv_comm, seqConv_add, seqConv_comm h f, seqConv_comm h g]
private lemma seqConv_sub (f g h : ℕ → ℤ) : seqConv f (g - h) = seqConv f g - seqConv f h := by
  ext n; simp [seqConv, mul_sub, Finset.sum_sub_distrib]
private lemma sub_seqConv (f g h : ℕ → ℤ) : seqConv (f - g) h = seqConv f h - seqConv g h := by
  rw [seqConv_comm, seqConv_sub, seqConv_comm h f, seqConv_comm h g]
private lemma zero_seqConv (f : ℕ → ℤ) : seqConv 0 f = 0 := by ext n; simp [seqConv]
private lemma delta0_seqConv (f : ℕ → ℤ) : seqConv seqDelta0 f = f := by
  ext n; dsimp only [seqConv]; rw [Finset.sum_range_succ']; simp [seqDelta0]
private lemma shiftX_seqConv (f g : ℕ → ℤ) : seqConv (shiftX f) g = shiftX (seqConv f g) := by
  ext (_ | n); · simp [seqConv, shiftX]
  · dsimp only [seqConv, shiftX]; rw [Finset.sum_range_succ']; simp
private lemma seqConv_shiftX (f g : ℕ → ℤ) : seqConv f (shiftX g) = shiftX (seqConv f g) := by
  rw [seqConv_comm, shiftX_seqConv, seqConv_comm]
private lemma shiftX_add (f g : ℕ → ℤ) : shiftX (f + g) = shiftX f + shiftX g := by
  ext (_ | n) <;> rfl
private lemma shiftX_sub (f g : ℕ → ℤ) : shiftX (f - g) = shiftX f - shiftX g := by
  ext (_ | n) <;> simp [shiftX]
private lemma shiftX_zero : shiftX 0 = 0 := by ext (_ | n) <;> rfl
private def treeSeqQ : ℕ → (ℕ → ℤ)
  | 0 => 0 | 1 => seqDelta0 | m + 2 => treeSeqQ (m + 1) - shiftX (treeSeqQ m)
private lemma treeSeqQ_succ_zero (m : ℕ) : treeSeqQ (m + 1) 0 = 1 := by
  induction m with | zero => rfl | succ m ih =>
    change treeSeqQ (m + 1) 0 - shiftX (treeSeqQ m) 0 = 1; rw [ih]; rfl
private lemma treeSeqQ_mul_sub_shiftX (a : ℕ) : ∀ b : ℕ,
    seqConv (treeSeqQ (a + 1)) (treeSeqQ (b + 1)) - shiftX (seqConv (treeSeqQ a) (treeSeqQ b)) =
      treeSeqQ (a + b + 1) := by
  induction a with
  | zero => intro b; simp [treeSeqQ, delta0_seqConv, zero_seqConv, shiftX_zero]
  | succ a ih =>
    intro b
    have hstep : seqConv (treeSeqQ (a + 2)) (treeSeqQ (b + 1)) -
        shiftX (seqConv (treeSeqQ (a + 1)) (treeSeqQ b)) =
        seqConv (treeSeqQ (a + 1)) (treeSeqQ (b + 2)) -
        shiftX (seqConv (treeSeqQ a) (treeSeqQ (b + 1))) := by
      have hA : treeSeqQ (a + 2) = treeSeqQ (a + 1) - shiftX (treeSeqQ a) := rfl
      have hB : treeSeqQ (b + 2) = treeSeqQ (b + 1) - shiftX (treeSeqQ b) := rfl
      rw [hA, hB, sub_seqConv, seqConv_sub, shiftX_seqConv, seqConv_shiftX]
      ext n; dsimp only [Pi.sub_apply]; omega
    rw [hstep, ih (b + 1), show a + (b + 1) + 1 = a + 1 + b + 1 by omega]
private def treeAvSeq (t : BinaryTree Unit) (n : ℕ) : ℤ := (treeAvoidsFinset n t).card
private lemma treeAvSeq_nil : treeAvSeq .nil = 0 := by ext n; simp [treeAvSeq, treeAvoidsFinset]
private lemma sum_antidiagonal_eq_sum_range (n : ℕ) (F : ℕ × ℕ → ℤ) :
    ∑ ij ∈ Finset.antidiagonal n, F ij = ∑ i ∈ Finset.range (n + 1), F (i, n - i) :=
  Finset.sum_bij (fun ij _ ↦ ij.1)
    (fun ij hij ↦ by rw [Finset.mem_antidiagonal] at hij; rw [Finset.mem_range]; omega)
    (fun _ h₁ _ h₂ hEq ↦ by rw [Finset.mem_antidiagonal] at h₁ h₂; ext <;> [exact hEq; omega])
    (fun i hi ↦ ⟨(i, n - i), Finset.mem_antidiagonal.mpr (by rw [Finset.mem_range] at hi; omega),
      rfl⟩)
    fun ij hij ↦ by rw [Finset.mem_antidiagonal] at hij; congr 1; ext <;> [rfl; (dsimp; omega)]
private lemma avoidsInd_node (pL pR TL TR : BinaryTree Unit) :
    (if TreeAvoidsMinor (TL △ TR) (pL △ pR) then (1 : ℤ) else 0) =
      (if TreeAvoidsMinor TL pL then 1 else 0) * (if TreeAvoidsMinor TR (pL △ pR) then 1 else 0) +
        (if TreeAvoidsMinor TL (pL △ pR) then 1 else 0) * (if TreeAvoidsMinor TR pR then 1 else 0) -
        (if TreeAvoidsMinor TL pL then 1 else 0) * (if TreeAvoidsMinor TR pR then 1 else 0) := by
  have : TreeAvoidsMinor TL pL → TreeAvoidsMinor TL (pL △ pR) := fun h hc ↦ h hc.of_node_left
  have : TreeAvoidsMinor TR pR → TreeAvoidsMinor TR (pL △ pR) := fun h hc ↦ h hc.of_node_right
  have : TreeAvoidsMinor (TL △ TR) (pL △ pR) ↔ (TreeAvoidsMinor TL pL ∨ TreeAvoidsMinor TR pR)
      ∧ TreeAvoidsMinor TL (pL △ pR) ∧ TreeAvoidsMinor TR (pL △ pR) := by
    simp only [treeAvoidsMinor_iff, node_treeContainsMinor_node]; tauto
  split_ifs <;> tauto
private lemma card_filter_pairwiseNode_treeAvoidsMinor (pL pR : BinaryTree Unit) (i j : ℕ) :
    (((BinaryTree.pairwiseNode (BinaryTree.treesOfNumNodesEq i)
        (BinaryTree.treesOfNumNodesEq j)).filter (fun T ↦ TreeAvoidsMinor T (pL △ pR))).card : ℤ) =
      treeAvSeq pL i * treeAvSeq (pL △ pR) j + treeAvSeq (pL △ pR) i * treeAvSeq pR j -
        treeAvSeq pL i * treeAvSeq pR j := by
  set A := BinaryTree.treesOfNumNodesEq i; set B := BinaryTree.treesOfNumNodesEq j
  have hbij : ((BinaryTree.pairwiseNode A B).filter (fun T ↦ TreeAvoidsMinor T (pL △ pR))).card =
      ((A ×ˢ B).filter (fun x ↦ TreeAvoidsMinor (x.1 △ x.2) (pL △ pR))).card :=
    (Finset.card_bij (fun x _ ↦ x.1 △ x.2) (fun x hx ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_map.mpr ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ hEq ↦ by injection hEq with _ h1 h2; exact Prod.ext h1 h2) fun T hT ↦ by
        rcases Finset.mem_map.mp (Finset.mem_filter.mp hT).1 with ⟨x, hx, rfl⟩
        exact ⟨x, Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hT).2⟩, rfl⟩).symm
  have hcard : ∀ (S : Finset (BinaryTree Unit)) (t : BinaryTree Unit),
      ∑ T ∈ S, (if TreeAvoidsMinor T t then (1 : ℤ) else 0) =
        ((S.filter (fun T ↦ TreeAvoidsMinor T t)).card : ℤ) := fun S t ↦ by
    rw [Finset.card_filter, Nat.cast_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  rw [hbij, Finset.card_filter, Nat.cast_sum]
  have hcast : ∀ x : BinaryTree Unit × BinaryTree Unit,
      ((if TreeAvoidsMinor (x.1 △ x.2) (pL △ pR) then 1 else 0 : ℕ) : ℤ) =
        if TreeAvoidsMinor (x.1 △ x.2) (pL △ pR) then (1 : ℤ) else 0 := fun _ ↦ by split_ifs <;> rfl
  simp_rw [hcast, avoidsInd_node, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_product]
  dsimp only [treeAvSeq, treeAvoidsFinset, A, B]; simp_rw [← hcard, Finset.sum_mul, Finset.mul_sum]
private lemma treeAvSeq_node_rec (pL pR : BinaryTree Unit) :
    treeAvSeq (pL △ pR) = seqDelta0 + shiftX (seqConv (treeAvSeq pL) (treeAvSeq (pL △ pR)) +
      seqConv (treeAvSeq pR) (treeAvSeq (pL △ pR)) - seqConv (treeAvSeq pL) (treeAvSeq pR)) := by
  ext (_ | n)
  · dsimp only [treeAvSeq, treeAvoidsFinset, seqDelta0, shiftX, Pi.add_apply]
    rw [BinaryTree.treesOfNumNodesEq_zero, show ({BinaryTree.nil} : Finset (BinaryTree Unit)).filter
        (fun T ↦ TreeAvoidsMinor T (pL △ pR)) = {BinaryTree.nil} from by
      ext T; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ nil_treeAvoidsMinor_node pL pR⟩⟩]; rfl
  · dsimp only [seqDelta0, shiftX, Pi.add_apply, Pi.sub_apply, treeAvSeq, treeAvoidsFinset]
    rw [zero_add, BinaryTree.treesOfNumNodesEq_succ, Finset.filter_biUnion, Finset.card_biUnion]
    · push_cast; simp_rw [card_filter_pairwiseNode_treeAvoidsMinor]
      rw [sum_antidiagonal_eq_sum_range]; simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [show (∑ i ∈ Finset.range (n + 1), treeAvSeq (pL △ pR) i * treeAvSeq pR (n - i)) =
          seqConv (treeAvSeq pR) (treeAvSeq (pL △ pR)) n from by
        simpa [seqConv] using congrFun (seqConv_comm (treeAvSeq (pL △ pR)) (treeAvSeq pR)) n]; rfl
    · intro ij₁ h₁ ij₂ h₂ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro T hT₁ hT₂; rw [Finset.mem_filter, Finset.mem_map] at hT₁ hT₂
      rcases hT₁.1 with ⟨⟨L₁, R₁⟩, hLR₁, hEq₁⟩; rcases hT₂.1 with ⟨⟨L₂, R₂⟩, hLR₂, hEq₂⟩
      injection hEq₁.trans hEq₂.symm with _ hL hR; subst hL; subst hR
      rcases Finset.mem_product.mp hLR₁ with ⟨hL₁, hR₁⟩
      rcases Finset.mem_product.mp hLR₂ with ⟨hL₂, hR₂⟩
      rw [BinaryTree.mem_treesOfNumNodesEq] at hL₁ hR₁ hL₂ hR₂
      exact hne (Prod.ext (hL₁.symm.trans hL₂) (hR₁.symm.trans hR₂))
private lemma seqConv_treeAvSeq_treeSeqQ (t : BinaryTree Unit) :
    seqConv (treeAvSeq t) (treeSeqQ (t.numNodes + 1)) = treeSeqQ t.numNodes := by
  induction t using BinaryTree.unitRecOn with
  | base => simp [treeAvSeq_nil, zero_seqConv, treeSeqQ]
  | ind pL pR ihL ihR =>
    set t := pL △ pR; set a := pL.numNodes; set b := pR.numNodes
    change seqConv (treeAvSeq t) (treeSeqQ (a + b + 1 + 1)) = treeSeqQ (a + b + 1)
    have hrec := congrArg (fun f ↦ seqConv f (seqConv (treeSeqQ (a + 1)) (treeSeqQ (b + 1))))
      (treeAvSeq_node_rec pL pR)
    simp only [add_seqConv, delta0_seqConv, shiftX_seqConv, sub_seqConv] at hrec
    have tL : seqConv (seqConv (treeAvSeq pL) (treeAvSeq t))
        (seqConv (treeSeqQ (a + 1)) (treeSeqQ (b + 1))) =
        seqConv (treeAvSeq t) (seqConv (treeSeqQ a) (treeSeqQ (b + 1))) := by
      rw [seqConv_comm (treeAvSeq pL) (treeAvSeq t), seqConv_assoc, ← seqConv_assoc (treeAvSeq pL),
        ihL]
    have tR : seqConv (seqConv (treeAvSeq pR) (treeAvSeq t))
        (seqConv (treeSeqQ (a + 1)) (treeSeqQ (b + 1))) =
        seqConv (treeAvSeq t) (seqConv (treeSeqQ (a + 1)) (treeSeqQ b)) := by
      rw [seqConv_comm (treeAvSeq pR) (treeAvSeq t), seqConv_assoc,
        seqConv_comm (treeSeqQ (a + 1)) (treeSeqQ (b + 1)), ← seqConv_assoc (treeAvSeq pR),
        seqConv_comm _ (treeSeqQ (a + 1)), ihR]
    have tLR : seqConv (seqConv (treeAvSeq pL) (treeAvSeq pR))
        (seqConv (treeSeqQ (a + 1)) (treeSeqQ (b + 1))) = seqConv (treeSeqQ a) (treeSeqQ b) := by
      rw [seqConv_assoc, ← seqConv_assoc (treeAvSeq pR), seqConv_comm (treeAvSeq pR) _,
        seqConv_assoc (treeSeqQ (a + 1)), ← seqConv_assoc, ihL, ihR]
    rw [tL, tR, tLR, shiftX_sub, shiftX_add, ← seqConv_shiftX (treeAvSeq t),
      ← seqConv_shiftX (treeAvSeq t)] at hrec
    have hrearr : seqConv (treeAvSeq t) (seqConv (treeSeqQ (a + 1)) (treeSeqQ (b + 1)) -
        shiftX (seqConv (treeSeqQ a) (treeSeqQ (b + 1))) -
        shiftX (seqConv (treeSeqQ (a + 1)) (treeSeqQ b))) =
        seqConv (treeSeqQ (a + 1)) (treeSeqQ (b + 1)) -
          shiftX (seqConv (treeSeqQ a) (treeSeqQ b)) := by
      rw [seqConv_sub, seqConv_sub]; ext n
      have hn := congrFun hrec n; dsimp only [t, Pi.add_apply, Pi.sub_apply] at hn ⊢; omega
    have hfactor : seqConv (treeSeqQ (a + 1)) (treeSeqQ (b + 1)) -
        shiftX (seqConv (treeSeqQ a) (treeSeqQ (b + 1))) -
        shiftX (seqConv (treeSeqQ (a + 1)) (treeSeqQ b)) = treeSeqQ (a + b + 2) := by
      have hdefA : treeSeqQ (a + 2) = treeSeqQ (a + 1) - shiftX (treeSeqQ a) := rfl
      rw [← shiftX_seqConv, ← sub_seqConv, ← hdefA, treeSeqQ_mul_sub_shiftX (a + 1) b,
        show a + 1 + b + 1 = a + b + 2 by omega]
    rwa [hfactor, treeSeqQ_mul_sub_shiftX a b] at hrearr
private lemma eq_of_seqConv_eq_of_zero_eq_one {f₁ f₂ g : ℕ → ℤ} (hg0 : g 0 = 1)
    (h : seqConv f₁ g = seqConv f₂ g) : f₁ = f₂ := by
  ext n; induction n using Nat.strong_induction_on with | _ n ih =>
    have hn := congrFun h n; dsimp only [seqConv] at hn
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, hg0, mul_one, mul_one] at hn
    have hpre : ∑ i ∈ Finset.range n, f₁ i * g (n - i) = ∑ i ∈ Finset.range n, f₂ i * g (n - i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi)]
    omega

/-- Any two binary trees `t₁, t₂` with the same number of internal nodes have identical minor
avoidance counts `#((treesOfNumNodesEq n).filter (TreeAvoidsMinor · tᵢ))` at every size `n : ℕ`. -/
theorem card_treesOfNumNodesEq_filter_treeAvoidsMinor_eq {t₁ t₂ : BinaryTree Unit}
    (hnodes : t₁.numNodes = t₂.numNodes) (n : ℕ) :
    ((BinaryTree.treesOfNumNodesEq n).filter (fun T ↦ TreeAvoidsMinor T t₁)).card =
      ((BinaryTree.treesOfNumNodesEq n).filter (fun T ↦ TreeAvoidsMinor T t₂)).card := by
  have h1 := seqConv_treeAvSeq_treeSeqQ t₁; have h2 := seqConv_treeAvSeq_treeSeqQ t₂
  rw [← hnodes] at h2
  exact Int.ofNat.inj (congrFun
    (eq_of_seqConv_eq_of_zero_eq_one (treeSeqQ_succ_zero t₁.numNodes) (h1.trans h2.symm)) n)

/-- Equinumerosity of `treeAvoidsFinset n t₁` and `treeAvoidsFinset n t₂` whenever
`t₁.numNodes = t₂.numNodes`. -/
theorem card_treeAvoidsFinset_eq_of_numNodes_eq {t₁ t₂ : BinaryTree Unit}
    (hnodes : t₁.numNodes = t₂.numNodes) (n : ℕ) :
    (treeAvoidsFinset n t₁).card = (treeAvoidsFinset n t₂).card :=
  card_treesOfNumNodesEq_filter_treeAvoidsMinor_eq hnodes n

/-- The `231`-avoiding permutation class corresponding to binary trees avoiding `t`. -/
def treeAvoidsPermSet (t : BinaryTree Unit) : Set FinPerm :=
  {π | AvoidsClassical π perm231 ∧ TreeAvoidsMinor (finPermToTree π) t}

@[simp] theorem mem_treeAvoidsPermSet {t : BinaryTree Unit} {π : FinPerm} :
    π ∈ treeAvoidsPermSet t ↔ AvoidsClassical π perm231 ∧ TreeAvoidsMinor (finPermToTree π) t :=
  Iff.rfl

/-- Distinct binary tree patterns define distinct subclasses of `Av(231)`. -/
theorem treeAvoidsPermSet_injective : Function.Injective treeAvoidsPermSet := by
  have hsub : ∀ a b : BinaryTree Unit, treeAvoidsPermSet a ⊆ treeAvoidsPermSet b →
      TreeContainsMinor b a := fun a b h ↦ by
    by_contra hav
    have hmem : treeToFinPerm b ∈ treeAvoidsPermSet b :=
      h ⟨avoidsClassical_treeToFinPerm b, by rwa [finPermToTree_treeToFinPerm]⟩
    apply hmem.2; rw [finPermToTree_treeToFinPerm]
  exact fun t₁ t₂ hEq ↦ (hsub t₂ t₁ hEq.symm.subset).antisymm (hsub t₁ t₂ hEq.subset)

private lemma card_permsOfLen_treeAvoidsMinor_eq_treeAvoidsFinset (t : BinaryTree Unit) (n : ℕ) :
    ((permsOfLen n).filter
      (fun π ↦ AvoidsClassical π perm231 ∧ TreeAvoidsMinor (finPermToTree π) t)).card =
      (treeAvoidsFinset n t).card :=
  Finset.card_bij (fun π _ ↦ finPermToTree π) (fun π hπ ↦ mem_treeAvoidsFinset.mpr
      ⟨(numNodes_finPermToTree π).trans (mem_permsOfLen.mp (Finset.mem_filter.mp hπ).1),
        (Finset.mem_filter.mp hπ).2.2⟩)
    (fun _ h₁ _ h₂ hEq ↦ (treeToFinPerm_finPermToTree (Finset.mem_filter.mp h₁).2.1).symm.trans
      ((congrArg treeToFinPerm hEq).trans
        (treeToFinPerm_finPermToTree (Finset.mem_filter.mp h₂).2.1)))
    fun T hT ↦ ⟨treeToFinPerm T, Finset.mem_filter.mpr
      ⟨mem_permsOfLen.mpr (mem_treeAvoidsFinset.mp hT).1, avoidsClassical_treeToFinPerm T,
        by simpa using (mem_treeAvoidsFinset.mp hT).2⟩, finPermToTree_treeToFinPerm T⟩

/-- For every pattern size `k ≥ 1`, there are `catalan k` nonempty `k`-node binary tree patterns,
defining `catalan k` pairwise distinct nonempty subclasses of `Av(231)` with identical enumeration
at every permutation length `n : ℕ`. -/
theorem catalan_tree_wilf_classes {k : ℕ} (hk : 1 ≤ k) :
    (BinaryTree.treesOfNumNodesEq k).card = catalan k ∧
      (∀ t ∈ BinaryTree.treesOfNumNodesEq k, t ≠ .nil ∧ epsilon ∈ treeAvoidsPermSet t) ∧
      Set.InjOn treeAvoidsPermSet (BinaryTree.treesOfNumNodesEq k) ∧
      ∀ t₁ ∈ BinaryTree.treesOfNumNodesEq k, ∀ t₂ ∈ BinaryTree.treesOfNumNodesEq k, ∀ n : ℕ,
        ((permsOfLen n).filter
          (fun π ↦ AvoidsClassical π perm231 ∧ TreeAvoidsMinor (finPermToTree π) t₁)).card =
        ((permsOfLen n).filter
          (fun π ↦ AvoidsClassical π perm231 ∧ TreeAvoidsMinor (finPermToTree π) t₂)).card := by
  refine ⟨BinaryTree.treesOfNumNodesEq_card_eq_catalan k, fun t ht ↦ ?_,
    fun _ _ _ _ h ↦ treeAvoidsPermSet_injective h, fun t₁ ht₁ t₂ ht₂ n ↦ ?_⟩
  · have hnodes := BinaryTree.mem_treesOfNumNodesEq.mp ht
    rcases t with _ | ⟨⟨⟩, _, _⟩; · simp at hnodes; omega
    · refine ⟨by simp, ⟨avoidsClassical_iff.mpr fun hc ↦ ?_, by simp⟩⟩
      have hle := hc.len_le; simp at hle
  · rw [card_permsOfLen_treeAvoidsMinor_eq_treeAvoidsFinset,
        card_permsOfLen_treeAvoidsMinor_eq_treeAvoidsFinset]
    exact card_treeAvoidsFinset_eq_of_numNodes_eq
      ((BinaryTree.mem_treesOfNumNodesEq.mp ht₁).trans
        (BinaryTree.mem_treesOfNumNodesEq.mp ht₂).symm) n

/-! ### 2. Figure 3 Correspondence and Wilf-Equivalence of `Av(231, 654321)` and
`Av(231, (126345, {(1, 6), (4, 5), (4, 6)}))` -/

/-- The finite permutation `654321`. -/
@[expose] def perm654321 : FinPerm := ofOneLine [6, 5, 4, 3, 2, 1] (by decide) (by decide)
/-- The finite permutation `126345`. -/
@[expose] def perm126345 : FinPerm := ofOneLine [1, 2, 6, 3, 4, 5] (by decide) (by decide)
@[simp] theorem len_perm654321 : perm654321.len = 6 := rfl
@[simp] theorem len_perm126345 : perm126345.len = 6 := rfl
/-- The Figure 3 mesh pattern `(126345, {(1, 6), (4, 5), (4, 6)})`. -/
@[expose] def figBinTreeMesh : MeshPattern := mkMesh perm126345 [(1, 6), (4, 5), (4, 6)]
/-- The `k`-node right-comb binary tree corresponding under `treeToFinPerm` to `k (k-1) ... 1`. -/
@[expose] def rightCombTree : ℕ → BinaryTree Unit
  | 0 => .nil
  | k + 1 => .nil △ rightCombTree k
@[simp] theorem numNodes_rightCombTree (k : ℕ) : (rightCombTree k).numNodes = k := by
  induction k with | zero => rfl | succ k ih => simp [rightCombTree, BinaryTree.numNodes, ih]
/-- The 6-node right-comb binary tree (`treeToFinPerm combTree6 = perm654321`). -/
@[expose] def combTree6 : BinaryTree Unit :=
  .nil △ (.nil △ (.nil △ (.nil △ (.nil △ (.nil △ .nil)))))
@[simp] theorem treeToFinPerm_combTree6 : treeToFinPerm combTree6 = perm654321 := by decide
/-- The 6-internal-node, 7-leaf binary tree from Figure 3
(`treeToFinPerm figBinTree = perm126345`). -/
@[expose] def figBinTree : BinaryTree Unit :=
  ((.nil △ .nil) △ .nil) △ (((.nil △ .nil) △ .nil) △ .nil)
@[simp] theorem treeToFinPerm_figBinTree : treeToFinPerm figBinTree = perm126345 := by decide
/-- The decreasing permutation `k (k-1) ... 1` of length `k`. -/
@[expose] def decreasingFinPerm (k : ℕ) : FinPerm := ofPerm (Fin.revPerm : Equiv.Perm (Fin k))
@[simp] theorem len_decreasingFinPerm (k : ℕ) : (decreasingFinPerm k).len = k := rfl

private lemma containsClassical_decreasingFinPerm_iff (π : FinPerm) (k : ℕ) :
    ContainsClassical π (decreasingFinPerm k) ↔
      ∃ e : Fin k ↪o Fin π.len, ∀ r s : Fin k, r < s → π.perm (e s) < π.perm (e r) := by
  rw [containsClassical_def]
  refine exists_congr fun e ↦ ⟨fun h r s hrs ↦ (isOrderIsomorphic_of_subpermAt_eq e h s r).mpr
    (by change Fin.revPerm s < Fin.revPerm r
        rwa [Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_lt_rev]), fun hdec ↦
    (flattenTuple_eq_of_isOrderIsomorphic (π.perm.injective.comp e.injective) rfl fun r s ↦ by
      change Fin.revPerm r < Fin.revPerm s ↔ π.perm (e r) < π.perm (e s)
      rw [Fin.revPerm_apply, Fin.revPerm_apply]
      exact (lt_iff_of_lt_lt (f := fun u : Fin k ↦ π.perm (e u)) (g := fun u : Fin k ↦ Fin.rev u)
        (π.perm.injective.comp e.injective) Fin.rev_injective
        (fun a b hab ↦ ⟨fun h ↦ absurd h (lt_asymm (hdec a b hab)),
          fun h ↦ absurd h (not_lt_of_gt (Fin.rev_lt_rev.mpr hab))⟩) r s).symm).symm⟩

/-- A binary tree `T` contains the `k`-node right comb `rightCombTree k` if and only if
`treeToFinPerm T` contains `decreasingFinPerm k`. -/
theorem treeContainsMinor_rightCombTree_iff (k : ℕ) (T : BinaryTree Unit) :
    TreeContainsMinor T (rightCombTree k) ↔
      ContainsClassical (treeToFinPerm T) (decreasingFinPerm k) := by
  induction k generalizing T with
  | zero =>
    simp only [rightCombTree, treeContainsMinor_nil, containsClassical_decreasingFinPerm_iff,
      true_iff]
    exact ⟨⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, fun {a} ↦ Fin.elim0 a⟩, fun r ↦ Fin.elim0 r⟩
  | succ k ihk =>
    induction T using BinaryTree.unitRecOn with
    | base =>
      simp only [rightCombTree, nil_treeContainsMinor_node, containsClassical_decreasingFinPerm_iff,
        false_iff, not_exists]; exact fun e _ ↦ Fin.elim0 (e 0)
    | ind TL TR ihTL ihTR =>
      have hstep : TreeContainsMinor (TL △ TR) (rightCombTree (k + 1)) ↔
          TreeContainsMinor TR (rightCombTree k) ∨ TreeContainsMinor TL (rightCombTree (k + 1)) ∨
            TreeContainsMinor TR (rightCombTree (k + 1)) := by
        change ((TreeContainsMinor TL .nil ∧ TreeContainsMinor TR (rightCombTree k)) ∨
          TreeContainsMinor TL (rightCombTree (k + 1)) ∨
          TreeContainsMinor TR (rightCombTree (k + 1))) ↔ _
        simp only [treeContainsMinor_nil, true_and]
      rw [hstep]; refine ⟨?_, ?_⟩
      · rintro (hRk | hTL | hTR)
        · rcases (containsClassical_decreasingFinPerm_iff _ k).mp ((ihk TR).mp hRk) with ⟨eR, hdec⟩
          rw [containsClassical_decreasingFinPerm_iff]
          let e : Fin (k + 1) ↪o Fin (treeToFinPerm (TL △ TR)).len := OrderEmbedding.ofStrictMono
            (Fin.cases (nodeRootIdx TL TR) fun r ↦ nodeRightEmb TL TR (eR r)) fun a b hab ↦ by
              cases a using Fin.cases <;> cases b using Fin.cases <;>
                first | exact absurd hab (lt_irrefl _) | exact absurd hab (Nat.not_lt_zero _) |
                  (change TL.numNodes < TL.numNodes + 1 + _; omega) |
                  exact (nodeRightEmb TL TR).strictMono (eR.strictMono (by simpa using hab))
          refine ⟨e, fun a b hab ↦ ?_⟩
          cases a using Fin.cases
          · cases b using Fin.cases with
            | zero => exact absurd hab (lt_irrefl _)
            | succ s =>
              have := val_lt_root_of_ne TL TR (i := e s.succ)
                (by change TL.numNodes + 1 + (eR s).val ≠ TL.numNodes; omega)
              have := val_perm_treeToFinPerm_root TL TR (i := e 0) rfl
              exact Fin.lt_def.mpr (by omega)
          · cases b using Fin.cases with
            | zero => exact absurd hab (Nat.not_lt_zero _)
            | succ s =>
              exact (perm_nodeRightEmb_lt_iff TL TR _ _).mpr
                (hdec _ _ (Fin.succ_lt_succ_iff.mp hab))
        · exact ContainsClassical.trans ⟨_, subpermAt_nodeLeftEmb TL TR⟩ (ihTL.mp hTL)
        · exact ContainsClassical.trans ⟨_, subpermAt_nodeRightEmb TL TR⟩ (ihTR.mp hTR)
      · rw [containsClassical_decreasingFinPerm_iff]; rintro ⟨e, hdec⟩
        rcases lt_trichotomy (e 0).val TL.numNodes with hlt0 | hEq0 | hgt0
        · have hlt_all : ∀ r : Fin (k + 1), (e r).val < TL.numNodes := fun r ↦ by
            cases r using Fin.cases; · exact hlt0
            rename_i s
            have hv := (Fin.lt_def.mp (hdec 0 s.succ (Fin.lt_def.mpr (Nat.zero_lt_succ _)))).trans
              (val_lt_left_of_lt TL TR hlt0)
            by_contra hge; rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with hEq | hgt
            · rw [val_perm_treeToFinPerm_root TL TR hEq.symm] at hv; omega
            · have := (left_le_and_lt_root_of_gt TL TR hgt).1; omega
          exact Or.inr (Or.inl (ihTL.mpr ((containsClassical_decreasingFinPerm_iff _ _).mpr
            ⟨OrderEmbedding.ofStrictMono (fun r ↦ mkLeftIdx TL TR (hlt_all r))
              fun _ _ h ↦ e.strictMono h,
             fun r s hrs ↦ perm_mkLeftIdx_lt (hlt_all s) (hlt_all r) (hdec r s hrs)⟩)))
        · have hgt : ∀ r : Fin k, TL.numNodes < (e r.succ).val := fun r ↦
            hEq0 ▸ (e.strictMono (Fin.lt_def.mpr (Nat.zero_lt_succ _)) : (e 0).val < (e r.succ).val)
          exact Or.inl ((ihk TR).mpr ((containsClassical_decreasingFinPerm_iff _ k).mpr
            ⟨OrderEmbedding.ofStrictMono (fun r ↦ mkRightIdx TL TR (hgt r)) fun a b hab ↦
               mkRightIdx_lt (hgt a) (hgt b) (e.strictMono (Fin.succ_lt_succ_iff.mpr hab)),
             fun r s hrs ↦ perm_mkRightIdx_lt (hgt s) (hgt r)
               (hdec r.succ s.succ (Fin.succ_lt_succ_iff.mpr hrs))⟩))
        · have hgt : ∀ r : Fin (k + 1), TL.numNodes < (e r).val := fun r ↦
            hgt0.trans_le (Fin.le_iff_val_le_val.mp (e.monotone (Fin.zero_le r)))
          exact Or.inr (Or.inr (ihTR.mpr ((containsClassical_decreasingFinPerm_iff _ _).mpr
            ⟨OrderEmbedding.ofStrictMono (fun r ↦ mkRightIdx TL TR (hgt r))
              fun a b hab ↦ mkRightIdx_lt (hgt a) (hgt b) (e.strictMono hab),
             fun r s hrs ↦ perm_mkRightIdx_lt (hgt s) (hgt r) (hdec r s hrs)⟩)))

/-- For every `231`-avoiding permutation `π`, `finPermToTree π` contains `combTree6` if and only if
`π` contains `(654321, ∅)`. -/
theorem treeContainsMinor_combTree6_iff {π : FinPerm} (hav : AvoidsClassical π perm231) :
    TreeContainsMinor (finPermToTree π) combTree6 ↔ ContainsMesh π (classicalMesh perm654321) := by
  have hcomb : combTree6 = rightCombTree 6 := rfl
  have hdec6 : decreasingFinPerm 6 = perm654321 := by decide
  rw [hcomb, treeContainsMinor_rightCombTree_iff, treeToFinPerm_finPermToTree hav, hdec6,
    containsMesh_classicalMesh_iff]

private lemma strictMono_fin_of_lt_succ {k : ℕ} {α : Type*} [Preorder α] {f : Fin k → α}
    (h : ∀ i : ℕ, (hi : i + 1 < k) → f ⟨i, by omega⟩ < f ⟨i + 1, hi⟩) : StrictMono f := by
  intro a b hab; obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + d + 1 :=
    ⟨b.val - a.val - 1, by have : a.val < b.val := hab; omega⟩
  induction d generalizing b with
  | zero => rw [show b = ⟨a.val + 1, by omega⟩ from Fin.ext (by omega)]; exact h a.val (by omega)
  | succ d ih =>
    let m : Fin k := ⟨a.val + d + 1, by omega⟩
    have hm : a < m := Fin.lt_def.mpr (by change a.val < a.val + d + 1; omega)
    rw [show b = ⟨a.val + d + 1 + 1, by omega⟩ from Fin.ext (by omega)]
    exact (ih hm rfl).trans (h (a.val + d + 1) (by omega))
private lemma subpermAt_eq_of_strictMono_symm {π p : FinPerm} (e : Fin p.len ↪o Fin π.len)
    (hs : StrictMono (fun r : Fin p.len ↦ π.perm (e (p.perm.symm r)))) : π.subpermAt e = p :=
  (flattenTuple_eq_of_isOrderIsomorphic (π.perm.injective.comp e.injective) rfl fun a b ↦ by
    change p.perm a < p.perm b ↔ π.perm (e a) < π.perm (e b)
    simpa only [Equiv.symm_apply_apply] using (hs.lt_iff_lt (a := p.perm a) (b := p.perm b)).symm
  ).symm
private lemma strictMono_perm_symm_of_subpermAt_eq {π p : FinPerm}
    (e : Fin p.len ↪o Fin π.len) (hsub : π.subpermAt e = p) :
    StrictMono (fun r : Fin p.len ↦ π.perm (e (p.perm.symm r))) := fun r₁ r₂ hr ↦
  (isOrderIsomorphic_of_subpermAt_eq e hsub (p.perm.symm r₁) (p.perm.symm r₂)).mpr
    (by simpa using hr)
private lemma hout_of_between {π p : FinPerm} {e : Fin p.len ↪o Fin π.len} {z : Fin π.len}
    (a : ℕ) (ha0 : 0 < a) (hak : a < p.len) (hlo : e ⟨a - 1, by omega⟩ < z) (hhi : z < e ⟨a, hak⟩) :
    ∀ r : Fin p.len, e r ≠ z := fun r hEq ↦ by
  by_cases hr : r.val < a
  · exact ((e.monotone (Fin.le_iff_val_le_val.mpr (by dsimp; omega))).trans_lt hlo).ne hEq
  · exact (hhi.trans_le (e.monotone (Fin.le_iff_val_le_val.mpr (by dsimp; omega)))).ne' hEq
private lemma gridBox_fst_of_between {π p : FinPerm} {e : Fin p.len ↪o Fin π.len} {z : Fin π.len}
    (a : ℕ) (ha0 : 0 < a) (hak : a < p.len) (hlo : e ⟨a - 1, by omega⟩ < z) (hhi : z < e ⟨a, hak⟩) :
    (gridBox π e z).1 = ⟨a, by omega⟩ :=
  (gridBox_fst_eq_iff (hout_of_between a ha0 hak hlo hhi) ⟨a, by omega⟩).mpr
    ⟨fun r hr ↦ (e.monotone (Fin.le_iff_val_le_val.mpr (by dsimp at hr ⊢; omega))).trans_lt hlo,
     fun r hr ↦ hhi.trans_le (e.monotone (Fin.le_iff_val_le_val.mpr hr))⟩
private lemma gridBox_snd_top {π p : FinPerm} {e : Fin p.len ↪o Fin π.len}
    (hsub : π.subpermAt e = p) {z : Fin π.len} (hout : ∀ r : Fin p.len, e r ≠ z)
    {m : Fin p.len} (hpos : 0 < p.len) (hm : p.perm.symm ⟨p.len - 1, by omega⟩ = m)
    (hvz : π.perm (e m) < π.perm z) : (gridBox π e z).2 = ⟨p.len, Nat.lt_succ_self _⟩ :=
  (gridBox_snd_eq_iff hsub hout ⟨p.len, Nat.lt_succ_self _⟩).mpr ⟨fun r _ ↦
    (((strictMono_perm_symm_of_subpermAt_eq e hsub).monotone
      (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt r.isLt))).trans_eq
      (by rw [hm])).trans_lt hvz, fun r hr ↦ absurd hr (not_le_of_gt r.isLt)⟩
private lemma shading_elim {π p : FinPerm} {e : Fin p.len ↪o Fin π.len}
    (hsub : π.subpermAt e = p) {z : Fin π.len} (hout : ∀ r : Fin p.len, e r ≠ z)
    {a b : ℕ} (ha0 : 0 < a) (hak : a < p.len) (hb0 : 0 < b) (hbp : b ≤ p.len)
    (hfst : (gridBox π e z).1.val = a) (hsnd : (gridBox π e z).2.val = b) :
    e ⟨a - 1, by omega⟩ < z ∧ z < e ⟨a, hak⟩ ∧
      π.perm (e (p.perm.symm ⟨b - 1, by omega⟩)) < π.perm z := by
  have h1 := (gridBox_fst_eq_iff hout ⟨a, by omega⟩).mp (Fin.ext hfst)
  have h2 := ((gridBox_snd_eq_iff hsub hout ⟨b, Nat.lt_succ_of_le hbp⟩).mp (Fin.ext hsnd)).1
    ⟨b - 1, by omega⟩ (by dsimp; omega)
  exact ⟨h1.1 ⟨a - 1, by omega⟩ (by dsimp; omega), h1.2 ⟨a, hak⟩ (by dsimp; omega), h2⟩
private def leftTree2 : BinaryTree Unit := (.nil △ .nil) △ .nil
private def treePerm123 : FinPerm := ofOneLine [1, 2, 3] (by decide) (by decide)
private def leftTree3 : BinaryTree Unit := leftTree2 △ .nil
private def leftTree3Mesh : MeshPattern := mkMesh treePerm123 [(1, 3)]
private lemma mem_shading_leftTree3Mesh
    {box : Fin (leftTree3Mesh.patt.len + 1) × Fin (leftTree3Mesh.patt.len + 1)} :
    box ∈ leftTree3Mesh.shading ↔ box.1.val = 1 ∧ box.2.val = 3 := by revert box; decide
private lemma mem_shading_figBinTreeMesh
    {box : Fin (figBinTreeMesh.patt.len + 1) × Fin (figBinTreeMesh.patt.len + 1)} :
    box ∈ figBinTreeMesh.shading ↔ (box.1.val = 1 ∧ box.2.val = 6) ∨
      (box.1.val = 4 ∧ box.2.val = 5) ∨ (box.1.val = 4 ∧ box.2.val = 6) := by revert box; decide
private lemma containsClassical_perm12_iff (π : FinPerm) :
    ContainsClassical π perm12 ↔ ∃ i₀ i₁ : Fin π.len, i₀ < i₁ ∧ π.perm i₀ < π.perm i₁ := by
  rw [containsClassical_def]
  refine ⟨fun ⟨e, hsub⟩ ↦ ⟨e ⟨0, by decide⟩, e ⟨1, by decide⟩, e.strictMono (by decide),
    (isOrderIsomorphic_of_subpermAt_eq e hsub ⟨0, by decide⟩ ⟨1, by decide⟩).mpr (by decide)⟩, ?_⟩
  rintro ⟨i₀, i₁, hi, hv⟩
  let e : Fin perm12.len ↪o Fin π.len := OrderEmbedding.ofStrictMono
    (fun r ↦ if r.val = 0 then i₀ else i₁) fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | exact hi
  have hs0 : perm12.perm.symm ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
  have hs1 : perm12.perm.symm ⟨1, by decide⟩ = ⟨1, by decide⟩ := by decide
  refine ⟨e, subpermAt_eq_of_strictMono_symm e fun a b hab ↦ ?_⟩
  rcases a with ⟨va, hva⟩; rcases b with ⟨vb, hvb⟩
  have hlen2 : (va = 0 ∧ vb = 1) := by have : perm12.len = 2 := rfl; change va < vb at hab; omega
  rcases hlen2 with ⟨rfl, rfl⟩
  change π.perm (e (perm12.perm.symm ⟨0, by decide⟩)) <
    π.perm (e (perm12.perm.symm ⟨1, by decide⟩)); rw [hs0, hs1]; exact hv
private lemma containsMesh_leftTree3Mesh_iff (π : FinPerm) :
    ContainsMesh π leftTree3Mesh ↔
      ∃ i₀ i₁ i₂ : Fin π.len, i₀ < i₁ ∧ i₁ < i₂ ∧ π.perm i₀ < π.perm i₁ ∧ π.perm i₁ < π.perm i₂ ∧
        ∀ z : Fin π.len, i₀ < z → z < i₁ → ¬ π.perm i₂ < π.perm z := by
  rw [containsMesh_def]; refine ⟨?_, ?_⟩
  · rintro ⟨e, hocc⟩; rcases (isMeshOccurrence_def _ _ _).mp hocc with ⟨hsub, hsh⟩
    have h := isOrderIsomorphic_of_subpermAt_eq e hsub; have hs := e.strictMono
    refine ⟨e ⟨0, by decide⟩, e ⟨1, by decide⟩, e ⟨2, by decide⟩, hs (by decide), hs (by decide),
      (h _ _).mpr (by decide), (h _ _).mpr (by decide), fun z hz0 hz1 hvz ↦ ?_⟩
    have hout := hout_of_between 1 (by decide) (by decide) hz0 hz1
    exact hsh z hout (mem_shading_leftTree3Mesh.mpr
      ⟨congrArg Fin.val (gridBox_fst_of_between 1 (by decide) (by decide) hz0 hz1), congrArg Fin.val
        (gridBox_snd_top hsub hout (by decide) (m := ⟨2, by decide⟩) (by decide) hvz)⟩)
  · rintro ⟨i₀, i₁, i₂, hi01, hi12, hv01, hv12, hforb⟩
    let e : Fin leftTree3Mesh.patt.len ↪o Fin π.len := OrderEmbedding.ofStrictMono
      (fun r ↦ if r.val = 0 then i₀ else if r.val = 1 then i₁ else i₂) fun a b hab ↦
        by fin_cases a <;> fin_cases b <;>
          first | exact absurd hab (by decide) | exact hi01 | exact hi12 | exact hi01.trans hi12
    have hs0 : leftTree3Mesh.patt.perm.symm ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
    have hs1 : leftTree3Mesh.patt.perm.symm ⟨1, by decide⟩ = ⟨1, by decide⟩ := by decide
    have hs2 : leftTree3Mesh.patt.perm.symm ⟨2, by decide⟩ = ⟨2, by decide⟩ := by decide
    have hsub : π.subpermAt e = leftTree3Mesh.patt :=
      subpermAt_eq_of_strictMono_symm e (strictMono_fin_of_lt_succ fun s hs ↦ by
        have hlen3 : leftTree3Mesh.patt.len = 3 := rfl
        rcases s with _ | _ | s
        · change π.perm (e (leftTree3Mesh.patt.perm.symm ⟨0, by decide⟩)) <
            π.perm (e (leftTree3Mesh.patt.perm.symm ⟨1, by decide⟩)); rw [hs0, hs1]; exact hv01
        · change π.perm (e (leftTree3Mesh.patt.perm.symm ⟨1, by decide⟩)) <
            π.perm (e (leftTree3Mesh.patt.perm.symm ⟨2, by decide⟩)); rw [hs1, hs2]; exact hv12
        · omega)
    refine ⟨e, (isMeshOccurrence_def _ _ _).mpr ⟨hsub, fun z hz hmem ↦ ?_⟩⟩
    rcases mem_shading_leftTree3Mesh.mp hmem with ⟨hf1, hs3⟩
    have hg := shading_elim hsub hz (by decide) (by decide) (by decide) (by decide) hf1 hs3
    rw [hs2] at hg; exact hforb z hg.1 hg.2.1 hg.2.2
private lemma containsMesh_figBinTreeMesh_iff (π : FinPerm) :
    ContainsMesh π figBinTreeMesh ↔
      ∃ i₀ i₁ i₂ i₃ i₄ i₅ : Fin π.len,
        i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄ ∧ i₄ < i₅ ∧
        π.perm i₀ < π.perm i₁ ∧ π.perm i₁ < π.perm i₃ ∧ π.perm i₃ < π.perm i₄ ∧
        π.perm i₄ < π.perm i₅ ∧ π.perm i₅ < π.perm i₂ ∧
        (∀ z : Fin π.len, i₀ < z → z < i₁ → ¬ π.perm i₂ < π.perm z) ∧
        (∀ z : Fin π.len, i₃ < z → z < i₄ → ¬ π.perm i₅ < π.perm z) := by
  rw [containsMesh_def]; refine ⟨?_, ?_⟩
  · rintro ⟨e, hocc⟩; rcases (isMeshOccurrence_def _ _ _).mp hocc with ⟨hsub, hsh⟩
    have h := isOrderIsomorphic_of_subpermAt_eq e hsub; have hs := e.strictMono
    refine ⟨e ⟨0, by decide⟩, e ⟨1, by decide⟩, e ⟨2, by decide⟩, e ⟨3, by decide⟩,
      e ⟨4, by decide⟩, e ⟨5, by decide⟩, hs (by decide), hs (by decide), hs (by decide),
      hs (by decide), hs (by decide), (h _ _).mpr (by decide), (h _ _).mpr (by decide),
      (h _ _).mpr (by decide), (h _ _).mpr (by decide), (h _ _).mpr (by decide),
      fun z hz0 hz1 hvz ↦ ?_, fun z hz3 hz4 hvz ↦ ?_⟩
    · have hout := hout_of_between 1 (by decide) (by decide) hz0 hz1
      exact hsh z hout (mem_shading_figBinTreeMesh.mpr (Or.inl
        ⟨congrArg Fin.val (gridBox_fst_of_between 1 (by decide) (by decide) hz0 hz1),
         congrArg Fin.val (gridBox_snd_top hsub hout (by decide) (m := ⟨2, by decide⟩)
           (by decide) hvz)⟩))
    · have hout := hout_of_between 4 (by decide) (by decide) hz3 hz4
      have hfst := gridBox_fst_of_between 4 (by decide) (by decide) hz3 hz4
      rcases lt_trichotomy (π.perm z) (π.perm (e ⟨2, by decide⟩)) with hlt2 | hEq2 | hgt2
      · have hsnd : (gridBox π e z).2 = ⟨5, by decide⟩ :=
          (gridBox_snd_eq_iff hsub hout ⟨5, by decide⟩).mpr ⟨fun r hr ↦ by
            have hle : r ≤ ⟨4, by decide⟩ := Fin.le_iff_val_le_val.mpr (by dsimp at hr ⊢; omega)
            have hs : figBinTreeMesh.patt.perm.symm ⟨4, by decide⟩ = ⟨5, by decide⟩ := by decide
            exact (((strictMono_perm_symm_of_subpermAt_eq e hsub).monotone hle).trans_eq
              (by rw [hs])).trans_lt hvz, fun r hr ↦ by
            have hr5 : r = ⟨5, by decide⟩ :=
              Fin.ext (by have : r.val < 6 := r.isLt; dsimp at hr ⊢; omega)
            have hs : figBinTreeMesh.patt.perm.symm ⟨5, by decide⟩ = ⟨2, by decide⟩ := by decide
            exact hr5 ▸ hs ▸ hlt2⟩
        exact hsh z hout (mem_shading_figBinTreeMesh.mpr
          (Or.inr (Or.inl ⟨congrArg Fin.val hfst, congrArg Fin.val hsnd⟩)))
      · exact hout ⟨2, by decide⟩ (π.perm.injective hEq2.symm)
      · exact hsh z hout (mem_shading_figBinTreeMesh.mpr (Or.inr (Or.inr ⟨congrArg Fin.val hfst,
          congrArg Fin.val (gridBox_snd_top hsub hout (by decide) (m := ⟨2, by decide⟩)
            (by decide) hgt2)⟩)))
  · rintro ⟨i₀, i₁, i₂, i₃, i₄, i₅, hi01, hi12, hi23, hi34, hi45,
      hv01, hv13, hv34, hv45, hv52, hf16, hf4⟩
    let pts : Fin figBinTreeMesh.patt.len → Fin π.len := fun r ↦
      if r.val = 0 then i₀ else if r.val = 1 then i₁ else if r.val = 2 then i₂
      else if r.val = 3 then i₃ else if r.val = 4 then i₄ else i₅
    let e : Fin figBinTreeMesh.patt.len ↪o Fin π.len := OrderEmbedding.ofStrictMono pts <|
      strictMono_fin_of_lt_succ fun s hs ↦ by
        rcases s with _ | _ | _ | _ | _ | s
        · exact hi01
        · exact hi12
        · exact hi23
        · exact hi34
        · exact hi45
        · have : figBinTreeMesh.patt.len = 6 := rfl; omega
    have hlen6 : figBinTreeMesh.patt.len = 6 := rfl
    have hs : figBinTreeMesh.patt.perm.symm ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧
        figBinTreeMesh.patt.perm.symm ⟨1, by decide⟩ = ⟨1, by decide⟩ ∧
        figBinTreeMesh.patt.perm.symm ⟨2, by decide⟩ = ⟨3, by decide⟩ ∧
        figBinTreeMesh.patt.perm.symm ⟨3, by decide⟩ = ⟨4, by decide⟩ ∧
        figBinTreeMesh.patt.perm.symm ⟨4, by decide⟩ = ⟨5, by decide⟩ ∧
        figBinTreeMesh.patt.perm.symm ⟨5, by decide⟩ = ⟨2, by decide⟩ := by decide
    rcases hs with ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩
    have hsub : π.subpermAt e = figBinTreeMesh.patt := by
      refine subpermAt_eq_of_strictMono_symm e (strictMono_fin_of_lt_succ fun s hlt ↦ ?_)
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) with rfl | rfl | rfl | rfl | rfl
      · change π.perm (e (figBinTreeMesh.patt.perm.symm ⟨0, by decide⟩)) <
          π.perm (e (figBinTreeMesh.patt.perm.symm ⟨1, by decide⟩)); rw [hs0, hs1]; exact hv01
      · change π.perm (e (figBinTreeMesh.patt.perm.symm ⟨1, by decide⟩)) <
          π.perm (e (figBinTreeMesh.patt.perm.symm ⟨2, by decide⟩)); rw [hs1, hs2]; exact hv13
      · change π.perm (e (figBinTreeMesh.patt.perm.symm ⟨2, by decide⟩)) <
          π.perm (e (figBinTreeMesh.patt.perm.symm ⟨3, by decide⟩)); rw [hs2, hs3]; exact hv34
      · change π.perm (e (figBinTreeMesh.patt.perm.symm ⟨3, by decide⟩)) <
          π.perm (e (figBinTreeMesh.patt.perm.symm ⟨4, by decide⟩)); rw [hs3, hs4]; exact hv45
      · change π.perm (e (figBinTreeMesh.patt.perm.symm ⟨4, by decide⟩)) <
          π.perm (e (figBinTreeMesh.patt.perm.symm ⟨5, by decide⟩)); rw [hs4, hs5]; exact hv52
    refine ⟨e, (isMeshOccurrence_def _ _ _).mpr ⟨hsub, fun z hz hmem ↦ ?_⟩⟩
    rcases mem_shading_figBinTreeMesh.mp hmem with ⟨hf1, hs6⟩ | ⟨hf4', hs5'⟩ | ⟨hf4', hs6⟩
    · have hg := shading_elim hsub hz (by decide) (by decide) (by decide) (by decide) hf1 hs6
      rw [hs5] at hg; exact hf16 z hg.1 hg.2.1 hg.2.2
    · have hg := shading_elim hsub hz (by decide) (by decide) (by decide) (by decide) hf4' hs5'
      rw [hs4] at hg; exact hf4 z hg.1 hg.2.1 hg.2.2
    · have hg := shading_elim hsub hz (by decide) (by decide) (by decide) (by decide) hf4' hs6
      rw [hs5] at hg; exact hf4 z hg.1 hg.2.1 (hv52.trans hg.2.2)
private lemma numNodes_lt_nodeRightEmb (L R : BinaryTree Unit) (a : Fin (treeToFinPerm R).len) :
    L.numNodes < (nodeRightEmb L R a).val := by change L.numNodes < L.numNodes + 1 + _; omega
private lemma lift_forb_left {L R : BinaryTree Unit} {a b c : Fin (treeToFinPerm L).len}
    (hf : ∀ z, a < z → z < b → ¬ (treeToFinPerm L).perm c < (treeToFinPerm L).perm z) :
    ∀ z : Fin (treeToFinPerm (L △ R)).len, nodeLeftEmb L R a < z → z < nodeLeftEmb L R b →
      ¬ (treeToFinPerm (L △ R)).perm (nodeLeftEmb L R c) < (treeToFinPerm (L △ R)).perm z :=
  fun z hz0 hz1 hvz ↦
    have hzL : z.val < L.numNodes :=
      (Fin.lt_def.mp hz1).trans (b.isLt.trans_eq (len_treeToFinPerm L))
    hf (mkLeftIdx L R hzL) hz0 hz1 ((perm_nodeLeftEmb_lt_iff L R c (mkLeftIdx L R hzL)).mp hvz)
private lemma lift_forb_right {L R : BinaryTree Unit} {a b c : Fin (treeToFinPerm R).len}
    (hf : ∀ z, a < z → z < b → ¬ (treeToFinPerm R).perm c < (treeToFinPerm R).perm z) :
    ∀ z : Fin (treeToFinPerm (L △ R)).len, nodeRightEmb L R a < z → z < nodeRightEmb L R b →
      ¬ (treeToFinPerm (L △ R)).perm (nodeRightEmb L R c) < (treeToFinPerm (L △ R)).perm z :=
  fun z hz0 hz1 hvz ↦
    have hzR : L.numNodes < z.val := (numNodes_lt_nodeRightEmb L R a).trans hz0
    hf (mkRightIdx L R hzR) ((nodeRightEmb L R).lt_iff_lt.mp (by rwa [nodeRightEmb_mkRightIdx]))
      ((nodeRightEmb L R).lt_iff_lt.mp (by rwa [nodeRightEmb_mkRightIdx]))
      ((perm_nodeRightEmb_lt_iff L R c _).mp (by rwa [nodeRightEmb_mkRightIdx]))
private lemma proj_forb_left {L R : BinaryTree Unit} {a b c : Fin (treeToFinPerm L).len}
    (hf : ∀ z : Fin (treeToFinPerm (L △ R)).len, nodeLeftEmb L R a < z → z < nodeLeftEmb L R b →
      ¬ (treeToFinPerm (L △ R)).perm (nodeLeftEmb L R c) < (treeToFinPerm (L △ R)).perm z) :
    ∀ z, a < z → z < b → ¬ (treeToFinPerm L).perm c < (treeToFinPerm L).perm z :=
  fun z hz0 hz1 hvz ↦ hf (nodeLeftEmb L R z) hz0 hz1 ((perm_nodeLeftEmb_lt_iff L R c z).mpr hvz)
private lemma proj_forb_right {L R : BinaryTree Unit} {x y w : Fin (treeToFinPerm (L △ R)).len}
    (hx : L.numNodes < x.val) (hy : L.numNodes < y.val) (hw : L.numNodes < w.val)
    (hf : ∀ z, x < z → z < y → ¬ (treeToFinPerm (L △ R)).perm w < (treeToFinPerm (L △ R)).perm z) :
    ∀ z : Fin (treeToFinPerm R).len, mkRightIdx L R hx < z → z < mkRightIdx L R hy →
      ¬ (treeToFinPerm R).perm (mkRightIdx L R hw) < (treeToFinPerm R).perm z :=
  fun z hz0 hz1 hvz ↦ hf (nodeRightEmb L R z)
    (by rw [← nodeRightEmb_mkRightIdx L R hx]; exact (nodeRightEmb L R).strictMono hz0)
    (by rw [← nodeRightEmb_mkRightIdx L R hy]; exact (nodeRightEmb L R).strictMono hz1)
    (by rw [← nodeRightEmb_mkRightIdx L R hw]; exact (perm_nodeRightEmb_lt_iff L R _ z).mpr hvz)
private lemma treeContainsMinor_leftTree2_iff (T : BinaryTree Unit) :
    TreeContainsMinor T leftTree2 ↔ ContainsClassical (treeToFinPerm T) perm12 := by
  induction T using BinaryTree.unitRecOn with
  | base => simp [leftTree2, containsClassical_perm12_iff]
  | ind TL TR ihL ihR =>
    change (TreeContainsMinor TL (.nil △ .nil) ∧ TreeContainsMinor TR .nil) ∨
        TreeContainsMinor TL leftTree2 ∨ TreeContainsMinor TR leftTree2 ↔ _
    simp only [treeContainsMinor_nil, and_true, ihL, ihR, containsClassical_perm12_iff]
    refine ⟨?_, ?_⟩
    · rintro (hTL1 | ⟨a, b, hab, hv⟩ | ⟨a, b, hab, hv⟩)
      · have hpos : 0 < TL.numNodes := hTL1.numNodes_le
        let i₀ : Fin (treeToFinPerm (TL △ TR)).len :=
          ⟨0, by simp only [len_treeToFinPerm, BinaryTree.numNodes]; omega⟩
        have := val_lt_left_of_lt TL TR (i := i₀) hpos
        have := val_perm_treeToFinPerm_root TL TR (i := nodeRootIdx TL TR) rfl
        exact ⟨i₀, nodeRootIdx TL TR, Fin.lt_def.mpr hpos, Fin.lt_def.mpr (by omega)⟩
      · exact ⟨nodeLeftEmb TL TR a, nodeLeftEmb TL TR b, (nodeLeftEmb TL TR).strictMono hab,
          (perm_nodeLeftEmb_lt_iff TL TR a b).mpr hv⟩
      · exact ⟨nodeRightEmb TL TR a, nodeRightEmb TL TR b, (nodeRightEmb TL TR).strictMono hab,
          (perm_nodeRightEmb_lt_iff TL TR a b).mpr hv⟩
    · rintro ⟨i₀, i₁, hi, hv⟩
      rcases lt_trichotomy i₀.val TL.numNodes with hlt | hEq | hgt
      · rcases TL with _ | ⟨⟨⟩, l, r⟩; · simp [BinaryTree.numNodes] at hlt
        · exact Or.inl (Or.inl ⟨treeContainsMinor_nil l, treeContainsMinor_nil r⟩)
      · exact absurd hEq (ne_numNodes_of_perm_lt hv)
      · exact Or.inr (Or.inr ⟨mkRightIdx TL TR hgt, mkRightIdx TL TR (hgt.trans hi),
          mkRightIdx_lt hgt (hgt.trans hi) hi, perm_mkRightIdx_lt hgt (hgt.trans hi) hv⟩)
private lemma treeContainsMinor_leftTree3_iff (T : BinaryTree Unit) :
    TreeContainsMinor T leftTree3 ↔ ContainsMesh (treeToFinPerm T) leftTree3Mesh := by
  induction T using BinaryTree.unitRecOn with
  | base => simp [leftTree3, containsMesh_leftTree3Mesh_iff]
  | ind TL TR ihL ihR =>
    change (TreeContainsMinor TL leftTree2 ∧ TreeContainsMinor TR .nil) ∨
        TreeContainsMinor TL leftTree3 ∨ TreeContainsMinor TR leftTree3 ↔ _
    simp only [treeContainsMinor_nil, and_true, treeContainsMinor_leftTree2_iff, ihL, ihR,
      containsClassical_perm12_iff, containsMesh_leftTree3Mesh_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨a, b, hab, hv⟩ | ⟨a, b, c, hab, hbc, hvab, hvbc, hf⟩ |
        ⟨a, b, c, hab, hbc, hvab, hvbc, hf⟩)
      · have hb_lt : (nodeLeftEmb TL TR b).val < TL.numNodes :=
          b.isLt.trans_eq (len_treeToFinPerm TL)
        have := val_lt_left_of_lt TL TR hb_lt
        have := val_perm_treeToFinPerm_root TL TR (i := nodeRootIdx TL TR) rfl
        refine ⟨nodeLeftEmb TL TR a, nodeLeftEmb TL TR b, nodeRootIdx TL TR,
          (nodeLeftEmb TL TR).strictMono hab, hb_lt, (perm_nodeLeftEmb_lt_iff TL TR a b).mpr hv,
          Fin.lt_def.mpr (by omega), fun z _ hz1 hvz ↦ ?_⟩
        have := val_lt_root_of_ne TL TR ((Fin.lt_def.mp hz1).trans hb_lt).ne
        exact absurd (Fin.lt_def.mp hvz) (by omega)
      · let f := nodeLeftEmb TL TR; have h := perm_nodeLeftEmb_lt_iff TL TR
        exact ⟨f a, f b, f c, f.strictMono hab, f.strictMono hbc, (h _ _).mpr hvab,
          (h _ _).mpr hvbc, lift_forb_left hf⟩
      · let f := nodeRightEmb TL TR; have h := perm_nodeRightEmb_lt_iff TL TR
        exact ⟨f a, f b, f c, f.strictMono hab, f.strictMono hbc, (h _ _).mpr hvab,
          (h _ _).mpr hvbc, lift_forb_right hf⟩
    · rintro ⟨i₀, i₁, i₂, hi01, hi12, hv01, hv12, hf⟩
      by_cases hL : i₂.val < TL.numNodes
      · have h1L := (Fin.lt_def.mp hi12).trans hL; have h0L := (Fin.lt_def.mp hi01).trans h1L
        exact Or.inr (Or.inl ⟨mkLeftIdx TL TR h0L, mkLeftIdx TL TR h1L, mkLeftIdx TL TR hL, hi01,
          hi12, perm_mkLeftIdx_lt h0L h1L hv01, perm_mkLeftIdx_lt h1L hL hv12, proj_forb_left hf⟩)
      · by_cases hR : TL.numNodes < i₀.val
        · have h1R := hR.trans hi01; have h2R := h1R.trans hi12
          exact Or.inr (Or.inr ⟨mkRightIdx TL TR hR, mkRightIdx TL TR h1R, mkRightIdx TL TR h2R,
            mkRightIdx_lt hR h1R hi01, mkRightIdx_lt h1R h2R hi12, perm_mkRightIdx_lt hR h1R hv01,
            perm_mkRightIdx_lt h1R h2R hv12, proj_forb_right hR h1R h2R hf⟩)
        · have hne0 := ne_numNodes_of_perm_lt hv01; have hne1 := ne_numNodes_of_perm_lt hv12
          have hi0L : i₀.val < TL.numNodes := by omega
          have hi1L : i₁.val < TL.numNodes := by
            by_contra hge; have hi1R : TL.numNodes < i₁.val := by omega
            have := val_lt_root_of_ne TL TR (hi1R.trans hi12).ne'
            have := val_perm_treeToFinPerm_root TL TR (i := nodeRootIdx TL TR) rfl
            exact hf (nodeRootIdx TL TR) (Fin.lt_def.mpr hi0L) (Fin.lt_def.mpr hi1R)
              (Fin.lt_def.mpr (by omega))
          exact Or.inl ⟨mkLeftIdx TL TR hi0L, mkLeftIdx TL TR hi1L, hi01,
            perm_mkLeftIdx_lt hi0L hi1L hv01⟩
private lemma lift_figBinTreeMesh {L R S : BinaryTree Unit}
    (f : Fin (treeToFinPerm S).len ↪o Fin (treeToFinPerm (L △ R)).len)
    (hf : (treeToFinPerm (L △ R)).subpermAt f = treeToFinPerm S)
    (hlift : ∀ a b c : Fin (treeToFinPerm S).len,
      (∀ z, a < z → z < b → ¬ (treeToFinPerm S).perm c < (treeToFinPerm S).perm z) →
      ∀ z : Fin (treeToFinPerm (L △ R)).len, f a < z → z < f b →
        ¬ (treeToFinPerm (L △ R)).perm (f c) < (treeToFinPerm (L △ R)).perm z)
    (hm : ContainsMesh (treeToFinPerm S) figBinTreeMesh) :
    ContainsMesh (treeToFinPerm (L △ R)) figBinTreeMesh := by
  rcases (containsMesh_figBinTreeMesh_iff _).mp hm with
    ⟨a₀, a₁, a₂, a₃, a₄, a₅, ha01, ha12, ha23, ha34, ha45,
      hva01, hva13, hva34, hva45, hva52, hfa16, hfa4⟩
  have h := isOrderIsomorphic_of_subpermAt_eq f hf
  exact (containsMesh_figBinTreeMesh_iff _).mpr ⟨f a₀, f a₁, f a₂, f a₃, f a₄, f a₅,
    f.strictMono ha01, f.strictMono ha12, f.strictMono ha23, f.strictMono ha34, f.strictMono ha45,
    (h _ _).mpr hva01, (h _ _).mpr hva13, (h _ _).mpr hva34, (h _ _).mpr hva45, (h _ _).mpr hva52,
    hlift _ _ _ hfa16, hlift _ _ _ hfa4⟩
private lemma treeContainsMinor_figBinTree_treeToFinPerm_iff (T : BinaryTree Unit) :
    TreeContainsMinor T figBinTree ↔ ContainsMesh (treeToFinPerm T) figBinTreeMesh := by
  induction T using BinaryTree.unitRecOn with
  | base => simp [figBinTree, containsMesh_figBinTreeMesh_iff]
  | ind TL TR ihL ihR =>
    change (TreeContainsMinor TL leftTree2 ∧ TreeContainsMinor TR leftTree3) ∨
        TreeContainsMinor TL figBinTree ∨ TreeContainsMinor TR figBinTree ↔ _
    refine ⟨?_, ?_⟩
    · rintro (⟨hL, hR⟩ | hL | hR)
      · rw [treeContainsMinor_leftTree2_iff, containsClassical_perm12_iff] at hL
        rw [treeContainsMinor_leftTree3_iff, containsMesh_leftTree3Mesh_iff] at hR
        rcases hL with ⟨l₀, l₁, hl, hvl⟩
        rcases hR with ⟨r₀, r₁, r₂, hr01, hr12, hvr01, hvr12, hfr⟩
        have hl1 : (nodeLeftEmb TL TR l₁).val < TL.numNodes :=
          l₁.isLt.trans_eq (len_treeToFinPerm TL)
        have hr0 := numNodes_lt_nodeRightEmb TL TR r₀; have := val_lt_left_of_lt TL TR hl1
        have := (left_le_and_lt_root_of_gt TL TR hr0).1
        have := (left_le_and_lt_root_of_gt TL TR (numNodes_lt_nodeRightEmb TL TR r₂)).2
        have := val_perm_treeToFinPerm_root TL TR (i := nodeRootIdx TL TR) rfl
        refine (containsMesh_figBinTreeMesh_iff _).mpr ⟨nodeLeftEmb TL TR l₀,
          nodeLeftEmb TL TR l₁, nodeRootIdx TL TR, nodeRightEmb TL TR r₀, nodeRightEmb TL TR r₁,
          nodeRightEmb TL TR r₂, (nodeLeftEmb TL TR).strictMono hl, hl1, hr0,
          (nodeRightEmb TL TR).strictMono hr01, (nodeRightEmb TL TR).strictMono hr12,
          (perm_nodeLeftEmb_lt_iff TL TR l₀ l₁).mpr hvl, Fin.lt_def.mpr (by omega),
          (perm_nodeRightEmb_lt_iff TL TR r₀ r₁).mpr hvr01,
          (perm_nodeRightEmb_lt_iff TL TR r₁ r₂).mpr hvr12, Fin.lt_def.mpr (by omega),
          fun z _ hz1 hvz ↦ ?_, lift_forb_right hfr⟩
        have := val_lt_root_of_ne TL TR ((Fin.lt_def.mp hz1).trans hl1).ne
        exact absurd (Fin.lt_def.mp hvz) (by omega)
      · exact lift_figBinTreeMesh (nodeLeftEmb TL TR) (subpermAt_nodeLeftEmb TL TR)
          (fun _ _ _ ↦ lift_forb_left) (ihL.mp hL)
      · exact lift_figBinTreeMesh (nodeRightEmb TL TR) (subpermAt_nodeRightEmb TL TR)
          (fun _ _ _ ↦ lift_forb_right) (ihR.mp hR)
    · rw [containsMesh_figBinTreeMesh_iff]
      rintro ⟨i₀, i₁, i₂, i₃, i₄, i₅, hi01, hi12, hi23, hi34, hi45,
        hv01, hv13, hv34, hv45, hv52, hf16, hf4⟩
      by_cases hL : i₅.val < TL.numNodes
      · have h4L := (Fin.lt_def.mp hi45).trans hL; have h3L := (Fin.lt_def.mp hi34).trans h4L
        have h2L := (Fin.lt_def.mp hi23).trans h3L; have h1L := (Fin.lt_def.mp hi12).trans h2L
        have h0L := (Fin.lt_def.mp hi01).trans h1L
        exact Or.inr (Or.inl (ihL.mpr ((containsMesh_figBinTreeMesh_iff _).mpr
          ⟨mkLeftIdx TL TR h0L, mkLeftIdx TL TR h1L, mkLeftIdx TL TR h2L,
           mkLeftIdx TL TR h3L, mkLeftIdx TL TR h4L, mkLeftIdx TL TR hL, hi01, hi12, hi23, hi34,
           hi45, perm_mkLeftIdx_lt h0L h1L hv01, perm_mkLeftIdx_lt h1L h3L hv13,
           perm_mkLeftIdx_lt h3L h4L hv34, perm_mkLeftIdx_lt h4L hL hv45,
           perm_mkLeftIdx_lt hL h2L hv52, proj_forb_left hf16, proj_forb_left hf4⟩)))
      · by_cases hR : TL.numNodes < i₀.val
        · have h1R := hR.trans hi01; have h2R := h1R.trans hi12; have h3R := h2R.trans hi23
          have h4R := h3R.trans hi34; have h5R := h4R.trans hi45
          exact Or.inr (Or.inr (ihR.mpr ((containsMesh_figBinTreeMesh_iff _).mpr
            ⟨mkRightIdx TL TR hR, mkRightIdx TL TR h1R, mkRightIdx TL TR h2R,
             mkRightIdx TL TR h3R, mkRightIdx TL TR h4R, mkRightIdx TL TR h5R,
             mkRightIdx_lt hR h1R hi01, mkRightIdx_lt h1R h2R hi12, mkRightIdx_lt h2R h3R hi23,
             mkRightIdx_lt h3R h4R hi34, mkRightIdx_lt h4R h5R hi45,
             perm_mkRightIdx_lt hR h1R hv01, perm_mkRightIdx_lt h1R h3R hv13,
             perm_mkRightIdx_lt h3R h4R hv34, perm_mkRightIdx_lt h4R h5R hv45,
             perm_mkRightIdx_lt h5R h2R hv52, proj_forb_right hR h1R h2R hf16,
             proj_forb_right h3R h4R h5R hf4⟩)))
        · have hi0L : i₀.val < TL.numNodes := by
            have := ne_numNodes_of_perm_lt (hv01.trans (hv13.trans (hv34.trans (hv45.trans hv52))))
            omega
          have hi5R : TL.numNodes < i₅.val := by have := ne_numNodes_of_perm_lt hv52; omega
          have hi1L : i₁.val < TL.numNodes := by
            by_contra hge
            have hi1R : TL.numNodes < i₁.val := by
              have := ne_numNodes_of_perm_lt (hv13.trans (hv34.trans (hv45.trans hv52))); omega
            have := val_lt_root_of_ne TL TR (hi1R.trans hi12).ne'
            have := val_perm_treeToFinPerm_root TL TR (i := nodeRootIdx TL TR) rfl
            exact hf16 (nodeRootIdx TL TR) (Fin.lt_def.mpr hi0L) (Fin.lt_def.mpr hi1R)
              (Fin.lt_def.mpr (by omega))
          have hi3R : TL.numNodes < i₃.val := by
            by_contra hle
            have hi3L : i₃.val < TL.numNodes := by
              have := ne_numNodes_of_perm_lt (hv34.trans (hv45.trans hv52)); omega
            have := val_lt_left_of_lt TL TR ((Fin.lt_def.mp hi23).trans hi3L)
            have := (left_le_and_lt_root_of_gt TL TR hi5R).1
            exact absurd (Fin.lt_def.mp hv52) (by omega)
          have hi4R : TL.numNodes < i₄.val := hi3R.trans hi34
          rw [treeContainsMinor_leftTree2_iff, treeContainsMinor_leftTree3_iff,
            containsClassical_perm12_iff, containsMesh_leftTree3Mesh_iff]
          exact Or.inl ⟨⟨mkLeftIdx TL TR hi0L, mkLeftIdx TL TR hi1L, hi01,
              perm_mkLeftIdx_lt hi0L hi1L hv01⟩,
            ⟨mkRightIdx TL TR hi3R, mkRightIdx TL TR hi4R, mkRightIdx TL TR hi5R,
              mkRightIdx_lt hi3R hi4R hi34, mkRightIdx_lt hi4R hi5R hi45,
              perm_mkRightIdx_lt hi3R hi4R hv34, perm_mkRightIdx_lt hi4R hi5R hv45,
              proj_forb_right hi3R hi4R hi5R hf4⟩⟩

/-- For every `231`-avoiding permutation `π`, `finPermToTree π` contains `figBinTree` if and only if
`π` contains `figBinTreeMesh = (126345, {(1, 6), (4, 5), (4, 6)})`. -/
theorem treeContainsMinor_figBinTree_iff {π : FinPerm} (hav : AvoidsClassical π perm231) :
    TreeContainsMinor (finPermToTree π) figBinTree ↔ ContainsMesh π figBinTreeMesh := by
  rw [treeContainsMinor_figBinTree_treeToFinPerm_iff, treeToFinPerm_finPermToTree hav]

private lemma filter_avoidsSet_pair {n : ℕ} {m : MeshPattern} {t : BinaryTree Unit}
    (hm : ∀ {π : FinPerm}, AvoidsClassical π perm231 →
      (TreeContainsMinor (finPermToTree π) t ↔ ContainsMesh π m)) :
    ((permsOfLen n).filter fun π ↦
        ∀ mp ∈ ({classicalMesh perm231, m} : Finset MeshPattern), AvoidsMesh π mp) =
      (permsOfLen n).filter fun π ↦
        AvoidsClassical π perm231 ∧ TreeAvoidsMinor (finPermToTree π) t := by
  ext π; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, avoidsMesh_iff, containsMesh_classicalMesh_iff,
    ← avoidsClassical_iff, treeAvoidsMinor_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun hav ↦ not_congr (hm hav).symm

/-- Unconditional all-`n` Wilf-equivalence between `Av(231, 654321)` and
`Av(231, (126345, {(1, 6), (4, 5), (4, 6)}))` from Section 2.2 and Figure 3. -/
theorem card_avoids_231_654321_eq_card_avoids_231_figBinTreeMesh (n : ℕ) :
    ((permsOfLen n).filter fun π ↦
      ∀ mp ∈ ({classicalMesh perm231, classicalMesh perm654321} : Finset MeshPattern),
        AvoidsMesh π mp).card =
    ((permsOfLen n).filter fun π ↦
      ∀ mp ∈ ({classicalMesh perm231, figBinTreeMesh} : Finset MeshPattern),
        AvoidsMesh π mp).card := by
  rw [filter_avoidsSet_pair (fun h ↦ treeContainsMinor_combTree6_iff h),
    filter_avoidsSet_pair (fun h ↦ treeContainsMinor_figBinTree_iff h),
    card_permsOfLen_treeAvoidsMinor_eq_treeAvoidsFinset,
    card_permsOfLen_treeAvoidsMinor_eq_treeAvoidsFinset]
  exact card_treeAvoidsFinset_eq_of_numNodes_eq
    (by decide : combTree6.numNodes = figBinTree.numNodes) n

end Papers.arxiv_2411_17778
