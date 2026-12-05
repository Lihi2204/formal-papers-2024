module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Istrate, "A Language-Theoretic
   Approach to the Heapability of Signed Permutations", arXiv:2405.14275,
   https://arxiv.org/abs/2405.14275v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Rat
public import Papers.arxiv_2405_14275.Defs
public import Papers.arxiv_2405_14275.SignedHeap

/-!
# Connection Between Greedy Signed Heap Forests and the Signed Hammersley Process

This module formalizes Section 5.2 of Gabriel Istrate,
*"A Language-Theoretic Approach to the Heapability of Signed Permutations"*,
`arXiv:2405.14275v1`, connecting the greedy signed heap-forest decomposition of `σ : SignedPerm n`
to the signed Hammersley word process $H_k^{\mathrm{sign}}$, the tree-count word functional
$\mathrm{trees}_k(z)$, the Lehmer trajectory bijection `SignedPerm n ≃ SignedHammersleyTraj n`,
and the expected tree-count generating identity $Z_n^k$, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `example5_slotWords`: slot-word trace $2^+$, $1^+ 2^-$, $1^+ 1^- 2^+$ on `(1, 8, 15)`.
* `treesFormula`, `slotLetterCount_eq_valLetterCount`, `treesFormula_int_identity`,
  `posBalance_add_negBalance_eq`, `treesFormula_eq_posBalance_add_negBalance`,
  `treeCount_eq_treesFormula_slotWordAsc`, `treeCount_eq_treesFormula_slotWordDesc`.
* `descRank`, `trajOfSignedPerm`, `slotWordAsc_eq_reverse_slotWordDesc`,
  `slotWordDesc_greedy_eq_evalSignedTraj`, `slotWordAsc_greedy_eq_reverse_evalSignedTraj`.
* `trajOfSignedPerm_injective`, `signedPermTrajEquiv`, `card_signedPerm_slotWordDesc_eq_series`,
  `sum_signedPermArityHeapNumber_eq_sum_series_mul_treesFormula`, `expectedSignedHeapTrees`,
  `expectedSignedHeapTrees_eq_scalingZ`.

## Source correspondence

* `combheap.tex:753-757` (Section 5.2, slot-word encoding and Example 5): `example5_slotWords`,
  `slotWordAsc_eq_reverse_slotWordDesc`.
* `combheap.tex:759-772` (Observation `\label{obs-final}`, Footnote 1, tree-count formula, and
  Equation `\label{scaling-trees}`): `treesFormula`, `treesFormula_int_identity`,
  `treesFormula_eq_posBalance_add_negBalance`, `slotWordDesc_greedy_eq_evalSignedTraj`,
  `signedPermTrajEquiv`, `card_signedPerm_slotWordDesc_eq_series`,
  `expectedSignedHeapTrees_eq_scalingZ`.

## Formalization Notes

None (Footnote 1 of `combheap.tex:760` notes the ascending vs. descending slot-word reversal
between left-subtraction and right-subtraction in $H_k^{\mathrm{sign}}$, formalized in
`slotWordAsc_eq_reverse_slotWordDesc` and `slotWordDesc_greedy_eq_evalSignedTraj`).
-/

public section

namespace Papers.arxiv_2405_14275

open PaperLib
open PaperLib.HeapForest

/-! ### Slot-word example on the three prefix trees of `(1, 8, 15)` -/

/-- For the three prefix trees `(1)`, `(1, 8)`, and `(1, 8, 15)` with node signs `(-, +, -)` and
slot polarities `!(sign i)`, the ascending binary slot words are $2^+$, $1^+ 2^-$, and
$1^+ 1^- 2^+$. -/
theorem example5_slotWords :
    let X₁ : Fin 1 → ℕ := ![1]; let τ₁ : Fin 1 → Bool := ![true]
    let X₂ : Fin 2 → ℕ := ![1, 8]; let τ₂ : Fin 2 → Bool := ![true, false]
    HeapForest.slotWordAsc 2 X₁ (fun i ↦ !(τ₁ i))
        (HeapForest.greedySignedHeapParentMap 2 true X₁ τ₁) = [posLetter 2 2] ∧
      HeapForest.slotWordAsc 2 X₂ (fun i ↦ !(τ₂ i))
        (HeapForest.greedySignedHeapParentMap 2 true X₂ τ₂) = [posLetter 2 1, negLetter 2 2] ∧
      HeapForest.slotWordAsc 2 exampleNodesSeq (fun i ↦ !(exampleNodesSigns i))
        (HeapForest.greedySignedHeapParentMap 2 true exampleNodesSeq exampleNodesSigns) =
        [posLetter 2 1, negLetter 2 1, posLetter 2 2] := by
  intro X₁ τ₁ X₂ τ₂; rw [exampleNodesSeq_def, exampleNodesSigns_def]; decide

/-! ### Word tree-count formula and signed balance decomposition -/

/-- Combinatorial tree-count word functional
$\mathrm{trees}_k(z) = |z|_k - \sum_{i=1}^k (i - 1)\,|z|_{k-i}$. -/
def treesFormula (k : ℕ) (z : List (SignedLetter k)) : ℕ :=
  HeapForest.slotLetterCount z k -
    ∑ i ∈ Finset.Icc 1 k, (i - 1) * HeapForest.slotLetterCount z (k - i)
theorem treesFormula_def (k : ℕ) : treesFormula k = fun z ↦
    HeapForest.slotLetterCount z k -
      ∑ i ∈ Finset.Icc 1 k, (i - 1) * HeapForest.slotLetterCount z (k - i) := by rfl
@[grind =] theorem treesFormula_apply (k : ℕ) (z : List (SignedLetter k)) :
    treesFormula k z = HeapForest.slotLetterCount z k -
      ∑ i ∈ Finset.Icc 1 k, (i - 1) * HeapForest.slotLetterCount z (k - i) := by rfl

/-- `HeapForest.slotLetterCount` agrees with the unsigned value count `valLetterCount`. -/
@[simp, grind =] theorem slotLetterCount_eq_valLetterCount {k : ℕ} (z : List (SignedLetter k))
    (j : Fin (k + 1)) : HeapForest.slotLetterCount z j.val = valLetterCount z j := by
  rw [HeapForest.slotLetterCount_eq_count_add_count, valLetterCount_apply, letterCount_apply,
    letterCount_apply]

/-- Displayed integer reorganization
$|z|_k - \sum_{i=1}^k i|z|_{k-i} + \sum_{i=1}^k |z|_{k-i} = |z|_k - \sum_{i=1}^k (i-1)|z|_{k-i}$. -/
theorem treesFormula_int_identity (k : ℕ) (z : List (SignedLetter k)) :
    (HeapForest.slotLetterCount z k : ℤ) -
        (∑ i ∈ Finset.Icc 1 k, (i : ℤ) * (HeapForest.slotLetterCount z (k - i) : ℤ)) +
        (∑ i ∈ Finset.Icc 1 k, (HeapForest.slotLetterCount z (k - i) : ℤ)) =
      (HeapForest.slotLetterCount z k : ℤ) - ∑ i ∈ Finset.Icc 1 k,
        ((i - 1 : ℕ) : ℤ) * (HeapForest.slotLetterCount z (k - i) : ℤ) := by
  have hsum : (∑ i ∈ Finset.Icc 1 k, (i : ℤ) * (HeapForest.slotLetterCount z (k - i) : ℤ)) -
      (∑ i ∈ Finset.Icc 1 k, (HeapForest.slotLetterCount z (k - i) : ℤ)) =
      ∑ i ∈ Finset.Icc 1 k, ((i - 1 : ℕ) : ℤ) * (HeapForest.slotLetterCount z (k - i) : ℤ) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Nat.cast_sub (Finset.mem_Icc.mp hi).1, Nat.cast_one]; ring
  omega
/-- Sum of `posBalance` and `negBalance` equals the integer form of `treesFormula`. -/
theorem posBalance_add_negBalance_eq (k : ℕ) (z : List (SignedLetter k)) :
    posBalance k z + negBalance k z = (HeapForest.slotLetterCount z k : ℤ) -
      ∑ i ∈ Finset.Icc 1 k, ((i - 1 : ℕ) : ℤ) * (HeapForest.slotLetterCount z (k - i) : ℤ) := by
  have htop : (letterCount z (topPos k) : ℤ) + (letterCount z (topNeg k) : ℤ) =
      (HeapForest.slotLetterCount z k : ℤ) := by
    have hk := slotLetterCount_eq_valLetterCount z (Fin.last k)
    simp only [Fin.val_last, valLetterCount_apply] at hk; exact_mod_cast hk.symm
  have hmid : (∑ i : Fin k, ((i.val + 1 : ℕ) : ℤ) *
        ↑(letterCount z (negLetter k ⟨k - (i.val + 1), by omega⟩))) +
      (∑ i : Fin k, ((i.val + 1 : ℕ) : ℤ) *
        ↑(letterCount z (posLetter k ⟨k - (i.val + 1), by omega⟩))) =
      ∑ i : Fin k, ((i.val + 1 : ℕ) : ℤ) *
        (HeapForest.slotLetterCount z (k - (i.val + 1)) : ℤ) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc := slotLetterCount_eq_valLetterCount z ⟨k - (i.val + 1), by omega⟩
    simp only [valLetterCount_apply] at hc; rw [← mul_add, add_comm (letterCount z _ : ℤ)]
    exact congrArg (_ * ·) (by exact_mod_cast hc.symm)
  have hlow : (∑ j : Fin k, (letterCount z (posLetter k ⟨j.val, by omega⟩) : ℤ)) +
      (∑ j : Fin k, (letterCount z (negLetter k ⟨j.val, by omega⟩) : ℤ)) =
      ∑ i : Fin k, (HeapForest.slotLetterCount z (k - (i.val + 1)) : ℤ) := by
    rw [← Finset.sum_add_distrib]
    have h1 : (∑ j : Fin k, ((letterCount z (posLetter k ⟨j.val, by omega⟩) : ℤ) +
        (letterCount z (negLetter k ⟨j.val, by omega⟩) : ℤ))) =
        ∑ j : Fin k, (HeapForest.slotLetterCount z j.val : ℤ) := Finset.sum_congr rfl fun j _ ↦ by
      have hc := slotLetterCount_eq_valLetterCount z ⟨j.val, by omega⟩
      simp only [valLetterCount_apply] at hc; exact_mod_cast hc.symm
    rw [h1, ← Equiv.sum_comp Fin.revPerm]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Fin.revPerm, Fin.val_rev]
  have hIcc : (∑ i ∈ Finset.Icc 1 k,
      ((i - 1 : ℕ) : ℤ) * (HeapForest.slotLetterCount z (k - i) : ℤ)) =
      ∑ i : Fin k, (i.val : ℤ) * (HeapForest.slotLetterCount z (k - (i.val + 1)) : ℤ) := by
    refine Finset.sum_bij (fun i hi ↦ ⟨i - 1, by rcases Finset.mem_Icc.mp hi; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
      (fun j _ ↦ ⟨j.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext; simp⟩)
      (fun i hi ↦ by rcases Finset.mem_Icc.mp hi; simp [show i - 1 + 1 = i by omega])
    have hv := congrArg Fin.val heq
    rcases Finset.mem_Icc.mp hi₁; rcases Finset.mem_Icc.mp hi₂; dsimp at hv; omega
  have hcomb : (∑ i : Fin k, ((i.val + 1 : ℕ) : ℤ) *
        (HeapForest.slotLetterCount z (k - (i.val + 1)) : ℤ)) -
      (∑ i : Fin k, (HeapForest.slotLetterCount z (k - (i.val + 1)) : ℤ)) =
      ∑ i : Fin k, (i.val : ℤ) * (HeapForest.slotLetterCount z (k - (i.val + 1)) : ℤ) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  rw [posBalance_eq_fin_sum, negBalance_eq_fin_sum, hIcc]; omega

/-- Whenever `posBalance k z ≥ 0` and `negBalance k z ≥ 0`, `(treesFormula k z : ℤ)` equals
`posBalance k z + negBalance k z` ($\lambda^+ + \lambda^-$). -/
theorem treesFormula_eq_posBalance_add_negBalance (k : ℕ) {z : List (SignedLetter k)}
    (hpos : 0 ≤ posBalance k z) (hneg : 0 ≤ negBalance k z) :
    (treesFormula k z : ℤ) = posBalance k z + negBalance k z := by
  have hbal := posBalance_add_negBalance_eq k z
  have hle_int : (∑ i ∈ Finset.Icc 1 k,
      ((i - 1 : ℕ) : ℤ) * (HeapForest.slotLetterCount z (k - i) : ℤ)) ≤
      (HeapForest.slotLetterCount z k : ℤ) := by omega
  have hle : ∑ i ∈ Finset.Icc 1 k, (i - 1) * HeapForest.slotLetterCount z (k - i) ≤
      HeapForest.slotLetterCount z k := by exact_mod_cast hle_int
  rw [treesFormula_apply, Nat.cast_sub hle, Nat.cast_sum]; simp only [Nat.cast_mul]; omega

theorem treesFormula_eq_posBalance_add_negBalance_of_isKDominant {k : ℕ}
    {z : List (SignedLetter k)} (hz : IsKDominant k z) :
    (treesFormula k z : ℤ) = posBalance k z + negBalance k z :=
  treesFormula_eq_posBalance_add_negBalance k hz.posBalance_nonneg hz.negBalance_nonneg
/-- The number of trees in any valid $k$-ary heap forest equals `treesFormula` on `slotWordAsc`. -/
theorem treeCount_eq_treesFormula_slotWordAsc {α : Type*} [LinearOrder α] (k : ℕ)
    {r : α → α → Prop} {n : ℕ} (X : Fin n → α) (pol : Fin n → Bool)
    {w : HeapForest.HeapForestParentMap k n} (hw : HeapForest.IsHeapForestParentMap k r X w) :
    w.treeCount = treesFormula k (HeapForest.slotWordAsc k X pol w) := by
  rw [treesFormula_apply]; exact HeapForest.treeCount_eq_slotWordAsc k X pol hw
/-- The number of trees in any valid $k$-ary heap forest equals `treesFormula` on `slotWordDesc`. -/
theorem treeCount_eq_treesFormula_slotWordDesc {α : Type*} [LinearOrder α] (k : ℕ)
    {r : α → α → Prop} {n : ℕ} (X : Fin n → α) (pol : Fin n → Bool)
    {w : HeapForest.HeapForestParentMap k n} (hw : HeapForest.IsHeapForestParentMap k r X w) :
    w.treeCount = treesFormula k (HeapForest.slotWordDesc k X pol w) := by
  rw [treesFormula_apply]; exact HeapForest.treeCount_eq_slotWordDesc k X pol hw
/-- For any valid $k$-ary heap forest `w`, `(w.treeCount : ℤ)` equals `posBalance + negBalance`
evaluated on `slotWordDesc`. -/
theorem treeCount_cast_eq_posBalance_add_negBalance_slotWordDesc {α : Type*} [LinearOrder α]
    (k : ℕ) {r : α → α → Prop} {n : ℕ} (X : Fin n → α) (pol : Fin n → Bool)
    {w : HeapForest.HeapForestParentMap k n} (hw : HeapForest.IsHeapForestParentMap k r X w) :
    (w.treeCount : ℤ) = posBalance k (HeapForest.slotWordDesc k X pol w) +
      negBalance k (HeapForest.slotWordDesc k X pol w) := by
  have hadd := HeapForest.treeCount_add_sum_eq_slotLetterCount_top hw
    (HeapForest.slotWordDesc_perm k X pol w)
  have hbal := posBalance_add_negBalance_eq k (HeapForest.slotWordDesc k X pol w)
  have hcast : (w.treeCount : ℤ) + ∑ i ∈ Finset.Icc 1 k, ((i - 1 : ℕ) : ℤ) *
      (HeapForest.slotLetterCount (HeapForest.slotWordDesc k X pol w) (k - i) : ℤ) =
      (HeapForest.slotLetterCount (HeapForest.slotWordDesc k X pol w) k : ℤ) := by
    exact_mod_cast hadd
  omega

/-! ### Greedy slot-word evolution and Lehmer trajectory bijection -/

/-- Descending prefix rank of `m : Fin n` under `X`, counting indices `j < m` with `X m < X j`. -/
def descRank {α : Type*} [LinearOrder α] {n : ℕ} (X : Fin n → α) (m : Fin n) : Fin (m.val + 1) :=
  ⟨(Finset.univ.filter fun j : Fin m.val ↦ X m < X ⟨j.val, Nat.lt_trans j.isLt m.isLt⟩).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩
theorem descRank_def {α : Type*} [LinearOrder α] {n : ℕ} (X : Fin n → α) (m : Fin n) :
    descRank X m = ⟨(Finset.univ.filter fun j : Fin m.val ↦
        X m < X ⟨j.val, Nat.lt_trans j.isLt m.isLt⟩).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩ := by rfl
@[simp, grind =] theorem val_descRank {α : Type*} [LinearOrder α] {n : ℕ} (X : Fin n → α)
    (m : Fin n) : (descRank X m).val = (Finset.univ.filter fun j : Fin m.val ↦
      X m < X ⟨j.val, Nat.lt_trans j.isLt m.isLt⟩).card := by rfl
/-- Signed Hammersley trajectory associated to `σ : SignedPerm n`, pairing `descRank σ.perm m`
with new-slot polarity `!(σ.sign m)`. -/
def trajOfSignedPerm {n : ℕ} (σ : SignedPerm n) : SignedHammersleyTraj n :=
  fun m ↦ (descRank σ.perm m, !(σ.sign m))
theorem trajOfSignedPerm_def {n : ℕ} :
    trajOfSignedPerm (n := n) = fun σ m ↦ (descRank σ.perm m, !(σ.sign m)) := by rfl
@[simp, grind =] theorem trajOfSignedPerm_apply {n : ℕ} (σ : SignedPerm n) (m : Fin n) :
    trajOfSignedPerm σ m = (descRank σ.perm m, !(σ.sign m)) := by rfl
private theorem eq_of_perm_of_pairwise_asym {β : Type*} (r : β → β → Prop)
    (hasym : ∀ a b, r a b → r b a → False) {L₁ L₂ : List β}
    (hp : List.Perm L₁ L₂) (h₁ : L₁.Pairwise r) (h₂ : L₂.Pairwise r) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil => exact hp.nil_eq
  | cons a xs ih =>
    rcases L₂ with _ | ⟨b, ys⟩
    · exact absurd hp.symm.nil_eq.symm (List.cons_ne_nil a xs)
    · rw [List.pairwise_cons] at h₁ h₂
      obtain rfl : a = b := (List.mem_cons.mp (hp.subset List.mem_cons_self)).elim id fun hay ↦
        (List.mem_cons.mp (hp.symm.subset List.mem_cons_self)).elim Eq.symm fun hbx ↦
          False.elim (hasym b a (h₂.1 a hay) (h₁.1 b hbx))
      exact congrArg (a :: ·) (ih hp.cons_inv h₁.2 h₂.2)
private theorem pairwise_strict_of_le_of_nodup {α β : Type*} [PartialOrder α] {f : β → α}
    (hf : Function.Injective f) {L : List β} (hpw : L.Pairwise fun a b ↦ f a ≤ f b)
    (hnd : L.Nodup) : L.Pairwise fun a b ↦ f a < f b := by
  rw [List.Nodup] at hnd
  exact (List.Pairwise.and hpw hnd).imp fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle fun e ↦ hne (hf e)
/-- When `X` is injective, `slotWordAsc` is the reversal of `slotWordDesc`. -/
theorem slotWordAsc_eq_reverse_slotWordDesc {α : Type*} [LinearOrder α] (k : ℕ) {n : ℕ}
    {X : Fin n → α} (hX : Function.Injective X) (pol : Fin n → Bool)
    (w : HeapForest.HeapForestParentMap k n) :
    HeapForest.slotWordAsc k X pol w = (HeapForest.slotWordDesc k X pol w).reverse := by
  rw [HeapForest.slotWordAsc_def, HeapForest.slotWordDesc_def, ← List.map_reverse]
  refine congrArg (List.map _) (eq_of_perm_of_pairwise_asym (fun a b ↦ X a < X b)
    (fun _ _ h1 h2 ↦ lt_asymm h1 h2) ?_ ?_ ?_)
  · exact (HeapForest.sortedVerticesAsc_perm X).trans
      ((HeapForest.sortedVerticesDesc_perm X).symm.trans (List.reverse_perm _).symm)
  · exact pairwise_strict_of_le_of_nodup hX (HeapForest.pairwise_sortedVerticesAsc X)
      ((HeapForest.sortedVerticesAsc_perm X).nodup_iff.mpr (List.nodup_finRange n))
  · rw [List.pairwise_reverse]
    exact pairwise_strict_of_le_of_nodup (f := OrderDual.toDual ∘ X) hX
      (HeapForest.pairwise_sortedVerticesDesc X)
      ((HeapForest.sortedVerticesDesc_perm X).nodup_iff.mpr (List.nodup_finRange n))

private theorem greedySignedSlotMultiset_opp_succ {α : Type*} [LinearOrder α] (k : ℕ) {n : ℕ}
    (X : Fin n → α) (τ : Fin n → Bool) (m : ℕ) (hm : m < n) :
    let G := HeapForest.greedySignedHeapParentMap k true X τ; let i : Fin n := ⟨m, hm⟩
    HeapForest.signedSlotMultiset X τ G (m + 1) (!(τ i)) =
      (HeapForest.signedSlotMultiset X τ G m (!(τ i))).eraseMaxLt (X i) := by
  classical
  intro G i; have hG := HeapForest.isSignedHeapForestParentMap_greedySignedHeapParentMap k true X τ
  let cand := (HeapForest.signedFreeSlots τ G m (!(τ i))).filter fun pc ↦ X pc.1 < X i
  let optPc : Option (Fin n × Fin k) :=
    if h : cand.Nonempty then some (cand.exists_max_image (fun pc ↦ X pc.1) h).choose else none
  let wStar : HeapForest.HeapForestParentMap k n :=
    { parentOf := fun j ↦ if j.val < m then G.parentOf j else if j = i then optPc else none }
  have hcand_spec : ∀ pc, optPc = some pc → pc ∈ HeapForest.signedFreeSlots τ G m (!(τ i)) ∧
      X pc.1 < X i ∧ ∀ q ∈ HeapForest.signedFreeSlots τ G m (!(τ i)), X q.1 < X i →
        X q.1 ≤ X pc.1 := by
    intro pc hpc; dsimp only [optPc] at hpc; split_ifs at hpc with hne
    obtain rfl := Option.some.inj hpc
    obtain ⟨hmem, hmax⟩ := (cand.exists_max_image (fun q ↦ X q.1) hne).choose_spec
    rcases Finset.mem_filter.mp hmem with ⟨hslot, hlt⟩
    exact ⟨hslot, hlt, fun q hq hqlt ↦ hmax q (Finset.mem_filter.mpr ⟨hq, hqlt⟩)⟩
  have hwStar : HeapForest.IsSignedHeapForestParentMap k (· < ·) X τ wStar := by
    refine ⟨⟨fun j p c hpc ↦ ?_, fun j₁ j₂ pc hj₁ hj₂ ↦ ?_⟩, fun j p c hpc ↦ ?_⟩
    · dsimp only [wStar] at hpc; split_ifs at hpc with hjm hji
      · exact ⟨hG.toHeapForest.parent_lt hpc, hG.toHeapForest.parent_rel hpc⟩
      · subst hji; obtain ⟨hs, hlt, _⟩ := hcand_spec (p, c) hpc
        exact ⟨(HeapForest.mem_signedFreeSlots.mp hs).1, hlt⟩
    · dsimp only [wStar] at hj₁ hj₂
      split_ifs at hj₁ with h1 h1i <;> split_ifs at hj₂ with h2 h2i
      · exact hG.toHeapForest.inj_of_some hj₁ hj₂
      · subst h2i; exact absurd hj₁ ((HeapForest.mem_signedFreeSlots.mp
          (hcand_spec pc hj₂).1).2.2 j₁ h1)
      · subst h1i; exact absurd hj₂ ((HeapForest.mem_signedFreeSlots.mp
          (hcand_spec pc hj₁).1).2.2 j₂ h2)
      · subst h1i h2i; rfl
    · dsimp only [wStar] at hpc; split_ifs at hpc with hjm hji
      · exact hG.sign_eq_not hpc
      · subst hji; have hτ := (HeapForest.mem_signedFreeSlots.mp (hcand_spec (p, c) hpc).1).2.1
        cases h : τ p <;> simp_all
  have hslots_eq : ∀ b, HeapForest.signedFreeSlots τ wStar m b =
      HeapForest.signedFreeSlots τ G m b := fun b ↦ by
    ext pc; simp only [HeapForest.mem_signedFreeSlots]; refine and_congr_right fun _ ↦
      and_congr_right fun _ ↦ forall_congr' fun j ↦ imp_congr_right fun hj ↦ ?_
    simp [wStar, hj]
  have hmult_eq : ∀ b, HeapForest.signedSlotMultiset X τ wStar m b =
      HeapForest.signedSlotMultiset X τ G m b := fun b ↦ by
    rw [HeapForest.signedSlotMultiset_def, HeapForest.signedSlotMultiset_def, hslots_eq]
  have hgStar : IsGreedySignedStep X τ wStar m hm := by
    rw [isGreedySignedStep_iff]; dsimp only; rw [hslots_eq]
    have hpar_i : wStar.parentOf i = optPc := by simp [wStar, i]
    by_cases hne : cand.Nonempty
    · have hopt : optPc = some (cand.exists_max_image (fun pc ↦ X pc.1) hne).choose := by
        simp [optPc, hne]
      obtain ⟨hs, hlt, hmax⟩ := hcand_spec _ hopt
      exact Or.inr ⟨_, hs, hpar_i.trans hopt, hlt, hmax⟩
    · have hopt : optPc = none := by simp [optPc, hne]
      exact Or.inl ⟨hpar_i.trans hopt, fun pc hpc hlt ↦ hne ⟨pc, Finset.mem_filter.mpr ⟨hpc, hlt⟩⟩⟩
  have hwStar_opp := signedSlotMultiset_opp_of_isGreedySignedStep X τ hwStar hm hgStar
  dsimp only at hwStar_opp; rw [hmult_eq] at hwStar_opp
  have hdom₁ : Multiset.DomLe (HeapForest.signedSlotMultiset X τ G (m + 1) (!(τ i)))
      ((HeapForest.signedSlotMultiset X τ G m (!(τ i))).eraseMaxLt (X i)) := by
    rw [← hwStar_opp]
    exact HeapForest.domLe_signedSlotMultiset_greedySignedHeapParentMap k true X τ hwStar
      (m + 1) hm (!(τ i))
  have hdom₂ : Multiset.DomLe ((HeapForest.signedSlotMultiset X τ G m (!(τ i))).eraseMaxLt (X i))
      (HeapForest.signedSlotMultiset X τ G (m + 1) (!(τ i))) := by
    obtain ⟨_, hopp⟩ := signedSlotMultiset_step_eq X τ hG m hm
    refine Multiset.DomLe.erase_max_lt_of_erase_lt ⟨le_rfl, fun _ ↦ le_rfl⟩ (X i) ?_
    rcases hopp with ⟨_, heq⟩ | ⟨pc₀, hmem₀, _, hlt₀, heq⟩
    · exact Or.inl heq
    · exact Or.inr ⟨X pc₀.1, (by
        rw [HeapForest.signedSlotMultiset_def]; exact Multiset.mem_map.mpr ⟨pc₀, hmem₀, rfl⟩),
        hlt₀, heq⟩
  exact Multiset.domLe_antisymm hdom₁ hdom₂
private def prefixVerticesDesc {α : Type*} [LinearOrder α] {n : ℕ} (X : Fin n → α) :
    (m : ℕ) → m ≤ n → List (Fin n)
  | 0, _ => []
  | m + 1, hm =>
    let L := prefixVerticesDesc X m (Nat.le_of_succ_le hm); let r := (descRank X ⟨m, hm⟩).val
    L.take r ++ [⟨m, hm⟩] ++ L.drop r
private theorem prefixVerticesDesc_perm {α : Type*} [LinearOrder α] {n : ℕ} (X : Fin n → α)
    (m : ℕ) (hm : m ≤ n) :
    List.Perm (prefixVerticesDesc X m hm) ((List.finRange m).map (Fin.castLE hm)) := by
  induction m with
  | zero => simp [prefixVerticesDesc]
  | succ m ih =>
    dsimp only [prefixVerticesDesc]
    let L := prefixVerticesDesc X m (Nat.le_of_succ_le hm); let r := (descRank X ⟨m, hm⟩).val
    have hfin : (List.finRange (m + 1)).map (Fin.castLE hm) =
        (List.finRange m).map (Fin.castLE (Nat.le_of_succ_le hm)) ++ [⟨m, hm⟩] := by
      refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
      simp only [List.length_map, List.length_finRange] at hj₁
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj₁ with hlt | rfl
      · rw [List.getElem_append_left (by simp [hlt])]; simp
      · rw [List.getElem_append_right (by simp)]; simp
    rw [hfin]
    have hperm₁ : List.Perm (L.take r ++ [⟨m, hm⟩] ++ L.drop r) (L ++ [⟨m, hm⟩]) := by
      rw [List.append_assoc]
      exact ((List.perm_append_comm (l₁ := [⟨m, hm⟩]) (l₂ := L.drop r)).append_left
        (L.take r)).trans (by rw [← List.append_assoc, List.take_append_drop])
    exact hperm₁.trans ((ih (Nat.le_of_succ_le hm)).append_right [⟨m, hm⟩])
private theorem mem_prefixVerticesDesc_iff {α : Type*} [LinearOrder α] {n : ℕ} (X : Fin n → α)
    {m : ℕ} (hm : m ≤ n) {p : Fin n} : p ∈ prefixVerticesDesc X m hm ↔ p.val < m := by
  rw [(prefixVerticesDesc_perm X m hm).mem_iff]; simp only [List.mem_map, List.mem_finRange,
    true_and]; exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.isLt, fun hp ↦ ⟨⟨p.val, hp⟩, Fin.ext rfl⟩⟩
private theorem take_drop_countP_gt {α β : Type*} [LinearOrder α] {f : β → α} {L : List β}
    (hpw : L.Pairwise fun a b ↦ f b < f a) {u : β} (hne : ∀ p ∈ L, f p ≠ f u) :
    let c := L.countP fun p ↦ decide (f u < f p)
    (∀ p ∈ L.take c, f u < f p) ∧ (∀ p ∈ L.drop c, f p < f u) ∧
      (L.take c ++ [u] ++ L.drop c).Pairwise fun a b ↦ f b < f a := by
  intro c
  have hsplit : (∀ p ∈ L.take c, f u < f p) ∧ (∀ p ∈ L.drop c, f p < f u) := by
    induction L with
    | nil => simp [c]
    | cons a xs ih =>
      rw [List.pairwise_cons] at hpw
      by_cases hgt : f u < f a
      · have hc : c = (xs.countP fun p ↦ decide (f u < f p)) + 1 := by simp [c, hgt]
        obtain ⟨ht, hd⟩ := ih hpw.2 (fun p hp ↦ hne p (List.mem_cons_of_mem a hp))
        rw [hc, List.take_succ_cons, List.drop_succ_cons]
        exact ⟨fun p hp ↦ (List.mem_cons.mp hp).elim (fun e ↦ e ▸ hgt) (ht p), hd⟩
      · have hlt : f a < f u := lt_of_le_of_ne (not_lt.mp hgt) (hne a List.mem_cons_self)
        have hc0 : c = 0 := List.countP_eq_zero.mpr fun p hp ↦ by
          simp only [decide_eq_true_eq, not_lt]
          exact (List.mem_cons.mp hp).elim (fun e ↦ e ▸ hlt.le) fun hx ↦
            (hpw.1 p hx).le.trans hlt.le
        rw [hc0]; simp only [List.take_zero, List.not_mem_nil, false_implies, implies_true,
          List.drop_zero, true_and]
        exact fun p hp ↦ (List.mem_cons.mp hp).elim (fun e ↦ e ▸ hlt) fun hx ↦
          (hpw.1 p hx).trans hlt
  refine ⟨hsplit.1, hsplit.2, ?_⟩
  rw [List.append_assoc, List.pairwise_append]
  refine ⟨hpw.take, List.pairwise_cons.mpr ⟨hsplit.2, hpw.drop⟩, fun a ha b hb ↦ ?_⟩
  rcases List.mem_cons.mp hb with rfl | hbd
  · exact hsplit.1 a ha
  · exact (hsplit.2 b hbd).trans (hsplit.1 a ha)
private theorem countP_prefixVerticesDesc_eq_descRank {α : Type*} [LinearOrder α] {n : ℕ}
    (X : Fin n → α) {m : ℕ} (hm : m < n) :
    ((prefixVerticesDesc X m hm.le).countP fun p ↦ decide (X ⟨m, hm⟩ < X p)) =
      (descRank X ⟨m, hm⟩).val := by
  rw [(prefixVerticesDesc_perm X m hm.le).countP_eq _, List.countP_map, val_descRank]; symm
  change (Multiset.filter (fun j : Fin m ↦ X ⟨m, hm⟩ < X ⟨j.val, Nat.lt_trans j.isLt hm⟩)
    ↑(List.finRange m)).card = _
  rw [← Multiset.countP_eq_card_filter, Multiset.coe_countP]; rfl
private theorem pairwise_prefixVerticesDesc {α : Type*} [LinearOrder α] {n : ℕ}
    {X : Fin n → α} (hX : Function.Injective X) (m : ℕ) (hm : m ≤ n) :
    (prefixVerticesDesc X m hm).Pairwise fun a b ↦ X b < X a := by
  induction m with
  | zero => simp [prefixVerticesDesc]
  | succ m ih =>
    dsimp only [prefixVerticesDesc]; rw [← countP_prefixVerticesDesc_eq_descRank X hm]
    exact (take_drop_countP_gt (ih (Nat.le_of_succ_le hm)) fun p hp heq ↦ by
      have hlt := (mem_prefixVerticesDesc_iff X (Nat.le_of_succ_le hm)).mp hp
      have := congrArg Fin.val (hX heq); dsimp at this; omega).2.2
private theorem prefixVerticesDesc_full {α : Type*} [LinearOrder α] {n : ℕ} {X : Fin n → α}
    (hX : Function.Injective X) :
    prefixVerticesDesc X n le_rfl = HeapForest.sortedVerticesDesc X := by
  refine eq_of_perm_of_pairwise_asym (fun a b ↦ X b < X a) (fun _ _ h1 h2 ↦ lt_asymm h1 h2) ?_
    (pairwise_prefixVerticesDesc hX n le_rfl) ?_
  · have hp := prefixVerticesDesc_perm X n le_rfl
    have hid : (List.finRange n).map (Fin.castLE le_rfl) = List.finRange n := by simp
    rw [hid] at hp; exact hp.trans (HeapForest.sortedVerticesDesc_perm X).symm
  · exact pairwise_strict_of_le_of_nodup (f := OrderDual.toDual ∘ X) hX
      (HeapForest.pairwise_sortedVerticesDesc X)
      ((HeapForest.sortedVerticesDesc_perm X).nodup_iff.mpr (List.nodup_finRange n))

private theorem count_signedSlotMultiset_eq_filter {α : Type*} [DecidableEq α] {k n : ℕ}
    {X : Fin n → α} (hX : Function.Injective X) (τ : Fin n → Bool)
    (w : HeapForest.HeapForestParentMap k n) {m : ℕ} {p : Fin n} (hpm : p.val < m) :
    (HeapForest.signedSlotMultiset X τ w m (τ p)).count (X p) =
      (Finset.univ.filter fun c : Fin k ↦
        ∀ j : Fin n, j.val < m → w.parentOf j ≠ some (p, c)).card := by
  rw [HeapForest.signedSlotMultiset_def, Multiset.count_map]
  change ((HeapForest.signedFreeSlots τ w m (τ p)).filter fun pc ↦ X p = X pc.1).card = _
  have hbij : ((HeapForest.signedFreeSlots τ w m (τ p)).filter fun pc ↦ X p = X pc.1) =
      (Finset.univ.filter fun c : Fin k ↦
        ∀ j : Fin n, j.val < m → w.parentOf j ≠ some (p, c)).image (fun c ↦ (p, c)) := by
    ext ⟨q, c⟩; simp only [Finset.mem_filter, HeapForest.mem_signedFreeSlots, Finset.mem_image,
      Finset.mem_univ, true_and, Prod.mk.injEq]
    exact ⟨fun ⟨⟨_, _, hf⟩, hxp⟩ ↦ by obtain rfl := hX hxp; exact ⟨c, hf, rfl, rfl⟩,
      fun ⟨_, hf, hpq, hcc⟩ ↦ by subst hpq hcc; exact ⟨⟨hpm, rfl, hf⟩, rfl⟩⟩
  rw [hbij, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.ext_iff.mp h).2]

private theorem count_signedSlotMultiset_lt_succ {α : Type*} [DecidableEq α] {k n : ℕ}
    {X : Fin n → α} (hX : Function.Injective X) (τ : Fin n → Bool)
    (w : HeapForest.HeapForestParentMap k n) (m : ℕ) (p : Fin n) :
    (HeapForest.signedSlotMultiset X τ w m (τ p)).count (X p) < k + 1 := by
  by_cases hpm : p.val < m
  · rw [count_signedSlotMultiset_eq_filter hX τ w hpm]
    exact Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))
  · have hnot : X p ∉ HeapForest.signedSlotMultiset X τ w m (τ p) := by
      rw [HeapForest.signedSlotMultiset_def, Multiset.mem_map]; rintro ⟨pc, hpc, heq⟩
      obtain rfl := hX heq; exact hpm (HeapForest.mem_signedFreeSlots.mp hpc).1
    rw [Multiset.count_eq_zero.mpr hnot]; omega

private def prefixSlotLetter {α : Type*} [DecidableEq α] (k : ℕ) {n : ℕ} {X : Fin n → α}
    (hX : Function.Injective X) (τ : Fin n → Bool) (w : HeapForest.HeapForestParentMap k n)
    (m : ℕ) (p : Fin n) : SignedLetter k :=
  (⟨(HeapForest.signedSlotMultiset X τ w m (τ p)).count (X p),
    count_signedSlotMultiset_lt_succ hX τ w m p⟩, !(τ p))

private def prefixTraj {n : ℕ} (t : SignedHammersleyTraj n) (m : ℕ) (hm : m ≤ n) :
    SignedHammersleyTraj m := fun j ↦ t (Fin.castLE hm j)

/-- Stepwise identity between `HeapForest.slotWordDesc` on `greedySignedHeapParentMap` and
`evalSignedTraj` for any injective sequence `X : Fin n → α`. -/
theorem slotWordDesc_greedySignedHeapParentMap_eq_evalSignedTraj {α : Type*} [LinearOrder α]
    (k : ℕ) {n : ℕ} {X : Fin n → α} (hX : Function.Injective X) (τ : Fin n → Bool) :
    HeapForest.slotWordDesc k X (fun i ↦ !(τ i))
      (HeapForest.greedySignedHeapParentMap k true X τ) =
    evalSignedTraj k (fun m ↦ (descRank X m, !(τ m))) := by
  let G := HeapForest.greedySignedHeapParentMap k true X τ
  have hG := HeapForest.isSignedHeapForestParentMap_greedySignedHeapParentMap k true X τ
  let t : SignedHammersleyTraj n := fun m ↦ (descRank X m, !(τ m))
  suffices hpre : ∀ (m : ℕ) (hm : m ≤ n),
      (prefixVerticesDesc X m hm).map (prefixSlotLetter k hX τ G m) =
        evalSignedTraj k (prefixTraj t m hm) by
    have hn := hpre n le_rfl
    have ht : prefixTraj t n le_rfl = t := funext fun j ↦ by simp [prefixTraj]
    have hlet : prefixSlotLetter k hX τ G n =
        fun p ↦ (HeapForest.freeSlotCountFin k G p, !(τ p)) := funext fun p ↦ by
      ext; · dsimp [prefixSlotLetter]; rw [count_signedSlotMultiset_eq_filter hX τ G p.isLt,
               HeapForest.freeSlotCount_eq_card_filter]; congr 1; ext c; simp
      · rfl
    rw [prefixVerticesDesc_full hX, hlet, ht, ← HeapForest.slotWordDesc_def] at hn; exact hn
  intro m hm; induction m with
  | zero => simp [prefixVerticesDesc]
  | succ m ih =>
    let hm' := Nat.le_of_succ_le hm; let i : Fin n := ⟨m, hm⟩
    let L := prefixVerticesDesc X m hm'; let r := (descRank X i).val
    have hstep_traj : evalSignedTraj k (prefixTraj t (m + 1) hm) =
        (evalSignedTraj k (prefixTraj t m hm')).take r ++ [topLetter k (!(τ i))] ++
          decFirstOfPol k (!(!(τ i))) ((evalSignedTraj k (prefixTraj t m hm')).drop r) := by
      have hinit : Fin.init (α := fun j : Fin (m + 1) ↦ SignedHammersleyStepChoice j.val)
          (prefixTraj t (m + 1) hm) = prefixTraj t m hm' := funext fun _ ↦ rfl
      have hlast : prefixTraj t (m + 1) hm (Fin.last m) = (descRank X i, !(τ i)) := rfl
      rw [evalSignedTraj_succ, signedHammersleyStep_apply]
      simp only [Fin.val_cast]; rw [hinit, hlast]
    rw [hstep_traj, ← ih hm']
    simp only [prefixVerticesDesc, List.map_append, List.map_singleton]
    have hsame : HeapForest.signedSlotMultiset X τ G (m + 1) (τ i) =
        HeapForest.signedSlotMultiset X τ G m (τ i) + k • {X i} :=
      (signedSlotMultiset_step_eq X τ hG m hm).1
    have hopp : HeapForest.signedSlotMultiset X τ G (m + 1) (!(τ i)) =
        (HeapForest.signedSlotMultiset X τ G m (!(τ i))).eraseMaxLt (X i) :=
      greedySignedSlotMultiset_opp_succ k X τ m hm
    have hne_i : ∀ p ∈ L, X p ≠ X i := fun p hp heq ↦ by
      have hlt := (mem_prefixVerticesDesc_iff X hm').mp hp
      have := congrArg Fin.val (hX heq); dsimp [i] at this; omega
    have hsp := take_drop_countP_gt (pairwise_prefixVerticesDesc hX m hm') hne_i
    rw [countP_prefixVerticesDesc_eq_descRank X hm] at hsp
    have hsplit_take : ∀ p ∈ L.take r, X i < X p := hsp.1
    have hsplit_drop : ∀ p ∈ L.drop r, X p < X i := hsp.2.1
    have hmid : prefixSlotLetter k hX τ G (m + 1) i = topLetter k (!(τ i)) := by
      have hnot : X i ∉ HeapForest.signedSlotMultiset X τ G m (τ i) := by
        rw [HeapForest.signedSlotMultiset_def, Multiset.mem_map]; rintro ⟨pc, hpc, heq⟩
        have hpci : pc.1 = i := hX heq
        have hlt := (HeapForest.mem_signedFreeSlots.mp hpc).1
        rw [hpci] at hlt; exact Nat.lt_irrefl m hlt
      ext; · dsimp [prefixSlotLetter]; rw [hsame, Multiset.count_add,
               Multiset.count_eq_zero.mpr hnot, Multiset.count_nsmul,
               Multiset.count_singleton_self]; exact (Nat.zero_add _).trans (by simp)
      · rfl
    have htake : (L.take r).map (prefixSlotLetter k hX τ G (m + 1)) =
        (L.map (prefixSlotLetter k hX τ G m)).take r := by
      rw [← List.map_take]; refine List.map_congr_left fun p hp ↦ ?_
      have hpi : p ∈ L := List.mem_of_mem_take hp; have hgt : X i < X p := hsplit_take p hp
      ext; · dsimp [prefixSlotLetter]; rcases Bool.eq_or_eq_not (τ p) (τ i) with hτ | hτ
             · rw [hτ, hsame, Multiset.count_add, Multiset.count_nsmul,
                 Multiset.count_singleton, ite_eq_right_iff.mpr fun e ↦ absurd e (hne_i p hpi)]
               omega
             · rw [hτ, hopp]
               rcases Multiset.exists_eraseMaxLt
                   (HeapForest.signedSlotMultiset X τ G m (!(τ i))) (X i) with
                 ⟨heq, _⟩ | ⟨y, _, hyi, _, heq⟩
               · rw [heq]
               · rw [heq, Multiset.count_erase_of_ne (ne_of_gt (hyi.trans hgt))]
      · rfl
    have hdrop : (L.drop r).map (prefixSlotLetter k hX τ G (m + 1)) =
        decFirstOfPol k (!(!(τ i))) ((L.map (prefixSlotLetter k hX τ G m)).drop r) := by
      rw [← List.map_drop, Bool.not_not]
      have hsame_p : ∀ p ∈ L.drop r, τ p = τ i →
          prefixSlotLetter k hX τ G (m + 1) p = prefixSlotLetter k hX τ G m p := by
        intro p hp hτ; have hpi : p ∈ L := List.mem_of_mem_drop hp
        ext; · dsimp [prefixSlotLetter]; rw [hτ, hsame, Multiset.count_add, Multiset.count_nsmul,
                 Multiset.count_singleton, ite_eq_right_iff.mpr fun e ↦ absurd e (hne_i p hpi)]
               omega
        · rfl
      rcases Multiset.exists_eraseMaxLt (HeapForest.signedSlotMultiset X τ G m (!(τ i))) (X i) with
          ⟨heqB, hnoB⟩ | ⟨y, hyB, hyi, hmaxB, heqB⟩
      · have hall_eq : (L.drop r).map (prefixSlotLetter k hX τ G (m + 1)) =
            (L.drop r).map (prefixSlotLetter k hX τ G m) := List.map_congr_left fun p hp ↦ by
          rcases Bool.eq_or_eq_not (τ p) (τ i) with hτ | hτ
          · exact hsame_p p hp hτ
          · ext; · dsimp [prefixSlotLetter]; rw [hτ, hopp, heqB]
            · rfl
        rw [hall_eq]; symm; rw [decFirstOfPol_eq_self_iff]
        intro a ha hapol; rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
        dsimp [prefixSlotLetter] at hapol ⊢
        have hτp : τ p = !(τ i) := by cases h1 : τ p <;> cases h2 : τ i <;> simp_all
        rw [hτp]; exact Multiset.count_eq_zero.mpr fun hmem ↦ hnoB (X p) hmem (hsplit_drop p hp)
      · have hp_star : ∃ p₀ ∈ L.drop r, X p₀ = y ∧ τ p₀ = !(τ i) := by
          have hy_mem := hyB; rw [HeapForest.signedSlotMultiset_def, Multiset.mem_map] at hy_mem
          rcases hy_mem with ⟨pc, hpc, rfl⟩
          rcases HeapForest.mem_signedFreeSlots.mp hpc with ⟨hplt, hpsign, _⟩
          have hpL : pc.1 ∈ L := (mem_prefixVerticesDesc_iff X hm').mpr hplt
          rw [← List.take_append_drop r L, List.mem_append] at hpL
          exact hpL.elim (fun hpt ↦ absurd (hyi.trans (hsplit_take pc.1 hpt)) (lt_irrefl _))
            fun hpd ↦ ⟨pc.1, hpd, rfl, hpsign⟩
        rcases hp_star with ⟨p₀, hp₀_mem, rfl, hp₀_sign⟩
        rcases List.append_of_mem hp₀_mem with ⟨u₁, u₂, hdrop_eq⟩
        have hnd_drop : (L.drop r).Nodup :=
          (((prefixVerticesDesc_perm X m hm').nodup_iff.mpr
            ((List.nodup_finRange m).map (Fin.castLE_injective hm'))).sublist
              (List.drop_sublist r L))
        have hpw_drop : (L.drop r).Pairwise fun a b ↦ X b < X a :=
          (pairwise_prefixVerticesDesc hX m hm').drop
        rw [hdrop_eq] at hnd_drop hpw_drop ⊢
        rw [List.pairwise_append] at hpw_drop; rw [List.nodup_append] at hnd_drop
        have hu₁_zero : ∀ a ∈ u₁.map (prefixSlotLetter k hX τ G m), a.2 = τ i → a.1.val = 0 := by
          intro a ha hapol; rcases List.mem_map.mp ha with ⟨q, hq, rfl⟩
          dsimp [prefixSlotLetter] at hapol ⊢
          have hτq : τ q = !(τ i) := by cases h1 : τ q <;> cases h2 : τ i <;> simp_all
          have hqp₀ : X p₀ < X q := hpw_drop.2.2 q hq p₀ List.mem_cons_self
          have hqi : X q < X i := hsplit_drop q (by rw [hdrop_eq]; exact List.mem_append_left _ hq)
          rw [hτq]; exact Multiset.count_eq_zero.mpr fun hmem ↦
            not_le_of_gt hqp₀ (hmaxB (X q) hmem hqi)
        have hother : ∀ q, q ∈ L.drop r → q ≠ p₀ →
            prefixSlotLetter k hX τ G (m + 1) q = prefixSlotLetter k hX τ G m q := by
          intro q hq hne; rcases Bool.eq_or_eq_not (τ q) (τ i) with hτ | hτ
          · exact hsame_p q hq hτ
          · ext; · dsimp [prefixSlotLetter]; rw [hτ, hopp, heqB,
                     Multiset.count_erase_of_ne (fun heq ↦ hne (hX heq))]
            · rfl
        have hu₁_map : u₁.map (prefixSlotLetter k hX τ G (m + 1)) =
            u₁.map (prefixSlotLetter k hX τ G m) := List.map_congr_left fun q hq ↦
          hother q (by rw [hdrop_eq]; exact List.mem_append_left _ hq)
            (fun heq ↦ hnd_drop.2.2 q hq p₀ List.mem_cons_self heq)
        have hu₂_map : u₂.map (prefixSlotLetter k hX τ G (m + 1)) =
            u₂.map (prefixSlotLetter k hX τ G m) := List.map_congr_left fun q hq ↦
          hother q (by rw [hdrop_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem p₀ hq))
            (fun heq ↦ (List.nodup_cons.mp hnd_drop.2.1).1 (heq ▸ hq))
        have hp₀_lt : (HeapForest.signedSlotMultiset X τ G m (!(τ i))).count (X p₀) < k + 1 := by
          rw [← hp₀_sign]; exact count_signedSlotMultiset_lt_succ hX τ G m p₀
        have hp₀_old : prefixSlotLetter k hX τ G m p₀ =
            (⟨(HeapForest.signedSlotMultiset X τ G m (!(τ i))).count (X p₀), hp₀_lt⟩, τ i) := by
          ext <;> dsimp [prefixSlotLetter] <;> simp [hp₀_sign]
        have hp₀_new : prefixSlotLetter k hX τ G (m + 1) p₀ =
            (⟨(HeapForest.signedSlotMultiset X τ G m (!(τ i))).count (X p₀) - 1, by omega⟩,
              τ i) := by
          ext; · dsimp [prefixSlotLetter]; rw [hp₀_sign, hopp, heqB, Multiset.count_erase_self]
          · dsimp [prefixSlotLetter]; simp [hp₀_sign]
        simp only [List.map_append, List.map_cons, hu₁_map, hu₂_map, hp₀_old, hp₀_new]
        rw [decFirstOfPol_append_cons_of_forall hu₁_zero (Multiset.count_pos.mpr hyB)]
    change (L.take r).map (prefixSlotLetter k hX τ G (m + 1)) ++
        [prefixSlotLetter k hX τ G (m + 1) i] ++
        (L.drop r).map (prefixSlotLetter k hX τ G (m + 1)) =
      (L.map (prefixSlotLetter k hX τ G m)).take r ++ [topLetter k (!(τ i))] ++
        decFirstOfPol k (!(!(τ i))) ((L.map (prefixSlotLetter k hX τ G m)).drop r)
    rw [hmid, htake, hdrop]
/-- Evaluating `slotWordDesc` on the greedy signed heap forest of `σ : SignedPerm n` equals
`evalSignedTraj k (trajOfSignedPerm σ)`. -/
@[simp, grind =] theorem slotWordDesc_greedy_eq_evalSignedTraj (k : ℕ) {n : ℕ} (σ : SignedPerm n) :
    HeapForest.slotWordDesc k (fun i ↦ σ.perm i) (fun i ↦ !(σ.sign i))
      (greedySignedPermForest k σ) = evalSignedTraj k (trajOfSignedPerm σ) := by
  rw [greedySignedPermForest_apply, trajOfSignedPerm_def]
  exact slotWordDesc_greedySignedHeapParentMap_eq_evalSignedTraj k σ.perm.injective σ.sign
/-- Evaluating `slotWordAsc` on `greedySignedPermForest k σ` reverses `evalSignedTraj`. -/
theorem slotWordAsc_greedy_eq_reverse_evalSignedTraj (k : ℕ) {n : ℕ} (σ : SignedPerm n) :
    HeapForest.slotWordAsc k (fun i ↦ σ.perm i) (fun i ↦ !(σ.sign i))
      (greedySignedPermForest k σ) = (evalSignedTraj k (trajOfSignedPerm σ)).reverse := by
  rw [slotWordAsc_eq_reverse_slotWordDesc k σ.perm.injective,
    slotWordDesc_greedy_eq_evalSignedTraj]
/-- For `1 ≤ n`, the descending greedy slot word of any `σ : SignedPerm n` belongs to
`InSignedHammersleyProcess k`. -/
theorem slotWordDesc_greedy_mem_process (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (σ : SignedPerm n) :
    InSignedHammersleyProcess k
      (HeapForest.slotWordDesc k (fun i ↦ σ.perm i) (fun i ↦ !(σ.sign i))
        (greedySignedPermForest k σ)) := by
  rw [slotWordDesc_greedy_eq_evalSignedTraj]; exact evalSignedTraj_mem_process k hn _
private theorem prefixVerticesDesc_congr_descRank {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]
    {n : ℕ} {X₁ : Fin n → α₁} {X₂ : Fin n → α₂} (h : descRank X₁ = descRank X₂) (m : ℕ)
    (hm : m ≤ n) : prefixVerticesDesc X₁ m hm = prefixVerticesDesc X₂ m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [prefixVerticesDesc]; rw [ih (Nat.le_of_succ_le hm), congrFun h ⟨m, hm⟩]
private theorem map_sortedVerticesDesc_perm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (HeapForest.sortedVerticesDesc (fun i ↦ π i)).map π = (List.finRange n).reverse := by
  refine eq_of_perm_of_pairwise_asym (fun a b : Fin n ↦ b < a)
    (fun _ _ h1 h2 ↦ lt_asymm h1 h2) ?_ ?_ ?_
  · have hperm₁ : List.Perm ((HeapForest.sortedVerticesDesc (fun i ↦ π i)).map π)
        ((List.finRange n).map π) := (HeapForest.sortedVerticesDesc_perm _).map π
    have hperm₂ : List.Perm ((List.finRange n).map π) (List.finRange n) :=
      (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map π.injective)
        (List.nodup_finRange n)).mpr fun x ↦ by
        simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
        exact ⟨π.symm x, π.apply_symm_apply x⟩
    exact hperm₁.trans (hperm₂.trans (List.reverse_perm _).symm)
  · rw [List.pairwise_map]
    exact pairwise_strict_of_le_of_nodup (f := fun i ↦ OrderDual.toDual (π i)) π.injective
      (HeapForest.pairwise_sortedVerticesDesc (fun i ↦ π i))
      ((HeapForest.sortedVerticesDesc_perm _).nodup_iff.mpr (List.nodup_finRange n))
  · rw [List.pairwise_reverse]; exact List.pairwise_lt_finRange n

/-- Injectivity of the Lehmer signed-trajectory encoding `trajOfSignedPerm`. -/
theorem trajOfSignedPerm_injective {n : ℕ} : Function.Injective (trajOfSignedPerm (n := n)) := by
  intro σ₁ σ₂ h
  have hrank : descRank (fun i ↦ σ₁.perm i) = descRank (fun i ↦ σ₂.perm i) :=
    funext fun m ↦ (Prod.ext_iff.mp (congrFun h m)).1
  have hsign : σ₁.sign = σ₂.sign := funext fun m ↦
    Bool.not_inj (Prod.ext_iff.mp (congrFun h m)).2
  have hverts : HeapForest.sortedVerticesDesc (fun i ↦ σ₁.perm i) =
      HeapForest.sortedVerticesDesc (fun i ↦ σ₂.perm i) := by
    rw [← prefixVerticesDesc_full σ₁.perm.injective, ← prefixVerticesDesc_full σ₂.perm.injective]
    exact prefixVerticesDesc_congr_descRank hrank n le_rfl
  have hmap : (HeapForest.sortedVerticesDesc (fun i ↦ σ₁.perm i)).map σ₁.perm =
      (HeapForest.sortedVerticesDesc (fun i ↦ σ₁.perm i)).map σ₂.perm := by
    calc (HeapForest.sortedVerticesDesc (fun i ↦ σ₁.perm i)).map σ₁.perm
        = (List.finRange n).reverse := map_sortedVerticesDesc_perm σ₁.perm
      _ = (HeapForest.sortedVerticesDesc (fun i ↦ σ₂.perm i)).map σ₂.perm :=
          (map_sortedVerticesDesc_perm σ₂.perm).symm
      _ = (HeapForest.sortedVerticesDesc (fun i ↦ σ₁.perm i)).map σ₂.perm := by rw [hverts]
  have hmem_eq : ∀ {L : List (Fin n)}, L.map σ₁.perm = L.map σ₂.perm →
      ∀ i ∈ L, σ₁.perm i = σ₂.perm i := by
    intro L hL i hi; induction L with
    | nil => simp at hi
    | cons a xs ih =>
      rcases List.cons.inj hL with ⟨ha, hxs⟩
      exact (List.mem_cons.mp hi).elim (fun e ↦ e ▸ ha) (ih hxs)
  have hperm : σ₁.perm = σ₂.perm := Equiv.ext fun i ↦
    hmem_eq hmap i ((HeapForest.sortedVerticesDesc_perm _).mem_iff.mpr (List.mem_finRange i))
  cases σ₁; cases σ₂; dsimp at hperm hsign; subst hperm hsign; rfl

/-- Lehmer trajectory bijection between signed permutations `SignedPerm n` and signed Hammersley
trajectories `SignedHammersleyTraj n` (both of cardinality $2^n \cdot n!$). -/
noncomputable def signedPermTrajEquiv (n : ℕ) : SignedPerm n ≃ SignedHammersleyTraj n :=
  Equiv.ofBijective trajOfSignedPerm
    ((Fintype.bijective_iff_injective_and_card trajOfSignedPerm).mpr
      ⟨trajOfSignedPerm_injective,
        (SignedPerm.card_eq n).trans (card_signedHammersleyTraj n).symm⟩)
@[simp, grind =] theorem signedPermTrajEquiv_apply (n : ℕ) (σ : SignedPerm n) :
    signedPermTrajEquiv n σ = trajOfSignedPerm σ := by rfl
theorem slotWordDesc_greedy_eq_evalSignedTraj_equiv (k : ℕ) {n : ℕ} (σ : SignedPerm n) :
    HeapForest.slotWordDesc k (fun i ↦ σ.perm i) (fun i ↦ !(σ.sign i))
      (greedySignedPermForest k σ) = evalSignedTraj k (signedPermTrajEquiv n σ) := by simp

/-! ### Fiber multiplicity and expected tree-count generating identity $Z_n^k$ -/

/-- For $1 \le n$ and $w \in \Gamma_k^n$, the number of signed permutations `σ : SignedPerm n`
whose greedy descending slot word equals `w` is $F_k(w) = \text{`signedHammersleySeries k w`}$. -/
theorem card_signedPerm_slotWordDesc_eq_series (k : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {w : List (SignedLetter k)} (hw : w.length = n) :
    (Finset.univ.filter fun σ : SignedPerm n ↦
        HeapForest.slotWordDesc k (fun i ↦ σ.perm i) (fun i ↦ !(σ.sign i))
          (greedySignedPermForest k σ) = w).card = signedHammersleySeries k w := by
  subst hw; rw [signedHammersleySeries_of_ne_nil k (List.length_pos_iff.mp hn)]
  refine Finset.card_bij (fun σ _ ↦ signedPermTrajEquiv w.length σ)
    (fun σ hσ ↦ ?_) (fun _ _ _ _ heq ↦ (signedPermTrajEquiv w.length).injective heq)
    (fun t ht ↦ ⟨(signedPermTrajEquiv w.length).symm t, ?_, by simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rwa [← slotWordDesc_greedy_eq_evalSignedTraj_equiv]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rwa [slotWordDesc_greedy_eq_evalSignedTraj_equiv, Equiv.apply_symm_apply]

/-- Summing $k$-ary heap numbers over all `σ : SignedPerm n` ($n \ge 1$) equals summing
$F_k(z) \cdot \mathrm{trees}_k(z)$ over all length-$n$ words $z \in \Gamma_k^n$. -/
theorem sum_signedPermArityHeapNumber_eq_sum_series_mul_treesFormula (k : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    (∑ σ : SignedPerm n, signedPermArityHeapNumber k σ) =
      ∑ f : Fin n → SignedLetter k,
        signedHammersleySeries k (List.ofFn f) * treesFormula k (List.ofFn f) := by
  let wordTuple : SignedPerm n → (Fin n → SignedLetter k) := fun σ i ↦
    (HeapForest.slotWordDesc k (fun j ↦ σ.perm j) (fun j ↦ !(σ.sign j))
      (greedySignedPermForest k σ))[i.val]'(by simp)
  have hofFn : ∀ σ : SignedPerm n, List.ofFn (wordTuple σ) =
      HeapForest.slotWordDesc k (fun j ↦ σ.perm j) (fun j ↦ !(σ.sign j))
        (greedySignedPermForest k σ) := fun σ ↦
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp [wordTuple]
  have hterm : ∀ σ : SignedPerm n,
      signedPermArityHeapNumber k σ = treesFormula k (List.ofFn (wordTuple σ)) := fun σ ↦ by
    rw [hofFn, signedPermArityHeapNumber_eq_greedy_treeCount]
    exact treeCount_eq_treesFormula_slotWordDesc k (fun j ↦ σ.perm j) (fun j ↦ !(σ.sign j))
      (greedySignedPermForest_isSignedHeapForest k σ).toHeapForest
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := wordTuple) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hcongr : ∀ σ ∈ Finset.univ.filter (fun σ : SignedPerm n ↦ wordTuple σ = f),
      treesFormula k (List.ofFn (wordTuple σ)) = treesFormula k (List.ofFn f) :=
    fun _ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
  have hfib : (Finset.univ.filter fun σ : SignedPerm n ↦ wordTuple σ = f) =
      Finset.univ.filter fun σ : SignedPerm n ↦
        HeapForest.slotWordDesc k (fun j ↦ σ.perm j) (fun j ↦ !(σ.sign j))
          (greedySignedPermForest k σ) = List.ofFn f := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ by rw [← hofFn σ, h], fun h ↦ List.ofFn_injective (by rw [hofFn σ, h])⟩
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.nsmul_eq_mul, hfib,
    card_signedPerm_slotWordDesc_eq_series k hn List.length_ofFn]

/-- Expected number $Z_n^k$ of greedy $k$-ary signed min-heap trees on a uniformly random signed
permutation of length `n`. -/
noncomputable def expectedSignedHeapTrees (k n : ℕ) : ℚ :=
  ((1 : ℚ) / ((2 : ℚ) ^ n * (n.factorial : ℚ))) *
    ∑ σ : SignedPerm n, (signedPermArityHeapNumber k σ : ℚ)
theorem expectedSignedHeapTrees_def (k : ℕ) : expectedSignedHeapTrees k = fun n ↦
    ((1 : ℚ) / ((2 : ℚ) ^ n * (n.factorial : ℚ))) *
      ∑ σ : SignedPerm n, (signedPermArityHeapNumber k σ : ℚ) := by rfl
@[grind =] theorem expectedSignedHeapTrees_apply (k n : ℕ) : expectedSignedHeapTrees k n =
    ((1 : ℚ) / ((2 : ℚ) ^ n * (n.factorial : ℚ))) *
      ∑ σ : SignedPerm n, (signedPermArityHeapNumber k σ : ℚ) := by rfl
theorem expectedSignedHeapTrees_eq_div_card (k n : ℕ) :
    expectedSignedHeapTrees k n =
      (∑ σ : SignedPerm n, (signedPermArityHeapNumber k σ : ℚ)) /
        (Fintype.card (SignedPerm n) : ℚ) := by
  rw [expectedSignedHeapTrees_apply, SignedPerm.card_eq, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, one_div_mul_eq_div]

/-- Expected tree-count generating identity for $Z_n^k$: for $1 \le n$, the average $k$-ary heap
number over `SignedPerm n` equals
$\frac{1}{2^n \cdot n!} \sum_{z \in \Gamma_k^n} F_k(z) \cdot \mathrm{trees}_k(z)$. -/
theorem expectedSignedHeapTrees_eq_scalingZ (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((1 : ℚ) / ((2 : ℚ) ^ n * (n.factorial : ℚ))) *
        (∑ σ : SignedPerm n, (signedPermArityHeapNumber k σ : ℚ)) =
      ((1 : ℚ) / ((2 : ℚ) ^ n * (n.factorial : ℚ))) *
        ∑ f : Fin n → SignedLetter k,
          (signedHammersleySeries k (List.ofFn f) : ℚ) * (treesFormula k (List.ofFn f) : ℚ) := by
  congr 1; have h := sum_signedPermArityHeapNumber_eq_sum_series_mul_treesFormula k hn
  have hq : ((∑ σ : SignedPerm n, signedPermArityHeapNumber k σ : ℕ) : ℚ) =
      ((∑ f : Fin n → SignedLetter k,
        signedHammersleySeries k (List.ofFn f) * treesFormula k (List.ofFn f) : ℕ) : ℚ) :=
    congrArg Nat.cast h
  simpa only [Nat.cast_sum, Nat.cast_mul] using hq

theorem expectedSignedHeapTrees_eq_sum_series (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    expectedSignedHeapTrees k n =
      ((1 : ℚ) / ((2 : ℚ) ^ n * (n.factorial : ℚ))) *
        ∑ f : Fin n → SignedLetter k,
          (signedHammersleySeries k (List.ofFn f) : ℚ) * (treesFormula k (List.ofFn f) : ℚ) := by
  rw [expectedSignedHeapTrees_apply]; exact expectedSignedHeapTrees_eq_scalingZ k hn

end Papers.arxiv_2405_14275
