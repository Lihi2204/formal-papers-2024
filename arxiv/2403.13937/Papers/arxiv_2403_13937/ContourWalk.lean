module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "k-non-crossing trees and
   edge statistics modulo k", arXiv:2403.13937v1, https://arxiv.org/abs/2403.13937v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13937.Defs

import Mathlib.Algebra.BigOperators.Fin

/-!
# Contour Walk Bijection Between k-Non-Crossing Trees and k-Dyck Paths

Explicit contour walk bijection between `k`-non-crossing trees (`KNoncrossingTree k`) and
`0`-bounded `k`-Dyck paths (`BoundedKDyckPath k 0`), proved under standard Lean axioms.

## Main declarations

- **Contour walk**: `contourWalkButterfly`, `contourWalkButterfly_node`,
  `kDyckHeight_contourWalkButterfly`, `contourWalkList_prime_blocks`, `contourWalkTree`,
  `toList_contourWalkTree`, `numDown_contourWalkTree`.
- **Inverse prime-block decomposition**: `contourWalkEquiv`, `contourWalkEquiv_apply`,
  `numDown_contourWalkEquiv`.

## Source correspondence

- `main.tex` (`arXiv:2403.13937v1`), Sections 2 and 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_13937

/-! ### 1. List and Height Helpers -/

private lemma sum_finRange_eq {α : Type*} [AddCommMonoid α] (n : ℕ) (f : Fin n → α) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, ih,
      Fin.sum_univ_succ]

private lemma take_add_one_eq {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] :=
  List.take_add_one.trans (by simp [hi])

private lemma height_take_add_one {k : ℕ} (l : List KDyckStep) {i : ℕ} (hi : i < l.length) :
    kDyckHeight k (l.take (i + 1)) = kDyckHeight k (l.take i) + l[i].delta k := by
  rw [take_add_one_eq l hi, kDyckHeight_append]; simp

/-- A step list of `k`-Dyck height `0` has `k` times as many up-steps as down-steps. -/
lemma count_U_eq_of_height_zero {k : ℕ} {l : List KDyckStep}
    (hl : kDyckHeight k l = 0) : l.count .U = k * l.count .D := by
  rw [kDyckHeight_eq_sub] at hl; omega

private lemma kDyckStep_eq_U_of_delta_nonneg {k : ℕ} [NeZero k] {s : KDyckStep}
    (hs : 0 ≤ s.delta k) : s = .U := by
  cases s with
  | U => rfl
  | D => have hk : 0 < k := NeZero.pos k; simp only [KDyckStep.delta_D] at hs; omega

private lemma count_D_flatMap {α : Type*} (l : List α) (f : α → List KDyckStep) :
    (l.flatMap f).count .D = (l.map fun x ↦ (f x).count .D).sum := by
  induction l with | nil => simp | cons a l ih => simp [List.count_append, ih]

private lemma count_U_flatMap {α : Type*} (l : List α) (f : α → List KDyckStep) :
    (l.flatMap f).count .U = (l.map fun x ↦ (f x).count .U).sum := by
  induction l with | nil => simp | cons a l ih => simp [List.count_append, ih]

private lemma height_flatMap_eq_zero {k : ℕ} {α : Type*} (l : List α) (f : α → List KDyckStep)
    (hf : ∀ x ∈ l, kDyckHeight k (f x) = 0) : kDyckHeight k (l.flatMap f) = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, kDyckHeight_append, hf a List.mem_cons_self, zero_add]
    exact ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx)

private lemma prefix_ge_flatMap {k : ℕ} {α : Type*} (l : List α) (f : α → List KDyckStep)
    (h0 : ∀ x ∈ l, kDyckHeight k (f x) = 0)
    (hge : ∀ x ∈ l, ∀ i, 0 ≤ kDyckHeight k ((f x).take i)) :
    ∀ i, 0 ≤ kDyckHeight k ((l.flatMap f).take i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro i
    simp only [List.flatMap_cons, List.take_append, kDyckHeight_append]
    by_cases hi : i ≤ (f a).length
    · rw [Nat.sub_eq_zero_of_le hi, List.take_zero, kDyckHeight_nil, add_zero]
      exact hge a List.mem_cons_self i
    · rw [List.take_of_length_le (Nat.le_of_not_ge hi), h0 a List.mem_cons_self, zero_add]
      exact ih (fun x hx ↦ h0 x (List.mem_cons_of_mem a hx))
        (fun x hx ↦ hge x (List.mem_cons_of_mem a hx)) (i - (f a).length)

/-! ### 2. Contour Walk of Butterflies and Trees -/

mutual

/-- Contour walk of a `k`-butterfly `b` producing a prime `0`-bounded `k`-Dyck path of `b.numNodes`
down-steps: `[.U]` for entering `b`, `(k - 1)` separator `.U` steps interlaced with the contour
walks of each child slot `0, ..., k - 1`, and `[.D]` for returning from `b`. -/
@[expose] def contourWalkButterfly {k : ℕ} [NeZero k] : KButterfly k → List KDyckStep
  | .node children =>
    [.U] ++ ((List.finRange k).flatMap fun i ↦
      (if i.1 = 0 then [] else [.U]) ++ contourWalkButterflyList (children i)) ++ [.D]

/-- Auxiliary contour walk concatenation across a list of `k`-butterflies. -/
@[expose] def contourWalkButterflyList {k : ℕ} [NeZero k] :
    List (KButterfly k) → List KDyckStep
  | [] => []
  | b :: bs => contourWalkButterfly b ++ contourWalkButterflyList bs

end

private lemma contourWalkButterflyList_eq_flatMap {k : ℕ} [NeZero k] (bs : List (KButterfly k)) :
    contourWalkButterflyList bs = bs.flatMap contourWalkButterfly := by
  induction bs with | nil => rfl | cons b bs ih => simp [contourWalkButterflyList, ih]

/-- Unfolding of `contourWalkButterfly` on a node. -/
@[simp] theorem contourWalkButterfly_node {k : ℕ} [NeZero k]
    (children : Fin k → List (KButterfly k)) :
    contourWalkButterfly (.node children) =
      [.U] ++ ((List.finRange k).flatMap fun i ↦
        (if i.1 = 0 then [] else [.U]) ++ (children i).flatMap contourWalkButterfly) ++ [.D] := by
  simp only [contourWalkButterfly, contourWalkButterflyList_eq_flatMap]

private lemma count_D_contourWalkButterfly {k : ℕ} [NeZero k] (b : KButterfly k) :
    (contourWalkButterfly b).count .D = b.numNodes := by
  induction hn : b.numNodes using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    cases b with
    | node children =>
      have hlt : ∀ i, ∀ c ∈ children i, c.numNodes < n := fun i c hc ↦
        hn ▸ KButterfly.numNodes_child_lt children hc
      rw [contourWalkButterfly_node, KButterfly.numNodes_node] at *
      simp only [List.count_append, List.count_cons, List.count_nil, zero_add, count_D_flatMap]
      have hmap : (List.finRange k).map (fun x ↦
          (if x.1 = 0 then ([] : List KDyckStep) else [.U]).count .D +
            ((children x).map fun c ↦ (contourWalkButterfly c).count .D).sum) =
          (List.finRange k).map (fun i ↦ ((children i).map KButterfly.numNodes).sum) := by
        refine List.map_congr_left fun i _ ↦ ?_
        have hif : ((if i.1 = 0 then ([] : List KDyckStep) else [.U]).count .D) = 0 := by
          split_ifs <;> simp
        rw [hif, zero_add]
        exact congrArg List.sum (List.map_congr_left fun c hc ↦ ih c.numNodes (hlt i c hc) c rfl)
      rw [hmap, sum_finRange_eq]
      have hU : (KDyckStep.U == KDyckStep.D) = false := rfl
      have hD : (KDyckStep.D == KDyckStep.D) = true := rfl
      simp only [hU, hD, Bool.false_eq_true, ↓reduceIte] at hn ⊢; omega

private lemma count_U_sep_finRange (k : ℕ) [NeZero k] :
    ((List.finRange k).map fun i : Fin k ↦
      (if i.1 = 0 then ([] : List KDyckStep) else [.U]).count .U).sum = k - 1 := by
  rw [sum_finRange_eq]
  have hterm : ∀ i : Fin k,
      (if i.1 = 0 then ([] : List KDyckStep) else [.U]).count .U = if i = 0 then 0 else 1 := by
    intro i; by_cases hi : i = 0
    · subst hi; simp
    · have hval : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hi, hval]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
    smul_eq_mul, mul_one]
  have hsub : (Finset.univ.filter fun i : Fin k ↦ ¬i = 0) = Finset.univ.erase 0 := by ext i; simp
  rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]

private lemma count_U_contourWalkButterfly {k : ℕ} [NeZero k] (b : KButterfly k) :
    (contourWalkButterfly b).count .U = k * b.numNodes := by
  induction hn : b.numNodes using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    cases b with
    | node children =>
      have hlt : ∀ i, ∀ c ∈ children i, c.numNodes < n := fun i c hc ↦
        hn ▸ KButterfly.numNodes_child_lt children hc
      rw [contourWalkButterfly_node]
      rw [KButterfly.numNodes_node] at hn
      simp only [List.count_append, List.count_cons, List.count_nil]
      rw [count_U_flatMap]
      have hmap : ∀ i : Fin k,
          ((if i.1 = 0 then ([] : List KDyckStep) else [.U]) ++
            (children i).flatMap contourWalkButterfly).count .U =
          (if i.1 = 0 then ([] : List KDyckStep) else [.U]).count .U +
            k * ((children i).map KButterfly.numNodes).sum := by
        intro i
        rw [List.count_append, count_U_flatMap]
        congr 1
        have hchild : (children i).map (fun c ↦ (contourWalkButterfly c).count .U) =
            (children i).map (fun c ↦ k * c.numNodes) :=
          List.map_congr_left fun c hc ↦ ih c.numNodes (hlt i c hc) c rfl
        rw [hchild]
        induction (children i) with | nil => simp | cons c cs hcs => simp [hcs, mul_add]
      have hsplit : ((List.finRange k).map fun i ↦
          ((if i.1 = 0 then ([] : List KDyckStep) else [.U]) ++
            (children i).flatMap contourWalkButterfly).count .U).sum =
          ((List.finRange k).map fun i : Fin k ↦
            (if i.1 = 0 then ([] : List KDyckStep) else [.U]).count .U).sum +
          ((List.finRange k).map fun i : Fin k ↦
            k * ((children i).map KButterfly.numNodes).sum).sum := by
        simp_rw [hmap, sum_finRange_eq, Finset.sum_add_distrib]
      rw [hsplit, count_U_sep_finRange, sum_finRange_eq, ← Finset.mul_sum]
      have hU : (KDyckStep.U == KDyckStep.U) = true := rfl
      have hD : (KDyckStep.D == KDyckStep.U) = false := rfl
      simp only [hU, hD, Bool.false_eq_true, ↓reduceIte]
      have hk : 1 ≤ k := NeZero.pos k
      rw [← hn, Nat.mul_add, Nat.mul_one]; omega

/-- The contour walk of any `k`-butterfly has net `k`-Dyck height `0`. -/
theorem kDyckHeight_contourWalkButterfly {k : ℕ} [NeZero k] (b : KButterfly k) :
    kDyckHeight k (contourWalkButterfly b) = 0 := by
  rw [kDyckHeight_eq_sub, count_U_contourWalkButterfly, count_D_contourWalkButterfly]
  push_cast; ring

private lemma contourWalkButterfly_inner_props {k : ℕ} [NeZero k]
    (children : Fin k → List (KButterfly k))
    (hchild_ge : ∀ i : Fin k, ∀ c ∈ children i, ∀ j,
      0 ≤ kDyckHeight k ((contourWalkButterfly c).take j)) :
    let inner := (List.finRange k).flatMap fun i ↦
      (if i.1 = 0 then [] else [.U]) ++ (children i).flatMap contourWalkButterfly
    kDyckHeight k inner = (k : ℤ) - 1 ∧ ∀ j, 0 ≤ kDyckHeight k (inner.take j) := by
  have hinner_h : kDyckHeight k ((List.finRange k).flatMap fun i ↦
      (if i.1 = 0 then [] else [.U]) ++ (children i).flatMap contourWalkButterfly) =
      (k : ℤ) - 1 := by
    have hb := contourWalkButterfly_node children
    have h0 := kDyckHeight_contourWalkButterfly (.node children)
    rw [hb, kDyckHeight_append, kDyckHeight_append] at h0
    simp only [kDyckHeight_cons, kDyckHeight_nil, KDyckStep.delta_U, KDyckStep.delta_D,
      add_zero] at h0
    omega
  refine ⟨hinner_h, ?_⟩
  have hchunk : ∀ (l : List (Fin k)) (j : ℕ),
      0 ≤ kDyckHeight k ((l.flatMap fun i ↦
        (if i.1 = 0 then [] else [.U]) ++ (children i).flatMap contourWalkButterfly).take j) := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      intro j
      simp only [List.flatMap_cons]
      have hpart0 : kDyckHeight k ((children i).flatMap contourWalkButterfly) = 0 :=
        height_flatMap_eq_zero (children i) contourWalkButterfly fun c _ ↦
          kDyckHeight_contourWalkButterfly c
      have hpart_ge : ∀ m, 0 ≤ kDyckHeight k (((children i).flatMap contourWalkButterfly).take m) :=
        prefix_ge_flatMap (children i) contourWalkButterfly
          (fun c _ ↦ kDyckHeight_contourWalkButterfly c) (hchild_ge i)
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceIte, List.nil_append, List.take_append, kDyckHeight_append]
        by_cases hj : j ≤ ((children i).flatMap contourWalkButterfly).length
        · rw [Nat.sub_eq_zero_of_le hj, List.take_zero, kDyckHeight_nil, add_zero]; exact hpart_ge j
        · rw [List.take_of_length_le (Nat.le_of_not_ge hj), hpart0, zero_add]
          exact ih (j - ((children i).flatMap contourWalkButterfly).length)
      · simp only [hi0, ↓reduceIte]
        have hchunk_h :
            kDyckHeight k ([KDyckStep.U] ++ (children i).flatMap contourWalkButterfly) = 1 := by
          rw [kDyckHeight_append, hpart0]; simp
        by_cases hj : j ≤ ([KDyckStep.U] ++ (children i).flatMap contourWalkButterfly).length
        · rw [List.take_append_of_le_length hj]
          cases j with
          | zero => simp only [List.take_zero, kDyckHeight_nil, le_refl]
          | succ j' =>
            simp only [List.singleton_append, List.take_succ_cons, kDyckHeight_cons,
              KDyckStep.delta_U]
            have := hpart_ge j'; omega
        · rw [List.take_append, kDyckHeight_append,
            List.take_of_length_le (Nat.le_of_not_ge hj), hchunk_h]
          have := ih (j - ([KDyckStep.U] ++ (children i).flatMap contourWalkButterfly).length)
          omega
  exact hchunk (List.finRange k)

private lemma contourWalkButterfly_prime {k : ℕ} [NeZero k] (b : KButterfly k) :
    (∀ j, 0 ≤ kDyckHeight k ((contourWalkButterfly b).take j)) ∧
      (∀ j, 0 < j → j < (contourWalkButterfly b).length →
        1 ≤ kDyckHeight k ((contourWalkButterfly b).take j)) := by
  induction hn : b.numNodes using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    cases b with
    | node children =>
      obtain ⟨hinner_h, hinner_ge⟩ := contourWalkButterfly_inner_props children fun i c hc j ↦
        (ih c.numNodes (hn ▸ KButterfly.numNodes_child_lt children hc) c rfl).1 j
      rw [contourWalkButterfly_node]
      set inner := (List.finRange k).flatMap fun i ↦
        (if i.1 = 0 then [] else [.U]) ++ (children i).flatMap contourWalkButterfly
      refine ⟨fun j ↦ ?_, fun j hj0 hjlt ↦ ?_⟩
      · cases j with
        | zero => simp
        | succ j' =>
          simp only [List.cons_append, List.nil_append, List.take_succ_cons, kDyckHeight_cons,
            KDyckStep.delta_U]
          by_cases hj' : j' ≤ inner.length
          · rw [List.take_append_of_le_length hj']; have := hinner_ge j'; omega
          · rw [List.take_of_length_le (by simp; omega), kDyckHeight_append, hinner_h]
            simp; omega
      · cases j with
        | zero => omega
        | succ j' =>
          simp only [List.cons_append, List.nil_append, List.length_cons, List.length_append,
            Nat.add_lt_add_iff_right] at hjlt
          have hj'_le : j' ≤ inner.length := by simp at hjlt; omega
          simp only [List.cons_append, List.nil_append, List.take_succ_cons, kDyckHeight_cons,
            KDyckStep.delta_U, List.take_append_of_le_length hj'_le]
          have := hinner_ge j'; omega

/-- Concatenating contour walks of a list of `k`-butterflies yields a `0`-height walk with
nonnegative prefix heights. -/
lemma contourWalkList_prime_blocks {k : ℕ} [NeZero k] (bs : List (KButterfly k)) :
    kDyckHeight k (bs.flatMap contourWalkButterfly) = 0 ∧
      ∀ j, 0 ≤ kDyckHeight k ((bs.flatMap contourWalkButterfly).take j) :=
  ⟨height_flatMap_eq_zero bs contourWalkButterfly fun b _ ↦ kDyckHeight_contourWalkButterfly b,
   prefix_ge_flatMap bs contourWalkButterfly
     (fun b _ ↦ kDyckHeight_contourWalkButterfly b)
     (fun b _ ↦ (contourWalkButterfly_prime b).1)⟩

/-- Contour walk of a `k`-non-crossing tree `t`, concatenating the prime `k`-Dyck blocks of its
root child butterflies into a `0`-bounded `k`-Dyck path. -/
@[expose] def contourWalkTree {k : ℕ} [NeZero k] (t : KNoncrossingTree k) :
    BoundedKDyckPath k 0 where
  toList := t.rootChildren.flatMap contourWalkButterfly
  count_U_eq := count_U_eq_of_height_zero (contourWalkList_prime_blocks t.rootChildren).1
  prefix_ge i := by
    rw [Nat.cast_zero, neg_zero]; exact (contourWalkList_prime_blocks t.rootChildren).2 i

/-- Definitional unfolding of `contourWalkTree` on `.toList`. -/
@[simp] theorem toList_contourWalkTree {k : ℕ} [NeZero k] (t : KNoncrossingTree k) :
    (contourWalkTree t).toList = t.rootChildren.flatMap contourWalkButterfly := rfl

/-- The number of down-steps in `contourWalkTree t` equals `t.numEdges`. -/
@[simp] theorem numDown_contourWalkTree {k : ℕ} [NeZero k] (t : KNoncrossingTree k) :
    (contourWalkTree t).numDown = t.numEdges := by
  rw [BoundedKDyckPath.numDown_def, toList_contourWalkTree, count_D_flatMap,
    KNoncrossingTree.numEdges_def]
  congr 1; exact List.map_congr_left fun b _ ↦ count_D_contourWalkButterfly b

/-! ### 3. Prime-Block Decomposition and Inverse Equivalence -/

private def firstReturnFinset (k : ℕ) (l : List KDyckStep) : Finset ℕ :=
  (Finset.Icc 1 l.length).filter fun j ↦ kDyckHeight k (l.take j) ≤ 0

private lemma firstReturnFinset_nonempty (k : ℕ) {l : List KDyckStep}
    (hne : l ≠ []) (h0 : kDyckHeight k l = 0) : (firstReturnFinset k l).Nonempty :=
  ⟨l.length, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr hne).ne', le_rfl⟩, by simp [h0]⟩⟩

private def firstReturnIdx (k : ℕ) {l : List KDyckStep}
    (hne : l ≠ []) (h0 : kDyckHeight k l = 0) : ℕ :=
  (firstReturnFinset k l).min' (firstReturnFinset_nonempty k hne h0)

private def firstInner (k : ℕ) {l : List KDyckStep}
    (hne : l ≠ []) (h0 : kDyckHeight k l = 0) : List KDyckStep :=
  (l.take (firstReturnIdx k hne h0 - 1)).drop 1

private def firstRest (k : ℕ) {l : List KDyckStep}
    (hne : l ≠ []) (h0 : kDyckHeight k l = 0) : List KDyckStep :=
  l.drop (firstReturnIdx k hne h0)

private lemma firstReturnIdx_props (k : ℕ) [NeZero k] {l : List KDyckStep}
    (hne : l ≠ []) (h0 : kDyckHeight k l = 0) (hge : ∀ j, 0 ≤ kDyckHeight k (l.take j)) :
    let m := firstReturnIdx k hne h0
    2 ≤ m ∧ m ≤ l.length ∧ kDyckHeight k (l.take m) = 0 ∧
      (∀ j, 0 < j → j < m → 1 ≤ kDyckHeight k (l.take j)) := by
  set m := firstReturnIdx k hne h0
  have hm_mem : m ∈ firstReturnFinset k l := Finset.min'_mem _ _
  have hm_icc := (Finset.mem_filter.mp hm_mem).1
  have hm_le0 := (Finset.mem_filter.mp hm_mem).2
  have hm_ge0 := hge m
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm_icc).1
  have hmpos : ∀ j, 0 < j → j < m → 1 ≤ kDyckHeight k (l.take j) := by
    intro j hj0 hjlt; by_contra hnot
    have hjmem : j ∈ firstReturnFinset k l :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj0, hjlt.le.trans (Finset.mem_Icc.mp hm_icc).2⟩,
        by omega⟩
    have hle := Finset.min'_le _ j hjmem
    change m ≤ j at hle; omega
  have hne_pos : 0 < l.length := List.length_pos_iff.mpr hne
  have hl0 : l[0] = .U := by
    apply kDyckStep_eq_U_of_delta_nonneg (k := k)
    have h1 := hge 1; rw [take_add_one_eq l hne_pos] at h1; simpa using h1
  have hm2 : 2 ≤ m := by
    by_contra hnot; have hm_eq : m = 1 := by omega
    have h1 : kDyckHeight k (l.take m) = 0 := by omega
    rw [hm_eq, take_add_one_eq l hne_pos] at h1; simp [hl0] at h1
  exact ⟨hm2, (Finset.mem_Icc.mp hm_icc).2, by omega, hmpos⟩

private lemma splitFirstReturn_props {k : ℕ} [NeZero k] {l : List KDyckStep}
    (hne : l ≠ []) (h0 : kDyckHeight k l = 0) (hge : ∀ j, 0 ≤ kDyckHeight k (l.take j)) :
    let inner := firstInner k hne h0
    let rest := firstRest k hne h0
    l = ([.U] ++ inner ++ [.D]) ++ rest ∧
      kDyckHeight k inner = (k : ℤ) - 1 ∧
      (∀ j, 0 ≤ kDyckHeight k (inner.take j)) ∧
      kDyckHeight k rest = 0 ∧
      (∀ j, 0 ≤ kDyckHeight k (rest.take j)) ∧
      inner.length + rest.length + 2 = l.length := by
  obtain ⟨hm2, hmle, hmh0, hmpos⟩ := firstReturnIdx_props k hne h0 hge
  set m := firstReturnIdx k hne h0
  set inner := firstInner k hne h0
  set rest := firstRest k hne h0
  have hne_pos : 0 < l.length := List.length_pos_iff.mpr hne
  have hl0 : l[0] = .U := by
    apply kDyckStep_eq_U_of_delta_nonneg (k := k)
    have h1 := hge 1; rw [take_add_one_eq l hne_pos] at h1; simpa using h1
  have hm_sub_lt : m - 1 < l.length := by omega
  have hlast : l[m - 1] = .D := by
    have hprev := hmpos (m - 1) (by omega) (by omega)
    have hstep := height_take_add_one (k := k) l hm_sub_lt
    rw [show m - 1 + 1 = m by omega] at hstep
    cases hstep_eq : l[m - 1] with
    | U => rw [hstep_eq, KDyckStep.delta_U] at hstep; omega
    | D => rfl
  have htake_m1 : l.take (m - 1) = [.U] ++ inner := by
    have hlen1 : 1 ≤ (l.take (m - 1)).length := by simp; omega
    have h0' : (l.take (m - 1))[0] = .U := by simp [hl0]
    cases h : l.take (m - 1) with
    | nil => simp [h] at hlen1
    | cons x xs =>
      have hx : x = .U := by rw [← h0']; simp [h]
      subst hx
      have hxs : xs = inner := by change xs = (l.take (m - 1)).drop 1; rw [h]; rfl
      rw [hxs]; rfl
  have htake_m : l.take m = [.U] ++ inner ++ [.D] := by
    have heq : m = (m - 1) + 1 := by omega
    rw [heq, take_add_one_eq l hm_sub_lt, htake_m1, hlast]
  have hdecomp : l = ([.U] ++ inner ++ [.D]) ++ rest := by
    rw [← htake_m]
    change l = l.take m ++ l.drop m
    rw [List.take_append_drop]
  have hinner_h : kDyckHeight k inner = (k : ℤ) - 1 := by
    have h := hmh0; rw [htake_m, kDyckHeight_append, kDyckHeight_append] at h
    simp only [kDyckHeight_cons, kDyckHeight_nil, KDyckStep.delta_U, KDyckStep.delta_D,
      add_zero] at h
    omega
  have hinner_ge : ∀ j, 0 ≤ kDyckHeight k (inner.take j) := by
    intro j; by_cases hj : j ≤ inner.length
    · have hle_m1 : j + 1 ≤ m - 1 := by simp [inner, firstInner] at hj; omega
      have hp := hmpos (j + 1) (by omega) (by omega)
      have htake1 : l.take (j + 1) = [.U] ++ inner.take j := by
        have h1 : l.take (j + 1) = (l.take (m - 1)).take (j + 1) := by
          rw [List.take_take, Nat.min_eq_left hle_m1]
        rw [h1, htake_m1]; simp
      rw [htake1, kDyckHeight_append] at hp; simp at hp; omega
    · rw [List.take_of_length_le (Nat.le_of_not_ge hj), hinner_h]
      have hk : 1 ≤ k := NeZero.pos k; omega
  have hrest_h : kDyckHeight k rest = 0 := by
    have h := h0; rw [hdecomp, kDyckHeight_append, kDyckHeight_append, kDyckHeight_append,
      hinner_h] at h
    simp only [kDyckHeight_cons, kDyckHeight_nil, KDyckStep.delta_U, KDyckStep.delta_D,
      add_zero] at h
    omega
  have hrest_ge : ∀ j, 0 ≤ kDyckHeight k (rest.take j) := by
    intro j; have h := hge (m + j)
    have htake : l.take (m + j) = ([.U] ++ inner ++ [.D]) ++ rest.take j := by
      conv_lhs => rw [← List.take_append_drop m l]
      rw [List.take_append, List.take_of_length_le (by simp),
        List.length_take_of_le hmle, Nat.add_sub_cancel_left, htake_m]; rfl
    rw [htake, kDyckHeight_append, kDyckHeight_append, kDyckHeight_append, hinner_h] at h
    simp only [kDyckHeight_cons, kDyckHeight_nil, KDyckStep.delta_U, KDyckStep.delta_D,
      add_zero] at h
    omega
  refine ⟨hdecomp, hinner_h, hinner_ge, hrest_h, hrest_ge, ?_⟩
  have hlen := congrArg List.length hdecomp
  simp only [List.length_append, List.length_singleton] at hlen; omega

private lemma firstReturnIdx_butterfly_append {k : ℕ} [NeZero k]
    (children : Fin k → List (KButterfly k)) (rest : List KDyckStep)
    (hrest0 : kDyckHeight k rest = 0) (hrest_ge : ∀ j, 0 ≤ kDyckHeight k (rest.take j)) :
    let l := contourWalkButterfly (.node children) ++ rest
    have hne : l ≠ [] := by dsimp only [l]; rw [contourWalkButterfly_node]; simp
    have h0 : kDyckHeight k l = 0 := by
      rw [kDyckHeight_append, kDyckHeight_contourWalkButterfly, hrest0, zero_add]
    firstInner k hne h0 = ((List.finRange k).flatMap fun i ↦
      (if i.1 = 0 then [] else [.U]) ++ (children i).flatMap contourWalkButterfly) ∧
    firstRest k hne h0 = rest := by
  intro l hne h0
  set m := firstReturnIdx k hne h0
  have hb_len : 1 ≤ (contourWalkButterfly (.node children)).length := by
    rw [contourWalkButterfly_node]; simp
  have hge : ∀ j, 0 ≤ kDyckHeight k (l.take j) := by
    intro j; simp only [l, List.take_append, kDyckHeight_append]
    by_cases hj : j ≤ (contourWalkButterfly (.node children)).length
    · rw [Nat.sub_eq_zero_of_le hj, List.take_zero, kDyckHeight_nil, add_zero]
      exact (contourWalkButterfly_prime (.node children)).1 j
    · rw [List.take_of_length_le (Nat.le_of_not_ge hj), kDyckHeight_contourWalkButterfly, zero_add]
      exact hrest_ge (j - (contourWalkButterfly (.node children)).length)
  obtain ⟨hm2, _, hmh0, _⟩ := firstReturnIdx_props k hne h0 hge
  have hm_le : m ≤ (contourWalkButterfly (.node children)).length :=
    Finset.min'_le _ _ (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hb_len, by simp [l]⟩, by
        dsimp only [l]; rw [List.take_left, kDyckHeight_contourWalkButterfly]⟩)
  have hm_eq : m = (contourWalkButterfly (.node children)).length := by
    by_contra hne_len
    have hm_lt : m < (contourWalkButterfly (.node children)).length := lt_of_le_of_ne hm_le hne_len
    have hp := (contourWalkButterfly_prime (.node children)).2 m (by omega) hm_lt
    rw [List.take_append_of_le_length hm_le] at hmh0; omega
  set innerB := (List.finRange k).flatMap fun i ↦
    (if i.1 = 0 then [] else [.U]) ++ (children i).flatMap contourWalkButterfly
  have hl_eq : l = ([KDyckStep.U] ++ innerB) ++ ([KDyckStep.D] ++ rest) := by
    simp [l, contourWalkButterfly_node, innerB]
  have hm_sub : m - 1 = ([KDyckStep.U] ++ innerB).length := by
    rw [hm_eq, contourWalkButterfly_node]; simp [innerB]
  refine ⟨?_, ?_⟩
  · change (l.take (m - 1)).drop 1 = innerB
    rw [hm_sub, hl_eq, List.take_left]; rfl
  · change l.drop m = rest
    rw [hm_eq]; exact List.drop_left

private def lastZeroFinset (k : ℕ) (l : List KDyckStep) : Finset ℕ :=
  (Finset.range (l.length + 1)).filter fun j ↦ kDyckHeight k (l.take j) = 0

private lemma lastZeroFinset_nonempty (k : ℕ) (l : List KDyckStep) :
    (lastZeroFinset k l).Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp⟩⟩

private def lastZeroIdx (k : ℕ) (l : List KDyckStep) : ℕ :=
  (lastZeroFinset k l).max' (lastZeroFinset_nonempty k l)

private def lastPart (k : ℕ) (l : List KDyckStep) : List KDyckStep :=
  l.take (lastZeroIdx k l)

private def lastTail (k : ℕ) (l : List KDyckStep) : List KDyckStep :=
  l.drop (lastZeroIdx k l + 1)

private lemma splitLastZero_props {k : ℕ} [NeZero k] {l : List KDyckStep}
    (hl : 1 ≤ kDyckHeight k l) (hge : ∀ j, 0 ≤ kDyckHeight k (l.take j)) :
    let part := lastPart k l
    let tail := lastTail k l
    l = part ++ [.U] ++ tail ∧
      kDyckHeight k part = 0 ∧
      (∀ j, 0 ≤ kDyckHeight k (part.take j)) ∧
      kDyckHeight k tail = kDyckHeight k l - 1 ∧
      (∀ j, 0 ≤ kDyckHeight k (tail.take j)) ∧
      part.length + tail.length + 1 = l.length := by
  set m := lastZeroIdx k l
  set part := lastPart k l
  set tail := lastTail k l
  have hm_mem : m ∈ lastZeroFinset k l := Finset.max'_mem _ _
  have hm_le_len : m ≤ l.length :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
  have hmh0 : kDyckHeight k (l.take m) = 0 := (Finset.mem_filter.mp hm_mem).2
  have hm_lt : m < l.length := by
    by_contra hnot; have heq : m = l.length := Nat.le_antisymm hm_le_len (Nat.not_lt.mp hnot)
    rw [heq, List.take_length] at hmh0; omega
  have hm_gt : ∀ j, m < j → j ≤ l.length → 1 ≤ kDyckHeight k (l.take j) := by
    intro j hjgt hjle; by_contra hnot
    have hj0 : kDyckHeight k (l.take j) = 0 := by have := hge j; omega
    have hjmem : j ∈ lastZeroFinset k l :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjle), hj0⟩
    have hle : j ≤ m := Finset.le_max' _ j hjmem
    omega
  have hstepU : l[m] = .U := by
    apply kDyckStep_eq_U_of_delta_nonneg (k := k)
    have h1 := hm_gt (m + 1) (Nat.lt_succ_self m) (Nat.succ_le_of_lt hm_lt)
    rw [height_take_add_one l hm_lt, hmh0, zero_add] at h1; omega
  have hdecomp : l = part ++ [.U] ++ tail := by
    rw [← hstepU]
    change l = l.take m ++ [l[m]] ++ l.drop (m + 1)
    rw [← take_add_one_eq l hm_lt, List.take_append_drop]
  have hpart_ge : ∀ j, 0 ≤ kDyckHeight k (part.take j) := fun j ↦ by
    simp only [part, lastPart, List.take_take]; exact hge (min j m)
  have htail_h : kDyckHeight k tail = kDyckHeight k l - 1 := by
    have h := congrArg (kDyckHeight k) hdecomp
    rw [kDyckHeight_append, kDyckHeight_append] at h
    have hparth0 : kDyckHeight k part = 0 := hmh0
    rw [hparth0] at h
    simp only [kDyckHeight_cons, kDyckHeight_nil, KDyckStep.delta_U, zero_add, add_zero] at h
    omega
  have htail_ge : ∀ j, 0 ≤ kDyckHeight k (tail.take j) := by
    intro j; by_cases hj : j ≤ tail.length
    · have hp := hm_gt (m + 1 + j) (by omega) (by simp [tail, lastTail] at hj ⊢; omega)
      have htake1 : l.take (m + 1) = part ++ [.U] := by
        rw [take_add_one_eq l hm_lt, hstepU]; rfl
      have htake : l.take (m + 1 + j) = (part ++ [.U]) ++ tail.take j := by
        have hlen_m1 : (l.take (m + 1)).length = m + 1 := List.length_take_of_le (by omega)
        conv_lhs => rw [← List.take_append_drop (m + 1) l]
        rw [List.take_append, List.take_of_length_le (by simp),
          hlen_m1, Nat.add_sub_cancel_left, htake1]; rfl
      rw [htake, kDyckHeight_append, kDyckHeight_append] at hp
      have hparth0 : kDyckHeight k part = 0 := hmh0
      rw [hparth0] at hp
      simp only [kDyckHeight_cons, kDyckHeight_nil, KDyckStep.delta_U, zero_add, add_zero] at hp
      omega
    · rw [List.take_of_length_le (Nat.le_of_not_ge hj), htail_h]; omega
  refine ⟨hdecomp, hmh0, hpart_ge, htail_h, htail_ge, ?_⟩
  have hlen := congrArg List.length hdecomp
  simp only [List.length_append, List.length_singleton] at hlen; omega

private lemma lastPart_lastTail_append {k : ℕ} (l₁ l₂ : List KDyckStep)
    (hl₁0 : kDyckHeight k l₁ = 0) (hl₂_ge : ∀ j, 0 ≤ kDyckHeight k (l₂.take j)) :
    lastPart k (l₁ ++ [.U] ++ l₂) = l₁ ∧ lastTail k (l₁ ++ [.U] ++ l₂) = l₂ := by
  set l := l₁ ++ [.U] ++ l₂
  have hle : l₁.length ≤ lastZeroIdx k l :=
    Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp [l]), by
      have htake : l.take l₁.length = l₁ := by simp only [l, List.append_assoc, List.take_left]
      rw [htake, hl₁0]⟩)
  have hge_idx : lastZeroIdx k l ≤ l₁.length := by
    by_contra hnot; have hgt : l₁.length < lastZeroIdx k l := Nat.not_le.mp hnot
    have hmem : lastZeroIdx k l ∈ lastZeroFinset k l := Finset.max'_mem _ _
    have h0 := (Finset.mem_filter.mp hmem).2
    set r := lastZeroIdx k l - (l₁.length + 1)
    have heq : lastZeroIdx k l = l₁.length + 1 + r := by omega
    have htake : l.take (l₁.length + 1 + r) = (l₁ ++ [.U]) ++ l₂.take r := by
      have h1 : l = (l₁ ++ [.U]) ++ l₂ := rfl
      rw [h1, List.take_append, List.take_of_length_le (by simp)]
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel_left]
    rw [heq, htake, kDyckHeight_append, kDyckHeight_append, hl₁0] at h0
    simp only [kDyckHeight_cons, kDyckHeight_nil, KDyckStep.delta_U, zero_add, add_zero] at h0
    have := hl₂_ge r; omega
  have hidx : lastZeroIdx k l = l₁.length := Nat.le_antisymm hge_idx hle
  refine ⟨?_, ?_⟩
  · change l.take (lastZeroIdx k l) = l₁
    rw [hidx]; simp only [l, List.append_assoc, List.take_left]
  · change l.drop (lastZeroIdx k l + 1) = l₂
    rw [hidx]; exact List.drop_left' (by simp)

private def joinChunks {k : ℕ} : List (BoundedKDyckPath k 0) → List KDyckStep
  | [] => []
  | [c] => c.toList
  | c :: d :: ds => c.toList ++ [.U] ++ joinChunks (d :: ds)

private lemma joinChunks_height_and_prefix {k : ℕ} [NeZero k] :
    ∀ (cs : List (BoundedKDyckPath k 0)), cs ≠ [] →
      kDyckHeight k (joinChunks cs) = ((cs.length - 1 : ℕ) : ℤ) ∧
        ∀ j, 0 ≤ kDyckHeight k ((joinChunks cs).take j)
  | [], hne => absurd rfl hne
  | [c], _ =>
    ⟨by simpa [joinChunks] using c.height_eq_zero,
     fun j ↦ by have h := c.prefix_ge j; simpa [joinChunks] using h⟩
  | c :: d :: ds, _ => by
    obtain ⟨htail_h, htail_ge⟩ := joinChunks_height_and_prefix (d :: ds) (List.cons_ne_nil _ _)
    simp only [List.length_cons, Nat.add_sub_cancel] at htail_h
    simp only [joinChunks, List.length_cons, Nat.add_sub_cancel]
    refine ⟨?_, ?_⟩
    · rw [kDyckHeight_append, kDyckHeight_append, c.height_eq_zero, htail_h]
      simp only [kDyckHeight_cons, kDyckHeight_nil, KDyckStep.delta_U, zero_add, add_zero,
        Nat.cast_add, Nat.cast_one]; ring
    · intro j
      rw [List.append_assoc, List.take_append, kDyckHeight_append]
      by_cases hj : j ≤ c.toList.length
      · rw [Nat.sub_eq_zero_of_le hj, List.take_zero, kDyckHeight_nil, add_zero]
        have h := c.prefix_ge j; simpa using h
      · rw [List.take_of_length_le (Nat.le_of_not_ge hj), c.height_eq_zero, zero_add]
        rcases hdiff : j - c.toList.length with _ | j'
        · simp
        · simp only [List.cons_append, List.nil_append, List.take_succ_cons, kDyckHeight_cons,
            KDyckStep.delta_U]
          have := htail_ge j'; omega

private lemma joinChunks_map_finRange {k : ℕ} [NeZero k] (f : Fin k → BoundedKDyckPath k 0) :
    joinChunks ((List.finRange k).map f) =
      (List.finRange k).flatMap fun i ↦ (if i.1 = 0 then [] else [.U]) ++ (f i).toList := by
  suffices hgen : ∀ (m : ℕ) (g : Fin (m + 1) → BoundedKDyckPath k 0),
      joinChunks ((List.finRange (m + 1)).map g) =
        (List.finRange (m + 1)).flatMap fun i ↦ (if i.1 = 0 then [] else [.U]) ++ (g i).toList by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
    exact hgen m f
  intro m
  induction m with
  | zero =>
    intro g
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, Fin.val_zero, ↓reduceIte, List.nil_append,
      List.append_nil]
    rfl
  | succ m ih =>
    intro g
    rw [List.finRange_succ, List.map_cons, List.flatMap_cons]
    simp only [Fin.val_zero, ↓reduceIte, List.nil_append, List.map_map, Function.comp_def,
      List.flatMap_map]
    have hcons : joinChunks ((g 0) :: ((List.finRange (m + 1)).map fun j ↦ g j.succ)) =
        (g 0).toList ++ [.U] ++ joinChunks ((List.finRange (m + 1)).map fun j ↦ g j.succ) := by
      rw [List.finRange_succ, List.map_cons]; rfl
    rw [hcons, ih (fun j ↦ g j.succ)]
    simp only [List.append_assoc, List.finRange_succ, List.flatMap_cons, Fin.val_zero, ↓reduceIte,
      List.nil_append, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, List.flatMap_map]

private def splitChunksList (k : ℕ) [NeZero k] :
    (m : ℕ) → (inner : List KDyckStep) →
      kDyckHeight k inner = (m : ℤ) → (∀ j, 0 ≤ kDyckHeight k (inner.take j)) →
      List (BoundedKDyckPath k 0)
  | 0, inner, h0, hge =>
    [{ toList := inner
       count_U_eq := count_U_eq_of_height_zero h0
       prefix_ge := fun i ↦ by rw [Nat.cast_zero, neg_zero]; exact hge i }]
  | m + 1, inner, hm, hge =>
    have hspec := splitLastZero_props (k := k) (l := inner) (by omega) hge
    { toList := lastPart k inner
      count_U_eq := count_U_eq_of_height_zero hspec.2.1
      prefix_ge := fun i ↦ by rw [Nat.cast_zero, neg_zero]; exact hspec.2.2.1 i } ::
    splitChunksList k m (lastTail k inner) (by have := hspec.2.2.2.1; omega) hspec.2.2.2.2.1

private lemma splitChunksList_length {k : ℕ} [NeZero k] :
    ∀ (m : ℕ) (inner : List KDyckStep) (hm : kDyckHeight k inner = (m : ℤ))
      (hge : ∀ j, 0 ≤ kDyckHeight k (inner.take j)),
      (splitChunksList k m inner hm hge).length = m + 1
  | 0, _, _, _ => rfl
  | m + 1, inner, hm, hge => by
    simp only [splitChunksList, List.length_cons, splitChunksList_length m]

private lemma splitChunksList_elem_length_le {k : ℕ} [NeZero k] :
    ∀ (m : ℕ) (inner : List KDyckStep) (hm : kDyckHeight k inner = (m : ℤ))
      (hge : ∀ j, 0 ≤ kDyckHeight k (inner.take j)) (c : BoundedKDyckPath k 0),
      c ∈ splitChunksList k m inner hm hge → c.toList.length ≤ inner.length
  | 0, inner, _, _, c, hc => by
    simp only [splitChunksList, List.mem_singleton] at hc; subst hc; exact le_rfl
  | m + 1, inner, hm, hge, c, hc => by
    simp only [splitChunksList, List.mem_cons] at hc
    have hspec := splitLastZero_props (k := k) (l := inner) (by omega) hge
    rcases hc with rfl | hmem
    · dsimp only; omega
    · exact (splitChunksList_elem_length_le m _ _ _ c hmem).trans (by omega)

private lemma joinChunks_splitChunksList {k : ℕ} [NeZero k] :
    ∀ (m : ℕ) (inner : List KDyckStep) (hm : kDyckHeight k inner = (m : ℤ))
      (hge : ∀ j, 0 ≤ kDyckHeight k (inner.take j)),
      joinChunks (splitChunksList k m inner hm hge) = inner
  | 0, _, _, _ => rfl
  | m + 1, inner, hm, hge => by
    have hspec := splitLastZero_props (k := k) (l := inner) (by omega) hge
    have hlen : 1 ≤ (splitChunksList k m (lastTail k inner)
        (by have := hspec.2.2.2.1; omega) hspec.2.2.2.2.1).length := by
      rw [splitChunksList_length]; omega
    cases htail : splitChunksList k m (lastTail k inner)
        (by have := hspec.2.2.2.1; omega) hspec.2.2.2.2.1 with
    | nil => simp [htail] at hlen
    | cons d ds =>
      have hih := joinChunks_splitChunksList m (lastTail k inner)
        (by have := hspec.2.2.2.1; omega) hspec.2.2.2.2.1
      rw [htail] at hih
      simp only [splitChunksList, htail, joinChunks]
      rw [hih, ← hspec.1]

private lemma splitChunksList_joinChunks {k : ℕ} [NeZero k] :
    ∀ (m : ℕ) (cs : List (BoundedKDyckPath k 0)),
      cs.length = m + 1 →
      (hm : kDyckHeight k (joinChunks cs) = (m : ℤ)) →
      (hge : ∀ j, 0 ≤ kDyckHeight k ((joinChunks cs).take j)) →
      splitChunksList k m (joinChunks cs) hm hge = cs
  | 0, cs, hlen, hm, hge => by
    rcases cs with _ | ⟨c, _ | ⟨_, _⟩⟩ <;> simp at hlen
    simp only [splitChunksList, List.singleton_inj]
    ext1; rfl
  | m + 1, cs, hlen, hm, hge => by
    rcases cs with _ | ⟨c, _ | ⟨d, ds⟩⟩ <;> simp at hlen
    obtain ⟨htail_h, htail_ge⟩ := joinChunks_height_and_prefix (d :: ds) (List.cons_ne_nil _ _)
    simp only [List.length_cons, Nat.add_sub_cancel] at htail_h
    have htail_h' : kDyckHeight k (joinChunks (d :: ds)) = (m : ℤ) := by omega
    obtain ⟨hpart_eq, htail_eq⟩ := lastPart_lastTail_append c.toList (joinChunks (d :: ds))
      c.height_eq_zero htail_ge
    simp only [splitChunksList, List.cons.injEq]
    refine ⟨by ext1; exact hpart_eq, ?_⟩
    have hcongr : ∀ (l₁ l₂ : List KDyckStep) (hl : l₁ = l₂)
        (h1 : kDyckHeight k l₁ = (m : ℤ)) (g1 : ∀ j, 0 ≤ kDyckHeight k (l₁.take j))
        (h2 : kDyckHeight k l₂ = (m : ℤ)) (g2 : ∀ j, 0 ≤ kDyckHeight k (l₂.take j)),
        splitChunksList k m l₁ h1 g1 = splitChunksList k m l₂ h2 g2 := by
      rintro l₁ _ rfl h1 g1 h2 g2; rfl
    exact (hcongr _ _ htail_eq _ _ htail_h' htail_ge).trans
      (splitChunksList_joinChunks m (d :: ds) (by simp; omega) htail_h' htail_ge)

private def decodeForest (k : ℕ) [NeZero k] (p : BoundedKDyckPath k 0) :
    List (KButterfly k) :=
  if hne : p.toList = [] then []
  else
    have hspec := splitFirstReturn_props (k := k) hne p.height_eq_zero fun j ↦ by
      have h := p.prefix_ge j; rw [Nat.cast_zero, neg_zero] at h; exact h
    let inner := firstInner k hne p.height_eq_zero
    let rest := firstRest k hne p.height_eq_zero
    let chunks := splitChunksList k (k - 1) inner
      (by have hk : 1 ≤ k := NeZero.pos k; have h1 := hspec.2.1; dsimp only [inner]; omega)
      hspec.2.2.1
    have hchunks_len : chunks.length = k := by
      have hlen := splitChunksList_length (k - 1) inner
        (by have hk : 1 ≤ k := NeZero.pos k; have h1 := hspec.2.1; dsimp only [inner]; omega)
        hspec.2.2.1
      have hk : 1 ≤ k := NeZero.pos k; dsimp only [chunks]; omega
    let restPath : BoundedKDyckPath k 0 :=
      { toList := rest
        count_U_eq := count_U_eq_of_height_zero hspec.2.2.2.1
        prefix_ge := fun j ↦ by rw [Nat.cast_zero, neg_zero]; exact hspec.2.2.2.2.1 j }
    (KButterfly.node fun i : Fin k ↦
      decodeForest k (chunks[i.1]'(hchunks_len.symm ▸ i.2))) ::
    decodeForest k restPath
termination_by p.toList.length
decreasing_by
  · have h1 := splitChunksList_elem_length_le (k - 1) inner
      (by have hk : 1 ≤ k := NeZero.pos k; have := hspec.2.1; dsimp only [inner]; omega)
      hspec.2.2.1 _ (List.getElem_mem (l := chunks) (n := i.1) (hchunks_len.symm ▸ i.2))
    have h2 := hspec.2.2.2.2.2
    dsimp only [chunks, inner] at h1 h2; omega
  · omega

private lemma decodeForest_empty (k : ℕ) [NeZero k] (p : BoundedKDyckPath k 0)
    (hp : p.toList = []) : decodeForest k p = [] := by
  conv_lhs => unfold decodeForest
  simp [hp]

private lemma decodeForest_contourWalkList {k : ℕ} [NeZero k] :
    ∀ (n : ℕ) (bs : List (KButterfly k)),
      (bs.flatMap contourWalkButterfly).length ≤ n →
      decodeForest k (contourWalkTree ⟨bs⟩) = bs
  | _, [], _ => decodeForest_empty k _ rfl
  | 0, b :: _, hlen => by
    cases b with | node children => simp [contourWalkButterfly_node] at hlen
  | n + 1, b :: bs, hlen => by
    cases b with
    | node children =>
      have hne : (contourWalkTree ⟨(.node children) :: bs⟩).toList ≠ [] := by
        simp only [toList_contourWalkTree, List.flatMap_cons, contourWalkButterfly_node]; simp
      conv_lhs => unfold decodeForest
      split_ifs with h
      · exact absurd h hne
      set innerB := (List.finRange k).flatMap fun i ↦
        (if i.1 = 0 then [] else [.U]) ++ (children i).flatMap contourWalkButterfly
      set restB := bs.flatMap contourWalkButterfly
      obtain ⟨hinner_eq, hrest_eq⟩ := firstReturnIdx_butterfly_append children restB
        (contourWalkList_prime_blocks bs).1 (contourWalkList_prime_blocks bs).2
      have hlen_total : (([KDyckStep.U] ++ innerB ++ [KDyckStep.D]) ++ restB).length ≤ n + 1 := by
        simpa [toList_contourWalkTree, contourWalkButterfly_node, innerB, restB] using hlen
      have hlen_inner : innerB.length ≤ n := by
        simp only [List.length_append, List.length_singleton] at hlen_total; omega
      have hlen_rest : restB.length ≤ n := by
        simp only [List.length_append, List.length_singleton] at hlen_total; omega
      let cs : List (BoundedKDyckPath k 0) :=
        (List.finRange k).map fun i ↦ contourWalkTree ⟨children i⟩
      have hjoin : joinChunks cs = innerB := joinChunks_map_finRange _
      have hspec := splitFirstReturn_props (k := k) hne
        (contourWalkTree ⟨(.node children) :: bs⟩).height_eq_zero fun j ↦ by
          have h := (contourWalkTree ⟨(.node children) :: bs⟩).prefix_ge j
          rw [Nat.cast_zero, neg_zero] at h; exact h
      have hinner_h : kDyckHeight k
          (firstInner k hne (contourWalkTree ⟨(.node children) :: bs⟩).height_eq_zero) =
          ((k - 1 : ℕ) : ℤ) := by
        have hk : 1 ≤ k := NeZero.pos k; have := hspec.2.1; omega
      have hchunks_eq : splitChunksList k (k - 1)
          (firstInner k hne (contourWalkTree ⟨(.node children) :: bs⟩).height_eq_zero)
          hinner_h hspec.2.2.1 = cs := by
        have hcongr : ∀ (l₁ l₂ : List KDyckStep) (_ : l₁ = l₂)
            (h1 : kDyckHeight k l₁ = ((k - 1 : ℕ) : ℤ)) (g1 : ∀ j, 0 ≤ kDyckHeight k (l₁.take j))
            (h2 : kDyckHeight k l₂ = ((k - 1 : ℕ) : ℤ)) (g2 : ∀ j, 0 ≤ kDyckHeight k (l₂.take j)),
            splitChunksList k (k - 1) l₁ h1 g1 = splitChunksList k (k - 1) l₂ h2 g2 := by
          rintro l₁ _ rfl h1 g1 h2 g2; rfl
        have hjoin_eq : joinChunks cs =
            firstInner k hne (contourWalkTree ⟨(.node children) :: bs⟩).height_eq_zero :=
          hjoin.trans hinner_eq.symm
        refine (hcongr _ _ hjoin_eq.symm hinner_h hspec.2.2.1
          (hjoin_eq ▸ hinner_h) (hjoin_eq ▸ hspec.2.2.1)).trans ?_
        refine splitChunksList_joinChunks (k - 1) cs ?_
          (hjoin_eq ▸ hinner_h) (hjoin_eq ▸ hspec.2.2.1)
        have hk : 1 ≤ k := NeZero.pos k; simp [cs]; omega
      have hchunks_irrel : ∀ (p1 p2 : (contourWalkTree ⟨(.node children) :: bs⟩).toList ≠ [])
          (q1 q2) (h1 h2 g1 g2),
          splitChunksList k (k - 1) (firstInner k p1 q1) h1 g1 =
            splitChunksList k (k - 1) (firstInner k p2 q2) h2 g2 := fun _ _ _ _ _ _ _ _ ↦ rfl
      dsimp only
      congr 1
      · congr 1; funext i
        have hi_eq : (splitChunksList k (k - 1)
            (firstInner k h (contourWalkTree ⟨(.node children) :: bs⟩).height_eq_zero)
            hinner_h hspec.2.2.1)[i.1]'(by
              rw [splitChunksList_length]; have hk : 1 ≤ k := NeZero.pos k; omega) =
            contourWalkTree ⟨children i⟩ := by
          simp only [hchunks_irrel _ hne _ _ _ hinner_h _ hspec.2.2.1, hchunks_eq, cs,
            List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
        rw [hi_eq]
        refine decodeForest_contourWalkList n (children i) ?_
        have hmem_le : ∀ (l : List (Fin k)), i ∈ l →
            ((children i).flatMap contourWalkButterfly).length ≤
              (l.flatMap fun j ↦ (if j.1 = 0 then [] else [.U]) ++
                (children j).flatMap contourWalkButterfly).length := by
          intro l hl; induction l with
          | nil => simp at hl
          | cons j l ih =>
            simp only [List.mem_cons, List.flatMap_cons, List.length_append] at hl ⊢
            rcases hl with rfl | hmem
            · omega
            · exact (ih hmem).trans (Nat.le_add_left _ _)
        exact (hmem_le (List.finRange k) (List.mem_finRange i)).trans hlen_inner
      · have hrest_path : ({ toList := firstRest k hne
                               (contourWalkTree ⟨(.node children) :: bs⟩).height_eq_zero
                             count_U_eq := count_U_eq_of_height_zero hspec.2.2.2.1
                             prefix_ge := fun j ↦ by
                               rw [Nat.cast_zero, neg_zero]; exact hspec.2.2.2.2.1 j } :
            BoundedKDyckPath k 0) = contourWalkTree ⟨bs⟩ := by ext1; exact hrest_eq
        rw [hrest_path]; exact decodeForest_contourWalkList n bs hlen_rest

private lemma contourWalkList_decodeForest {k : ℕ} [NeZero k] :
    ∀ (n : ℕ) (p : BoundedKDyckPath k 0),
      p.toList.length ≤ n →
      (decodeForest k p).flatMap contourWalkButterfly = p.toList
  | n, p, hlen => by
    by_cases hne : p.toList = []
    · rw [decodeForest_empty k p hne, List.flatMap_nil, hne]
    · cases n with
      | zero => have := List.length_pos_iff.mpr hne; omega
      | succ n =>
        conv_lhs => unfold decodeForest
        split_ifs
        have hspec := splitFirstReturn_props (k := k) hne p.height_eq_zero fun j ↦ by
          have h := p.prefix_ge j; rw [Nat.cast_zero, neg_zero] at h; exact h
        simp only [List.flatMap_cons, contourWalkButterfly_node]
        have hlen_inner : (firstInner k hne p.height_eq_zero).length ≤ n := by
          have := hspec.2.2.2.2.2; omega
        have hlen_rest : (firstRest k hne p.height_eq_zero).length ≤ n := by
          have := hspec.2.2.2.2.2; omega
        set chunks := splitChunksList k (k - 1) (firstInner k hne p.height_eq_zero)
          (by have hk : 1 ≤ k := NeZero.pos k; have := hspec.2.1; omega) hspec.2.2.1
        have hchunks_len : chunks.length = k := by
          have hlen := splitChunksList_length (k - 1) (firstInner k hne p.height_eq_zero)
            (by have hk : 1 ≤ k := NeZero.pos k; have := hspec.2.1; omega) hspec.2.2.1
          have hk : 1 ≤ k := NeZero.pos k; dsimp only [chunks]; omega
        have hcongr : ∀ i : Fin k,
            (decodeForest k (chunks[i.1]'(hchunks_len.symm ▸ i.2))).flatMap contourWalkButterfly =
            (chunks[i.1]'(hchunks_len.symm ▸ i.2)).toList := fun i ↦
          contourWalkList_decodeForest n _
            ((splitChunksList_elem_length_le (k - 1) _ _ _ _ (List.getElem_mem _)).trans hlen_inner)
        have hflat : ((List.finRange k).flatMap fun i : Fin k ↦
            (if i.1 = 0 then [] else [.U]) ++
              (decodeForest k (chunks[i.1]'(hchunks_len.symm ▸ i.2))).flatMap
                contourWalkButterfly) =
            (List.finRange k).flatMap fun i : Fin k ↦
              (if i.1 = 0 then [] else [.U]) ++
                (chunks[i.1]'(hchunks_len.symm ▸ i.2)).toList := by
          induction (List.finRange k) with
          | nil => rfl
          | cons i l ih => simp only [List.flatMap_cons, hcongr i, ih]
        have hchunks_map : ((List.finRange k).map fun i : Fin k ↦
            chunks[i.1]'(hchunks_len.symm ▸ i.2)) = chunks :=
          List.ext_getElem
            (by rw [List.length_map, List.length_finRange, hchunks_len])
            fun j hj1 hj2 ↦ by rw [List.getElem_map, List.getElem_finRange]; simp
        have hjoin : ((List.finRange k).flatMap fun i : Fin k ↦
            (if i.1 = 0 then [] else [.U]) ++
              (chunks[i.1]'(hchunks_len.symm ▸ i.2)).toList) = joinChunks chunks := by
          rw [← joinChunks_map_finRange, hchunks_map]
        rw [hflat, hjoin, joinChunks_splitChunksList,
          contourWalkList_decodeForest n _ hlen_rest, ← hspec.1]

/-- Explicit bijection between `k`-non-crossing trees and `0`-bounded `k`-Dyck paths via the
contour walk. -/
def contourWalkEquiv (k : ℕ) [NeZero k] : KNoncrossingTree k ≃ BoundedKDyckPath k 0 where
  toFun := contourWalkTree
  invFun p := ⟨decodeForest k p⟩
  left_inv t := by
    cases t with
    | mk bs =>
      exact congrArg KNoncrossingTree.mk
        (decodeForest_contourWalkList (bs.flatMap contourWalkButterfly).length bs le_rfl)
  right_inv p := by
    ext1; exact contourWalkList_decodeForest p.toList.length p le_rfl

/-- Application of `contourWalkEquiv k` equals `contourWalkTree`. -/
@[simp] theorem contourWalkEquiv_apply {k : ℕ} [NeZero k] (t : KNoncrossingTree k) :
    contourWalkEquiv k t = contourWalkTree t := by
  simp [contourWalkEquiv]

/-- The number of down-steps in `contourWalkEquiv k t` equals `t.numEdges`. -/
theorem numDown_contourWalkEquiv {k : ℕ} [NeZero k] (t : KNoncrossingTree k) :
    (contourWalkEquiv k t).numDown = t.numEdges := by
  rw [contourWalkEquiv_apply, numDown_contourWalkTree]


end Papers.arxiv_2403_13937
