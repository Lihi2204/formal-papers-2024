module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Pareek, "Greedy BST on Permutation
   Initial Tree", arXiv:2407.03666, https://arxiv.org/abs/2407.03666. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03666.PermutationInitialTree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
# Preorder Sequences and Linear Bounds for Greedy on Permutation Initial Trees

This module formalizes Definition 2 (preorder sequences and `(2, 3, 1)`-avoidance), Corollary 3
(Chalermsook et al., FOCS 2015 Corollary 1.5, proved unconditionally under standard Lean axioms),
Theorem 4 (`thm:preorder`), Theorem 2 (`thm:informalpreorder`), Definition 6 (preorder initial
tree), and Corollary 4 (`cor:preorder`) of Akash Pareek, *"Greedy BST on Permutation Initial
Tree"* (`arXiv:2407.03666`).

## Main results

- `avoids_pattern231_iff`: explicit triple characterization of `(2, 3, 1)`-pattern avoidance.
- `isPreorderSeq_iff_avoids_231` (`main.tex:711–712`): a permutation `S` of `Fin n` is the
  preorder traversal of an ordered binary search tree iff `S` avoids `(2, 3, 1)`.
- `greedyCost_flatInit_le_of_isPreorderSeq` & `greedyCost_with_preprocessing_le_of_isPreorderSeq`
  (`cor:preorderparinya`, `main.tex:1054–1057`): unconditional linear upper bound (`≤ 4 * n` on
  the flat initial tree, and `≤ 5 * n` from an arbitrary initial tree with `n`-point flat
  preprocessing).
- `greedyCost_mirror_le_of_isPreorderSeq` & `exists_nonFlat_permInitialTree_preorder_linear`
  (`thm:preorder`, `thm:informalpreorder`, `main.tex:739–741, 1062–1064`): for every preorder
  sequence `S`, `Greedy_{ℳ(S)}(S) ≤ 4 * n`.
- `isPreorderInitialTree_iff` & `exists_preorderSeq_linear_cost_of_preorderInitialTree`
  (`cor:preorder`, `main.tex:1068–1076`): every preorder initial tree `I_pre` admits the preorder
  sequence `S = ℳ(I_pre)` with `Greedy_{I_pre}(S) ≤ 4 * n`.
-/

public section

namespace Papers.arxiv_2407_03666

open Cslib.DataStructure.SearchTree

section PatternCharacterizations

variable {α : Type*} [LinearOrder α]

/-- Explicit characterization of `(2, 3, 1)`-pattern avoidance (`main.tex:707, 712`). -/
public theorem avoids_pattern231_iff {m : ℕ} (s : Fin m → α) :
    AvoidsPattern s pattern231 ↔
      ∀ i j k : Fin m, i < j → j < k → ¬ (s k < s i ∧ s i < s j) := by
  rw [avoidsPattern_iff, containsPattern_iff]
  constructor
  · intro hav i j k hij hjk ⟨hki, hij'⟩
    apply hav
    have hstrict : StrictMono (![i, j, k] : Fin 3 → Fin m) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [lt_trans hij hjk]
    refine ⟨OrderEmbedding.ofStrictMono ![i, j, k] hstrict, fun a b => ?_⟩
    fin_cases a <;> fin_cases b <;>
      simp [OrderEmbedding.ofStrictMono, hki, hij', lt_trans hki hij',
        lt_asymm hki, lt_asymm hij', lt_asymm (lt_trans hki hij')]
  · intro h ⟨f, hf⟩
    have h01 : f 0 < f 1 := f.strictMono (by decide : (0 : Fin 3) < 1)
    have h12 : f 1 < f 2 := f.strictMono (by decide : (1 : Fin 3) < 2)
    have h20 : s (f 2) < s (f 0) := (hf 2 0).mpr (by decide)
    have h01' : s (f 0) < s (f 1) := (hf 0 1).mpr (by decide)
    exact h (f 0) (f 1) (f 2) h01 h12 ⟨h20, h01'⟩

/-- Explicit characterization of `(1, 2)`-pattern avoidance (`main.tex:707`). -/
public theorem avoids_pattern12_iff {m : ℕ} (s : Fin m → α) :
    AvoidsPattern s pattern12 ↔ ∀ i j : Fin m, i < j → ¬ (s i < s j) := by
  rw [avoidsPattern_iff, containsPattern_iff]
  constructor
  · intro hav i j hij hsij
    apply hav
    have hstrict : StrictMono (![i, j] : Fin 2 → Fin m) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    refine ⟨OrderEmbedding.ofStrictMono ![i, j] hstrict, fun a b => ?_⟩
    fin_cases a <;> fin_cases b <;>
      simp [OrderEmbedding.ofStrictMono, hsij, lt_asymm hsij]
  · intro h ⟨f, hf⟩
    have h01 : f 0 < f 1 := f.strictMono (by decide : (0 : Fin 2) < 1)
    have hs01 : s (f 0) < s (f 1) := (hf 0 1).mpr (by decide)
    exact h (f 0) (f 1) h01 hs01

/-- Example from `main.tex:707`: `(50, 40, 30, 20, 10)` avoids the pattern `(1, 2)`. -/
public theorem example_decreasing_avoids_12 :
    AvoidsPattern (![50, 40, 30, 20, 10] : Fin 5 → ℕ) pattern12 := by
  rw [avoids_pattern12_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

end PatternCharacterizations

section PreorderCharacterization

variable {α : Type*} [LinearOrder α]

/-- List-level `(2, 3, 1)`-avoidance predicate used for induction on binary search trees. -/
private def ListAvoids231 (L : List α) : Prop :=
  ∀ i j k (hi : i < L.length) (hj : j < L.length) (hk : k < L.length),
    i < j → j < k → ¬ (L[k] < L[i] ∧ L[i] < L[j])

/-- Membership in `preorderList t` equals membership in `elements t`. -/
public theorem mem_preorderList_iff (t : BinaryTree α) (x : α) :
    x ∈ preorderList t ↔ x ∈ elements t := by
  induction t with
  | nil => simp [elements]
  | node a l r ihl ihr =>
    simp [mem_elements_node, ihl, ihr]

/-- An ordered BST has a duplicate-free preorder traversal. -/
public theorem nodup_preorderList_of_ordered {t : BinaryTree α} (ht : Ordered t) :
    (preorderList t).Nodup := by
  induction t with
  | nil => simp
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    simp only [preorderList_node, List.nodup_cons, List.nodup_append]
    refine ⟨?_, ihl hl, ihr hr, ?_⟩
    · intro hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact lt_irrefl a (hla a ((mem_preorderList_iff l a).mp h1))
      · exact lt_irrefl a (har a ((mem_preorderList_iff r a).mp h2))
    · intro x hx y hy hxy
      subst hxy
      exact lt_asymm (hla x ((mem_preorderList_iff l x).mp hx))
        (har x ((mem_preorderList_iff r x).mp hy))

/-- The preorder traversal of any ordered BST avoids `(2, 3, 1)`. -/
private theorem listAvoids231_preorderList {t : BinaryTree α} (ht : Ordered t) :
    ListAvoids231 (preorderList t) := by
  induction t with
  | nil =>
    intro i _ _ hi
    simp at hi
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    intro i j k hi hj hk hij hjk ⟨hki, hij'⟩
    simp only [preorderList_node, List.length_cons, List.length_append] at hi hj hk
    have hget : ∀ (u : ℕ) (hu : u < (preorderList (.node a l r)).length),
        (preorderList (.node a l r))[u] =
          if hu0 : u = 0 then a
          else if hul : u - 1 < (preorderList l).length then (preorderList l)[u - 1]
          else (preorderList r)[u - 1 - (preorderList l).length]'(by
            simp only [preorderList_node, List.length_cons, List.length_append] at hu; omega) := by
      intro u hu
      cases u with
      | zero => simp
      | succ u' =>
        simp only [preorderList_node, List.getElem_cons_succ, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceDIte, Nat.add_sub_cancel]
        rw [List.getElem_append]
    rw [hget i _] at hki hij'
    rw [hget j _] at hij'
    rw [hget k _] at hki
    by_cases hi0 : i = 0
    · have hj0 : j ≠ 0 := by omega
      have hk0 : k ≠ 0 := by omega
      simp only [hi0, hj0, hk0, ↓reduceDIte] at hki hij'
      by_cases hjl : j - 1 < (preorderList l).length
      · simp only [hjl, ↓reduceDIte] at hij'
        have hjmem : (preorderList l)[j - 1] ∈ elements l :=
          (mem_preorderList_iff l _).mp (List.getElem_mem hjl)
        exact lt_asymm hij' (hla _ hjmem)
      · have hkl : ¬ (k - 1 < (preorderList l).length) := by omega
        simp only [hkl, ↓reduceDIte] at hki
        have hkmem : (preorderList r)[k - 1 - (preorderList l).length]'(by omega) ∈ elements r :=
          (mem_preorderList_iff r _).mp (List.getElem_mem _)
        exact lt_asymm hki (har _ hkmem)
    · have hj0 : j ≠ 0 := by omega
      have hk0 : k ≠ 0 := by omega
      simp only [hi0, hj0, hk0, ↓reduceDIte] at hki hij'
      by_cases hil : i - 1 < (preorderList l).length
      · simp only [hil, ↓reduceDIte] at hki hij'
        have himem : (preorderList l)[i - 1] ∈ elements l :=
          (mem_preorderList_iff l _).mp (List.getElem_mem hil)
        by_cases hjl : j - 1 < (preorderList l).length
        · simp only [hjl, ↓reduceDIte] at hij'
          by_cases hkl : k - 1 < (preorderList l).length
          · simp only [hkl, ↓reduceDIte] at hki
            exact ihl hl (i - 1) (j - 1) (k - 1) hil hjl hkl (by omega) (by omega) ⟨hki, hij'⟩
          · simp only [hkl, ↓reduceDIte] at hki
            have hkmem :
                (preorderList r)[k - 1 - (preorderList l).length]'(by omega) ∈ elements r :=
              (mem_preorderList_iff r _).mp (List.getElem_mem _)
            exact lt_asymm hki (lt_trans (hla _ himem) (har _ hkmem))
        · have hkl : ¬ (k - 1 < (preorderList l).length) := by omega
          simp only [hkl, ↓reduceDIte] at hki
          have hkmem : (preorderList r)[k - 1 - (preorderList l).length]'(by omega) ∈ elements r :=
            (mem_preorderList_iff r _).mp (List.getElem_mem _)
          exact lt_asymm hki (lt_trans (hla _ himem) (har _ hkmem))
      · have hjl : ¬ (j - 1 < (preorderList l).length) := by omega
        have hkl : ¬ (k - 1 < (preorderList l).length) := by omega
        simp only [hil, hjl, hkl, ↓reduceDIte] at hki hij'
        exact ihr hr (i - 1 - (preorderList l).length) (j - 1 - (preorderList l).length)
          (k - 1 - (preorderList l).length) (by omega) (by omega) (by omega)
          (by omega) (by omega) ⟨hki, hij'⟩

/-- Any contiguous sublist of a `(2, 3, 1)`-avoiding list avoids `(2, 3, 1)`. -/
private theorem listAvoids231_of_append_left {L₁ L₂ : List α} (h : ListAvoids231 (L₁ ++ L₂)) :
    ListAvoids231 L₁ := by
  intro i j k hi hj hk hij hjk hpat
  have hi' : i < (L₁ ++ L₂).length := by simp; omega
  have hj' : j < (L₁ ++ L₂).length := by simp; omega
  have hk' : k < (L₁ ++ L₂).length := by simp; omega
  apply h i j k hi' hj' hk' hij hjk
  simpa [List.getElem_append_left hi, List.getElem_append_left hj, List.getElem_append_left hk]
    using hpat

private theorem listAvoids231_of_append_right {L₁ L₂ : List α} (h : ListAvoids231 (L₁ ++ L₂)) :
    ListAvoids231 L₂ := by
  intro i j k hi hj hk hij hjk hpat
  have hi' : L₁.length + i < (L₁ ++ L₂).length := by simp; omega
  have hj' : L₁.length + j < (L₁ ++ L₂).length := by simp; omega
  have hk' : L₁.length + k < (L₁ ++ L₂).length := by simp; omega
  apply h (L₁.length + i) (L₁.length + j) (L₁.length + k) hi' hj' hk' (by omega) (by omega)
  simpa [List.getElem_append_right (Nat.le_add_right _ _)] using hpat

omit [LinearOrder α] in
/-- Every element of `L.takeWhile p` satisfies `p`. -/
private theorem mem_takeWhile_pred {p : α → Bool} {L : List α} {x : α}
    (hx : x ∈ L.takeWhile p) : p x = true := by
  induction L with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.takeWhile_cons] at hx
    split at hx
    · rename_i hpa
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact hpa
      · exact ih hxt
    · simp at hx

/-- Every duplicate-free `(2, 3, 1)`-avoiding list is the preorder traversal of an ordered BST. -/
private theorem exists_ordered_tree_of_nodup_avoids231 (n : ℕ) :
    ∀ (L : List α), L.length ≤ n → L.Nodup → ListAvoids231 L →
      ∃ t : BinaryTree α, Ordered t ∧ preorderList t = L := by
  induction n with
  | zero =>
    intro L hlen _ _
    cases L with
    | nil => exact ⟨.nil, trivial, rfl⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro L hlen hnodup hav
    cases L with
    | nil => exact ⟨.nil, trivial, rfl⟩
    | cons r rest =>
      let Llt := rest.takeWhile (fun x => decide (x < r))
      let Lgt := rest.dropWhile (fun x => decide (x < r))
      have hsplit : Llt ++ Lgt = rest := List.takeWhile_append_dropWhile
      have hlen_lt : Llt.length ≤ n := by
        have hsum : Llt.length + Lgt.length = rest.length := by
          rw [← List.length_append, hsplit]
        simp only [List.length_cons] at hlen
        omega
      have hlen_gt : Lgt.length ≤ n := by
        have hsum : Llt.length + Lgt.length = rest.length := by
          rw [← List.length_append, hsplit]
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨hr_notmem, hrest_nodup⟩ := List.nodup_cons.mp hnodup
      rw [← hsplit] at hrest_nodup
      have hlt_nodup : Llt.Nodup := (List.nodup_append.mp hrest_nodup).1
      have hgt_nodup : Lgt.Nodup := (List.nodup_append.mp hrest_nodup).2.1
      have hav_rest : ListAvoids231 (Llt ++ Lgt) := by
        rw [hsplit]
        exact listAvoids231_of_append_right (L₁ := [r]) (by simpa using hav)
      obtain ⟨tL, htL_ord, htL_pre⟩ :=
        ih Llt hlen_lt hlt_nodup (listAvoids231_of_append_left hav_rest)
      obtain ⟨tR, htR_ord, htR_pre⟩ :=
        ih Lgt hlen_gt hgt_nodup (listAvoids231_of_append_right hav_rest)
      refine ⟨.node r tL tR, ?_, by simp [htL_pre, htR_pre, hsplit]⟩
      refine ⟨htL_ord, htR_ord, ?_, ?_⟩
      · intro x hx
        have hxL : x ∈ Llt := by rw [← htL_pre]; exact (mem_preorderList_iff tL x).mpr hx
        exact of_decide_eq_true (mem_takeWhile_pred (p := fun y => decide (y < r)) hxL)
      · intro y hy
        have hyR : y ∈ Lgt := by rw [← htR_pre]; exact (mem_preorderList_iff tR y).mpr hy
        cases hLgt : Lgt with
        | nil => simp [hLgt] at hyR
        | cons a tail =>
          have ha_not_lt : ¬ (a < r) := by
            have hne : Lgt ≠ [] := by rw [hLgt]; simp
            have hhead := List.head_dropWhile_not (p := fun x => decide (x < r)) (l := rest) hne
            have ha_eq : Lgt.head hne = a := by simp [hLgt]
            rw [ha_eq] at hhead
            exact of_decide_eq_false hhead
          have ha_ne : a ≠ r := by
            intro heq
            apply hr_notmem
            rw [← hsplit, hLgt]
            exact List.mem_append_right _ (by simp [heq])
          have hra : r < a := lt_of_le_of_ne (le_of_not_gt ha_not_lt) ha_ne.symm
          rw [hLgt] at hyR
          rcases List.mem_cons.mp hyR with rfl | hy_tail
          · exact hra
          · have hy_ne : y ≠ r := by
              intro heq
              apply hr_notmem
              rw [← hsplit, hLgt]
              exact List.mem_append_right _ (List.mem_cons_of_mem _ (heq ▸ hy_tail))
            by_contra hnot
            have hyr : y < r := lt_of_le_of_ne (le_of_not_gt hnot) hy_ne
            obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hy_tail
            have hcons_eq : r :: rest = r :: (Llt ++ a :: tail) := by rw [← hsplit, hLgt]
            have hav' : ListAvoids231 (r :: (Llt ++ a :: tail)) := hcons_eq ▸ hav
            let j := Llt.length + 1
            let k := Llt.length + 2 + idx
            have hi' : 0 < (r :: (Llt ++ a :: tail)).length := by simp
            have hj' : j < (r :: (Llt ++ a :: tail)).length := by simp [j]
            have hk' : k < (r :: (Llt ++ a :: tail)).length := by simp [k]; omega
            apply hav' 0 j k hi' hj' hk' (by omega) (by omega)
            have h0 : (r :: (Llt ++ a :: tail))[0]'hi' = r := rfl
            have hj_get : (r :: (Llt ++ a :: tail))[j]'hj' = a := by
              simp [j]
            have hk_get : (r :: (Llt ++ a :: tail))[k]'hk' = y := by
              have h1 : k = (Llt.length + 1 + idx) + 1 := by omega
              simp only [h1, List.getElem_cons_succ]
              rw [List.getElem_append_right (by omega)]
              have h2 : Llt.length + 1 + idx - Llt.length = idx + 1 := by omega
              simp only [h2, List.getElem_cons_succ]
              exact hidx_eq
            rw [h0, hj_get, hk_get]
            exact ⟨hyr, hra⟩

/-- **Equivalence Theorem for Definition 2 (`main.tex:711–712`)**: a permutation `S : Equiv.Perm
(Fin n)` is the preorder traversal of an ordered binary search tree on `Fin n` if and only if
`S` avoids the pattern `(2, 3, 1)`. -/
public theorem isPreorderSeq_iff_avoids_231 {n : ℕ} (S : Equiv.Perm (Fin n)) :
    IsPreorderSeq S ↔ AvoidsPattern (fun i => S i) pattern231 := by
  have hlist_iff : ListAvoids231 (List.ofFn S) ↔ AvoidsPattern (fun i => S i) pattern231 := by
    rw [avoids_pattern231_iff]
    constructor
    · intro h i j k hij hjk hpat
      apply h i.val j.val k.val (by simp) (by simp) (by simp) hij hjk
      simpa using hpat
    · intro h i j k hi hj hk hij hjk hpat
      simp only [List.length_ofFn] at hi hj hk
      apply h ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ hij hjk
      simpa using hpat
  rw [← hlist_iff, isPreorderSeq_iff]
  constructor
  · rintro ⟨t, ht_ord, _, ht_pre⟩
    rw [← ht_pre]
    exact listAvoids231_preorderList ht_ord
  · intro hav
    have hnodup : (List.ofFn S).Nodup := List.nodup_ofFn.mpr S.injective
    obtain ⟨t, ht_ord, ht_pre⟩ := exists_ordered_tree_of_nodup_avoids231 n (List.ofFn S)
      (by simp) hnodup hav
    refine ⟨t, ht_ord, ?_, ht_pre⟩
    ext x
    simp only [Finset.mem_univ, iff_true, ← mem_preorderList_iff, ht_pre, List.mem_ofFn]
    exact ⟨S.symm x, S.apply_symm_apply x⟩

end PreorderCharacterization

section LinearBoundPreorder

variable {α : Type*} [LinearOrder α]

/-- Every point in `greedyStateAux emptyInit S k hk` lies in `1 ≤ time ≤ k` and its key was
searched at some step `j` with `j + 1 ≤ time`. -/
private theorem exists_search_le_of_mem_greedyStateAux_empty {m : ℕ} (S : Fin m → α) {k : ℕ}
    (hk : k ≤ m) {p : GridPoint α} (hp : p ∈ greedyStateAux emptyInit S k hk) :
    1 ≤ p.time ∧ p.time ≤ (k : ℤ) ∧ ∃ j : Fin m, (j.val : ℤ) + 1 ≤ p.time ∧ S j = p.key := by
  induction k generalizing p with
  | zero => simp at hp
  | succ k ih =>
    rcases mem_greedyStateAux_succ_iff.mp hp with rfl | hprev | ⟨hpt, hkey⟩
    · refine ⟨by dsimp only; omega, by dsimp only; omega, ⟨k, hk⟩, ?_, rfl⟩
      dsimp only; omega
    · obtain ⟨h1, h2, j, hj1, hj2⟩ := ih (Nat.le_of_succ_le hk) hprev
      exact ⟨h1, by omega, j, hj1, hj2⟩
    · obtain ⟨_, z, hz, hzkey, hzt, _⟩ := mem_greedyTouchedAt.mp hkey
      obtain ⟨h1, _, j, hj1, hj2⟩ := ih (Nat.le_of_succ_le hk) hz
      exact ⟨by omega, by omega, j, by omega, hzkey ▸ hj2⟩

/-- **Right-touch bound**: on any `(2, 3, 1)`-avoiding sequence `S` starting from `emptyInit`,
`Greedy` touches at most one key strictly greater than `S i` at each step `i`. -/
private theorem right_touched_subsingleton_of_avoids_231 {m : ℕ} (S : Fin m → α)
    (hav : AvoidsPattern S pattern231) (i : Fin m) :
    ((greedyTouchedAt emptyInit S i).filter (S i < ·)).card ≤ 1 := by
  rw [avoids_pattern231_iff] at hav
  rw [Finset.card_le_one]
  intro x₁ hx₁ x₂ hx₂
  by_contra hne
  wlog h12 : x₁ < x₂ generalizing x₁ x₂
  · exact this x₂ hx₂ x₁ hx₁ (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt h12) (Ne.symm hne))
  obtain ⟨hx₁T, hsx₁⟩ := Finset.mem_filter.mp hx₁
  obtain ⟨hx₂T, _⟩ := Finset.mem_filter.mp hx₂
  let G := greedyStateAux emptyInit S i.val (Nat.le_of_lt i.isLt)
  obtain ⟨_, z₁, hz₁G, hz₁k, hz₁t, _⟩ := mem_greedyTouchedAt.mp hx₁T
  obtain ⟨_, z₂, hz₂G, hz₂k, hz₂t, hz₂unsat⟩ := mem_greedyTouchedAt.mp hx₂T
  have hz₁_le : 1 ≤ z₁.time ∧ z₁.time ≤ (i.val : ℤ) := by
    have h := exists_search_le_of_mem_greedyStateAux_empty S (Nat.le_of_lt i.isLt) hz₁G
    exact ⟨h.1, h.2.1⟩
  have hlt_time : z₁.time < z₂.time := by
    by_contra hnot
    push Not at hnot
    apply hz₂unsat
    refine Or.inr (Or.inr ⟨z₁, hz₁G, ?_, ?_, ?_⟩)
    · intro heq; have := congrArg GridPoint.time heq; dsimp only at this; omega
    · intro heq; exact h12.ne (hz₁k.symm.trans ((congrArg GridPoint.key heq).trans hz₂k))
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hz₁k, hz₂k, min_eq_left (lt_trans hsx₁ h12).le]; exact hsx₁.le
      · rw [hz₁k, hz₂k, max_eq_right (lt_trans hsx₁ h12).le]; exact h12.le
      · dsimp only; rw [min_eq_right hz₂t.le]; exact hnot
      · dsimp only; rw [max_eq_left hz₂t.le]; exact hz₁t.le
  -- Consider the earliest time `u` strictly after `z₁.time` at which some point with key `> x₁`
  -- appears in `G`.
  let U : Finset ℤ := (G.filter fun p => z₁.time < p.time ∧ x₁ < p.key).image GridPoint.time
  have hU_ne : U.Nonempty :=
    ⟨z₂.time, Finset.mem_image.mpr ⟨z₂, Finset.mem_filter.mpr ⟨hz₂G, hlt_time, hz₂k ▸ h12⟩, rfl⟩⟩
  let u : ℤ := U.min' hU_ne
  have hu_mem : u ∈ U := Finset.min'_mem U hU_ne
  rcases Finset.mem_image.mp hu_mem with ⟨w, hw_filt, hwu⟩
  obtain ⟨hwG, hzw_t, hwx₁⟩ := Finset.mem_filter.mp hw_filt
  have hw_info := exists_search_le_of_mem_greedyStateAux_empty S (Nat.le_of_lt i.isLt) hwG
  have hu_pos : 1 ≤ u := by omega
  have hu_le : u ≤ (i.val : ℤ) := by omega
  let uIdx : Fin m := ⟨(u - 1).toNat, by omega⟩
  have huIdx_val : (uIdx.val : ℤ) + 1 = u := by
    dsimp only [uIdx]; omega
  have huIdx_lt : uIdx < i := by
    change uIdx.val < i.val
    omega
  -- Check whether the searched key `S uIdx` is `> x₁` or `≤ x₁`.
  by_cases hSu : x₁ < S uIdx
  · -- Case (a): `S uIdx > x₁` yields a `(2, 3, 1)` pattern with `S t₁ = x₁`, `S uIdx`, `S i`.
    obtain ⟨_, _, t₁, ht₁_le, ht₁_eq⟩ :=
      exists_search_le_of_mem_greedyStateAux_empty S (Nat.le_of_lt i.isLt) hz₁G
    have ht₁_lt_u : t₁ < uIdx := by
      change t₁.val < uIdx.val
      omega
    exact hav t₁ uIdx i ht₁_lt_u huIdx_lt ⟨by rw [ht₁_eq, hz₁k]; exact hsx₁,
      by rw [ht₁_eq, hz₁k]; exact hSu⟩
  · -- Case (b): `S uIdx ≤ x₁`, so `w` was touched at step `uIdx`, and `z₁` satisfies its
    -- rectangle, contradicting the minimality of `u`.
    push Not at hSu
    have hw_in_u : w ∈ greedyStateAux emptyInit S (uIdx.val + 1) uIdx.isLt :=
      mem_greedyStateAux_of_time_le (by omega) (Nat.le_of_lt i.isLt) hwG (by omega)
    have hw_not_prev : w ∉ greedyStateAux emptyInit S uIdx.val (Nat.le_of_lt uIdx.isLt) := by
      intro hprev
      have hle := time_le_of_mem_greedyStateAux (fun p hp => absurd hp (notMem_emptyInit p)) S
        (Nat.le_of_lt uIdx.isLt) hprev
      omega
    have hw_ne_search : w ≠ ⟨S uIdx, (uIdx.val : ℤ) + 1⟩ := by
      intro heq
      have hwk : w.key = S uIdx := congrArg GridPoint.key heq
      rw [hwk] at hwx₁
      exact not_lt_of_ge hSu hwx₁
    have hw_touched : w.key ∈ greedyTouchedAt emptyInit S uIdx := by
      rcases mem_greedyStateAux_succ_iff.mp hw_in_u with heq | hprev | ⟨_, hk⟩
      · exact absurd heq hw_ne_search
      · exact absurd hprev hw_not_prev
      · exact hk
    obtain ⟨_, y, hyG_prev, hyk, hyt, hy_unsat⟩ := mem_greedyTouchedAt.mp hw_touched
    have hyG : y ∈ G := greedyStateAux_subset (by omega) (Nat.le_of_lt i.isLt) hyG_prev
    have hy_le_z₁ : y.time ≤ z₁.time := by
      by_contra hgt
      push Not at hgt
      have hy_mem_U : y.time ∈ U :=
        Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyG, hgt, hyk ▸ hwx₁⟩, rfl⟩
      have hmin := Finset.min'_le U y.time hy_mem_U
      omega
    have hz₁_prev : z₁ ∈ greedyStateAux emptyInit S uIdx.val (Nat.le_of_lt uIdx.isLt) :=
      mem_greedyStateAux_of_time_le (by omega) (Nat.le_of_lt i.isLt) hz₁G (by omega)
    apply hy_unsat
    refine Or.inr (Or.inr ⟨z₁, hz₁_prev, ?_, ?_, ?_⟩)
    · intro heq; have := congrArg GridPoint.time heq; dsimp only at this; omega
    · intro heq
      have hkey := (congrArg GridPoint.key heq).trans hyk
      rw [hz₁k] at hkey
      exact hwx₁.ne hkey
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hz₁k, hyk, min_eq_left (hSu.trans hwx₁.le)]; exact hSu
      · rw [hz₁k, hyk, max_eq_right (hSu.trans hwx₁.le)]; exact hwx₁.le
      · dsimp only; rw [min_eq_right hyt.le]; exact hy_le_z₁
      · dsimp only; rw [max_eq_left hyt.le]; omega

/-- **Permanent-death lemma for non-closest left touches**: on an injective `(2, 3, 1)`-avoiding
sequence `S` starting from `emptyInit`, if `x₁ < S i` is touched at step `i`, then for every
future step `j > i`, `x₁ < S j` and no key `w < x₁` is ever present or touched at step `j`. -/
private theorem no_future_point_lt_of_left_touched {m : ℕ} (S : Fin m → α)
    (hinj : Function.Injective S) (hav : AvoidsPattern S pattern231)
    {i : Fin m} {x₁ : α} (hx₁T : x₁ ∈ greedyTouchedAt emptyInit S i) (hx₁_lt : x₁ < S i) :
    (∀ j : Fin m, i < j → x₁ < S j) ∧
    (∀ (k : ℕ) (hk : k ≤ m) (p : GridPoint α),
      p ∈ greedyStateAux emptyInit S k hk → (i.val : ℤ) + 1 < p.time → p.key < x₁ → False) := by
  rw [avoids_pattern231_iff] at hav
  have hfuture_search : ∀ j : Fin m, i < j → x₁ < S j := by
    intro j hij
    obtain ⟨_, z₁, hz₁G, hz₁k, _, _⟩ := mem_greedyTouchedAt.mp hx₁T
    obtain ⟨_, hz₁_le, t₁, ht₁_le, ht₁_eq⟩ :=
      exists_search_le_of_mem_greedyStateAux_empty S (Nat.le_of_lt i.isLt) hz₁G
    have ht₁_lt_i : t₁ < i := by change t₁.val < i.val; omega
    have hnot_lt : ¬ (S j < x₁) := fun hlt =>
      hav t₁ i j ht₁_lt_i hij ⟨by rw [ht₁_eq, hz₁k]; exact hlt, by rw [ht₁_eq, hz₁k]; exact hx₁_lt⟩
    have hne : S j ≠ x₁ := by
      intro heq
      have htj : t₁ = j := hinj (ht₁_eq.trans (hz₁k.trans heq.symm))
      exact (lt_trans ht₁_lt_i hij).ne htj
    exact lt_of_le_of_ne (le_of_not_gt hnot_lt) hne.symm
  refine ⟨hfuture_search, ?_⟩
  intro k
  induction k with
  | zero =>
    intro _ p hp
    simp at hp
  | succ k ih =>
    intro hk p hp hpt hpk
    rcases mem_greedyStateAux_succ_iff.mp hp with rfl | hprev | ⟨hpt_eq, hpT⟩
    · have hik : i < ⟨k, hk⟩ := by change i.val < k; dsimp only at hpt; omega
      have hgt := hfuture_search ⟨k, hk⟩ hik
      exact lt_asymm hgt hpk
    · exact ih (Nat.le_of_succ_le hk) p hprev hpt hpk
    · have hik : i < ⟨k, hk⟩ := by change i.val < k; omega
      have hgt := hfuture_search ⟨k, hk⟩ hik
      obtain ⟨_, y, hy_prev, hyk, hyt, hy_unsat⟩ := mem_greedyTouchedAt.mp hpT
      have hy_le : y.time ≤ (i.val : ℤ) + 1 := by
        by_contra hgt_t
        push Not at hgt_t
        exact ih (Nat.le_of_succ_le hk) y hy_prev hgt_t (hyk ▸ hpk)
      have hx₁_in_step : (⟨x₁, (i.val : ℤ) + 1⟩ : GridPoint α) ∈
          greedyStateAux emptyInit S (i.val + 1) i.isLt :=
        mem_greedyStateAux_succ_iff.mpr (Or.inr (Or.inr ⟨rfl, hx₁T⟩))
      have hx₁_in_prev : (⟨x₁, (i.val : ℤ) + 1⟩ : GridPoint α) ∈
          greedyStateAux emptyInit S k (Nat.le_of_succ_le hk) :=
        greedyStateAux_subset (by exact hik) (Nat.le_of_succ_le hk) hx₁_in_step
      apply hy_unsat
      refine Or.inr (Or.inr ⟨⟨x₁, (i.val : ℤ) + 1⟩, hx₁_in_prev, ?_, ?_, ?_⟩)
      · intro heq; have := congrArg GridPoint.time heq; dsimp only at this; omega
      · intro heq
        have hk_eq := congrArg GridPoint.key heq
        dsimp only at hk_eq
        rw [hyk] at hk_eq
        exact hpk.ne hk_eq.symm
      · refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp only; rw [hyk, min_eq_right (lt_trans hpk hgt).le]; exact hpk.le
        · dsimp only; rw [hyk, max_eq_left (lt_trans hpk hgt).le]; exact hgt.le
        · dsimp only; rw [min_eq_right hyt.le]; exact hy_le
        · dsimp only; rw [max_eq_left hyt.le]; omega

/-- Corollary of permanent death: if `x₁ < S i` is touched at step `i`, no key `w < x₁` is
touched at any strictly later step `j > i`. -/
private theorem not_mem_touched_of_lt_left_touched {m : ℕ} (S : Fin m → α)
    (hinj : Function.Injective S) (hav : AvoidsPattern S pattern231)
    {i j : Fin m} (hij : i < j) {x₁ w : α}
    (hx₁T : x₁ ∈ greedyTouchedAt emptyInit S i) (hx₁_lt : x₁ < S i) (hw : w < x₁) :
    w ∉ greedyTouchedAt emptyInit S j := by
  intro hwT
  have h := (no_future_point_lt_of_left_touched S hinj hav hx₁T hx₁_lt).2 (j.val + 1) j.isLt
    ⟨w, (j.val : ℤ) + 1⟩
  apply h
  · exact mem_greedyStateAux_succ_iff.mpr (Or.inr (Or.inr ⟨rfl, hwT⟩))
  · dsimp only
    have : i.val < j.val := hij
    omega
  · exact hw

/-- General linear upper bound for `Greedy` starting from `emptyInit` on any injective
`(2, 3, 1)`-avoiding sequence `S : Fin m → Fin n`: `greedyCost emptyInit S ≤ 3 * m + n`. -/
public theorem greedyCost_emptyInit_le_of_avoids_231 {m n : ℕ} (S : Fin m → Fin n)
    (hinj : Function.Injective S) (hav : AvoidsPattern S pattern231) :
    greedyCost emptyInit S ≤ 3 * m + n := by
  let L : Fin m → Finset (Fin n) := fun i => (greedyTouchedAt emptyInit S i).filter (· < S i)
  let R : Fin m → Finset (Fin n) := fun i => (greedyTouchedAt emptyInit S i).filter (S i < ·)
  let Ldrop : Fin m → Finset (Fin n) := fun i =>
    if h : (L i).Nonempty then (L i).erase ((L i).max' h) else ∅
  have hcard_step : ∀ i : Fin m, (greedyTouchedAt emptyInit S i).card ≤ 2 + (Ldrop i).card := by
    intro i
    have hpart : greedyTouchedAt emptyInit S i = L i ∪ R i := by
      ext x
      simp only [L, R, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        have hne : x ≠ S i := fun h => self_notMem_greedyTouchedAt _ _ _ (h ▸ hx)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hx, hlt⟩
        · exact Or.inr ⟨hx, hgt⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hdisj : Disjoint (L i) (R i) := by
      rw [Finset.disjoint_left]
      intro x hxL hxR
      exact lt_asymm (Finset.mem_filter.mp hxL).2 (Finset.mem_filter.mp hxR).2
    have hR : (R i).card ≤ 1 := right_touched_subsingleton_of_avoids_231 S hav i
    have hL : (L i).card ≤ 1 + (Ldrop i).card := by
      by_cases hne : (L i).Nonempty
      · simp only [Ldrop, hne, ↓reduceDIte]
        have hmem := Finset.max'_mem (L i) hne
        have := Finset.card_erase_add_one hmem
        omega
      · simp only [Ldrop, hne, ↓reduceDIte, Finset.card_empty]
        rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp
    rw [hpart, Finset.card_union_of_disjoint hdisj]
    omega
  -- The non-closest left-touch sets `Ldrop i` are pairwise disjoint subsets of `Fin n`.
  have hdisj_drop : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) Ldrop := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hwi hwj
    have hstep : ∀ a b : Fin m, a < b → w ∈ Ldrop a → w ∈ Ldrop b → False := by
      intro a b hlt hwa hwb
      by_cases hne_a : (L a).Nonempty
      · simp only [Ldrop, hne_a, ↓reduceDIte, Finset.mem_erase] at hwa
        obtain ⟨hw_ne_max, hw_in_La⟩ := hwa
        let x₁ := (L a).max' hne_a
        have hx₁_in_La : x₁ ∈ L a := Finset.max'_mem (L a) hne_a
        have hw_le_x₁ : w ≤ x₁ := Finset.le_max' (L a) w hw_in_La
        have hw_lt_x₁ : w < x₁ := lt_of_le_of_ne hw_le_x₁ hw_ne_max
        have hx₁T : x₁ ∈ greedyTouchedAt emptyInit S a := (Finset.mem_filter.mp hx₁_in_La).1
        have hx₁_lt : x₁ < S a := (Finset.mem_filter.mp hx₁_in_La).2
        have hwT_b : w ∈ greedyTouchedAt emptyInit S b := by
          by_cases hne_b : (L b).Nonempty
          · simp only [Ldrop, hne_b, ↓reduceDIte, Finset.mem_erase] at hwb
            exact (Finset.mem_filter.mp hwb.2).1
          · simp only [Ldrop, hne_b, ↓reduceDIte, Finset.notMem_empty] at hwb
        exact not_mem_touched_of_lt_left_touched S hinj hav hlt hx₁T hx₁_lt hw_lt_x₁ hwT_b
      · simp only [Ldrop, hne_a, ↓reduceDIte, Finset.notMem_empty] at hwa
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hstep i j hlt hwi hwj
    · exact hstep j i hgt hwj hwi
  have hsum_drop : ∑ i : Fin m, (Ldrop i).card ≤ n := by
    rw [← Finset.card_biUnion hdisj_drop]
    calc
      (Finset.univ.biUnion Ldrop).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_univ _
      _ = n := by simp
  have hsum_all : ∑ i : Fin m, (greedyTouchedAt emptyInit S i).card ≤ 2 * m + n := by
    calc
      ∑ i : Fin m, (greedyTouchedAt emptyInit S i).card
          ≤ ∑ i : Fin m, (2 + (Ldrop i).card) := Finset.sum_le_sum fun i _ => hcard_step i
      _ = ∑ _ : Fin m, 2 + ∑ i : Fin m, (Ldrop i).card := Finset.sum_add_distrib
      _ = 2 * m + ∑ i : Fin m, (Ldrop i).card := by simp [mul_comm]
      _ ≤ 2 * m + n := Nat.add_le_add_left hsum_drop (2 * m)
  rw [greedyCost_eq_add_sum]
  omega

/-- **Corollary 3 (`cor:preorderparinya`, `main.tex:1054–1057`, flat initial tree form —
Corollary 1.5 of Chalermsook et al., FOCS 2015)**: proved unconditionally under standard Lean
axioms, the cost of `Greedy` on any preorder sequence `S` of length `n` starting from the flat
initial tree `I_f` is at most `4 * n`. -/
public theorem greedyCost_flatInit_le_of_isPreorderSeq {n : ℕ} (S : Equiv.Perm (Fin n))
    (hpre : IsPreorderSeq S) :
    greedyCost (flatInit Finset.univ) (fun i => S i) ≤ 4 * n := by
  have hav : AvoidsPattern (fun i => S i) pattern231 := (isPreorderSeq_iff_avoids_231 S).mp hpre
  rw [greedyCost_flatInit_eq_emptyInit Finset.univ (fun i => S i) (fun _ => Finset.mem_univ _)]
  have h := greedyCost_emptyInit_le_of_avoids_231 (fun i => S i) S.injective hav
  omega

/-- Preprocessing an arbitrary initial tree `I₀` (with points at `time < 0`) into a flat barrier
by inserting all `n` keys at `time = 0` (`main.tex:1052`, Section 2 of Chalermsook et al. 2015). -/
public def preprocessFlat {n : ℕ} (I₀ : Finset (GridPoint (Fin n))) : Finset (GridPoint (Fin n)) :=
  I₀ ∪ Finset.univ.image fun x : Fin n => ⟨x, 0⟩

/-- Adding the flat preprocessing row at `time = 0` preserves arboral satisfaction of `I₀`. -/
public theorem isArborallySatisfied_preprocessFlat {n : ℕ} {I₀ : Finset (GridPoint (Fin n))}
    (hI₀ : ∀ p ∈ I₀, p.time < 0) (hsat : IsArborallySatisfied I₀) :
    IsArborallySatisfied (preprocessFlat I₀) := by
  let row0 : Finset (GridPoint (Fin n)) := Finset.univ.image fun x : Fin n => ⟨x, 0⟩
  have hrow0 : ∀ p q : GridPoint (Fin n), p ∈ row0 → q ∈ I₀ →
      RectSatisfied (preprocessFlat I₀) p q := by
    intro p q hp hq
    rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
    by_cases hkq : x = q.key
    · exact Or.inl hkq
    · refine Or.inr (Or.inr ⟨⟨q.key, 0⟩, Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨q.key, Finset.mem_univ _, rfl⟩), ?_, ?_, ?_⟩)
      · intro heq; exact hkq (congrArg GridPoint.key heq).symm
      · intro heq; have h := congrArg GridPoint.time heq; dsimp only at h; have := hI₀ q hq; omega
      · refine ⟨min_le_right _ _, le_max_right _ _, ?_, ?_⟩
        · dsimp only; have := hI₀ q hq; omega
        · dsimp only; have := hI₀ q hq; omega
  rw [isArborallySatisfied_iff]
  intro p hp q hq
  rcases Finset.mem_union.mp hp with hp0 | hpr <;> rcases Finset.mem_union.mp hq with hq0 | hqr
  · exact ((isArborallySatisfied_iff I₀).mp hsat p hp0 q hq0).mono Finset.subset_union_left
  · exact (rectSatisfied_comm _ p q).mpr (hrow0 q p hqr hp0)
  · exact hrow0 p q hpr hq0
  · rcases Finset.mem_image.mp hpr with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hqr with ⟨y, _, rfl⟩
    exact Or.inr (Or.inl rfl)

/-- After flat preprocessing at `time = 0`, `Greedy` executes identically to starting from
`emptyInit` (`main.tex:1052`). -/
private theorem greedyStateAux_preprocessFlat_eq {n m : ℕ} (I₀ : Finset (GridPoint (Fin n)))
    (hI₀ : ∀ p ∈ I₀, p.time < 0) (S : Fin m → Fin n) (k : ℕ) (hk : k ≤ m) :
    greedyStateAux (preprocessFlat I₀) S k hk =
      preprocessFlat I₀ ∪ greedyStateAux emptyInit S k hk := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk)
    have hpre_le : ∀ p ∈ preprocessFlat I₀, p.time ≤ 0 := by
      intro p hp
      rcases Finset.mem_union.mp hp with h1 | h2
      · have := hI₀ p h1; omega
      · rcases Finset.mem_image.mp h2 with ⟨x, _, rfl⟩; dsimp only; omega
    have htouch :
        greedyTouchedAt (preprocessFlat I₀) S ⟨k, hk⟩ = greedyTouchedAt emptyInit S ⟨k, hk⟩ := by
      ext x
      simp only [mem_greedyTouchedAt]
      constructor
      · rintro ⟨hne, z, hzXf, rfl, hlt, hunsat⟩
        have hzX₀ : z ∈ greedyStateAux emptyInit S k (Nat.le_of_succ_le hk) := by
          rw [hprev] at hzXf
          rcases Finset.mem_union.mp hzXf with hzP | hz0
          · exfalso
            apply hunsat
            have hzt0 : z.time ≤ 0 := hpre_le z hzP
            have hs0 : (⟨S ⟨k, hk⟩, 0⟩ : GridPoint (Fin n)) ∈
                greedyStateAux (preprocessFlat I₀) S k (Nat.le_of_succ_le hk) := by
              rw [hprev]
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨S ⟨k, hk⟩, Finset.mem_univ _, rfl⟩))
            refine Or.inr (Or.inr ⟨⟨S ⟨k, hk⟩, 0⟩, hs0, ?_, ?_, ?_⟩)
            · intro heq; have := congrArg GridPoint.time heq; dsimp only at this; omega
            · intro heq; exact hne (congrArg GridPoint.key heq).symm
            · refine ⟨min_le_left _ _, le_max_left _ _, ?_, ?_⟩
              · dsimp only; omega
              · dsimp only; omega
          · exact hz0
        refine ⟨hne, z, hzX₀, rfl, hlt, fun hsat => hunsat (hsat.mono ?_)⟩
        rw [hprev]
        exact Finset.subset_union_right
      · rintro ⟨hne, z, hzX₀, rfl, hlt, hunsat⟩
        have hzXf : z ∈ greedyStateAux (preprocessFlat I₀) S k (Nat.le_of_succ_le hk) := by
          rw [hprev]
          exact Finset.mem_union_right _ hzX₀
        refine ⟨hne, z, hzXf, rfl, hlt, fun hsat => hunsat ?_⟩
        rcases hsat with h1 | h2 | ⟨r, hrXf, hrne1, hrne2, hrin⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · rw [hprev] at hrXf
          rcases Finset.mem_union.mp hrXf with hrP | hr0
          · have hrt := hpre_le r hrP
            have hz1 := (exists_search_le_of_mem_greedyStateAux_empty S
              (Nat.le_of_succ_le hk) hzX₀).1
            have hmin := hrin.2.2.1
            dsimp only at hmin
            omega
          · exact Or.inr (Or.inr ⟨r, hr0, hrne1, hrne2, hrin⟩)
    ext p
    simp only [mem_greedyStateAux_succ_iff, Finset.mem_union, htouch, hprev]
    tauto

/-- **Corollary 3 (`cor:preorderparinya`, `main.tex:1054–1057`, with preprocessing from an
arbitrary initial tree `I₀`)**: adding the `n`-point flat preprocessing barrier at `time = 0`
gives total cost `n + greedyCost (preprocessFlat I₀) S ≤ 5 * n` for every preorder sequence `S`. -/
public theorem greedyCost_with_preprocessing_le_of_isPreorderSeq {n : ℕ}
    (I₀ : Finset (GridPoint (Fin n))) (hI₀ : ∀ p ∈ I₀, p.time < 0)
    (S : Equiv.Perm (Fin n)) (hpre : IsPreorderSeq S) :
    n + greedyCost (preprocessFlat I₀) (fun i => S i) ≤ 5 * n := by
  have hpre_le : ∀ p ∈ preprocessFlat I₀, p.time ≤ 0 := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · have := hI₀ p h1; omega
    · rcases Finset.mem_image.mp h2 with ⟨x, _, rfl⟩; dsimp only; omega
  have hcost_eq : greedyCost (preprocessFlat I₀) (fun i => S i) =
      greedyCost emptyInit (fun i => S i) := by
    rw [greedyCost_eq_card_pos hpre_le,
      greedyCost_eq_card_pos (fun p hp => absurd hp (notMem_emptyInit p))]
    rw [greedyPoints_eq_stateAux, greedyPoints_eq_stateAux,
      greedyStateAux_preprocessFlat_eq I₀ hI₀ (fun i => S i) n le_rfl]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hpP | hp0, hpos⟩
      · have := hpre_le p hpP; omega
      · exact ⟨hp0, hpos⟩
    · rintro ⟨hp0, hpos⟩
      exact ⟨Or.inr hp0, hpos⟩
  rw [hcost_eq, ← greedyCost_flatInit_eq_emptyInit Finset.univ (fun i => S i)
    (fun _ => Finset.mem_univ _)]
  have h := greedyCost_flatInit_le_of_isPreorderSeq S hpre
  omega

/-- **Theorem 4 (`thm:preorder`, `main.tex:1062–1064`)**: for every preorder sequence
`S : Equiv.Perm (Fin n)` with permutation initial tree `I_p = ℳ(S)`,
`Greedy_{I_p}(S) ≤ 4 * n`. -/
public theorem greedyCost_mirror_le_of_isPreorderSeq {n : ℕ} (S : Equiv.Perm (Fin n))
    (hpre : IsPreorderSeq S) :
    greedyCost (permInitialTree S) (fun i => S i) ≤ 4 * n := by
  rw [greedyCost_mirror_eq_flat S]
  exact greedyCost_flatInit_le_of_isPreorderSeq S hpre

/-- **Theorem 2 (`thm:informalpreorder`, `main.tex:739–743`)**: there is a universal constant
(`C = 4`) such that for every preorder sequence `S` of length `n ≥ 2`, there exists a non-flat
permutation initial tree `I_p ≠ I_f` with `Greedy_{I_p}(S) ≤ 4 * n`. -/
public theorem exists_nonFlat_permInitialTree_preorder_linear {n : ℕ} (hn : 2 ≤ n)
    (S : Equiv.Perm (Fin n)) (hpre : IsPreorderSeq S) :
    ∃ I_p : Finset (GridPoint (Fin n)),
      IsPermutationInitialTree I_p ∧
      I_p ≠ flatInit Finset.univ ∧
      greedyCost I_p (fun i => S i) ≤ 4 * n :=
  ⟨permInitialTree S, isPermutationInitialTree_permInitialTree S,
    permInitialTree_ne_flatInit hn S, greedyCost_mirror_le_of_isPreorderSeq S hpre⟩

/-- Characterization of Definition 6 (`main.tex:1068–1071`): `permInitialTree π` is a preorder
initial tree iff `π` is a preorder sequence. -/
public theorem isPreorderInitialTree_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsPreorderInitialTree (permInitialTree π) ↔ IsPreorderSeq π := by
  rw [isPreorderInitialTree_iff_exists, isPreorderSeq_iff_avoids_231]
  constructor
  · rintro ⟨σ, hEq, hav⟩
    have hπσ : π = σ := by
      ext i
      have hmem : (⟨π i, -((i.val : ℤ) + 1)⟩ : GridPoint (Fin n)) ∈ permInitialTree σ := by
        rw [← hEq, permInitialTree_eq_mirror, mem_mirrorSet, mem_seqPoints]
        exact ⟨i, by simp⟩
      rw [permInitialTree_eq_mirror] at hmem
      rcases mem_seqPoints.mp (mem_mirrorSet.mp hmem) with ⟨j, hj⟩
      have ht := congrArg GridPoint.time hj
      simp only [mirrorPoint_time] at ht
      have hij : i = j := Fin.ext (by omega)
      subst hij
      have hk := congrArg GridPoint.key hj
      simp only [mirrorPoint_key] at hk
      exact congrArg Fin.val hk.symm
    rwa [hπσ]
  · intro hav
    exact ⟨π, rfl, hav⟩

/-- **Corollary 4 (`cor:preorder`, `main.tex:1074–1076`)**: for every preorder initial tree
`I_pre`, there exists a preorder sequence `S` with `seqPoints S = ℳ(I_pre)` such that
`Greedy_{I_pre}(S) ≤ 4 * n`. -/
public theorem exists_preorderSeq_linear_cost_of_preorderInitialTree {n : ℕ}
    (I_pre : Finset (GridPoint (Fin n))) (hpreI : IsPreorderInitialTree I_pre) :
    ∃ S : Equiv.Perm (Fin n),
      seqPoints (fun i => S i) = mirrorSet I_pre ∧
      IsPreorderSeq S ∧
      greedyCost I_pre (fun i => S i) ≤ 4 * n := by
  rw [isPreorderInitialTree_iff_exists] at hpreI
  rcases hpreI with ⟨π, rfl, hav⟩
  have hpre : IsPreorderSeq π := (isPreorderSeq_iff_avoids_231 π).mpr hav
  refine ⟨π, ?_, hpre, greedyCost_mirror_le_of_isPreorderSeq π hpre⟩
  rw [permInitialTree_eq_mirror, mirrorSet_involutive]

end LinearBoundPreorder

end Papers.arxiv_2407_03666
