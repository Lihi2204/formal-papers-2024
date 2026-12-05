module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Aram Tangboonduangjit,
   "Water Cells in Compositions of 1s and 2s", arXiv:2412.11528,
   https://arxiv.org/abs/2412.11528, DOI: https://doi.org/10.1080/00150517.2025.2513335.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11528.NormalForms
public import PaperLib.Combinatorics.Enumerative.ColoredPartition
public import PaperLib.Combinatorics.Enumerative.WeightedPartition

import Mathlib.Tactic.FinCases

/-!
# Table `wtab`, Column Generating Functions, and Minimal-Size Bounds for `w(n, k)`

This module formalizes Table `wtab`, the column generating functions (`Theorem wcolgf`), and the
minimal-size bounds of Section 2 and Section 2.1 of Hopkins and Tangboonduangjit
(`arXiv:2412.11528`, under standard Lean axioms):

- **Fast evaluation and Table `wtab`**: a linear-time bargraph water-cell evaluator
  `waterCellsFast`, recursive `{1, 2}`-composition enumerator `boundedTwoLists`, and count
  evaluator `wCompute` proved equal to `w n k`, verifying all rows `0 ≤ n ≤ 14` and columns
  `0 ≤ k ≤ 10` (`table_wtab`).
- **Column generating functions (Theorem `wcolgf`)**: explicit colored-partition equivalence
  `wPosColoredPartitionEquiv`, count formula `w_pos_eq_weightedPartitionCount`, weighted
  partition series `weightedPartitionSeries_wColColorWeight`, and formal power series identities
  `wCol_gf` and `wCol_gf_cleared` for
  `∑ n, w(n, k) X^n = X^{k+4} / ((1 - X)^2 (1 - X^2)^{k+1})` (`k ≥ 1`).
- **Minimal-size bounds**: uniqueness and unit cardinality of `(2, 1^k, 2)` in `W(k + 4, k)`
  (`w_min_size_card`, `w_min_size_unique`) and proof that `(3, 1, 1, 1, 3) ∈ C(9)` is the
  unique smallest composition with six water cells (`waterCells_three_one_one_one_three`,
  `minimal_six_waterCells_all_comp`, `waterCells_nine_eq_six_unique`).
- Cross-column recurrences (`wc1`, `wc2`, Tables `wc1ex`, `wc2ex`) live in
  `Papers.arxiv_2412_11528.ColumnRecurrences`.

## Main declarations

- `Papers.arxiv_2412_11528.wCompute`, `Papers.arxiv_2412_11528.wCompute_eq`,
  `Papers.arxiv_2412_11528.table_wtab`
- `Papers.arxiv_2412_11528.wColColorWeight`,
  `Papers.arxiv_2412_11528.wPosColoredPartitionEquiv`,
  `Papers.arxiv_2412_11528.w_pos_eq_weightedPartitionCount`,
  `Papers.arxiv_2412_11528.weightedPartitionSeries_wColColorWeight`,
  `Papers.arxiv_2412_11528.wCol_gf`, `Papers.arxiv_2412_11528.wCol_gf_cleared`
- `Papers.arxiv_2412_11528.w_min_size_card`, `Papers.arxiv_2412_11528.w_min_size_unique`,
  `Papers.arxiv_2412_11528.waterCells_three_one_one_one_three`,
  `Papers.arxiv_2412_11528.minimal_six_waterCells_all_comp`,
  `Papers.arxiv_2412_11528.waterCells_nine_eq_six_unique`

## Source correspondence

- `HopTang25.tex`, Section 2 (`lines 222–255`, Table `wtab`),
  Section 2.1 (`lines 341–363`, Theorem `wcolgf` and minimal-size remarks), and Section 1
  (`line 169`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_11528

open Combinatorics
open scoped PowerSeries

/-! ### 1. Fast Water-Cell Computation and Table `wtab` -/

private def prefixMaxsAux (cur : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => let m := max cur x; m :: prefixMaxsAux m xs

private lemma prefixMaxsAux_length (cur : ℕ) (l : List ℕ) :
    (prefixMaxsAux cur l).length = l.length := by
  induction l generalizing cur with
  | nil => simp [prefixMaxsAux]
  | cons x xs ih => simp [prefixMaxsAux, ih]

private lemma prefixMaxsAux_getElem (cur : ℕ) (l : List ℕ) {i : ℕ} (hi : i < l.length) :
    (prefixMaxsAux cur l)[i]'(by rw [prefixMaxsAux_length]; exact hi) =
      (l.take (i + 1)).foldl max cur := by
  induction l generalizing cur i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [prefixMaxsAux]
    | succ j =>
      simp only [prefixMaxsAux, List.getElem_cons_succ, List.take_succ_cons, List.foldl_cons]
      exact ih (max cur x) (by simpa using hi)

private def suffixMaxsAux : List ℕ → ℕ × List ℕ
  | [] => (0, [])
  | x :: xs =>
    let r := suffixMaxsAux xs
    let m := max x r.1
    (m, m :: r.2)

private lemma foldl_max_init' (a : ℕ) (l : List ℕ) :
    l.foldl max a = max a (l.foldl max 0) := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (max a x), ih (max 0 x), Nat.zero_max, max_assoc]

private lemma suffixMaxsAux_fst (l : List ℕ) : (suffixMaxsAux l).1 = l.foldl max 0 := by
  induction l with
  | nil => simp [suffixMaxsAux]
  | cons x xs ih =>
    simp only [suffixMaxsAux, List.foldl_cons]
    rw [foldl_max_init', Nat.zero_max, ih]

private lemma suffixMaxsAux_snd_length (l : List ℕ) :
    (suffixMaxsAux l).2.length = l.length := by
  induction l with
  | nil => simp [suffixMaxsAux]
  | cons x xs ih => simp [suffixMaxsAux, ih]

private lemma suffixMaxsAux_snd_getElem (l : List ℕ) {i : ℕ} (hi : i < l.length) :
    (suffixMaxsAux l).2[i]'(by rw [suffixMaxsAux_snd_length]; exact hi) =
      (l.drop i).foldl max 0 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [suffixMaxsAux, List.getElem_cons_zero, List.drop_zero, List.foldl_cons]
      rw [suffixMaxsAux_fst]
      conv_rhs => rw [Nat.zero_max, foldl_max_init']
    | succ j =>
      simp only [suffixMaxsAux, List.getElem_cons_succ, List.drop_succ_cons]
      exact ih (by simpa using hi)

private def waterCellsFastAux : List ℕ → List ℕ → List ℕ → ℕ
  | x :: xs, p :: ps, s :: ss => (min p s - x) + waterCellsFastAux xs ps ss
  | _, _, _ => 0

private lemma waterCellsFastAux_eq (l ps ss : List ℕ) (hp : ps.length = l.length)
    (hs : ss.length = l.length) :
    waterCellsFastAux l ps ss =
      ∑ i : Fin l.length,
        (min (ps[i.1]'(by omega)) (ss[i.1]'(by omega)) - l[i]) := by
  induction l generalizing ps ss with
  | nil => simp [waterCellsFastAux]
  | cons x xs ih =>
    cases ps with
    | nil => simp at hp
    | cons p ps' =>
      cases ss with
      | nil => simp at hs
      | cons s ss' =>
        simp only [waterCellsFastAux, List.length_cons, Nat.add_right_cancel_iff] at hp hs ⊢
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
        rw [ih ps' ss' hp hs]
        rfl

private def waterCellsFast (l : List ℕ) : ℕ :=
  waterCellsFastAux l (prefixMaxsAux 0 l) (suffixMaxsAux l).2

private lemma waterCellsFast_eq (l : List ℕ) : waterCellsFast l = waterCellsList l := by
  rw [waterCellsFast, waterCellsList_def,
    waterCellsFastAux_eq l _ _ (prefixMaxsAux_length 0 l) (suffixMaxsAux_snd_length l)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [prefixMaxsAux_getElem 0 l i.isLt, suffixMaxsAux_snd_getElem l i.isLt]

private def boundedTwoListsPair : ℕ → List (List ℕ) × List (List ℕ)
  | 0 => ([[]], [])
  | n + 1 =>
    let p := boundedTwoListsPair n
    (p.1.map (1 :: ·) ++ p.2.map (2 :: ·), p.1)

private def boundedTwoLists (n : ℕ) : List (List ℕ) :=
  (boundedTwoListsPair n).1

private lemma boundedTwoLists_zero : boundedTwoLists 0 = [[]] := rfl
private lemma boundedTwoLists_one : boundedTwoLists 1 = [[1]] := rfl
private lemma boundedTwoLists_succ_succ (n : ℕ) :
    boundedTwoLists (n + 2) =
      (boundedTwoLists (n + 1)).map (1 :: ·) ++ (boundedTwoLists n).map (2 :: ·) :=
  rfl

private lemma boundedTwoLists_nodup (n : ℕ) : (boundedTwoLists n).Nodup := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp [boundedTwoLists_zero]
    · simp [boundedTwoLists_one]
    · rw [boundedTwoLists_succ_succ, List.nodup_append]
      refine ⟨(ih (n + 1) (by omega)).map (List.cons_injective),
        (ih n (by omega)).map (List.cons_injective), fun a ha b hb ↦ ?_⟩
      simp only [List.mem_map] at ha hb
      rcases ha with ⟨_, _, rfl⟩
      rcases hb with ⟨_, _, rfl⟩
      simp

private lemma mem_boundedTwoLists_iff (n : ℕ) (l : List ℕ) :
    l ∈ boundedTwoLists n ↔ (∀ x ∈ l, x = 1 ∨ x = 2) ∧ l.sum = n := by
  induction n using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    rcases n with _ | _ | n
    · constructor
      · intro h
        rw [boundedTwoLists_zero, List.mem_singleton] at h
        subst h
        simp
      · rintro ⟨hl, hsum⟩
        cases l with
        | nil => simp [boundedTwoLists_zero]
        | cons x xs =>
          have hx := hl x (by simp)
          simp only [List.sum_cons] at hsum
          omega
    · constructor
      · intro h
        rw [boundedTwoLists_one, List.mem_singleton] at h
        subst h
        simp
      · rintro ⟨hl, hsum⟩
        cases l with
        | nil => simp at hsum
        | cons x xs =>
          rcases hl x (by simp) with rfl | rfl
          · have hxs : xs.sum = 0 := by simpa using hsum
            cases xs with
            | nil => simp [boundedTwoLists_one]
            | cons y ys =>
              have hy := hl y (by simp)
              simp only [List.sum_cons] at hxs
              omega
          · simp only [List.sum_cons] at hsum
            omega
    · rw [boundedTwoLists_succ_succ, List.mem_append, List.mem_map, List.mem_map]
      constructor
      · rintro (⟨xs, hxs, rfl⟩ | ⟨xs, hxs, rfl⟩)
        · obtain ⟨hmem, hsum⟩ := (ih (n + 1) (by omega) xs).mp hxs
          refine ⟨fun y hy ↦ ?_, by simp [hsum]; omega⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact Or.inl rfl
          · exact hmem y hy
        · obtain ⟨hmem, hsum⟩ := (ih n (by omega) xs).mp hxs
          refine ⟨fun y hy ↦ ?_, by simp [hsum]; omega⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact Or.inr rfl
          · exact hmem y hy
      · rintro ⟨hl, hsum⟩
        cases l with
        | nil => simp at hsum
        | cons x xs =>
          have hxs_mem : ∀ y ∈ xs, y = 1 ∨ y = 2 := fun y hy ↦ hl y (by simp [hy])
          rcases hl x (by simp) with rfl | rfl
          · left
            refine ⟨xs, (ih (n + 1) (by omega) xs).mpr ⟨hxs_mem, ?_⟩, rfl⟩
            simp only [List.sum_cons] at hsum; omega
          · right
            refine ⟨xs, (ih n (by omega) xs).mpr ⟨hxs_mem, ?_⟩, rfl⟩
            simp only [List.sum_cons] at hsum; omega

private def countWaterBetweenTwos : Bool → ℕ → ℕ → List ℕ → ℕ
  | _, _, acc, [] => acc
  | false, _, acc, x :: xs =>
    if x = 2 then countWaterBetweenTwos true 0 acc xs else countWaterBetweenTwos false 0 acc xs
  | true, ones, acc, x :: xs =>
    if x = 2 then countWaterBetweenTwos true 0 (acc + ones) xs
    else countWaterBetweenTwos true (ones + 1) acc xs

private lemma countWaterBetweenTwos_replicate_one (b : Bool) (ones acc k : ℕ) :
    countWaterBetweenTwos b ones acc (List.replicate k 1) = acc := by
  induction k generalizing ones with
  | zero => simp [countWaterBetweenTwos]
  | succ k ih =>
    cases b <;> simp [List.replicate_succ, countWaterBetweenTwos, ih]

private lemma countWaterBetweenTwos_replicate_one_append (a ones acc : ℕ) (r : List ℕ) :
    countWaterBetweenTwos false ones acc (List.replicate a 1 ++ r) =
      countWaterBetweenTwos false 0 acc r := by
  cases a with
  | zero =>
    cases r with
    | nil => simp [countWaterBetweenTwos]
    | cons x xs => simp [countWaterBetweenTwos]
  | succ a =>
    induction a generalizing ones with
    | zero => simp [countWaterBetweenTwos]
    | succ a ih =>
      simp only [List.replicate_succ, List.cons_append, countWaterBetweenTwos,
        OfNat.one_ne_ofNat, ↓reduceIte] at ih ⊢
      exact ih 0

private lemma countWaterBetweenTwos_mid_append_two_tail (ones acc : ℕ) {mid : List ℕ}
    (hmid : ∀ x ∈ mid, x = 1 ∨ x = 2) (r : List ℕ) :
    countWaterBetweenTwos true ones acc (mid ++ [2] ++ r) =
      countWaterBetweenTwos true 0 (acc + ones + mid.count 1) r := by
  induction mid generalizing ones acc with
  | nil =>
    simp [countWaterBetweenTwos]
  | cons x xs ih =>
    have hxs : ∀ y ∈ xs, y = 1 ∨ y = 2 := fun y hy ↦ hmid y (by simp [hy])
    rcases hmid x (by simp) with rfl | rfl
    · simp only [List.cons_append, countWaterBetweenTwos, OfNat.one_ne_ofNat, ↓reduceIte,
        List.count_cons_self]
      rw [ih (ones + 1) acc hxs]
      ring_nf
    · simp only [List.cons_append, countWaterBetweenTwos, ↓reduceIte,
        List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 1)]
      rw [ih 0 (acc + ones) hxs]
      ring_nf

private lemma countWaterBetweenTwos_true_append_replicate_one (ones acc t : ℕ) :
    countWaterBetweenTwos true ones acc (List.replicate t 1) = acc :=
  countWaterBetweenTwos_replicate_one true ones acc t

private lemma countWaterBetweenTwos_eq_waterCellsList {l : List ℕ}
    (hl : ∀ x ∈ l, x = 1 ∨ x = 2) :
    countWaterBetweenTwos false 0 0 l = waterCellsList l := by
  rcases list_bracket_decomp hl with ⟨_, h1⟩ | ⟨a, t, h2⟩ | ⟨a, t, mid, hmid, h3⟩
  · rw [h1, waterCellsList_replicate_one]
    exact countWaterBetweenTwos_replicate_one false 0 0 l.length
  · rw [h2, waterCellsList_single_two]
    rw [List.append_assoc, countWaterBetweenTwos_replicate_one_append]
    simp only [List.singleton_append, countWaterBetweenTwos, ↓reduceIte]
    exact countWaterBetweenTwos_true_append_replicate_one 0 0 t
  · rw [h3, waterCellsList_bracket_two hmid]
    rw [show List.replicate a 1 ++ [2] ++ mid ++ [2] ++ List.replicate t 1 =
      List.replicate a 1 ++ (2 :: (mid ++ [2] ++ List.replicate t 1)) from by
        simp [List.append_assoc]]
    rw [countWaterBetweenTwos_replicate_one_append]
    simp only [countWaterBetweenTwos, ↓reduceIte]
    rw [countWaterBetweenTwos_mid_append_two_tail 0 0 hmid (List.replicate t 1)]
    simpa using countWaterBetweenTwos_true_append_replicate_one 0 (mid.count 1) t

/-- Fast computable counter for `w(n, k)` enumerating `boundedTwoLists n` and counting entries
with `countWaterBetweenTwos false 0 0 l = k`. -/
def wCompute (n k : ℕ) : ℕ :=
  ((boundedTwoLists n).filter fun l ↦ countWaterBetweenTwos false 0 0 l == k).length

private lemma wCompute_def (n k : ℕ) :
    wCompute n k =
      ((boundedTwoLists n).filter fun l ↦ countWaterBetweenTwos false 0 0 l == k).length :=
  rfl

/-- `wCompute n k` equals `w n k` for all `n` and `k`. -/
theorem wCompute_eq (n k : ℕ) : wCompute n k = w n k := by
  rw [wCompute_def, w_def]
  let L := (boundedTwoLists n).filter fun l ↦ countWaterBetweenTwos false 0 0 l == k
  have hnodup : L.Nodup := (boundedTwoLists_nodup n).filter _
  let e : WSet n k ≃ {l : List ℕ // l ∈ L} :=
    { toFun := fun c ↦
        ⟨c.1.toComposition.blocks, by
          have hmem := (mem_boundedTwoLists_iff n _).mpr
            ⟨fun _ h ↦ boundedTwo_mem_one_or_two c.1 h, c.1.toComposition.blocks_sum⟩
          simp only [L, List.mem_filter, beq_iff_eq]
          refine ⟨hmem, ?_⟩
          rw [countWaterBetweenTwos_eq_waterCellsList (fun _ h ↦ boundedTwo_mem_one_or_two c.1 h)]
          simpa [waterCells_def] using c.2⟩
      invFun := fun l ↦
        let hl := List.mem_filter.mp l.2
        let hmem := (mem_boundedTwoLists_iff n l.1).mp hl.1
        ⟨mkBoundedTwo l.1 hmem.1 hmem.2, by
          have hw : waterCellsList l.1 = k := by
            rw [← countWaterBetweenTwos_eq_waterCellsList hmem.1]
            exact beq_iff_eq.mp hl.2
          simpa [waterCells_def] using hw⟩
      left_inv := fun c ↦ Subtype.ext (BoundedComposition.ext_blocks rfl)
      right_inv := fun l ↦ Subtype.ext rfl }
  have hcard := Fintype.card_congr e
  rw [hcard, Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ List.mem_toFinset.symm),
    Fintype.card_coe]
  exact (List.toFinset_card_of_nodup hnodup).symm

/-! ### 2. Column Generating Functions (`Theorem wcolgf`) -/

/-- Color-multiplicity function for compositions in `W(n, k)` (`k ≥ 1`): two colors of `1`,
`k + 1` colors of `2`, and zero colors of parts `≥ 3`. -/
@[expose] def wColColorWeight (k : ℕ) : ℕ → ℕ :=
  fun m ↦ if m = 1 then 2 else if m = 2 then k + 1 else 0

/-- Unfolding formula for `wColColorWeight`. -/
theorem wColColorWeight_def (k : ℕ) :
    wColColorWeight k = fun m ↦ if m = 1 then 2 else if m = 2 then k + 1 else 0 :=
  rfl

/-- Pointwise evaluation of `wColColorWeight`. -/
@[simp]
theorem wColColorWeight_apply (k m : ℕ) :
    wColColorWeight k m = if m = 1 then 2 else if m = 2 then k + 1 else 0 :=
  rfl

private lemma sum_map_fst_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset (ℕ × ℕ)) :
    ((∑ i ∈ s, f i).map Prod.fst).sum = ∑ i ∈ s, ((f i).map Prod.fst).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih, Finset.sum_insert ha]

private lemma mem_finset_sum_replicate {ι α : Type*} (s : Finset ι) (f : ι → ℕ) (g : ι → α)
    {q : α} (hq : q ∈ ∑ i ∈ s, Multiset.replicate (f i) (g i)) :
    ∃ i ∈ s, q = g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hq
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.mem_add] at hq
    rcases hq with h1 | h2
    · exact ⟨a, Finset.mem_insert_self _ _, (Multiset.mem_replicate.mp h1).2⟩
    · obtain ⟨i, hi, rfl⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, rfl⟩

private lemma coloredPartition_wCol_decomp {k r : ℕ}
    (Λ : ColoredPartition (wColColorWeight k) r) :
    Λ.parts =
      Multiset.replicate (Λ.parts.count (1, 0)) (1, 0) +
        Multiset.replicate (Λ.parts.count (1, 1)) (1, 1) +
        ∑ i : Fin (k + 1), Multiset.replicate (Λ.parts.count (2, i.1)) (2, i.1) := by
  ext q
  simp only [Multiset.count_add, Multiset.count_sum', Multiset.count_replicate]
  by_cases hq : q ∈ Λ.parts
  · have hpos := Λ.parts_pos hq
    have hcol := Λ.parts_color hq
    rcases q with ⟨sz, col⟩
    simp only [wColColorWeight_apply] at hcol
    have hsz : sz = 1 ∨ sz = 2 := by
      by_contra h
      split_ifs at hcol <;> omega
    rcases hsz with rfl | rfl
    · have hcol2 : col = 0 ∨ col = 1 := by simp at hcol; omega
      rcases hcol2 with rfl | rfl <;> simp
    · have hcolk : col < k + 1 := by simp at hcol; omega
      let i₀ : Fin (k + 1) := ⟨col, hcolk⟩
      have hsum : (∑ i : Fin (k + 1), if i.1 = col then
          Λ.parts.count (2, i.1) else 0) = Λ.parts.count (2, col) := by
        rw [Finset.sum_eq_single i₀]
        · simp [i₀]
        · intro i _ hi
          have hne : i.1 ≠ col := fun h ↦ hi (Fin.ext h)
          simp [hne]
        · intro h
          exact absurd (Finset.mem_univ i₀) h
      simp [hsum]
  · rw [Multiset.count_eq_zero.mpr hq]
    have h10 : (if (1, 0) = q then Λ.parts.count (1, 0) else 0) = 0 := by
      split_ifs with h
      · subst h; exact Multiset.count_eq_zero.mpr hq
      · rfl
    have h11 : (if (1, 1) = q then Λ.parts.count (1, 1) else 0) = 0 := by
      split_ifs with h
      · subst h; exact Multiset.count_eq_zero.mpr hq
      · rfl
    have h2 : (∑ i : Fin (k + 1), if (2, i.1) = q then Λ.parts.count (2, i.1) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with h
      · subst h; exact Multiset.count_eq_zero.mpr hq
      · rfl
    simp [h10, h11, h2]

private def wPosTupleEquivColoredPartition (k r : ℕ) :
    {p : ℕ × ℕ × (Fin (k + 1) → ℕ) //
      p.1 + p.2.1 + 2 * (∑ i : Fin (k + 1), p.2.2 i) = r} ≃
      ColoredPartition (wColColorWeight k) r where
  toFun p :=
    { parts :=
        Multiset.replicate p.1.1 (1, 0) + Multiset.replicate p.1.2.1 (1, 1) +
          ∑ i : Fin (k + 1), Multiset.replicate (p.1.2.2 i) (2, i.1)
      parts_pos := by
        intro q hq
        rw [Multiset.mem_add, Multiset.mem_add] at hq
        rcases hq with (h1 | h2) | h3
        · rw [(Multiset.mem_replicate.mp h1).2]; decide
        · rw [(Multiset.mem_replicate.mp h2).2]; decide
        · obtain ⟨i, _, hi⟩ := mem_finset_sum_replicate Finset.univ _ _ h3
          rw [hi]
          exact Nat.zero_lt_succ 1
      parts_color := by
        intro q hq
        rw [Multiset.mem_add, Multiset.mem_add] at hq
        rcases hq with (h1 | h2) | h3
        · rw [(Multiset.mem_replicate.mp h1).2]; simp
        · rw [(Multiset.mem_replicate.mp h2).2]; simp
        · obtain ⟨i, _, hi⟩ := mem_finset_sum_replicate Finset.univ _ _ h3
          rw [hi]; simp [i.isLt]
      parts_sum := by
        have h := p.2
        simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
          Multiset.sum_replicate, smul_eq_mul, mul_one, sum_map_fst_finset_sum]
        have h2 : (∑ i : Fin (k + 1), p.1.2.2 i * 2) = 2 * ∑ i : Fin (k + 1), p.1.2.2 i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        rw [h2]
        omega }
  invFun Λ :=
    ⟨(Λ.parts.count (1, 0), Λ.parts.count (1, 1), fun i ↦ Λ.parts.count (2, i.1)), by
      have hs := Λ.parts_sum
      conv_lhs at hs => rw [coloredPartition_wCol_decomp Λ]
      simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
        Multiset.sum_replicate, smul_eq_mul, mul_one, sum_map_fst_finset_sum] at hs
      have h2 : (∑ i : Fin (k + 1), Λ.parts.count (2, i.1) * 2) =
          2 * ∑ i : Fin (k + 1), Λ.parts.count (2, i.1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      dsimp only
      omega⟩
  left_inv p := by
    ext1
    rcases p with ⟨⟨a, t, m⟩, hsum⟩
    dsimp only
    have hcnt (q : ℕ × ℕ) :
        (Multiset.replicate a (1, 0) + Multiset.replicate t (1, 1) +
          ∑ i : Fin (k + 1), Multiset.replicate (m i) (2, i.1)).count q =
          (if (1, 0) = q then a else 0) + (if (1, 1) = q then t else 0) +
            ∑ i : Fin (k + 1), if (2, i.1) = q then m i else 0 := by
      simp [Multiset.count_add, Multiset.count_sum', Multiset.count_replicate]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only
      rw [hcnt (1, 0)]
      simp
    · dsimp only
      rw [hcnt (1, 1)]
      simp
    · funext j
      dsimp only
      rw [hcnt (2, j.1)]
      simp only [Prod.mk.injEq, Fin.val_inj, OfNat.one_ne_ofNat, false_and, ↓reduceIte, zero_add,
        true_and]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [hi]
      · intro h
        exact absurd (Finset.mem_univ j) h
  right_inv Λ := by
    ext1
    exact (coloredPartition_wCol_decomp Λ).symm

/-- Combinatorial bijection between `W(n, k)` (`k ≥ 1`, `n ≥ k + 4`) and colored partitions of
`n - (k + 4)` with two colors of `1` (leading/trailing `1`s) and `k + 1` colors of `2` (inserted
into `(2, 1^k, 2)`). -/
noncomputable def wPosColoredPartitionEquiv (n k : ℕ) (hk : 1 ≤ k) (hn : k + 4 ≤ n) :
    WSet n k ≃ ColoredPartition (wColColorWeight k) (n - (k + 4)) :=
  let eShift :
      {p : ℕ × ℕ × (Fin (k + 1) → ℕ) //
        p.1 + p.2.1 + 2 * (∑ i : Fin (k + 1), p.2.2 i) + (k + 4) = n} ≃
      {p : ℕ × ℕ × (Fin (k + 1) → ℕ) //
        p.1 + p.2.1 + 2 * (∑ i : Fin (k + 1), p.2.2 i) = n - (k + 4)} :=
    { toFun := fun p ↦ ⟨p.1, by have := p.2; omega⟩
      invFun := fun p ↦ ⟨p.1, by have := p.2; omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  (wPosEquiv n k hk).trans (eShift.trans (wPosTupleEquivColoredPartition k (n - (k + 4))))

/-- Partition-counting formula `w(n, k) = p_{wColColorWeight k}(n - (k + 4))` for `k ≥ 1` and
`k + 4 ≤ n`. -/
theorem w_pos_eq_weightedPartitionCount {n k : ℕ} (hk : 1 ≤ k) (hn : k + 4 ≤ n) :
    w n k = weightedPartitionCount (wColColorWeight k) (n - (k + 4)) := by
  rw [w_def, Fintype.card_congr (wPosColoredPartitionEquiv n k hk hn), card_coloredPartition]

/-- Generating series for `wColColorWeight k` over any commutative ring `R` equals
`((1 - X)⁻¹)^2 * ((1 - X^2)⁻¹)^{k + 1}`. -/
theorem weightedPartitionSeries_wColColorWeight (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.weightedPartitionSeries R (wColColorWeight k) =
      (((PowerSeries.oneSubXPowUnit R 1 one_ne_zero)⁻¹ ^ 2 *
        (PowerSeries.oneSubXPowUnit R 2 (by decide))⁻¹ ^ (k + 1) : R⟦X⟧ˣ) : R⟦X⟧) := by
  ext n
  rw [PowerSeries.coeff_weightedPartitionSeries_eq_coeff_prod (wColColorWeight k) (N := n + 2)
    (by omega)]
  congr 1
  rw [Finset.prod_range_succ', Finset.prod_range_succ']
  have hrest : (∏ x ∈ Finset.range n,
      (((PowerSeries.oneSubXPowUnit R (x + 2 + 1) (x + 2).succ_ne_zero)⁻¹ ^
        wColColorWeight k (x + 2 + 1) : R⟦X⟧ˣ) : R⟦X⟧)) = 1 := by
    refine Finset.prod_eq_one fun m _ ↦ ?_
    simp [wColColorWeight_apply]
  rw [hrest, one_mul]
  have h1 : wColColorWeight k (0 + 1) = 2 := by simp
  have h2 : wColColorWeight k (1 + 1) = k + 1 := by simp
  simp only [h1, h2, Units.val_mul, Units.val_pow_eq_pow_val]
  rw [mul_comm]

/-- Column generating function (`Theorem wcolgf`) for `w(n, k)` (`k ≥ 1`) over any commutative
ring `R`: `∑ n, w(n, k) X^n = X^{k + 4} * ((1 - X)⁻¹)^2 * ((1 - X^2)⁻¹)^{k + 1}`. -/
theorem wCol_gf (R : Type*) [CommRing R] (k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.mk (fun n ↦ (w n k : R)) =
      PowerSeries.X ^ (k + 4) *
        (((PowerSeries.oneSubXPowUnit R 1 one_ne_zero)⁻¹ ^ 2 *
          (PowerSeries.oneSubXPowUnit R 2 (by decide))⁻¹ ^ (k + 1) : R⟦X⟧ˣ) : R⟦X⟧) := by
  rw [← weightedPartitionSeries_wColColorWeight R k]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
  by_cases hn : k + 4 ≤ n
  · simp only [hn, ↓reduceIte, PowerSeries.coeff_weightedPartitionSeries]
    rw [w_pos_eq_weightedPartitionCount hk hn]
  · simp only [hn, ↓reduceIte]
    rw [w_eq_zero_of_lt hk (by omega), Nat.cast_zero]

/-- Denominator-cleared column generating function for `w(n, k)` (`k ≥ 1`) over any commutative
ring `R`: `(∑ n, w(n, k) X^n) * ((1 - X)^2 * (1 - X^2)^{k + 1}) = X^{k + 4}`. -/
theorem wCol_gf_cleared (R : Type*) [CommRing R] (k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.mk (fun n ↦ (w n k : R)) *
        ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) ^ (k + 1)) =
      PowerSeries.X ^ (k + 4) := by
  have hgf := wCol_gf R k hk
  set u1 := PowerSeries.oneSubXPowUnit R 1 one_ne_zero
  set u2 := PowerSeries.oneSubXPowUnit R 2 (by decide)
  have hden : (1 - PowerSeries.X : R⟦X⟧) ^ 2 * (1 - PowerSeries.X ^ 2) ^ (k + 1) =
      ((u1 ^ 2 * u2 ^ (k + 1) : R⟦X⟧ˣ) : R⟦X⟧) := by
    simp [u1, u2]
  rw [hgf, mul_assoc, hden, ← Units.val_mul]
  have hunit : (u1⁻¹ ^ 2 * u2⁻¹ ^ (k + 1) : R⟦X⟧ˣ) * (u1 ^ 2 * u2 ^ (k + 1)) = 1 := by
    calc (u1⁻¹ ^ 2 * u2⁻¹ ^ (k + 1)) * (u1 ^ 2 * u2 ^ (k + 1))
        = (u1⁻¹ ^ 2 * u1 ^ 2) * (u2⁻¹ ^ (k + 1) * u2 ^ (k + 1)) := by ac_rfl
      _ = 1 := by simp
  rw [hunit, Units.val_one, mul_one]

/-! ### 3. Table `wtab` (`0 ≤ n ≤ 14`, `0 ≤ k ≤ 10`) -/

private def wZeroRunFiberEquiv (n : ℕ) :
    {p : ℕ × ℕ × ℕ // p.1 + 2 * (p.2.1 + 1) + p.2.2 = n} ≃
      (b : Fin (n / 2)) × Fin (n - 2 * b.1 - 1) where
  toFun := fun ⟨(a, b, t), hsum⟩ ↦
    ⟨⟨b, by dsimp at hsum ⊢; omega⟩, ⟨a, by dsimp at hsum ⊢; omega⟩⟩
  invFun := fun ⟨⟨b, _⟩, ⟨a, ha⟩⟩ ↦
    ⟨(a, b, n - 2 * (b + 1) - a), by dsimp at ha ⊢; omega⟩
  left_inv := fun ⟨⟨a, b, t⟩, hsum⟩ ↦ by
    ext
    · rfl
    · rfl
    · dsimp at hsum ⊢
      omega
  right_inv := fun ⟨⟨b, _⟩, ⟨a, _⟩⟩ ↦ by ext <;> rfl

private lemma w_zero_eq_one_add_sum (n : ℕ) :
    w n 0 = 1 + ∑ b ∈ Finset.range (n / 2), (n - 2 * b - 1) := by
  rw [w_def, Fintype.card_congr ((wZeroEquiv n).trans (Equiv.sumCongr (Equiv.refl Unit)
    (wZeroRunFiberEquiv n))), Fintype.card_sum, Fintype.card_unique, Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range (fun b ↦ Fintype.card (Fin (n - 2 * b - 1)))]
  simp

private def wZeroLoop (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => wZeroLoop n b + (n - 2 * b - 1)

private lemma wZeroLoop_eq (n k : ℕ) :
    wZeroLoop n k = ∑ b ∈ Finset.range k, (n - 2 * b - 1) := by
  induction k with
  | zero => simp [wZeroLoop]
  | succ k ih => rw [wZeroLoop, Finset.sum_range_succ, ih]

private def wTableCompute (n k : ℕ) : ℕ :=
  if k = 0 then 1 + wZeroLoop n (n / 2)
  else if n < k + 4 then 0
  else weightedPartitionCompute (wColColorWeight k) (n - (k + 4))

private lemma wTableCompute_eq (n k : ℕ) : wTableCompute n k = w n k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [wTableCompute, wZeroLoop_eq, w_zero_eq_one_add_sum]
  · have hk0 : k ≠ 0 := by omega
    by_cases hn : n < k + 4
    · simp [wTableCompute, hk0, hn, w_eq_zero_of_lt hk hn]
    · have hle : k + 4 ≤ n := by omega
      simp [wTableCompute, hk0, hn, w_pos_eq_weightedPartitionCount hk hle,
        weightedPartitionCompute_eq]

/-- Verification of all entries `w(n, k)` for `0 ≤ n ≤ 14` and `0 ≤ k ≤ 10` in Table `wtab`. -/
theorem table_wtab :
    (List.range 15).map (fun n ↦ (List.range 11).map (w n)) =
      [ [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [10, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0],
        [13, 5, 2, 1, 0, 0, 0, 0, 0, 0, 0],
        [17, 8, 6, 2, 1, 0, 0, 0, 0, 0, 0],
        [21, 14, 10, 7, 2, 1, 0, 0, 0, 0, 0],
        [26, 20, 20, 12, 8, 2, 1, 0, 0, 0, 0],
        [31, 30, 30, 27, 14, 9, 2, 1, 0, 0, 0],
        [37, 40, 50, 42, 35, 16, 10, 2, 1, 0, 0],
        [43, 55, 70, 77, 56, 44, 18, 11, 2, 1, 0],
        [50, 70, 105, 112, 112, 72, 54, 20, 12, 2, 1] ] := by
  have hfun : w = wTableCompute := funext₂ fun n k ↦ (wTableCompute_eq n k).symm
  rw [hfun]
  decide

/-! ### 4. Minimal-Size Bounds -/

/-- For every `k ≥ 1`, there is a unique composition in `C₁₂(k + 4)` with `k` water cells:
`w(k + 4, k) = 1`. -/
theorem w_min_size_card (k : ℕ) (hk : 1 ≤ k) : w (k + 4) k = 1 := by
  rw [w_pos_eq_weightedPartitionCount hk le_rfl, Nat.sub_self, weightedPartitionCount_zero]

/-- For every `k ≥ 1`, the unique composition in `W(k + 4, k)` has block list `(2, 1^k, 2)`. -/
theorem w_min_size_unique (k : ℕ) (hk : 1 ≤ k) (c : WSet (k + 4) k) :
    c.1.toComposition.blocks = 2 :: List.replicate k 1 ++ [2] := by
  have hflat : ∀ m : ℕ, (List.ofFn fun _ : Fin m ↦ List.replicate 0 2 ++ [1]).flatten =
      List.replicate m 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ, List.flatten_cons, ih]
      simp [List.replicate_succ]
  have hblocks := wPosEquiv_apply_blocks hk c
  rcases hq : wPosEquiv (k + 4) k hk c with ⟨⟨a, t, m⟩, hsum⟩
  rw [hq] at hblocks
  dsimp only at hblocks hsum
  have ha : a = 0 := by omega
  have ht : t = 0 := by omega
  have hm_sum : ∑ i : Fin (k + 1), m i = 0 := by omega
  have hm : m = fun _ ↦ 0 := by
    funext i
    have hle : m i ≤ ∑ j : Fin (k + 1), m j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  subst ha ht hm
  rw [hblocks, wPosBlocks_def, hflat]
  simp

/-- The general composition `(3, 1, 1, 1, 3) ∈ C(9)` has `6` water cells. -/
theorem waterCells_three_one_one_one_three :
    waterCells (⟨[3, 1, 1, 1, 3], by decide, by decide⟩ : Composition 9) = 6 := by
  rw [waterCells_def, ← waterCellsFast_eq]
  decide

private lemma le_foldl_max_of_mem' {x : ℕ} {l : List ℕ} (hx : x ∈ l) :
    x ≤ l.foldl max 0 := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.foldl_cons, foldl_max_init', Nat.zero_max]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

private lemma foldl_max_le_of_forall' {l : List ℕ} {M : ℕ} (h : ∀ x ∈ l, x ≤ M) :
    l.foldl max 0 ≤ M := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, foldl_max_init', Nat.zero_max]
    exact max_le (h y (by simp)) (ih fun x hx ↦ h x (by simp [hx]))

private lemma exists_mem_eq_foldl_max' {l : List ℕ} (hl : l ≠ []) :
    ∃ x ∈ l, x = l.foldl max 0 := by
  induction l with
  | nil => contradiction
  | cons y ys ih =>
    cases ys with
    | nil => exact ⟨y, by simp, by simp⟩
    | cons z zs =>
      obtain ⟨w, hw_mem, hw_eq⟩ := ih (by simp)
      rw [List.foldl_cons, foldl_max_init', Nat.zero_max]
      by_cases h : y ≤ (z :: zs).foldl max 0
      · refine ⟨w, List.mem_cons_of_mem y hw_mem, ?_⟩
        rw [max_eq_right h, hw_eq]
      · refine ⟨y, List.mem_cons_self, ?_⟩
        rw [max_eq_left (Nat.le_of_not_ge h)]

private lemma exists_le_of_le_foldl_max_take (l : List ℕ) (i : Fin l.length) (M : ℕ)
    (hM : M ≤ (l.take (i.1 + 1)).foldl max 0) :
    ∃ j : Fin l.length, j ≤ i ∧ M ≤ l[j] := by
  have hlt := i.isLt
  have hne : l.take (i.1 + 1) ≠ [] := by
    intro h
    rcases List.take_eq_nil_iff.mp h with h0 | rfl
    · omega
    · simp at hlt
  obtain ⟨x, hx, hxeq⟩ := exists_mem_eq_foldl_max' hne
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.length_take, Nat.min_eq_left (by omega)] at hk
  refine ⟨⟨k, by omega⟩, by simp [Fin.le_def]; omega, ?_⟩
  simpa [List.getElem_take, ← hxeq] using hM

private lemma exists_ge_of_le_foldl_max_drop (l : List ℕ) (i : Fin l.length) (M : ℕ)
    (hM : M ≤ (l.drop i.1).foldl max 0) :
    ∃ j : Fin l.length, i ≤ j ∧ M ≤ l[j] := by
  have hlt := i.isLt
  have hne : l.drop i.1 ≠ [] := by
    intro h
    have hd := List.drop_eq_nil_iff.mp h
    omega
  obtain ⟨x, hx, hxeq⟩ := exists_mem_eq_foldl_max' hne
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.length_drop] at hk
  refine ⟨⟨i.1 + k, by omega⟩, by simp [Fin.le_def], ?_⟩
  simpa [List.getElem_drop, ← hxeq] using hM

private lemma list_sum_eq_sum_fin (l : List ℕ) :
    l.sum = ∑ i : Fin l.length, l[i] := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, ih]
    symm
    simpa [List.length_cons] using
      Fin.sum_univ_succ (f := fun i : Fin (xs.length + 1) ↦ (x :: xs)[i])

private def prefixMaxAt (l : List ℕ) (i : Fin l.length) : ℕ :=
  (l.take (i.1 + 1)).foldl max 0

private def suffixMaxAt (l : List ℕ) (i : Fin l.length) : ℕ :=
  (l.drop i.1).foldl max 0

private def waterLevelAt (l : List ℕ) (i : Fin l.length) : ℕ :=
  min (prefixMaxAt l i) (suffixMaxAt l i)

private lemma le_waterLevelAt (l : List ℕ) (i : Fin l.length) : l[i] ≤ waterLevelAt l i := by
  have h1 : l[i] ∈ l.take (i.1 + 1) := by
    rw [List.take_add_one, List.getElem?_eq_getElem i.isLt, Option.toList_some]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have h2 : l[i] ∈ l.drop i.1 := by
    rw [List.drop_eq_getElem_cons i.isLt]
    exact List.mem_cons_self
  exact le_min (le_foldl_max_of_mem' h1) (le_foldl_max_of_mem' h2)

private lemma waterCellsList_exists_peaks {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x)
    (hposW : 0 < waterCellsList l) :
    ∃ (S : Finset (Fin l.length)) (M : ℕ) (L R : Fin l.length),
      S.Nonempty ∧ 2 ≤ M ∧ L < R ∧ L ∉ S ∧ R ∉ S ∧
      M ≤ l[L] ∧ M ≤ l[R] ∧
      waterCellsList l = ∑ i ∈ S, (waterLevelAt l i - l[i]) ∧
      (∀ i ∈ S, l[i] ≤ waterLevelAt l i ∧ waterLevelAt l i ≤ M) ∧
      (∀ i ∈ S, waterLevelAt l i = M → L < i ∧ i < R) := by
  let S : Finset (Fin l.length) := Finset.univ.filter fun i ↦ 0 < waterLevelAt l i - l[i]
  have hw_eq : waterCellsList l = ∑ i ∈ S, (waterLevelAt l i - l[i]) := by
    rw [waterCellsList_def]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hi
    exact hi
  have hS : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty] at hw_eq
    omega
  let M : ℕ := S.sup' hS (waterLevelAt l)
  obtain ⟨i₀, hi₀S, hi₀M⟩ := Finset.exists_mem_eq_sup' hS (waterLevelAt l)
  have hM_ge2 : 2 ≤ M := by
    have hpos_diff : 0 < waterLevelAt l i₀ - l[i₀] := (Finset.mem_filter.mp hi₀S).2
    have hpos_l : 0 < l[i₀] := hpos l[i₀] (List.getElem_mem i₀.isLt)
    omega
  have hp_i₀ : M ≤ prefixMaxAt l i₀ := by
    change S.sup' hS (waterLevelAt l) ≤ prefixMaxAt l i₀
    rw [hi₀M]
    exact min_le_left _ _
  have hs_i₀ : M ≤ suffixMaxAt l i₀ := by
    change S.sup' hS (waterLevelAt l) ≤ suffixMaxAt l i₀
    rw [hi₀M]
    exact min_le_right _ _
  obtain ⟨j₁, hj₁_le, hj₁_M⟩ := exists_le_of_le_foldl_max_take l i₀ M hp_i₀
  obtain ⟨j₂, hj₂_ge, hj₂_M⟩ := exists_ge_of_le_foldl_max_drop l i₀ M hs_i₀
  let T : Finset (Fin l.length) := Finset.univ.filter fun j ↦ M ≤ l[j]
  have hT : T.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁_M⟩⟩
  let L : Fin l.length := T.min' hT
  let R : Fin l.length := T.max' hT
  have hL_M : M ≤ l[L] := (Finset.mem_filter.mp (T.min'_mem hT)).2
  have hR_M : M ≤ l[R] := (Finset.mem_filter.mp (T.max'_mem hT)).2
  have hL_lt_i₀ : L < i₀ := by
    have hL_le : L ≤ j₁ := T.min'_le j₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁_M⟩)
    have hne : L ≠ i₀ := by
      intro heq
      have hpos_diff : 0 < waterLevelAt l i₀ - l[i₀] := (Finset.mem_filter.mp hi₀S).2
      have hL_eq : l[L] = l[i₀] := congrArg (fun x : Fin l.length ↦ l[x]) heq
      have hlvl_le : waterLevelAt l i₀ ≤ M := by
        change waterLevelAt l i₀ ≤ S.sup' hS (waterLevelAt l); rw [hi₀M]
      omega
    exact lt_of_le_of_ne (hL_le.trans hj₁_le) hne
  have hi₀_lt_R : i₀ < R := by
    have hR_ge : j₂ ≤ R := T.le_max' j₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₂_M⟩)
    have hne : i₀ ≠ R := by
      intro heq
      have hpos_diff : 0 < waterLevelAt l i₀ - l[i₀] := (Finset.mem_filter.mp hi₀S).2
      have hR_eq : l[R] = l[i₀] := congrArg (fun x : Fin l.length ↦ l[x]) heq.symm
      have hlvl_le : waterLevelAt l i₀ ≤ M := by
        change waterLevelAt l i₀ ≤ S.sup' hS (waterLevelAt l); rw [hi₀M]
      omega
    exact lt_of_le_of_ne (hj₂_ge.trans hR_ge) hne
  have hL_not_S : L ∉ S := by
    have hpL : prefixMaxAt l L ≤ l[L] := by
      refine foldl_max_le_of_forall' fun x hx ↦ ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [List.length_take, Nat.min_eq_left (by omega)] at hk
      rw [List.getElem_take]
      let k' : Fin l.length := ⟨k, by omega⟩
      rcases lt_or_eq_of_le (show k' ≤ L by simp [k', Fin.le_def]; omega) with hklt | hkeq
      · have hknot : k' ∉ T := fun hkT ↦ not_lt_of_ge (T.min'_le k' hkT) hklt
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hknot
        exact hknot.le.trans hL_M
      · have hkval : k = L.1 := congrArg Fin.val hkeq
        simp [hkval]
    intro hLS
    have hdiff : 0 < waterLevelAt l L - l[L] := (Finset.mem_filter.mp hLS).2
    have hle : waterLevelAt l L ≤ prefixMaxAt l L := min_le_left _ _
    omega
  have hR_not_S : R ∉ S := by
    have hsR : suffixMaxAt l R ≤ l[R] := by
      refine foldl_max_le_of_forall' fun x hx ↦ ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [List.length_drop] at hk
      rw [List.getElem_drop]
      let k' : Fin l.length := ⟨R.1 + k, by omega⟩
      rcases lt_or_eq_of_le (show R ≤ k' by simp [k', Fin.le_def]) with hkgt | hkeq
      · have hknot : k' ∉ T := fun hkT ↦ not_lt_of_ge (T.le_max' k' hkT) hkgt
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hknot
        exact hknot.le.trans hR_M
      · have hkval : R.1 = R.1 + k := congrArg Fin.val hkeq
        have hk0 : k = 0 := by omega
        simp [hk0]
    intro hRS
    have hdiff : 0 < waterLevelAt l R - l[R] := (Finset.mem_filter.mp hRS).2
    have hle : waterLevelAt l R ≤ suffixMaxAt l R := min_le_right _ _
    omega
  refine ⟨S, M, L, R, hS, hM_ge2, hL_lt_i₀.trans hi₀_lt_R, hL_not_S, hR_not_S, hL_M, hR_M,
    hw_eq, fun i hi ↦ ⟨le_waterLevelAt l i, Finset.le_sup' (waterLevelAt l) hi⟩, ?_⟩
  intro i hi hlvl_eq
  have hM_take : M ≤ prefixMaxAt l i := hlvl_eq ▸ min_le_left _ _
  have hM_drop : M ≤ suffixMaxAt l i := hlvl_eq ▸ min_le_right _ _
  obtain ⟨k₁, hk₁_le, hk₁_M⟩ := exists_le_of_le_foldl_max_take l i M hM_take
  obtain ⟨k₂, hk₂_ge, hk₂_M⟩ := exists_ge_of_le_foldl_max_drop l i M hM_drop
  have hL_le : L ≤ k₁ := T.min'_le k₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₁_M⟩)
  have hk₂_le : k₂ ≤ R := T.le_max' k₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₂_M⟩)
  have hneL : L ≠ i := fun heq ↦ hL_not_S (heq ▸ hi)
  have hneR : i ≠ R := fun heq ↦ hR_not_S (heq ▸ hi)
  exact ⟨lt_of_le_of_ne (hL_le.trans hk₁_le) hneL, lt_of_le_of_ne (hk₂_ge.trans hk₂_le) hneR⟩

private lemma waterCellsList_ge_six_imp {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x)
    (hsum : l.sum ≤ 9) (h6 : 6 ≤ waterCellsList l) :
    l = [3, 1, 1, 1, 3] := by
  obtain ⟨S, M, L, R, hS, hM_ge2, hL_lt_R, hL_not_S, hR_not_S, hL_M, hR_M, hw_eq, hS_bnd,
    hS_between⟩ := waterCellsList_exists_peaks hpos (by omega)
  let U : Finset (Fin l.length) := insert L (insert R S)
  have hL_not_RS : L ∉ insert R S := by
    simp [Finset.mem_insert, hL_lt_R.ne, hL_not_S]
  have hU_sum : ∑ i ∈ U, l[i] = l[L] + l[R] + ∑ i ∈ S, l[i] := by
    simp only [U, Finset.sum_insert hL_not_RS, Finset.sum_insert hR_not_S]
    omega
  have hU_card : U.card = S.card + 2 := by
    simp only [U, Finset.card_insert_of_notMem hL_not_RS, Finset.card_insert_of_notMem hR_not_S]
  have hU_le_sum : ∑ i ∈ U, l[i] ≤ l.sum := by
    rw [list_sum_eq_sum_fin]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ U)
  have hS_card_le_sum : S.card ≤ ∑ i ∈ S, l[i] := by
    calc S.card = ∑ _i ∈ S, 1 := by simp
      _ ≤ ∑ i ∈ S, l[i] :=
        Finset.sum_le_sum fun i _ ↦ hpos l[i] (List.getElem_mem i.isLt)
  have hlvl_sum : waterCellsList l + ∑ i ∈ S, l[i] ≤ S.card * M := by
    rw [hw_eq, ← Finset.sum_add_distrib]
    calc (∑ i ∈ S, (waterLevelAt l i - l[i] + l[i]))
        = ∑ i ∈ S, waterLevelAt l i :=
          Finset.sum_congr rfl fun i hi ↦ Nat.sub_add_cancel (hS_bnd i hi).1
      _ ≤ ∑ _i ∈ S, M := Finset.sum_le_sum fun i hi ↦ (hS_bnd i hi).2
      _ = S.card * M := by simp
  have hS_pos : 1 ≤ S.card := hS.card_pos
  have hM_le_4 : M ≤ 4 := by omega
  have hM_eq_3 : M = 3 := by
    rcases (by omega : M = 2 ∨ M = 3 ∨ M = 4) with rfl | rfl | rfl
    · omega
    · rfl
    · omega
  subst hM_eq_3
  have hS_card : S.card = 3 := by omega
  have hS_sum : ∑ i ∈ S, l[i] = 3 := by omega
  have hlL : l[L] = 3 := by omega
  have hlR : l[R] = 3 := by omega
  have hU_sum_eq : ∑ i ∈ U, l[i] = l.sum := by omega
  have hU_univ : U = Finset.univ := by
    have hsdiff := Finset.sum_sdiff (Finset.subset_univ U) (f := fun i : Fin l.length ↦ l[i])
    rw [← list_sum_eq_sum_fin, hU_sum_eq] at hsdiff
    have hz : ∑ i ∈ Finset.univ \ U, l[i] = 0 := by omega
    by_contra hne
    have hdiff_ne : (Finset.univ \ U).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hne
      ext i
      have hi : i ∉ Finset.univ \ U := by rw [hemp]; simp
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hi
      exact ⟨fun _ ↦ Finset.mem_univ i, fun _ ↦ hi⟩
    obtain ⟨j, hj⟩ := hdiff_ne
    have hj_pos : 0 < l[j] := hpos l[j] (List.getElem_mem j.isLt)
    have hle : l[j] ≤ ∑ i ∈ Finset.univ \ U, l[i] :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
    omega
  have hlen : l.length = 5 := by
    have hcard := congrArg Finset.card hU_univ
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hS_val : ∀ i ∈ S, l[i] = 1 := by
    intro i hi
    by_contra hne
    have hge2 : 2 ≤ l[i] := by
      have hp := hpos l[i] (List.getElem_mem i.isLt)
      omega
    have her := Finset.add_sum_erase S (fun j ↦ l[j]) hi
    have hrest : S.card - 1 ≤ ∑ j ∈ S.erase i, l[j] := by
      calc S.card - 1 = (S.erase i).card := (Finset.card_erase_of_mem hi).symm
        _ = ∑ _j ∈ S.erase i, 1 := by simp
        _ ≤ ∑ j ∈ S.erase i, l[j] :=
          Finset.sum_le_sum fun j _ ↦ hpos l[j] (List.getElem_mem j.isLt)
    omega
  have hS_lvl : ∀ i ∈ S, waterLevelAt l i = 3 := by
    intro i hi
    have hle3 : waterLevelAt l i ≤ 3 := (hS_bnd i hi).2
    by_contra hne
    have hlt3 : waterLevelAt l i ≤ 2 := by omega
    have hsum_lvl : 9 ≤ ∑ j ∈ S, waterLevelAt l j := by
      calc 9 ≤ waterCellsList l + ∑ j ∈ S, l[j] := by omega
        _ = ∑ j ∈ S, (waterLevelAt l j - l[j] + l[j]) := by
          rw [hw_eq, ← Finset.sum_add_distrib]
        _ = ∑ j ∈ S, waterLevelAt l j :=
          Finset.sum_congr rfl fun j hj ↦ Nat.sub_add_cancel (hS_bnd j hj).1
    have her := Finset.add_sum_erase S (waterLevelAt l) hi
    have hrest : ∑ j ∈ S.erase i, waterLevelAt l j ≤ 2 * 3 := by
      calc ∑ j ∈ S.erase i, waterLevelAt l j ≤ ∑ _j ∈ S.erase i, 3 :=
            Finset.sum_le_sum fun j hj ↦ (hS_bnd j (Finset.mem_of_mem_erase hj)).2
        _ = (S.erase i).card * 3 := by simp
        _ = 2 * 3 := by rw [Finset.card_erase_of_mem hi, hS_card]
    omega
  have hL0 : L.1 = 0 := by
    let z : Fin l.length := ⟨0, by omega⟩
    have hzU : z ∈ U := hU_univ ▸ Finset.mem_univ z
    rcases Finset.mem_insert.mp hzU with hzL | hzRS
    · exact congrArg Fin.val hzL.symm
    · rcases Finset.mem_insert.mp hzRS with hzR | hzS
      · have hlt : L.1 < z.1 := Fin.lt_def.mp (hL_lt_R.trans_eq hzR.symm)
        simp [z] at hlt
      · have hlt : L.1 < z.1 := (hS_between z hzS (hS_lvl z hzS)).1
        simp [z] at hlt
  have hR4 : R.1 = 4 := by
    let f : Fin l.length := ⟨4, by omega⟩
    have hfU : f ∈ U := hU_univ ▸ Finset.mem_univ f
    rcases Finset.mem_insert.mp hfU with hfL | hfRS
    · have := congrArg Fin.val hfL
      simp [f] at this
      omega
    · rcases Finset.mem_insert.mp hfRS with hfR | hfS
      · exact congrArg Fin.val hfR.symm
      · have hlt : f.1 < R.1 := (hS_between f hfS (hS_lvl f hfS)).2
        simp [f] at hlt
        omega
  have hmid : ∀ idx : Fin l.length, idx.1 = 1 ∨ idx.1 = 2 ∨ idx.1 = 3 → l[idx] = 1 := by
    intro idx hidx
    have hU : idx ∈ U := hU_univ ▸ Finset.mem_univ idx
    rcases Finset.mem_insert.mp hU with hL | hRS
    · have := congrArg Fin.val hL
      omega
    · rcases Finset.mem_insert.mp hRS with hR | hSmem
      · have := congrArg Fin.val hR
        omega
      · exact hS_val idx hSmem
  refine List.ext_getElem (by simpa using hlen) fun i hi1 hi2 ↦ ?_
  rcases i with _ | _ | _ | _ | _ | i
  · simpa [hL0] using hlL
  · exact hmid ⟨1, hi1⟩ (Or.inl rfl)
  · exact hmid ⟨2, hi1⟩ (Or.inr (Or.inl rfl))
  · exact hmid ⟨3, hi1⟩ (Or.inr (Or.inr rfl))
  · simpa [hR4] using hlR
  · omega

/-- Every composition of `n < 9` has strictly fewer than `6` water cells (`waterCells c < 6`). -/
theorem minimal_six_waterCells_all_comp :
    ∀ n < 9, ∀ c : Composition n, waterCells c < 6 := by
  intro n hn c
  by_contra h6
  rw [not_lt, waterCells_def] at h6
  have hl := waterCellsList_ge_six_imp (fun x hx ↦ c.one_le_blocks hx)
    (by rw [c.blocks_sum]; omega) h6
  have hsum := c.blocks_sum
  rw [hl] at hsum
  simp at hsum
  omega

/-- `(3, 1, 1, 1, 3)` is the unique composition of `9` with `6` water cells. -/
theorem waterCells_nine_eq_six_unique (c : Composition 9) (hc : waterCells c = 6) :
    c = ⟨[3, 1, 1, 1, 3], by decide, by decide⟩ := by
  apply Composition.ext
  exact waterCellsList_ge_six_imp (fun x hx ↦ c.one_le_blocks hx)
    (by rw [c.blocks_sum]) (by rw [← waterCells_def, hc])

end Papers.arxiv_2412_11528
