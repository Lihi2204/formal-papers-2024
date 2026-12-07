module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Partida, "Shifted and Threshold
   Matroids", arXiv:2408.07810 (v2), https://arxiv.org/abs/2408.07810v2, DOI:
   https://doi.org/10.1016/j.dam.2025.08.038. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.ComponentwiseOrder
public import PaperLib.Combinatorics.Matroid.Threshold
public import Papers.arxiv_2408_07810.BlockDecomposition
public import Papers.arxiv_2408_07810.GapAndColoopShifts

import Papers.arxiv_2408_07810.UniformAsummability

/-!
# Non-Thresholdness of Four-Block and Wide Three-Block Shifted Matroids

Formalizes the two non-thresholdness propositions from Section 5 of Ethan Partida, *Shifted and
threshold matroids* (`arXiv:2408.07810v2`, `submission.tex`,
L559–636), together with both concrete running examples, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2408_07810.prop_fourBlocks_not_isUniformAsummable_two`
- `Papers.arxiv_2408_07810.prop_fourBlocks_not_isThreshold`
- `Papers.arxiv_2408_07810.example_fourBlocks_18`
- `Papers.arxiv_2408_07810.prop_threeBlocks_not_isUniformAsummable_two`
- `Papers.arxiv_2408_07810.prop_threeBlocks_not_isThreshold`
- `Papers.arxiv_2408_07810.example_threeBlocks_12`

## Source correspondence

- Theorem C(i) (`submission.tex` L559–595):
  `prop_fourBlocks_not_isUniformAsummable_two`, `prop_fourBlocks_not_isThreshold`,
  `example_fourBlocks_18`.
- Theorem C(iii.b) (`submission.tex` L599–636):
  `prop_threeBlocks_not_isUniformAsummable_two`, `prop_threeBlocks_not_isThreshold`,
  `example_threeBlocks_12`.
-/

public section

namespace Papers.arxiv_2408_07810

open Matroid

/-! ### Shared Multiset and Block-Prefix Helpers -/

private lemma mem_foldr_union_iff {α : Type*} [DecidableEq α] {L : List (Finset α)} {x : α} :
    x ∈ L.foldr (· ∪ ·) (∅ : Finset α) ↔ ∃ B ∈ L, x ∈ B := by
  induction L <;> simp [*]

private lemma card_foldr_union_of_pairwise_disjoint {α : Type*} [DecidableEq α]
    {L : List (Finset α)} (hd : L.Pairwise Disjoint) :
    (L.foldr (· ∪ ·) (∅ : Finset α)).card = (L.map Finset.card).sum := by
  induction L with
  | nil => simp
  | cons B L ih =>
    obtain ⟨hBL, hdL⟩ := List.pairwise_cons.mp hd
    have hdisj : Disjoint B (L.foldr (· ∪ ·) (∅ : Finset α)) := Finset.disjoint_left.mpr
      fun _ hxB hxU ↦ let ⟨_, hB'L, hxB'⟩ := mem_foldr_union_iff.mp hxU
      Finset.disjoint_left.mp (hBL _ hB'L) hxB hxB'
    change (B ∪ L.foldr (· ∪ ·) (∅ : Finset α)).card = B.card + (L.map Finset.card).sum
    rw [Finset.card_union_of_disjoint hdisj, ih hdL]

private lemma foldr_union_append {α : Type*} [DecidableEq α] (L₁ L₂ : List (Finset α)) :
    (L₁ ++ L₂).foldr (· ∪ ·) ∅ = L₁.foldr (· ∪ ·) ∅ ∪ L₂.foldr (· ∪ ·) ∅ := by
  induction L₁ with
  | nil => simp
  | cons a L ih => simp [ih, Finset.union_assoc]

private lemma union_take_blocks_blockSuffix {n : ℕ} (T : Finset (Fin n)) (m : ℕ) :
    ((blocks T).take m).foldr (· ∪ ·) ∅ ∪ blockSuffix T m = T := by
  rw [blockSuffix_def, ← foldr_union_append, List.take_append_drop, foldr_union_blocks]

private lemma disjoint_take_blocks_blockSuffix {n : ℕ} (T : Finset (Fin n)) (m : ℕ) :
    Disjoint (((blocks T).take m).foldr (· ∪ ·) ∅) (blockSuffix T m) := by
  rw [blockSuffix_def, Finset.disjoint_left]
  intro x hx1 hx2
  rw [mem_foldr_union_iff] at hx1 hx2
  obtain ⟨B₁, hB₁, hxB₁⟩ := hx1; obtain ⟨B₂, hB₂, hxB₂⟩ := hx2
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hB₁
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hB₂
  rw [List.length_take] at hi; rw [List.length_drop] at hj
  simp only [List.getElem_take, List.getElem_drop] at hxB₁ hxB₂
  have hij : i < m + j := by omega
  have hlt := val_add_one_lt_of_lt_blocks hij (by omega) hxB₁ hxB₂
  omega

private lemma zero_lt_min'_of_zero_notMem {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (h0 : (0 : Fin n) ∉ T) {r : ℕ} (hr : r < (blocks T).length) :
    0 < (((blocks T)[r]'hr).min' (getElem_blocks_nonempty r hr)).val :=
  Nat.pos_of_ne_zero fun h ↦ h0 (getElem_blocks_subset r hr
    ((Fin.ext (by simp [h]) : ((blocks T)[r]'hr).min' (getElem_blocks_nonempty r hr) = 0) ▸
      Finset.min'_mem _ _))

private lemma take_one_eq {α : Type*} {L : List α} (h : 0 < L.length) :
    L.take 1 = [L[0]'h] := by
  cases L with
  | nil => simp at h
  | cons _ _ => rfl

private lemma take_two_eq {α : Type*} {L : List α} (h : 1 < L.length) :
    L.take 2 = [L[0]'(by omega), L[1]'h] := by
  rcases L with _ | ⟨_, _ | ⟨_, _⟩⟩
  · simp at h
  · simp at h
  · rfl

private lemma filter_le_max'_blocks_eq {n : ℕ} {T : Finset (Fin n)} {r : ℕ}
    (hr : r < (blocks T).length) :
    let b := ((blocks T)[r]'hr).max' (getElem_blocks_nonempty r hr)
    T.filter (· ≤ b) = ((blocks T).take (r + 1)).foldr (· ∪ ·) ∅ := by
  intro b
  ext z
  simp only [Finset.mem_filter, mem_foldr_union_iff]
  constructor
  · rintro ⟨hzT, hzb⟩
    obtain ⟨j, hj, hzB⟩ := mem_blocks_index_of_mem hzT
    have hjr : j ≤ r := by
      by_contra hlt; push Not at hlt
      have hsep := val_add_one_lt_of_lt_blocks hlt hj
        (Finset.max'_mem ((blocks T)[r]'hr) (getElem_blocks_nonempty r hr)) hzB
      have := Fin.le_def.mp hzb
      omega
    have hj_take : j < ((blocks T).take (r + 1)).length := by
      rw [List.length_take]; omega
    exact ⟨(blocks T)[j], List.mem_iff_getElem.mpr ⟨j, hj_take, by simp [List.getElem_take]⟩, hzB⟩
  · rintro ⟨B, hB, hzB⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hB
    rw [List.length_take] at hj
    simp only [List.getElem_take] at hzB ⊢
    have hjT : j < (blocks T).length := by omega
    refine ⟨getElem_blocks_subset j hjT hzB, ?_⟩
    rcases eq_or_lt_of_le (show j ≤ r by omega) with rfl | hlt
    · exact Finset.le_max' _ z hzB
    · have hsep := val_add_one_lt_of_lt_blocks hlt hr hzB
        (Finset.max'_mem ((blocks T)[r]'hr) (getElem_blocks_nonempty r hr))
      exact Fin.le_def.mpr (by omega)

private lemma card_filter_le_max'_blocks {n : ℕ} {T : Finset (Fin n)} {r : ℕ}
    (hr : r < (blocks T).length) :
    (T.filter (· ≤ ((blocks T)[r]'hr).max' (getElem_blocks_nonempty r hr))).card =
      (((blocks T).take (r + 1)).map Finset.card).sum := by
  rw [filter_le_max'_blocks_eq hr, card_foldr_union_of_pairwise_disjoint
    (List.Pairwise.take (pairwise_disjoint_blocks T))]

private lemma insert_insert_erase_erase_val {α : Type*} [DecidableEq α] {S : Finset α}
    {a b c d : α} (hcS : c ∈ S) (hdS : d ∈ S) (hcd : c ≠ d) (haS : a ∉ S) (hbS : b ∉ S)
    (hab : a ≠ b) :
    (insert a (insert b ((S.erase c).erase d))).val = {a} + {b} + ((S.erase c).erase d).val ∧
      S.val = {c} + {d} + ((S.erase c).erase d).val ∧
      (insert a (insert b ((S.erase c).erase d))).card = S.card := by
  have h1 : b ∉ (S.erase c).erase d := fun h ↦
    hbS (Finset.erase_subset c S (Finset.erase_subset d _ h))
  have h2 : a ∉ insert b ((S.erase c).erase d) := fun h ↦ by
    rcases Finset.mem_insert.mp h with rfl | hm
    · exact hab rfl
    · exact haS (Finset.erase_subset c S (Finset.erase_subset d _ hm))
  have hd_er : d ∈ S.erase c := Finset.mem_erase.mpr ⟨hcd.symm, hdS⟩
  have hv1 : (insert a (insert b ((S.erase c).erase d))).val =
      {a} + {b} + ((S.erase c).erase d).val := by
    rw [Finset.insert_val_of_notMem h2, Finset.insert_val_of_notMem h1,
      ← Multiset.singleton_add, ← Multiset.singleton_add, add_assoc]
  have hv2 : S.val = {c} + {d} + ((S.erase c).erase d).val := by
    conv_lhs => rw [← Finset.insert_erase hcS, ← Finset.insert_erase hd_er]
    rw [Finset.insert_val_of_notMem (fun h ↦ (Finset.mem_insert.mp h).elim
          (fun heq ↦ hcd heq) (fun h' ↦ Finset.notMem_erase c S (Finset.erase_subset d _ h'))),
      Finset.insert_val_of_notMem (Finset.notMem_erase d _),
      ← Multiset.singleton_add, ← Multiset.singleton_add, add_assoc]
  have hcard : (insert a (insert b ((S.erase c).erase d))).card = S.card := by
    rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1,
      Finset.card_erase_of_mem hd_er, Finset.card_erase_of_mem hcS]
    have h2' : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨c, hcS, d, hdS, hcd⟩
    omega
  exact ⟨hv1, hv2, hcard⟩

private lemma compLe_four_singletons {α : Type*} [LinearOrder α] {y₁ y₂ y₃ y₄ x₁ x₂ x₃ x₄ : α}
    (h1 : y₁ ≤ x₁) (h2 : y₂ ≤ x₂) (h3 : y₃ ≤ x₃) (h4 : y₄ ≤ x₄) :
    ({y₁} + {y₂} + {y₃} + {y₄} : Multiset α).CompLe ({x₁} + {x₂} + {x₃} + {x₄}) :=
  (((Multiset.compLe_singleton_iff.mpr h1).add (Multiset.compLe_singleton_iff.mpr h2)).add
    (Multiset.compLe_singleton_iff.mpr h3)).add (Multiset.compLe_singleton_iff.mpr h4)

/-! ### Proposition: Four or More Blocks -/

private lemma blockSuffix_three_bound {n : ℕ} {T : Finset (Fin n)} (hlen : 4 ≤ (blocks T).length) :
    let x₄ := ((blocks T)[3]'(by omega)).min' (getElem_blocks_nonempty 3 (by omega))
    1 ≤ (blockSuffix T 3).card ∧ x₄.val + (blockSuffix T 3).card ≤ n := by
  intro x₄
  have hB3_sub : (blocks T)[3]'(by omega) ⊆ blockSuffix T 3 := fun z hz ↦ by
    rw [blockSuffix_def, mem_foldr_union_iff]
    refine ⟨(blocks T)[3]'(by omega),
      List.mem_iff_getElem.mpr ⟨0, by rw [List.length_drop]; omega, by simp [List.getElem_drop]⟩,
      hz⟩
  have h1 : 1 ≤ (blockSuffix T 3).card :=
    Finset.card_pos.mpr ⟨x₄, hB3_sub (Finset.min'_mem _ _)⟩
  have hsub_Ici : blockSuffix T 3 ⊆ Finset.Ici x₄ := fun z hz ↦ by
    rw [blockSuffix_eq_filter_ge_min' T (by omega), Finset.mem_filter] at hz
    exact Finset.mem_Ici.mpr hz.2
  have hcard_Ici : (Finset.Ici x₄).card = n - x₄.val := by
    have hlt := x₄.isLt
    let last : Fin n := ⟨n - 1, by omega⟩
    have hEq : Finset.Ici x₄ = Finset.Icc x₄ last := by
      ext y; simp only [Finset.mem_Ici, Finset.mem_Icc, Fin.le_def]
      have := y.isLt; dsimp [last]; omega
    rw [hEq, Fin.card_Icc]; dsimp [last]; omega
  have hle := (Finset.card_le_card hsub_Ici).trans_eq hcard_Ici
  have := x₄.isLt
  exact ⟨h1, by omega⟩

private lemma fourBlocks_shifted_galeLe {n : ℕ} {T : Finset (Fin n)}
    (hlen : 4 ≤ (blocks T).length) :
    let Tpref := ((blocks T).take 3).foldr (· ∪ ·) ∅
    let x₄ := ((blocks T)[3]'(by omega)).min' (getElem_blocks_nonempty 3 (by omega))
    let m₄ := (blockSuffix T 3).card
    have hm₄ := blockSuffix_three_bound hlen
    let b₃' : Fin n := ⟨x₄.val + m₄ - 1, by omega⟩
    let B₃' := Finset.Icc x₄ b₃'
    let T' := Tpref ∪ B₃'
    Disjoint Tpref B₃' ∧ T'.card = T.card ∧ T'.GaleLe T := by
  intro Tpref x₄ m₄ hm₄ b₃' B₃' T'
  have hm₄_1 : 1 ≤ m₄ := hm₄.1
  have hm₄_2 : x₄.val + m₄ ≤ n := hm₄.2
  have hb₃'_val : b₃'.val = x₄.val + m₄ - 1 := rfl
  have hB3_card : B₃'.card = m₄ := by
    rw [Fin.card_Icc, hb₃'_val]; omega
  have hx4_le_b3 : x₄ ≤ b₃' := Fin.le_def.mpr (by omega)
  have hdisj_T' : Disjoint Tpref B₃' := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
    rw [mem_foldr_union_iff] at hz1; obtain ⟨B, hB, hzB⟩ := hz1
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hB
    rw [List.length_take] at hj
    simp only [List.getElem_take] at hzB
    have hlt := val_add_one_lt_of_lt_blocks (show j < 3 by omega) (by omega)
      hzB (Finset.min'_mem _ (getElem_blocks_nonempty 3 (by omega)))
    have := Fin.le_def.mp (Finset.mem_Icc.mp hz2).1
    omega
  have hcard_eq : T'.card = T.card := by
    rw [Finset.card_union_of_disjoint hdisj_T', hB3_card,
      ← Finset.card_union_of_disjoint (disjoint_take_blocks_blockSuffix T 3),
      union_take_blocks_blockSuffix]
  refine ⟨hdisj_T', hcard_eq, (Finset.galeLe_iff_card_filter_le T' T).mpr ⟨hcard_eq, fun z ↦ ?_⟩⟩
  have hT_eq : T = Tpref ∪ blockSuffix T 3 := (union_take_blocks_blockSuffix T 3).symm
  have hdisj_T := disjoint_take_blocks_blockSuffix T 3
  have hflt_T : (T.filter (· ≤ z)).card =
      (Tpref.filter (· ≤ z)).card + ((blockSuffix T 3).filter (· ≤ z)).card := by
    conv_lhs => rw [hT_eq, Finset.filter_union]
    exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_T)
  have hflt_T' : (T'.filter (· ≤ z)).card =
      (Tpref.filter (· ≤ z)).card + (B₃'.filter (· ≤ z)).card := by
    change ((Tpref ∪ B₃').filter (· ≤ z)).card = _
    rw [Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_T')]
  rw [hflt_T, hflt_T']
  refine Nat.add_le_add_left ?_ _
  rcases lt_or_ge z x₄ with hzx | hxz
  · have hS_emp : (blockSuffix T 3).filter (· ≤ z) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun y hy hyz ↦ by
        rw [blockSuffix_eq_filter_ge_min' T (by omega)] at hy
        exact not_lt_of_ge ((Finset.mem_filter.mp hy).2.trans hyz) hzx
    rw [hS_emp, Finset.card_empty]; exact Nat.zero_le _
  · rcases le_or_gt b₃' z with hbz | hzb
    · have hB_all : B₃'.filter (· ≤ z) = B₃' :=
        Finset.filter_true_of_mem fun y hy ↦ (Finset.mem_Icc.mp hy).2.trans hbz
      rw [hB_all, hB3_card]
      exact Finset.card_filter_le _ _
    · have hB_eq : B₃'.filter (· ≤ z) = Finset.Icc x₄ z := by
        ext y; simp only [B₃', Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hzb.le⟩, h2⟩⟩
      have hS_sub : (blockSuffix T 3).filter (· ≤ z) ⊆ Finset.Icc x₄ z := fun y hy ↦ by
        have hy' := Finset.mem_filter.mp hy
        rw [blockSuffix_eq_filter_ge_min' T (by omega)] at hy'
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hy'.1).2, hy'.2⟩
      rw [hB_eq]
      exact Finset.card_le_card hS_sub

/-- **Non-2-uniform-asummability for `≥ 4` blocks**. -/
theorem prop_fourBlocks_not_isUniformAsummable_two {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (h0 : (0 : Fin n) ∉ T) (hlen : 4 ≤ (blocks T).length) :
    ¬ (Matroid.lowerSchubertMatroid T).IsUniformAsummable 2 := by
  have hB0 := getElem_blocks_nonempty 0 (by omega : 0 < (blocks T).length)
  have hB1 := getElem_blocks_nonempty 1 (by omega : 1 < (blocks T).length)
  have hB2 := getElem_blocks_nonempty 2 (by omega : 2 < (blocks T).length)
  have hB3 := getElem_blocks_nonempty 3 (by omega : 3 < (blocks T).length)
  let B₀ := (blocks T)[0]'(by omega); let B₁ := (blocks T)[1]'(by omega)
  let B₂ := (blocks T)[2]'(by omega); let B₃ := (blocks T)[3]'(by omega)
  let x₁ := B₀.min' hB0; let b₀ := B₀.max' hB0
  let x₂ := B₁.min' hB1; let b₁ := B₁.max' hB1
  let x₃ := B₂.min' hB2; let b₂ := B₂.max' hB2
  let x₄ := B₃.min' hB3
  have hx1_pos : 0 < x₁.val := zero_lt_min'_of_zero_notMem h0 (by omega)
  have h01 : b₀.val + 1 < x₂.val := max'_getElem_blocks_add_one_lt_min'_succ (by omega) hB0 hB1
  have h12 : b₁.val + 1 < x₃.val := max'_getElem_blocks_add_one_lt_min'_succ (by omega) hB1 hB2
  have h23 : b₂.val + 1 < x₄.val := max'_getElem_blocks_add_one_lt_min'_succ (by omega) hB2 hB3
  have hxb0 : x₁.val ≤ b₀.val := Fin.le_def.mp (Finset.min'_le _ _ (Finset.max'_mem _ hB0))
  have hxb1 : x₂.val ≤ b₁.val := Fin.le_def.mp (Finset.min'_le _ _ (Finset.max'_mem _ hB1))
  have hxb2 : x₃.val ≤ b₂.val := Fin.le_def.mp (Finset.min'_le _ _ (Finset.max'_mem _ hB2))
  let y₁ : Fin n := ⟨x₁.val - 1, by have := x₁.isLt; omega⟩
  let y₂ : Fin n := ⟨x₂.val - 1, by have := x₂.isLt; omega⟩
  let y₃ : Fin n := ⟨x₃.val - 1, by have := x₃.isLt; omega⟩
  let y₄ : Fin n := ⟨x₄.val - 1, by have := x₄.isLt; omega⟩
  let Tpref := ((blocks T).take 3).foldr (· ∪ ·) ∅
  have hm₄ := blockSuffix_three_bound hlen
  let m₄ := (blockSuffix T 3).card
  have hm₄_1 : 1 ≤ m₄ := hm₄.1
  have hm₄_2 : x₄.val + m₄ ≤ n := hm₄.2
  let b₃' : Fin n := ⟨x₄.val + m₄ - 1, by omega⟩
  have hb₃'_val : b₃'.val = x₄.val + m₄ - 1 := rfl
  let B₃' := Finset.Icc x₄ b₃'
  let T' := Tpref ∪ B₃'
  obtain ⟨hdisj_T', hcard_T', hT'T⟩ := fourBlocks_shifted_galeLe hlen
  have hB0_mem : B₀ ∈ (blocks T).take 3 :=
    List.mem_iff_getElem.mpr ⟨0, by rw [List.length_take]; omega, by simp [B₀]⟩
  have hB1_mem : B₁ ∈ (blocks T).take 3 :=
    List.mem_iff_getElem.mpr ⟨1, by rw [List.length_take]; omega, by simp [B₁]⟩
  have hB2_mem : B₂ ∈ (blocks T).take 3 :=
    List.mem_iff_getElem.mpr ⟨2, by rw [List.length_take]; omega, by simp [B₂]⟩
  have hB0_sub : B₀ ⊆ Tpref := fun z hz ↦ mem_foldr_union_iff.mpr ⟨B₀, hB0_mem, hz⟩
  have hB1_sub : B₁ ⊆ Tpref := fun z hz ↦ mem_foldr_union_iff.mpr ⟨B₁, hB1_mem, hz⟩
  have hB2_sub : B₂ ⊆ Tpref := fun z hz ↦ mem_foldr_union_iff.mpr ⟨B₂, hB2_mem, hz⟩
  have hx1_T' : x₁ ∈ T' := Finset.mem_union_left _ (hB0_sub (Finset.min'_mem _ hB0))
  have hx2_T' : x₂ ∈ T' := Finset.mem_union_left _ (hB1_sub (Finset.min'_mem _ hB1))
  have hx3_T' : x₃ ∈ T' := Finset.mem_union_left _ (hB2_sub (Finset.min'_mem _ hB2))
  have hx4_T' : x₄ ∈ T' := Finset.mem_union_right _
    (Finset.mem_Icc.mpr ⟨le_rfl, Fin.le_def.mpr (by omega)⟩)
  have hTpref_mem : ∀ z ∈ Tpref, z ∈ B₀ ∨ z ∈ B₁ ∨ z ∈ B₂ := fun z hz ↦ by
    rw [mem_foldr_union_iff] at hz; obtain ⟨B, hB, hzB⟩ := hz
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hB
    rw [List.length_take] at hj; simp only [List.getElem_take] at hzB
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    exacts [Or.inl hzB, Or.inr (Or.inl hzB), Or.inr (Or.inr hzB)]
  have hB0_bd : ∀ z ∈ B₀, x₁.val ≤ z.val ∧ z.val ≤ b₀.val := fun z hz ↦
    ⟨Fin.le_def.mp (Finset.min'_le _ z hz), Fin.le_def.mp (Finset.le_max' _ z hz)⟩
  have hB1_bd : ∀ z ∈ B₁, x₂.val ≤ z.val ∧ z.val ≤ b₁.val := fun z hz ↦
    ⟨Fin.le_def.mp (Finset.min'_le _ z hz), Fin.le_def.mp (Finset.le_max' _ z hz)⟩
  have hB2_bd : ∀ z ∈ B₂, x₃.val ≤ z.val ∧ z.val ≤ b₂.val := fun z hz ↦
    ⟨Fin.le_def.mp (Finset.min'_le _ z hz), Fin.le_def.mp (Finset.le_max' _ z hz)⟩
  have hB3'_bd : ∀ z ∈ B₃', x₄.val ≤ z.val := fun z hz ↦
    Fin.le_def.mp (Finset.mem_Icc.mp hz).1
  have hy_not : ∀ {y : Fin n},
      (∀ z ∈ B₀, y ≠ z) → (∀ z ∈ B₁, y ≠ z) → (∀ z ∈ B₂, y ≠ z) → (∀ z ∈ B₃', y ≠ z) →
      y ∉ T' := fun h0' h1' h2' h3' hm ↦ by
    rcases Finset.mem_union.mp hm with hm | hm
    · rcases hTpref_mem _ hm with h | h | h
      exacts [h0' _ h rfl, h1' _ h rfl, h2' _ h rfl]
    · exact h3' _ hm rfl
  have hy1_not : y₁ ∉ T' := hy_not
    (fun z hz h ↦ by have := (hB0_bd z hz).1; have := congrArg Fin.val h; dsimp [y₁] at *; omega)
    (fun z hz h ↦ by have := (hB1_bd z hz).1; have := congrArg Fin.val h; dsimp [y₁] at *; omega)
    (fun z hz h ↦ by have := (hB2_bd z hz).1; have := congrArg Fin.val h; dsimp [y₁] at *; omega)
    (fun z hz h ↦ by have := hB3'_bd z hz; have := congrArg Fin.val h; dsimp [y₁] at *; omega)
  have hy2_not : y₂ ∉ T' := hy_not
    (fun z hz h ↦ by have := (hB0_bd z hz).2; have := congrArg Fin.val h; dsimp [y₂] at *; omega)
    (fun z hz h ↦ by have := (hB1_bd z hz).1; have := congrArg Fin.val h; dsimp [y₂] at *; omega)
    (fun z hz h ↦ by have := (hB2_bd z hz).1; have := congrArg Fin.val h; dsimp [y₂] at *; omega)
    (fun z hz h ↦ by have := hB3'_bd z hz; have := congrArg Fin.val h; dsimp [y₂] at *; omega)
  have hy3_not : y₃ ∉ T' := hy_not
    (fun z hz h ↦ by have := (hB0_bd z hz).2; have := congrArg Fin.val h; dsimp [y₃] at *; omega)
    (fun z hz h ↦ by have := (hB1_bd z hz).2; have := congrArg Fin.val h; dsimp [y₃] at *; omega)
    (fun z hz h ↦ by have := (hB2_bd z hz).1; have := congrArg Fin.val h; dsimp [y₃] at *; omega)
    (fun z hz h ↦ by have := hB3'_bd z hz; have := congrArg Fin.val h; dsimp [y₃] at *; omega)
  have hy4_not : y₄ ∉ T' := hy_not
    (fun z hz h ↦ by have := (hB0_bd z hz).2; have := congrArg Fin.val h; dsimp [y₄] at *; omega)
    (fun z hz h ↦ by have := (hB1_bd z hz).2; have := congrArg Fin.val h; dsimp [y₄] at *; omega)
    (fun z hz h ↦ by have := (hB2_bd z hz).2; have := congrArg Fin.val h; dsimp [y₄] at *; omega)
    (fun z hz h ↦ by have := hB3'_bd z hz; have := congrArg Fin.val h; dsimp [y₄] at *; omega)
  let D₁ := insert y₁ (insert y₄ ((T'.erase x₂).erase x₃))
  let D₂ := insert y₂ (insert y₃ ((T'.erase x₁).erase x₄))
  obtain ⟨hvD1, hvT1, hcD1⟩ := insert_insert_erase_erase_val hx2_T' hx3_T'
    (Fin.ne_of_val_ne (by omega)) hy1_not hy4_not (Fin.ne_of_val_ne (by dsimp [y₁, y₄]; omega))
  obtain ⟨hvD2, hvT2, hcD2⟩ := insert_insert_erase_erase_val hx1_T' hx4_T'
    (Fin.ne_of_val_ne (by omega)) hy2_not hy3_not (Fin.ne_of_val_ne (by dsimp [y₂, y₃]; omega))
  have hD2_not : ¬ D₂.GaleLe T := by
    rw [Finset.galeLe_iff_card_filter_le]; rintro ⟨_, hle⟩
    have hflt_D2 : D₂.filter (· ≤ b₀) = B₀.erase x₁ := by
      ext z; simp only [D₂, T', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_union]
      constructor
      · rintro ⟨rfl | rfl | ⟨hz4, hz1, hzT'⟩, hzb⟩
        · have := Fin.le_def.mp hzb; dsimp [y₂] at this; omega
        · have := Fin.le_def.mp hzb; dsimp [y₃] at this; omega
        · rcases hzT' with hzT' | hzB3'
          · rcases hTpref_mem z hzT' with hz0 | hz1' | hz2'
            · exact ⟨hz1, hz0⟩
            · have := (hB1_bd z hz1').1; have := Fin.le_def.mp hzb; omega
            · have := (hB2_bd z hz2').1; have := Fin.le_def.mp hzb; omega
          · have := hB3'_bd z hzB3'; have := Fin.le_def.mp hzb; omega
      · rintro ⟨hz1, hz0⟩
        exact ⟨Or.inr (Or.inr ⟨Fin.ne_of_val_ne (by have := (hB0_bd z hz0).2; omega),
          hz1, Or.inl (hB0_sub hz0)⟩), Finset.le_max' B₀ z hz0⟩
    have hT_b0 : (T.filter (· ≤ b₀)).card = B₀.card := by
      rw [card_filter_le_max'_blocks (by omega : 0 < (blocks T).length),
        take_one_eq (by omega)]; simp [B₀]
    have hD2_b0 := hle b₀
    rw [hT_b0, hflt_D2] at hD2_b0
    exact absurd hD2_b0 (not_le_of_gt (Finset.card_erase_lt_of_mem (Finset.min'_mem B₀ hB0)))
  have hD1_not : ¬ D₁.GaleLe T := by
    rw [Finset.galeLe_iff_card_filter_le]; rintro ⟨_, hle⟩
    have hflt_D1 : D₁.filter (· ≤ b₂) = insert y₁ ((Tpref.erase x₂).erase x₃) := by
      ext z; simp only [D₁, T', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_union]
      constructor
      · rintro ⟨rfl | rfl | ⟨hz3, hz2, hzT'⟩, hzb⟩
        · exact Or.inl rfl
        · have := Fin.le_def.mp hzb; dsimp [y₄] at this; omega
        · rcases hzT' with hzT' | hzB3'
          · exact Or.inr ⟨hz3, hz2, hzT'⟩
          · have := hB3'_bd z hzB3'; have := Fin.le_def.mp hzb; omega
      · rintro (rfl | ⟨hz3, hz2, hzT'⟩)
        · exact ⟨Or.inl rfl, Fin.le_def.mpr (by dsimp [y₁]; omega)⟩
        · refine ⟨Or.inr (Or.inr ⟨hz3, hz2, Or.inl hzT'⟩), Fin.le_def.mpr ?_⟩
          rcases hTpref_mem z hzT' with hz0 | hz1 | hz2'
          · have := (hB0_bd z hz0).2; omega
          · have := (hB1_bd z hz1).2; omega
          · exact (hB2_bd z hz2').2
    have hT_b2 : (T.filter (· ≤ b₂)).card = Tpref.card := by
      rw [filter_le_max'_blocks_eq (by omega : 2 < (blocks T).length)]
    have hy1_not_Tpref : y₁ ∉ Tpref := fun hm ↦ hy1_not (Finset.mem_union_left B₃' hm)
    have hx2_Tpref : x₂ ∈ Tpref := hB1_sub (Finset.min'_mem B₁ hB1)
    have hx3_Tpref : x₃ ∈ Tpref := hB2_sub (Finset.min'_mem B₂ hB2)
    have h23_ne : x₂ ≠ x₃ := Fin.ne_of_val_ne (by omega)
    have hc_eq : (insert y₁ ((Tpref.erase x₂).erase x₃)).card = Tpref.card - 1 := by
      have hnot_y1 : y₁ ∉ (Tpref.erase x₂).erase x₃ := fun h ↦
        hy1_not_Tpref (Finset.erase_subset x₂ Tpref (Finset.erase_subset x₃ _ h))
      rw [Finset.card_insert_of_notMem hnot_y1,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h23_ne.symm, hx3_Tpref⟩),
        Finset.card_erase_of_mem hx2_Tpref]
      have : 2 ≤ Tpref.card := Finset.one_lt_card.mpr ⟨x₂, hx2_Tpref, x₃, hx3_Tpref, h23_ne⟩
      omega
    have hD1_b2 := hle b₂
    rw [hT_b2, hflt_D1, hc_eq] at hD1_b2
    have : 2 ≤ Tpref.card := Finset.one_lt_card.mpr ⟨x₂, hx2_Tpref, x₃, hx3_Tpref, h23_ne⟩
    omega
  have hcomp_T' : Multiset.CompLe (D₁.val + D₂.val) (T'.val + T'.val) := by
    have hsing : ({y₁} + {y₂} + {y₃} + {y₄} : Multiset (Fin n)).CompLe
        ({x₁} + {x₂} + {x₃} + {x₄}) :=
      compLe_four_singletons (Fin.le_def.mpr (by dsimp [y₁]; omega))
        (Fin.le_def.mpr (by dsimp [y₂]; omega)) (Fin.le_def.mpr (by dsimp [y₃]; omega))
        (Fin.le_def.mpr (by dsimp [y₄]; omega))
    have hsum1 : D₁.val + D₂.val = ({y₁} + {y₂} + {y₃} + {y₄}) +
        (((T'.erase x₂).erase x₃).val + ((T'.erase x₁).erase x₄).val) := by
      rw [hvD1, hvD2]; ac_rfl
    have hsum2 : T'.val + T'.val = ({x₁} + {x₂} + {x₃} + {x₄}) +
        (((T'.erase x₂).erase x₃).val + ((T'.erase x₁).erase x₄).val) := by
      nth_rw 1 [hvT1]; nth_rw 1 [hvT2]; ac_rfl
    rw [hsum1, hsum2]
    exact hsing.add (Multiset.CompLe.refl _)
  have hcomp_T : (∑ r : Fin 2, ((![D₁, D₂] : Fin 2 → Finset (Fin n)) r).val).CompLe
      (2 • T.val) := by
    rw [Fin.sum_univ_two, two_nsmul]
    exact hcomp_T'.trans
      (((Finset.val_compLe_iff_galeLe _ _).mpr hT'T).add
        ((Finset.val_compLe_iff_galeLe _ _).mpr hT'T))
  rw [lowerSchubertMatroid_isUniformAsummable_iff]
  push Not
  refine ⟨![D₁, D₂], fun r ↦ ?_, hcomp_T⟩
  fin_cases r
  · exact ⟨hcD1.trans hcard_T', hD1_not⟩
  · exact ⟨hcD2.trans hcard_T', hD2_not⟩

/-- **Non-thresholdness for `≥ 4` blocks**: any coloopless lower Schubert
matroid whose defining basis has at least `4` blocks is not threshold. -/
theorem prop_fourBlocks_not_isThreshold {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (h0 : (0 : Fin n) ∉ T) (hlen : 4 ≤ (blocks T).length) :
    ¬ (Matroid.lowerSchubertMatroid T).IsThreshold := fun hM ↦
  prop_fourBlocks_not_isUniformAsummable_two h0 hlen (hM.isUniformAsummable (by decide))

/-- Worked `4+`-block example (`submission.tex` L564–595):
`T = {1,2,3,6,7,8,10,11,13,15,17} ⊆ Fin 18` has `6` blocks, shifts to `4`-block `T' ≤ T`,
witnesses non-`2`-uniform-asummability via `D₁, D₂`, and is neither `2`-uniform asummable nor
threshold. -/
theorem example_fourBlocks_18 :
    (blocks ({1, 2, 3, 6, 7, 8, 10, 11, 13, 15, 17} : Finset (Fin 18))).length = 6 ∧
      (blocks ({1, 2, 3, 6, 7, 8, 10, 11, 13, 14, 15} : Finset (Fin 18))).length = 4 ∧
      ({1, 2, 3, 6, 7, 8, 10, 11, 13, 14, 15} : Finset (Fin 18)).GaleLe
        {1, 2, 3, 6, 7, 8, 10, 11, 13, 15, 17} ∧
      ¬ ({0, 1, 2, 3, 7, 8, 11, 12, 13, 14, 15} : Finset (Fin 18)).GaleLe
        {1, 2, 3, 6, 7, 8, 10, 11, 13, 15, 17} ∧
      ¬ ({2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15} : Finset (Fin 18)).GaleLe
        {1, 2, 3, 6, 7, 8, 10, 11, 13, 15, 17} ∧
      Multiset.CompLe
        (({0, 1, 2, 3, 7, 8, 11, 12, 13, 14, 15} : Finset (Fin 18)).val +
          ({2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15} : Finset (Fin 18)).val)
        (({1, 2, 3, 6, 7, 8, 10, 11, 13, 14, 15} : Finset (Fin 18)).val +
          ({1, 2, 3, 6, 7, 8, 10, 11, 13, 14, 15} : Finset (Fin 18)).val) ∧
      ¬ (Matroid.lowerSchubertMatroid
        ({1, 2, 3, 6, 7, 8, 10, 11, 13, 15, 17} : Finset (Fin 18))).IsUniformAsummable 2 ∧
      ¬ (Matroid.lowerSchubertMatroid
        ({1, 2, 3, 6, 7, 8, 10, 11, 13, 15, 17} : Finset (Fin 18))).IsThreshold := by
  let T : Finset (Fin 18) := {1, 2, 3, 6, 7, 8, 10, 11, 13, 15, 17}
  let T' : Finset (Fin 18) := {1, 2, 3, 6, 7, 8, 10, 11, 13, 14, 15}
  let D₁ : Finset (Fin 18) := {0, 1, 2, 3, 7, 8, 11, 12, 13, 14, 15}
  let D₂ : Finset (Fin 18) := {2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15}
  have hlenT : (blocks T).length = 6 := by rw [blocks_def]; decide
  have hlenT' : (blocks T').length = 4 := by rw [blocks_def]; decide
  have h0 : (0 : Fin 18) ∉ T := by decide
  have hnu : ¬ (Matroid.lowerSchubertMatroid T).IsUniformAsummable 2 :=
    prop_fourBlocks_not_isUniformAsummable_two h0 (by omega)
  have hnt : ¬ (Matroid.lowerSchubertMatroid T).IsThreshold :=
    prop_fourBlocks_not_isThreshold h0 (by omega)
  refine ⟨hlenT, hlenT', by decide, by decide, by decide, ?_, hnu, hnt⟩
  have hU1 : ({0, 2, 3, 6, 7, 8, 10, 11, 12, 14, 15} : Finset (Fin 18)).GaleLe T' := by decide
  have hU2 : ({1, 2, 3, 5, 7, 8, 9, 11, 13, 14, 15} : Finset (Fin 18)).GaleLe T' := by decide
  have hUsum : ({0, 2, 3, 6, 7, 8, 10, 11, 12, 14, 15} : Finset (Fin 18)).val +
      ({1, 2, 3, 5, 7, 8, 9, 11, 13, 14, 15} : Finset (Fin 18)).val = D₁.val + D₂.val := by decide
  rw [← hUsum]
  exact ((Finset.val_compLe_iff_galeLe _ _).mpr hU1).add
    ((Finset.val_compLe_iff_galeLe _ _).mpr hU2)

/-! ### Proposition: Three Blocks with Middle Block and Middle Gap `≥ 2` -/

/-- **Non-2-uniform-asummability for wide three-block defining bases**. -/
theorem prop_threeBlocks_not_isUniformAsummable_two {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (h0 : (0 : Fin n) ∉ T) (hlen : (blocks T).length = 3)
    (hb2 : 2 ≤ ((blocks T)[1]'(by omega)).card)
    (hg2 : 2 ≤ ((gaps T)[1]'(lt_length_gaps_of_zero_notMem h0 (by omega))).card) :
    ¬ (Matroid.lowerSchubertMatroid T).IsUniformAsummable 2 := by
  have hB0 := getElem_blocks_nonempty 0 (by omega : 0 < (blocks T).length)
  have hB1 := getElem_blocks_nonempty 1 (by omega : 1 < (blocks T).length)
  have hB2 := getElem_blocks_nonempty 2 (by omega : 2 < (blocks T).length)
  let B₀ := (blocks T)[0]'(by omega); let B₁ := (blocks T)[1]'(by omega)
  let B₂ := (blocks T)[2]'(by omega)
  let x₁ := B₀.min' hB0; let b₀ := B₀.max' hB0
  let x₂ := B₁.min' hB1; let b₁ := B₁.max' hB1
  let x₃ := B₂.min' hB2; let b₂ := B₂.max' hB2
  have hx1_pos : 0 < x₁.val := zero_lt_min'_of_zero_notMem h0 (by omega)
  have hgap : ((gaps T)[1]'(lt_length_gaps_of_zero_notMem h0 (by omega))).card =
      x₂.val - b₀.val - 1 := by
    simpa only [Nat.zero_add] using
      card_getElem_gaps_succ_of_zero_notMem h0 (r := 0) (by omega) hB0 hB1
  have h01_lt : b₀.val + 1 < x₂.val := max'_getElem_blocks_add_one_lt_min'_succ (by omega) hB0 hB1
  have h01_gap : b₀.val + 2 < x₂.val := by omega
  have h12 : b₁.val + 1 < x₃.val := max'_getElem_blocks_add_one_lt_min'_succ (by omega) hB1 hB2
  have hB1_card : B₁.card = b₁.val + 1 - x₂.val :=
    (getElem_blocks_isContiguousFinset 1 (by omega)).card_eq hB1
  have hxb0 : x₁.val ≤ b₀.val := Fin.le_def.mp (Finset.min'_le _ _ (Finset.max'_mem _ hB0))
  have hxb1_le : x₂.val ≤ b₁.val := Fin.le_def.mp (Finset.min'_le _ _ (Finset.max'_mem _ hB1))
  have hxb1 : x₂.val + 1 ≤ b₁.val := by
    have hb2' : 2 ≤ B₁.card := hb2
    rw [hB1_card] at hb2'
    omega
  have hxb2 : x₃.val ≤ b₂.val := Fin.le_def.mp (Finset.min'_le _ _ (Finset.max'_mem _ hB2))
  let x₂' : Fin n := ⟨x₂.val + 1, by have := b₁.isLt; omega⟩
  let y₁ : Fin n := ⟨x₁.val - 1, by have := x₁.isLt; omega⟩
  let z₁ : Fin n := ⟨x₂.val - 2, by have := x₂.isLt; omega⟩
  let z₂ : Fin n := ⟨x₂.val - 1, by have := x₂.isLt; omega⟩
  let y₃ : Fin n := ⟨x₃.val - 1, by have := x₃.isLt; omega⟩
  have hB1_eq : B₁ = Finset.Icc x₂ b₁ := eq_Icc_min'_max'_of_mem_blocks (List.getElem_mem _) hB1
  have hx2'_B1 : x₂' ∈ B₁ := by
    rw [hB1_eq, Finset.mem_Icc, Fin.le_def, Fin.le_def]; dsimp [x₂']; omega
  have hT_mem : ∀ z ∈ T, z ∈ B₀ ∨ z ∈ B₁ ∨ z ∈ B₂ := fun z hz ↦ by
    obtain ⟨j, hj, hzB⟩ := mem_blocks_index_of_mem hz
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    exacts [Or.inl hzB, Or.inr (Or.inl hzB), Or.inr (Or.inr hzB)]
  have hB0_bd : ∀ z ∈ B₀, x₁.val ≤ z.val ∧ z.val ≤ b₀.val := fun z hz ↦
    ⟨Fin.le_def.mp (Finset.min'_le _ z hz), Fin.le_def.mp (Finset.le_max' _ z hz)⟩
  have hB1_bd : ∀ z ∈ B₁, x₂.val ≤ z.val ∧ z.val ≤ b₁.val := fun z hz ↦
    ⟨Fin.le_def.mp (Finset.min'_le _ z hz), Fin.le_def.mp (Finset.le_max' _ z hz)⟩
  have hB2_bd : ∀ z ∈ B₂, x₃.val ≤ z.val := fun z hz ↦
    Fin.le_def.mp (Finset.min'_le _ z hz)
  have hx1_T : x₁ ∈ T := getElem_blocks_subset 0 (by omega) (Finset.min'_mem _ hB0)
  have hx2_T : x₂ ∈ T := getElem_blocks_subset 1 (by omega) (Finset.min'_mem _ hB1)
  have hx2'_T : x₂' ∈ T := getElem_blocks_subset 1 (by omega) hx2'_B1
  have hx3_T : x₃ ∈ T := getElem_blocks_subset 2 (by omega) (Finset.min'_mem _ hB2)
  have hy_not : ∀ {y : Fin n},
      (∀ z ∈ B₀, y ≠ z) → (∀ z ∈ B₁, y ≠ z) → (∀ z ∈ B₂, y ≠ z) → y ∉ T :=
    fun h0' h1' h2' hm ↦ by
      rcases hT_mem _ hm with h | h | h
      exacts [h0' _ h rfl, h1' _ h rfl, h2' _ h rfl]
  have hy1_not : y₁ ∉ T := hy_not
    (fun z hz h ↦ by have := (hB0_bd z hz).1; have := congrArg Fin.val h; dsimp [y₁] at *; omega)
    (fun z hz h ↦ by have := (hB1_bd z hz).1; have := congrArg Fin.val h; dsimp [y₁] at *; omega)
    (fun z hz h ↦ by have := hB2_bd z hz; have := congrArg Fin.val h; dsimp [y₁] at *; omega)
  have hz1_not : z₁ ∉ T := hy_not
    (fun z hz h ↦ by have := (hB0_bd z hz).2; have := congrArg Fin.val h; dsimp [z₁] at *; omega)
    (fun z hz h ↦ by have := (hB1_bd z hz).1; have := congrArg Fin.val h; dsimp [z₁] at *; omega)
    (fun z hz h ↦ by have := hB2_bd z hz; have := congrArg Fin.val h; dsimp [z₁] at *; omega)
  have hz2_not : z₂ ∉ T := hy_not
    (fun z hz h ↦ by have := (hB0_bd z hz).2; have := congrArg Fin.val h; dsimp [z₂] at *; omega)
    (fun z hz h ↦ by have := (hB1_bd z hz).1; have := congrArg Fin.val h; dsimp [z₂] at *; omega)
    (fun z hz h ↦ by have := hB2_bd z hz; have := congrArg Fin.val h; dsimp [z₂] at *; omega)
  have hy3_not : y₃ ∉ T := hy_not
    (fun z hz h ↦ by have := (hB0_bd z hz).2; have := congrArg Fin.val h; dsimp [y₃] at *; omega)
    (fun z hz h ↦ by have := (hB1_bd z hz).2; have := congrArg Fin.val h; dsimp [y₃] at *; omega)
    (fun z hz h ↦ by have := hB2_bd z hz; have := congrArg Fin.val h; dsimp [y₃] at *; omega)
  let D₁ := insert y₁ (insert y₃ ((T.erase x₂).erase x₂'))
  let D₂ := insert z₁ (insert z₂ ((T.erase x₁).erase x₃))
  obtain ⟨hvD1, hvT1, hcD1⟩ := insert_insert_erase_erase_val hx2_T hx2'_T
    (Fin.ne_of_val_ne (by dsimp [x₂']; omega)) hy1_not hy3_not
    (Fin.ne_of_val_ne (by dsimp [y₁, y₃]; omega))
  obtain ⟨hvD2, hvT2, hcD2⟩ := insert_insert_erase_erase_val hx1_T hx3_T
    (Fin.ne_of_val_ne (by omega)) hz1_not hz2_not (Fin.ne_of_val_ne (by dsimp [z₁, z₂]; omega))
  have hD2_not : ¬ D₂.GaleLe T := by
    rw [Finset.galeLe_iff_card_filter_le]; rintro ⟨_, hle⟩
    have hflt_D2 : D₂.filter (· ≤ b₀) = B₀.erase x₁ := by
      ext z; simp only [D₂, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | rfl | ⟨hz3, hz1', hzT⟩, hzb⟩
        · have := Fin.le_def.mp hzb; dsimp [z₁] at this; omega
        · have := Fin.le_def.mp hzb; dsimp [z₂] at this; omega
        · rcases hT_mem z hzT with hz0 | hz1'' | hz2''
          · exact ⟨hz1', hz0⟩
          · have := (hB1_bd z hz1'').1; have := Fin.le_def.mp hzb; omega
          · have := hB2_bd z hz2''; have := Fin.le_def.mp hzb; omega
      · rintro ⟨hz1', hz0⟩
        exact ⟨Or.inr (Or.inr ⟨Fin.ne_of_val_ne (by have := (hB0_bd z hz0).2; omega), hz1',
          getElem_blocks_subset 0 (by omega) hz0⟩), Finset.le_max' B₀ z hz0⟩
    have hT_b0 : (T.filter (· ≤ b₀)).card = B₀.card := by
      rw [card_filter_le_max'_blocks (by omega : 0 < (blocks T).length),
        take_one_eq (by omega)]; simp [B₀]
    have hD2_b0 := hle b₀
    rw [hT_b0, hflt_D2] at hD2_b0
    exact absurd hD2_b0 (not_le_of_gt (Finset.card_erase_lt_of_mem (Finset.min'_mem B₀ hB0)))
  have hD1_not : ¬ D₁.GaleLe T := by
    rw [Finset.galeLe_iff_card_filter_le]; rintro ⟨_, hle⟩
    have hflt_D1 : D₁.filter (· ≤ b₁) = insert y₁ (((B₀ ∪ B₁).erase x₂).erase x₂') := by
      ext z; simp only [D₁, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_union]
      constructor
      · rintro ⟨rfl | rfl | ⟨hz2', hz2, hzT⟩, hzb⟩
        · exact Or.inl rfl
        · have := Fin.le_def.mp hzb; dsimp [y₃] at this; omega
        · rcases hT_mem z hzT with hz0 | hz1 | hz2''
          · exact Or.inr ⟨hz2', hz2, Or.inl hz0⟩
          · exact Or.inr ⟨hz2', hz2, Or.inr hz1⟩
          · have := hB2_bd z hz2''; have := Fin.le_def.mp hzb; omega
      · rintro (rfl | ⟨hz2', hz2, hz0 | hz1⟩)
        · exact ⟨Or.inl rfl, Fin.le_def.mpr (by dsimp [y₁]; omega)⟩
        · exact ⟨Or.inr (Or.inr ⟨hz2', hz2, getElem_blocks_subset 0 (by omega) hz0⟩),
            Fin.le_def.mpr (by have := (hB0_bd z hz0).2; omega)⟩
        · exact ⟨Or.inr (Or.inr ⟨hz2', hz2, getElem_blocks_subset 1 (by omega) hz1⟩),
            Fin.le_def.mpr (by have := (hB1_bd z hz1).2; omega)⟩
    have hT_b1 : (T.filter (· ≤ b₁)).card = (B₀ ∪ B₁).card := by
      rw [filter_le_max'_blocks_eq (by omega : 1 < (blocks T).length),
        take_two_eq (by omega : 1 < (blocks T).length)]
      simp [B₀, B₁]
    have hy1_not_B01 : y₁ ∉ B₀ ∪ B₁ := fun hm ↦ hy1_not (by
      rcases Finset.mem_union.mp hm with h | h
      · exact getElem_blocks_subset 0 (by omega) h
      · exact getElem_blocks_subset 1 (by omega) h)
    have hx2_B01 : x₂ ∈ B₀ ∪ B₁ := Finset.mem_union_right B₀ (Finset.min'_mem B₁ hB1)
    have hx2'_B01 : x₂' ∈ B₀ ∪ B₁ := Finset.mem_union_right B₀ hx2'_B1
    have h22' : x₂ ≠ x₂' := Fin.ne_of_val_ne (by dsimp [x₂']; omega)
    have hc_eq : (insert y₁ (((B₀ ∪ B₁).erase x₂).erase x₂')).card = (B₀ ∪ B₁).card - 1 := by
      have hnot_y1 : y₁ ∉ ((B₀ ∪ B₁).erase x₂).erase x₂' := fun h ↦
        hy1_not_B01 (Finset.erase_subset x₂ _ (Finset.erase_subset x₂' _ h))
      rw [Finset.card_insert_of_notMem hnot_y1,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h22'.symm, hx2'_B01⟩),
        Finset.card_erase_of_mem hx2_B01]
      have : 2 ≤ (B₀ ∪ B₁).card := Finset.one_lt_card.mpr ⟨x₂, hx2_B01, x₂', hx2'_B01, h22'⟩
      omega
    have hD1_b1 := hle b₁
    rw [hT_b1, hflt_D1, hc_eq] at hD1_b1
    have : 2 ≤ (B₀ ∪ B₁).card := Finset.one_lt_card.mpr ⟨x₂, hx2_B01, x₂', hx2'_B01, h22'⟩
    omega
  have hcomp_T : (∑ r : Fin 2, ((![D₁, D₂] : Fin 2 → Finset (Fin n)) r).val).CompLe
      (2 • T.val) := by
    have hsing : ({y₁} + {z₁} + {z₂} + {y₃} : Multiset (Fin n)).CompLe
        ({x₁} + {x₂} + {x₂'} + {x₃}) :=
      compLe_four_singletons (Fin.le_def.mpr (by dsimp [y₁]; omega))
        (Fin.le_def.mpr (by dsimp [z₁]; omega)) (Fin.le_def.mpr (by dsimp [z₂, x₂']; omega))
        (Fin.le_def.mpr (by dsimp [y₃]; omega))
    have hsum1 : D₁.val + D₂.val = ({y₁} + {z₁} + {z₂} + {y₃}) +
        (((T.erase x₂).erase x₂').val + ((T.erase x₁).erase x₃).val) := by
      rw [hvD1, hvD2]; ac_rfl
    have hsum2 : T.val + T.val = ({x₁} + {x₂} + {x₂'} + {x₃}) +
        (((T.erase x₂).erase x₂').val + ((T.erase x₁).erase x₃).val) := by
      nth_rw 1 [hvT1]; nth_rw 1 [hvT2]; ac_rfl
    rw [Fin.sum_univ_two, two_nsmul]
    change Multiset.CompLe (D₁.val + D₂.val) (T.val + T.val)
    rw [hsum1, hsum2]
    exact hsing.add (Multiset.CompLe.refl _)
  rw [lowerSchubertMatroid_isUniformAsummable_iff]
  push Not
  exact ⟨![D₁, D₂], fun r ↦ by fin_cases r <;> [exact ⟨hcD1, hD1_not⟩; exact ⟨hcD2, hD2_not⟩],
    hcomp_T⟩

/-- **Non-thresholdness for wide three-block defining bases**: if
`0 ∉ T`, `(blocks T).length = 3`, and both the second block and second gap of `T` have size at
least `2`, then `Matroid.lowerSchubertMatroid T` is not threshold. -/
theorem prop_threeBlocks_not_isThreshold {n : ℕ} [NeZero n] {T : Finset (Fin n)}
    (h0 : (0 : Fin n) ∉ T) (hlen : (blocks T).length = 3)
    (hb2 : 2 ≤ ((blocks T)[1]'(by omega)).card)
    (hg2 : 2 ≤ ((gaps T)[1]'(lt_length_gaps_of_zero_notMem h0 (by omega))).card) :
    ¬ (Matroid.lowerSchubertMatroid T).IsThreshold := fun hM ↦
  prop_threeBlocks_not_isUniformAsummable_two h0 hlen hb2 hg2 (hM.isUniformAsummable (by decide))

/-- Worked `3`-block example (`submission.tex` L608–635): `T = {1,2,3,6,7,8,10,11} ⊆ Fin 12` has `3`
blocks, middle block `{6, 7, 8}` of size `3`, middle gap `{4, 5}` of size `2`, witnesses
non-`2`-uniform-asummability via `D₁, D₂`, and is neither `2`-uniform asummable nor threshold. -/
theorem example_threeBlocks_12 :
    (blocks ({1, 2, 3, 6, 7, 8, 10, 11} : Finset (Fin 12))).length = 3 ∧
      ∃ (hb : 1 < (blocks ({1, 2, 3, 6, 7, 8, 10, 11} : Finset (Fin 12))).length)
        (hg : 1 < (gaps ({1, 2, 3, 6, 7, 8, 10, 11} : Finset (Fin 12))).length),
        ((blocks ({1, 2, 3, 6, 7, 8, 10, 11} : Finset (Fin 12)))[1]'hb).card = 3 ∧
        ((gaps ({1, 2, 3, 6, 7, 8, 10, 11} : Finset (Fin 12)))[1]'hg).card = 2 ∧
        ¬ ({0, 1, 2, 3, 8, 9, 10, 11} : Finset (Fin 12)).GaleLe {1, 2, 3, 6, 7, 8, 10, 11} ∧
        ¬ ({2, 3, 4, 5, 6, 7, 8, 11} : Finset (Fin 12)).GaleLe {1, 2, 3, 6, 7, 8, 10, 11} ∧
        Multiset.CompLe
          (({0, 1, 2, 3, 8, 9, 10, 11} : Finset (Fin 12)).val +
            ({2, 3, 4, 5, 6, 7, 8, 11} : Finset (Fin 12)).val)
          (({1, 2, 3, 6, 7, 8, 10, 11} : Finset (Fin 12)).val +
            ({1, 2, 3, 6, 7, 8, 10, 11} : Finset (Fin 12)).val) ∧
        ¬ (Matroid.lowerSchubertMatroid
          ({1, 2, 3, 6, 7, 8, 10, 11} : Finset (Fin 12))).IsUniformAsummable 2 ∧
        ¬ (Matroid.lowerSchubertMatroid
          ({1, 2, 3, 6, 7, 8, 10, 11} : Finset (Fin 12))).IsThreshold := by
  let T : Finset (Fin 12) := {1, 2, 3, 6, 7, 8, 10, 11}
  let D₁ : Finset (Fin 12) := {0, 1, 2, 3, 8, 9, 10, 11}
  let D₂ : Finset (Fin 12) := {2, 3, 4, 5, 6, 7, 8, 11}
  have hblk : blocks T = [{1, 2, 3}, {6, 7, 8}, {10, 11}] := by rw [blocks_def]; decide
  have hlen : (blocks T).length = 3 := by simp [hblk]
  have h0 : (0 : Fin 12) ∉ T := by decide
  have hg1_len : 1 < (gaps T).length := lt_length_gaps_of_zero_notMem h0 (by omega)
  have hgap1 : ((gaps T)[1]'hg1_len).card = 2 := by
    rw [card_getElem_gaps_succ_of_zero_notMem h0 (by omega)]; simp [hblk]
  have hb1_card : ((blocks T)[1]'(by omega)).card = 3 := by simp [hblk]
  have hb1_len : 1 < (blocks T).length := by omega
  have hnu : ¬ (Matroid.lowerSchubertMatroid T).IsUniformAsummable 2 :=
    prop_threeBlocks_not_isUniformAsummable_two h0 hlen (by omega) (by omega)
  have hnt : ¬ (Matroid.lowerSchubertMatroid T).IsThreshold :=
    prop_threeBlocks_not_isThreshold h0 hlen (by omega) (by omega)
  refine ⟨hlen, hb1_len, hg1_len, hb1_card, hgap1, by decide, by decide, ?_, hnu, hnt⟩
  have hU1 : ({0, 2, 3, 5, 7, 8, 10, 11} : Finset (Fin 12)).GaleLe T := by decide
  have hU2 : ({1, 2, 3, 4, 6, 8, 9, 11} : Finset (Fin 12)).GaleLe T := by decide
  have hUsum : ({0, 2, 3, 5, 7, 8, 10, 11} : Finset (Fin 12)).val +
      ({1, 2, 3, 4, 6, 8, 9, 11} : Finset (Fin 12)).val = D₁.val + D₂.val := by decide
  rw [← hUsum]
  exact ((Finset.val_compLe_iff_galeLe _ _).mpr hU1).add
    ((Finset.val_compLe_iff_galeLe _ _).mpr hU2)

end Papers.arxiv_2408_07810
