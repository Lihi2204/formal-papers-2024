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

import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Waterless Compositions of 1s and 2s (`W(n, 0)` and `\eqref{w0gf}`)

This module formalizes the Section 1 colored-partition examples and the first half of Section 2.1
on the zero-water-cell column `W(n, 0)` of Hopkins and Tangboonduangjit (`arXiv:2412.11528`, under
standard Lean axioms):

- **Colored-partition examples**: `p(4) = 5` (`Nat.Partition 4`), `8` colored partitions of `4`
  when part `2` has two colors, and commutativity `(2_2, 2_1) = (2_1, 2_2)`.
- **Weakly unimodal characterization**: `IsWeaklyUnimodal` and `wZero_iff_weaklyUnimodal` showing
  `waterCells c.toComposition = 0 ↔ IsWeaklyUnimodal c.toComposition.blocks`.
- **Generating function `\eqref{w0gf}` and colored-partition bijection (`Theorem wum`)**:
  equivalence `wZeroSubColoredPartitionEquiv` between `W(n, 0) \ {(1^n)}` and
  `ColoredPartition wZeroColorWeight (n - 2)`, verification of `(2, 2, 1_1, 1_1, 1_2) ↔
  (1, 1, 2, 2, 1)`, and generating function identities `wZero_gf`, `wZero_gf_cleared`, and
  `wZero_gf_cleared_expanded`.

## Main declarations

- `Papers.arxiv_2412_11528.card_partition_four`,
  `Papers.arxiv_2412_11528.card_coloredPartition_two_colors_of_two_four`,
  `Papers.arxiv_2412_11528.coloredPartition_two_swap_eq`
- `Papers.arxiv_2412_11528.IsWeaklyUnimodal`,
  `Papers.arxiv_2412_11528.wZero_iff_weaklyUnimodal`
- `Papers.arxiv_2412_11528.wZeroColorWeight`,
  `Papers.arxiv_2412_11528.wZeroSubColoredPartitionEquiv`,
  `Papers.arxiv_2412_11528.coloredPartitionTwoEquiv`,
  `Papers.arxiv_2412_11528.wZero_gf`, `Papers.arxiv_2412_11528.wZero_gf_cleared`,
  `Papers.arxiv_2412_11528.wZero_gf_cleared_expanded`

## Source correspondence

- `HopTang25.tex`, Section 1 (`lines 128–136`) and Section 2.1
  (`lines 256–278`, Theorem `wum` equation `\eqref{w0gf}`).

## Formalization Notes

None for the definitions and results in this module.
-/

public section

namespace Papers.arxiv_2412_11528

open Combinatorics
open scoped PowerSeries

/-! ### 1. Integer Partitions and Colored-Partition Examples -/

/-- The number of integer partitions of `4` is `5`. -/
theorem card_partition_four : Fintype.card (Nat.Partition 4) = 5 := by
  rw [← weightedPartitionCount_const_one, ← weightedPartitionCompute_eq]
  decide

/-- The number of colored partitions of `4` when part `2` has `2` colors and all other parts
have `1` color is `8`. -/
theorem card_coloredPartition_two_colors_of_two_four :
    Fintype.card (ColoredPartition (fun m ↦ if m = 2 then 2 else 1) 4) = 8 := by
  rw [card_coloredPartition, ← weightedPartitionCompute_eq]
  decide

/-- Colored parts are unordered: `(2_2, 2_1)` equals `(2_1, 2_2)` in the `2`-colored partition
space of `4` (colors `0` and `1` indexing subscripts `1` and `2`). -/
theorem coloredPartition_two_swap_eq :
    let α : ℕ → ℕ := fun m ↦ if m = 2 then 2 else 1
    ((ColoredPartition.empty α).insertPart 2 0 (by decide) (by decide)).insertPart 2 1
        (by decide) (by decide) =
      ((ColoredPartition.empty α).insertPart 2 1 (by decide) (by decide)).insertPart 2 0
        (by decide) (by decide) := by
  intro α
  ext1
  rw [ColoredPartition.insertPart_parts, ColoredPartition.insertPart_parts,
    ColoredPartition.insertPart_parts, ColoredPartition.insertPart_parts,
    ColoredPartition.empty_parts]
  exact Multiset.cons_swap _ _ _

/-! ### 2. Weakly Unimodal Compositions -/

/-- A list of natural numbers is weakly unimodal if it splits into a nondecreasing prefix and a
nonincreasing suffix: `c₁ ≤ ... ≤ c_k ≥ ... ≥ c_t`. -/
@[expose] def IsWeaklyUnimodal (l : List ℕ) : Prop :=
  ∃ k ≤ l.length, (l.take k).Pairwise (· ≤ ·) ∧ (l.drop k).Pairwise (· ≥ ·)

/-- Unfolding formula for `IsWeaklyUnimodal`. -/
theorem isWeaklyUnimodal_def (l : List ℕ) :
    IsWeaklyUnimodal l =
      (∃ k ≤ l.length, (l.take k).Pairwise (· ≤ ·) ∧ (l.drop k).Pairwise (· ≥ ·)) :=
  rfl

/-- The empty list is weakly unimodal. -/
@[simp]
theorem isWeaklyUnimodal_nil : IsWeaklyUnimodal [] :=
  ⟨0, le_rfl, by simp, by simp⟩

/-- Peak-index characterization of `IsWeaklyUnimodal`: either `l = []`, or there exists an index
`k < l.length` such that `l.take (k + 1)` is nondecreasing and `l.drop k` is nonincreasing. -/
theorem isWeaklyUnimodal_iff_exists_peak (l : List ℕ) :
    IsWeaklyUnimodal l ↔
      l = [] ∨
        ∃ k < l.length, (l.take (k + 1)).Pairwise (· ≤ ·) ∧ (l.drop k).Pairwise (· ≥ ·) := by
  constructor
  · rintro ⟨k, hk, h1, h2⟩
    by_cases hnil : l = []
    · exact Or.inl hnil
    · refine Or.inr ?_
      have hpos : 0 < l.length := List.length_pos_iff.mpr hnil
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · refine ⟨0, hpos, ?_, by simpa using h2⟩
        rw [List.take_one, List.head?_eq_some_head hnil]
        simp
      · rcases eq_or_lt_of_le hk with rfl | hk_lt
        · refine ⟨l.length - 1, by omega, ?_, ?_⟩
          · rw [Nat.sub_add_cancel hpos, List.take_length]
            simpa [List.take_length] using h1
          · rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)]
            simp
        · rcases le_total l[k - 1] l[k] with hle | hge
          · refine ⟨k, hk_lt, ?_, h2⟩
            have htake : l.take (k + 1) = l.take k ++ [l[k]] := by
              rw [List.take_add_one, List.getElem?_eq_getElem hk_lt]; simp
            rw [htake, List.pairwise_append]
            refine ⟨h1, by simp, fun a ha b hb ↦ ?_⟩
            rw [List.mem_singleton] at hb
            subst hb
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
            rw [List.length_take, Nat.min_eq_left hk] at hi
            have hget : (l.take k)[i]'(by simp; omega) = l[i] := List.getElem_take
            rw [hget]
            rcases eq_or_lt_of_le (Nat.le_pred_of_lt hi) with heq | hlt
            · simpa [heq] using hle
            · have hp := (List.pairwise_iff_getElem.mp h1) i (k - 1)
                (by rw [List.length_take, Nat.min_eq_left hk]; omega)
                (by rw [List.length_take, Nat.min_eq_left hk]; omega) hlt
              simp only [List.getElem_take] at hp
              exact hp.trans hle
          · refine ⟨k - 1, by omega, ?_, ?_⟩
            · rwa [Nat.sub_add_cancel hk_pos]
            · have hdrop : l.drop (k - 1) = l[k - 1] :: l.drop k := by
                have hd := List.drop_eq_getElem_cons (l := l) (i := k - 1) (by omega)
                rwa [Nat.sub_add_cancel hk_pos] at hd
              rw [hdrop, List.pairwise_cons]
              refine ⟨fun b hb ↦ ?_, h2⟩
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
              rw [List.getElem_drop]
              rcases Nat.eq_zero_or_pos j with rfl | hj_pos
              · simpa using hge
              · have hp := (List.pairwise_iff_getElem.mp h2) 0 j
                  (by rw [List.length_drop]; omega) hj hj_pos
                simp only [List.getElem_drop, add_zero] at hp
                exact le_trans hp hge
  · rintro (rfl | ⟨k, hk, h1, h2⟩)
    · exact isWeaklyUnimodal_nil
    · refine ⟨k + 1, hk, h1, ?_⟩
      rw [List.drop_eq_getElem_cons hk] at h2
      exact (List.pairwise_cons.mp h2).2

/-- Any constant list of `1`s is weakly unimodal. -/
theorem isWeaklyUnimodal_replicate_one (n : ℕ) : IsWeaklyUnimodal (List.replicate n 1) := by
  refine ⟨0, Nat.zero_le _, by simp, ?_⟩
  simp [List.pairwise_replicate]

/-- Every normal-form list `wZeroBlocks a b t` is weakly unimodal. -/
theorem isWeaklyUnimodal_wZeroBlocks (a b t : ℕ) : IsWeaklyUnimodal (wZeroBlocks a b t) := by
  refine ⟨a + (b + 1), ?_, ?_, ?_⟩
  · rw [wZeroBlocks_def]; simp
  · have htake : (wZeroBlocks a b t).take (a + (b + 1)) =
        List.replicate a 1 ++ List.replicate (b + 1) 2 := by
      rw [wZeroBlocks_def, List.take_append_of_le_length (by simp),
        List.take_of_length_le (by simp)]
    rw [htake, List.pairwise_append]
    refine ⟨by simp [List.pairwise_replicate], by simp [List.pairwise_replicate],
      fun x hx y hy ↦ ?_⟩
    rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hy).2]
    decide
  · have hdrop : (wZeroBlocks a b t).drop (a + (b + 1)) = List.replicate t 1 := by
      rw [wZeroBlocks_def, List.drop_append]
      simp
    rw [hdrop]
    simp [List.pairwise_replicate]

/-- A composition in `C₁₂(n)` has zero water cells if and only if its block list is weakly
unimodal. -/
theorem wZero_iff_weaklyUnimodal {n : ℕ} (c : BoundedComposition n 2) :
    waterCells c.toComposition = 0 ↔ IsWeaklyUnimodal c.toComposition.blocks := by
  constructor
  · intro hc
    let c₀ : WSet n 0 := ⟨c, hc⟩
    rcases h : wZeroEquiv n c₀ with ⟨⟩ | p
    · rw [wZeroEquiv_eq_inl_iff] at h
      have hblocks : c.toComposition.blocks = List.replicate n 1 := by
        simpa [BoundedComposition.toComposition_ones, Composition.ones_blocks] using
          congrArg (fun x : BoundedComposition n 2 ↦ x.toComposition.blocks) h
      rw [hblocks]
      exact isWeaklyUnimodal_replicate_one n
    · rw [wZeroEquiv_apply_inr_blocks h]
      exact isWeaklyUnimodal_wZeroBlocks p.1.1 p.1.2.1 p.1.2.2
  · rintro ⟨k, hk, h1, h2⟩
    rw [waterCells_def, waterCellsList_of_mem_one_two (fun _ h ↦ boundedTwo_mem_one_or_two c h)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    refine ite_eq_right_iff.mpr fun ⟨hi1, h2l, h2r⟩ ↦ False.elim ?_
    have hi1' : c.toComposition.blocks[i.1] = 1 := hi1
    obtain ⟨j₀, hj₀, hj₀_eq⟩ := List.mem_iff_getElem.mp h2l
    rw [List.length_take, Nat.min_eq_left i.isLt.le] at hj₀
    rw [List.getElem_take] at hj₀_eq
    obtain ⟨j₁, hj₁, hj₁_eq⟩ := List.mem_iff_getElem.mp h2r
    rw [List.length_drop] at hj₁
    rw [List.getElem_drop] at hj₁_eq
    rcases lt_or_ge i.1 k with hik | hki
    · have hp := (List.pairwise_iff_getElem.mp h1) j₀ i.1
        (by rw [List.length_take, Nat.min_eq_left hk]; omega)
        (by rw [List.length_take, Nat.min_eq_left hk]; omega) hj₀
      simp only [List.getElem_take] at hp
      omega
    · have hp := (List.pairwise_iff_getElem.mp h2) (i.1 - k) (i.1 + 1 + j₁ - k)
        (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega) (by omega)
      simp only [List.getElem_drop] at hp
      have hidx0 : k + (i.1 - k) = i.1 := by omega
      have hidx1 : k + (i.1 + 1 + j₁ - k) = i.1 + 1 + j₁ := by omega
      have hp' : c.toComposition.blocks[i.1] ≥ c.toComposition.blocks[i.1 + 1 + j₁] := by
        simpa [hidx0, hidx1] using hp
      omega

/-! ### 3. Colored-Partition Bijection and Generating Function `\eqref{w0gf}` -/

/-- Color-multiplicity function for waterless compositions with at least one part `2`: two
colors of `1`, one color of `2`, and zero colors of parts `≥ 3`. -/
@[expose] def wZeroColorWeight : ℕ → ℕ :=
  fun m ↦ if m = 1 then 2 else if m = 2 then 1 else 0

/-- Unfolding formula for `wZeroColorWeight`. -/
theorem wZeroColorWeight_def :
    wZeroColorWeight = fun m ↦ if m = 1 then 2 else if m = 2 then 1 else 0 :=
  rfl

/-- Pointwise evaluation of `wZeroColorWeight`. -/
@[simp]
theorem wZeroColorWeight_apply (m : ℕ) :
    wZeroColorWeight m = if m = 1 then 2 else if m = 2 then 1 else 0 :=
  rfl

private def wZeroTripleEquivColoredPartition (m : ℕ) :
    {p : ℕ × ℕ × ℕ // p.1 + 2 * p.2.1 + p.2.2 = m} ≃ ColoredPartition wZeroColorWeight m where
  toFun p :=
    { parts :=
        Multiset.replicate p.1.1 (1, 0) + Multiset.replicate p.1.2.1 (2, 0) +
          Multiset.replicate p.1.2.2 (1, 1)
      parts_pos := by
        intro q hq
        simp only [Multiset.mem_add, Multiset.mem_replicate] at hq
        rcases hq with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> decide
      parts_color := by
        intro q hq
        simp only [Multiset.mem_add, Multiset.mem_replicate] at hq
        rcases hq with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> decide
      parts_sum := by
        have h := p.2
        simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
          Multiset.sum_replicate, smul_eq_mul, mul_one]
        omega }
  invFun Λ :=
    ⟨(Λ.parts.count (1, 0), Λ.parts.count (2, 0), Λ.parts.count (1, 1)), by
      have hdecomp : Λ.parts =
          Multiset.replicate (Λ.parts.count (1, 0)) (1, 0) +
            Multiset.replicate (Λ.parts.count (2, 0)) (2, 0) +
            Multiset.replicate (Λ.parts.count (1, 1)) (1, 1) := by
        ext q
        simp only [Multiset.count_add, Multiset.count_replicate]
        by_cases hq : q ∈ Λ.parts
        · have hpos := Λ.parts_pos hq
          have hcol := Λ.parts_color hq
          rcases q with ⟨sz, col⟩
          simp only [wZeroColorWeight_apply] at hcol
          have hsz : sz = 1 ∨ sz = 2 := by
            by_contra h
            split_ifs at hcol <;> omega
          rcases hsz with rfl | rfl
          · have hcol2 : col = 0 ∨ col = 1 := by simp at hcol; omega
            rcases hcol2 with rfl | rfl <;> simp
          · have hcol1 : col = 0 := by simp at hcol; omega
            subst hcol1; simp
        · rw [Multiset.count_eq_zero.mpr hq]
          by_cases h10 : q = (1, 0)
          · subst h10; simp [Multiset.count_eq_zero.mpr hq]
          · by_cases h20 : q = (2, 0)
            · subst h20; simp [Multiset.count_eq_zero.mpr hq]
            · by_cases h11 : q = (1, 1)
              · subst h11; simp [Multiset.count_eq_zero.mpr hq]
              · simp [Ne.symm h10, Ne.symm h20, Ne.symm h11]
      have hs := Λ.parts_sum
      conv_lhs at hs => rw [hdecomp]
      simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
        Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
      dsimp only
      omega⟩
  left_inv p := by
    ext1
    rcases p with ⟨⟨a, b, t⟩, hsum⟩
    dsimp only
    simp only [Multiset.count_add, Multiset.count_replicate]
    refine Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  right_inv Λ := by
    ext1
    dsimp only
    ext q
    simp only [Multiset.count_add, Multiset.count_replicate]
    by_cases hq : q ∈ Λ.parts
    · have hpos := Λ.parts_pos hq
      have hcol := Λ.parts_color hq
      rcases q with ⟨sz, col⟩
      simp only [wZeroColorWeight_apply] at hcol
      have hsz : sz = 1 ∨ sz = 2 := by
        by_contra h
        split_ifs at hcol <;> omega
      rcases hsz with rfl | rfl
      · have hcol2 : col = 0 ∨ col = 1 := by simp at hcol; omega
        rcases hcol2 with rfl | rfl <;> simp
      · have hcol1 : col = 0 := by simp at hcol; omega
        subst hcol1; simp
    · rw [Multiset.count_eq_zero.mpr hq]
      by_cases h10 : q = (1, 0)
      · subst h10; simp [Multiset.count_eq_zero.mpr hq]
      · by_cases h20 : q = (2, 0)
        · subst h20; simp [Multiset.count_eq_zero.mpr hq]
        · by_cases h11 : q = (1, 1)
          · subst h11; simp [Multiset.count_eq_zero.mpr hq]
          · simp [Ne.symm h10, Ne.symm h20, Ne.symm h11]

/-- Combinatorial bijection between waterless compositions in `W(n, 0)` other than `(1^n)` and
colored partitions of `n - 2` with two colors of `1` and one color of `2` (equivalently, colored
partitions of `n` having at least one part `2`). -/
noncomputable def wZeroSubColoredPartitionEquiv (n : ℕ) (hn : 2 ≤ n) :
    {c : WSet n 0 // c.1 ≠ BoundedComposition.ones n 2} ≃
      ColoredPartition wZeroColorWeight (n - 2) :=
  let e1 : {c : WSet n 0 // c.1 ≠ BoundedComposition.ones n 2} ≃
      {p : ℕ × ℕ × ℕ // p.1 + 2 * (p.2.1 + 1) + p.2.2 = n} :=
    { toFun := fun c ↦
        match h : wZeroEquiv n c.1 with
        | Sum.inl () => absurd ((wZeroEquiv_eq_inl_iff c.1).mp h) c.2
        | Sum.inr p => p
      invFun := fun p ↦
        ⟨(wZeroEquiv n).symm (Sum.inr p), by
          intro h
          have h' := (wZeroEquiv_eq_inl_iff ((wZeroEquiv n).symm (Sum.inr p))).mpr h
          simp at h'⟩
      left_inv := fun c ↦ by
        rcases c with ⟨c, hc⟩
        dsimp only
        split
        · rename_i h
          exact absurd ((wZeroEquiv_eq_inl_iff c).mp h) hc
        · rename_i p hp
          apply Subtype.ext
          exact ((wZeroEquiv n).eq_symm_apply.mpr hp).symm
      right_inv := fun p ↦ by
        dsimp only
        split
        · rename_i h
          have h1 := (wZeroEquiv n).apply_symm_apply (Sum.inr p)
          rw [h] at h1
          simp at h1
        · rename_i q hq
          have h1 := (wZeroEquiv n).apply_symm_apply (Sum.inr p)
          rw [hq] at h1
          exact Sum.inr.inj h1 }
  let e2 : {p : ℕ × ℕ × ℕ // p.1 + 2 * (p.2.1 + 1) + p.2.2 = n} ≃
      {p : ℕ × ℕ × ℕ // p.1 + 2 * p.2.1 + p.2.2 = n - 2} :=
    { toFun := fun p ↦ ⟨p.1, by have := p.2; omega⟩
      invFun := fun p ↦ ⟨p.1, by have := p.2; omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  e1.trans (e2.trans (wZeroTripleEquivColoredPartition (n - 2)))

/-- Equivalence between `wZeroColorWeight`-colored partitions of `n` containing at least one part
`2` and `wZeroColorWeight`-colored partitions of `n - 2` (`n ≥ 2`). -/
def coloredPartitionTwoEquiv (n : ℕ) (hn : 2 ≤ n) :
    {Λ : ColoredPartition wZeroColorWeight n // (2, 0) ∈ Λ.parts} ≃
      ColoredPartition wZeroColorWeight (n - 2) where
  toFun Λ := Λ.1.erasePart 2 0 Λ.2
  invFun Λ' := ⟨(Λ'.insertPart 2 0 (by decide) (by decide)).cast (by omega), by simp⟩
  left_inv Λ := by
    ext1
    ext1
    simp [ColoredPartition.insertPart_parts, ColoredPartition.erasePart_parts,
      Multiset.cons_erase Λ.2]
  right_inv Λ' := by
    ext1
    simp [ColoredPartition.insertPart_parts, ColoredPartition.erasePart_parts,
      Multiset.erase_cons_head]

/-- Evaluation of `wZeroSubColoredPartitionEquiv` on normal-form compositions `wZeroBlocks`. -/
theorem wZeroSubColoredPartitionEquiv_wZeroBlocks {n a b t : ℕ} (hn : 2 ≤ n)
    (hsum : a + 2 * (b + 1) + t = n) :
    let c : WSet n 0 := (wZeroEquiv n).symm (Sum.inr ⟨(a, b, t), hsum⟩)
    have hne : c.1 ≠ BoundedComposition.ones n 2 := by
      intro h
      have h' := (wZeroEquiv_eq_inl_iff c).mpr h
      simp [c] at h'
    (wZeroSubColoredPartitionEquiv n hn ⟨c, hne⟩).parts =
      Multiset.replicate a (1, 0) + Multiset.replicate b (2, 0) +
        Multiset.replicate t (1, 1) := by
  intro c hne
  simp only [wZeroSubColoredPartitionEquiv, Equiv.trans_apply, Equiv.coe_fn_mk,
    wZeroTripleEquivColoredPartition]
  split
  · rename_i h
    exact absurd ((wZeroEquiv_eq_inl_iff c).mp h) hne
  · rename_i p hp
    have hp' : p = ⟨(a, b, t), hsum⟩ :=
      Sum.inr.inj (hp.symm.trans ((wZeroEquiv n).apply_symm_apply _))
    subst hp'
    rfl

/-- Paper example for `n = 7`: the composition `(1, 1, 2, 2, 1) ∈ W(7, 0)` corresponds to the
colored partition `(2, 2, 1_1, 1_1, 1_2)` (`2` together with `(2, 1_1, 1_1, 1_2)` on `7 - 2 = 5`).
-/
theorem wZeroSubColoredPartitionEquiv_example_seven :
    let c : WSet 7 0 :=
      ⟨mkBoundedTwo [1, 1, 2, 2, 1] (by decide) (by decide), by decide⟩
    have hne : c.1 ≠ BoundedComposition.ones 7 2 := by
      intro h
      have hb := congrArg (fun x : BoundedComposition 7 2 ↦ x.toComposition.blocks) h
      revert hb
      decide
    let Λ := (coloredPartitionTwoEquiv 7 (by decide)).symm
      (wZeroSubColoredPartitionEquiv 7 (by decide) ⟨c, hne⟩)
    Λ.1.parts =
      Multiset.replicate 2 (2, 0) + Multiset.replicate 2 (1, 0) + Multiset.replicate 1 (1, 1) := by
  intro c hne Λ
  have hblocks : c.1.toComposition.blocks = wZeroBlocks 2 1 1 := by
    rw [wZeroBlocks_def]
    simp [c]
  have hc : c = (wZeroEquiv 7).symm (Sum.inr ⟨(2, 1, 1), by decide⟩) := by
    apply Subtype.ext
    apply BoundedComposition.ext_blocks
    rw [hblocks, wZeroEquiv_symm_inr]
  have hsub : (wZeroSubColoredPartitionEquiv 7 (by decide) ⟨c, hne⟩).parts =
      Multiset.replicate 2 (1, 0) + Multiset.replicate 1 (2, 0) +
        Multiset.replicate 1 (1, 1) := by
    have h0 := wZeroSubColoredPartitionEquiv_wZeroBlocks (n := 7) (a := 2) (b := 1) (t := 1)
      (by decide) (by decide)
    have harg : (⟨c, hne⟩ : {c : WSet 7 0 // c.1 ≠ BoundedComposition.ones 7 2}) =
        ⟨(wZeroEquiv 7).symm (Sum.inr ⟨(2, 1, 1), by decide⟩), by
          intro h
          have h' := (wZeroEquiv_eq_inl_iff _).mpr h
          simp at h'⟩ := Subtype.ext hc
    simpa [harg] using h0
  simp only [Λ, coloredPartitionTwoEquiv, Equiv.coe_fn_symm_mk, ColoredPartition.cast_parts,
    ColoredPartition.insertPart_parts, hsub]
  rw [add_comm (Multiset.replicate 2 (1, 0)), add_assoc, ← Multiset.cons_add,
    ← Multiset.replicate_succ, ← add_assoc]

/-- Partition-counting formula `w(n, 0) = 1 + p_{wZeroColorWeight}(n - 2)` for `n ≥ 2`. -/
theorem w_zero_eq_one_add_weightedPartitionCount {n : ℕ} (hn : 2 ≤ n) :
    w n 0 = 1 + weightedPartitionCount wZeroColorWeight (n - 2) := by
  let onesW : WSet n 0 := ⟨BoundedComposition.ones n 2, by
    rw [waterCells_def, BoundedComposition.toComposition_ones, Composition.ones_blocks]
    exact waterCellsList_replicate_one n⟩
  have heq : WSet n 0 ≃ Unit ⊕ {c : WSet n 0 // c.1 ≠ BoundedComposition.ones n 2} :=
    { toFun := fun c ↦ if h : c.1 = BoundedComposition.ones n 2 then Sum.inl () else Sum.inr ⟨c, h⟩
      invFun := fun | Sum.inl () => onesW | Sum.inr c => c.1
      left_inv := fun c ↦ by
        by_cases h : c.1 = BoundedComposition.ones n 2
        · simp only [h, ↓reduceDIte]
          exact Subtype.ext h.symm
        · simp [h]
      right_inv := fun
        | Sum.inl () => by simp [onesW]
        | Sum.inr ⟨c, hc⟩ => by simp [hc] }
  rw [w_def, Fintype.card_congr (heq.trans (Equiv.sumCongr (Equiv.refl Unit)
    (wZeroSubColoredPartitionEquiv n hn))), Fintype.card_sum, Fintype.card_unique,
    card_coloredPartition]

/-- Generating series for `wZeroColorWeight` over any commutative ring `R` equals
`((1 - X)⁻¹)^2 * (1 - X^2)⁻¹`. -/
theorem weightedPartitionSeries_wZeroColorWeight (R : Type*) [CommRing R] :
    PowerSeries.weightedPartitionSeries R wZeroColorWeight =
      (((PowerSeries.oneSubXPowUnit R 1 one_ne_zero)⁻¹ ^ 2 *
        (PowerSeries.oneSubXPowUnit R 2 (by decide))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  ext n
  rw [PowerSeries.coeff_weightedPartitionSeries_eq_coeff_prod wZeroColorWeight (N := n + 2)
    (by omega)]
  congr 1
  rw [Finset.prod_range_succ', Finset.prod_range_succ']
  have hrest : (∏ x ∈ Finset.range n,
      (((PowerSeries.oneSubXPowUnit R (x + 2 + 1) (x + 2).succ_ne_zero)⁻¹ ^
        wZeroColorWeight (x + 2 + 1) : R⟦X⟧ˣ) : R⟦X⟧)) = 1 := by
    refine Finset.prod_eq_one fun m _ ↦ ?_
    simp [wZeroColorWeight]
  rw [hrest, one_mul]
  have h1 : wZeroColorWeight (0 + 1) = 2 := by decide
  have h2 : wZeroColorWeight (1 + 1) = 1 := by decide
  simp only [h1, h2, pow_one, Units.val_mul]
  rw [mul_comm]

/-- Generating function `\eqref{w0gf}` for `w(n, 0)` over any commutative ring `R`, in both
two-term sum form and rational single-fraction form. -/
theorem wZero_gf (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ (w n 0 : R)) =
      PowerSeries.mk (1 : ℕ → R) +
        PowerSeries.X ^ 2 *
          (((PowerSeries.oneSubXPowUnit R 1 one_ne_zero)⁻¹ ^ 2 *
            (PowerSeries.oneSubXPowUnit R 2 (by decide))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) ∧
    PowerSeries.mk (fun n ↦ (w n 0 : R)) =
      (1 - PowerSeries.X + PowerSeries.X ^ 3) *
        (((PowerSeries.oneSubXPowUnit R 1 one_ne_zero)⁻¹ ^ 2 *
          (PowerSeries.oneSubXPowUnit R 2 (by decide))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  have hw0 : w 0 0 = 1 := by
    rw [w_def, Fintype.card_eq_one_iff]
    refine ⟨(wZeroEquiv 0).symm (Sum.inl ()), fun c ↦ ?_⟩
    rcases h : wZeroEquiv 0 c with ⟨⟨⟩⟩ | ⟨p, hp⟩
    · exact (wZeroEquiv 0).eq_symm_apply.mpr h
    · omega
  have hw1 : w 1 0 = 1 := by
    rw [w_def, Fintype.card_eq_one_iff]
    refine ⟨(wZeroEquiv 1).symm (Sum.inl ()), fun c ↦ ?_⟩
    rcases h : wZeroEquiv 1 c with ⟨⟨⟩⟩ | ⟨p, hp⟩
    · exact (wZeroEquiv 1).eq_symm_apply.mpr h
    · omega
  have hsum : PowerSeries.mk (fun n ↦ (w n 0 : R)) =
      PowerSeries.mk (1 : ℕ → R) +
        PowerSeries.X ^ 2 *
          (((PowerSeries.oneSubXPowUnit R 1 one_ne_zero)⁻¹ ^ 2 *
            (PowerSeries.oneSubXPowUnit R 2 (by decide))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
    rw [← weightedPartitionSeries_wZeroColorWeight R]
    ext n
    rcases n with _ | _ | k
    · simp [hw0]
    · simp [hw1, PowerSeries.coeff_X_pow_mul']
    · simp only [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_X_pow_mul',
        le_add_iff_nonneg_left, zero_le, ↓reduceIte, PowerSeries.coeff_weightedPartitionSeries]
      rw [w_zero_eq_one_add_weightedPartitionCount (by omega)]
      push_cast
      rfl
  refine ⟨hsum, ?_⟩
  have hgeom : (PowerSeries.mk (1 : ℕ → R)) * (1 - PowerSeries.X : R⟦X⟧) = 1 := by
    have h := TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (1 : R)
    simp only [one_pow, map_one, one_mul] at h
    exact h
  have hu1 : ((PowerSeries.oneSubXPowUnit R 1 one_ne_zero : R⟦X⟧ˣ) : R⟦X⟧) = 1 - PowerSeries.X := by
    simp
  have hmk1 : (PowerSeries.mk (1 : ℕ → R)) =
      (((PowerSeries.oneSubXPowUnit R 1 one_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
    calc PowerSeries.mk (1 : ℕ → R)
        = PowerSeries.mk (1 : ℕ → R) *
            (((PowerSeries.oneSubXPowUnit R 1 one_ne_zero : R⟦X⟧ˣ) : R⟦X⟧) *
              (((PowerSeries.oneSubXPowUnit R 1 one_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      _ = (PowerSeries.mk (1 : ℕ → R) * (1 - PowerSeries.X)) *
            (((PowerSeries.oneSubXPowUnit R 1 one_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
            rw [← mul_assoc, hu1]
      _ = (((PowerSeries.oneSubXPowUnit R 1 one_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
            rw [hgeom, one_mul]
  rw [hsum, hmk1]
  set u1 := PowerSeries.oneSubXPowUnit R 1 one_ne_zero
  set u2 := PowerSeries.oneSubXPowUnit R 2 (by decide)
  have h1 : (u1⁻¹ : R⟦X⟧ˣ).val =
      ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2)) *
        ((u1⁻¹ ^ 2 * u2⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
    have hval1 : (u1 : R⟦X⟧) = 1 - PowerSeries.X := by simp [u1]
    have hval2 : (u2 : R⟦X⟧) = 1 - PowerSeries.X ^ 2 := by simp [u2]
    rw [← hval1, ← hval2, ← Units.val_mul, ← Units.val_mul]
    congr 1
    calc u1⁻¹ = (u1 * (u1⁻¹ * u1⁻¹)) * (u2 * u2⁻¹) := by simp
      _ = (u1 * u2) * (u1⁻¹ ^ 2 * u2⁻¹) := by rw [pow_two]; ac_rfl
  rw [h1, ← add_mul]
  congr 1
  ring

/-- Denominator-cleared form of `\eqref{w0gf}` over any commutative ring `R`. -/
theorem wZero_gf_cleared (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ (w n 0 : R)) *
        ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2)) =
      1 - PowerSeries.X + PowerSeries.X ^ 3 := by
  have hgf := (wZero_gf R).2
  set u1 := PowerSeries.oneSubXPowUnit R 1 one_ne_zero
  set u2 := PowerSeries.oneSubXPowUnit R 2 (by decide)
  have hden : (1 - PowerSeries.X : R⟦X⟧) ^ 2 * (1 - PowerSeries.X ^ 2) =
      ((u1 ^ 2 * u2 : R⟦X⟧ˣ) : R⟦X⟧) := by
    simp [u1, u2]
  rw [hgf, mul_assoc, hden, ← Units.val_mul]
  have hunit : (u1⁻¹ ^ 2 * u2⁻¹ : R⟦X⟧ˣ) * (u1 ^ 2 * u2) = 1 := by
    calc (u1⁻¹ ^ 2 * u2⁻¹) * (u1 ^ 2 * u2) = (u1⁻¹ ^ 2 * u1 ^ 2) * (u2⁻¹ * u2) := by ac_rfl
      _ = 1 := by simp
  rw [hunit, Units.val_one, mul_one]

/-- Expanded denominator-cleared form of `\eqref{w0gf}` over any commutative ring `R`. -/
theorem wZero_gf_cleared_expanded (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ (w n 0 : R)) *
        (1 - 2 * PowerSeries.X + 2 * PowerSeries.X ^ 3 - PowerSeries.X ^ 4) =
      1 - PowerSeries.X + PowerSeries.X ^ 3 := by
  have hid : (1 - 2 * PowerSeries.X + 2 * PowerSeries.X ^ 3 - PowerSeries.X ^ 4 : R⟦X⟧) =
      (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2) := by
    ring
  rw [hid]
  exact wZero_gf_cleared R


end Papers.arxiv_2412_11528
