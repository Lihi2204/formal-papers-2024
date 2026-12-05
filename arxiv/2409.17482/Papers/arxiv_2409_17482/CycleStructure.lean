module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, "On a conjecture about pattern
   avoidance of cycle permutations", arXiv:2409.17482, https://arxiv.org/abs/2409.17482v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.CycleAvoidance

/-!
# Restricted Cycle Sets and Fact 2.1 for `A°_n(2431; 1324)`

Structural decomposition of the full-cycle pattern-avoiding set
$\mathcal{A}^\circ_n(\sigma; \tau)$ (modeled by `Equiv.Perm.cyclicAvoidsFinset n σ τ`) by the
positions of `2` and `3` (`1` and `2` in 0-indexed `Fin n`) in standard cycle form, together
with `Fact 2.1` of Pan (`arXiv:2409.17482v1`).

## Main declarations

- `Papers.arxiv_2409_17482.cyclicAvoidsAtTwo`: the restricted finset
  $\mathcal{A}^\circ_n(\sigma; \tau)|_2^j$ of full cycles whose standard cycle form places `1`
  (i.e. `2` in 1-indexed notation) at 0-indexed position `j - 1` (`1 ≤ j - 1 < n`).
- `Papers.arxiv_2409_17482.cyclicAvoidsAtTwoAtThree`: the restricted finset
  $\mathcal{A}^\circ_n(\sigma; \tau)|_2^2|_3^j$ of full cycles in
  $\mathcal{A}^\circ_n(\sigma; \tau)|_2^2$ whose standard cycle form places `2` (`3` in
  1-indexed notation) at 0-indexed position `j - 1`.
- `Papers.arxiv_2409_17482.sum_card_cyclicAvoidsAtTwo`: Equation (2.1),
  $|\mathcal{A}^\circ_n(\sigma; \tau)| = \sum_{j=2}^n |\mathcal{A}^\circ_n(\sigma; \tau)|_2^j|$.
- `Papers.arxiv_2409_17482.sum_card_cyclicAvoidsAtTwoAtThree`: Equation (2.2),
  $|\mathcal{A}^\circ_n(\sigma; \tau)|_2^2| = \sum_{j=3}^n
  |\mathcal{A}^\circ_n(\sigma; \tau)|_2^2|_3^j|$.
- `Papers.arxiv_2409_17482.fact_cyclicAvoids2431_1324_block_split`: Fact 2.1.

## Source correspondence

`main.tex` (`arXiv:2409.17482v1`):
- Fact 2.1: `fact_cyclicAvoids2431_1324_block_split`.
- Eq. (2.1): `cyclicAvoidsAtTwo`, `sum_card_cyclicAvoidsAtTwo`.
- Eq. (2.2): `cyclicAvoidsAtTwoAtThree`, `sum_card_cyclicAvoidsAtTwoAtThree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_17482

open Equiv Equiv.Perm

private lemma card_filter_range_fin (n a m : ℕ) (ham : a + m ≤ n) :
    (Finset.univ.filter fun k : Fin n ↦ a ≤ k.val ∧ k.val < a + m).card = m := by
  rw [← Fintype.card_coe]
  refine (Fintype.card_congr ?_).trans (Fintype.card_fin m)
  exact
    { toFun := fun ⟨k, hk⟩ ↦
        ⟨k.val - a, by have hk' := (Finset.mem_filter.mp hk).2; omega⟩
      invFun := fun t ↦
        ⟨⟨a + t.val, by have := t.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨Nat.le_add_right a t.val, by have := t.isLt; dsimp; omega⟩⟩⟩
      left_inv := fun ⟨k, hk⟩ ↦ Subtype.ext (Fin.ext (by
        have hk' := (Finset.mem_filter.mp hk).2; dsimp; omega))
      right_inv := fun t ↦ Fin.ext (by dsimp; omega) }

private lemma card_filter_ge_fin (n a : ℕ) (han : a ≤ n) :
    (Finset.univ.filter fun k : Fin n ↦ a ≤ k.val).card = n - a := by
  have hsub :
      (Finset.univ.filter fun k : Fin n ↦ a ≤ k.val) =
        Finset.univ.filter fun k : Fin n ↦ a ≤ k.val ∧ k.val < a + (n - a) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hk ↦ ⟨hk, by have := k.isLt; omega⟩, fun h ↦ h.1⟩
  rw [hsub]
  exact card_filter_range_fin n a (n - a) (by omega)

section RestrictedSets

/-- The restricted set $\mathcal{A}^\circ_n(\sigma; \tau)|_2^j$ of full cycles in
`cyclicAvoidsFinset n σ τ` whose standard cycle form maps `⟨j - 1, _⟩` to `⟨1, _⟩`
(i.e. places `2` in the 1-indexed `j`-th slot of standard cycle form). Defined as `∅` when
`j < 2` or `n < j`. -/
def cyclicAvoidsAtTwo (n : ℕ) (σ τ : PatternPerm) (j : ℕ) : Finset (Perm (Fin n)) :=
  if hj : 2 ≤ j ∧ j ≤ n then
    (cyclicAvoidsFinset n σ τ).filter fun π ↦
      if hπ : π.IsFullCycle then
        π.standardCycleForm hπ (by omega) ⟨j - 1, by omega⟩ = ⟨1, by omega⟩
      else False
  else ∅

theorem cyclicAvoidsAtTwo_def (n : ℕ) (σ τ : PatternPerm) (j : ℕ) :
    cyclicAvoidsAtTwo n σ τ j =
      if hj : 2 ≤ j ∧ j ≤ n then
        (cyclicAvoidsFinset n σ τ).filter fun π ↦
          if hπ : π.IsFullCycle then
            π.standardCycleForm hπ (by omega) ⟨j - 1, by omega⟩ = ⟨1, by omega⟩
          else False
      else ∅ := by rfl

@[simp, grind =] theorem mem_cyclicAvoidsAtTwo {n j : ℕ} {σ τ : PatternPerm}
    {π : Perm (Fin n)} :
    π ∈ cyclicAvoidsAtTwo n σ τ j ↔
      ∃ hj : 2 ≤ j ∧ j ≤ n, ∃ hπ : π ∈ cyclicAvoidsFinset n σ τ,
        π.standardCycleForm (mem_cyclicAvoidsFinset.mp hπ).isFullCycle (by omega)
          ⟨j - 1, by omega⟩ = ⟨1, by omega⟩ := by
  rw [cyclicAvoidsAtTwo_def]
  split_ifs with hj
  · rw [Finset.mem_filter]
    constructor
    · rintro ⟨hπ, hval⟩
      have hcyc := (mem_cyclicAvoidsFinset.mp hπ).isFullCycle
      split_ifs at hval
      exact ⟨hj, hπ, hval⟩
    · rintro ⟨_, hπ, hval⟩
      refine ⟨hπ, ?_⟩
      split_ifs
      · exact hval
      · exact absurd (mem_cyclicAvoidsFinset.mp hπ).isFullCycle ‹_›
  · simp [hj]

theorem mem_cyclicAvoidsAtTwo_of_mem {n j : ℕ} (hj : 2 ≤ j) (hjn : j ≤ n) {σ τ : PatternPerm}
    {π : Perm (Fin n)} (hπ : π ∈ cyclicAvoidsFinset n σ τ)
    (hpos : π.standardCycleForm (mem_cyclicAvoidsFinset.mp hπ).isFullCycle (by omega)
      ⟨j - 1, by omega⟩ = ⟨1, by omega⟩) :
    π ∈ cyclicAvoidsAtTwo n σ τ j :=
  mem_cyclicAvoidsAtTwo.mpr ⟨⟨hj, hjn⟩, hπ, hpos⟩

theorem cyclicAvoidsAtTwo_subset {n j : ℕ} {σ τ : PatternPerm} :
    cyclicAvoidsAtTwo n σ τ j ⊆ cyclicAvoidsFinset n σ τ := by
  intro π hπ
  obtain ⟨_, hmem, _⟩ := mem_cyclicAvoidsAtTwo.mp hπ
  exact hmem

/-- Equation (2.1): for `n ≥ 2`, partitioning `cyclicAvoidsFinset n σ τ` by the 1-indexed
position `j ∈ {2, ..., n}` of `2` (`1` in 0-indexed `Fin n`) in standard cycle form gives
`|A°_n(σ; τ)| = ∑ j ∈ Finset.Icc 2 n, |A°_n(σ; τ)|_2^j|`. -/
theorem sum_card_cyclicAvoidsAtTwo {n : ℕ} (hn : 2 ≤ n) (σ τ : PatternPerm) :
    (cyclicAvoidsFinset n σ τ).card =
      ∑ j ∈ Finset.Icc 2 n, (cyclicAvoidsAtTwo n σ τ j).card := by
  have hpart :
      cyclicAvoidsFinset n σ τ = (Finset.Icc 2 n).biUnion (cyclicAvoidsAtTwo n σ τ) := by
    ext π
    rw [Finset.mem_biUnion]
    constructor
    · intro hπ
      have hcyc := (mem_cyclicAvoidsFinset.mp hπ).isFullCycle
      let w := π.standardCycleForm hcyc (by omega)
      let pos := w.symm ⟨1, by omega⟩
      have hpos_lt : pos.val < n := pos.isLt
      have hpos_ne : pos ≠ ⟨0, by omega⟩ := by
        intro h0
        have hw0 : w pos = w ⟨0, by omega⟩ := congrArg w h0
        rw [Equiv.apply_symm_apply, standardCycleForm_mk_zero] at hw0
        have : (1 : ℕ) = 0 := congrArg Fin.val hw0
        omega
      have hpos_ge : 1 ≤ pos.val := by
        rcases Nat.eq_zero_or_pos pos.val with h0 | hpos
        · exact absurd (Fin.ext h0) hpos_ne
        · exact hpos
      refine ⟨pos.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      apply mem_cyclicAvoidsAtTwo_of_mem (by omega) (by omega) hπ
      have hfin : (⟨pos.val + 1 - 1, by omega⟩ : Fin n) = pos := Fin.ext (by simp)
      rw [hfin]
      exact w.apply_symm_apply ⟨1, by omega⟩
    · rintro ⟨j, _, hπ⟩
      exact cyclicAvoidsAtTwo_subset hπ
  have hdisj :
      Set.PairwiseDisjoint (Finset.Icc 2 n : Set ℕ) (cyclicAvoidsAtTwo n σ τ) := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro π h₁ h₂
    obtain ⟨hj₁, hmem₁, hpos₁⟩ := mem_cyclicAvoidsAtTwo.mp h₁
    obtain ⟨hj₂, hmem₂, hpos₂⟩ := mem_cyclicAvoidsAtTwo.mp h₂
    have hcyc := (mem_cyclicAvoidsFinset.mp hmem₁).isFullCycle
    have heq : (π.standardCycleForm hcyc (by omega)) ⟨j₁ - 1, by omega⟩ =
        (π.standardCycleForm hcyc (by omega)) ⟨j₂ - 1, by omega⟩ := by
      simpa using hpos₁.trans hpos₂.symm
    have hval := congrArg Fin.val ((π.standardCycleForm hcyc (by omega)).injective heq)
    dsimp only at hval
    omega
  rw [hpart, Finset.card_biUnion hdisj]

/-- The restricted set $\mathcal{A}^\circ_n(\sigma; \tau)|_2^2|_3^j$ of full cycles in
`cyclicAvoidsAtTwo n σ τ 2` whose standard cycle form maps `⟨j - 1, _⟩` to `⟨2, _⟩`
(i.e. places `3` in the 1-indexed `j`-th slot of standard cycle form). Defined as `∅` when
`j < 3` or `n < j`. -/
def cyclicAvoidsAtTwoAtThree (n : ℕ) (σ τ : PatternPerm) (j : ℕ) : Finset (Perm (Fin n)) :=
  if hj : 3 ≤ j ∧ j ≤ n then
    (cyclicAvoidsAtTwo n σ τ 2).filter fun π ↦
      if hπ : π.IsFullCycle then
        π.standardCycleForm hπ (by omega) ⟨j - 1, by omega⟩ = ⟨2, by omega⟩
      else False
  else ∅

theorem cyclicAvoidsAtTwoAtThree_def (n : ℕ) (σ τ : PatternPerm) (j : ℕ) :
    cyclicAvoidsAtTwoAtThree n σ τ j =
      if hj : 3 ≤ j ∧ j ≤ n then
        (cyclicAvoidsAtTwo n σ τ 2).filter fun π ↦
          if hπ : π.IsFullCycle then
            π.standardCycleForm hπ (by omega) ⟨j - 1, by omega⟩ = ⟨2, by omega⟩
          else False
      else ∅ := by rfl

@[simp, grind =] theorem mem_cyclicAvoidsAtTwoAtThree {n j : ℕ} {σ τ : PatternPerm}
    {π : Perm (Fin n)} :
    π ∈ cyclicAvoidsAtTwoAtThree n σ τ j ↔
      ∃ hj : 3 ≤ j ∧ j ≤ n, ∃ hπ : π ∈ cyclicAvoidsAtTwo n σ τ 2,
        π.standardCycleForm
          (mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hπ)).isFullCycle (by omega)
          ⟨j - 1, by omega⟩ = ⟨2, by omega⟩ := by
  rw [cyclicAvoidsAtTwoAtThree_def]
  split_ifs with hj
  · rw [Finset.mem_filter]
    constructor
    · rintro ⟨hπ, hval⟩
      have hcyc := (mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hπ)).isFullCycle
      split_ifs at hval
      exact ⟨hj, hπ, hval⟩
    · rintro ⟨_, hπ, hval⟩
      refine ⟨hπ, ?_⟩
      split_ifs
      · exact hval
      · exact absurd (mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hπ)).isFullCycle ‹_›
  · simp [hj]

theorem mem_cyclicAvoidsAtTwoAtThree_of_mem {n j : ℕ} (hj : 3 ≤ j) (hjn : j ≤ n)
    {σ τ : PatternPerm} {π : Perm (Fin n)} (hπ : π ∈ cyclicAvoidsAtTwo n σ τ 2)
    (hpos : π.standardCycleForm
      (mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hπ)).isFullCycle (by omega)
      ⟨j - 1, by omega⟩ = ⟨2, by omega⟩) :
    π ∈ cyclicAvoidsAtTwoAtThree n σ τ j :=
  mem_cyclicAvoidsAtTwoAtThree.mpr ⟨⟨hj, hjn⟩, hπ, hpos⟩

theorem cyclicAvoidsAtTwoAtThree_subset {n j : ℕ} {σ τ : PatternPerm} :
    cyclicAvoidsAtTwoAtThree n σ τ j ⊆ cyclicAvoidsAtTwo n σ τ 2 := by
  intro π hπ
  obtain ⟨_, hmem, _⟩ := mem_cyclicAvoidsAtTwoAtThree.mp hπ
  exact hmem

/-- Equation (2.2): for `n ≥ 3`, partitioning `cyclicAvoidsAtTwo n σ τ 2` by the 1-indexed
position `j ∈ {3, ..., n}` of `3` (`2` in 0-indexed `Fin n`) in standard cycle form gives
`|A°_n(σ; τ)|_2^2| = ∑ j ∈ Finset.Icc 3 n, |A°_n(σ; τ)|_2^2|_3^j|`. -/
theorem sum_card_cyclicAvoidsAtTwoAtThree {n : ℕ} (hn : 3 ≤ n) (σ τ : PatternPerm) :
    (cyclicAvoidsAtTwo n σ τ 2).card =
      ∑ j ∈ Finset.Icc 3 n, (cyclicAvoidsAtTwoAtThree n σ τ j).card := by
  have hpart :
      cyclicAvoidsAtTwo n σ τ 2 =
        (Finset.Icc 3 n).biUnion (cyclicAvoidsAtTwoAtThree n σ τ) := by
    ext π
    rw [Finset.mem_biUnion]
    constructor
    · intro hπ
      obtain ⟨_, hmem, hpos1⟩ := mem_cyclicAvoidsAtTwo.mp hπ
      have hcyc := (mem_cyclicAvoidsFinset.mp hmem).isFullCycle
      let w := π.standardCycleForm hcyc (by omega)
      let pos := w.symm ⟨2, by omega⟩
      have hpos_lt : pos.val < n := pos.isLt
      have hpos_ne0 : pos ≠ ⟨0, by omega⟩ := by
        intro h0
        have hw0 : w pos = w ⟨0, by omega⟩ := congrArg w h0
        rw [Equiv.apply_symm_apply, standardCycleForm_mk_zero] at hw0
        have : (2 : ℕ) = 0 := congrArg Fin.val hw0
        omega
      have hpos_ne1 : pos ≠ ⟨1, by omega⟩ := by
        intro h1
        have hw1 : w pos = w ⟨1, by omega⟩ := congrArg w h1
        rw [Equiv.apply_symm_apply] at hw1
        have hpos1' : w ⟨1, by omega⟩ = ⟨1, by omega⟩ := hpos1
        rw [hpos1'] at hw1
        have : (2 : ℕ) = 1 := congrArg Fin.val hw1
        omega
      have hpos_ge : 2 ≤ pos.val := by
        rcases Nat.lt_trichotomy pos.val 2 with hlt | heq | hgt
        · rcases (by omega : pos.val = 0 ∨ pos.val = 1) with h0 | h1
          · exact absurd (Fin.ext h0) hpos_ne0
          · exact absurd (Fin.ext h1) hpos_ne1
        · omega
        · omega
      refine ⟨pos.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      apply mem_cyclicAvoidsAtTwoAtThree_of_mem (by omega) (by omega) hπ
      have hfin : (⟨pos.val + 1 - 1, by omega⟩ : Fin n) = pos := Fin.ext (by simp)
      rw [hfin]
      exact w.apply_symm_apply ⟨2, by omega⟩
    · rintro ⟨j, _, hπ⟩
      exact cyclicAvoidsAtTwoAtThree_subset hπ
  have hdisj :
      Set.PairwiseDisjoint (Finset.Icc 3 n : Set ℕ) (cyclicAvoidsAtTwoAtThree n σ τ) := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro π h₁ h₂
    obtain ⟨hj₁, hmem₁, hpos₁⟩ := mem_cyclicAvoidsAtTwoAtThree.mp h₁
    obtain ⟨hj₂, hmem₂, hpos₂⟩ := mem_cyclicAvoidsAtTwoAtThree.mp h₂
    have hcyc := (mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hmem₁)).isFullCycle
    have heq : (π.standardCycleForm hcyc (by omega)) ⟨j₁ - 1, by omega⟩ =
        (π.standardCycleForm hcyc (by omega)) ⟨j₂ - 1, by omega⟩ := by
      simpa using hpos₁.trans hpos₂.symm
    have hval := congrArg Fin.val ((π.standardCycleForm hcyc (by omega)).injective heq)
    dsimp only at hval
    omega
  rw [hpart, Finset.card_biUnion hdisj]

end RestrictedSets

section Fact21

private lemma fact21_before_gt_after {n r : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n)
    {π : Perm (Fin n)} (hπ : π ∈ cyclicAvoidsFinset n PatternPerm.perm2431 PatternPerm.perm1324)
    (hpos : π.standardCycleForm (mem_cyclicAvoidsFinset.mp hπ).isFullCycle (by omega)
      ⟨r - 1, by omega⟩ = ⟨1, by omega⟩) :
    let w := π.standardCycleForm (mem_cyclicAvoidsFinset.mp hπ).isFullCycle (by omega)
    ∀ a b : Fin n, 1 ≤ a.val → a.val < r - 1 → r ≤ b.val → w b < w a := by
  intro w a b ha1 har hrb
  have hall := mem_cyclicAvoidsFinset.mp hπ
  have hcyc := hall.isFullCycle
  have hw0 : w ⟨0, by omega⟩ = ⟨0, by omega⟩ := standardCycleForm_mk_zero π hcyc (by omega)
  by_contra hle
  have hne : w a ≠ w b := fun heq ↦ by
    have := congrArg Fin.val (w.injective heq); omega
  have hlt : w a < w b := lt_of_le_of_ne (not_lt.mp hle) hne
  have h1324 := (avoidsPattern_perm1324_iff w).mp (hall.2.2.2 ⟨0, by omega⟩)
  apply h1324 ⟨0, by omega⟩ a ⟨r - 1, by omega⟩ b
    (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr har) (Fin.mk_lt_mk.mpr (by omega))
  refine ⟨?_, ?_, hlt⟩
  · change (w ⟨0, by omega⟩).val < (w ⟨r - 1, by omega⟩).val
    rw [hw0, hpos]
    exact Nat.zero_lt_one
  · have hval1 : (w ⟨r - 1, by omega⟩).val = 1 := congrArg Fin.val hpos
    have ha_ne0 : a ≠ ⟨0, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have ha_ne1 : a ≠ ⟨r - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hwa_ne0 : w a ≠ ⟨0, by omega⟩ := fun h ↦ ha_ne0 (w.injective (h.trans hw0.symm))
    have hwa_ne1 : w a ≠ ⟨1, by omega⟩ := fun h ↦ ha_ne1 (w.injective (h.trans hpos.symm))
    change (w ⟨r - 1, by omega⟩).val < (w a).val
    rw [hval1]
    rcases Nat.lt_trichotomy (w a).val 1 with h0 | h1 | hgt
    · exact absurd (Fin.ext (Nat.lt_one_iff.mp h0)) hwa_ne0
    · exact absurd (Fin.ext h1) hwa_ne1
    · exact hgt

private lemma fact21_after_ge2 {n r : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n)
    {π : Perm (Fin n)} (hπ : π ∈ cyclicAvoidsFinset n PatternPerm.perm2431 PatternPerm.perm1324)
    (hpos : π.standardCycleForm (mem_cyclicAvoidsFinset.mp hπ).isFullCycle (by omega)
      ⟨r - 1, by omega⟩ = ⟨1, by omega⟩) :
    let w := π.standardCycleForm (mem_cyclicAvoidsFinset.mp hπ).isFullCycle (by omega)
    ∀ k : Fin n, r ≤ k.val → 2 ≤ (w k).val := by
  intro w k hkr
  have hcyc := (mem_cyclicAvoidsFinset.mp hπ).isFullCycle
  have hw0 : w ⟨0, by omega⟩ = ⟨0, by omega⟩ := standardCycleForm_mk_zero π hcyc (by omega)
  have hk0 : k ≠ ⟨0, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  have hk1 : k ≠ ⟨r - 1, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  have hwk0 : w k ≠ ⟨0, by omega⟩ := fun h ↦ hk0 (w.injective (h.trans hw0.symm))
  have hwk1 : w k ≠ ⟨1, by omega⟩ := fun h ↦ hk1 (w.injective (h.trans hpos.symm))
  by_contra hlt2
  rcases (by omega : (w k).val = 0 ∨ (w k).val = 1) with h0 | h1
  · exact hwk0 (Fin.ext h0)
  · exact hwk1 (Fin.ext h1)

private lemma fact21_after_le {n r : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n)
    {π : Perm (Fin n)} (hπ : π ∈ cyclicAvoidsFinset n PatternPerm.perm2431 PatternPerm.perm1324)
    (hpos : π.standardCycleForm (mem_cyclicAvoidsFinset.mp hπ).isFullCycle (by omega)
      ⟨r - 1, by omega⟩ = ⟨1, by omega⟩) :
    let w := π.standardCycleForm (mem_cyclicAvoidsFinset.mp hπ).isFullCycle (by omega)
    ∀ k : Fin n, r ≤ k.val → (w k).val ≤ n - r + 1 := by
  intro w k hkr
  have hk_lt := k.isLt
  have hgt_aft := fact21_before_gt_after hn hr hrn hπ hpos
  by_contra hgt
  have hwk_ge : n - r + 2 ≤ (w k).val := by omega
  let beforeIdx : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦ 1 ≤ a.val ∧ a.val < r - 1
  let aboveSet : Finset (Fin n) := insert k beforeIdx
  have hk_not_mem : k ∉ beforeIdx := by
    simp only [beforeIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt]
    intro _; omega
  have hcard_before : beforeIdx.card = r - 2 := by
    have hsub :
        beforeIdx = Finset.univ.filter fun a : Fin n ↦ 1 ≤ a.val ∧ a.val < 1 + (r - 2) := by
      ext a; simp only [beforeIdx, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
    rw [hsub]
    exact card_filter_range_fin n 1 (r - 2) (by omega)
  have hcard_above : (aboveSet.image w).card = r - 1 := by
    rw [Finset.card_image_of_injective _ w.injective,
      Finset.card_insert_of_notMem hk_not_mem, hcard_before]
    omega
  have hsub_hi : aboveSet.image w ⊆ Finset.univ.filter fun y : Fin n ↦ n - r + 2 ≤ y.val := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hwk_ge
    · rw [Finset.mem_filter] at hu'
      have hlt : (w k).val < (w u).val := hgt_aft u k hu'.2.1 hu'.2.2 hkr
      omega
  have hcard_hi : (Finset.univ.filter fun y : Fin n ↦ n - r + 2 ≤ y.val).card = r - 2 := by
    rw [card_filter_ge_fin n (n - r + 2) (by omega)]
    omega
  have hle := Finset.card_le_card hsub_hi
  omega

private lemma fact21_before_ge {n r : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n)
    {π : Perm (Fin n)} (hπ : π ∈ cyclicAvoidsFinset n PatternPerm.perm2431 PatternPerm.perm1324)
    (hpos : π.standardCycleForm (mem_cyclicAvoidsFinset.mp hπ).isFullCycle (by omega)
      ⟨r - 1, by omega⟩ = ⟨1, by omega⟩) :
    let w := π.standardCycleForm (mem_cyclicAvoidsFinset.mp hπ).isFullCycle (by omega)
    ∀ k : Fin n, 1 ≤ k.val → k.val < r - 1 → n - r + 2 ≤ (w k).val := by
  intro w k hk1 hkr
  have hcyc := (mem_cyclicAvoidsFinset.mp hπ).isFullCycle
  have hw0 : w ⟨0, by omega⟩ = ⟨0, by omega⟩ := standardCycleForm_mk_zero π hcyc (by omega)
  have hafter_ge2 := fact21_after_ge2 hn hr hrn hπ hpos
  have hafter_le := fact21_after_le hn hr hrn hπ hpos
  let afterIdx : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ r ≤ u.val
  let afterVal : Finset (Fin n) :=
    Finset.univ.filter fun y : Fin n ↦ 2 ≤ y.val ∧ y.val ≤ n - r + 1
  have hwk_lt := (w k).isLt
  by_contra hlt
  have hk_ne0 : k ≠ ⟨0, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  have hk_ne1 : k ≠ ⟨r - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hwk0 : w k ≠ ⟨0, by omega⟩ := fun h ↦ hk_ne0 (w.injective (h.trans hw0.symm))
  have hwk1 : w k ≠ ⟨1, by omega⟩ := fun h ↦ hk_ne1 (w.injective (h.trans hpos.symm))
  have hwk_ge2 : 2 ≤ (w k).val := by
    by_contra hlt2
    rcases (by omega : (w k).val = 0 ∨ (w k).val = 1) with h0 | h1
    · exact hwk0 (Fin.ext h0)
    · exact hwk1 (Fin.ext h1)
  have hwk_in : w k ∈ afterVal := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwk_ge2, by omega⟩
  have hk_not_after : k ∉ afterIdx := by
    simp only [afterIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_le]; omega
  have hsub_low : (insert k afterIdx).image w ⊆ afterVal := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hwk_in
    · rw [Finset.mem_filter] at hu'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hafter_ge2 u hu'.2, hafter_le u hu'.2⟩
  have hcard_afterIdx : afterIdx.card = n - r := card_filter_ge_fin n r hrn
  have hcard_afterVal : afterVal.card = n - r := by
    have hsub :
        afterVal = Finset.univ.filter fun y : Fin n ↦ 2 ≤ y.val ∧ y.val < 2 + (n - r) := by
      ext y; simp only [afterVal, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
    rw [hsub]
    exact card_filter_range_fin n 2 (n - r) (by omega)
  have hle := Finset.card_le_card hsub_low
  rw [Finset.card_image_of_injective _ w.injective, Finset.card_insert_of_notMem hk_not_after,
    hcard_afterIdx, hcard_afterVal] at hle
  omega

private lemma fact21_after_inc {n r : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n)
    {π : Perm (Fin n)} (hπ : π ∈ cyclicAvoidsFinset n PatternPerm.perm2431 PatternPerm.perm1324)
    (hpos : π.standardCycleForm (mem_cyclicAvoidsFinset.mp hπ).isFullCycle (by omega)
      ⟨r - 1, by omega⟩ = ⟨1, by omega⟩) :
    let w := π.standardCycleForm (mem_cyclicAvoidsFinset.mp hπ).isFullCycle (by omega)
    2 < r → ∀ i j : Fin n, r ≤ i.val → i < j → w i < w j := by
  intro w hr2 i j hri hij
  have hall := mem_cyclicAvoidsFinset.mp hπ
  have hw_avoid : ∀ s : Fin n,
      (w * finRotate n ^ (s : ℕ)).AvoidsPattern PatternPerm.perm1324 := fun s ↦ by
    rcases (isCycleAvoidingAll_iff_forall_shift π _ _).mp hall with ⟨_, _, _, hsh⟩
    simpa only [cycleFormPerm_apply_standardCycleForm] using hsh s
  have hgt_aft := fact21_before_gt_after hn hr hrn hπ hpos
  have hafter_ge2 := fact21_after_ge2 hn hr hrn hπ hpos
  have hi_lt := i.isLt; have hj_lt := j.isLt; have hij' : i.val < j.val := hij
  by_contra hnot
  have hne : w i ≠ w j := fun heq ↦ hij.ne (w.injective heq)
  have hji : w j < w i := lt_of_le_of_ne (not_lt.mp hnot) hne.symm
  have hshift :=
    (avoidsPattern_perm1324_iff (w * finRotate n ^ ((⟨r - 1, by omega⟩ : Fin n) : ℕ))).mp
      (hw_avoid ⟨r - 1, by omega⟩)
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨i.val - (r - 1), by omega⟩
  let p2 : Fin n := ⟨j.val - (r - 1), by omega⟩
  let p3 : Fin n := ⟨n - r + 2, by omega⟩
  apply hshift p0 p1 p2 p3
    (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
  have hv0 : (w * finRotate n ^ ((⟨r - 1, by omega⟩ : Fin n) : ℕ)) p0 = w ⟨r - 1, by omega⟩ := by
    rw [mul_finRotate_pow_apply w ⟨r - 1, by omega⟩ p0]
    congr 1; ext; dsimp [p0]
    rw [Fin.val_add, Nat.mod_eq_of_lt (by dsimp [p0]; omega)]; simp
  have hv1 : (w * finRotate n ^ ((⟨r - 1, by omega⟩ : Fin n) : ℕ)) p1 = w i := by
    rw [mul_finRotate_pow_apply w ⟨r - 1, by omega⟩ p1]
    congr 1; ext; dsimp [p1]
    rw [Fin.val_add, Nat.mod_eq_of_lt (by dsimp [p1]; omega)]; dsimp [p1]; omega
  have hv2 : (w * finRotate n ^ ((⟨r - 1, by omega⟩ : Fin n) : ℕ)) p2 = w j := by
    rw [mul_finRotate_pow_apply w ⟨r - 1, by omega⟩ p2]
    congr 1; ext; dsimp [p2]
    rw [Fin.val_add, Nat.mod_eq_of_lt (by dsimp [p2]; omega)]; dsimp [p2]; omega
  have hv3 : (w * finRotate n ^ ((⟨r - 1, by omega⟩ : Fin n) : ℕ)) p3 = w ⟨1, by omega⟩ := by
    rw [mul_finRotate_pow_apply w ⟨r - 1, by omega⟩ p3]
    congr 1; ext; dsimp [p3]
    rw [Fin.val_add]; dsimp [p3]
    rw [show (n - r + 2) + (r - 1) = n + 1 by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega : 1 < n)]
  rw [hv0, hv1, hv2, hv3, hpos]
  refine ⟨?_, hji, hgt_aft ⟨1, by omega⟩ i (by simp) (by dsimp; omega) hri⟩
  have hge2 : 2 ≤ (w j).val := hafter_ge2 j (by omega)
  exact Fin.lt_def.mpr (Nat.lt_of_lt_of_le Nat.one_lt_two hge2)

/-- **Fact 2.1**: Let `π ∈ cyclicAvoidsFinset n perm2431 perm1324` with `n ≥ 3`
and suppose `2` (0-indexed `1`) appears at 1-indexed position `r` (`2 ≤ r ≤ n`) in the standard
cycle form `w = π.standardCycleForm hπ (by omega)`. Then:
1. `{c_2, ..., c_{r-1}} = {n - r + 3, ..., n}` (`{n - r + 2, ..., n - 1}` in `Fin n`);
2. `{c_{r+1}, ..., c_n} = {3, ..., n - r + 2}` (`{2, ..., n - r + 1}` in `Fin n`);
3. pointwise bounds on the prefix `c_2, ..., c_{r-1}` and suffix `c_{r+1}, ..., c_n`;
4. if `c_2 ≠ 2` (equivalently `2 < r`), the entries after `2` appear in strictly increasing
   order. -/
theorem fact_cyclicAvoids2431_1324_block_split {n r : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n)
    {π : Perm (Fin n)} (hπ : π ∈ cyclicAvoidsFinset n PatternPerm.perm2431 PatternPerm.perm1324)
    (hpos : π.standardCycleForm (mem_cyclicAvoidsFinset.mp hπ).isFullCycle (by omega)
      ⟨r - 1, by omega⟩ = ⟨1, by omega⟩) :
    let w := π.standardCycleForm (mem_cyclicAvoidsFinset.mp hπ).isFullCycle (by omega)
    ((Finset.univ.filter fun k : Fin n ↦ 1 ≤ k.val ∧ k.val < r - 1).image w =
        Finset.univ.filter fun y : Fin n ↦ n - r + 2 ≤ y.val) ∧
      ((Finset.univ.filter fun k : Fin n ↦ r ≤ k.val).image w =
        Finset.univ.filter fun y : Fin n ↦ 2 ≤ y.val ∧ y.val ≤ n - r + 1) ∧
      (∀ k : Fin n, 1 ≤ k.val → k.val < r - 1 → n - r + 2 ≤ (w k).val) ∧
      (∀ k : Fin n, r ≤ k.val → 2 ≤ (w k).val ∧ (w k).val ≤ n - r + 1) ∧
      (w ⟨1, by omega⟩ ≠ ⟨1, by omega⟩ → ∀ i j : Fin n, r ≤ i.val → i < j → w i < w j) := by
  intro w
  have hbefore_ge := fact21_before_ge hn hr hrn hπ hpos
  have hafter_ge2 := fact21_after_ge2 hn hr hrn hπ hpos
  have hafter_le := fact21_after_le hn hr hrn hπ hpos
  have hafter_inc := fact21_after_inc hn hr hrn hπ hpos
  have himg_before :
      (Finset.univ.filter fun k : Fin n ↦ 1 ≤ k.val ∧ k.val < r - 1).image w =
        Finset.univ.filter fun y : Fin n ↦ n - r + 2 ≤ y.val := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      rw [Finset.mem_filter] at hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbefore_ge k hk.2.1 hk.2.2⟩
    · rw [Finset.card_image_of_injective _ w.injective]
      have hsub :
          (Finset.univ.filter fun k : Fin n ↦ 1 ≤ k.val ∧ k.val < r - 1) =
            Finset.univ.filter fun k : Fin n ↦ 1 ≤ k.val ∧ k.val < 1 + (r - 2) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
      rw [hsub, card_filter_range_fin n 1 (r - 2) (by omega),
        card_filter_ge_fin n (n - r + 2) (by omega)]
      omega
  have himg_after :
      (Finset.univ.filter fun k : Fin n ↦ r ≤ k.val).image w =
        Finset.univ.filter fun y : Fin n ↦ 2 ≤ y.val ∧ y.val ≤ n - r + 1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      rw [Finset.mem_filter] at hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hafter_ge2 k hk.2, hafter_le k hk.2⟩
    · rw [Finset.card_image_of_injective _ w.injective, card_filter_ge_fin n r hrn]
      have hsub :
          (Finset.univ.filter fun y : Fin n ↦ 2 ≤ y.val ∧ y.val ≤ n - r + 1) =
            Finset.univ.filter fun y : Fin n ↦ 2 ≤ y.val ∧ y.val < 2 + (n - r) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
      rw [hsub, card_filter_range_fin n 2 (n - r) (by omega)]
  have hc2_inc : w ⟨1, by omega⟩ ≠ ⟨1, by omega⟩ →
      ∀ i j : Fin n, r ≤ i.val → i < j → w i < w j := by
    intro hne
    have hr2 : 2 < r := by
      by_contra hle
      have hr_eq : r = 2 := by omega
      have hidx : (⟨1, by omega⟩ : Fin n) = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      exact hne (hidx ▸ hpos)
    exact hafter_inc hr2
  exact ⟨himg_before, himg_after, hbefore_ge, fun k hkr ↦ ⟨hafter_ge2 k hkr, hafter_le k hkr⟩,
    hc2_inc⟩

end Fact21

end Papers.arxiv_2409_17482
