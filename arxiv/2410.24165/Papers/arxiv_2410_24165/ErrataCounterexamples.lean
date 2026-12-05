module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Ross, "Egyptian fractions on
   groups", arXiv:2410.24165, https://arxiv.org/abs/2410.24165. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Field.Basic
public import Papers.arxiv_2410_24165.Defs
public import Papers.arxiv_2410_24165.RealApplications

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Counterexamples to Literal Statements of Example 2 and Corollary 2

This module provides compiling genuine-carrier counterexamples demonstrating two statement
errata in `main.tex` (`arXiv:2410.24165`), documented in
`README.md#formalization-notes`:

1. **Example 2 (`main.tex:122-124`)**: Under the literal hypothesis that `B ⊆ (0, ∞)` is a
   discrete topological subspace (accumulating at `1 ∈ (0, ∞)` outside `B`),
   `weightedEgyptianSet A B` need not be locally cofinite at `0`, and `T \ (0, ε)` uses
   `b ≤ a / ε` rather than strict `b < a / ε` when `a / b = ε`.
2. **Corollary 2 (`main.tex:142-143`, proof `146-147`)**: Under the literal hypothesis that
   `B_i ⊆ (0, ∞)` are discrete topological subspaces and `A_i ⊆ (0, ∞)` are finite, for
   `n = 2` there exist `A_0, A_1, B_0, B_1` such that `E_2 = T_0 + T_1` contains
   `ℚ ∩ (2, 3)` and therefore is not nowhere dense in `ℝ`.

## Main declarations

- `example2_not_lcf0_counterexample`: discrete `B ⊆ (0, ∞)` with `weightedEgyptianSet {1} B`
  not locally cofinite at `0`.
- `example2_strict_lt_counterexample`: boundary discrepancy at `b = a / ε` between
  `T \ (0, ε)` and `{a / b | b ∈ B, b < a / ε}`.
- `corollary2_not_nowhereDense_counterexample`: finite `A_0, A_1 ⊆ (0, ∞)` and discrete
  `B_0, B_1 ⊆ (0, ∞)` such that `E_2` is not nowhere dense in `ℝ`.

## Source correspondence

- `main.tex` (`arXiv:2410.24165`), Section 2:
  - Example 2 (`main.tex:122-124`): `example2_not_lcf0_counterexample`,
    `example2_strict_lt_counterexample`.
  - Corollary 2 (`main.tex:142-143`): `corollary2_not_nowhereDense_counterexample`.

## Formalization Notes

Documents and disproves the literal un-repaired formulations of Example 2 and Corollary 2.
-/

public section

namespace Papers.arxiv_2410_24165

open MeasureTheory Set Topology

section Example2Counterexamples

/-- Taking `A = {1}` and `B = {1 + 1 / (k + 1) | k ∈ ℕ} ⊆ (0, ∞)` gives a finite subset
`A ⊆ (0, ∞)` and a discrete topological subspace `B ⊆ (0, ∞)` (accumulating at `1 ∈ (0, ∞)`
outside `B`) such that `weightedEgyptianSet A B` is not locally cofinite at `0`. -/
theorem example2_not_lcf0_counterexample :
    ∃ A B : Set ℝ, A.Finite ∧ A ⊆ Set.Ioi 0 ∧ B ⊆ Set.Ioi 0 ∧ DiscreteTopology B ∧
      ¬ IsLocallyCofiniteAtZero (weightedEgyptianSet A B) := by
  let A : Set ℝ := {1}
  let bseq : ℕ → ℝ := fun k ↦ 1 + ((k + 1 : ℝ))⁻¹
  let B : Set ℝ := Set.range bseq
  have hb_inj : Function.Injective bseq := by
    intro j k hjk
    dsimp [bseq] at hjk
    have hinv : ((j + 1 : ℝ))⁻¹ = ((k + 1 : ℝ))⁻¹ := add_left_cancel hjk
    have hnat : (j + 1 : ℝ) = k + 1 := inv_injective hinv
    exact Nat.cast_injective (show (j : ℝ) = k by linarith)
  have hb_pos : ∀ k, 0 < bseq k := fun k ↦ by positivity
  have hB_disc : DiscreteTopology B := by
    rw [discreteTopology_iff_singleton_mem_nhds]
    rintro ⟨x, k, rfl⟩
    let δ : ℝ := ((k + 1 : ℝ))⁻¹ - ((k + 2 : ℝ))⁻¹
    have hδ : 0 < δ := by
      dsimp [δ]
      rw [sub_pos]
      exact inv_strictAnti₀ (by positivity) (by linarith)
    rw [nhds_subtype, Filter.mem_comap]
    refine ⟨Metric.ball (bseq k) δ, Metric.ball_mem_nhds _ hδ, ?_⟩
    rintro ⟨y, j, rfl⟩ hy
    have hdist : |bseq j - bseq k| < δ := by
      simpa [Metric.mem_ball, Real.dist_eq] using hy
    have hj_eq_k : j = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hjk | hkj
      · rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
        · omega
        · have hle : j + 1 ≤ k := hjk
          have hstep : ((k + 1 : ℝ))⁻¹ + δ ≤ ((j + 1 : ℝ))⁻¹ := by
            have hk_le : (j + 1 : ℝ) ≤ k := by exact_mod_cast hle
            have h1 : ((k : ℝ))⁻¹ ≤ ((j + 1 : ℝ))⁻¹ :=
              inv_anti₀ (by positivity) hk_le
            have h2 : 2 * ((k + 1 : ℝ))⁻¹ - ((k + 2 : ℝ))⁻¹ ≤ ((k : ℝ))⁻¹ := by
              have ha : (0 : ℝ) < k := by positivity
              have hb : (0 : ℝ) < k + 1 := by positivity
              have hc : (0 : ℝ) < k + 2 := by positivity
              rw [← sub_nonneg]
              field_simp
              nlinarith
            dsimp [δ]
            linarith
          have hsub : bseq j - bseq k ≥ δ := by
            dsimp [bseq]
            linarith
          rw [abs_of_nonneg (by linarith)] at hdist
          linarith
      · have hle : k + 1 ≤ j := hkj
        have hinv_le : ((j + 1 : ℝ))⁻¹ ≤ ((k + 2 : ℝ))⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hle)
        have hsub : bseq k - bseq j ≥ δ := by
          dsimp [bseq, δ]
          linarith
        rw [abs_of_nonpos (by linarith)] at hdist
        linarith
    exact Set.mem_singleton_iff.mpr (Subtype.ext (congrArg bseq hj_eq_k))
  refine ⟨A, B, Set.finite_singleton 1, ?_, ?_, hB_disc, ?_⟩
  · intro a ha
    rw [Set.mem_singleton_iff.mp ha]
    norm_num
  · rintro _ ⟨k, rfl⟩
    exact hb_pos k
  · intro hlcf
    have hfin : (weightedEgyptianSet A B \ Set.Ioo (-1 / 2 : ℝ) (1 / 2)).Finite :=
      hlcf.sdiff_finite isOpen_Ioo (by norm_num)
    have himg_sub : (fun k : ℕ ↦ 1 / bseq k) '' Set.univ ⊆
        weightedEgyptianSet A B \ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
      rintro _ ⟨k, -, rfl⟩
      refine ⟨mem_weightedEgyptianSet_iff.mpr ⟨1, rfl, bseq k, ⟨k, rfl⟩, rfl⟩, ?_⟩
      simp only [Set.mem_Ioo, not_and, not_lt]
      intro _
      have hb_le : bseq k ≤ 2 := by
        dsimp [bseq]
        have h1 : ((k + 1 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        linarith
      rw [le_div_iff₀ (hb_pos k)]
      linarith
    have hinf : ((fun k : ℕ ↦ 1 / bseq k) '' Set.univ).Infinite := by
      refine Set.infinite_univ.image ?_
      intro j _ k _ hjk
      have hdiv : bseq j = bseq k := by
        have := congrArg Inv.inv hjk
        simpa [one_div] using this
      exact hb_inj hdiv
    exact hinf (hfin.subset himg_sub)

/-- For `A = {1}`, `B = {2}`, and `ε = 1 / 2`, the element `1 / 2` lies in
`weightedEgyptianSet A B \ Set.Ioo 0 (1 / 2)` but not in
`⋃ a ∈ A, (fun b ↦ a / b) '' {b ∈ B | b < a / (1 / 2)}`. -/
theorem example2_strict_lt_counterexample :
    let A : Set ℝ := {1}
    let B : Set ℝ := {2}
    let ε : ℝ := 1 / 2
    (1 / 2 : ℝ) ∈ weightedEgyptianSet A B \ Set.Ioo 0 ε ∧
      (1 / 2 : ℝ) ∉ ⋃ a ∈ A, (fun b : ℝ ↦ a / b) '' {b ∈ B | b < a / ε} := by
  refine ⟨⟨mem_weightedEgyptianSet_iff.mpr ⟨1, rfl, 2, rfl, by norm_num⟩, ?_⟩, ?_⟩
  · intro h
    rw [Set.mem_Ioo] at h
    linarith [h.2]
  · simp

end Example2Counterexamples

section Corollary2Counterexample

private lemma exists_rat_enum_Ioo_two_three :
    ∃ q : ℕ → ℚ, (∀ k, (2 : ℝ) < (q k : ℝ) ∧ (q k : ℝ) < 3) ∧
      ∀ r : ℚ, (2 : ℝ) < (r : ℝ) → (r : ℝ) < 3 → ∃ k, q k = r := by
  let S : Set ℚ := {r : ℚ | (2 : ℝ) < (r : ℝ) ∧ (r : ℝ) < 3}
  have hS_ne : S.Nonempty := ⟨5 / 2, by norm_num, by norm_num⟩
  obtain ⟨f, hf⟩ := (Set.to_countable S).exists_surjective hS_ne
  refine ⟨fun k ↦ (f k).1, fun k ↦ (f k).2, fun r hr2 hr3 ↦ ?_⟩
  obtain ⟨k, hk⟩ := hf ⟨r, hr2, hr3⟩
  exact ⟨k, congrArg Subtype.val hk⟩

private lemma exists_avoiding_point (qval : ℝ) (L : List (ℝ × ℝ)) :
    ∃ x ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2),
      ∀ (j : ℕ) (hj : j < L.length),
        let p := L[j]
        let r : ℝ := (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ j
        x ∉ Set.Icc (p.1 - r) (p.1 + r) ∧
          x ∉ Set.Icc (qval - p.2 - r) (qval - p.2 + r) := by
  let r : ℕ → ℝ := fun j ↦ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ j
  let bad₁ : Fin L.length → Set ℝ := fun j ↦ Set.Icc (L[j].1 - r j.1) (L[j].1 + r j.1)
  let bad₂ : Fin L.length → Set ℝ :=
    fun j ↦ Set.Icc (qval - L[j].2 - r j.1) (qval - L[j].2 + r j.1)
  let bad : Set ℝ := (⋃ j : Fin L.length, bad₁ j) ∪ (⋃ j : Fin L.length, bad₂ j)
  have hvol_bad₁ : ∀ j : Fin L.length, volume (bad₁ j) = ENNReal.ofReal (2 * r j.1) := by
    intro j
    rw [Real.volume_Icc]
    ring_nf
  have hvol_bad₂ : ∀ j : Fin L.length, volume (bad₂ j) = ENNReal.ofReal (2 * r j.1) := by
    intro j
    rw [Real.volume_Icc]
    ring_nf
  have hr_nonneg : ∀ j : ℕ, 0 ≤ r j := fun j ↦ by positivity
  have hgeom : ∑ j : Fin L.length, (4 * r j.1) < 1 := by
    have hsum_eq : ∑ j : Fin L.length, (4 * r j.1) =
        (1 / 4 : ℝ) * ∑ j ∈ Finset.range L.length, (1 / 2 : ℝ) ^ j := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (1 / 2 : ℝ) ^ j) L.length, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [r]
      ring
    have hsum_lt : ∑ j ∈ Finset.range L.length, (1 / 2 : ℝ) ^ j < 2 := by
      have hid : ∀ m : ℕ,
          ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ m := by
        intro m
        induction m with
        | zero => norm_num
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          ring
      rw [hid L.length]
      have hpos : (0 : ℝ) < 2 * (1 / 2 : ℝ) ^ L.length := by positivity
      linarith
    rw [hsum_eq]
    linarith
  have hvol_bad : volume bad < volume (Set.Ioo (1 / 2 : ℝ) (3 / 2)) := by
    have hle : volume bad ≤
        ∑ j : Fin L.length, ENNReal.ofReal (4 * r j.1) := by
      calc volume bad
          ≤ volume (⋃ j : Fin L.length, bad₁ j) + volume (⋃ j : Fin L.length, bad₂ j) :=
            measure_union_le _ _
        _ ≤ (∑ j : Fin L.length, volume (bad₁ j)) + (∑ j : Fin L.length, volume (bad₂ j)) :=
            add_le_add (measure_iUnion_fintype_le volume bad₁)
              (measure_iUnion_fintype_le volume bad₂)
        _ = ∑ j : Fin L.length, (ENNReal.ofReal (2 * r j.1) + ENNReal.ofReal (2 * r j.1)) := by
            simp_rw [hvol_bad₁, hvol_bad₂, Finset.sum_add_distrib]
        _ = ∑ j : Fin L.length, ENNReal.ofReal (4 * r j.1) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            ring_nf
    have hsum_ofReal : ∑ j : Fin L.length, ENNReal.ofReal (4 * r j.1) =
        ENNReal.ofReal (∑ j : Fin L.length, (4 * r j.1)) :=
      (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity).symm
    have hvol_Ioo : volume (Set.Ioo (1 / 2 : ℝ) (3 / 2)) = ENNReal.ofReal 1 := by
      rw [Real.volume_Ioo]
      norm_num
    rw [hsum_ofReal] at hle
    rw [hvol_Ioo]
    exact lt_of_le_of_lt hle (ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hgeom)
  have hnot_sub : ¬ Set.Ioo (1 / 2 : ℝ) (3 / 2) ⊆ bad := fun hsub ↦
    (measure_mono hsub).not_gt hvol_bad
  obtain ⟨x, hxIoo, hx_not⟩ := Set.not_subset.mp hnot_sub
  refine ⟨x, hxIoo, fun j hj ↦ ?_⟩
  have h1 : x ∉ bad₁ ⟨j, hj⟩ := fun h ↦ hx_not (Or.inl (Set.mem_iUnion.mpr ⟨⟨j, hj⟩, h⟩))
  have h2 : x ∉ bad₂ ⟨j, hj⟩ := fun h ↦ hx_not (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hj⟩, h⟩))
  exact ⟨h1, h2⟩

private noncomputable def nextPair (qval : ℝ) (L : List (ℝ × ℝ)) : ℝ × ℝ :=
  let x := (exists_avoiding_point qval L).choose
  (x, qval - x)

private lemma exists_pos_le_finset_dist (s : ℕ → ℝ) (j : ℕ)
    (hne : ∀ k < j, s k ≠ s j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k ∈ Finset.range j, δ ≤ |s k - s j| := by
  have haux : ∀ m : ℕ, m ≤ j →
      ∃ δ : ℝ, 0 < δ ∧ ∀ k ∈ Finset.range m, δ ≤ |s k - s j| := by
    intro m hm
    induction m with
    | zero => exact ⟨1, one_pos, fun k hk ↦ by simp at hk⟩
    | succ m ih =>
      obtain ⟨δ, hδ, hle⟩ := ih (Nat.le_of_succ_le hm)
      have hne_m : s m ≠ s j := hne m hm
      have hm_pos : 0 < |s m - s j| := abs_pos.mpr (sub_ne_zero.mpr hne_m)
      refine ⟨min δ |s m - s j|, lt_min hδ hm_pos, fun k hk ↦ ?_⟩
      rcases Finset.mem_range.mp hk with hlt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hk_lt | rfl
      · exact (min_le_left _ _).trans (hle k (Finset.mem_range.mpr hk_lt))
      · exact min_le_right _ _
  exact haux j le_rfl

private lemma discrete_of_separated_seq (s : ℕ → ℝ) (r : ℕ → ℝ) (hr : ∀ j, 0 < r j)
    (hsep : ∀ j k, j < k → r j < |s k - s j|) :
    DiscreteTopology (Set.range s) := by
  rw [discreteTopology_iff_singleton_mem_nhds]
  rintro ⟨_, j, rfl⟩
  have hne : ∀ k < j, s k ≠ s j := by
    intro k hk heq
    have := hsep k j hk
    rw [heq, sub_self, abs_zero] at this
    linarith [hr k]
  obtain ⟨δ₀, hδ₀, hle⟩ := exists_pos_le_finset_dist s j hne
  let δ : ℝ := min δ₀ (r j)
  have hδ : 0 < δ := lt_min hδ₀ (hr j)
  rw [nhds_subtype, Filter.mem_comap]
  refine ⟨Metric.ball (s j) δ, Metric.ball_mem_nhds _ hδ, ?_⟩
  rintro ⟨_, k, rfl⟩ hk
  have hdist : |s k - s j| < δ := by
    simpa [Metric.mem_ball, Real.dist_eq] using hk
  have hkj : k = j := by
    by_contra hne_kj
    rcases lt_or_gt_of_ne hne_kj with hlt | hgt
    · have h1 : δ₀ ≤ |s k - s j| := hle k (Finset.mem_range.mpr hlt)
      linarith [min_le_left δ₀ (r j)]
    · have h2 : r j < |s k - s j| := hsep j k hgt
      linarith [min_le_right δ₀ (r j)]
  exact Set.mem_singleton_iff.mpr (Subtype.ext (congrArg s hkj))

private lemma discrete_inv_image_of_pos {X : Set ℝ} (hX_pos : X ⊆ Set.Ioi 0)
    (hX_disc : DiscreteTopology X) : DiscreteTopology (Inv.inv '' X) := by
  rw [discreteTopology_iff_singleton_mem_nhds]
  rintro ⟨_, x, hx, rfl⟩
  have hnhds : ({⟨x, hx⟩} : Set X) ∈ 𝓝 (⟨x, hx⟩ : X) :=
    discreteTopology_iff_singleton_mem_nhds.mp hX_disc ⟨x, hx⟩
  rw [nhds_subtype, Filter.mem_comap] at hnhds
  obtain ⟨t, ht_nhds, ht_sub⟩ := hnhds
  have hx_pos : 0 < x := hX_pos hx
  have hx_inv_ne : x⁻¹ ≠ 0 := inv_ne_zero hx_pos.ne'
  have hcont : ContinuousAt Inv.inv x⁻¹ := continuousAt_inv₀ hx_inv_ne
  have ht_pre : Inv.inv ⁻¹' t ∈ 𝓝 x⁻¹ := by
    apply hcont.preimage_mem_nhds
    simpa [inv_inv] using ht_nhds
  rw [nhds_subtype, Filter.mem_comap]
  refine ⟨Inv.inv ⁻¹' t, ht_pre, ?_⟩
  rintro ⟨_, y, hy, rfl⟩ hy_mem
  have hy_eq : (⟨y, hy⟩ : X) = ⟨x, hx⟩ := Set.mem_singleton_iff.mp <| ht_sub <| by
    change y⁻¹⁻¹ ∈ t at hy_mem
    rwa [inv_inv] at hy_mem
  exact Set.mem_singleton_iff.mpr (Subtype.ext (congrArg (fun p : X ↦ (p : ℝ)⁻¹) hy_eq))

private noncomputable def pairSeq (q : ℕ → ℚ) : ℕ → List (ℝ × ℝ)
  | 0 => []
  | k + 1 => pairSeq q k ++ [nextPair (q k : ℝ) (pairSeq q k)]

private lemma pairSeq_length (q : ℕ → ℚ) (k : ℕ) : (pairSeq q k).length = k := by
  induction k with
  | zero => rfl
  | succ m ih => simp [pairSeq, ih]

private lemma pairSeq_getElem_lt (q : ℕ → ℚ) {j k : ℕ} (hjk : j < k) :
    (pairSeq q k)[j]? = some (nextPair (q j : ℝ) (pairSeq q j)) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hjm | rfl
    · have hm_len : j < (pairSeq q m).length := by
        rw [pairSeq_length]
        exact hjm
      change (pairSeq q m ++ [nextPair (q m : ℝ) (pairSeq q m)])[j]? = _
      rw [List.getElem?_append_left hm_len, ih hjm]
    · have hm_len : (pairSeq q j).length = j := pairSeq_length q j
      change (pairSeq q j ++ [nextPair (q j : ℝ) (pairSeq q j)])[j]? = _
      rw [List.getElem?_append_right hm_len.le, hm_len, Nat.sub_self]
      rfl

/-- There exist finite sets `A_0, A_1 ⊆ (0, ∞)` and discrete topological subspaces
`B_0, B_1 ⊆ (0, ∞)` such that the `2`-term weighted Egyptian set `E_2 = T_0 + T_1` is dense
in `(2, 3)` and therefore not nowhere dense in `ℝ`. -/
theorem corollary2_not_nowhereDense_counterexample :
    ∃ A B : Fin 2 → Set ℝ,
      (∀ k, (A k).Finite) ∧ (∀ k, A k ⊆ Set.Ioi 0) ∧
      (∀ k, B k ⊆ Set.Ioi 0) ∧ (∀ k, DiscreteTopology (B k)) ∧
      ¬ IsNowhereDense (egyptianSum (fun k ↦ weightedEgyptianSet (A k) (B k))) := by
  obtain ⟨q, hq_bounds, hq_surj⟩ := exists_rat_enum_Ioo_two_three
  let seq : ℕ → List (ℝ × ℝ) := pairSeq q
  let x : ℕ → ℝ := fun k ↦ (nextPair (q k : ℝ) (seq k)).1
  let y : ℕ → ℝ := fun k ↦ (nextPair (q k : ℝ) (seq k)).2
  have hx_mem : ∀ k, x k ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) := fun k ↦
    (exists_avoiding_point (q k : ℝ) (seq k)).choose_spec.1
  have hy_eq : ∀ k, y k = (q k : ℝ) - x k := fun _ ↦ rfl
  have hx_pos : ∀ k, 0 < x k := fun k ↦ by linarith [(hx_mem k).1]
  have hy_pos : ∀ k, 0 < y k := fun k ↦ by
    rw [hy_eq]
    linarith [(hx_mem k).2, (hq_bounds k).1]
  let r : ℕ → ℝ := fun j ↦ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ j
  have hr_pos : ∀ j, 0 < r j := fun j ↦ by positivity
  have hget : ∀ (j k : ℕ) (hjk : j < k),
      (seq k)[j]'((pairSeq_length q k).symm ▸ hjk) = (x j, y j) := by
    intro j k hjk
    have heq := pairSeq_getElem_lt q hjk
    have hj_len : j < (seq k).length := (pairSeq_length q k).symm ▸ hjk
    rw [List.getElem?_eq_getElem hj_len] at heq
    exact Option.some.inj heq
  have hx_sep : ∀ j k, j < k → r j < |x k - x j| := by
    intro j k hjk
    have hk_len : j < (seq k).length := (pairSeq_length q k).symm ▸ hjk
    have hav := (exists_avoiding_point (q k : ℝ) (seq k)).choose_spec.2 j hk_len
    have hget_jk := hget j k hjk
    dsimp only at hav
    rw [hget_jk] at hav
    have hnot : x k ∉ Set.Icc (x j - r j) (x j + r j) := hav.1
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · rw [abs_of_neg (by linarith [hr_pos j])]
      linarith
    · rw [abs_of_pos (by linarith [hr_pos j])]
      linarith
  have hy_sep : ∀ j k, j < k → r j < |y k - y j| := by
    intro j k hjk
    have hk_len : j < (seq k).length := (pairSeq_length q k).symm ▸ hjk
    have hav := (exists_avoiding_point (q k : ℝ) (seq k)).choose_spec.2 j hk_len
    have hget_jk := hget j k hjk
    dsimp only at hav
    rw [hget_jk] at hav
    have hnot : x k ∉ Set.Icc ((q k : ℝ) - y j - r j) ((q k : ℝ) - y j + r j) := hav.2
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    have hdiff : y k - y j = ((q k : ℝ) - y j) - x k := by
      rw [hy_eq]
      ring
    rcases hnot with hlt | hgt
    · rw [hdiff, abs_of_pos (by linarith [hr_pos j])]
      linarith
    · rw [hdiff, abs_of_neg (by linarith [hr_pos j])]
      linarith
  have hX_disc : DiscreteTopology (Set.range x) :=
    discrete_of_separated_seq x r hr_pos hx_sep
  have hY_disc : DiscreteTopology (Set.range y) :=
    discrete_of_separated_seq y r hr_pos hy_sep
  let B₁ : Set ℝ := Inv.inv '' Set.range x
  let B₂ : Set ℝ := Inv.inv '' Set.range y
  have hX_pos : Set.range x ⊆ Set.Ioi 0 := by
    rintro _ ⟨k, rfl⟩; exact hx_pos k
  have hY_pos : Set.range y ⊆ Set.Ioi 0 := by
    rintro _ ⟨k, rfl⟩; exact hy_pos k
  have hB₁_disc : DiscreteTopology B₁ := discrete_inv_image_of_pos hX_pos hX_disc
  have hB₂_disc : DiscreteTopology B₂ := discrete_inv_image_of_pos hY_pos hY_disc
  let A : Fin 2 → Set ℝ := fun _ ↦ {1}
  let B : Fin 2 → Set ℝ := fun k ↦ if k = 0 then B₁ else B₂
  refine ⟨A, B, fun _ ↦ Set.finite_singleton 1, ?_, ?_, ?_, ?_⟩
  · intro _ _ ha
    rw [Set.mem_singleton_iff.mp ha]
    norm_num
  · intro k b hb
    fin_cases k
    · rcases hb with ⟨_, ⟨j, rfl⟩, rfl⟩
      exact inv_pos.mpr (hx_pos j)
    · rcases hb with ⟨_, ⟨j, rfl⟩, rfl⟩
      exact inv_pos.mpr (hy_pos j)
  · intro k
    fin_cases k
    · simpa [B] using hB₁_disc
    · simpa [B] using hB₂_disc
  · intro hnwd
    let E := egyptianSum (fun k ↦ weightedEgyptianSet (A k) (B k))
    have hq_mem : ∀ k, (q k : ℝ) ∈ E := by
      intro k
      dsimp [E]
      rw [mem_egyptianSum_iff]
      refine ⟨![x k, y k], fun i ↦ ?_, ?_⟩
      · fin_cases i
        · exact mem_weightedEgyptianSet_iff.mpr
            ⟨1, rfl, (x k)⁻¹, ⟨x k, ⟨k, rfl⟩, rfl⟩, by simp [div_inv_eq_mul]⟩
        · exact mem_weightedEgyptianSet_iff.mpr
            ⟨1, rfl, (y k)⁻¹, ⟨y k, ⟨k, rfl⟩, rfl⟩, by simp [div_inv_eq_mul]⟩
      · simp [List.ofFn_succ, hy_eq]
    have hIoo_sub : Set.Ioo (2 : ℝ) 3 ⊆ closure E := by
      intro z hz
      rw [mem_closure_iff]
      intro u hu hzu
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu z hzu
      let lo : ℝ := max 2 (z - ε)
      let hi : ℝ := min 3 (z + ε)
      have hlohi : lo < hi := by
        dsimp [lo, hi]
        refine lt_min ?_ ?_ <;> refine max_lt ?_ ?_ <;> linarith [hz.1, hz.2]
      obtain ⟨r₀, hr_lo, hr_hi⟩ := exists_rat_btwn hlohi
      have hr2 : (2 : ℝ) < (r₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hr_lo
      have hr3 : (r₀ : ℝ) < 3 := lt_of_lt_of_le hr_hi (min_le_left _ _)
      obtain ⟨k, rfl⟩ := hq_surj r₀ hr2 hr3
      have hball_mem : (q k : ℝ) ∈ Metric.ball z ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor
        · linarith [le_max_right (2 : ℝ) (z - ε), hr_lo]
        · linarith [min_le_right (3 : ℝ) (z + ε), hr_hi]
      exact ⟨(q k : ℝ), hball hball_mem, hq_mem k⟩
    have hint : Set.Ioo (2 : ℝ) 3 ⊆ interior (closure E) :=
      interior_maximal hIoo_sub isOpen_Ioo
    have h52 : (5 / 2 : ℝ) ∈ interior (closure E) := hint (by norm_num)
    change interior (closure E) = ∅ at hnwd
    rw [hnwd] at h52
    exact h52

end Corollary2Counterexample

end Papers.arxiv_2410_24165
