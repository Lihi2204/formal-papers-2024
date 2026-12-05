module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, Paul Großkopf, Benoît Loridant,
and Wolfgang Steiner, "Intersecting the Twin dragon with rational lines", arXiv:2402.18371 (v1),
https://arxiv.org/abs/2402.18371v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2402_18371.RationalLines
public import Papers.arxiv_2402_18371.VerticalLines

/-!
# Specific Vertical Rational Lines (`Δ_{1,0,-1/4}` and `Δ_{1,0,-1/5}`) and Hausdorff Dimension

This module formalizes the vertical line example `Δ_{1,0,-1/4}` and Theorems 3.3 and 3.4
(including the 2-state boundary automaton of Figure `\label{f:5}`) from Section 3 of Shigeki
Akiyama, Paul Großkopf, Benoît Loridant, and Wolfgang Steiner, *Intersecting the Twin dragon with
rational lines* (`arXiv:2402.18371v1`):

1. **Line `Δ_{1,0,-1/4}` (`twindragon.tex:395-401`)**: `K ∩ Δ_{1,0,-1/4}` decomposes into the three
   closed vertical intervals `-1/4 + ([-9/10, -13/20] ∪ [-2/5, 1/10] ∪ [7/20, 3/5]) i`.
2. **Theorem 3.3 (`\label{f:5}`, `twindragon.tex:406-436`)**: `K ∩ Δ_{1,0,-1/5}` is the set of
   points `-1/5 + (∑_{k=1}^∞ d_k / (-4)^k) i` with `d_k ∈ {-2, 0, 1, 3}`, and
   `∂K ∩ Δ_{1,0,-1/5}` is recognized by the 2-state co-deterministic Büchi automaton of
   Figure `\label{f:5}`.
3. **Theorem 3.4 (`twindragon.tex:438-454`)**: `dim_H(K ∩ Δ_{1,0,-1/5}) = 1` (since `{-2, 0, 1, 3}`
   is a complete residue system modulo `4`, giving nonempty interior in `ℝ`) and
   `dim_H(∂K ∩ Δ_{1,0,-1/5}) = log 3 / log 4 > s - 1`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2402_18371`:

* `twinDragon_inter_planarLine_neg_quarter`,
  `twinDragon_inter_planarLine_neg_three_sixteenths`,
  `exists_mem_twinDragon_inter_neg_three_sixteenths_not_tail_Icc`.
* `negFifthDigits`, `negFifthDigits_def`, `mem_negFifthDigits_iff`, `negFifthRealCoding`,
  `negFifthRealCoding_def`, `continuous_negFifthRealCoding`, `negFifthRealCoding_eq_homCodingMap`,
  `negFifthRealTile`, `negFifthRealTile_def`, `isCompact_negFifthRealTile`,
  `nonempty_interior_negFifthRealTile`, `negFifthVertMap`, `negFifthVertMap_def`,
  `isometry_negFifthVertMap`.
* `twinDragon_inter_planarLine_neg_fifth`, `twinDragon_inter_planarLine_neg_fifth_eq_image`,
  `negFifthBoundaryAutomaton`, `negFifthBoundaryAutomaton_def`,
  `isCoDeterministic_negFifthBoundaryAutomaton`, `adjacencyMatrix_negFifthBoundaryAutomaton_eq`,
  `isIrreducible_adjacencyMatrix_negFifthBoundaryAutomaton`, `perronRoot_negFifthBoundaryAutomaton`,
  `frontier_twinDragon_inter_planarLine_neg_fifth`,
  `mem_frontier_twinDragon_inter_planarLine_neg_fifth_iff`.
* `dimH_twinDragon_inter_planarLine_neg_fifth`,
  `dimH_frontier_twinDragon_inter_planarLine_neg_fifth`,
  `dimH_frontier_twinDragon_sub_one_lt_dimH_frontier_neg_fifth`,
  `nonempty_frontier_twinDragon_inter_planarLine_neg_fifth`.

## Source correspondence

* `arXiv:2402.18371v1`, Section 3, lines 395–454 (Theorems 3.3 and 3.4, Figure `\label{f:5}`).

## Formalization notes

None for theorem statements (see `Papers/arxiv_2402_18371/README.md`,
`twinDragon_inter_planarLine_neg_three_sixteenths`, and
`exists_mem_twinDragon_inter_neg_three_sixteenths_not_tail_Icc` for the repaired characterization
and counterexample at `twindragon.tex:403`).
-/

public section

namespace Papers.arxiv_2402_18371

open Computability
open scoped Pointwise Matrix ENNReal NNReal Topology

/-! ### Section 1: Base-`(-4)` Uniqueness for Digits in `{-2, -1, 0, 1, 2, 3}` -/

private lemma summable_real_div_negFour_bdd {x : ℕ → ℝ} {M : ℝ} (hx : ∀ k, |x k| ≤ M) :
    Summable (fun k : ℕ ↦ x k / (-4 : ℝ) ^ (k + 1)) := by
  have hgeom : Summable (fun k : ℕ ↦ M * (1 / 4 : ℝ) ^ (k + 1)) := by
    simpa [pow_succ] using
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_right
        (1 / 4 : ℝ)).mul_left M
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, show |(-4 : ℝ)| = 4 by norm_num,
    div_eq_mul_inv, one_div, inv_pow]
  exact mul_le_mul_of_nonneg_right (hx k) (by positivity)

private lemma tsum_one_div_four_pow : (∑' j : ℕ, (1 / 4 : ℝ) ^ (j + 1)) = 1 / 3 := by
  have h := tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1)
  have hshift : (∑' j : ℕ, (1 / 4 : ℝ) ^ (j + 1)) =
      (1 / 4 : ℝ) * ∑' j : ℕ, (1 / 4 : ℝ) ^ j := by
    rw [← tsum_mul_left]; exact tsum_congr fun j ↦ by ring
  rw [hshift, h]; norm_num

private lemma tsum_shift_negFour_eq_neg_int_of_zero {c : ℕ → ℤ}
    (hc : ∀ k, |c k| ≤ 3) (hsum : (∑' k : ℕ, (c k : ℝ) / (-4 : ℝ) ^ (k + 1)) = 0) (n : ℕ) :
    (∑' j : ℕ, (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1)) =
      ((-∑ k ∈ Finset.range n, c k * (-4 : ℤ) ^ (n - 1 - k) : ℤ) : ℝ) := by
  have hs : Summable (fun k : ℕ ↦ (c k : ℝ) / (-4 : ℝ) ^ (k + 1)) :=
    summable_real_div_negFour_bdd (M := 3) fun k ↦ by exact_mod_cast hc k
  have hs' : Summable (fun j : ℕ ↦ (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1)) :=
    summable_real_div_negFour_bdd (M := 3) fun j ↦ by exact_mod_cast hc (n + j)
  have hsplit := hs.sum_add_tsum_nat_add n
  have hmul : (-4 : ℝ) ^ n * (∑ i ∈ Finset.range n, (c i : ℝ) / (-4 : ℝ) ^ (i + 1) +
      ∑' i : ℕ, (c (i + n) : ℝ) / (-4 : ℝ) ^ (i + n + 1)) = 0 := by
    rw [hsplit, hsum, mul_zero]
  have hhead : (-4 : ℝ) ^ n * ∑ i ∈ Finset.range n, (c i : ℝ) / (-4 : ℝ) ^ (i + 1) =
      ((∑ k ∈ Finset.range n, c k * (-4 : ℤ) ^ (n - 1 - k) : ℤ) : ℝ) := by
    rw [Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hpow : (-4 : ℝ) ^ n = (-4 : ℝ) ^ (k + 1) * (-4 : ℝ) ^ (n - 1 - k) := by
      rw [← pow_add]; congr 1; omega
    have hne : (-4 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hpow]; field_simp [hne]; push_cast; ring
  have htail : (-4 : ℝ) ^ n * ∑' i : ℕ, (c (i + n) : ℝ) / (-4 : ℝ) ^ (i + n + 1) =
      ∑' j : ℕ, (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have hpow : (-4 : ℝ) ^ (j + n + 1) = (-4 : ℝ) ^ n * (-4 : ℝ) ^ (j + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, add_comm j n, mul_div_assoc', mul_div_mul_left _ _ (pow_ne_zero n (by norm_num))]
  rw [mul_add, hhead, htail] at hmul
  push_cast at hmul ⊢; linarith

private lemma eq_zero_of_tsum_negFour_eq_zero_of_Icc {c : ℕ → ℤ}
    (hc : ∀ k, -2 ≤ c k ∧ c k ≤ 3)
    (hsum : (∑' k : ℕ, (c k : ℝ) / (-4 : ℝ) ^ (k + 1)) = 0) :
    ∀ k : ℕ, c k = 0 := by
  have hc3 : ∀ k, |c k| ≤ 3 := fun k ↦ abs_le.mpr ⟨by linarith [(hc k).1], (hc k).2⟩
  have hgeom : Summable (fun j : ℕ ↦ (3 : ℝ) * (1 / 4 : ℝ) ^ (j + 1)) := by
    simpa [pow_succ] using
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_right
        (1 / 4 : ℝ)).mul_left 3
  have hts_geom : (∑' j : ℕ, (3 : ℝ) * (1 / 4 : ℝ) ^ (j + 1)) = 1 := by
    rw [tsum_mul_left, tsum_one_div_four_pow]; norm_num
  have htail0 : ∀ n : ℕ, (∑' j : ℕ, (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1)) = 0 := fun n ↦ by
    have hs : Summable (fun j : ℕ ↦ (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1)) :=
      summable_real_div_negFour_bdd (M := 3) fun j ↦ by exact_mod_cast hc3 (n + j)
    have hint := tsum_shift_negFour_eq_neg_int_of_zero hc3 hsum n
    set M := -∑ k ∈ Finset.range n, c k * (-4 : ℤ) ^ (n - 1 - k)
    have hle1 : |∑' j : ℕ, (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1)| ≤ 1 := by
      have hnorm : ‖∑' j : ℕ, (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1)‖ ≤
          ∑' j : ℕ, (3 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) := by
        refine (norm_tsum_le_tsum_norm hs.norm).trans
          (Summable.tsum_le_tsum (fun j ↦ ?_) hs.norm hgeom)
        rw [Real.norm_eq_abs, abs_div, abs_pow, show |(-4 : ℝ)| = 4 by norm_num,
          div_eq_mul_inv, one_div, inv_pow]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc3 (n + j)) (by positivity)
      rw [← Real.norm_eq_abs, ← hts_geom]; exact hnorm
    have hM_le : |M| ≤ 1 := by exact_mod_cast (hint ▸ hle1)
    have hM_ne1 : M ≠ 1 := by
      intro hM1
      have hts1 : (∑' j : ℕ, (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1)) = 1 := by
        rw [hint, hM1]; norm_num
      have hdiff : (∑' j : ℕ, ((3 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) -
          (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1))) = 0 := by
        rw [hgeom.tsum_sub hs, hts_geom, hts1, sub_self]
      have hnn : ∀ j : ℕ, 0 ≤ (3 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) -
          (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1) := fun j ↦ by
        have habs : |(c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1)| ≤ (3 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) := by
          rw [abs_div, abs_pow, show |(-4 : ℝ)| = 4 by norm_num, div_eq_mul_inv, one_div, inv_pow]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc3 (n + j)) (by positivity)
        linarith [(abs_le.mp habs).2]
      have h0 : (3 : ℝ) * (1 / 4 : ℝ) ^ (0 + 1) -
          (c (n + 0) : ℝ) / (-4 : ℝ) ^ (0 + 1) = 0 := by
        simpa using congr_fun ((hasSum_zero_iff_of_nonneg hnn).mp (hdiff ▸ (hgeom.sub hs).hasSum)) 0
      have hc0 : (c n : ℝ) = -3 := by norm_num at h0; linarith
      have hc0Z : c n = -3 := by exact_mod_cast hc0
      linarith [(hc n).1]
    have hM_ne_neg1 : M ≠ -1 := by
      intro hM1
      have hts1 : (∑' j : ℕ, (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1)) = -1 := by
        rw [hint, hM1]; norm_num
      have hdiff : (∑' j : ℕ, ((3 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) +
          (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1))) = 0 := by
        rw [hgeom.tsum_add hs, hts_geom, hts1]; norm_num
      have hnn : ∀ j : ℕ, 0 ≤ (3 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) +
          (c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1) := fun j ↦ by
        have habs : |(c (n + j) : ℝ) / (-4 : ℝ) ^ (j + 1)| ≤ (3 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) := by
          rw [abs_div, abs_pow, show |(-4 : ℝ)| = 4 by norm_num, div_eq_mul_inv, one_div, inv_pow]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc3 (n + j)) (by positivity)
        linarith [(abs_le.mp habs).1]
      have h1 : (3 : ℝ) * (1 / 4 : ℝ) ^ (1 + 1) +
          (c (n + 1) : ℝ) / (-4 : ℝ) ^ (1 + 1) = 0 := by
        simpa using congr_fun ((hasSum_zero_iff_of_nonneg hnn).mp (hdiff ▸ (hgeom.add hs).hasSum)) 1
      have hc1 : (c (n + 1) : ℝ) = -3 := by norm_num at h1; linarith
      have hc1Z : c (n + 1) = -3 := by exact_mod_cast hc1
      linarith [(hc (n + 1)).1]
    obtain ⟨hM1, hM2⟩ := abs_le.mp hM_le
    have hM0 : M = 0 := by omega
    rw [hint, hM0]; simp
  intro k
  have hs : Summable (fun j : ℕ ↦ (c (k + j) : ℝ) / (-4 : ℝ) ^ (j + 1)) :=
    summable_real_div_negFour_bdd (M := 3) fun j ↦ by exact_mod_cast hc3 (k + j)
  have hsplit := hs.tsum_eq_zero_add
  rw [htail0 k] at hsplit
  have htail_next : (∑' j : ℕ, (c (k + (j + 1)) : ℝ) / (-4 : ℝ) ^ (j + 1 + 1)) =
      (-4 : ℝ)⁻¹ * ∑' j : ℕ, (c ((k + 1) + j) : ℝ) / (-4 : ℝ) ^ (j + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [show k + (j + 1) = (k + 1) + j by omega, pow_succ']; ring
  rw [htail_next, htail0 (k + 1), mul_zero, add_zero, pow_one] at hsplit
  have hck : (c k : ℝ) = 0 := by
    have := congr_arg (· * (-4 : ℝ)) hsplit.symm
    simpa using this
  exact_mod_cast hck

private lemma digit_re_eq_one_of_mem_twinDragonDigits {b : ℂ} (hb : b ∈ twinDragonDigits)
    (hre : b.re = 1) :
    b = 1 - 2 * Complex.I ∨ b = 1 ∨ b = 1 + Complex.I ∨ b = 1 + 3 * Complex.I := by
  simp only [twinDragonDigits_def, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re] at hre <;>
    simp

private lemma digit_re_eq_zero_of_mem_twinDragonDigits {b : ℂ} (hb : b ∈ twinDragonDigits)
    (hre : b.re = 0) :
    b = -2 * Complex.I ∨ b = -Complex.I ∨ b = 0 ∨ b = Complex.I := by
  simp only [twinDragonDigits_def, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re] at hre <;>
    simp

/-! ### Section 2: Vertical Line `Δ_{1,0,-1/4}` and `-1/4 + 1/16` Tail-Digit Witness -/

private lemma hasSum_re_im_and_exists_int_re {b : ℕ → ℂ} (hb : ∀ k, b k ∈ twinDragonDigits) :
    HasSum (fun k : ℕ ↦ (b k).re / (-4 : ℝ) ^ (k + 1)) (negFourSeries b).re ∧
      HasSum (fun k : ℕ ↦ (b k).im / (-4 : ℝ) ^ (k + 1)) (negFourSeries b).im ∧
      ∃ bre : ℕ → ℤ, ∀ k : ℕ,
        (b k).re = (bre k : ℝ) ∧ bre k ∈ ({-1, 0, 1, 2, 3} : Set ℤ) := by
  have hb_sum : HasSum (fun k : ℕ ↦ b k / (-4 : ℂ) ^ (k + 1)) (negFourSeries b) :=
    (summable_negFourSeries hb).hasSum
  have hcast : ∀ k : ℕ, (-4 : ℂ) ^ (k + 1) = (((-4 : ℝ) ^ (k + 1) : ℝ) : ℂ) := fun k ↦ by
    push_cast; rfl
  have hre_sum : HasSum (fun k : ℕ ↦ (b k).re / (-4 : ℝ) ^ (k + 1)) (negFourSeries b).re := by
    convert Complex.hasSum_re hb_sum using 1
    ext k; rw [hcast k, Complex.div_ofReal_re]
  have him_sum : HasSum (fun k : ℕ ↦ (b k).im / (-4 : ℝ) ^ (k + 1)) (negFourSeries b).im := by
    convert Complex.hasSum_im hb_sum using 1
    ext k; rw [hcast k, Complex.div_ofReal_im]
  choose bre hbre using fun k ↦ show ∃ m : ℤ, (b k).re = (m : ℝ) ∧
      m ∈ ({-1, 0, 1, 2, 3} : Set ℤ) by
    have hm := re_mem_of_mem_twinDragonDigits (hb k)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with h | h | h | h | h
    · exact ⟨-1, by simpa using h, by simp⟩
    · exact ⟨0, by simpa using h, by simp⟩
    · exact ⟨1, by simpa using h, by simp⟩
    · exact ⟨2, by simpa using h, by simp⟩
    · exact ⟨3, by simpa using h, by simp⟩
  exact ⟨hre_sum, him_sum, bre, hbre⟩

private lemma twinDragon_inter_zero_vert_eq_Icc :
    twinDragon ∩ planarLine 1 0 0 =
      {z : ℂ | z.re = 0 ∧ z.im ∈ Set.Icc (-2 / 5 : ℝ) (3 / 5)} := by
  have h := twinDragon_inter_planarLine_vert not_endsInAltZeroOne_zero
  rw [vertLineParam_zero] at h
  ext z
  simp only [h, Set.mem_ofPred_eq, Set.mem_Icc]
  norm_num

/-- Decomposition of `K ∩ Δ_{1, 0, -1/4}` into three closed vertical segments:
`-1/4 + ([-9/10, -13/20] ∪ [-2/5, 1/10] ∪ [7/20, 3/5]) i`. -/
theorem twinDragon_inter_planarLine_neg_quarter :
    twinDragon ∩ planarLine 1 0 (-1 / 4) =
      {z : ℂ | z.re = -1 / 4 ∧
        z.im ∈ Set.Icc (-9 / 10 : ℝ) (-13 / 20) ∪
          Set.Icc (-2 / 5 : ℝ) (1 / 10) ∪
          Set.Icc (7 / 20 : ℝ) (3 / 5)} := by
  have hdecomp : twinDragon ∩ planarLine 1 0 (-1 / 4) =
      ⋃ b ∈ ({1 - 2 * Complex.I, 1, 1 + Complex.I, 1 + 3 * Complex.I} : Finset ℂ),
        (fun w : ℂ ↦ (w + b) / (-4 : ℂ)) '' (twinDragon ∩ planarLine 1 0 0) := by
    ext z
    simp only [Set.mem_inter_iff, mem_planarLine_iff, one_mul, zero_mul, add_zero,
      Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, Set.mem_image, exists_prop]
    constructor
    · rintro ⟨hzK, hz_re⟩
      rw [mem_twinDragon_iff_baseNegFour_tsum] at hzK
      rcases hzK with ⟨b, hb, rfl⟩
      obtain ⟨hre_sum, _, bre, hbre⟩ := hasSum_re_im_and_exists_int_re hb
      let c : ℕ → ℤ := fun k ↦ bre k - if k = 0 then 1 else 0
      have hc_bd : ∀ k, -2 ≤ c k ∧ c k ≤ 3 := fun k ↦ by
        dsimp only [c]
        rcases (hbre k).2 with h | h | h | h | h <;> rw [h] <;> split_ifs <;> omega
      have hc_sum : (∑' k : ℕ, (c k : ℝ) / (-4 : ℝ) ^ (k + 1)) = 0 := by
        have h1 : (∑' k : ℕ, (c k : ℝ) / (-4 : ℝ) ^ (k + 1)) =
            (∑' k : ℕ, (b k).re / (-4 : ℝ) ^ (k + 1)) -
              ∑' k : ℕ, ((if k = 0 then (1 : ℝ) else 0) / (-4 : ℝ) ^ (k + 1)) := by
          have hs1 : Summable (fun k : ℕ ↦ (b k).re / (-4 : ℝ) ^ (k + 1)) := hre_sum.summable
          have hs2 : Summable (fun k : ℕ ↦ (if k = 0 then (1 : ℝ) else 0) / (-4 : ℝ) ^ (k + 1)) :=
            summable_real_div_negFour_bdd (M := 1) fun k ↦ by split_ifs <;> norm_num
          rw [← hs1.tsum_sub hs2]
          refine tsum_congr fun k ↦ ?_
          dsimp only [c]; rw [(hbre k).1]; split_ifs <;> push_cast <;> ring
        have h2 : (∑' k : ℕ, ((if k = 0 then (1 : ℝ) else 0) / (-4 : ℝ) ^ (k + 1))) = -1 / 4 := by
          rw [tsum_eq_single 0]
          · simp; norm_num
          · intro k hk; simp [hk]
        rw [h1, hre_sum.tsum_eq, hz_re, h2]; norm_num
      have hc0 := eq_zero_of_tsum_negFour_eq_zero_of_Icc hc_bd hc_sum
      have hb0_re : (b 0).re = 1 := by
        have h0 : c 0 = 0 := hc0 0
        dsimp only [c] at h0; simp at h0
        rw [(hbre 0).1]; exact_mod_cast show bre 0 = 1 by omega
      have hbtail_re : ∀ j : ℕ, (b (j + 1)).re = 0 := fun j ↦ by
        have hj : c (j + 1) = 0 := hc0 (j + 1)
        dsimp only [c] at hj; simp at hj
        rw [(hbre (j + 1)).1]; exact_mod_cast show bre (j + 1) = 0 by omega
      let w : ℂ := negFourSeries (fun j ↦ b (j + 1))
      have hwK : w ∈ twinDragon := by
        rw [mem_twinDragon_iff_baseNegFour_tsum]
        exact ⟨fun j ↦ b (j + 1), fun j ↦ hb (j + 1), rfl⟩
      have hw_re : w.re = 0 := by
        obtain ⟨hwre, _, _, _⟩ := hasSum_re_im_and_exists_int_re (fun j ↦ hb (j + 1))
        have h0 : HasSum (fun j : ℕ ↦ (b (j + 1)).re / (-4 : ℝ) ^ (j + 1)) 0 := by
          convert hasSum_zero using 1
          ext j; rw [hbtail_re j, zero_div]
        exact hwre.unique h0
      have hsplit := (summable_negFourSeries hb).tsum_eq_zero_add
      have htail_eq : (∑' j : ℕ, b (j + 1) / (-4 : ℂ) ^ (j + 1 + 1)) = w / (-4 : ℂ) := by
        dsimp only [w]; rw [negFourSeries_def, div_eq_mul_inv, ← tsum_mul_right]
        refine tsum_congr fun j ↦ ?_
        rw [pow_succ', div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      have hcod : negFourSeries b = (w + b 0) / (-4 : ℂ) := by
        rw [negFourSeries_def, hsplit, htail_eq]; ring
      refine ⟨b 0, ?_, w, ⟨hwK, hw_re⟩, hcod.symm⟩
      rcases digit_re_eq_one_of_mem_twinDragonDigits (hb 0) hb0_re with h | h | h | h <;> simp [h]
    · rintro ⟨d, hd, w, ⟨hwK, hw_re⟩, rfl⟩
      rw [mem_twinDragon_iff_baseNegFour_tsum] at hwK
      rcases hwK with ⟨b', hb', rfl⟩
      let b : ℕ → ℂ := fun k ↦ if k = 0 then d else b' (k - 1)
      have hd_mem : d ∈ twinDragonDigits := by
        rcases hd with rfl | rfl | rfl | rfl <;> simp [twinDragonDigits_def]
      have hb_mem : ∀ k, b k ∈ twinDragonDigits := fun k ↦ by
        dsimp only [b]; split_ifs; exacts [hd_mem, hb' _]
      have hsplit := (summable_negFourSeries hb_mem).tsum_eq_zero_add
      have htail_eq : (∑' j : ℕ, b (j + 1) / (-4 : ℂ) ^ (j + 1 + 1)) =
          negFourSeries b' / (-4 : ℂ) := by
        rw [negFourSeries_def, div_eq_mul_inv, ← tsum_mul_right]
        refine tsum_congr fun j ↦ ?_
        have hj0 : j + 1 ≠ 0 := Nat.succ_ne_zero j
        dsimp only [b]
        simp only [hj0, ↓reduceIte, Nat.add_sub_cancel, pow_succ', div_eq_mul_inv, mul_inv]
        ring
      have heq : (negFourSeries b' + d) / (-4 : ℂ) = negFourSeries b := by
        conv_rhs => rw [negFourSeries_def, hsplit, htail_eq]
        dsimp only [b]; simp; ring
      refine ⟨?_, ?_⟩
      · rw [heq, mem_twinDragon_iff_baseNegFour_tsum]; exact ⟨b, hb_mem, rfl⟩
      · have hd_re : d.re = 1 := by rcases hd with rfl | rfl | rfl | rfl <;> simp
        have hdiv : ((negFourSeries b' + d) / (-4 : ℂ)).re =
            (negFourSeries b').re / (-4 : ℝ) + d.re / (-4 : ℝ) := by
          rw [show (-4 : ℂ) = ((-4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, Complex.add_re]
          ring
        rw [hdiv, hw_re, hd_re]; norm_num
  rw [hdecomp, twinDragon_inter_zero_vert_eq_Icc]
  ext z
  simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, Set.mem_image,
    Set.mem_ofPred_eq, exists_prop, Set.mem_union, Set.mem_Icc]
  have hdiv_im : ∀ w d : ℂ, ((w + d) / (-4 : ℂ)).re = (w.re + d.re) / (-4 : ℝ) ∧
      ((w + d) / (-4 : ℂ)).im = (w.im + d.im) / (-4 : ℝ) := fun w d ↦ by
    rw [show (-4 : ℂ) = ((-4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, Complex.div_ofReal_im,
      Complex.add_re, Complex.add_im]
    exact ⟨rfl, rfl⟩
  constructor
  · rintro ⟨d, hd, w, ⟨hw_re, hw_im1, hw_im2⟩, rfl⟩
    rcases hd with rfl | rfl | rfl | rfl
    · refine ⟨by rw [(hdiv_im _ _).1, hw_re]; simp; norm_num, Or.inr ?_⟩
      rw [(hdiv_im _ _).2]; simp; constructor <;> linarith
    · refine ⟨by rw [(hdiv_im _ _).1, hw_re]; simp; norm_num, Or.inl (Or.inr ?_)⟩
      rw [(hdiv_im _ _).2]; simp; constructor <;> linarith
    · refine ⟨by rw [(hdiv_im _ _).1, hw_re]; simp; norm_num, Or.inl (Or.inr ?_)⟩
      rw [(hdiv_im _ _).2]; simp; constructor <;> linarith
    · refine ⟨by rw [(hdiv_im _ _).1, hw_re]; simp; norm_num, Or.inl (Or.inl ?_)⟩
      rw [(hdiv_im _ _).2]; simp; constructor <;> linarith
  · rintro ⟨hz_re, (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩⟩
    · refine ⟨1 + 3 * Complex.I, Or.inr (Or.inr (Or.inr rfl)),
        ((-4 : ℝ) * z.im - 3 : ℝ) * Complex.I, ⟨by simp, by simp; constructor <;> linarith⟩, ?_⟩
      apply Complex.ext
      · rw [(hdiv_im _ _).1]; simp; linarith
      · rw [(hdiv_im _ _).2]; simp
    · by_cases hmid : z.im ≤ -3 / 20
      · refine ⟨1 + Complex.I, Or.inr (Or.inr (Or.inl rfl)),
           ((-4 : ℝ) * z.im - 1 : ℝ) * Complex.I, ⟨by simp, by simp; constructor <;> linarith⟩, ?_⟩
        apply Complex.ext
        · rw [(hdiv_im _ _).1]; simp; linarith
        · rw [(hdiv_im _ _).2]; simp
      · refine ⟨1, Or.inr (Or.inl rfl),
          ((-4 : ℝ) * z.im : ℝ) * Complex.I, ⟨by simp, by simp; constructor <;> linarith⟩, ?_⟩
        apply Complex.ext
        · rw [(hdiv_im _ _).1]; simp; linarith
        · rw [(hdiv_im _ _).2]; simp
    · refine ⟨1 - 2 * Complex.I, Or.inl rfl,
        ((-4 : ℝ) * z.im + 2 : ℝ) * Complex.I, ⟨by simp, by simp; constructor <;> linarith⟩, ?_⟩
      apply Complex.ext
      · rw [(hdiv_im _ _).1]; simp; linarith
      · rw [(hdiv_im _ _).2]; simp

/-- Exact base-`(-4)` digit characterization of `K ∩ Δ_{1, 0, -1/4 + 1/16}`: a complex number `z`
lies in `K ∩ Δ_{1, 0, -1/4 + 1/16}` if and only if `z.re = -1 / 4 + 1 / 16` and `z.im` admits a
base-`(-4)` series expansion with `d_0, d_1 ∈ {-2, 0, 1, 3}` and `d_k ∈ {-2, -1, 0, 1}` for all
`k ≥ 2`. -/
theorem twinDragon_inter_planarLine_neg_three_sixteenths :
    twinDragon ∩ planarLine 1 0 (-1 / 4 + 1 / 16) =
      {z : ℂ | z.re = -1 / 4 + 1 / 16 ∧
        ∃ d : ℕ → ℤ,
          d 0 ∈ ({-2, 0, 1, 3} : Set ℤ) ∧
          d 1 ∈ ({-2, 0, 1, 3} : Set ℤ) ∧
          (∀ k ≥ 2, d k ∈ ({-2, -1, 0, 1} : Set ℤ)) ∧
          HasSum (fun k : ℕ ↦ (d k : ℝ) / (-4 : ℝ) ^ (k + 1)) z.im} := by
  have htwo_tsum : (∑' k : ℕ, (if k < 2 then (1 : ℝ) else 0) / (-4 : ℝ) ^ (k + 1)) =
      -1 / 4 + 1 / 16 := by
    rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
      rw [Finset.mem_range] at hk; simp [show ¬ k < 2 by omega]]
    simp [Finset.sum_range_succ]; norm_num
  have htwo_summ : Summable (fun k : ℕ ↦ (if k < 2 then (1 : ℝ) else 0) / (-4 : ℝ) ^ (k + 1)) :=
    summable_real_div_negFour_bdd (M := 1) fun k ↦ by split_ifs <;> norm_num
  ext z
  simp only [Set.mem_inter_iff, mem_planarLine_iff, one_mul, zero_mul, add_zero, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hzK, hz_re⟩
    refine ⟨hz_re, ?_⟩
    rw [mem_twinDragon_iff_baseNegFour_tsum] at hzK
    rcases hzK with ⟨b, hb, rfl⟩
    obtain ⟨hre_sum, him_sum, bre, hbre⟩ := hasSum_re_im_and_exists_int_re hb
    let c : ℕ → ℤ := fun k ↦ bre k - if k < 2 then 1 else 0
    have hc_bd : ∀ k, -2 ≤ c k ∧ c k ≤ 3 := fun k ↦ by
      dsimp only [c]; rcases (hbre k).2 with h | h | h | h | h <;> rw [h] <;> split_ifs <;> omega
    have hc_sum : (∑' k : ℕ, (c k : ℝ) / (-4 : ℝ) ^ (k + 1)) = 0 := by
      have hsub : (fun k : ℕ ↦ (c k : ℝ) / (-4 : ℝ) ^ (k + 1)) =
          fun k ↦ (b k).re / (-4 : ℝ) ^ (k + 1) -
            (if k < 2 then (1 : ℝ) else 0) / (-4 : ℝ) ^ (k + 1) := by
        ext k; dsimp only [c]; rw [(hbre k).1]; split_ifs <;> push_cast <;> ring
      rw [hsub, hre_sum.summable.tsum_sub htwo_summ, hre_sum.tsum_eq, hz_re, htwo_tsum, sub_self]
    have hc0 := eq_zero_of_tsum_negFour_eq_zero_of_Icc hc_bd hc_sum
    have hb_re : ∀ k, (b k).re = if k < 2 then 1 else 0 := fun k ↦ by
      have hck := hc0 k; dsimp only [c] at hck; rw [(hbre k).1]
      split_ifs at hck ⊢ <;> exact_mod_cast show bre k = _ by omega
    choose d hd using fun k : ℕ ↦ show ∃ m : ℤ, (b k).im = (m : ℝ) ∧
        (k < 2 → m ∈ ({-2, 0, 1, 3} : Set ℤ)) ∧
        (2 ≤ k → m ∈ ({-2, -1, 0, 1} : Set ℤ)) by
      by_cases hk : k < 2
      · rcases digit_re_eq_one_of_mem_twinDragonDigits (hb k) (by simpa [hk] using hb_re k) with
            h | h | h | h
        exacts [⟨-2, by simp [h], fun _ ↦ by simp, fun h2 ↦ by omega⟩,
          ⟨0, by simp [h], fun _ ↦ by simp, fun h2 ↦ by omega⟩,
          ⟨1, by simp [h], fun _ ↦ by simp, fun h2 ↦ by omega⟩,
          ⟨3, by simp [h], fun _ ↦ by simp, fun h2 ↦ by omega⟩]
      · rcases digit_re_eq_zero_of_mem_twinDragonDigits (hb k) (by simpa [hk] using hb_re k) with
            h | h | h | h
        exacts [⟨-2, by simp [h], fun h2 ↦ absurd h2 hk, fun _ ↦ by simp⟩,
          ⟨-1, by simp [h], fun h2 ↦ absurd h2 hk, fun _ ↦ by simp⟩,
          ⟨0, by simp [h], fun h2 ↦ absurd h2 hk, fun _ ↦ by simp⟩,
          ⟨1, by simp [h], fun h2 ↦ absurd h2 hk, fun _ ↦ by simp⟩]
    refine ⟨d, (hd 0).2.1 (by omega), (hd 1).2.1 (by omega), fun k hk ↦ (hd k).2.2 hk, ?_⟩
    simpa only [fun k ↦ (hd k).1] using him_sum
  · rintro ⟨hz_re, d, hd0, hd1, hdtail, hsum⟩
    refine ⟨?_, hz_re⟩
    let b : ℕ → ℂ := fun k ↦ (if k < 2 then (1 : ℂ) else 0) + (d k : ℂ) * Complex.I
    have hb : ∀ k, b k ∈ twinDragonDigits := fun k ↦ by
      rcases lt_or_ge k 2 with hk | hk
      · interval_cases k
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd0
          rcases hd0 with h | h | h | h <;> simp [b, h, twinDragonDigits_def, sub_eq_add_neg]
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd1
          rcases hd1 with h | h | h | h <;> simp [b, h, twinDragonDigits_def, sub_eq_add_neg]
      · have hdk := hdtail k hk
        have hk0 : (if k < 2 then (1 : ℂ) else 0) = 0 := by split_ifs <;> [omega; rfl]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdk
        dsimp only [b]; rw [hk0, zero_add]
        rcases hdk with h | h | h | h <;> simp [h, twinDragonDigits_def]
    obtain ⟨hre_sum, him_sum, _, _⟩ := hasSum_re_im_and_exists_int_re hb
    have hre_eq : (negFourSeries b).re = z.re := by
      have h1 : (fun k : ℕ ↦ (b k).re / (-4 : ℝ) ^ (k + 1)) =
          fun k ↦ (if k < 2 then (1 : ℝ) else 0) / (-4 : ℝ) ^ (k + 1) := by
        ext k; dsimp only [b]; split_ifs <;> simp
      rw [← hre_sum.tsum_eq, h1, htwo_tsum, hz_re]
    have him_eq : (negFourSeries b).im = z.im := by
      have h1 : (fun k : ℕ ↦ (b k).im / (-4 : ℝ) ^ (k + 1)) =
          fun k ↦ (d k : ℝ) / (-4 : ℝ) ^ (k + 1) := by
        ext k; dsimp only [b]; split_ifs <;> simp
      exact (h1 ▸ him_sum).unique hsum
    rw [show z = negFourSeries b from Complex.ext hre_eq.symm him_eq.symm,
      mem_twinDragon_iff_baseNegFour_tsum]
    exact ⟨b, hb, rfl⟩

/-- There exists a point `z ∈ K ∩ Δ_{1, 0, -1/4 + 1/16}` (namely `-3/16 + (23/32)i`, arising from
digits `b_0 = 1 - 2i`, `b_1 = 1 + 3i`, `b_2 = -2i`, and `b_k = 0` for `k ≥ 3`, since zero-real-part
digits in `D` have imaginary parts in `{-2, -1, 0, 1}`) whose imaginary part admits no base-`(-4)`
expansion with `d_0, d_1 ∈ {-2, 0, 1, 3}` and `d_k ∈ {-1, 0, 1, 2}` for all `k ≥ 2`. -/
theorem exists_mem_twinDragon_inter_neg_three_sixteenths_not_tail_Icc :
    ∃ z ∈ twinDragon ∩ planarLine 1 0 (-1 / 4 + 1 / 16),
      ¬ ∃ d : ℕ → ℤ,
        d 0 ∈ ({-2, 0, 1, 3} : Set ℤ) ∧
        d 1 ∈ ({-2, 0, 1, 3} : Set ℤ) ∧
        (∀ k ≥ 2, d k ∈ ({-1, 0, 1, 2} : Set ℤ)) ∧
        HasSum (fun k : ℕ ↦ (d k : ℝ) / (-4 : ℝ) ^ (k + 1)) z.im := by
  let b : ℕ → ℂ := fun k ↦
    if k = 0 then 1 - 2 * Complex.I
    else if k = 1 then 1 + 3 * Complex.I
    else if k = 2 then -2 * Complex.I
    else 0
  have hb : ∀ k, b k ∈ twinDragonDigits := fun k ↦ by
    dsimp only [b]
    split_ifs <;> norm_num [twinDragonDigits_def, sub_eq_add_neg]
  have hval : negFourSeries b = (-3 / 16 : ℂ) + (23 / 32 : ℂ) * Complex.I := by
    rw [negFourSeries_def, tsum_eq_sum (s := Finset.range 3) fun k hk ↦ by
      rw [Finset.mem_range] at hk
      simp only [b, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega,
        ↓reduceIte, zero_div]]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    dsimp only [b]
    norm_num
    ring
  refine ⟨negFourSeries b, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_twinDragon_iff_baseNegFour_tsum]; exact ⟨b, hb, rfl⟩
  · rw [mem_planarLine_iff, hval]; simp; norm_num
  · rintro ⟨d, hd0, hd1, hdtail, hsum⟩
    have hzim : (negFourSeries b).im = 23 / 32 := by rw [hval]; simp
    rw [hzim] at hsum
    have hs : Summable (fun k : ℕ ↦ (d k : ℝ) / (-4 : ℝ) ^ (k + 1)) := hsum.summable
    have hsplit := hs.sum_add_tsum_nat_add 3
    rw [hsum.tsum_eq] at hsplit
    have hd0_ge : (-2 : ℝ) ≤ (d 0 : ℝ) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd0
      rcases hd0 with h | h | h | h <;> rw [h] <;> norm_num
    have hd1_le : (d 1 : ℝ) ≤ 3 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd1
      rcases hd1 with h | h | h | h <;> rw [h] <;> norm_num
    have hd2_ge : (-1 : ℝ) ≤ (d 2 : ℝ) := by
      have hd2 := hdtail 2 (by omega)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd2
      rcases hd2 with h | h | h | h <;> rw [h] <;> norm_num
    have hhead : ∑ i ∈ Finset.range 3, (d i : ℝ) / (-4 : ℝ) ^ (i + 1) ≤ 45 / 64 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
      linarith
    have hmaj : Summable (fun j : ℕ ↦ (2 / 64 : ℝ) * (1 / 4 : ℝ) ^ (j + 1)) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_right
        (1 / 4 : ℝ)).mul_left (2 / 64 : ℝ) |>.congr fun j ↦ by rw [pow_succ]
    have htail_le : (∑' j : ℕ, (d (j + 3) : ℝ) / (-4 : ℝ) ^ (j + 3 + 1)) ≤ 1 / 96 := by
      have hle := Summable.tsum_le_tsum (fun j ↦ by
        have hdj := hdtail (j + 3) (by omega)
        have habs : |(d (j + 3) : ℝ)| ≤ 2 := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdj
          rcases hdj with h | h | h | h <;> rw [h] <;> norm_num
        calc (d (j + 3) : ℝ) / (-4 : ℝ) ^ (j + 3 + 1)
            ≤ |(d (j + 3) : ℝ) / (-4 : ℝ) ^ (j + 3 + 1)| := le_abs_self _
          _ = |(d (j + 3) : ℝ)| * ((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ (j + 1)) := by
              rw [abs_div, abs_pow, show |(-4 : ℝ)| = 4 by norm_num]
              have hp : (4 : ℝ) ^ (j + 3 + 1) = 64 * (4 : ℝ) ^ (j + 1) := by
                rw [show j + 3 + 1 = 3 + (j + 1) by omega, pow_add]; norm_num
              rw [hp, div_eq_mul_inv, mul_inv, one_div, one_div, inv_pow]
          _ ≤ 2 * ((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ (j + 1)) :=
              mul_le_mul_of_nonneg_right habs (by positivity)
          _ = (2 / 64 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) := by ring)
        (hs.comp_injective fun _ _ h ↦ by omega) hmaj
      dsimp only [Function.comp_def] at hle
      have hm_eq : (∑' j : ℕ, (2 / 64 : ℝ) * (1 / 4 : ℝ) ^ (j + 1)) = 1 / 96 := by
        rw [tsum_mul_left, tsum_one_div_four_pow]; norm_num
      linarith
    linarith

/-! ### Section 3: Line `Δ_{1,0,-1/5}` and 2-State Boundary Automaton -/

/-- The base-`(-4)` imaginary-part digit set `{-2, 0, 1, 3}` for `K ∩ Δ_{1, 0, -1/5}`. -/
@[expose] def negFifthDigits : Finset ℤ := {-2, 0, 1, 3}

theorem negFifthDigits_def : negFifthDigits = {-2, 0, 1, 3} := rfl

@[simp, grind =] theorem mem_negFifthDigits_iff {d : ℤ} :
    d ∈ negFifthDigits ↔ d = -2 ∨ d = 0 ∨ d = 1 ∨ d = 3 := by
  simp [negFifthDigits]

/-- Base-`(-4)` real coding map `d ↦ ∑_{k=0}^∞ d_k / (-4)^{k+1}` on `ℕ → negFifthDigits`. -/
@[expose] noncomputable def negFifthRealCoding (d : ℕ → negFifthDigits) : ℝ :=
  ∑' k : ℕ, ((d k : ℤ) : ℝ) / (-4 : ℝ) ^ (k + 1)

theorem negFifthRealCoding_def (d : ℕ → negFifthDigits) :
    negFifthRealCoding d = ∑' k : ℕ, ((d k : ℤ) : ℝ) / (-4 : ℝ) ^ (k + 1) := rfl

private lemma one_lt_abs_negFour_real : (1 : ℝ) < |(-4 : ℝ)| := by norm_num

/-- `negFifthRealCoding` coincides with the homogeneous radix-`(-4)` similarity coding map over
`negFifthDigits`. -/
theorem negFifthRealCoding_eq_homCodingMap :
    negFifthRealCoding =
      Dynamics.homCodingMap
        (Dynamics.radixSimilarityBranch (-4 : ℝ) (fun d : negFifthDigits ↦ ((d : ℤ) : ℝ))) := by
  funext d
  rw [negFifthRealCoding_def,
    (Dynamics.homCodingMap_radixSimilarityBranch_eq_tsum one_lt_abs_negFour_real
      (fun x : negFifthDigits ↦ ((x : ℤ) : ℝ)) d).2]

/-- `negFifthRealCoding` is continuous on `negFifthDigits^ℕ`. -/
theorem continuous_negFifthRealCoding : Continuous negFifthRealCoding := by
  rw [negFifthRealCoding_eq_homCodingMap]
  exact Dynamics.continuous_homCodingMap (r := (4 : ℝ)⁻¹) (by positivity) (by norm_num) fun a ↦ by
    have h := Dynamics.isContractingSimilarity_radixSimilarityBranch
      one_lt_abs_negFour_real (fun d : negFifthDigits ↦ ((d : ℤ) : ℝ)) a
    rwa [Real.norm_eq_abs, show |(-4 : ℝ)| = 4 by norm_num] at h

/-- The self-similar real digit tile `T = {∑_{k=0}^∞ d_k / (-4)^{k+1} : d_k ∈ {-2, 0, 1, 3}}`. -/
@[expose] noncomputable def negFifthRealTile : Set ℝ := Set.range negFifthRealCoding

theorem negFifthRealTile_def : negFifthRealTile = Set.range negFifthRealCoding := rfl

/-- The real digit tile `negFifthRealTile` is compact in `ℝ`. -/
theorem isCompact_negFifthRealTile : IsCompact negFifthRealTile :=
  isCompact_range continuous_negFifthRealCoding

/-- The real digit tile `negFifthRealTile` is closed in `ℝ`. -/
theorem isClosed_negFifthRealTile : IsClosed negFifthRealTile :=
  isCompact_negFifthRealTile.isClosed

private lemma negFifthRealTile_abs_le_one {y : ℝ} (hy : y ∈ negFifthRealTile) : |y| ≤ 1 := by
  rcases hy with ⟨d, rfl⟩
  have hd_bd : ∀ k : ℕ, |((d k : ℤ) : ℝ)| ≤ 3 := fun k ↦ by
    have hk := mem_negFifthDigits_iff.mp (d k).prop
    rcases hk with h | h | h | h <;> rw [h] <;> norm_num
  have hs : Summable (fun k : ℕ ↦ ((d k : ℤ) : ℝ) / (-4 : ℝ) ^ (k + 1)) :=
    summable_real_div_negFour_bdd hd_bd
  have hgeom : Summable (fun k : ℕ ↦ (3 : ℝ) * (1 / 4 : ℝ) ^ (k + 1)) := by
    simpa [pow_succ] using
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_right
        (1 / 4 : ℝ)).mul_left 3
  have hts : (∑' k : ℕ, (3 : ℝ) * (1 / 4 : ℝ) ^ (k + 1)) = 1 := by
    rw [tsum_mul_left, tsum_one_div_four_pow]; norm_num
  rw [negFifthRealCoding_def, ← Real.norm_eq_abs, ← hts]
  refine (norm_tsum_le_tsum_norm hs.norm).trans (Summable.tsum_le_tsum (fun k ↦ ?_) hs.norm hgeom)
  rw [Real.norm_eq_abs, abs_div, abs_pow, show |(-4 : ℝ)| = 4 by norm_num,
    div_eq_mul_inv, one_div, inv_pow]
  exact mul_le_mul_of_nonneg_right (hd_bd k) (by positivity)

private lemma exists_negFour_rep_negFifthDigits (b : ℤ) :
    ∃ (M : ℕ) (c : ℕ → ℤ), (∀ k, c k ∈ negFifthDigits) ∧ (∀ k ≥ M, c k = 0) ∧
      b = ∑ k ∈ Finset.range M, c k * (-4 : ℤ) ^ k := by
  suffices h : ∀ (n : ℕ) (b : ℤ), b.natAbs ≤ n →
      ∃ (M : ℕ) (c : ℕ → ℤ), (∀ k, c k ∈ negFifthDigits) ∧ (∀ k ≥ M, c k = 0) ∧
        b = ∑ k ∈ Finset.range M, c k * (-4 : ℤ) ^ k from h b.natAbs b le_rfl
  intro n
  induction n with
  | zero =>
    intro b hb
    have hb0 : b = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hb)
    exact ⟨0, fun _ ↦ 0, fun _ ↦ by simp, fun _ _ ↦ rfl, by simp [hb0]⟩
  | succ n ih =>
    intro b hb
    by_cases hneg1 : b = -1
    · refine ⟨2, fun k ↦ if k = 0 then 3 else if k = 1 then 1 else 0,
        fun k ↦ by dsimp only; split_ifs <;> simp,
        fun k hk ↦ by dsimp only; split_ifs <;> omega, ?_⟩
      rw [hneg1, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    · have hmod_cases : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
      let d0 : ℤ := if b % 4 = 2 then -2 else b % 4
      have hd0_mem : d0 ∈ negFifthDigits := by
        dsimp only [d0]; rcases hmod_cases with h | h | h | h <;> simp [h]
      let b' : ℤ := -(b - d0) / 4
      have hb_eq : b = d0 + (-4 : ℤ) * b' := by
        dsimp only [b', d0]; rcases hmod_cases with h | h | h | h <;> omega
      have hb'_le : b'.natAbs ≤ n := by
        have hd0_bd : -2 ≤ d0 ∧ d0 ≤ 3 := by
          dsimp only [d0]; rcases hmod_cases with h | h | h | h <;> rw [h] <;> omega
        omega
      obtain ⟨M, c', hc'mem, hc'0, hb'rep⟩ := ih b' hb'_le
      refine ⟨M + 1, fun k ↦ if k = 0 then d0 else c' (k - 1),
        fun k ↦ by dsimp only; split_ifs; exacts [hd0_mem, hc'mem _],
        fun k hk ↦ by
          dsimp only; split_ifs with h0
          · exact False.elim (by omega)
          · exact hc'0 _ (by omega),
        ?_⟩
      rw [Finset.sum_range_succ', hb_eq, hb'rep, Finset.mul_sum]
      simp only [pow_zero, mul_one, ↓reduceIte]
      rw [add_comm]
      refine congr_arg (· + d0) (Finset.sum_congr rfl fun k _ ↦ ?_)
      have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [hk0, ↓reduceIte, Nat.add_sub_cancel, pow_succ']
      ring

private lemma negFifthRealTile_approx_step (y : ℝ) (n : ℕ) :
    ∃ (w : ℝ) (q : ℤ),
      w ∈ negFifthRealTile ∧ |y - (w + (q : ℝ))| ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n := by
  let ζ : ℝ := (-4 : ℝ) ^ n * y
  let b : ℤ := ⌊ζ + 1 / 2⌋
  have hζb : |ζ - (b : ℝ)| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [Int.floor_le (ζ + 1 / 2)],
      by linarith [Int.lt_floor_add_one (ζ + 1 / 2)]⟩
  obtain ⟨M, c, hc_mem, hc0, hb_eq⟩ := exists_negFour_rep_negFifthDigits b
  let N : ℕ := max (M + 1) n
  let m : ℕ := N - n
  have hpad : b = ∑ k ∈ Finset.range N, c k * (-4 : ℤ) ^ k := by
    rw [hb_eq]
    refine Finset.sum_subset
      (Finset.range_mono (Nat.le_trans (Nat.le_succ M) (Nat.le_max_left (M + 1) n)))
      fun k _ hk ↦ ?_
    rw [Finset.mem_range] at hk; simp [hc0 k (by omega)]
  have hsplit : b = (∑ k ∈ Finset.range n, c k * (-4 : ℤ) ^ k) +
      (-4 : ℤ) ^ n * (∑ j ∈ Finset.range m, c (n + j) * (-4 : ℤ) ^ j) := by
    rw [hpad, show N = n + m from (Nat.add_sub_of_le (Nat.le_max_right _ _)).symm,
      Finset.sum_range_add, Finset.mul_sum]
    exact congr_arg _ (Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring)
  let q : ℤ := ∑ j ∈ Finset.range m, c (n + j) * (-4 : ℤ) ^ j
  let w : ℝ := (∑ k ∈ Finset.range n, ((c k : ℤ) : ℝ) * (-4 : ℝ) ^ k) / (-4 : ℝ) ^ n
  have hw_mem : w ∈ negFifthRealTile := by
    let d : ℕ → negFifthDigits := fun j ↦
      if h : j < n then ⟨c (n - 1 - j), hc_mem _⟩ else ⟨0, by simp⟩
    refine ⟨d, ?_⟩
    rw [negFifthRealCoding_def, tsum_eq_sum (s := Finset.range n) fun j hj ↦ by
      rw [Finset.mem_range] at hj
      have hnot : ¬ j < n := hj
      simp [d, hnot]]
    dsimp only [w]
    rw [← Finset.sum_range_reflect (fun k ↦ ((c k : ℤ) : ℝ) * (-4 : ℝ) ^ k) n, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hd_val : ((d j : ℤ) : ℝ) = ((c (n - 1 - j) : ℤ) : ℝ) := by simp [d, hj]
    rw [hd_val, show (-4 : ℝ) ^ n = (-4 : ℝ) ^ (j + 1) * (-4 : ℝ) ^ (n - 1 - j) by
        rw [← pow_add]; congr 1; omega,
      mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num))]
  have h4n : (-4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hdiff : y - (w + (q : ℝ)) = (ζ - (b : ℝ)) / (-4 : ℝ) ^ n := by
    rw [eq_div_iff h4n]; dsimp only [ζ, w, q]
    have hsplitR : (b : ℝ) = (∑ k ∈ Finset.range n, ((c k : ℤ) : ℝ) * (-4 : ℝ) ^ k) +
        (-4 : ℝ) ^ n * (∑ j ∈ Finset.range m, ((c (n + j) : ℤ) : ℝ) * (-4 : ℝ) ^ j) := by
      exact_mod_cast hsplit
    rw [hsplitR]; push_cast; field_simp [h4n]
  refine ⟨w, q, hw_mem, ?_⟩
  rw [hdiff, abs_div, abs_pow, show |(-4 : ℝ)| = 4 by norm_num, div_eq_mul_inv, one_div,
    ← inv_pow]
  calc |ζ - (b : ℝ)| * 4⁻¹ ^ n
      ≤ (1 / 2) * 4⁻¹ ^ n :=
        mul_le_mul_of_nonneg_right hζb (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹) n)
    _ = 2⁻¹ * (1 / 4) ^ n := by ring

private lemma iUnion_negFifthRealTile_add_int :
    (⋃ m : ℤ, negFifthRealTile + ({(m : ℝ)} : Set ℝ)) = Set.univ := by
  refine Set.eq_univ_of_forall fun y ↦ ?_
  choose w q hw hdist using negFifthRealTile_approx_step y
  let B : ℤ := (⌈|y| + 3⌉₊ : ℤ)
  let S : Finset ℝ := (Finset.Icc (-B) B).image fun m : ℤ ↦ (m : ℝ)
  have hq_mem : ∀ n : ℕ, ((q n : ℤ) : ℝ) ∈ S := fun n ↦ by
    have habs : |((q n : ℤ) : ℝ)| ≤ (B : ℝ) := by
      have hB : |y| + 3 ≤ (B : ℝ) := by exact_mod_cast Nat.le_ceil (|y| + 3)
      have hq_eq : ((q n : ℤ) : ℝ) = y - w n - (y - (w n + (q n : ℝ))) := by ring
      have htri1 : |y - w n - (y - (w n + (q n : ℝ)))| ≤
          |y - w n| + |y - (w n + (q n : ℝ))| := abs_sub _ _
      have hq_abs : |((q n : ℤ) : ℝ)| ≤ |y - w n| + |y - (w n + (q n : ℝ))| :=
        (congr_arg abs hq_eq).trans_le htri1
      have htri2 : |y - w n| ≤ |y| + |w n| := abs_sub _ _
      have hp1 : (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n ≤ 1 := by
        have h4 : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hd1 : |y - (w n + (q n : ℝ))| ≤ 1 := (hdist n).trans hp1
      linarith [negFifthRealTile_abs_le_one (hw n)]
    obtain ⟨hm1, hm2⟩ := abs_le.mp habs
    exact Finset.mem_image.mpr
      ⟨q n, Finset.mem_Icc.mpr ⟨by exact_mod_cast hm1, by exact_mod_cast hm2⟩, rfl⟩
  let F : Set ℝ := ⋃ u ∈ (S : Set ℝ), negFifthRealTile + ({u} : Set ℝ)
  have hF_closed : IsClosed F := S.finite_toSet.isClosed_biUnion fun u _ ↦ by
    rw [Set.add_singleton]
    exact (isCompact_negFifthRealTile.image (continuous_id.add continuous_const)).isClosed
  have htend : Filter.Tendsto (fun n : ℕ ↦ w n + (q n : ℝ)) Filter.atTop (nhds y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (1 / 2 : ℝ)
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [Real.norm_eq_abs, abs_sub_comm]; exact hdist n) h0
  have hyF : y ∈ F := hF_closed.mem_of_tendsto htend <| Filter.Eventually.of_forall fun n ↦
    Set.mem_biUnion (hq_mem n) (by rw [Set.add_singleton]; exact ⟨w n, hw n, rfl⟩)
  rcases Set.mem_iUnion₂.mp hyF with ⟨u, huS, hyu⟩
  rcases Finset.mem_image.mp huS with ⟨m, _, rfl⟩
  exact Set.mem_iUnion.mpr ⟨m, hyu⟩

/-- The real digit tile `negFifthRealTile` has nonempty interior in `ℝ`. -/
theorem nonempty_interior_negFifthRealTile : (interior negFifthRealTile).Nonempty := by
  have hclosed : ∀ m : ℤ, IsClosed (negFifthRealTile + ({(m : ℝ)} : Set ℝ)) := fun m ↦ by
    rw [Set.add_singleton]
    exact (isCompact_negFifthRealTile.image (continuous_id.add continuous_const)).isClosed
  obtain ⟨m, hm⟩ := nonempty_interior_of_iUnion_of_closed hclosed iUnion_negFifthRealTile_add_int
  have himg : negFifthRealTile + ({(m : ℝ)} : Set ℝ) =
      Homeomorph.addRight (m : ℝ) '' negFifthRealTile := Set.add_singleton
  rw [himg, ← (Homeomorph.addRight (m : ℝ)).image_interior] at hm
  rcases hm with ⟨_, y, hy, _⟩
  exact ⟨y, hy⟩

/-- Isometric embedding `y ↦ -1/5 + y i` of `ℝ` onto the vertical line `Δ_{1, 0, -1/5}`. -/
@[expose] noncomputable def negFifthVertMap (y : ℝ) : ℂ := (-1 / 5 : ℝ) + (y : ℂ) * Complex.I

theorem negFifthVertMap_def (y : ℝ) : negFifthVertMap y = (-1 / 5 : ℝ) + (y : ℂ) * Complex.I := rfl

/-- `negFifthVertMap` is an `Isometry` from `ℝ` to `ℂ`. -/
theorem isometry_negFifthVertMap : Isometry negFifthVertMap := by
  refine Isometry.of_dist_eq fun y₁ y₂ ↦ ?_
  rw [Complex.dist_eq, Real.dist_eq, negFifthVertMap_def, negFifthVertMap_def]
  have hsub : ((-1 / 5 : ℝ) + (y₁ : ℂ) * Complex.I) - ((-1 / 5 : ℝ) + (y₂ : ℂ) * Complex.I) =
      ((y₁ - y₂ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]

private lemma tsum_pair_negFour_negFifth {x : ℕ → ℝ}
    (hx : Summable (fun k : ℕ ↦ x k / (-4 : ℝ) ^ (k + 1))) :
    (∑' k : ℕ, x k / (-4 : ℝ) ^ (k + 1)) =
      ∑' m : ℕ, ((-4 * x (2 * m) + x (2 * m + 1)) * (1 / 16 : ℝ) ^ (m + 1)) := by
  let f : ℕ → ℝ := fun k ↦ x k / (-4 : ℝ) ^ (k + 1)
  let g : ℕ → ℝ := fun m ↦ (-4 * x (2 * m) + x (2 * m + 1)) * (1 / 16 : ℝ) ^ (m + 1)
  have hpair : ∀ m : ℕ, f (2 * m) + f (2 * m + 1) = g m := fun m ↦ by
    dsimp [f, g]
    have h1 : (-4 : ℝ) ^ (2 * m + 1) = -(4 * (16 : ℝ) ^ m) := by rw [pow_succ', pow_mul]; norm_num
    have h2 : (-4 : ℝ) ^ (2 * m + 2) = 16 * (16 : ℝ) ^ m := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, pow_succ']; norm_num
    have h3 : (1 / 16 : ℝ) ^ (m + 1) = 1 / (16 * (16 : ℝ) ^ m) := by
      rw [one_div, inv_pow, pow_succ', one_div]
    rw [h1, h2, h3]
    have hpos : (16 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    field_simp [hpos]; ring
  have hpartial : ∀ N : ℕ, ∑ k ∈ Finset.range (2 * N), f k = ∑ m ∈ Finset.range N, g m := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, ← hpair N]; ring
  have hg : Summable g :=
    ((hx.comp_injective fun a b hab ↦ by omega).add
      (hx.comp_injective fun a b hab ↦ by omega)).congr hpair
  have h2N : Filter.Tendsto (fun N : ℕ ↦ 2 * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (f := id) (fun N ↦ by dsimp; omega) Filter.tendsto_id
  have htf : Filter.Tendsto (fun N ↦ ∑ m ∈ Finset.range N, g m) Filter.atTop
      (nhds (∑' k, f k)) := (hx.hasSum.tendsto_sum_nat.comp h2N).congr hpartial
  exact tendsto_nhds_unique htf hg.hasSum.tendsto_sum_nat

private lemma negFifth_eq_tsum_one_div_negFour :
    (-1 / 5 : ℝ) = ∑' k : ℕ, (1 : ℝ) / (-4 : ℝ) ^ (k + 1) := by
  rw [tsum_pair_negFour_negFifth]
  · have h : (∑' m : ℕ, (-4 * (1 : ℝ) + 1) * (1 / 16 : ℝ) ^ (m + 1)) =
        (-3 : ℝ) * ∑' m : ℕ, (1 / 16 : ℝ) ^ (m + 1) := by
      rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by ring
    have h16 : (∑' m : ℕ, (1 / 16 : ℝ) ^ (m + 1)) = 1 / 15 := by
      have hg := tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
        (by norm_num : (1 / 16 : ℝ) < 1)
      have hsh : (∑' m : ℕ, (1 / 16 : ℝ) ^ (m + 1)) =
          (1 / 16 : ℝ) * ∑' m : ℕ, (1 / 16 : ℝ) ^ m := by
        rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by ring
      rw [hsh, hg]; norm_num
    rw [h, h16]; norm_num
  · exact summable_real_div_negFour_bdd (M := 1) fun _ ↦ by norm_num

private lemma digit_re_eq_one_of_negFourSeries_re_negFifth {b : ℕ → ℂ}
    (hb : ∀ k, b k ∈ twinDragonDigits) (hre : (negFourSeries b).re = -1 / 5) :
    ∀ k : ℕ, (b k).re = 1 := by
  obtain ⟨hre_sum, _, bre, hbre⟩ := hasSum_re_im_and_exists_int_re hb
  let c : ℕ → ℤ := fun k ↦ bre k - 1
  have hc_bd : ∀ k, -2 ≤ c k ∧ c k ≤ 3 := fun k ↦ by
    dsimp only [c]; rcases (hbre k).2 with h | h | h | h | h <;> rw [h] <;> omega
  have hc_sum : (∑' k : ℕ, (c k : ℝ) / (-4 : ℝ) ^ (k + 1)) = 0 := by
    have hs1 : Summable (fun k : ℕ ↦ (b k).re / (-4 : ℝ) ^ (k + 1)) := hre_sum.summable
    have hs2 : Summable (fun k : ℕ ↦ (1 : ℝ) / (-4 : ℝ) ^ (k + 1)) :=
      summable_real_div_negFour_bdd (M := 1) fun _ ↦ by norm_num
    have h1 : (∑' k : ℕ, (c k : ℝ) / (-4 : ℝ) ^ (k + 1)) =
        (∑' k : ℕ, (b k).re / (-4 : ℝ) ^ (k + 1)) -
          ∑' k : ℕ, (1 : ℝ) / (-4 : ℝ) ^ (k + 1) := by
      rw [← hs1.tsum_sub hs2]
      refine tsum_congr fun k ↦ ?_
      dsimp only [c]; rw [(hbre k).1]; push_cast; ring
    rw [h1, hre_sum.tsum_eq, hre, ← negFifth_eq_tsum_one_div_negFour, sub_self]
  have hc0 := eq_zero_of_tsum_negFour_eq_zero_of_Icc hc_bd hc_sum
  intro k
  have hk := hc0 k; dsimp only [c] at hk
  rw [(hbre k).1]; exact_mod_cast show bre k = 1 by omega

/-- The vertical intersection `K ∩ Δ_{1, 0, -1/5}` equals the isometric image
`negFifthVertMap '' negFifthRealTile`. -/
theorem twinDragon_inter_planarLine_neg_fifth_eq_image :
    twinDragon ∩ planarLine 1 0 (-1 / 5) = negFifthVertMap '' negFifthRealTile := by
  ext z
  simp only [Set.mem_inter_iff, mem_planarLine_iff, one_mul, zero_mul, add_zero,
    Set.mem_image, negFifthRealTile_def, Set.mem_range]
  have hminusFifth := negFifth_eq_tsum_one_div_negFour
  constructor
  · rintro ⟨hzK, hz_re⟩
    rw [mem_twinDragon_iff_baseNegFour_tsum] at hzK
    rcases hzK with ⟨b, hb, rfl⟩
    obtain ⟨_, him_sum, _, _⟩ := hasSum_re_im_and_exists_int_re hb
    have hb_re1 := digit_re_eq_one_of_negFourSeries_re_negFifth hb hz_re
    choose d hd_mem hd_eq using fun k ↦
      show ∃ m ∈ negFifthDigits, b k = 1 + ((m : ℤ) : ℂ) * Complex.I by
        rcases digit_re_eq_one_of_mem_twinDragonDigits (hb k) (hb_re1 k) with h | h | h | h
        · exact ⟨-2, by simp, by rw [h]; push_cast; ring⟩
        · exact ⟨0, by simp, by rw [h]; push_cast; ring⟩
        · exact ⟨1, by simp, by rw [h]; push_cast; ring⟩
        · exact ⟨3, by simp, by rw [h]; push_cast; ring⟩
    refine ⟨negFifthRealCoding fun k ↦ ⟨d k, hd_mem k⟩, ⟨fun k ↦ ⟨d k, hd_mem k⟩, rfl⟩, ?_⟩
    apply Complex.ext
    · simp [negFifthVertMap_def, hz_re]
    · simp only [negFifthVertMap_def, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      rw [← him_sum.tsum_eq, negFifthRealCoding_def]
      refine tsum_congr fun k ↦ ?_
      rw [hd_eq k]; simp
  · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
    let b : ℕ → ℂ := fun k ↦ 1 + (((d k : ℤ) : ℂ) * Complex.I)
    have hb_mem : ∀ k : ℕ, b k ∈ twinDragonDigits := fun k ↦ by
      have hk := mem_negFifthDigits_iff.mp (d k).prop
      dsimp only [b]
      rcases hk with h | h | h | h <;> rw [h] <;> norm_num [twinDragonDigits_def, sub_eq_add_neg]
    have hcod : negFourSeries b = negFifthVertMap (negFifthRealCoding d) := by
      have hs1 : Summable (fun k : ℕ ↦ (1 : ℂ) / (-4 : ℂ) ^ (k + 1)) := by
        simpa using summable_negFourSeries
          (fun _ : ℕ ↦ (by simp [twinDragonDigits_def] : (1 : ℂ) ∈ twinDragonDigits))
      have hs2 : Summable (fun k : ℕ ↦ (((d k : ℤ) : ℂ) * Complex.I) / (-4 : ℂ) ^ (k + 1)) := by
        have hdiff := (summable_negFourSeries hb_mem).sub hs1
        exact hdiff.congr fun k ↦ by dsimp only [b]; ring
      rw [negFourSeries_def]
      have hsplit : (∑' k : ℕ, b k / (-4 : ℂ) ^ (k + 1)) =
          (∑' k : ℕ, (1 : ℂ) / (-4 : ℂ) ^ (k + 1)) +
            ∑' k : ℕ, (((d k : ℤ) : ℂ) * Complex.I) / (-4 : ℂ) ^ (k + 1) := by
        rw [← hs1.tsum_add hs2]; exact tsum_congr fun k ↦ by dsimp only [b]; ring
      have hre_part : (∑' k : ℕ, (1 : ℂ) / (-4 : ℂ) ^ (k + 1)) = (-1 / 5 : ℝ) := by
        have heq : (∑' k : ℕ, (1 : ℂ) / (-4 : ℂ) ^ (k + 1)) =
            (((∑' k : ℕ, (1 : ℝ) / (-4 : ℝ) ^ (k + 1)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_tsum]; exact tsum_congr fun k ↦ by push_cast; rfl
        rw [heq, ← hminusFifth]
      have him_part : (∑' k : ℕ, (((d k : ℤ) : ℂ) * Complex.I) / (-4 : ℂ) ^ (k + 1)) =
          ((negFifthRealCoding d : ℝ) : ℂ) * Complex.I := by
        rw [negFifthRealCoding_def, Complex.ofReal_tsum, ← tsum_mul_right]
        exact tsum_congr fun k ↦ by push_cast; ring
      rw [hsplit, hre_part, him_part, negFifthVertMap_def]
    refine ⟨?_, by simp [negFifthVertMap_def]⟩
    rw [← hcod, mem_twinDragon_iff_baseNegFour_tsum]
    exact ⟨b, hb_mem, rfl⟩

/-- Explicit base-`(-4)` series description of `K ∩ Δ_{1, 0, -1/5}` as the set of points
`-1/5 + (∑_{k=1}^∞ d_k / (-4)^k) i` with `d_k ∈ {-2, 0, 1, 3}`. -/
theorem twinDragon_inter_planarLine_neg_fifth :
    twinDragon ∩ planarLine 1 0 (-1 / 5) =
      {z : ℂ | ∃ d : ℕ → ℤ, (∀ k : ℕ, d k ∈ ({-2, 0, 1, 3} : Set ℤ)) ∧
        z = (-1 / 5 : ℝ) + ((∑' k : ℕ, (d k : ℝ) / (-4 : ℝ) ^ (k + 1) : ℝ) : ℂ) * Complex.I} := by
  rw [twinDragon_inter_planarLine_neg_fifth_eq_image]
  ext z
  simp only [Set.mem_image, negFifthRealTile_def, Set.mem_range, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
    exact ⟨fun k ↦ (d k : ℤ), fun k ↦ mem_negFifthDigits_iff.mp (d k).prop, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨negFifthRealCoding fun k ↦ ⟨d k, mem_negFifthDigits_iff.mpr (hd k)⟩,
      ⟨fun k ↦ ⟨d k, mem_negFifthDigits_iff.mpr (hd k)⟩, rfl⟩, rfl⟩

/-- The 2-state Büchi automaton over `negFifthDigits` recognizing the base-`(-4)` imaginary-part
sequences of `∂K ∩ Δ_{1, 0, -1/5}` (`0` = `g_3`, `1` = `g_4`). -/
@[expose] def negFifthBoundaryAutomaton : NBA negFifthDigits (Fin 2) where
  step := fun q d ↦ {q' |
    (q = 0 ∧ (d : ℤ) = -2 ∧ q' = 0) ∨
    (q = 0 ∧ (d : ℤ) = -2 ∧ q' = 1) ∨
    (q = 0 ∧ (d : ℤ) = 0 ∧ q' = 1) ∨
    (q = 1 ∧ (d : ℤ) = 3 ∧ q' = 1) ∨
    (q = 1 ∧ (d : ℤ) = 1 ∧ q' = 0) ∨
    (q = 1 ∧ (d : ℤ) = 3 ∧ q' = 0)}
  start := Set.univ
  accept := Set.univ

theorem negFifthBoundaryAutomaton_def :
    negFifthBoundaryAutomaton =
      { step := fun q d ↦ {q' |
          (q = 0 ∧ (d : ℤ) = -2 ∧ q' = 0) ∨
          (q = 0 ∧ (d : ℤ) = -2 ∧ q' = 1) ∨
          (q = 0 ∧ (d : ℤ) = 0 ∧ q' = 1) ∨
          (q = 1 ∧ (d : ℤ) = 3 ∧ q' = 1) ∨
          (q = 1 ∧ (d : ℤ) = 1 ∧ q' = 0) ∨
          (q = 1 ∧ (d : ℤ) = 3 ∧ q' = 0)}
        start := Set.univ
        accept := Set.univ } := rfl

@[simp] theorem negFifthBoundaryAutomaton_start :
    negFifthBoundaryAutomaton.start = Set.univ := rfl

@[simp] theorem negFifthBoundaryAutomaton_accept :
    negFifthBoundaryAutomaton.accept = Set.univ := rfl

@[simp, grind =] theorem mem_negFifthBoundaryAutomaton_step_iff
    {q q' : Fin 2} {d : negFifthDigits} :
    q' ∈ negFifthBoundaryAutomaton.step q d ↔
      (q = 0 ∧ (d : ℤ) = -2 ∧ q' = 0) ∨
      (q = 0 ∧ (d : ℤ) = -2 ∧ q' = 1) ∨
      (q = 0 ∧ (d : ℤ) = 0 ∧ q' = 1) ∨
      (q = 1 ∧ (d : ℤ) = 3 ∧ q' = 1) ∨
      (q = 1 ∧ (d : ℤ) = 1 ∧ q' = 0) ∨
      (q = 1 ∧ (d : ℤ) = 3 ∧ q' = 0) :=
  Iff.rfl

/-- `negFifthBoundaryAutomaton` is co-deterministic: each `(digit, targetState)` determines a
unique source state when reachable. -/
theorem isCoDeterministic_negFifthBoundaryAutomaton :
    negFifthBoundaryAutomaton.IsCoDeterministic := by
  rw [NBA.isCoDeterministic_def]
  intro q' d q₁ q₂ h₁ h₂
  rw [mem_negFifthBoundaryAutomaton_step_iff] at h₁ h₂
  rcases h₁ with ⟨rfl, hd1, hq1⟩ | ⟨rfl, hd1, hq1⟩ | ⟨rfl, hd1, hq1⟩ |
      ⟨rfl, hd1, hq1⟩ | ⟨rfl, hd1, hq1⟩ | ⟨rfl, hd1, hq1⟩ <;>
    rcases h₂ with ⟨rfl, hd2, hq2⟩ | ⟨rfl, hd2, hq2⟩ | ⟨rfl, hd2, hq2⟩ |
        ⟨rfl, hd2, hq2⟩ | ⟨rfl, hd2, hq2⟩ | ⟨rfl, hd2, hq2⟩ <;>
    first | rfl | omega

private def isNegFifthBlock (w : Fin 4 → Fin 2) : Bool :=
  (w == ![0, 1, 0, 1]) || (w == ![0, 0, 0, 1]) ||
  (w == ![1, 0, 1, 0]) || (w == ![1, 1, 1, 0])

private lemma isNegFifthBlock_iff_re_eq_one (w : Fin 4 → Fin 2) :
    isNegFifthBlock w = true ↔ (blockDigit w).re = 1 := by
  have hw : w = ![w 0, w 1, w 2, w 3] := by ext i; fin_cases i <;> rfl
  generalize w 0 = a, w 1 = b, w 2 = c, w 3 = d at hw
  subst hw
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [isNegFifthBlock, blockDigit_def, twinDragonBase_def, pow_two, pow_three] <;> norm_num

private lemma negFifth_twoStep_inner :
    ∀ (q₀ : Fin 6) (w₁ w₂ : Fin 4 → Fin 2) (q₂ : Fin 6),
      isNegFifthBlock w₁ = true → isNegFifthBlock w₂ = true →
      boundaryAlphaPathBool q₀ (List.ofFn w₁ ++ List.ofFn w₂) q₂ = true →
      q₀ = 2 ∨ q₀ = 3 := by
  decide

private lemma negFifth_fourStep_trans_list :
    ∀ (q₀ : Fin 6) (w : Fin 4 → Fin 2) (q₁ : Fin 6),
      isNegFifthBlock w = true → (q₀ = 2 ∨ q₀ = 3) → (q₁ = 2 ∨ q₁ = 3) →
      boundaryAlphaPathBool q₀ (List.ofFn w) q₁ = true →
      (q₀ = 2 ∧ List.ofFn w = [0, 1, 0, 1] ∧ q₁ = 2) ∨
      (q₀ = 2 ∧ List.ofFn w = [0, 1, 0, 1] ∧ q₁ = 3) ∨
      (q₀ = 2 ∧ List.ofFn w = [0, 0, 0, 1] ∧ q₁ = 3) ∨
      (q₀ = 3 ∧ List.ofFn w = [1, 0, 1, 0] ∧ q₁ = 3) ∨
      (q₀ = 3 ∧ List.ofFn w = [1, 1, 1, 0] ∧ q₁ = 2) ∨
      (q₀ = 3 ∧ List.ofFn w = [1, 0, 1, 0] ∧ q₁ = 2) := by
  decide

private lemma ofFn_eq_vec4 {w : Fin 4 → Fin 2} {a b c d : Fin 2}
    (h : List.ofFn w = [a, b, c, d]) : w = ![a, b, c, d] := by
  simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] at h
  rcases h with ⟨h0, h1, h2, h3⟩
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma negFifth_fourStep_trans (q₀ : Fin 6) (w : Fin 4 → Fin 2) (q₁ : Fin 6)
    (hw : isNegFifthBlock w = true) (hq₀ : q₀ = 2 ∨ q₀ = 3) (hq₁ : q₁ = 2 ∨ q₁ = 3)
    (hp : boundaryAlphaPathBool q₀ (List.ofFn w) q₁ = true) :
    (q₀ = 2 ∧ w = ![0, 1, 0, 1] ∧ q₁ = 2) ∨
    (q₀ = 2 ∧ w = ![0, 1, 0, 1] ∧ q₁ = 3) ∨
    (q₀ = 2 ∧ w = ![0, 0, 0, 1] ∧ q₁ = 3) ∨
    (q₀ = 3 ∧ w = ![1, 0, 1, 0] ∧ q₁ = 3) ∨
    (q₀ = 3 ∧ w = ![1, 1, 1, 0] ∧ q₁ = 2) ∨
    (q₀ = 3 ∧ w = ![1, 0, 1, 0] ∧ q₁ = 2) := by
  rcases negFifth_fourStep_trans_list q₀ w q₁ hw hq₀ hq₁ hp with
    ⟨h0, hw', h1⟩ | ⟨h0, hw', h1⟩ | ⟨h0, hw', h1⟩ |
    ⟨h0, hw', h1⟩ | ⟨h0, hw', h1⟩ | ⟨h0, hw', h1⟩
  · exact Or.inl ⟨h0, ofFn_eq_vec4 hw', h1⟩
  · exact Or.inr (Or.inl ⟨h0, ofFn_eq_vec4 hw', h1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h0, ofFn_eq_vec4 hw', h1⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, ofFn_eq_vec4 hw', h1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, ofFn_eq_vec4 hw', h1⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, ofFn_eq_vec4 hw', h1⟩))))

private lemma blockDigit_negFifth_0101 : blockDigit ![0, 1, 0, 1] = 1 - 2 * Complex.I := by
  rw [blockDigit_def, twinDragonBase_pow_three, twinDragonBase_sq, twinDragonBase_def]
  simp; ring

private lemma blockDigit_negFifth_0001 : blockDigit ![0, 0, 0, 1] = 1 := by
  rw [blockDigit_def, twinDragonBase_pow_three, twinDragonBase_sq, twinDragonBase_def]
  simp

private lemma blockDigit_negFifth_1010 : blockDigit ![1, 0, 1, 0] = 1 + 3 * Complex.I := by
  rw [blockDigit_def, twinDragonBase_pow_three, twinDragonBase_sq, twinDragonBase_def]
  simp; ring

private lemma blockDigit_negFifth_1110 : blockDigit ![1, 1, 1, 0] = 1 + Complex.I := by
  rw [blockDigit_def, twinDragonBase_pow_three, twinDragonBase_sq, twinDragonBase_def]
  simp; ring

/-- The boundary intersection `∂K ∩ Δ_{1, 0, -1/5}` equals the image of the `ω`-language of
`negFifthBoundaryAutomaton` under `negFifthVertMap ∘ negFifthRealCoding`. -/
theorem frontier_twinDragon_inter_planarLine_neg_fifth :
    frontier twinDragon ∩ planarLine 1 0 (-1 / 5) =
      (negFifthVertMap ∘ negFifthRealCoding) '' negFifthBoundaryAutomaton.language := by
  ext z
  simp only [Set.mem_inter_iff, frontier_twinDragon_eq_image_alpha, Set.mem_image,
    Function.comp_apply,
    NBA.mem_language_iff_of_accept_eq_univ boundaryAutomatonAlpha_accept,
    NBA.mem_language_iff_of_accept_eq_univ negFifthBoundaryAutomaton_accept,
    boundaryAutomatonAlpha_start, negFifthBoundaryAutomaton_start, Set.mem_univ, true_and,
    mem_planarLine_iff, one_mul, zero_mul, add_zero]
  have hminusFifth := negFifth_eq_tsum_one_div_negFour
  constructor
  · rintro ⟨⟨d, ⟨r, hr⟩, rfl⟩, hre⟩
    let w : ℕ → Fin 4 → Fin 2 := fun k j ↦ d (4 * k + j)
    let b : ℕ → ℂ := fun k ↦ blockDigit (w k)
    have hb_mem : ∀ k, b k ∈ twinDragonDigits := fun k ↦ blockDigit_mem_twinDragonDigits (w k)
    have hcod : alphaCoding d = negFourSeries b := by
      rw [alphaCoding_eq_negFourCoding, negFourCoding_def]; rfl
    rw [hcod] at hre
    have hbre_eq : ∀ k : ℕ, (b k).re = 1 :=
      digit_re_eq_one_of_negFourSeries_re_negFifth hb_mem hre
    have hw_blk : ∀ k : ℕ, isNegFifthBlock (w k) = true := fun k ↦
      (isNegFifthBlock_iff_re_eq_one (w k)).mpr (hbre_eq k)
    have hinner : ∀ k : ℕ, r (4 * k) = 2 ∨ r (4 * k) = 3 := fun k ↦ by
      have hp8 : boundaryAlphaPathBool (r (4 * k))
          (List.ofFn (w k) ++ List.ofFn (w (k + 1))) (r (4 * (k + 2))) = true := by
        rw [← hasFiniteRun_boundaryAutomatonAlpha_iff, NBA.hasFiniteRun_append]
        refine ⟨r (4 * (k + 1)), ?_, ?_⟩
        · rw [show 4 * (k + 1) = 4 * k + 4 by omega]
          simpa [w] using hr.hasFiniteRun_ofFn (4 * k) 4
        · rw [show 4 * (k + 2) = 4 * (k + 1) + 4 by omega]
          simpa [w] using hr.hasFiniteRun_ofFn (4 * (k + 1)) 4
      exact negFifth_twoStep_inner (r (4 * k)) (w k) (w (k + 1)) (r (4 * (k + 2)))
        (hw_blk k) (hw_blk (k + 1)) hp8
    let q : ℕ → Fin 2 := fun k ↦ if r (4 * k) = 2 then 0 else 1
    choose dig hdig_mem hdig_eq using fun k ↦
      show ∃ m ∈ negFifthDigits, b k = 1 + ((m : ℤ) : ℂ) * Complex.I by
        rcases digit_re_eq_one_of_mem_twinDragonDigits (hb_mem k) (hbre_eq k) with h | h | h | h
        · exact ⟨-2, by simp, by rw [h]; push_cast; ring⟩
        · exact ⟨0, by simp, by rw [h]; push_cast; ring⟩
        · exact ⟨1, by simp, by rw [h]; push_cast; ring⟩
        · exact ⟨3, by simp, by rw [h]; push_cast; ring⟩
    let a : ℕ → negFifthDigits := fun k ↦ ⟨dig k, hdig_mem k⟩
    refine ⟨a, ⟨q, ?_⟩, ?_⟩
    · rw [NBA.isInfiniteRun_iff]
      intro k
      have hp4 : boundaryAlphaPathBool (r (4 * k)) (List.ofFn (w k)) (r (4 * (k + 1))) = true := by
        rw [← hasFiniteRun_boundaryAutomatonAlpha_iff, show 4 * (k + 1) = 4 * k + 4 by omega]
        simpa [w] using hr.hasFiniteRun_ofFn (4 * k) 4
      have htr := negFifth_fourStep_trans (r (4 * k)) (w k) (r (4 * (k + 1)))
        (hw_blk k) (hinner k) (hinner (k + 1)) hp4
      rw [mem_negFifthBoundaryAutomaton_step_iff]
      have hdig_im : (dig k : ℝ) = (b k).im := by
        simpa using (congr_arg Complex.im (hdig_eq k)).symm
      rcases htr with ⟨hr0, hw0, hr1⟩ | ⟨hr0, hw0, hr1⟩ | ⟨hr0, hw0, hr1⟩ |
          ⟨hr0, hw0, hr1⟩ | ⟨hr0, hw0, hr1⟩ | ⟨hr0, hw0, hr1⟩
      · exact Or.inl ⟨by simp [q, hr0], Int.cast_injective (by
          rw [hdig_im]; dsimp only [b]; rw [hw0, blockDigit_negFifth_0101]; norm_num),
          by simp [q, hr1]⟩
      · exact Or.inr <| Or.inl ⟨by simp [q, hr0], Int.cast_injective (by
          rw [hdig_im]; dsimp only [b]; rw [hw0, blockDigit_negFifth_0101]; norm_num),
          by simp [q, hr1]⟩
      · exact Or.inr <| Or.inr <| Or.inl ⟨by simp [q, hr0], Int.cast_injective (by
          rw [hdig_im]; dsimp only [b]; rw [hw0, blockDigit_negFifth_0001]; norm_num),
          by simp [q, hr1]⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by simp [q, hr0], Int.cast_injective (by
          rw [hdig_im]; dsimp only [b]; rw [hw0, blockDigit_negFifth_1010]; norm_num),
          by simp [q, hr1]⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by simp [q, hr0],
          Int.cast_injective (by
            rw [hdig_im]; dsimp only [b]; rw [hw0, blockDigit_negFifth_1110]; norm_num),
          by simp [q, hr1]⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨by simp [q, hr0],
          Int.cast_injective (by
            rw [hdig_im]; dsimp only [b]; rw [hw0, blockDigit_negFifth_1010]; norm_num),
          by simp [q, hr1]⟩
    · rw [hcod]
      have him_sum := (hasSum_re_im_and_exists_int_re hb_mem).2.1
      apply Complex.ext
      · simp [negFifthVertMap_def, hre]
      · simp only [negFifthVertMap_def, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        rw [← him_sum.tsum_eq, negFifthRealCoding_def]
        refine tsum_congr fun k ↦ ?_
        have him : (b k).im = ((dig k : ℤ) : ℝ) := by
          simpa using congr_arg Complex.im (hdig_eq k)
        rw [him]
  · rintro ⟨a, ⟨q, hq⟩, rfl⟩
    rw [NBA.isInfiniteRun_iff] at hq
    let w : ℕ → Fin 4 → Fin 2 := fun k ↦
      if (a k : ℤ) = -2 then ![0, 1, 0, 1]
      else if (a k : ℤ) = 0 then ![0, 0, 0, 1]
      else if (a k : ℤ) = 1 then ![1, 1, 1, 0]
      else ![1, 0, 1, 0]
    let d : ℕ → Fin 2 := fun n ↦ w (n / 4) ⟨n % 4, Nat.mod_lt n (by norm_num)⟩
    have hstep4 : ∀ k : ℕ,
        boundaryAutomatonAlpha.HasFiniteRun (if q k = 0 then (2 : Fin 6) else 3)
          (if q (k + 1) = 0 then (2 : Fin 6) else 3) (List.ofFn (w k)) := fun k ↦ by
      rw [hasFiniteRun_boundaryAutomatonAlpha_iff]
      have he := mem_negFifthBoundaryAutomaton_step_iff.mp (hq k)
      rcases he with ⟨hq0, ha0, hq1⟩ | ⟨hq0, ha0, hq1⟩ | ⟨hq0, ha0, hq1⟩ |
          ⟨hq0, ha0, hq1⟩ | ⟨hq0, ha0, hq1⟩ | ⟨hq0, ha0, hq1⟩ <;>
        (dsimp only [w] at *; rw [hq0, hq1, ha0]; decide)
    have hpath_seq : ∀ k : ℕ, ∃ p : Fin 5 → Fin 6,
        p 0 = (if q k = 0 then 2 else 3) ∧ p 4 = (if q (k + 1) = 0 then 2 else 3) ∧
        ∀ j : Fin 4, p j.succ ∈ boundaryAutomatonAlpha.step (p j.castSucc) (w k j) := fun k ↦ by
      obtain ⟨p, hp0, hpl, hpe⟩ :=
        (boundaryAutomatonAlpha.hasFiniteRun_iff_exists_finSeq _ (List.ofFn (w k)) _).mp (hstep4 k)
      refine ⟨fun i ↦ p (Fin.cast (by simp) i),
        by simpa using hp0,
        ?_,
        fun j ↦ ?_⟩
      · dsimp only
        rw [show (Fin.cast (by simp : 5 = (List.ofFn (w k)).length + 1) 4) =
            Fin.last (List.ofFn (w k)).length from Fin.ext (by simp)]
        exact hpl
      · have hk := hpe ⟨j.1, by simp⟩
        rw [List.get_ofFn] at hk
        convert hk using 2 <;> ext <;> rfl
    choose p hp0 hp4 hpe using hpath_seq
    let r : ℕ → Fin 6 := fun n ↦
      p (n / 4) ⟨n % 4, Nat.lt_succ_of_lt (Nat.mod_lt n (by norm_num : (0 : ℕ) < 4))⟩
    have hr_path : boundaryAutomatonAlpha.IsInfiniteRun d r := by
      rw [NBA.isInfiniteRun_iff]
      intro n
      have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hmod with h | h | h | h
      · have hd_eq : d n = w (n / 4) 0 := by simp [d, h]
        have hr_eq : r n = p (n / 4) 0 := by simp [r, h]
        have hr1_eq : r (n + 1) = p (n / 4) 1 := by
          have hdiv : (n + 1) / 4 = n / 4 := by omega
          have hmod1 : (n + 1) % 4 = 1 := by omega
          simp [r, hdiv, hmod1]
        rw [hd_eq, hr_eq, hr1_eq]; exact hpe (n / 4) 0
      · have hd_eq : d n = w (n / 4) 1 := by simp [d, h]
        have hr_eq : r n = p (n / 4) 1 := by simp [r, h]
        have hr1_eq : r (n + 1) = p (n / 4) 2 := by
          have hdiv : (n + 1) / 4 = n / 4 := by omega
          have hmod1 : (n + 1) % 4 = 2 := by omega
          simp [r, hdiv, hmod1]
        rw [hd_eq, hr_eq, hr1_eq]; exact hpe (n / 4) 1
      · have hd_eq : d n = w (n / 4) 2 := by simp [d, h]
        have hr_eq : r n = p (n / 4) 2 := by simp [r, h]
        have hr1_eq : r (n + 1) = p (n / 4) 3 := by
          have hdiv : (n + 1) / 4 = n / 4 := by omega
          have hmod1 : (n + 1) % 4 = 3 := by omega
          simp [r, hdiv, hmod1]
        rw [hd_eq, hr_eq, hr1_eq]; exact hpe (n / 4) 2
      · have hd_eq : d n = w (n / 4) 3 := by simp [d, h]
        have hr_eq : r n = p (n / 4) 3 := by simp [r, h]
        have hr1_eq : r (n + 1) = p (n / 4) 4 := by
          have hdiv : (n + 1) / 4 = n / 4 + 1 := by omega
          have hmod1 : (n + 1) % 4 = 0 := by omega
          simp [r, hdiv, hmod1, hp0, hp4]
        rw [hd_eq, hr_eq, hr1_eq]; exact hpe (n / 4) 3
    have hcod : alphaCoding d = negFifthVertMap (negFifthRealCoding a) := by
      rw [alphaCoding_eq_negFourCoding, negFourCoding_def]
      have hb_eq : ∀ k : ℕ, (blockDigitEquiv (fun j : Fin 4 ↦ d (4 * k + j)) : ℂ) =
          1 + (((a k : ℤ) : ℂ) * Complex.I) := fun k ↦ by
        rw [coe_blockDigitEquiv]
        have hw_k : (fun j : Fin 4 ↦ d (4 * k + j)) = w k := by
          ext j; fin_cases j <;> simp [d, show (4 * k) / 4 = k by omega,
            show (4 * k + 1) / 4 = k by omega, show (4 * k + 2) / 4 = k by omega,
            show (4 * k + 3) / 4 = k by omega, show (4 * k + 1) % 4 = 1 by omega,
            show (4 * k + 2) % 4 = 2 by omega, show (4 * k + 3) % 4 = 3 by omega]
        rw [hw_k]
        have ha_mem := mem_negFifthDigits_iff.mp (a k).prop
        dsimp only [w]
        rcases ha_mem with h | h | h | h <;> rw [h]
        · simp [blockDigit_negFifth_0101]; ring
        · simp [blockDigit_negFifth_0001]
        · simp [blockDigit_negFifth_1110]
        · simp [blockDigit_negFifth_1010]
      have hb_mem : ∀ k : ℕ, 1 + (((a k : ℤ) : ℂ) * Complex.I) ∈ twinDragonDigits := fun k ↦ by
        have ha_mem := mem_negFifthDigits_iff.mp (a k).prop
        rcases ha_mem with h | h | h | h <;>
          rw [h] <;> norm_num [twinDragonDigits_def, sub_eq_add_neg]
      have hs1 : Summable (fun k : ℕ ↦ (1 : ℂ) / (-4 : ℂ) ^ (k + 1)) := by
        simpa using summable_negFourSeries
          (fun _ : ℕ ↦ (by simp [twinDragonDigits_def] : (1 : ℂ) ∈ twinDragonDigits))
      have hs2 : Summable (fun k : ℕ ↦ (((a k : ℤ) : ℂ) * Complex.I) / (-4 : ℂ) ^ (k + 1)) := by
        have hdiff := (summable_negFourSeries hb_mem).sub hs1
        exact hdiff.congr fun k ↦ by ring
      have hsum_b : negFourSeries (fun k ↦ (blockDigitEquiv (fun j : Fin 4 ↦ d (4 * k + j)) : ℂ)) =
          (∑' k : ℕ, (1 : ℂ) / (-4 : ℂ) ^ (k + 1)) +
            ((negFifthRealCoding a : ℝ) : ℂ) * Complex.I := by
        rw [negFourSeries_def]
        have h1 : (∑' k : ℕ, (blockDigitEquiv (fun j : Fin 4 ↦ d (4 * k + j)) : ℂ) /
            (-4 : ℂ) ^ (k + 1)) =
            (∑' k : ℕ, (1 : ℂ) / (-4 : ℂ) ^ (k + 1)) +
              ∑' k : ℕ, (((a k : ℤ) : ℂ) * Complex.I) / (-4 : ℂ) ^ (k + 1) := by
          rw [← hs1.tsum_add hs2]; refine tsum_congr fun k ↦ ?_; rw [hb_eq k]; ring
        rw [h1, negFifthRealCoding_def, Complex.ofReal_tsum, ← tsum_mul_right]
        congr 1; exact tsum_congr fun k ↦ by push_cast; ring
      have hre_part : (∑' k : ℕ, (1 : ℂ) / (-4 : ℂ) ^ (k + 1)) = (-1 / 5 : ℝ) := by
        have heq : (∑' k : ℕ, (1 : ℂ) / (-4 : ℂ) ^ (k + 1)) =
            (((∑' k : ℕ, (1 : ℝ) / (-4 : ℝ) ^ (k + 1)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_tsum]; exact tsum_congr fun k ↦ by push_cast; rfl
        rw [heq, ← hminusFifth]
      rw [hsum_b, hre_part, negFifthVertMap_def]
    refine ⟨⟨d, ⟨r, hr_path⟩, hcod⟩, ?_⟩
    simp [negFifthVertMap_def]

/-- Pointwise characterization of `∂K ∩ Δ_{1, 0, -1/5}`: a point belongs to
`∂K ∩ Δ_{1, 0, -1/5}` if and only if it has the form `-1/5 + (∑_{k=1}^∞ d_k / (-4)^k) i` for an
infinite digit sequence `d : ℕ → negFifthDigits` accepted by `negFifthBoundaryAutomaton`. -/
theorem mem_frontier_twinDragon_inter_planarLine_neg_fifth_iff (z : ℂ) :
    z ∈ frontier twinDragon ∩ planarLine 1 0 (-1 / 5) ↔
      ∃ d : ℕ → negFifthDigits,
        negFifthBoundaryAutomaton.Accepts d ∧
          z = (-1 / 5 : ℝ) +
            ((∑' k : ℕ, ((d k : ℤ) : ℝ) / (-4 : ℝ) ^ (k + 1) : ℝ) : ℂ) * Complex.I := by
  rw [frontier_twinDragon_inter_planarLine_neg_fifth, Set.mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, (negFifthBoundaryAutomaton.mem_language_iff d).mp hd,
      by rw [Function.comp_apply, negFifthVertMap_def, negFifthRealCoding_def]⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, (negFifthBoundaryAutomaton.mem_language_iff d).mpr hd,
      by rw [Function.comp_apply, negFifthVertMap_def, negFifthRealCoding_def]⟩

/-! ### Section 4: Adjacency Matrix, Perron Root, and Hausdorff Dimension -/

/-- The adjacency matrix of `negFifthBoundaryAutomaton` is `![![1, 2], ![2, 1]]`. -/
theorem adjacencyMatrix_negFifthBoundaryAutomaton_eq :
    negFifthBoundaryAutomaton.adjacencyMatrix = Matrix.of ![![(1 : ℝ), 2], ![2, 1]] := by
  ext i j
  rw [NBA.adjacencyMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have hs : {a : negFifthDigits | (0 : Fin 2) ∈
        negFifthBoundaryAutomaton.step (0 : Fin 2) a} =
        ({⟨-2, by simp⟩} : Set negFifthDigits) := by
      ext a; simp [mem_negFifthBoundaryAutomaton_step_iff, Subtype.ext_iff]
    rw [hs, Set.ncard_singleton]; norm_num
  · have hs : {a : negFifthDigits | (1 : Fin 2) ∈
        negFifthBoundaryAutomaton.step (0 : Fin 2) a} =
        ({⟨-2, by simp⟩, ⟨0, by simp⟩} : Set negFifthDigits) := by
      ext a; simp [mem_negFifthBoundaryAutomaton_step_iff, Subtype.ext_iff]
    rw [hs, Set.ncard_pair (by decide)]; norm_num
  · have hs : {a : negFifthDigits | (0 : Fin 2) ∈
        negFifthBoundaryAutomaton.step (1 : Fin 2) a} =
        ({⟨1, by simp⟩, ⟨3, by simp⟩} : Set negFifthDigits) := by
      ext a; simp [mem_negFifthBoundaryAutomaton_step_iff, Subtype.ext_iff]
    rw [hs, Set.ncard_pair (by decide)]; norm_num
  · have hs : {a : negFifthDigits | (1 : Fin 2) ∈
        negFifthBoundaryAutomaton.step (1 : Fin 2) a} =
        ({⟨3, by simp⟩} : Set negFifthDigits) := by
      ext a; simp [mem_negFifthBoundaryAutomaton_step_iff, Subtype.ext_iff]
    rw [hs, Set.ncard_singleton]; norm_num

/-- `negFifthBoundaryAutomaton.adjacencyMatrix` is irreducible. -/
theorem isIrreducible_adjacencyMatrix_negFifthBoundaryAutomaton :
    negFifthBoundaryAutomaton.adjacencyMatrix.IsIrreducible := by
  rw [adjacencyMatrix_negFifthBoundaryAutomaton_eq]
  refine (Matrix.isIrreducible_iff_forall_hasAccess fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num).mpr fun i j ↦ ?_
  exact Matrix.hasAccess_of_pos (by fin_cases i <;> fin_cases j <;> norm_num)

/-- The Perron–Frobenius eigenvalue of `negFifthBoundaryAutomaton.adjacencyMatrix` is `3`. -/
theorem perronRoot_negFifthBoundaryAutomaton :
    (spectralRadius ℂ (negFifthBoundaryAutomaton.adjacencyMatrix.map Complex.ofReal)).toReal =
      3 := by
  have hmul : negFifthBoundaryAutomaton.adjacencyMatrix *ᵥ (![1, 1] : Fin 2 → ℝ) =
      (3 : ℝ) • ![1, 1] := by
    rw [adjacencyMatrix_negFifthBoundaryAutomaton_eq]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> norm_num
  rw [Matrix.spectralRadius_eq_perronRoot isIrreducible_adjacencyMatrix_negFifthBoundaryAutomaton
    (fun i ↦ by fin_cases i <;> norm_num) hmul, ENNReal.toReal_ofReal (by norm_num)]

private lemma injective_levelNegFourSum_negFifth (m : ℕ) :
    Function.Injective (fun u : Fin m → negFifthDigits ↦
      ∑ k : Fin m, ((u k : ℤ) : ℝ) * (-4 : ℝ) ^ (m - 1 - (k : ℕ))) := by
  suffices hint : Function.Injective (fun u : Fin m → negFifthDigits ↦
      ∑ k : Fin m, (u k : ℤ) * (-4 : ℤ) ^ (m - 1 - (k : ℕ))) by
    intro u₁ u₂ h
    apply hint
    apply @Int.cast_injective ℝ _
    dsimp only at h ⊢
    push_cast
    exact h
  induction m with
  | zero => intro u₁ u₂ _; ext i; exact Fin.elim0 i
  | succ m ih =>
    intro u₁ u₂ h
    dsimp only at h
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, tsub_self, pow_zero,
      mul_one] at h
    have hsplit_pow : ∀ u : Fin (m + 1) → negFifthDigits,
        (∑ i : Fin m, (u i.castSucc : ℤ) * (-4 : ℤ) ^ (m - (i : ℕ))) =
          (-4 : ℤ) * ∑ i : Fin m, (u i.castSucc : ℤ) * (-4 : ℤ) ^ (m - 1 - (i : ℕ)) := fun u ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpow : (-4 : ℤ) ^ (m - (i : ℕ)) = (-4 : ℤ) * (-4 : ℤ) ^ (m - 1 - (i : ℕ)) := by
        rw [← pow_succ']; congr 1; omega
      rw [hpow]; ring
    rw [hsplit_pow u₁, hsplit_pow u₂] at h
    have hlast_eq : (u₁ (Fin.last m) : ℤ) = (u₂ (Fin.last m) : ℤ) := by
      have h1 := mem_negFifthDigits_iff.mp (u₁ (Fin.last m)).prop
      have h2 := mem_negFifthDigits_iff.mp (u₂ (Fin.last m)).prop
      rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
        rw [h1, h2] at h ⊢ <;> omega
    have htail_eq : (fun i : Fin m ↦ u₁ i.castSucc) = (fun i : Fin m ↦ u₂ i.castSucc) :=
      ih (mul_left_cancel₀ (by norm_num : (-4 : ℤ) ≠ 0) (by linarith))
    funext i
    exact Fin.lastCases (Subtype.ext hlast_eq) (fun j ↦ congr_fun htail_eq j) i

/-- The intersection `K ∩ Δ_{1, 0, -1/5}` has Hausdorff dimension `1`. -/
theorem dimH_twinDragon_inter_planarLine_neg_fifth :
    dimH (twinDragon ∩ planarLine 1 0 (-1 / 5)) = 1 := by
  rw [twinDragon_inter_planarLine_neg_fifth_eq_image, isometry_negFifthVertMap.dimH_image,
    Real.dimH_of_nonempty_interior nonempty_interior_negFifthRealTile, Module.finrank_self]
  norm_num

/-- The boundary intersection `∂K ∩ Δ_{1, 0, -1/5}` has Hausdorff dimension `log 3 / log 4`. -/
theorem dimH_frontier_twinDragon_inter_planarLine_neg_fifth :
    dimH (frontier twinDragon ∩ planarLine 1 0 (-1 / 5)) =
      ENNReal.ofReal (Real.log 3 / Real.log 4) := by
  have hΦ : ∀ a : negFifthDigits, Dynamics.IsContractingSimilarity (4 : ℝ)⁻¹
      (Dynamics.radixSimilarityBranch (-4 : ℝ) (fun d : negFifthDigits ↦ ((d : ℤ) : ℝ)) a) :=
    fun a ↦ by
      have h := Dynamics.isContractingSimilarity_radixSimilarityBranch
        one_lt_abs_negFour_real (fun d : negFifthDigits ↦ ((d : ℤ) : ℝ)) a
      rwa [Real.norm_eq_abs, show |(-4 : ℝ)| = 4 by norm_num] at h
  have hmult : Dynamics.HasBoundedWalkHitMultiplicity
      (Dynamics.radixSimilarityBranch (-4 : ℝ) (fun d : negFifthDigits ↦ ((d : ℤ) : ℝ)))
      (4 : ℝ)⁻¹ negFifthBoundaryAutomaton := by
    have h := Dynamics.hasBoundedWalkHitMultiplicity_real_int negFifthBoundaryAutomaton
      one_lt_abs_negFour_real (fun d : negFifthDigits ↦ ((d : ℤ) : ℝ))
      ⟨-4, by norm_num⟩ (fun d ↦ ⟨(d : ℤ), rfl⟩) injective_levelNegFourSum_negFifth
      ⟨Fintype.card (Fin 2), fun q₀ m u ↦ by
        let S := {p : Fin (m + 1) → Fin 2 | p 0 = q₀ ∧
          ∀ k : Fin m, p k.succ ∈ negFifthBoundaryAutomaton.step (p k.castSucc) (u k)}
        let endQ : (Fin (m + 1) → Fin 2) → Fin 2 := fun p ↦ p (Fin.last m)
        have hinj : Set.InjOn endQ S := fun p₁ hp₁ p₂ hp₂ heq ↦ by
          have hsub := isCoDeterministic_negFifthBoundaryAutomaton.finSeq_subsingleton
            (List.ofFn u) (endQ p₂)
          have hmem : ∀ p ∈ S, endQ p = endQ p₂ →
              (p ∘ Fin.cast (by simp) : Fin ((List.ofFn u).length + 1) → Fin 2) ∈
                {p' : Fin ((List.ofFn u).length + 1) → Fin 2 |
                  p' (Fin.last (List.ofFn u).length) = endQ p₂ ∧
                  ∀ k : Fin (List.ofFn u).length,
                    p' k.succ ∈ negFifthBoundaryAutomaton.step (p' k.castSucc)
                      ((List.ofFn u).get k)} := fun p hp hend ↦ by
            refine ⟨by simpa [endQ] using hend, fun k ↦ ?_⟩
            have hk := hp.2 ⟨k.1, by simpa using k.2⟩
            dsimp only [Function.comp_apply]
            rw [show (Fin.cast (by simp : (List.ofFn u).length + 1 = m + 1) k.castSucc) =
                (⟨k.1, by simpa using k.2⟩ : Fin m).castSucc from Fin.ext rfl,
              show (List.ofFn u).get k = u ⟨k.1, by simpa using k.2⟩ by
                simp [List.get_eq_getElem],
              show (Fin.cast (by simp : (List.ofFn u).length + 1 = m + 1) k.succ) =
                (⟨k.1, by simpa using k.2⟩ : Fin m).succ from Fin.ext rfl]
            exact hk
          have hfeq := hsub (hmem p₁ hp₁ heq) (hmem p₂ hp₂ rfl)
          funext i
          exact congrFun hfeq (Fin.cast (by simp) i)
        have hS_ncard : S.ncard ≤ Fintype.card (Fin 2) := calc
          S.ncard = (endQ '' S).ncard := hinj.ncard_image.symm
          _ ≤ (Set.univ : Set (Fin 2)).ncard :=
              Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
          _ = Fintype.card (Fin 2) := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
        exact (Set.toFinite S).cast_ncard_eq ▸ Nat.cast_le.mpr hS_ncard⟩
    rwa [show |(-4 : ℝ)| = 4 by norm_num] at h
  rw [frontier_twinDragon_inter_planarLine_neg_fifth, Set.image_comp,
    isometry_negFifthVertMap.dimH_image, negFifthRealCoding_eq_homCodingMap,
    Dynamics.dimH_language_eq_of_isIrreducible (by positivity : 0 < (4 : ℝ)⁻¹)
      (by norm_num : (4 : ℝ)⁻¹ < 1) hΦ negFifthBoundaryAutomaton_accept
      (negFifthBoundaryAutomaton_start ▸ Set.univ_nonempty)
      isIrreducible_adjacencyMatrix_negFifthBoundaryAutomaton hmult,
    perronRoot_negFifthBoundaryAutomaton, show (1 : ℝ) / (4 : ℝ)⁻¹ = 4 by norm_num]

/-- Strict Hausdorff dimension inequality `dim_H(∂K) - 1 < dim_H(∂K ∩ Δ_{1, 0, -1/5})`. -/
theorem dimH_frontier_twinDragon_sub_one_lt_dimH_frontier_neg_fifth :
    dimH (frontier twinDragon) - 1 < dimH (frontier twinDragon ∩ planarLine 1 0 (-1 / 5)) := by
  rw [dimH_frontier_twinDragon, dimH_frontier_twinDragon_inter_planarLine_neg_fifth,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (div_pos (Real.log_pos (by norm_num))
    (Real.log_pos (by norm_num)))).mpr twinDragonBoundaryDim_sub_one_lt_log_three_div_log_four

/-- Non-vacuity witness: `-1/5 + (2/5)i` belongs to `∂K ∩ Δ_{1, 0, -1/5}`. -/
theorem nonempty_frontier_twinDragon_inter_planarLine_neg_fifth :
    (frontier twinDragon ∩ planarLine 1 0 (-1 / 5)).Nonempty := by
  let a : ℕ → negFifthDigits := fun _ ↦ ⟨-2, by simp⟩
  refine ⟨negFifthVertMap (negFifthRealCoding a), ?_⟩
  rw [frontier_twinDragon_inter_planarLine_neg_fifth]
  refine ⟨a, ?_, rfl⟩
  rw [NBA.mem_language_iff_of_accept_eq_univ negFifthBoundaryAutomaton_accept]
  simp only [negFifthBoundaryAutomaton_start, Set.mem_univ, true_and, NBA.isInfiniteRun_iff,
    mem_negFifthBoundaryAutomaton_step_iff]
  exact ⟨fun _ ↦ 0, fun _ ↦ Or.inl ⟨rfl, rfl, rfl⟩⟩

end Papers.arxiv_2402_18371
