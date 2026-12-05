module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Abdesselam, Bernhard Heim,
   Markus Neuhauser, "On a mod $3$ property of $\ell $-tuples of pairwise commuting
   permutations", arXiv:2403.01441, https://arxiv.org/abs/2403.01441v1, DOI:
   https://doi.org/10.1007/s11139-024-00967-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.MaxPartProduct

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second and Third Part Products and Leading/Subleading Asymptotic Coefficients

Extremal composition-product bounds ($M_2(n)$ and $M_3(20)$) and asymptotic coefficients
($A_\ell(n)$, $C_1(n)$, $B_\ell(n)$, and $C_2(19), C_2(20), C_2(21)$) for
Abdesselam–Heim–Neuhauser, *On a mod $3$ property of $\ell$-tuples of pairwise commuting
permutations* (`arXiv:2403.01441v1`, *The Ramanujan Journal* 2024).

## Main declarations

- Extremal part products: `Papers.arxiv_2403_01441.secondMaxPartProduct`,
  `Papers.arxiv_2403_01441.secondMaxPartProduct_pos`,
  `Papers.arxiv_2403_01441.secondMaxPartProduct_lt_maxPartProduct`,
  `Papers.arxiv_2403_01441.nine_div_eight_le_maxPartProduct_div_secondMaxPartProduct`,
  `Papers.arxiv_2403_01441.secondMaxPartProduct_div_maxPartProduct_le_eight_div_nine`,
  `Papers.arxiv_2403_01441.prod_le_secondMaxPartProduct_of_lt`,
  `Papers.arxiv_2403_01441.prod_le_secondMaxPartProduct_of_mem_posCompositions`,
  `Papers.arxiv_2403_01441.exists_mem_posCompositions_prod_eq_secondMaxPartProduct`,
  `Papers.arxiv_2403_01441.thirdMaxPartProductTwenty`,
  `Papers.arxiv_2403_01441.prod_le_thirdMaxPartProductTwenty_of_mem_posCompositions`,
  `Papers.arxiv_2403_01441.exists_mem_posCompositions_prod_eq_thirdMaxPartProductTwenty`.
- Asymptotic coefficients: `Papers.arxiv_2403_01441.lowerTermA`,
  `Papers.arxiv_2403_01441.lowerTermA_eq_sum_weighted_maxPartProduct`,
  `Papers.arxiv_2403_01441.leadingCoeffC1`, `Papers.arxiv_2403_01441.leadingTermB`,
  `Papers.arxiv_2403_01441.leadingCoeffC1_add_one_lt_sub_one`,
  `Papers.arxiv_2403_01441.leadingCoeffC1_sq_div_mul`,
  `Papers.arxiv_2403_01441.maxPartProduct_sq_eq_mul_of_mod_three_eq_two`,
  `Papers.arxiv_2403_01441.subleadingCoeffC2_19`,
  `Papers.arxiv_2403_01441.subleadingCoeffC2_20`,
  `Papers.arxiv_2403_01441.subleadingCoeffC2_21`.

## Source correspondence

- `main.tex` (`arXiv:2403.01441v1`):
  - Section 3 (`main.tex:556–571`): $A_\ell(n)$ and weighted maximizer-count sums.
  - Section 3.3 (`main.tex:612–645, 686–742, 750–771`): $C_1(n)$, $B_\ell(n)$, $M_2(n)$,
    $M_1(n)/M_2(n)$ ratios, $C_2(19..21)$, and $M_3(20)$.

## Formalization Notes

In Lemma 3.1 (`main.tex:628–643`), $M_2(n)$ is displayed piecewise for $n \ge 3$ while Lemma 3.1
quantifies over $n > 1$; `secondMaxPartProduct` includes the $n = 2$ value $M_2(2) = 1$ (attained
by `[1, 1]`). See `README.md#formalization-notes` for Lemma 3.1 (`main.tex:648`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2403_01441

open Combinatorics

/-! ### Second-Largest Part Product $M_2(n)$ and Third-Largest $M_3(20)$ -/

/-- The second-largest part product $M_2(n)$ over positive compositions of `n`
(`main.tex:628–643`, extended with $M_2(2) = 1$ and $0$ for $n \le 1$). -/
def secondMaxPartProduct (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else if n = 2 then 1 else if n = 3 then 2
  else if n = 4 then 3 else if n = 5 then 5 else if n = 7 then 10
  else match n % 3 with
    | 0 => 8 * 3 ^ ((n - 6) / 3) | 1 => 32 * 3 ^ ((n - 10) / 3) | _ => 16 * 3 ^ ((n - 8) / 3)

/-- Definitional unfolding of `secondMaxPartProduct`. -/
theorem secondMaxPartProduct_def (n : ℕ) :
    secondMaxPartProduct n =
      if n ≤ 1 then 0 else if n = 2 then 1 else if n = 3 then 2
      else if n = 4 then 3 else if n = 5 then 5 else if n = 7 then 10
      else match n % 3 with
        | 0 => 8 * 3 ^ ((n - 6) / 3)
        | 1 => 32 * 3 ^ ((n - 10) / 3)
        | _ => 16 * 3 ^ ((n - 8) / 3) := by
  rw [secondMaxPartProduct]; rfl

@[simp, grind =] theorem secondMaxPartProduct_zero : secondMaxPartProduct 0 = 0 := by
  rw [secondMaxPartProduct_def]; rfl
@[simp, grind =] theorem secondMaxPartProduct_one : secondMaxPartProduct 1 = 0 := by
  rw [secondMaxPartProduct_def]; rfl
@[simp, grind =] theorem secondMaxPartProduct_two : secondMaxPartProduct 2 = 1 := by
  rw [secondMaxPartProduct_def]; rfl
@[simp, grind =] theorem secondMaxPartProduct_three : secondMaxPartProduct 3 = 2 := by
  rw [secondMaxPartProduct_def]; rfl
@[simp, grind =] theorem secondMaxPartProduct_four : secondMaxPartProduct 4 = 3 := by
  rw [secondMaxPartProduct_def]; rfl
@[simp, grind =] theorem secondMaxPartProduct_five : secondMaxPartProduct 5 = 5 := by
  rw [secondMaxPartProduct_def]; rfl
@[simp, grind =] theorem secondMaxPartProduct_seven : secondMaxPartProduct 7 = 10 := by
  rw [secondMaxPartProduct_def]; rfl

@[simp, grind =] theorem secondMaxPartProduct_three_mul_add_six (k : ℕ) :
    secondMaxPartProduct (3 * k + 6) = 8 * 3 ^ k := by
  rw [secondMaxPartProduct_def, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), show (3 * k + 6) % 3 = 0 by omega]; simp

@[simp, grind =] theorem secondMaxPartProduct_three_mul_add_ten (k : ℕ) :
    secondMaxPartProduct (3 * k + 10) = 32 * 3 ^ k := by
  rw [secondMaxPartProduct_def, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), show (3 * k + 10) % 3 = 1 by omega]; simp

@[simp, grind =] theorem secondMaxPartProduct_three_mul_add_eight (k : ℕ) :
    secondMaxPartProduct (3 * k + 8) = secondMaxPartProductModTwo k := by
  rw [secondMaxPartProduct_def, secondMaxPartProductModTwo_def, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), show (3 * k + 8) % 3 = 2 by omega]; simp

private lemma decompose_secondMax (n : ℕ) :
    (n < 8 ∧ n ≠ 6) ∨ (∃ k, n = 3 * k + 6) ∨ (∃ k, n = 3 * k + 10) ∨ (∃ k, n = 3 * k + 8) := by
  by_cases h8 : n < 8
  · exact if h6 : n = 6 then Or.inr (Or.inl ⟨0, by omega⟩) else Or.inl ⟨h8, h6⟩
  · have := Nat.mod_lt n (by decide : 0 < 3)
    rcases h : n % 3 with _ | _ | _
    · exact Or.inr (Or.inl ⟨(n - 6) / 3, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨(n - 10) / 3, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨(n - 8) / 3, by omega⟩))

/-- For `2 ≤ n`, `secondMaxPartProduct n` is strictly positive. -/
theorem secondMaxPartProduct_pos {n : ℕ} (hn : 2 ≤ n) : 0 < secondMaxPartProduct n := by
  rcases decompose_secondMax n with ⟨h8, h6⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · interval_cases n <;> first | contradiction | decide
  · rw [secondMaxPartProduct_three_mul_add_six]
    exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  · rw [secondMaxPartProduct_three_mul_add_ten]
    exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  · rw [secondMaxPartProduct_three_mul_add_eight]; exact secondMaxPartProductModTwo_pos k

/-- Strict inequality `secondMaxPartProduct n < maxPartProduct n` for every `2 ≤ n`. -/
theorem secondMaxPartProduct_lt_maxPartProduct {n : ℕ} (hn : 2 ≤ n) :
    secondMaxPartProduct n < maxPartProduct n := by
  rcases decompose_secondMax n with ⟨h8, h6⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · interval_cases n <;> first | contradiction | decide
  · rw [secondMaxPartProduct_three_mul_add_six, show 3 * k + 6 = 3 * (k + 2) by omega,
      maxPartProduct_three_mul, show 3 ^ (k + 2) = 9 * 3 ^ k by rw [pow_add]; ring]
    have : 0 < 3 ^ k := Nat.pow_pos (by decide); omega
  · rw [secondMaxPartProduct_three_mul_add_ten, show 3 * k + 10 = 3 * (k + 2) + 4 by omega,
      maxPartProduct_three_mul_add_four, show 4 * 3 ^ (k + 2) = 36 * 3 ^ k by rw [pow_add]; ring]
    have : 0 < 3 ^ k := Nat.pow_pos (by decide); omega
  · rw [secondMaxPartProduct_three_mul_add_eight]
    exact secondMaxPartProductModTwo_lt_maxPartProduct k

/-- Exact ratio `M_1(4) / M_2(4) = 4 / 3` (`main.tex:707`). -/
theorem maxPartProduct_div_secondMaxPartProduct_four :
    (maxPartProduct 4 : ℚ) / (secondMaxPartProduct 4 : ℚ) = 4 / 3 := by
  rw [show maxPartProduct 4 = 4 by decide, secondMaxPartProduct_four]; norm_num

/-- Exact ratio `M_1(7) / M_2(7) = 6 / 5` (`main.tex:708`). -/
theorem maxPartProduct_div_secondMaxPartProduct_seven :
    (maxPartProduct 7 : ℚ) / (secondMaxPartProduct 7 : ℚ) = 6 / 5 := by
  rw [show maxPartProduct 7 = 12 by decide, secondMaxPartProduct_seven]; norm_num

/-- Exact ratio `M_1(m) / M_2(m) = 9 / 8` for `6 ≤ m` with `m % 3 = 0` (`main.tex:715–717`). -/
theorem maxPartProduct_div_secondMaxPartProduct_of_mod_three_eq_zero {m : ℕ} (hm : 6 ≤ m)
    (hmod : m % 3 = 0) : (maxPartProduct m : ℚ) / (secondMaxPartProduct m : ℚ) = 9 / 8 := by
  set k := (m - 6) / 3
  rw [show m = 3 * k + 6 by omega, secondMaxPartProduct_three_mul_add_six,
    show 3 * k + 6 = 3 * (k + 2) by omega, maxPartProduct_three_mul]; push_cast
  have : (3 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [show (3 : ℚ) ^ (k + 2) = 9 * (3 : ℚ) ^ k by rw [pow_add]; ring]; field_simp

/-- Exact ratio `M_1(m) / M_2(m) = 9 / 8` for `10 ≤ m` with `m % 3 = 1` (`main.tex:709`). -/
theorem maxPartProduct_div_secondMaxPartProduct_of_mod_three_eq_one {m : ℕ} (hm : 10 ≤ m)
    (hmod : m % 3 = 1) : (maxPartProduct m : ℚ) / (secondMaxPartProduct m : ℚ) = 9 / 8 := by
  set k := (m - 10) / 3
  rw [show m = 3 * k + 10 by omega, secondMaxPartProduct_three_mul_add_ten,
    show 3 * k + 10 = 3 * (k + 2) + 4 by omega, maxPartProduct_three_mul_add_four]; push_cast
  have : (3 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [show 4 * (3 : ℚ) ^ (k + 2) = 36 * (3 : ℚ) ^ k by rw [pow_add]; ring]; field_simp; norm_num

/-- Exact ratio `M_1(m) / M_2(m) = 9 / 8` for `8 ≤ m` with `m % 3 = 2` (`main.tex:741`). -/
theorem maxPartProduct_div_secondMaxPartProduct_of_mod_three_eq_two {m : ℕ} (hm : 8 ≤ m)
    (hmod : m % 3 = 2) : (maxPartProduct m : ℚ) / (secondMaxPartProduct m : ℚ) = 9 / 8 := by
  set k := (m - 8) / 3
  rw [show m = 3 * k + 8 by omega, secondMaxPartProduct_three_mul_add_eight,
    secondMaxPartProductModTwo_def, show 3 * k + 8 = 3 * (k + 2) + 2 by omega,
    maxPartProduct_three_mul_add_two]; push_cast
  have : (3 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [show 2 * (3 : ℚ) ^ (k + 2) = 18 * (3 : ℚ) ^ k by rw [pow_add]; ring]; field_simp; norm_num

/-- Universal ratio lower bound `9 / 8 ≤ M_1(m) / M_2(m)` for every `4 ≤ m` (`main.tex:705–718`). -/
theorem nine_div_eight_le_maxPartProduct_div_secondMaxPartProduct {m : ℕ} (hm : 4 ≤ m) :
    (9 : ℚ) / 8 ≤ (maxPartProduct m : ℚ) / (secondMaxPartProduct m : ℚ) := by
  rcases decompose_secondMax m with ⟨h8, h6⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · interval_cases m <;> first | contradiction |
      (simp only [secondMaxPartProduct_four, secondMaxPartProduct_five, secondMaxPartProduct_seven,
        show maxPartProduct 4 = 4 by decide, show maxPartProduct 5 = 6 by decide,
        show maxPartProduct 7 = 12 by decide]; norm_num)
  · rw [maxPartProduct_div_secondMaxPartProduct_of_mod_three_eq_zero (by omega) (by omega)]
  · rw [maxPartProduct_div_secondMaxPartProduct_of_mod_three_eq_one (by omega) (by omega)]
  · rw [maxPartProduct_div_secondMaxPartProduct_of_mod_three_eq_two (by omega) (by omega)]

/-- Inverse ratio upper bound `M_2(m) / M_1(m) ≤ 8 / 9` valid for all `m : ℕ`. -/
theorem secondMaxPartProduct_div_maxPartProduct_le_eight_div_nine (m : ℕ) :
    (secondMaxPartProduct m : ℚ) / (maxPartProduct m : ℚ) ≤ 8 / 9 := by
  by_cases hm : m < 4
  · interval_cases m <;>
      simp only [secondMaxPartProduct_zero, secondMaxPartProduct_one, secondMaxPartProduct_two,
        secondMaxPartProduct_three, maxPartProduct_zero, maxPartProduct_one,
        show maxPartProduct 2 = 2 by decide, show maxPartProduct 3 = 3 by decide] <;> norm_num
  · have hge := nine_div_eight_le_maxPartProduct_div_secondMaxPartProduct (by omega : 4 ≤ m)
    have hM1 : (0 : ℚ) < (maxPartProduct m : ℚ) := Nat.cast_pos.mpr (maxPartProduct_pos m)
    have hM2 : (0 : ℚ) < (secondMaxPartProduct m : ℚ) :=
      Nat.cast_pos.mpr (secondMaxPartProduct_pos (by omega))
    rw [div_le_div_iff₀ (by norm_num) hM2] at hge
    rw [div_le_div_iff₀ hM1 (by norm_num)]; linarith

/-- Sharp second-largest part product bound for `2 ≤ n` and `K.sum = n`. -/
theorem prod_le_secondMaxPartProduct_of_lt {n : ℕ} (hn : 2 ≤ n) {K : List ℕ}
    (hsum : K.sum = n) (hlt : K.prod < maxPartProduct n) : K.prod ≤ secondMaxPartProduct n := by
  have hgap : 9 * K.prod ≤ 8 * maxPartProduct n :=
    hsum ▸ nine_mul_prod_le_eight_mul_maxPartProduct (hsum.symm ▸ hlt)
  rcases decompose_secondMax n with ⟨h8, h6⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · interval_cases n <;> first | contradiction |
      (simp only [secondMaxPartProduct_two, secondMaxPartProduct_three, secondMaxPartProduct_four,
        secondMaxPartProduct_five, secondMaxPartProduct_seven,
        show maxPartProduct 2 = 2 by decide, show maxPartProduct 3 = 3 by decide,
        show maxPartProduct 4 = 4 by decide, show maxPartProduct 5 = 6 by decide,
        show maxPartProduct 7 = 12 by decide] at hlt hgap ⊢; omega)
  · rw [show 3 * k + 6 = 3 * (k + 2) by omega, maxPartProduct_three_mul,
      show 3 ^ (k + 2) = 9 * 3 ^ k by rw [pow_add]; ring] at hgap
    rw [secondMaxPartProduct_three_mul_add_six]; omega
  · rw [show 3 * k + 10 = 3 * (k + 2) + 4 by omega, maxPartProduct_three_mul_add_four,
      show 4 * 3 ^ (k + 2) = 36 * 3 ^ k by rw [pow_add]; ring] at hgap
    rw [secondMaxPartProduct_three_mul_add_ten]; omega
  · rw [secondMaxPartProduct_three_mul_add_eight]
    exact prod_le_secondMaxPartProductModTwo hsum
      (by rwa [show 3 * k + 8 = 3 * (k + 2) + 2 by omega, maxPartProduct_three_mul_add_two] at hlt)

/-- Composition-membership form of `prod_le_secondMaxPartProduct_of_lt`. -/
theorem prod_le_secondMaxPartProduct_of_mem_posCompositions {n : ℕ} (hn : 2 ≤ n) {K : List ℕ}
    (hK : K ∈ posCompositions n) (hlt : K.prod < maxPartProduct n) :
    K.prod ≤ secondMaxPartProduct n :=
  prod_le_secondMaxPartProduct_of_lt hn (mem_posCompositions_iff.mp hK).2 hlt

/-- Attainment of `secondMaxPartProduct n` by some `K ∈ posCompositions n` for every `2 ≤ n`. -/
theorem exists_mem_posCompositions_prod_eq_secondMaxPartProduct {n : ℕ} (hn : 2 ≤ n) :
    ∃ K ∈ posCompositions n, K.prod = secondMaxPartProduct n := by
  have hrep : ∀ (P : List ℕ) (k : ℕ), (∀ x ∈ P, 1 ≤ x) →
      P ++ List.replicate k 3 ∈ posCompositions (3 * k + P.sum) := fun P k hP ↦ by
    refine mem_posCompositions_iff.mpr ⟨fun x hx ↦ ?_, by simp [List.sum_append]; omega⟩
    exact (List.mem_append.mp hx).elim (hP x) fun h ↦ by rw [(List.mem_replicate.mp h).2]; decide
  rcases decompose_secondMax n with ⟨h8, h6⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · interval_cases n
    · exact ⟨[1, 1], mem_posCompositions_iff.mpr ⟨by decide, by decide⟩, by decide⟩
    · exact ⟨[2, 1], mem_posCompositions_iff.mpr ⟨by decide, by decide⟩, by decide⟩
    · exact ⟨[3, 1], mem_posCompositions_iff.mpr ⟨by decide, by decide⟩, by decide⟩
    · exact ⟨[5], mem_posCompositions_iff.mpr ⟨by decide, by decide⟩, by decide⟩
    · contradiction
    · exact ⟨[5, 2], mem_posCompositions_iff.mpr ⟨by decide, by decide⟩, by decide⟩
  · refine ⟨[2, 4] ++ List.replicate k 3, hrep [2, 4] k (by decide), ?_⟩
    rw [secondMaxPartProduct_three_mul_add_six, List.prod_append, List.prod_replicate]
    simp only [List.prod_cons, List.prod_nil]; ring
  · refine ⟨[2, 4, 4] ++ List.replicate k 3, hrep [2, 4, 4] k (by decide), ?_⟩
    rw [secondMaxPartProduct_three_mul_add_ten, List.prod_append, List.prod_replicate]
    simp only [List.prod_cons, List.prod_nil]; ring
  · obtain ⟨hmem, hprod⟩ := four_four_replicate_mem_posCompositions k
    exact ⟨4 :: 4 :: List.replicate k 3, hmem, by
      rw [secondMaxPartProduct_three_mul_add_eight, secondMaxPartProductModTwo_def, hprod]⟩

/-- The third-largest part product $M_3(20) = 5 \cdot 3^5 = 1215$ at $n = 20$ (`main.tex:760`). -/
def thirdMaxPartProductTwenty : ℕ := 5 * 3 ^ 5

/-- Definitional unfolding of `thirdMaxPartProductTwenty`. -/
theorem thirdMaxPartProductTwenty_def : thirdMaxPartProductTwenty = 5 * 3 ^ 5 := by
  rw [thirdMaxPartProductTwenty]

private lemma perm_two_three_four_of_forall {K : List ℕ}
    (hK : ∀ x ∈ K, x = 2 ∨ x = 3 ∨ x = 4) :
    K.Perm (List.replicate (K.count 2) 2 ++ List.replicate (K.count 3) 3 ++
      List.replicate (K.count 4) 4) := by
  rw [List.perm_iff_count]; intro a; simp only [List.count_append, List.count_replicate]
  rcases eq_or_ne a 2 with rfl | h2; · simp
  rcases eq_or_ne a 3 with rfl | h3; · simp
  rcases eq_or_ne a 4 with rfl | h4; · simp
  have hnot : a ∉ K := fun ha ↦ by rcases hK a ha with rfl | rfl | rfl <;> contradiction
  simp [List.count_eq_zero.mpr hnot, Ne.symm h2, Ne.symm h3, Ne.symm h4]

/-- Third-largest part product bound at $n = 20$: every `K ∈ posCompositions 20` with product
neither `maxPartProduct 20` nor `secondMaxPartProduct 20` satisfies
`K.prod ≤ thirdMaxPartProductTwenty`. -/
theorem prod_le_thirdMaxPartProductTwenty_of_mem_posCompositions {K : List ℕ}
    (hK : K ∈ posCompositions 20) (h1 : K.prod ≠ maxPartProduct 20)
    (h2 : K.prod ≠ secondMaxPartProduct 20) : K.prod ≤ thirdMaxPartProductTwenty := by
  rcases mem_posCompositions_iff.mp hK with ⟨hpos, hsum⟩; rw [thirdMaxPartProductTwenty_def]
  by_cases hex : ∃ x ∈ K, x = 1 ∨ 5 ≤ x
  · rcases hex with ⟨x, hx, _⟩; have hp := List.perm_cons_erase hx
    have hx1 : 1 ≤ x := hpos x hx; have hx20 : x ≤ 20 := hsum ▸ List.le_sum_of_mem hx
    have hs_er : (K.erase x).sum = 20 - x := by
      have hs := hp.sum_eq; rw [List.sum_cons, hsum] at hs; omega
    have hle : K.prod ≤ x * maxPartProduct (20 - x) := by
      rw [hp.prod_eq, List.prod_cons, ← hs_er]
      exact Nat.mul_le_mul_left x (prod_le_maxPartProduct_sum (K.erase x))
    exact hle.trans (by interval_cases x <;> first | omega | decide)
  · have hp := perm_two_three_four_of_forall fun x hx ↦ by
      have := hpos x hx; have : ¬ (x = 1 ∨ 5 ≤ x) := fun hc ↦ hex ⟨x, hx, hc⟩; omega
    set m := K.count 2 + 2 * K.count 4; set b := K.count 3
    have hsum_m : 2 * m + 3 * b = 20 := by
      have hs := hp.sum_eq
      rw [hsum, List.sum_append, List.sum_append, List.sum_replicate, List.sum_replicate,
        List.sum_replicate] at hs; simp only [smul_eq_mul] at hs; omega
    have hprod_m : K.prod = 2 ^ m * 3 ^ b := by
      rw [hp.prod_eq, List.prod_append, List.prod_append, List.prod_replicate,
        List.prod_replicate, List.prod_replicate,
        show 4 ^ K.count 4 = 2 ^ (2 * K.count 4) by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul],
        mul_right_comm (2 ^ K.count 2), ← pow_add]
    have hm1 : maxPartProduct 20 = 1458 := by
      rw [show (20 : ℕ) = 3 * 6 + 2 by rfl, maxPartProduct_three_mul_add_two]; norm_num
    have hm2 : secondMaxPartProduct 20 = 1296 := by
      rw [show (20 : ℕ) = 3 * 4 + 8 by rfl, secondMaxPartProduct_three_mul_add_eight,
        secondMaxPartProductModTwo_def]; norm_num
    have hb6 : b ≤ 6 := by omega
    interval_cases b
    · rw [hprod_m, show m = 10 by omega]; norm_num
    · omega
    · rw [hprod_m, show m = 7 by omega]; norm_num
    · omega
    · exfalso; apply h2; rw [hprod_m, show m = 4 by omega, hm2]; norm_num
    · omega
    · exfalso; apply h1; rw [hprod_m, show m = 1 by omega, hm1]; norm_num

/-- Attainment of `thirdMaxPartProductTwenty` (`= 1215`) at `n = 20` by `[5, 3, 3, 3, 3, 3]`. -/
theorem exists_mem_posCompositions_prod_eq_thirdMaxPartProductTwenty :
    ∃ K ∈ posCompositions 20, K = [5, 3, 3, 3, 3, 3] ∧ K.prod = thirdMaxPartProductTwenty :=
  ⟨[5, 3, 3, 3, 3, 3], mem_posCompositions_iff.mpr ⟨by decide, by decide⟩, rfl, by
    rw [thirdMaxPartProductTwenty_def]; decide⟩

/-! ### Leading and Subleading Asymptotic Coefficients ($A_\ell$, $C_1$, $B_\ell$, $C_2$) -/

/-- Lower-bound asymptotic quantity $A_\ell(n)$ over `ℚ` (`main.tex:558–570`). -/
def lowerTermA (ℓ n : ℕ) : ℚ :=
  match n % 3 with
  | 0 => ((3 : ℚ) ^ (n / 3)) ^ (ℓ - 2) / ((n / 3).factorial : ℚ)
  | 1 => 3 * ((4 : ℚ) * (3 : ℚ) ^ ((n - 4) / 3)) ^ (ℓ - 2) / (2 * (((n - 4) / 3).factorial : ℚ))
  | _ => ((2 : ℚ) * (3 : ℚ) ^ ((n - 2) / 3)) ^ (ℓ - 2) / (((n - 2) / 3).factorial : ℚ)

/-- Definitional unfolding of `lowerTermA`. -/
theorem lowerTermA_def (ℓ n : ℕ) :
    lowerTermA ℓ n = match n % 3 with
      | 0 => ((3 : ℚ) ^ (n / 3)) ^ (ℓ - 2) / ((n / 3).factorial : ℚ)
      | 1 =>
        3 * ((4 : ℚ) * (3 : ℚ) ^ ((n - 4) / 3)) ^ (ℓ - 2) / (2 * (((n - 4) / 3).factorial : ℚ))
      | _ => ((2 : ℚ) * (3 : ℚ) ^ ((n - 2) / 3)) ^ (ℓ - 2) / (((n - 2) / 3).factorial : ℚ) := by
  rw [lowerTermA]; rfl

@[simp, grind =] theorem lowerTermA_three_mul (ℓ k : ℕ) :
    lowerTermA ℓ (3 * k) = ((3 : ℚ) ^ k) ^ (ℓ - 2) / (k.factorial : ℚ) := by
  rw [lowerTermA_def, show 3 * k % 3 = 0 by omega]; simp
@[simp, grind =] theorem lowerTermA_three_mul_add_four (ℓ k : ℕ) :
    lowerTermA ℓ (3 * k + 4) =
      3 * ((4 : ℚ) * (3 : ℚ) ^ k) ^ (ℓ - 2) / (2 * (k.factorial : ℚ)) := by
  rw [lowerTermA_def, show (3 * k + 4) % 3 = 1 by omega]; simp
@[simp, grind =] theorem lowerTermA_three_mul_add_two (ℓ k : ℕ) :
    lowerTermA ℓ (3 * k + 2) = ((2 : ℚ) * (3 : ℚ) ^ k) ^ (ℓ - 2) / (k.factorial : ℚ) := by
  rw [lowerTermA_def, show (3 * k + 2) % 3 = 2 by omega]; simp

/-- Weighted `1 / m!` maximizer-count sum for `n = 3 * k` (`1 ≤ k`): equals `1 / k!`. -/
theorem sum_weighted_maxPartProduct_three_mul {k : ℕ} (hk : 1 ≤ k) :
    ∑ m ∈ Finset.Icc 1 (3 * k), (1 / (m.factorial : ℚ)) *
      (#((posCompositionsOfLength m (3 * k)).filter
        fun K ↦ K.prod = maxPartProduct (3 * k)) : ℚ) = 1 / (k.factorial : ℚ) := by
  simp only [maxPartProduct_three_mul]; rw [Finset.sum_eq_single k]
  · rw [card_filter_prod_eq_three_pow, Nat.cast_one, mul_one]
  · intro m _ hne; rw [filter_prod_eq_three_pow_of_ne hne]; simp
  · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hk, by omega⟩) hnot

/-- Weighted `1 / m!` maximizer-count sum for `n = 3 * k + 4`: equals `3 / (2 * k!)`. -/
theorem sum_weighted_maxPartProduct_three_mul_add_four (k : ℕ) :
    ∑ m ∈ Finset.Icc 1 (3 * k + 4), (1 / (m.factorial : ℚ)) *
      (#((posCompositionsOfLength m (3 * k + 4)).filter
        fun K ↦ K.prod = maxPartProduct (3 * k + 4)) : ℚ) = 3 / (2 * (k.factorial : ℚ)) := by
  simp only [maxPartProduct_three_mul_add_four]
  have hsub : ({k + 1, k + 2} : Finset ℕ) ⊆ Finset.Icc 1 (3 * k + 4) := fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by omega), card_filter_prod_eq_four_mul_three_pow_succ,
      card_filter_prod_eq_four_mul_three_pow_add_two]
    have hch : ((k + 2).choose 2 : ℚ) = ((k + 2 : ℚ) * (k + 1 : ℚ)) / 2 := by
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rw [Nat.choose_two_right, show r + r + 2 - 1 = r + r + 1 by rfl,
          show (r + r + 2) * (r + r + 1) = 2 * ((r + 1) * (2 * r + 1)) by ring,
          Nat.mul_div_right _ (by decide)]; push_cast; ring
      · rw [Nat.choose_two_right, show 2 * r + 1 + 2 - 1 = 2 * r + 2 by rfl,
          show (2 * r + 1 + 2) * (2 * r + 2) = 2 * ((2 * r + 3) * (r + 1)) by ring,
          Nat.mul_div_right _ (by decide)]; push_cast; ring
    have hfac1 : ((k + 1).factorial : ℚ) = (k + 1 : ℚ) * (k.factorial : ℚ) := by
      simp only [Nat.factorial_succ]; push_cast; ring
    have hfac2 : ((k + 2).factorial : ℚ) = (k + 2 : ℚ) * (k + 1 : ℚ) * (k.factorial : ℚ) := by
      simp only [Nat.factorial_succ]; push_cast; ring
    have : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have : (k + 1 : ℚ) ≠ 0 := by positivity
    have : (k + 2 : ℚ) ≠ 0 := by positivity
    rw [hch, hfac1, hfac2]; push_cast; field_simp; ring
  · intro m _ hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rw [filter_prod_eq_four_mul_three_pow_of_ne hnot.1 hnot.2]; simp

/-- Weighted `1 / m!` maximizer-count sum for `n = 3 * k + 2`: equals `1 / k!`. -/
theorem sum_weighted_maxPartProduct_three_mul_add_two (k : ℕ) :
    ∑ m ∈ Finset.Icc 1 (3 * k + 2), (1 / (m.factorial : ℚ)) *
      (#((posCompositionsOfLength m (3 * k + 2)).filter
        fun K ↦ K.prod = maxPartProduct (3 * k + 2)) : ℚ) = 1 / (k.factorial : ℚ) := by
  simp only [maxPartProduct_three_mul_add_two]; rw [Finset.sum_eq_single (k + 1)]
  · rw [card_filter_prod_eq_two_mul_three_pow, Nat.factorial_succ, Nat.cast_mul]
    have : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  · intro m _ hne; rw [filter_prod_eq_two_mul_three_pow_of_ne hne]; simp
  · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot

/-- Unified `1 / m!`-weighted maximizer-count formula for `lowerTermA ℓ n` (`2 ≤ n`). -/
theorem lowerTermA_eq_sum_weighted_maxPartProduct (ℓ : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    (∑ m ∈ Finset.Icc 1 n, (1 / (m.factorial : ℚ)) *
      (#((posCompositionsOfLength m n).filter fun K ↦ K.prod = maxPartProduct n) : ℚ)) *
        (maxPartProduct n : ℚ) ^ (ℓ - 2) = lowerTermA ℓ n := by
  have := Nat.mod_lt n (by decide : 0 < 3)
  rcases h : n % 3 with _ | _ | _
  · rw [show n = 3 * (n / 3) by omega, sum_weighted_maxPartProduct_three_mul (by omega),
      maxPartProduct_three_mul, lowerTermA_three_mul]; push_cast; ring
  · rw [show n = 3 * ((n - 4) / 3) + 4 by omega, sum_weighted_maxPartProduct_three_mul_add_four,
      maxPartProduct_three_mul_add_four, lowerTermA_three_mul_add_four]; push_cast; ring
  · rw [show n = 3 * ((n - 2) / 3) + 2 by omega, sum_weighted_maxPartProduct_three_mul_add_two,
      maxPartProduct_three_mul_add_two, lowerTermA_three_mul_add_two]; push_cast; ring

/-- The leading asymptotic coefficient $C_1(n)$ of $N_\ell(n)$ in terms of $\ell$
(`main.tex:618–624`). -/
def leadingCoeffC1 (n : ℕ) : ℚ :=
  match n % 3 with
  | 0 => 1 / ((2 : ℚ) ^ (n / 3) * ((n / 3).factorial : ℚ))
  | 1 => 7 / (6 * (2 : ℚ) ^ ((n - 4) / 3) * (((n - 4) / 3).factorial : ℚ))
  | _ => 1 / ((2 : ℚ) ^ ((n - 2) / 3) * (((n - 2) / 3).factorial : ℚ))

/-- Definitional unfolding of `leadingCoeffC1`. -/
theorem leadingCoeffC1_def (n : ℕ) :
    leadingCoeffC1 n = match n % 3 with
      | 0 => 1 / ((2 : ℚ) ^ (n / 3) * ((n / 3).factorial : ℚ))
      | 1 => 7 / (6 * (2 : ℚ) ^ ((n - 4) / 3) * (((n - 4) / 3).factorial : ℚ))
      | _ => 1 / ((2 : ℚ) ^ ((n - 2) / 3) * (((n - 2) / 3).factorial : ℚ)) := by
  rw [leadingCoeffC1]; rfl

@[simp, grind =] theorem leadingCoeffC1_three_mul (k : ℕ) :
    leadingCoeffC1 (3 * k) = 1 / ((2 : ℚ) ^ k * (k.factorial : ℚ)) := by
  rw [leadingCoeffC1_def, show 3 * k % 3 = 0 by omega]; simp
@[simp, grind =] theorem leadingCoeffC1_three_mul_add_four (k : ℕ) :
    leadingCoeffC1 (3 * k + 4) = 7 / (6 * (2 : ℚ) ^ k * (k.factorial : ℚ)) := by
  rw [leadingCoeffC1_def, show (3 * k + 4) % 3 = 1 by omega]; simp
@[simp, grind =] theorem leadingCoeffC1_three_mul_add_two (k : ℕ) :
    leadingCoeffC1 (3 * k + 2) = 1 / ((2 : ℚ) ^ k * (k.factorial : ℚ)) := by
  rw [leadingCoeffC1_def, show (3 * k + 2) % 3 = 2 by omega]; simp

/-- `leadingCoeffC1 n` is strictly positive for all `n : ℕ`. -/
theorem leadingCoeffC1_pos (n : ℕ) : 0 < leadingCoeffC1 n := by
  have hden : ∀ m : ℕ, (0 : ℚ) < (2 : ℚ) ^ m * (m.factorial : ℚ) := fun m ↦
    mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos m))
  have := Nat.mod_lt n (by decide : 0 < 3)
  rcases h : n % 3 with _ | _ | _ <;> simp only [leadingCoeffC1_def, h]
  · exact div_pos (by norm_num) (hden _)
  · exact div_pos (by norm_num) (by have := hden ((n - 4) / 3); linarith)
  · exact div_pos (by norm_num) (hden _)

/-- The leading asymptotic term $B_\ell(n) = C_1(n) \, (M_1(n))^{\ell - 1}$ of $N_\ell(n)$
(`main.tex:615`). -/
def leadingTermB (ℓ n : ℕ) : ℚ := leadingCoeffC1 n * (maxPartProduct n : ℚ) ^ (ℓ - 1)

/-- Definitional unfolding of `leadingTermB`. -/
theorem leadingTermB_def (ℓ n : ℕ) :
    leadingTermB ℓ n = leadingCoeffC1 n * (maxPartProduct n : ℚ) ^ (ℓ - 1) := by
  rw [leadingTermB]

/-- Strict inequality `C_1(n + 1) < C_1(n - 1)` for `5 ≤ n` with `n % 3 = 2` (`main.tex:725`). -/
theorem leadingCoeffC1_add_one_lt_sub_one {n : ℕ} (hn : 5 ≤ n) (hmod : n % 3 = 2) :
    leadingCoeffC1 (n + 1) < leadingCoeffC1 (n - 1) := by
  set k := (n - 5) / 3
  have hk0 : (0 : ℚ) < (k.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hk2 : (0 : ℚ) < ((k + 2).factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos (k + 2))
  rw [show n - 1 = 3 * k + 4 by omega, show n + 1 = 3 * (k + 2) by omega,
    leadingCoeffC1_three_mul_add_four, leadingCoeffC1_three_mul,
    div_lt_div_iff₀ (by positivity) (by positivity),
    show (2 : ℚ) ^ (k + 2) = 4 * (2 : ℚ) ^ k by rw [pow_add]; ring]
  have := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.factorial_le (by omega)) :
    (k.factorial : ℚ) ≤ (k + 2).factorial) (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ k)
  have : (0 : ℚ) < (2 : ℚ) ^ k * (k.factorial : ℚ) := by positivity
  linarith

/-- Leading-coefficient ratio `C_1(n)^2 / (C_1(n-1) * C_1(n+1)) = (6/7) * (n+1) / (n-2)` (`5 ≤ n`,
`n % 3 = 2`, `main.tex:686–690`). -/
theorem leadingCoeffC1_sq_div_mul {n : ℕ} (hn : 5 ≤ n) (hmod : n % 3 = 2) :
    (leadingCoeffC1 n) ^ 2 / (leadingCoeffC1 (n - 1) * leadingCoeffC1 (n + 1)) =
      (6 : ℚ) / 7 * ((n : ℚ) + 1) / ((n : ℚ) - 2) := by
  set k := (n - 5) / 3
  rw [show n - 1 = 3 * k + 4 by omega, show n + 1 = 3 * (k + 2) by omega,
    show n = 3 * (k + 1) + 2 by omega, leadingCoeffC1_three_mul_add_two,
    leadingCoeffC1_three_mul_add_four, leadingCoeffC1_three_mul]
  have hfac1 : ((k + 1).factorial : ℚ) = (k + 1 : ℚ) * (k.factorial : ℚ) := by
    simp only [Nat.factorial_succ]; push_cast; ring
  have hfac2 : ((k + 2).factorial : ℚ) = (k + 2 : ℚ) * (k + 1 : ℚ) * (k.factorial : ℚ) := by
    simp only [Nat.factorial_succ]; push_cast; ring
  have : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have : (k + 1 : ℚ) ≠ 0 := by positivity
  have : (k + 2 : ℚ) ≠ 0 := by positivity
  have : (3 * ((k : ℚ) + 1) + 2) - 2 ≠ 0 := by have : (0 : ℚ) ≤ k := Nat.cast_nonneg k; linarith
  rw [hfac2, hfac1, show (2 : ℚ) ^ (k + 1) = 2 * (2 : ℚ) ^ k by rw [pow_succ'],
    show (2 : ℚ) ^ (k + 2) = 4 * (2 : ℚ) ^ k by rw [pow_add]; ring]
  push_cast; field_simp; ring

/-- Log-linearity `M_1(n)^2 = M_1(n - 1) * M_1(n + 1)` for `5 ≤ n` with `n % 3 = 2`. -/
theorem maxPartProduct_sq_eq_mul_of_mod_three_eq_two {n : ℕ} (hn : 5 ≤ n) (hmod : n % 3 = 2) :
    maxPartProduct n ^ 2 = maxPartProduct (n - 1) * maxPartProduct (n + 1) := by
  set k := (n - 5) / 3
  rw [show n - 1 = 3 * k + 4 by omega, show n + 1 = 3 * (k + 2) by omega,
    show n = 3 * (k + 1) + 2 by omega, maxPartProduct_three_mul_add_two,
    maxPartProduct_three_mul_add_four, maxPartProduct_three_mul, pow_succ', pow_add]; ring

/-- Subleading coefficient $C_2(19) = \frac{41}{6! \, 2^3}$ (`main.tex:769`). -/
def subleadingCoeffC2_19 : ℚ := 41 / ((Nat.factorial 6 : ℚ) * 2 ^ 3)

/-- Definitional unfolding of `subleadingCoeffC2_19`. -/
theorem subleadingCoeffC2_19_def :
    subleadingCoeffC2_19 = 41 / ((Nat.factorial 6 : ℚ) * 2 ^ 3) := by
  rw [subleadingCoeffC2_19]

/-- Subleading coefficient $C_2(20) = \frac{43}{4! \, 4! \, 3! \, 2^3}$ (`main.tex:757–760`). -/
def subleadingCoeffC2_20 : ℚ :=
  43 / ((Nat.factorial 4 : ℚ) * (Nat.factorial 4 : ℚ) * (Nat.factorial 3 : ℚ) * 2 ^ 3)

/-- Definitional unfolding of `subleadingCoeffC2_20`. -/
theorem subleadingCoeffC2_20_def :
    subleadingCoeffC2_20 =
      43 / ((Nat.factorial 4 : ℚ) * (Nat.factorial 4 : ℚ) * (Nat.factorial 3 : ℚ) * 2 ^ 3) := by
  rw [subleadingCoeffC2_20]

/-- Subleading coefficient $C_2(21) = \frac{1}{3! \, 4! \, 2^5}$ (`main.tex:769`). -/
def subleadingCoeffC2_21 : ℚ := 1 / ((Nat.factorial 3 : ℚ) * (Nat.factorial 4 : ℚ) * 2 ^ 5)

/-- Definitional unfolding of `subleadingCoeffC2_21`. -/
theorem subleadingCoeffC2_21_def :
    subleadingCoeffC2_21 = 1 / ((Nat.factorial 3 : ℚ) * (Nat.factorial 4 : ℚ) * 2 ^ 5) := by
  rw [subleadingCoeffC2_21]

end Papers.arxiv_2403_01441
