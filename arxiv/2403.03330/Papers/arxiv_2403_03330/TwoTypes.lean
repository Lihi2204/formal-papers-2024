module

/- Source paper attribution (adapted work):
Authors: Fernanda Gutiérrez and Bernardo Subercaseaux
Title: Assortment Optimization for Conference Goodies with Indifferent Attendees
Source: arXiv:2403.03330v1 (https://arxiv.org/abs/2403.03330v1)
Copyright © 2024 Fernanda Gutiérrez and Bernardo Subercaseaux.
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
Provided without warranties (see Section 5 of CC BY 4.0).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work. -/

public import Papers.arxiv_2403_03330.Model

/-!
# Assortment Optimization for Two Goodie Types (`K = 2`)

This module formalizes Section 2 (`k-2.tex`) of Gutiérrez and Subercaseaux,
*Assortment Optimization for Conference Goodies with Indifferent Attendees*, proving Conjecture 1
(`AssortmentConjecture 2 N`) for `K = 2` goodie types and any total stock `N`.

## Main declarations

- `Papers.arxiv_2403_03330.expectedHappy_fin2_zero_left`,
  `Papers.arxiv_2403_03330.expectedHappy_fin2_zero_right`,
  `Papers.arxiv_2403_03330.expectedHappy_fin2_comm`,
  `Papers.arxiv_2403_03330.expectedHappy_fin2_succ_succ`,
  `Papers.arxiv_2403_03330.expectedHappy_fin2_eq_one_add_half`,
  `Papers.arxiv_2403_03330.expectedHappy_fin2_pos_of_pos`: boundary values, symmetry,
  recurrence equations, and positivity for `K = 2`.
- `Papers.arxiv_2403_03330.expectedHappy_fin2_add_to_min`,
  `Papers.arxiv_2403_03330.expectedHappy_fin2_add_to_min_of_lt`,
  `Papers.arxiv_2403_03330.expectedHappy_fin2_swap_le_of_lt`: monotonicity of `expectedHappy`
  under moving one goodie from the larger stock to the smaller stock.
- `Papers.arxiv_2403_03330.assortmentConjecture_two`,
  `Papers.arxiv_2403_03330.expectedHappy_fin2_even_min_half`,
  `Papers.arxiv_2403_03330.expectedHappy_fin2_even_max_half`: proof of Conjecture 1 for
  `K = 2` and optimality of `![m, m]` for even total stock `2 * m`.

## Source correspondence

Compiled TeX references in `arXiv:2403.03330`:
- `k-2.tex`: `\label{eq:base-case}` (`expectedHappy_fin2_zero_left`,
  `expectedHappy_fin2_zero_right`), `\label{eq:recursive}` (`expectedHappy_fin2_succ_succ`,
  `expectedHappy_fin2_eq_one_add_half`), `\label{lemma:add-to-min-K2}`
  (`expectedHappy_fin2_add_to_min`, `expectedHappy_fin2_add_to_min_of_lt`,
  `expectedHappy_fin2_swap_le_of_lt`), Theorem (`assortmentConjecture_two`).
- `intro.tex`: `\label{conjecture:main}` at `K = 2` (`assortmentConjecture_two`,
  `expectedHappy_fin2_even_min_half`).
-/

@[expose] public section

namespace Papers.arxiv_2403_03330

private lemma assortmentSupport_fin2 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    assortmentSupport ![a, b] = Finset.univ := by
  ext i
  fin_cases i <;> simp [ha, hb]

private lemma update_fin2_zero (a b c : ℕ) :
    Function.update ![a, b] 0 c = ![c, b] := by
  ext i
  fin_cases i <;> simp

private lemma update_fin2_one (a b c : ℕ) :
    Function.update ![a, b] 1 c = ![a, c] := by
  ext i
  fin_cases i <;> simp

private lemma fin2_eq (n : Fin 2 → ℕ) : n = ![n 0, n 1] := by
  ext i
  fin_cases i <;> rfl

private lemma spread_fin2 (h2 : 0 < 2) (a b : ℕ) :
    spread h2 ![a, b] = max a b - min a b := by
  rw [spread_def]
  have hS : Finset.univ.image (![a, b] : Fin 2 → ℕ) = {a, b} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hmax : (Finset.univ.image ![a, b]).max'
      ⟨![a, b] ⟨0, h2⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ = max a b := by
    refine le_antisymm (Finset.max'_le _ _ (max a b) fun x hx ↦ ?_)
      (max_le (Finset.le_max' _ a ?_) (Finset.le_max' _ b ?_))
    · rw [hS] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact le_max_left _ _
      · rw [Finset.mem_singleton.mp hx]
        exact le_max_right _ _
    · rw [hS]; simp
    · rw [hS]; simp
  have hmin : (Finset.univ.image ![a, b]).min'
      ⟨![a, b] ⟨0, h2⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ = min a b := by
    refine le_antisymm (le_min (Finset.min'_le _ a ?_) (Finset.min'_le _ b ?_))
      (Finset.le_min' _ _ (min a b) fun x hx ↦ ?_)
    · rw [hS]; simp
    · rw [hS]; simp
    · rw [hS] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact min_le_left _ _
      · rw [Finset.mem_singleton.mp hx]
        exact min_le_right _ _
  rw [hmax, hmin]

/-! ### `K = 2` boundary cases, symmetry, and recurrence -/

/-- Base case of Model $\mathcal{M}$ for `K = 2` (`eq:base-case`): when the first goodie type has
stock `0`, the expected number of happy attendees is `0`. -/
theorem expectedHappy_fin2_zero_left (b : ℕ) : expectedHappy ![0, b] = 0 := by
  have hsub : assortmentSupport ![0, b] ⊆ {1} := by
    intro i hi
    rw [mem_assortmentSupport] at hi
    fin_cases i
    · simp at hi
    · exact Finset.mem_singleton_self 1
  exact expectedHappy_of_card_support_le_one
    ((Finset.card_le_card hsub).trans_eq (Finset.card_singleton 1))

/-- Symmetry of `expectedHappy` for `K = 2` under swapping the two goodie types. -/
theorem expectedHappy_fin2_comm (a b : ℕ) : expectedHappy ![a, b] = expectedHappy ![b, a] := by
  have heq : ![a, b] = (![b, a] ∘ Equiv.swap (0 : Fin 2) 1) := by
    ext i
    fin_cases i <;> rfl
  rw [heq, expectedHappy_comp_equiv]

/-- Base case of Model $\mathcal{M}$ for `K = 2` (`eq:base-case`): when the second goodie type has
stock `0`, the expected number of happy attendees is `0`. -/
theorem expectedHappy_fin2_zero_right (a : ℕ) : expectedHappy ![a, 0] = 0 :=
  (expectedHappy_fin2_comm a 0).trans (expectedHappy_fin2_zero_left a)

/-- Recursive formula for `expectedHappy` on `K = 2` with positive stocks `a + 1` and `b + 1`
(`eq:recursive`). -/
theorem expectedHappy_fin2_succ_succ (a b : ℕ) :
    expectedHappy ![a + 1, b + 1] =
      1 + (expectedHappy ![a, b + 1] + expectedHappy ![a + 1, b]) / 2 := by
  have hsup : assortmentSupport ![a + 1, b + 1] = Finset.univ :=
    assortmentSupport_fin2 (Nat.succ_ne_zero a) (Nat.succ_ne_zero b)
  have hcard : 1 < (assortmentSupport ![a + 1, b + 1]).card := by
    rw [hsup, Finset.card_fin]
    omega
  rw [expectedHappy_eq_one_add_avg hcard, hsup, Finset.card_fin, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    update_fin2_zero, update_fin2_one, Nat.add_sub_cancel, Nat.add_sub_cancel]
  norm_num
  ring

/-- Recursive formula for `expectedHappy` on `K = 2` with positive stocks `0 < a` and `0 < b`
(`eq:recursive`). -/
theorem expectedHappy_fin2_eq_one_add_half {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    expectedHappy ![a, b] =
      1 + expectedHappy ![a - 1, b] / 2 + expectedHappy ![a, b - 1] / 2 := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, (Nat.sub_add_cancel ha).symm⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, expectedHappy_fin2_succ_succ]
  ring

/-- For `K = 2` with both initial stocks positive (`0 < a` and `0 < b`), at least one attendee is
happy in expectation. -/
theorem expectedHappy_fin2_pos_of_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    1 ≤ expectedHappy ![a, b] := by
  rw [expectedHappy_fin2_eq_one_add_half ha hb]
  linarith [expectedHappy_nonneg ![a - 1, b], expectedHappy_nonneg ![a, b - 1]]

/-! ### Monotonicity under moving one unit to the smaller stock -/

/-- Key inductive lemma for `K = 2` (`\label{lemma:add-to-min-K2}`): if `0 < s < l`, moving one
goodie from the larger stock to the smaller stock does not decrease `expectedHappy`. -/
theorem expectedHappy_fin2_add_to_min {s l : ℕ} (hs : 0 < s) (hsl : s < l) :
    expectedHappy ![s, l + 1] ≤ expectedHappy ![s + 1, l] := by
  suffices h : ∀ N s l : ℕ, s + l = N → 0 < s → s < l →
      expectedHappy ![s, l + 1] ≤ expectedHappy ![s + 1, l] from
    h (s + l) s l rfl hs hsl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro s l hsum hs hsl
    rw [expectedHappy_fin2_eq_one_add_half hs (by omega : 0 < l + 1),
      expectedHappy_fin2_eq_one_add_half (by omega : 0 < s + 1) (hs.trans hsl),
      Nat.add_sub_cancel, Nat.add_sub_cancel]
    have hleft : expectedHappy ![s - 1, l + 1] ≤ expectedHappy ![s, l] := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hs) with hs1 | hs_gt
      · rw [← hs1, Nat.sub_self, expectedHappy_fin2_zero_left]
        exact expectedHappy_nonneg _
      · have hs' : 0 < s - 1 := Nat.sub_pos_of_lt hs_gt
        have hlt' : s - 1 < l := by omega
        have hih := ih (s - 1 + l) (by omega) (s - 1) l rfl hs' hlt'
        rwa [Nat.sub_add_cancel hs] at hih
    have hright : expectedHappy ![s, l] ≤ expectedHappy ![s + 1, l - 1] := by
      have hle : s ≤ l - 1 := by omega
      rcases eq_or_lt_of_le hle with hsl_eq | hsl_lt
      · have hl : l = s + 1 := by omega
        rw [hl, Nat.add_sub_cancel, expectedHappy_fin2_comm]
      · have hl_pos : 0 < l := hs.trans hsl
        have hih := ih (s + (l - 1)) (by omega) s (l - 1) rfl hs hsl_lt
        rwa [Nat.sub_add_cancel hl_pos] at hih
    linarith

/-- Generalization of `expectedHappy_fin2_add_to_min` to all `s < l`, including `s = 0`. -/
theorem expectedHappy_fin2_add_to_min_of_lt {s l : ℕ} (hsl : s < l) :
    expectedHappy ![s, l + 1] ≤ expectedHappy ![s + 1, l] := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [expectedHappy_fin2_zero_left]
    exact expectedHappy_nonneg _
  · exact expectedHappy_fin2_add_to_min hs hsl

/-- Moving one goodie from the larger stock `b` to the smaller stock `a` when `a + 1 < b` does not
decrease `expectedHappy`. -/
theorem expectedHappy_fin2_swap_le_of_lt {a b : ℕ} (hab : a + 1 < b) :
    expectedHappy ![a, b] ≤ expectedHappy ![a + 1, b - 1] := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, (Nat.sub_add_cancel (by omega : 1 ≤ b)).symm⟩
  rw [Nat.add_sub_cancel]
  exact expectedHappy_fin2_add_to_min_of_lt (by omega)

/-! ### Main theorem for `K = 2` and even-sum optimality -/

/-- Conjecture 1 (`\label{conjecture:main}`) holds for `K = 2` goodies and any total stock `N`. -/
theorem assortmentConjecture_two (N : ℕ) : AssortmentConjecture 2 N := by
  rw [assortmentConjecture_def]
  have h2 : 0 < 2 := by omega
  obtain ⟨nStar, hnStar_opt, hnStar_min⟩ := exists_optimal_min_spread h2 N
  obtain ⟨hsum, hmax⟩ := (isOptimalAssortment_iff_max_expectedHappy N nStar).mp hnStar_opt
  let s := min (nStar 0) (nStar 1)
  let l := max (nStar 0) (nStar 1)
  have hsl_sum : s + l = N := by
    have hsum' : nStar 0 + nStar 1 = N := by simpa [Fin.sum_univ_two] using hsum
    omega
  have hhappy_sl : expectedHappy ![s, l] = expectedHappy nStar := by
    rw [fin2_eq nStar]
    by_cases h01 : nStar 0 ≤ nStar 1
    · have hs_eq : s = nStar 0 := min_eq_left h01
      have hl_eq : l = nStar 1 := max_eq_right h01
      rw [hs_eq, hl_eq]
    · have h10 : nStar 1 ≤ nStar 0 := Nat.le_of_not_ge h01
      have hs_eq : s = nStar 1 := min_eq_right h10
      have hl_eq : l = nStar 0 := max_eq_left h10
      rw [hs_eq, hl_eq, expectedHappy_fin2_comm]
  by_cases hs0 : s = 0
  · have hnStar_zero : expectedHappy nStar = 0 := by
      rw [← hhappy_sl, hs0, expectedHappy_fin2_zero_left]
    let b : Fin 2 → ℕ := ![N / 2, N - N / 2]
    refine ⟨b, (isOptimalAssortment_iff_max_expectedHappy N b).mpr ⟨?_, ?_⟩, ?_⟩
    · simp only [b, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      omega
    · intro n hn
      calc
        expectedHappy n ≤ expectedHappy nStar := hmax n hn
        _ = 0 := hnStar_zero
        _ ≤ expectedHappy b := expectedHappy_nonneg b
    · rw [isBalanced_def]
      intro i j
      fin_cases i <;> fin_cases j <;> simp [b] <;> omega
  · by_cases hbal : IsBalanced nStar
    · exact ⟨nStar, hnStar_opt, hbal⟩
    · exfalso
      have hsp_gt : 1 < spread h2 nStar :=
        Nat.lt_of_not_le fun hle ↦ hbal ((spread_le_one_iff_isBalanced h2 nStar).mp hle)
      have hsp_eq : spread h2 nStar = l - s := by
        rw [fin2_eq nStar, spread_fin2]
      have hlt : s + 1 < l := by omega
      have hswap : expectedHappy nStar ≤ expectedHappy ![s + 1, l - 1] :=
        hhappy_sl ▸ expectedHappy_fin2_swap_le_of_lt hlt
      let n' : Fin 2 → ℕ := ![s + 1, l - 1]
      have hn'_opt : IsOptimalAssortment N n' := by
        rw [isOptimalAssortment_iff_max_expectedHappy]
        refine ⟨?_, fun n hn ↦ (hmax n hn).trans hswap⟩
        simp only [n', Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        omega
      have hsp_n' : spread h2 n' = l - s - 2 := by
        dsimp [n']
        rw [spread_fin2]
        omega
      have hmin_le := hnStar_min n' hn'_opt
      omega

/-- For `K = 2` and an even total stock `n₁ + n₂ = 2 * m`, the equal assortment `![m, m]`
minimizes expected unhappy attendees. -/
theorem expectedHappy_fin2_even_min_half {m n₁ n₂ : ℕ} (hsum : n₁ + n₂ = 2 * m) :
    expectedUnhappy ![m, m] ≤ expectedUnhappy ![n₁, n₂] := by
  obtain ⟨nStar, hnStar_opt, hnStar_bal⟩ := assortmentConjecture_two (2 * m)
  obtain ⟨hnStar_sum, hnStar_min⟩ := (isOptimalAssortment_def (2 * m) nStar).mp hnStar_opt
  rw [isBalanced_def] at hnStar_bal
  have h01 := hnStar_bal 0 1
  have h10 := hnStar_bal 1 0
  have hsum' : nStar 0 + nStar 1 = 2 * m := by simpa [Fin.sum_univ_two] using hnStar_sum
  have hstar_eq : nStar = ![m, m] := by
    ext i
    fin_cases i <;> simp <;> omega
  rw [← hstar_eq]
  refine hnStar_min ![n₁, n₂] ?_
  simpa [Fin.sum_univ_two] using hsum

/-- For `K = 2` and an even total stock `n₁ + n₂ = 2 * m`, the equal assortment `![m, m]`
maximizes expected happy attendees. -/
theorem expectedHappy_fin2_even_max_half {m n₁ n₂ : ℕ} (hsum : n₁ + n₂ = 2 * m) :
    expectedHappy ![n₁, n₂] ≤ expectedHappy ![m, m] := by
  have h1 := expectedHappy_add_expectedUnhappy ![n₁, n₂]
  have h2 := expectedHappy_add_expectedUnhappy ![m, m]
  have hsum_eq : (∑ i : Fin 2, (![n₁, n₂] i : ℝ)) = ∑ i : Fin 2, (![m, m] i : ℝ) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact_mod_cast (by omega : n₁ + n₂ = m + m)
  linarith [expectedHappy_fin2_even_min_half hsum]

end Papers.arxiv_2403_03330
