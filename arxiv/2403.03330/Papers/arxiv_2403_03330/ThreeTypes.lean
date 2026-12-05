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

import Papers.arxiv_2403_03330.CouplingAndWald
import Papers.arxiv_2403_03330.TwoTypes

/-!
# Assortment Optimization for Three Goodie Types (`K = 3`)

This module formalizes Section 3 (`k-3.tex`) of Gutiérrez and Subercaseaux,
*Assortment Optimization for Conference Goodies with Indifferent Attendees*, proving Conjecture 1
(`AssortmentConjecture 3 N`) for `K = 3` goodie types and any total stock `N`, via the six
inductive lemmas (`THTB`, `OHOB`, `CTT`, `DTP`, `DITT`, `DILT`) and the `K = 2` specialization
of Wald's upper bound (`expectedHappy_fin_two_le_two_mul_min`). In the simultaneous induction for
`DILT`, this module also supplies the positive-minimum proof (`0 < s`) of the second inequality and
handles the `m = s` edge case via coordinate symmetry. It also formalizes the concrete
non-monotonicity counterexample `h(2, 2, 5) < h(1, 3, 5)` from Section 2.1 (`k-2.tex`).

## Main declarations

- `Papers.arxiv_2403_03330.expectedHappy_fin3_comm01`,
  `Papers.arxiv_2403_03330.expectedHappy_fin3_comm12`,
  `Papers.arxiv_2403_03330.expectedHappy_fin3_comm02`,
  `Papers.arxiv_2403_03330.expectedHappy_fin3_sorted`,
  `Papers.arxiv_2403_03330.expectedHappy_fin3_zero_right`,
  `Papers.arxiv_2403_03330.expectedHappy_fin3_zero_mid`,
  `Papers.arxiv_2403_03330.expectedHappy_fin3_zero_left`,
  `Papers.arxiv_2403_03330.expectedHappy_fin3_succ_succ_succ`,
  `Papers.arxiv_2403_03330.expectedHappy_fin3_eq_one_add_third`,
  `Papers.arxiv_2403_03330.expectedHappy_fin3_one_zero_le_two`: symmetry, sorting,
  reduction to `K = 2`, three-type recurrence equations, and Wald upper bound for `![l, 1, 0]`.
- `Papers.arxiv_2403_03330.expectedHappy_fin3_thtb`,
  `Papers.arxiv_2403_03330.expectedHappy_fin3_ohob`,
  `Papers.arxiv_2403_03330.expectedHappy_fin3_ctt`: the auxiliary boundary-transfer lemmas
  `THTB`, `OHOB`, and `CTT`.
- `Papers.arxiv_2403_03330.expectedHappy_fin3_dtp`,
  `Papers.arxiv_2403_03330.expectedHappy_fin3_ditt`,
  `Papers.arxiv_2403_03330.expectedHappy_fin3_dilt_mid`,
  `Papers.arxiv_2403_03330.expectedHappy_fin3_dilt_min`,
  `Papers.arxiv_2403_03330.expectedHappy_fin3_dilt`: the simultaneous inductive lemmas
  `DTP`, `DITT`, and `DILT`.
- `Papers.arxiv_2403_03330.assortmentConjecture_three`: proof of Conjecture 1 for `K = 3`.
- `Papers.arxiv_2403_03330.expectedHappy_fin3_one_one_one`,
  `Papers.arxiv_2403_03330.expectedHappy_fin3_one_one_two`,
  `Papers.arxiv_2403_03330.expectedHappy_counterexample_non_minmax`: exact evaluations
  `expectedHappy ![1, 1, 1] = 2`, `expectedHappy ![1, 1, 2] = 8 / 3`, and the non-min/max
  transfer counterexample `expectedHappy ![2, 2, 5] < expectedHappy ![1, 3, 5]`.

## Source correspondence

Compiled TeX references in `arXiv:2403.03330`:
- `k-3.tex`: `\label{lemma:THTB}` (`expectedHappy_fin3_thtb`), `\label{lemma:OHOB}`
  (`expectedHappy_fin3_ohob`), `\label{lemma:CTT}` (`expectedHappy_fin3_ctt`),
  `\label{lemma:DTP}` (`expectedHappy_fin3_dtp`), `\label{lemma:DITT}`
  (`expectedHappy_fin3_ditt`), `\label{lemma:DILT}` (`expectedHappy_fin3_dilt_mid`,
  `expectedHappy_fin3_dilt_min`, `expectedHappy_fin3_dilt`), `\label{thm:K-3}`
  (`assortmentConjecture_three`).
- `k-2.tex`: line 104 (`expectedHappy_counterexample_non_minmax`).
- `intro.tex`: `\label{conjecture:main}` at `K = 3` (`assortmentConjecture_three`).
-/

@[expose] public section

namespace Papers.arxiv_2403_03330

private lemma fin3_eq (n : Fin 3 → ℕ) : n = ![n 0, n 1, n 2] := by
  ext i
  fin_cases i <;> rfl

private lemma update_fin3_zero (a b c d : ℕ) :
    Function.update ![a, b, c] 0 d = ![d, b, c] := by
  ext i
  fin_cases i <;> simp

private lemma update_fin3_one (a b c d : ℕ) :
    Function.update ![a, b, c] 1 d = ![a, d, c] := by
  ext i
  fin_cases i <;> simp

private lemma update_fin3_two (a b c d : ℕ) :
    Function.update ![a, b, c] 2 d = ![a, b, d] := by
  ext i
  fin_cases i <;> simp

private lemma sum_fin3 (a b c : ℕ) : ∑ i : Fin 3, ![a, b, c] i = a + b + c := by
  rw [Fin.sum_univ_three]
  rfl

private lemma assortmentSupport_fin3_pos {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    assortmentSupport ![a, b, c] = Finset.univ := by
  ext i
  fin_cases i <;> simp [ha, hb, hc]

private lemma spread_fin3 (h3 : 0 < 3) (a b c : ℕ) :
    spread h3 ![a, b, c] = max a (max b c) - min a (min b c) := by
  rw [spread_def]
  have hS : Finset.univ.image (![a, b, c] : Fin 3 → ℕ) = {a, b, c} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hmax : (Finset.univ.image ![a, b, c]).max'
      ⟨![a, b, c] ⟨0, h3⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ =
      max a (max b c) := by
    refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_)
      (max_le (Finset.le_max' _ a (by rw [hS]; simp))
        (max_le (Finset.le_max' _ b (by rw [hS]; simp))
          (Finset.le_max' _ c (by rw [hS]; simp))))
    rw [hS] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_max_left _ _
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · rw [Finset.mem_singleton.mp hx]
        exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hmin : (Finset.univ.image ![a, b, c]).min'
      ⟨![a, b, c] ⟨0, h3⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ =
      min a (min b c) := by
    refine le_antisymm
      (le_min (Finset.min'_le _ a (by rw [hS]; simp))
        (le_min (Finset.min'_le _ b (by rw [hS]; simp))
          (Finset.min'_le _ c (by rw [hS]; simp))))
      (Finset.le_min' _ _ _ fun x hx ↦ ?_)
    rw [hS] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact min_le_left _ _
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · rw [Finset.mem_singleton.mp hx]
        exact le_trans (min_le_right _ _) (min_le_right _ _)
  rw [hmax, hmin]

/-! ### Symmetry, sorting, reduction to `K = 2`, and three-type recurrence -/

/-- Symmetry of `expectedHappy` for `K = 3` under swapping coordinates `0` and `1`. -/
theorem expectedHappy_fin3_comm01 (a b c : ℕ) :
    expectedHappy ![a, b, c] = expectedHappy ![b, a, c] := by
  have heq : ![a, b, c] = (![b, a, c] ∘ Equiv.swap (0 : Fin 3) 1) := by
    ext i
    fin_cases i <;> rfl
  rw [heq, expectedHappy_comp_equiv]

/-- Symmetry of `expectedHappy` for `K = 3` under swapping coordinates `1` and `2`. -/
theorem expectedHappy_fin3_comm12 (a b c : ℕ) :
    expectedHappy ![a, b, c] = expectedHappy ![a, c, b] := by
  have heq : ![a, b, c] = (![a, c, b] ∘ Equiv.swap (1 : Fin 3) 2) := by
    ext i
    fin_cases i <;> rfl
  rw [heq, expectedHappy_comp_equiv]

/-- Symmetry of `expectedHappy` for `K = 3` under swapping coordinates `0` and `2`. -/
theorem expectedHappy_fin3_comm02 (a b c : ℕ) :
    expectedHappy ![a, b, c] = expectedHappy ![c, b, a] := by
  have heq : ![a, b, c] = (![c, b, a] ∘ Equiv.swap (0 : Fin 3) 2) := by
    ext i
    fin_cases i <;> rfl
  rw [heq, expectedHappy_comp_equiv]

/-- Any three-type assortment `n : Fin 3 → ℕ` can be sorted into descending order `![l, m, s]`
with `s ≤ m ≤ l`, preserving total stock, `spread`, and `expectedHappy`. -/
theorem expectedHappy_fin3_sorted (n : Fin 3 → ℕ) :
    ∃ l m s : ℕ, s ≤ m ∧ m ≤ l ∧ l + m + s = ∑ i, n i ∧
      spread (by omega : 0 < 3) n = l - s ∧ expectedHappy n = expectedHappy ![l, m, s] := by
  let a := n 0
  let b := n 1
  let c := n 2
  have hsum : a + b + c = ∑ i, n i := by simp [a, b, c, Fin.sum_univ_three, add_assoc]
  have hsp : spread (by omega : 0 < 3) n = max a (max b c) - min a (min b c) := by
    rw [fin3_eq n]
    exact spread_fin3 (by omega : 0 < 3) a b c
  simp only [max_def, min_def] at hsp
  rcases le_or_gt a b with hab | hba <;> rcases le_or_gt b c with hbc | hcb <;>
    rcases le_or_gt a c with hac | hca
  · refine ⟨c, b, a, hab, hbc, by omega, by rw [hsp]; split_ifs; omega, ?_⟩
    rw [fin3_eq n, expectedHappy_fin3_comm02]
  · omega
  · refine ⟨b, c, a, hac, hcb.le, by omega, by rw [hsp]; split_ifs <;> omega, ?_⟩
    rw [fin3_eq n, expectedHappy_fin3_comm01, expectedHappy_fin3_comm12]
  · refine ⟨b, a, c, hca.le, hab, by omega, by rw [hsp]; split_ifs <;> omega, ?_⟩
    rw [fin3_eq n, expectedHappy_fin3_comm01]
  · refine ⟨c, a, b, hba.le, hac, by omega, by rw [hsp]; split_ifs <;> omega, ?_⟩
    rw [fin3_eq n, expectedHappy_fin3_comm02, expectedHappy_fin3_comm12]
  · refine ⟨a, c, b, hbc, hca.le, by omega, by rw [hsp]; split_ifs <;> omega, ?_⟩
    rw [fin3_eq n, expectedHappy_fin3_comm12]
  · omega
  · refine ⟨a, b, c, hcb.le, hba.le, by omega, by rw [hsp]; split_ifs <;> omega, ?_⟩
    rw [fin3_eq n]

/-- When the third goodie type has zero stock, `expectedHappy` for `K = 3` reduces to `K = 2`. -/
theorem expectedHappy_fin3_zero_right (a b : ℕ) :
    expectedHappy ![a, b, 0] = expectedHappy ![a, b] := by
  suffices h : ∀ N a b : ℕ, a + b = N → expectedHappy ![a, b, 0] = expectedHappy ![a, b] from
    h (a + b) a b rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro a b hsum
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have hsub : assortmentSupport ![0, b, 0] ⊆ {1} := by
        intro i hi
        rw [mem_assortmentSupport] at hi
        fin_cases i <;> simp at hi ⊢
      have hcard : (assortmentSupport ![0, b, 0]).card ≤ 1 :=
        (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 1)
      rw [expectedHappy_of_card_support_le_one hcard, expectedHappy_fin2_zero_left]
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · have hsub : assortmentSupport ![a, 0, 0] ⊆ {0} := by
          intro i hi
          rw [mem_assortmentSupport] at hi
          fin_cases i <;> simp at hi ⊢
        have hcard : (assortmentSupport ![a, 0, 0]).card ≤ 1 :=
          (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0)
        rw [expectedHappy_of_card_support_le_one hcard, expectedHappy_fin2_zero_right]
      · have hsup : assortmentSupport ![a, b, 0] = {0, 1} := by
          ext i
          fin_cases i <;> simp [ha.ne', hb.ne']
        have hne : (0 : Fin 3) ≠ 1 := by decide
        have hcard_eq : (assortmentSupport ![a, b, 0]).card = 2 := by
          rw [hsup, Finset.card_pair hne]
        have hcard : 1 < (assortmentSupport ![a, b, 0]).card := by omega
        rw [expectedHappy_eq_one_add_avg hcard, hcard_eq, hsup, Finset.sum_pair hne]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          update_fin3_zero, update_fin3_one]
        have ih1 := ih ((a - 1) + b) (by omega) (a - 1) b rfl
        have ih2 := ih (a + (b - 1)) (by omega) a (b - 1) rfl
        rw [ih1, ih2, expectedHappy_fin2_eq_one_add_half ha hb]
        ring

/-- When the second goodie type has zero stock, `expectedHappy` for `K = 3` reduces to `K = 2`. -/
theorem expectedHappy_fin3_zero_mid (a c : ℕ) :
    expectedHappy ![a, 0, c] = expectedHappy ![a, c] := by
  rw [expectedHappy_fin3_comm12, expectedHappy_fin3_zero_right]

/-- When the first goodie type has zero stock, `expectedHappy` for `K = 3` reduces to `K = 2`. -/
theorem expectedHappy_fin3_zero_left (b c : ℕ) :
    expectedHappy ![0, b, c] = expectedHappy ![b, c] := by
  rw [expectedHappy_fin3_comm02, expectedHappy_fin3_zero_right, expectedHappy_fin2_comm]

/-- Recursive formula for `expectedHappy` on `K = 3` with positive stocks
`a + 1`, `b + 1`, and `c + 1`. -/
theorem expectedHappy_fin3_succ_succ_succ (a b c : ℕ) :
    expectedHappy ![a + 1, b + 1, c + 1] =
      1 + (expectedHappy ![a, b + 1, c + 1] + expectedHappy ![a + 1, b, c + 1] +
        expectedHappy ![a + 1, b + 1, c]) / 3 := by
  have hsup : assortmentSupport ![a + 1, b + 1, c + 1] = Finset.univ :=
    assortmentSupport_fin3_pos (Nat.succ_ne_zero a) (Nat.succ_ne_zero b) (Nat.succ_ne_zero c)
  have hcard : 1 < (assortmentSupport ![a + 1, b + 1, c + 1]).card := by
    rw [hsup, Finset.card_fin]
    omega
  rw [expectedHappy_eq_one_add_avg hcard, hsup, Finset.card_fin, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    update_fin3_zero, update_fin3_one, update_fin3_two, Nat.add_sub_cancel]
  norm_num
  ring

/-- Recursive formula for `expectedHappy` on `K = 3` with positive stocks `0 < a`, `0 < b`,
and `0 < c`. -/
theorem expectedHappy_fin3_eq_one_add_third {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    expectedHappy ![a, b, c] =
      1 + (expectedHappy ![a - 1, b, c] + expectedHappy ![a, b - 1, c] +
        expectedHappy ![a, b, c - 1]) / 3 := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, (Nat.sub_add_cancel ha).symm⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, (Nat.sub_add_cancel hc).symm⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel,
    expectedHappy_fin3_succ_succ_succ]

/-- Specialization of Wald's bound (`lemma:wald`) to `![l, 1, 0]`:
`expectedHappy ![l, 1, 0] ≤ 2`. -/
theorem expectedHappy_fin3_one_zero_le_two (l : ℕ) : expectedHappy ![l, 1, 0] ≤ 2 := by
  rw [expectedHappy_fin3_zero_right]
  calc
    expectedHappy ![l, 1] ≤ 2 * (min l 1 : ℝ) := by
      simpa using expectedHappy_fin_two_le_two_mul_min ![l, 1]
    _ ≤ 2 := by
      have hmin : (min l 1 : ℝ) ≤ 1 := by exact_mod_cast min_le_right l 1
      linarith

private lemma expectedHappy_fin3_zero_right_eq_one_add_half {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    expectedHappy ![a, b, 0] =
      1 + (expectedHappy ![a - 1, b, 0] + expectedHappy ![a, b - 1, 0]) / 2 := by
  rw [expectedHappy_fin3_zero_right, expectedHappy_fin3_zero_right,
    expectedHappy_fin3_zero_right, expectedHappy_fin2_eq_one_add_half ha hb]
  ring

private lemma expectedHappy_fin3_zero_right_eq_third {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    expectedHappy ![a, b, 0] =
      1 + expectedHappy ![a - 1, b, 0] / 3 + expectedHappy ![a, b - 1, 0] / 3 +
        (expectedHappy ![a, b, 0] - 1) / 3 := by
  have h := expectedHappy_fin3_zero_right_eq_one_add_half ha hb
  linarith

private lemma expectedHappy_fin3_zero_left_eq_one_add_half {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    expectedHappy ![0, a, b] =
      1 + (expectedHappy ![0, a - 1, b] + expectedHappy ![0, a, b - 1]) / 2 := by
  rw [expectedHappy_fin3_zero_left, expectedHappy_fin3_zero_left,
    expectedHappy_fin3_zero_left, expectedHappy_fin2_eq_one_add_half ha hb]
  ring

private lemma expectedHappy_fin3_zero_zero_left (c : ℕ) : expectedHappy ![0, 0, c] = 0 := by
  rw [expectedHappy_fin3_zero_left, expectedHappy_fin2_zero_left]

/-! ### Auxiliary boundary-transfer lemmas (`THTB`, `OHOB`, `CTT`) -/

/-- Lemma `THTB` (`\label{lemma:THTB}`): for `0 < m ≤ l`,
`expectedHappy ![l, m, 0] ≤ expectedHappy ![l - 1, m - 1, 0] + 2`. -/
theorem expectedHappy_fin3_thtb {l m : ℕ} (hm : 0 < m) (hml : m ≤ l) :
    expectedHappy ![l, m, 0] ≤ expectedHappy ![l - 1, m - 1, 0] + 2 := by
  suffices h : ∀ N l m : ℕ, l + m = N → 0 < m → m ≤ l →
      expectedHappy ![l, m, 0] ≤ expectedHappy ![l - 1, m - 1, 0] + 2 from
    h (l + m) l m rfl hm hml
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro l m hsum hm hml
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm_gt
    · calc
        expectedHappy ![l, 1, 0] ≤ 2 := expectedHappy_fin3_one_zero_le_two l
        _ ≤ expectedHappy ![l - 1, 1 - 1, 0] + 2 := by
          linarith [expectedHappy_nonneg ![l - 1, 1 - 1, 0]]
    · have hl_pos : 0 < l := lt_of_lt_of_le hm hml
      have hl1_pos : 0 < l - 1 := by omega
      have hm1_pos : 0 < m - 1 := by omega
      rw [expectedHappy_fin3_zero_right_eq_one_add_half hl_pos hm,
        expectedHappy_fin3_zero_right_eq_one_add_half hl1_pos hm1_pos]
      have h1 : expectedHappy ![l - 1, m, 0] ≤ expectedHappy ![l - 2, m - 1, 0] + 2 := by
        rcases eq_or_lt_of_le hml with heq | hlt
        · rw [← heq, expectedHappy_fin3_comm01 (m - 1) m 0,
            expectedHappy_fin3_comm01 (m - 2) (m - 1) 0]
          have hih := ih (m + (m - 1)) (by omega) m (m - 1) rfl hm1_pos (Nat.sub_le m 1)
          have hsub : m - 1 - 1 = m - 2 := by omega
          rwa [hsub] at hih
        · have hih := ih ((l - 1) + m) (by omega) (l - 1) m rfl hm (by omega)
          have hsub : l - 1 - 1 = l - 2 := by omega
          rwa [hsub] at hih
      have h2 : expectedHappy ![l, m - 1, 0] ≤ expectedHappy ![l - 1, m - 2, 0] + 2 := by
        have hih := ih (l + (m - 1)) (by omega) l (m - 1) rfl hm1_pos (by omega)
        have hsub : m - 1 - 1 = m - 2 := by omega
        rwa [hsub] at hih
      have hl_sub : l - 1 - 1 = l - 2 := by omega
      have hm_sub : m - 1 - 1 = m - 2 := by omega
      rw [hl_sub, hm_sub]
      linarith

/-- Lemma `OHOB` (`\label{lemma:OHOB}`): for `0 < m ≤ l`,
`expectedHappy ![l, m, 0] ≤ expectedHappy ![l - 1, m - 1, 1] + 1`. -/
theorem expectedHappy_fin3_ohob {l m : ℕ} (hm : 0 < m) (hml : m ≤ l) :
    expectedHappy ![l, m, 0] ≤ expectedHappy ![l - 1, m - 1, 1] + 1 := by
  suffices h : ∀ N l m : ℕ, l + m = N → 0 < m → m ≤ l →
      expectedHappy ![l, m, 0] ≤ expectedHappy ![l - 1, m - 1, 1] + 1 from
    h (l + m) l m rfl hm hml
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro l m hsum hm hml
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with hm1 | hm_gt
    · obtain rfl : m = 1 := hm1.symm
      have hl_pos : 0 < l := hml
      rw [expectedHappy_fin3_zero_right_eq_one_add_half hl_pos hm,
        Nat.sub_self, expectedHappy_fin3_zero_right, expectedHappy_fin3_zero_right,
        expectedHappy_fin2_zero_right, add_zero,
        expectedHappy_fin3_comm12, expectedHappy_fin3_zero_right]
      linarith [expectedHappy_nonneg ![l - 1, 1]]
    · have hl_pos : 0 < l := lt_of_lt_of_le hm hml
      have hl1_pos : 0 < l - 1 := by omega
      have hm1_pos : 0 < m - 1 := by omega
      rw [expectedHappy_fin3_zero_right_eq_third hl_pos hm,
        expectedHappy_fin3_eq_one_add_third hl1_pos hm1_pos Nat.zero_lt_one,
        Nat.sub_self]
      have h1 : expectedHappy ![l - 1, m, 0] ≤ expectedHappy ![l - 2, m - 1, 1] + 1 := by
        rcases eq_or_lt_of_le hml with heq | hlt
        · rw [← heq, expectedHappy_fin3_comm01 (m - 1) m 0,
            expectedHappy_fin3_comm01 (m - 2) (m - 1) 1]
          have hih := ih (m + (m - 1)) (by omega) m (m - 1) rfl hm1_pos (Nat.sub_le m 1)
          have hsub : m - 1 - 1 = m - 2 := by omega
          rwa [hsub] at hih
        · have hih := ih ((l - 1) + m) (by omega) (l - 1) m rfl hm (by omega)
          have hsub : l - 1 - 1 = l - 2 := by omega
          rwa [hsub] at hih
      have h2 : expectedHappy ![l, m - 1, 0] ≤ expectedHappy ![l - 1, m - 2, 1] + 1 := by
        have hih := ih (l + (m - 1)) (by omega) l (m - 1) rfl hm1_pos (by omega)
        have hsub : m - 1 - 1 = m - 2 := by omega
        rwa [hsub] at hih
      have h3 : expectedHappy ![l, m, 0] ≤ expectedHappy ![l - 1, m - 1, 0] + 2 :=
        expectedHappy_fin3_thtb hm hml
      have hl_sub : l - 1 - 1 = l - 2 := by omega
      have hm_sub : m - 1 - 1 = m - 2 := by omega
      rw [hl_sub, hm_sub]
      linarith

/-- Exact Model $\mathcal{M}$ evaluation: `expectedHappy ![1, 1, 1] = 2`. -/
theorem expectedHappy_fin3_one_one_one : expectedHappy ![1, 1, 1] = 2 := by
  have h011 : expectedHappy ![0, 1, 1] = 1 := by
    rw [expectedHappy_fin3_zero_left_eq_one_add_half Nat.zero_lt_one Nat.zero_lt_one,
      Nat.sub_self, expectedHappy_fin3_zero_zero_left,
      expectedHappy_fin3_comm12, expectedHappy_fin3_zero_zero_left]
    norm_num
  have h101 : expectedHappy ![1, 0, 1] = 1 := by
    rw [expectedHappy_fin3_comm01, h011]
  have h110 : expectedHappy ![1, 1, 0] = 1 := by
    rw [expectedHappy_fin3_comm02, h011]
  rw [expectedHappy_fin3_succ_succ_succ 0 0 0, h011, h101, h110]
  norm_num

/-- Exact Model $\mathcal{M}$ evaluation: `expectedHappy ![1, 1, 2] = 8 / 3`. -/
theorem expectedHappy_fin3_one_one_two : expectedHappy ![1, 1, 2] = 8 / 3 := by
  have h011 : expectedHappy ![0, 1, 1] = 1 := by
    rw [expectedHappy_fin3_zero_left, expectedHappy_fin2_succ_succ 0 0,
      expectedHappy_fin2_zero_left, expectedHappy_fin2_zero_right]
    norm_num
  have h012 : expectedHappy ![0, 1, 2] = 3 / 2 := by
    rw [expectedHappy_fin3_zero_left_eq_one_add_half Nat.zero_lt_one (by omega : 0 < 2)]
    simp only [Nat.sub_self, expectedHappy_fin3_zero_zero_left, h011]
    norm_num
  have h102 : expectedHappy ![1, 0, 2] = 3 / 2 := by
    rw [expectedHappy_fin3_comm01, h012]
  rw [expectedHappy_fin3_succ_succ_succ 0 0 1, h012, h102, expectedHappy_fin3_one_one_one]
  norm_num

/-- Lemma `CTT` (`\label{lemma:CTT}`): for `2 ≤ m ≤ l`,
`expectedHappy ![l, m, 0] ≤ expectedHappy ![l - 1, m - 1, 2]`. -/
theorem expectedHappy_fin3_ctt {l m : ℕ} (hm : 2 ≤ m) (hml : m ≤ l) :
    expectedHappy ![l, m, 0] ≤ expectedHappy ![l - 1, m - 1, 2] := by
  suffices h : ∀ N l m : ℕ, l + m = N → 2 ≤ m → m ≤ l →
      expectedHappy ![l, m, 0] ≤ expectedHappy ![l - 1, m - 1, 2] from
    h (l + m) l m rfl hm hml
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro l m hsum hm hml
    rcases eq_or_lt_of_le (le_trans hm hml) with h2l | hl_gt
    · obtain rfl : m = 2 := by omega
      obtain rfl : l = 2 := by omega
      rw [expectedHappy_fin3_zero_right, expectedHappy_two_two]
      change (5 / 2 : ℝ) ≤ expectedHappy ![1, 1, 2]
      rw [expectedHappy_fin3_one_one_two]
      norm_num
    · have hl_pos : 0 < l := by omega
      have hm_pos : 0 < m := by omega
      have hl1_pos : 0 < l - 1 := by omega
      have hm1_pos : 0 < m - 1 := by omega
      rw [expectedHappy_fin3_zero_right_eq_third hl_pos hm_pos,
        expectedHappy_fin3_eq_one_add_third hl1_pos hm1_pos (by omega : 0 < 2)]
      have h1 : expectedHappy ![l - 1, m, 0] ≤ expectedHappy ![l - 2, m - 1, 2] := by
        rcases eq_or_lt_of_le hml with heq | hlt
        · rw [← heq, expectedHappy_fin3_comm01 (m - 1) m 0,
            expectedHappy_fin3_comm01 (m - 2) (m - 1) 2]
          have hih := ih (m + (m - 1)) (by omega) m (m - 1) rfl (by omega) (Nat.sub_le m 1)
          have hsub : m - 1 - 1 = m - 2 := by omega
          rwa [hsub] at hih
        · have hih := ih ((l - 1) + m) (by omega) (l - 1) m rfl hm (by omega)
          have hsub : l - 1 - 1 = l - 2 := by omega
          rwa [hsub] at hih
      have h2 : expectedHappy ![l, m - 1, 0] ≤ expectedHappy ![l - 1, m - 2, 2] := by
        rcases eq_or_lt_of_le hm with hm2 | hm_gt
        · rw [← hm2]
          change expectedHappy ![l, 1, 0] ≤ expectedHappy ![l - 1, 0, 2]
          rw [expectedHappy_fin3_zero_right l 1, expectedHappy_fin2_comm l 1,
            expectedHappy_fin3_zero_mid (l - 1) 2, expectedHappy_fin2_comm (l - 1) 2]
          exact expectedHappy_fin2_swap_le_of_lt (by omega : 1 + 1 < l)
        · have hih := ih (l + (m - 1)) (by omega) l (m - 1) rfl (by omega) (by omega)
          have hsub : m - 1 - 1 = m - 2 := by omega
          rwa [hsub] at hih
      have h3 : expectedHappy ![l, m, 0] ≤ expectedHappy ![l - 1, m - 1, 1] + 1 :=
        expectedHappy_fin3_ohob hm_pos hml
      have hl_sub : l - 1 - 1 = l - 2 := by omega
      have hm_sub : m - 1 - 1 = m - 2 := by omega
      have h2_sub : (2 : ℕ) - 1 = 1 := rfl
      rw [hl_sub, hm_sub, h2_sub]
      linarith

/-! ### Simultaneous induction (`DTP`, `DITT`, `DILT`) -/

private def ThreeTypesIH (k : ℕ) : Prop :=
  (∀ l m s : ℕ, l + m + s = k → s ≤ m → m ≤ l → s + 2 ≤ m →
    expectedHappy ![l, m, s] ≤ expectedHappy ![l - 1, m - 1, s + 2]) ∧
  (∀ l s : ℕ, 2 * l + s + 1 = k → s < l →
    expectedHappy ![l + 1, l, s] ≤ expectedHappy ![l, l, s + 1]) ∧
  (∀ l m s : ℕ, l + m + s + 1 = k → s ≤ m → m < l →
    expectedHappy ![l + 1, m, s] ≤ expectedHappy ![l, m + 1, s]) ∧
  (∀ l m s : ℕ, l + m + s + 1 = k → s ≤ m → m < l →
    expectedHappy ![l + 1, m, s] ≤ expectedHappy ![l, m, s + 1])

private lemma threeTypes_dtp_step {N : ℕ} (ih : ∀ k < N, ThreeTypesIH k) :
    ∀ l m s : ℕ, l + m + s = N → s ≤ m → m ≤ l → s + 2 ≤ m →
      expectedHappy ![l, m, s] ≤ expectedHappy ![l - 1, m - 1, s + 2] := by
  intro l m s hsum hsm hml hsm2
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · exact expectedHappy_fin3_ctt (by omega) hml
  · have hl_pos : 0 < l := by omega
    have hm_pos : 0 < m := by omega
    have hl1_pos : 0 < l - 1 := by omega
    have hm1_pos : 0 < m - 1 := by omega
    have hs2_pos : 0 < s + 2 := by omega
    rw [expectedHappy_fin3_eq_one_add_third hl_pos hm_pos hs_pos,
      expectedHappy_fin3_eq_one_add_third hl1_pos hm1_pos hs2_pos]
    have h1 : expectedHappy ![l - 1, m, s] ≤ expectedHappy ![l - 2, m - 1, s + 2] := by
      rcases eq_or_lt_of_le hml with heq | hlt
      · rw [← heq, expectedHappy_fin3_comm01 (m - 1) m s,
          expectedHappy_fin3_comm01 (m - 2) (m - 1) (s + 2)]
        rcases eq_or_lt_of_le hsm2 with heq2 | hlt2
        · have hle1 : m = s + 2 := by omega
          have hsub1 : m - 1 = s + 1 := by omega
          have hsub2 : m - 2 = s := by omega
          rw [hsub1, hsub2, hle1, expectedHappy_fin3_comm01 (s + 2) (s + 1) s,
            expectedHappy_fin3_comm12 (s + 1) (s + 2) s]
        · have hih := (ih (N - 1) (by omega)).1 m (m - 1) s (by omega) (by omega)
            (Nat.sub_le m 1) (by omega)
          have hsub1 : m - 1 - 1 = m - 2 := by omega
          rwa [hsub1] at hih
      · have hih := (ih (N - 1) (by omega)).1 (l - 1) m s (by omega) hsm (by omega) hsm2
        have hsub1 : l - 1 - 1 = l - 2 := by omega
        rwa [hsub1] at hih
    have h2 : expectedHappy ![l, m - 1, s] ≤ expectedHappy ![l - 1, m - 2, s + 2] := by
      rcases eq_or_lt_of_le hsm2 with heq | hlt2
      · have hm_eq : m = s + 2 := heq.symm
        rcases eq_or_lt_of_le hml with heq_ml | hlt_ml
        · have hsub1 : m - 1 = s + 1 := by omega
          have hsub2 : m - 2 = s := by omega
          rw [← heq_ml, hsub1, hsub2, hm_eq, expectedHappy_fin3_comm01 (s + 2) (s + 1) s,
            expectedHappy_fin3_comm12 (s + 1) (s + 2) s]
        · rw [expectedHappy_fin3_comm12 (l - 1) (m - 2) (s + 2)]
          have hih := (ih (N - 1) (by omega)).2.2.1 (l - 1) (s + 1) s (by omega) (by omega)
            (by omega)
          have hl_sub : (l - 1) + 1 = l := Nat.sub_add_cancel hl_pos
          have hm1_eq : m - 1 = s + 1 := by omega
          have hm2_eq : m - 2 = s := by omega
          have hs2_eq : s + 1 + 1 = s + 2 := rfl
          rw [hl_sub, hs2_eq] at hih
          rwa [hm1_eq, hm2_eq]
      · have hih := (ih (N - 1) (by omega)).1 l (m - 1) s (by omega) (by omega) (by omega)
          (by omega)
        have hsub2 : m - 1 - 1 = m - 2 := by omega
        rwa [hsub2] at hih
    have h3 : expectedHappy ![l, m, s - 1] ≤ expectedHappy ![l - 1, m - 1, s + 1] := by
      have hih := (ih (N - 1) (by omega)).1 l m (s - 1) (by omega) (by omega) hml (by omega)
      have hs_eq : s - 1 + 2 = s + 1 := by omega
      rwa [hs_eq] at hih
    have hl_sub : l - 1 - 1 = l - 2 := by omega
    have hm_sub : m - 1 - 1 = m - 2 := by omega
    have hs_sub : s + 2 - 1 = s + 1 := by omega
    rw [hl_sub, hm_sub, hs_sub]
    linarith

private lemma threeTypes_ditt_step {N : ℕ} (ih : ∀ k < N, ThreeTypesIH k) :
    ∀ l s : ℕ, 2 * l + s + 1 = N → s < l →
      expectedHappy ![l + 1, l, s] ≤ expectedHappy ![l, l, s + 1] := by
  intro l s hsum hsl
  have hl_pos : 0 < l := lt_of_le_of_lt (Nat.zero_le s) hsl
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · rw [expectedHappy_fin3_zero_right_eq_third (by omega : 0 < l + 1) hl_pos,
      expectedHappy_fin3_eq_one_add_third hl_pos hl_pos Nat.zero_lt_one,
      Nat.add_sub_cancel, Nat.sub_self]
    have h1 : expectedHappy ![l + 1, l - 1, 0] ≤ expectedHappy ![l - 1, l, 1] := by
      rw [expectedHappy_fin3_comm01 (l - 1) l 1]
      exact (ih (N - 1) (by omega)).2.2.2 l (l - 1) 0 (by omega) (Nat.zero_le _) (by omega)
    have h2 : expectedHappy ![l + 1, l, 0] ≤ expectedHappy ![l, l - 1, 1] + 1 := by
      simpa using expectedHappy_fin3_ohob hl_pos (by omega : l ≤ l + 1)
    linarith
  · rw [expectedHappy_fin3_eq_one_add_third (by omega : 0 < l + 1) hl_pos hs_pos,
      expectedHappy_fin3_eq_one_add_third hl_pos hl_pos (by omega : 0 < s + 1),
      Nat.add_sub_cancel, Nat.add_sub_cancel]
    have h1 : expectedHappy ![l + 1, l - 1, s] ≤ expectedHappy ![l, l - 1, s + 1] :=
      (ih (N - 1) (by omega)).2.2.2 l (l - 1) s (by omega) (by omega) (by omega)
    have h2 : expectedHappy ![l + 1, l, s - 1] ≤ expectedHappy ![l - 1, l, s + 1] := by
      rw [expectedHappy_fin3_comm01 (l - 1) l (s + 1)]
      have hih := (ih (N - 1) (by omega)).1 (l + 1) l (s - 1) (by omega) (by omega)
        (Nat.le_succ l) (by omega)
      have hl_sub : l + 1 - 1 = l := Nat.add_sub_cancel l 1
      have hs_eq : s - 1 + 2 = s + 1 := by omega
      rwa [hl_sub, hs_eq] at hih
    linarith

private lemma threeTypes_dilt_mid_step {N : ℕ} (ih : ∀ k < N, ThreeTypesIH k) :
    ∀ l m s : ℕ, l + m + s + 1 = N → s ≤ m → m < l →
      expectedHappy ![l + 1, m, s] ≤ expectedHappy ![l, m + 1, s] := by
  intro l m s hsum hsm hml
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · rw [expectedHappy_fin3_zero_right (l + 1) m, expectedHappy_fin2_comm (l + 1) m,
      expectedHappy_fin3_zero_right l (m + 1), expectedHappy_fin2_comm l (m + 1)]
    exact expectedHappy_fin2_add_to_min_of_lt hml
  · have hm_pos : 0 < m := lt_of_lt_of_le hs_pos hsm
    have hl_pos : 0 < l := lt_trans hm_pos hml
    rw [expectedHappy_fin3_eq_one_add_third (by omega : 0 < l + 1) hm_pos hs_pos,
      expectedHappy_fin3_eq_one_add_third hl_pos (by omega : 0 < m + 1) hs_pos,
      Nat.add_sub_cancel, Nat.add_sub_cancel]
    have h1 : expectedHappy ![l + 1, m - 1, s] ≤ expectedHappy ![l, m, s] := by
      rcases eq_or_lt_of_le hsm with rfl | hsm_lt
      · rw [expectedHappy_fin3_comm12 (l + 1) (s - 1) s]
        have hih := (ih (N - 1) (by omega)).2.2.2 l s (s - 1) (by omega) (Nat.sub_le s 1) hml
        have hs_eq : s - 1 + 1 = s := Nat.sub_add_cancel hs_pos
        rwa [hs_eq] at hih
      · have hih := (ih (N - 1) (by omega)).2.2.1 l (m - 1) s (by omega) (by omega) (by omega)
        have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
        rwa [hm_eq] at hih
    have h2 : expectedHappy ![l + 1, m, s - 1] ≤ expectedHappy ![l, m + 1, s - 1] :=
      (ih (N - 1) (by omega)).2.2.1 l m (s - 1) (by omega) (by omega) hml
    have h3 : expectedHappy ![l, m, s] ≤ expectedHappy ![l - 1, m + 1, s] := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hml) with heq | hlt
      · have hl_eq : l = m + 1 := heq.symm
        rw [hl_eq, Nat.add_sub_cancel, expectedHappy_fin3_comm01 (m + 1) m s]
      · have hih := (ih (N - 1) (by omega)).2.2.1 (l - 1) m s (by omega) hsm (by omega)
        have hl_eq : l - 1 + 1 = l := Nat.sub_add_cancel hl_pos
        rwa [hl_eq] at hih
    linarith

private lemma threeTypes_dilt_min_step {N : ℕ} (ih : ∀ k < N, ThreeTypesIH k)
    (hdilt_mid : ∀ l m s : ℕ, l + m + s + 1 = N → s ≤ m → m < l →
      expectedHappy ![l + 1, m, s] ≤ expectedHappy ![l, m + 1, s]) :
    ∀ l m s : ℕ, l + m + s + 1 = N → s ≤ m → m < l →
      expectedHappy ![l + 1, m, s] ≤ expectedHappy ![l, m, s + 1] := by
  intro l m s hsum hsm hml
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [expectedHappy_fin3_zero_right, expectedHappy_fin2_zero_right]
      exact expectedHappy_nonneg _
    · have hl_pos : 0 < l := lt_trans hm_pos hml
      rw [expectedHappy_fin3_zero_right_eq_third (by omega : 0 < l + 1) hm_pos,
        expectedHappy_fin3_eq_one_add_third hl_pos hm_pos Nat.zero_lt_one,
        Nat.add_sub_cancel, Nat.sub_self]
      have h1 : expectedHappy ![l, m, 0] ≤ expectedHappy ![l - 1, m, 1] := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hml) with heq | hlt
        · have hih := (ih (N - 1) (by omega)).2.1 m 0 (by omega) hm_pos
          have hl_eq : l = m + 1 := heq.symm
          have hl1_eq : l - 1 = m := by omega
          rw [hl1_eq, hl_eq]
          exact hih
        · have hih := (ih (N - 1) (by omega)).2.2.2 (l - 1) m 0 (by omega) (Nat.zero_le m)
            (by omega)
          have hl_eq : l - 1 + 1 = l := Nat.sub_add_cancel hl_pos
          rwa [hl_eq] at hih
      have h2 : expectedHappy ![l + 1, m - 1, 0] ≤ expectedHappy ![l, m - 1, 1] :=
        (ih (N - 1) (by omega)).2.2.2 l (m - 1) 0 (by omega) (Nat.zero_le _) (by omega)
      have h3 : expectedHappy ![l + 1, m, 0] - 1 ≤ expectedHappy ![l, m, 0] := by
        have hrec := expectedHappy_fin3_zero_right_eq_one_add_half (by omega : 0 < l + 1) hm_pos
        rw [Nat.add_sub_cancel] at hrec
        have hk2 : expectedHappy ![l + 1, m - 1, 0] ≤ expectedHappy ![l, m, 0] := by
          rw [expectedHappy_fin3_zero_right (l + 1) (m - 1),
            expectedHappy_fin2_comm (l + 1) (m - 1),
            expectedHappy_fin3_zero_right l m, expectedHappy_fin2_comm l m]
          have hadd := expectedHappy_fin2_add_to_min_of_lt (by omega : m - 1 < l)
          rwa [Nat.sub_add_cancel hm_pos] at hadd
        linarith
      linarith
  · rcases eq_or_lt_of_le hsm with rfl | hsm_lt
    · rw [expectedHappy_fin3_comm12 l s (s + 1)]
      exact hdilt_mid l s s hsum le_rfl hml
    · have hm_pos : 0 < m := lt_trans hs_pos hsm_lt
      have hl_pos : 0 < l := lt_trans hm_pos hml
      rw [expectedHappy_fin3_eq_one_add_third (by omega : 0 < l + 1) hm_pos hs_pos,
        expectedHappy_fin3_eq_one_add_third hl_pos hm_pos (by omega : 0 < s + 1),
        Nat.add_sub_cancel, Nat.add_sub_cancel]
      have h1 : expectedHappy ![l, m, s] ≤ expectedHappy ![l - 1, m, s + 1] := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hml) with heq | hlt
        · have hih := (ih (N - 1) (by omega)).2.1 m s (by omega) hsm_lt
          have hl_eq : l = m + 1 := heq.symm
          have hl1_eq : l - 1 = m := by omega
          rw [hl1_eq, hl_eq]
          exact hih
        · have hih := (ih (N - 1) (by omega)).2.2.2 (l - 1) m s (by omega) hsm (by omega)
          have hl_eq : l - 1 + 1 = l := Nat.sub_add_cancel hl_pos
          rwa [hl_eq] at hih
      have h2 : expectedHappy ![l + 1, m - 1, s] ≤ expectedHappy ![l, m - 1, s + 1] :=
        (ih (N - 1) (by omega)).2.2.2 l (m - 1) s (by omega) (by omega) (by omega)
      have h3 : expectedHappy ![l + 1, m, s - 1] ≤ expectedHappy ![l, m, s] := by
        have hih := (ih (N - 1) (by omega)).2.2.2 l m (s - 1) (by omega) (by omega) hml
        have hs_eq : s - 1 + 1 = s := Nat.sub_add_cancel hs_pos
        rwa [hs_eq] at hih
      linarith

private lemma threeTypes_simultaneous_induction (N : ℕ) : ThreeTypesIH N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    have hdtp := threeTypes_dtp_step ih
    have hditt := threeTypes_ditt_step ih
    have hdilt_mid := threeTypes_dilt_mid_step ih
    have hdilt_min := threeTypes_dilt_min_step ih hdilt_mid
    exact ⟨hdtp, hditt, hdilt_mid, hdilt_min⟩

/-- Lemma `DTP` (`\label{lemma:DTP}`): for `s ≤ m ≤ l` and `s + 2 ≤ m`,
`expectedHappy ![l, m, s] ≤ expectedHappy ![l - 1, m - 1, s + 2]`. -/
theorem expectedHappy_fin3_dtp {l m s : ℕ} (hsm : s ≤ m) (hml : m ≤ l) (hsm2 : s + 2 ≤ m) :
    expectedHappy ![l, m, s] ≤ expectedHappy ![l - 1, m - 1, s + 2] :=
  (threeTypes_simultaneous_induction (l + m + s)).1 l m s rfl hsm hml hsm2

/-- Lemma `DITT` (`\label{lemma:DITT}`): for `s < l`,
`expectedHappy ![l + 1, l, s] ≤ expectedHappy ![l, l, s + 1]`. -/
theorem expectedHappy_fin3_ditt {l s : ℕ} (hsl : s < l) :
    expectedHappy ![l + 1, l, s] ≤ expectedHappy ![l, l, s + 1] :=
  (threeTypes_simultaneous_induction (2 * l + s + 1)).2.1 l s rfl hsl

/-- First inequality of Lemma `DILT` (`\label{lemma:DILT}`): for `s ≤ m < l`,
`expectedHappy ![l + 1, m, s] ≤ expectedHappy ![l, m + 1, s]`. -/
theorem expectedHappy_fin3_dilt_mid {l m s : ℕ} (hsm : s ≤ m) (hml : m < l) :
    expectedHappy ![l + 1, m, s] ≤ expectedHappy ![l, m + 1, s] :=
  (threeTypes_simultaneous_induction (l + m + s + 1)).2.2.1 l m s rfl hsm hml

/-- Second inequality of Lemma `DILT` (`\label{lemma:DILT}`): for `s ≤ m < l`,
`expectedHappy ![l + 1, m, s] ≤ expectedHappy ![l, m, s + 1]`. -/
theorem expectedHappy_fin3_dilt_min {l m s : ℕ} (hsm : s ≤ m) (hml : m < l) :
    expectedHappy ![l + 1, m, s] ≤ expectedHappy ![l, m, s + 1] :=
  (threeTypes_simultaneous_induction (l + m + s + 1)).2.2.2 l m s rfl hsm hml

/-- Lemma `DILT` (`\label{lemma:DILT}`): for `s ≤ m < l`,
`expectedHappy ![l + 1, m, s] ≤ expectedHappy ![l, m + 1, s]` and
`expectedHappy ![l + 1, m, s] ≤ expectedHappy ![l, m, s + 1]`. -/
theorem expectedHappy_fin3_dilt {l m s : ℕ} (hsm : s ≤ m) (hml : m < l) :
    expectedHappy ![l + 1, m, s] ≤ expectedHappy ![l, m + 1, s] ∧
      expectedHappy ![l + 1, m, s] ≤ expectedHappy ![l, m, s + 1] :=
  ⟨expectedHappy_fin3_dilt_mid hsm hml, expectedHappy_fin3_dilt_min hsm hml⟩

/-! ### Main theorem for `K = 3` and non-monotonicity counterexample -/

/-- Conjecture 1 (`\label{thm:K-3}`, `\label{conjecture:main}`) holds for `K = 3` goodies and any
total stock `N`. -/
theorem assortmentConjecture_three (N : ℕ) : AssortmentConjecture 3 N := by
  rw [assortmentConjecture_def]
  have h3 : 0 < 3 := by omega
  obtain ⟨nStar, hnStar_opt, hnStar_min⟩ := exists_optimal_min_spread h3 N
  by_cases hbal : IsBalanced nStar
  · exact ⟨nStar, hnStar_opt, hbal⟩
  · exfalso
    obtain ⟨hsum, hmax⟩ := (isOptimalAssortment_iff_max_expectedHappy N nStar).mp hnStar_opt
    have hsp_gt : 1 < spread h3 nStar :=
      Nat.lt_of_not_le fun hle ↦ hbal ((spread_le_one_iff_isBalanced h3 nStar).mp hle)
    obtain ⟨l, m, s, hsm, hml, hlms, hsp, hhappy⟩ := expectedHappy_fin3_sorted nStar
    have hls : s + 1 < l := by omega
    by_cases hlm1 : m + 1 < l
    · let n' : Fin 3 → ℕ := ![l - 1, m, s + 1]
      have hle : expectedHappy nStar ≤ expectedHappy n' := by
        rw [hhappy]
        have hstep := expectedHappy_fin3_dilt_min hsm (by omega : m < l - 1)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ l)] at hstep
      have hn'_opt : IsOptimalAssortment N n' := by
        rw [isOptimalAssortment_iff_max_expectedHappy]
        refine ⟨?_, fun n hn ↦ (hmax n hn).trans hle⟩
        dsimp only [n']
        rw [sum_fin3]
        omega
      have hsp' : spread h3 n' < spread h3 nStar := by
        dsimp only [n']
        rw [spread_fin3]
        simp only [max_def, min_def]
        split_ifs <;> omega
      have hmin_le := hnStar_min n' hn'_opt
      omega
    · by_cases hms2 : s + 2 ≤ m
      · let n' : Fin 3 → ℕ := ![l - 1, m - 1, s + 2]
        have hle : expectedHappy nStar ≤ expectedHappy n' :=
          hhappy ▸ expectedHappy_fin3_dtp hsm hml hms2
        have hn'_opt : IsOptimalAssortment N n' := by
          rw [isOptimalAssortment_iff_max_expectedHappy]
          refine ⟨?_, fun n hn ↦ (hmax n hn).trans hle⟩
          dsimp only [n']
          rw [sum_fin3]
          omega
        have hsp' : spread h3 n' < spread h3 nStar := by
          dsimp only [n']
          rw [spread_fin3]
          simp only [max_def, min_def]
          split_ifs <;> omega
        have hmin_le := hnStar_min n' hn'_opt
        omega
      · obtain rfl : l = s + 2 := by omega
        obtain rfl : m = s + 1 := by omega
        let n' : Fin 3 → ℕ := ![s + 1, s + 1, s + 1]
        have hle : expectedHappy nStar ≤ expectedHappy n' :=
          hhappy ▸ expectedHappy_fin3_ditt (Nat.lt_succ_self s)
        have hn'_opt : IsOptimalAssortment N n' := by
          rw [isOptimalAssortment_iff_max_expectedHappy]
          refine ⟨?_, fun n hn ↦ (hmax n hn).trans hle⟩
          dsimp only [n']
          rw [sum_fin3]
          omega
        have hsp' : spread h3 n' < spread h3 nStar := by
          dsimp only [n']
          rw [spread_fin3]
          simp only [max_def, min_def]
          split_ifs <;> omega
        have hmin_le := hnStar_min n' hn'_opt
        omega

/-- Concrete witness from Section 2.1 (`k-2.tex` line 104) showing that transferring one unit from
a non-maximum larger stock to a non-minimum smaller stock need not preserve or increase
`expectedHappy`: `expectedHappy ![2, 2, 5] < expectedHappy ![1, 3, 5]`. -/
theorem expectedHappy_counterexample_non_minmax :
    expectedHappy ![2, 2, 5] < expectedHappy ![1, 3, 5] := by
  have h011 : expectedHappy ![0, 1, 1] = 1 := by
    rw [expectedHappy_fin3_zero_left_eq_one_add_half Nat.zero_lt_one Nat.zero_lt_one,
      Nat.sub_self, expectedHappy_fin3_zero_zero_left,
      expectedHappy_fin3_comm12, expectedHappy_fin3_zero_zero_left]
    norm_num
  have h012 : expectedHappy ![0, 1, 2] = 3 / 2 := by
    rw [expectedHappy_fin3_zero_left_eq_one_add_half Nat.zero_lt_one (by omega : 0 < 2)]
    simp only [Nat.sub_self, expectedHappy_fin3_zero_zero_left, h011]
    norm_num
  have h013 : expectedHappy ![0, 1, 3] = 7 / 4 := by
    rw [expectedHappy_fin3_zero_left_eq_one_add_half Nat.zero_lt_one (by omega : 0 < 3)]
    simp only [Nat.sub_self, expectedHappy_fin3_zero_zero_left, h012]
    norm_num
  have h014 : expectedHappy ![0, 1, 4] = 15 / 8 := by
    rw [expectedHappy_fin3_zero_left_eq_one_add_half Nat.zero_lt_one (by omega : 0 < 4)]
    simp only [Nat.sub_self, expectedHappy_fin3_zero_zero_left, h013]
    norm_num
  have h015 : expectedHappy ![0, 1, 5] = 31 / 16 := by
    rw [expectedHappy_fin3_zero_left_eq_one_add_half Nat.zero_lt_one (by omega : 0 < 5)]
    simp only [Nat.sub_self, expectedHappy_fin3_zero_zero_left, h014]
    norm_num
  have h022 : expectedHappy ![0, 2, 2] = 5 / 2 := by
    rw [expectedHappy_fin3_zero_left, expectedHappy_two_two]
  have h023 : expectedHappy ![0, 2, 3] = 25 / 8 := by
    rw [expectedHappy_fin3_zero_left_eq_one_add_half (by omega : 0 < 2) (by omega : 0 < 3)]
    simp only [h013, h022]
    norm_num
  have h024 : expectedHappy ![0, 2, 4] = 7 / 2 := by
    rw [expectedHappy_fin3_zero_left_eq_one_add_half (by omega : 0 < 2) (by omega : 0 < 4)]
    simp only [h014, h023]
    norm_num
  have h025 : expectedHappy ![0, 2, 5] = 119 / 32 := by
    rw [expectedHappy_fin3_zero_left_eq_one_add_half (by omega : 0 < 2) (by omega : 0 < 5)]
    simp only [h015, h024]
    norm_num
  have h032 : expectedHappy ![0, 3, 2] = 25 / 8 := by rw [expectedHappy_fin3_comm12, h023]
  have h033 : expectedHappy ![0, 3, 3] = 33 / 8 := by
    rw [expectedHappy_fin3_zero_left_eq_one_add_half (by omega : 0 < 3) (by omega : 0 < 3)]
    simp only [h023, h032]
    norm_num
  have h034 : expectedHappy ![0, 3, 4] = 77 / 16 := by
    rw [expectedHappy_fin3_zero_left_eq_one_add_half (by omega : 0 < 3) (by omega : 0 < 4)]
    simp only [h024, h033]
    norm_num
  have h035 : expectedHappy ![0, 3, 5] = 337 / 64 := by
    rw [expectedHappy_fin3_zero_left_eq_one_add_half (by omega : 0 < 3) (by omega : 0 < 5)]
    simp only [h025, h034]
    norm_num
  have h112 : expectedHappy ![1, 1, 2] = 8 / 3 := expectedHappy_fin3_one_one_two
  have h121 : expectedHappy ![1, 2, 1] = 8 / 3 := by rw [expectedHappy_fin3_comm12, h112]
  have h113 : expectedHappy ![1, 1, 3] = 55 / 18 := by
    rw [expectedHappy_fin3_succ_succ_succ 0 0 2]
    simp only [Nat.reduceAdd, h013, expectedHappy_fin3_comm01, h112]
    norm_num
  have h122 : expectedHappy ![1, 2, 2] = 65 / 18 := by
    rw [expectedHappy_fin3_succ_succ_succ 0 1 1]
    simp only [Nat.reduceAdd, h022, h112, h121]
    norm_num
  have h212 : expectedHappy ![2, 1, 2] = 65 / 18 := by rw [expectedHappy_fin3_comm01, h122]
  have h221 : expectedHappy ![2, 2, 1] = 65 / 18 := by rw [expectedHappy_fin3_comm02, h122]
  have h114 : expectedHappy ![1, 1, 4] = 353 / 108 := by
    rw [expectedHappy_fin3_succ_succ_succ 0 0 3]
    simp only [Nat.reduceAdd, h014, expectedHappy_fin3_comm01, h113]
    norm_num
  have h123 : expectedHappy ![1, 2, 3] = 307 / 72 := by
    rw [expectedHappy_fin3_succ_succ_succ 0 1 2]
    simp only [Nat.reduceAdd, h023, h113, h122]
    norm_num
  have h213 : expectedHappy ![2, 1, 3] = 307 / 72 := by rw [expectedHappy_fin3_comm01, h123]
  have h222 : expectedHappy ![2, 2, 2] = 83 / 18 := by
    rw [expectedHappy_fin3_succ_succ_succ 1 1 1]
    simp only [Nat.reduceAdd, h122, h212, h221]
    norm_num
  have h115 : expectedHappy ![1, 1, 5] = 2191 / 648 := by
    rw [expectedHappy_fin3_succ_succ_succ 0 0 4]
    simp only [Nat.reduceAdd, h015, expectedHappy_fin3_comm01, h114]
    norm_num
  have h124 : expectedHappy ![1, 2, 4] = 3031 / 648 := by
    rw [expectedHappy_fin3_succ_succ_succ 0 1 3]
    simp only [Nat.reduceAdd, h024, h114, h123]
    norm_num
  have h214 : expectedHappy ![2, 1, 4] = 3031 / 648 := by rw [expectedHappy_fin3_comm01, h124]
  have h133 : expectedHappy ![1, 3, 3] = 1127 / 216 := by
    rw [expectedHappy_fin3_succ_succ_succ 0 2 2]
    simp only [Nat.reduceAdd, h033, h123, expectedHappy_fin3_comm12 1 3 2]
    norm_num
  have h223 : expectedHappy ![2, 2, 3] = 581 / 108 := by
    rw [expectedHappy_fin3_succ_succ_succ 1 1 2]
    simp only [Nat.reduceAdd, h123, h213, h222]
    norm_num
  have h125 : expectedHappy ![1, 2, 5] = 38303 / 7776 := by
    rw [expectedHappy_fin3_succ_succ_succ 0 1 4]
    simp only [Nat.reduceAdd, h025, h115, h124]
    norm_num
  have h215 : expectedHappy ![2, 1, 5] = 38303 / 7776 := by rw [expectedHappy_fin3_comm01, h125]
  have h134 : expectedHappy ![1, 3, 4] = 22949 / 3888 := by
    rw [expectedHappy_fin3_succ_succ_succ 0 2 3]
    simp only [Nat.reduceAdd, h034, h124, h133]
    norm_num
  have h224 : expectedHappy ![2, 2, 4] = 2873 / 486 := by
    rw [expectedHappy_fin3_succ_succ_succ 1 1 3]
    simp only [Nat.reduceAdd, h124, h214, h223]
    norm_num
  have h135 : expectedHappy ![1, 3, 5] = 98983 / 15552 := by
    rw [expectedHappy_fin3_succ_succ_succ 0 2 4]
    simp only [Nat.reduceAdd, h035, h125, h134]
    norm_num
  have h225 : expectedHappy ![2, 2, 5] = 24317 / 3888 := by
    rw [expectedHappy_fin3_succ_succ_succ 1 1 4]
    simp only [Nat.reduceAdd, h125, h215, h224]
    norm_num
  rw [h225, h135]
  norm_num

end Papers.arxiv_2403_03330
