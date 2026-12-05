module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Nilsson, "The Pattern Complexity of
   the 2-Dimensional Paperfolding Sequence", arXiv:2409.03068v1 (arXiv:2409.03068),
   https://arxiv.org/abs/2409.03068. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03068.Extensions
public import Papers.arxiv_2409_03068.InitialValues
public import Papers.arxiv_2409_03068.WindowShifts

/-!
# Vertical Phase-Count Deductions and Recursion System C

This module formalizes the five level-2 `Q`-sum deductions for the vertical rectangular phase-count
sequences `termC` (`c_{i,j}(n)`) together with the complete 16-equation mod-4 vertical recursion
system `recursion_system_C` for the 2-dimensional paperfolding supertile limit `infT` in Lean under
standard Lean axioms:

1. Level-2 window cardinality bridges `|Q_{3,3}(T, (4n) × (4n))| = |Q_{1,3}(T, (4n) × (4n))|` and
   `|Q_{4,3}(T, (4n + 2) × (4n + 2))| = |Q_{3,3}(T, (4n + 2) × (4n + 2))|` for `n ≥ 1`.
2. Intermediate four-term `patternsQijT` sum identities for `c_{2,1}(4n)`, `c_{2,2}(4n + 1)`,
   `c_{2,1}(4n + 2)`, `c_{2,1}(4n + 3)`, and `c_{2,2}(4n + 3)`.
3. All sixteen mod-4 vertical phase-count recursion equations `termC_one_one_four_mul` through
   `termC_two_two_four_mul_add_three` and their bundled conjunction `recursion_system_C`.

## Main declarations

* `Papers.«arxiv-2409.03068».termC_two_one_four_mul_eq_qsum`,
  `Papers.«arxiv-2409.03068».termC_two_two_four_mul_add_one_eq_qsum`,
  `Papers.«arxiv-2409.03068».termC_two_one_four_mul_add_two_eq_qsum`,
  `Papers.«arxiv-2409.03068».termC_two_one_four_mul_add_three_eq_qsum`,
  `Papers.«arxiv-2409.03068».termC_two_two_four_mul_add_three_eq_qsum`
* `Papers.«arxiv-2409.03068».termC_one_one_four_mul` through
  `Papers.«arxiv-2409.03068».termC_two_two_four_mul_add_three`
* `Papers.«arxiv-2409.03068».recursion_system_C`

## Source correspondence

* Section 5 (`\label{sec:recursions}`): equations `\label{eq:recc210}`, `\label{eq:recc221}`,
  `\label{eq:recc212}`, `\label{eq:recc213}`, `\label{eq:recc223}`, and `\label{eq:recsysC}`
  (`arXiv:2409.03068v1`).
-/

public section

namespace Papers.arxiv_2409_03068

/-! ### 1. Auxiliary Level-2 Window Cardinality Bridges -/

private theorem card_patternsQijT_three_three_four_mul_eq {n : ℕ} (hn : 1 ≤ n) :
    (patternsQijT 3 3 (4 * n) (4 * n)).card = (patternsQijT 1 3 (4 * n) (4 * n)).card := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · have h33 : (patternsQijT 3 3 (2 * 2) (2 * 2)).card = termA 2 2 2 := by
      rw [card_patternsQijT_three_three_two_mul (by decide) (by decide), termA_def]
    have h13 : (patternsQijT 1 3 (2 * 2) (2 * 2)).card = termA 1 2 2 := by
      rw [card_patternsQijT_one_three_two_mul (by decide) (by decide), termA_def]
    change (patternsQijT 3 3 (2 * 2) (2 * 2)).card = (patternsQijT 1 3 (2 * 2) (2 * 2)).card
    rw [h33, h13, termA_two_two_two, termA_one_two_two]
  · let k := n - 1
    have hk : 1 ≤ k := by omega
    rw [show 4 * n = 4 * k + 4 by omega,
      ← card_patternsQijT_col_succ_of_mod_eq_two (by omega) (by omega) (by omega),
      ← card_patternsQijT_col_succ_of_mod_eq_three (by omega) (by omega) (by omega),
      ← card_patternsQijT_two_col_succ (by omega) (by omega),
      ← card_patternsQijT_row_succ_of_mod_eq_two (by omega) (by omega) (by omega),
      ← card_patternsQijT_two_row_succ (by omega) (by omega),
      ← card_patternsQijT_one_row_succ (by omega) (by omega),
      ← card_patternsQijT_four_four_eq_one_two hk,
      ← card_patternsQijT_three_col_succ (by omega) (by omega),
      ← card_patternsQijT_col_succ_of_mod_eq_one (by omega) (by omega) (by omega),
      ← card_patternsQijT_three_row_succ (by omega) (by omega),
      ← card_patternsQijT_two_row_succ (by omega) (by omega),
      ← card_patternsQijT_one_row_succ (by omega) (by omega)]

private def lookupRow4 : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (k, v) :: rest, key => if k == key then v else lookupRow4 rest key

private def pack2Row4 (a b : LetterA) : ℕ := a.toFin16.1 + 16 * b.toFin16.1

private def pack4Row4 (a b c d : LetterA) : ℕ := pack2Row4 a b + 256 * pack2Row4 c d

private theorem pack2Row4_inj {a₁ b₁ a₂ b₂ : LetterA} (h : pack2Row4 a₁ b₁ = pack2Row4 a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha₁ := a₁.toFin16.2; have ha₂ := a₂.toFin16.2
  have hb₁ := b₁.toFin16.2; have hb₂ := b₂.toFin16.2
  dsimp only [pack2Row4] at h
  have ha : a₁.toFin16.1 = a₂.toFin16.1 := by omega
  have hb : b₁.toFin16.1 = b₂.toFin16.1 := by omega
  exact ⟨LetterA.equivFin16.injective (Fin.ext ha), LetterA.equivFin16.injective (Fin.ext hb)⟩

private def row4Pairs : List (Fin 8 × Fin 8) := [(1, 2), (2, 3), (3, 4), (5, 6), (6, 7)]

private def row4Tbl : List (ℕ × ℕ) :=
  [(27235, 133), (9894, 216), (58106, 13), (60131, 5), (11950, 208), (31587, 133),
   (14246, 216), (62458, 13), (64483, 5), (16302, 208), (25466, 13), (29306, 13),
   (31602, 133), (14263, 216), (25451, 13), (60146, 5), (11967, 208), (27250, 133),
   (9911, 216), (29291, 13), (64498, 5), (16319, 208), (25210, 141), (29562, 141),
   (58362, 141), (62202, 141), (58347, 141), (62187, 141)]

private theorem checkRow4Tbl_eq :
    (codesT5.all fun k ↦
      let g := mu2Subst (decodeA2x2 k)
      row4Pairs.all fun ⟨c₀, c₁⟩ ↦
        lookupRow4 row4Tbl (pack4Row4 (g 1 c₀) (g 1 c₁) (g 3 c₀) (g 3 c₁)) ==
          pack2Row4 (g 4 c₀) (g 4 c₁)) = true := by decide

private theorem mu2Subst_row_four_eq_of_two_two {y₁ y₂ : Pattern LetterA 2 2}
    (hy₁ : y₁ ∈ patternsInfT 2 2) (hy₂ : y₂ ∈ patternsInfT 2 2)
    {c₀ c₁ : Fin 8} (hpair : (c₀, c₁) ∈ row4Pairs)
    (h10 : mu2Subst y₁ 1 c₀ = mu2Subst y₂ 1 c₀) (h11 : mu2Subst y₁ 1 c₁ = mu2Subst y₂ 1 c₁)
    (h30 : mu2Subst y₁ 3 c₀ = mu2Subst y₂ 3 c₀) (h31 : mu2Subst y₁ 3 c₁ = mu2Subst y₂ 3 c₁) :
    mu2Subst y₁ 4 c₀ = mu2Subst y₂ 4 c₀ ∧ mu2Subst y₁ 4 c₁ = mu2Subst y₂ 4 c₁ := by
  have hev₁ := List.all_eq_true.mp
    (List.all_eq_true.mp checkRow4Tbl_eq _ (mem_patternsInfT_two_two_iff_encode_mem_codesT5.mp hy₁))
    _ hpair
  have hev₂ := List.all_eq_true.mp
    (List.all_eq_true.mp checkRow4Tbl_eq _ (mem_patternsInfT_two_two_iff_encode_mem_codesT5.mp hy₂))
    _ hpair
  simp only [decodeA2x2_encodeA2x2, beq_iff_eq] at hev₁ hev₂
  exact pack2Row4_inj (by rw [← hev₁, ← hev₂, h10, h11, h30, h31])

private theorem mu2Subst_subpattern_two_apply_local {R C : ℕ} (X : Pattern LetterA R C)
    (p q : ℕ) (hp : p + 2 ≤ R) (hq : q + 2 ≤ C) (r c : Fin 8) :
    mu2Subst (X.subpattern p q 2 2 hp hq) r c =
      mu2Subst X ⟨4 * p + r.1, by omega⟩ ⟨4 * q + c.1, by omega⟩ := by
  simp only [mu2Subst_apply, Pattern.subpattern_apply]
  rw [show (⟨(4 * p + r.1) / 4, by omega⟩ : Fin R) = ⟨p + r.1 / 4, by omega⟩ from
      Fin.ext (by dsimp only; omega),
    show (⟨(4 * q + c.1) / 4, by omega⟩ : Fin C) = ⟨q + c.1 / 4, by omega⟩ from
      Fin.ext (by dsimp only; omega),
    show (⟨(4 * p + r.1) % 4, by omega⟩ : Fin 4) = ⟨r.1 % 4, by omega⟩ from
      Fin.ext (by dsimp only; omega),
    show (⟨(4 * q + c.1) % 4, by omega⟩ : Fin 4) = ⟨c.1 % 4, by omega⟩ from
      Fin.ext (by dsimp only; omega)]

private theorem exists_row4_col {n col : ℕ} (hn : 1 ≤ n) (hcol : 2 ≤ col ∧ col ≤ 4 * n + 3) :
    ∃ (q : ℕ) (_ : q + 2 ≤ n + 2) (c₀ c₁ : Fin 8), (c₀, c₁) ∈ row4Pairs ∧
      (2 ≤ 4 * q + c₀.1 ∧ 4 * q + c₀.1 ≤ 4 * n + 3) ∧
      (2 ≤ 4 * q + c₁.1 ∧ 4 * q + c₁.1 ≤ 4 * n + 3) ∧
      (col = 4 * q + c₀.1 ∨ col = 4 * q + c₁.1) := by
  by_cases hle : col ≤ 4 * n
  · have hq : (col - 1) / 4 + 2 ≤ n + 2 := by omega
    rcases (by omega : col - 4 * ((col - 1) / 4) = 1 ∨ col - 4 * ((col - 1) / 4) = 2 ∨
        col - 4 * ((col - 1) / 4) = 3 ∨ col - 4 * ((col - 1) / 4) = 4) with h | h | h | h
    · exact ⟨_, hq, 1, 2, by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        Or.inl (by dsimp; omega)⟩
    · exact ⟨_, hq, 2, 3, by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        Or.inl (by dsimp; omega)⟩
    · exact ⟨_, hq, 3, 4, by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        Or.inl (by dsimp; omega)⟩
    · exact ⟨_, hq, 3, 4, by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        Or.inr (by dsimp; omega)⟩
  · have hq : (n - 1) + 2 ≤ n + 2 := by omega
    rcases (by omega : col = 4 * n + 1 ∨ col = 4 * n + 2 ∨ col = 4 * n + 3) with rfl | rfl | rfl
    · exact ⟨n - 1, hq, 5, 6, by decide, ⟨by dsimp; omega, by dsimp; omega⟩,
        ⟨by dsimp; omega, by dsimp; omega⟩, Or.inl (by dsimp; omega)⟩
    · exact ⟨n - 1, hq, 6, 7, by decide, ⟨by dsimp; omega, by dsimp; omega⟩,
        ⟨by dsimp; omega, by dsimp; omega⟩, Or.inl (by dsimp; omega)⟩
    · exact ⟨n - 1, hq, 6, 7, by decide, ⟨by dsimp; omega, by dsimp; omega⟩,
        ⟨by dsimp; omega, by dsimp; omega⟩, Or.inr (by dsimp; omega)⟩

private theorem card_patternsQijT_four_three_eq_three_three {n : ℕ} (hn : 1 ≤ n) :
    (patternsQijT 4 3 (4 * n + 2) (4 * n + 2)).card =
      (patternsQijT 3 3 (4 * n + 2) (4 * n + 2)).card := by
  rw [card_patternsQijT_three_row_succ (by omega) (by omega)]
  let drop : Pattern LetterA (4 * n + 2) (4 * n + 2) → Pattern LetterA (4 * n + 1) (4 * n + 2) :=
    fun p ↦ p.subpattern 0 0 (4 * n + 1) (4 * n + 2) (by omega) (by omega)
  have hQ₁ := patternsQijT_eq_image_of_le (i := 4) (j := 3) (m := 4 * n + 2) (n := 4 * n + 2)
    (m' := n + 2) (n' := n + 2) (by omega) (by omega) (by omega) (by omega)
  have hQ₂ := patternsQijT_eq_image_of_le (i := 4) (j := 3) (m := 4 * n + 1) (n := 4 * n + 2)
    (m' := n + 2) (n' := n + 2) (by omega) (by omega) (by omega) (by omega)
  have himg :
      (patternsQijT 4 3 (4 * n + 2) (4 * n + 2)).image drop =
        patternsQijT 4 3 (4 * n + 1) (4 * n + 2) := by
    rw [hQ₁, hQ₂, Finset.image_image]
    refine Finset.image_congr fun x _ ↦ ?_
    dsimp only [Function.comp_apply, drop]
    rw [Pattern.subpattern_subpattern]
  rw [← himg]; symm
  refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hp_eq ↦ ?_
  rw [Finset.mem_coe, hQ₁, Finset.mem_image] at hp₁ hp₂
  obtain ⟨x₁, hx₁, rfl⟩ := hp₁
  obtain ⟨x₂, hx₂, rfl⟩ := hp₂
  have hcell : ∀ {r col : ℕ} (hr : 3 ≤ r ∧ r ≤ 4 * n + 3) (hc : 2 ≤ col ∧ col ≤ 4 * n + 3),
      mu2Subst x₁ ⟨r, by omega⟩ ⟨col, by omega⟩ = mu2Subst x₂ ⟨r, by omega⟩ ⟨col, by omega⟩ := by
    intro r col hr hc
    have h := congr_fun₂ (congr_arg Pattern.entry hp_eq) ⟨r - 3, by omega⟩ ⟨col - 2, by omega⟩
    dsimp only [drop] at h
    simp only [Pattern.subpattern_apply, Nat.zero_add] at h
    rwa [show (⟨r, by omega⟩ : Fin (4 * (n + 2))) = ⟨(4 - 1) % 4 + (r - 3), by omega⟩ from
        Fin.ext (by dsimp only; omega),
      show (⟨col, by omega⟩ : Fin (4 * (n + 2))) = ⟨(3 - 1) % 4 + (col - 2), by omega⟩ from
        Fin.ext (by dsimp only; omega)]
  ext r c; simp only [Pattern.subpattern_apply]
  have hc_bnd : 2 ≤ (3 - 1) % 4 + c.1 ∧ (3 - 1) % 4 + c.1 ≤ 4 * n + 3 := by
    have := c.2; omega
  rcases Nat.lt_or_eq_of_le (by have := r.2; omega : r.1 ≤ 4 * n + 1) with hr_lt | hr_eq
  · exact hcell ⟨by omega, by omega⟩ hc_bnd
  · obtain ⟨q, hq, c₀, c₁, hpair, hc₀, hc₁, hcases⟩ := exists_row4_col hn hc_bnd
    have hy₁ := subpattern_mem_patternsInfT (m := 2) (n := 2) hx₁ n q (by omega) hq
    have hy₂ := subpattern_mem_patternsInfT (m := 2) (n := 2) hx₂ n q (by omega) hq
    have hbt := mu2Subst_row_four_eq_of_two_two hy₁ hy₂ hpair
      (by rw [mu2Subst_subpattern_two_apply_local, mu2Subst_subpattern_two_apply_local]
          exact hcell ⟨by omega, by omega⟩ hc₀)
      (by rw [mu2Subst_subpattern_two_apply_local, mu2Subst_subpattern_two_apply_local]
          exact hcell ⟨by omega, by omega⟩ hc₁)
      (by rw [mu2Subst_subpattern_two_apply_local, mu2Subst_subpattern_two_apply_local]
          exact hcell ⟨by omega, by omega⟩ hc₀)
      (by rw [mu2Subst_subpattern_two_apply_local, mu2Subst_subpattern_two_apply_local]
          exact hcell ⟨by omega, by omega⟩ hc₁)
    rw [mu2Subst_subpattern_two_apply_local, mu2Subst_subpattern_two_apply_local,
      mu2Subst_subpattern_two_apply_local, mu2Subst_subpattern_two_apply_local] at hbt
    rcases hcases with hcol_eq | hcol_eq
    · rw [show (⟨(4 - 1) % 4 + r.1, by have := r.2; omega⟩ : Fin (4 * (n + 2))) =
          ⟨4 * n + (4 : Fin 8).1, by omega⟩ from Fin.ext (by dsimp only; omega),
        show (⟨(3 - 1) % 4 + c.1, by have := c.2; omega⟩ : Fin (4 * (n + 2))) =
          ⟨4 * q + c₀.1, by omega⟩ from Fin.ext hcol_eq]
      exact hbt.1
    · rw [show (⟨(4 - 1) % 4 + r.1, by have := r.2; omega⟩ : Fin (4 * (n + 2))) =
          ⟨4 * n + (4 : Fin 8).1, by omega⟩ from Fin.ext (by dsimp only; omega),
        show (⟨(3 - 1) % 4 + c.1, by have := c.2; omega⟩ : Fin (4 * (n + 2))) =
          ⟨4 * q + c₁.1, by omega⟩ from Fin.ext hcol_eq]
      exact hbt.2

/-! ### 2. Five Level-2 `Q`-Sum Deductions for `termC` -/

private theorem add4_congr {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) :
    a₁ + b₁ + c₁ + d₁ = a₂ + b₂ + c₂ + d₂ := by
  rw [ha, hb, hc, hd]

private theorem card_patternsQijT_three_three_add_four_eq (n : ℕ) :
    (patternsQijT 3 3 (4 * n + 4) (4 * n + 4)).card =
      (patternsQijT 1 3 (4 * n + 4) (4 * n + 4)).card := by
  rw [show 4 * n + 4 = 4 * (n + 1) by omega]
  exact card_patternsQijT_three_three_four_mul_eq (by omega)

/-- Level-2 four-term `patternsQijT` sum identity for `c_{2,1}(4n)` (`n ≥ 1`). -/
theorem termC_two_one_four_mul_eq_qsum {n : ℕ} (hn : 1 ≤ n) :
    termC 2 1 (4 * n) =
      (patternsQijT 3 1 (4 * n) (4 * n)).card +
        (patternsQijT 1 3 (4 * n) (4 * n)).card +
        (patternsQijT 3 1 (4 * n + 2) (4 * n)).card +
        (patternsQijT 3 3 (4 * n + 2) (4 * n + 2)).card := by
  rw [termC_eq_sum_patternsQijT (by decide) (by decide) (by omega)]
  refine add4_congr
    (card_patternsQijT_two_row_succ (by omega) (by omega)) ?_
    (card_patternsQijT_three_row_succ (by omega) (by omega)).symm ?_
  · rw [card_patternsQijT_two_row_succ (by omega) (by omega),
      card_patternsQijT_three_three_four_mul_eq hn]
  · rw [← card_patternsQijT_three_row_succ (by omega) (by omega),
      ← card_patternsQijT_col_succ_of_mod_eq_two (by omega) (by omega) (by omega),
      ← card_patternsQijT_col_succ_of_mod_eq_three (by omega) (by omega) (by omega)]

/-- Level-2 four-term `patternsQijT` sum identity for `c_{2,2}(4n + 1)` (`n ≥ 1`). -/
theorem termC_two_two_four_mul_add_one_eq_qsum {n : ℕ} (hn : 1 ≤ n) :
    termC 2 2 (4 * n + 1) =
      (patternsQijT 1 3 (4 * n) (4 * n)).card +
        (patternsQijT 1 3 (4 * n) (4 * n)).card +
        (patternsQijT 3 3 (4 * n + 2) (4 * n + 2)).card +
        (patternsQijT 3 3 (4 * n + 2) (4 * n + 2)).card := by
  rw [termC_eq_sum_patternsQijT (by decide) (by decide) (by omega)]
  refine add4_congr ?_ ?_ ?_ ?_
  · rw [card_patternsQijT_two_col_succ (by omega) (by omega),
      card_patternsQijT_row_succ_of_mod_eq_two (by omega) (by omega) (by omega),
      card_patternsQijT_two_row_succ (by omega) (by omega),
      card_patternsQijT_three_three_four_mul_eq hn]
  · rw [← card_patternsQijT_three_col_succ (by omega) (by omega),
      card_patternsQijT_col_succ_of_mod_eq_three (by omega) (by omega) (by omega),
      card_patternsQijT_col_succ_of_mod_eq_two (by omega) (by omega) (by omega),
      card_patternsQijT_row_succ_of_mod_eq_two (by omega) (by omega) (by omega),
      card_patternsQijT_two_row_succ (by omega) (by omega),
      card_patternsQijT_three_three_four_mul_eq hn]
  · rw [card_patternsQijT_two_col_succ (by omega) (by omega),
      ← card_patternsQijT_col_succ_of_mod_eq_two (by omega) (by omega) (by omega),
      ← card_patternsQijT_col_succ_of_mod_eq_three (by omega) (by omega) (by omega),
      card_patternsQijT_four_three_eq_three_three hn]
  · rw [← card_patternsQijT_three_col_succ (by omega) (by omega),
      card_patternsQijT_four_three_eq_three_three hn]

/-- Level-2 four-term `patternsQijT` sum identity for `c_{2,1}(4n + 2)` (`n ≥ 1`). -/
theorem termC_two_one_four_mul_add_two_eq_qsum {n : ℕ} (hn : 1 ≤ n) :
    termC 2 1 (4 * n + 2) =
      (patternsQijT 1 1 (4 * n + 4) (4 * n + 4)).card +
        (patternsQijT 3 3 (4 * n + 2) (4 * n + 2)).card +
        (patternsQijT 3 1 (4 * n + 4) (4 * n + 4)).card +
        (patternsQijT 3 3 (4 * n + 2) (4 * n + 2)).card := by
  rw [termC_eq_sum_patternsQijT (by decide) (by decide) (by omega)]
  refine add4_congr ?_ (card_patternsQijT_two_row_succ (by omega) (by omega)) ?_ ?_
  · rw [← card_patternsQijT_one_row_succ (by omega) (by omega),
      ← card_patternsQijT_col_succ_of_mod_eq_two (by omega) (by omega) (by omega),
      ← card_patternsQijT_col_succ_of_mod_eq_three (by omega) (by omega) (by omega)]
  · rw [← card_patternsQijT_three_row_succ (by omega) (by omega),
      ← card_patternsQijT_col_succ_of_mod_eq_two (by omega) (by omega) (by omega),
      ← card_patternsQijT_col_succ_of_mod_eq_three (by omega) (by omega) (by omega)]
  · rw [card_patternsQijT_row_succ_of_mod_eq_one (by omega) (by omega) (by omega),
      card_patternsQijT_four_three_eq_three_three hn]

/-- Level-2 four-term `patternsQijT` sum identity for `c_{2,1}(4n + 3)` (`n ≥ 1`). -/
theorem termC_two_one_four_mul_add_three_eq_qsum {n : ℕ} (hn : 1 ≤ n) :
    termC 2 1 (4 * n + 3) =
      (patternsQijT 3 1 (4 * n + 4) (4 * n + 4)).card +
        (patternsQijT 1 3 (4 * n + 4) (4 * n + 4)).card +
        (patternsQijT 3 1 (4 * n + 4) (4 * n + 4)).card +
        (patternsQijT 1 3 (4 * n + 4) (4 * n + 4)).card := by
  rw [termC_eq_sum_patternsQijT (by decide) (by decide) (by omega)]
  refine add4_congr ?_ ?_ ?_ ?_
  · rw [card_patternsQijT_two_row_succ (by omega) (by omega),
      ← card_patternsQijT_row_succ_of_mod_eq_one (by omega) (by omega) (by omega),
      ← card_patternsQijT_col_succ_of_mod_eq_three (by omega) (by omega) (by omega)]
  · rw [card_patternsQijT_two_row_succ (by omega) (by omega),
      ← card_patternsQijT_row_succ_of_mod_eq_one (by omega) (by omega) (by omega),
      ← card_patternsQijT_col_succ_of_mod_eq_one (by omega) (by omega) (by omega),
      card_patternsQijT_three_three_add_four_eq n]
  · rw [card_patternsQijT_row_succ_of_mod_eq_two (by omega) (by omega) (by omega),
      ← card_patternsQijT_three_row_succ (by omega) (by omega),
      ← card_patternsQijT_col_succ_of_mod_eq_three (by omega) (by omega) (by omega)]
  · rw [card_patternsQijT_row_succ_of_mod_eq_two (by omega) (by omega) (by omega),
      ← card_patternsQijT_three_row_succ (by omega) (by omega),
      ← card_patternsQijT_col_succ_of_mod_eq_one (by omega) (by omega) (by omega),
      card_patternsQijT_three_three_add_four_eq n]

/-- Level-2 four-term `patternsQijT` sum identity for `c_{2,2}(4n + 3)` (`n ≥ 1`). -/
theorem termC_two_two_four_mul_add_three_eq_qsum {n : ℕ} (hn : 1 ≤ n) :
    termC 2 2 (4 * n + 3) =
      (patternsQijT 3 3 (4 * n + 2) (4 * n + 2)).card +
        (patternsQijT 1 3 (4 * n + 4) (4 * n + 4)).card +
        (patternsQijT 3 3 (4 * n + 2) (4 * n + 2)).card +
        (patternsQijT 1 3 (4 * n + 4) (4 * n + 4)).card := by
  rw [termC_eq_sum_patternsQijT (by decide) (by decide) (by omega)]
  refine add4_congr ?_ ?_ ?_ ?_
  · rw [card_patternsQijT_two_col_succ (by omega) (by omega),
      card_patternsQijT_two_row_succ (by omega) (by omega),
      card_patternsQijT_three_row_succ (by omega) (by omega),
      card_patternsQijT_four_three_eq_three_three hn]
  · rw [← card_patternsQijT_three_col_succ (by omega) (by omega),
      card_patternsQijT_two_row_succ (by omega) (by omega),
      ← card_patternsQijT_row_succ_of_mod_eq_one (by omega) (by omega) (by omega),
      card_patternsQijT_three_three_add_four_eq n]
  · rw [card_patternsQijT_two_col_succ (by omega) (by omega),
      card_patternsQijT_row_succ_of_mod_eq_two (by omega) (by omega) (by omega),
      card_patternsQijT_row_succ_of_mod_eq_one (by omega) (by omega) (by omega),
      card_patternsQijT_four_three_eq_three_three hn]
  · rw [← card_patternsQijT_three_col_succ (by omega) (by omega),
      card_patternsQijT_row_succ_of_mod_eq_two (by omega) (by omega) (by omega),
      ← card_patternsQijT_three_row_succ (by omega) (by omega),
      card_patternsQijT_three_three_add_four_eq n]

/-! ### 3. Sixteen Mod-4 Vertical Recursion Equations and System C -/

/-- Vertical phase-count identity `c_{1,1}(4n) = a_{2,1}(4n)` for `n ≥ 1`. -/
theorem termC_one_one_four_mul {n : ℕ} (hn : 1 ≤ n) :
    termC 1 1 (4 * n) = termA 2 1 (4 * n) :=
  (abc_equalities_four_mul hn).2.1.symm

/-- Vertical phase-count identity `c_{1,2}(4n) = a_{2,2}(4n)` for `n ≥ 1`. -/
theorem termC_one_two_four_mul {n : ℕ} (hn : 1 ≤ n) :
    termC 1 2 (4 * n) = termA 2 2 (4 * n) := by
  have h := (abc_equalities_four_mul hn).2.2.1
  exact h.2.1.symm.trans h.1.symm

/-- Vertical phase-count recursion
`c_{2,1}(4n) = a_{2,1}(2n) + a_{1,2}(2n) + c_{2,1}(2n) + a_{2,2}(2n + 1)` for `n ≥ 1`. -/
theorem termC_two_one_four_mul {n : ℕ} (hn : 1 ≤ n) :
    termC 2 1 (4 * n) =
      termA 2 1 (2 * n) + termA 1 2 (2 * n) + termC 2 1 (2 * n) + termA 2 2 (2 * n + 1) := by
  rw [termC_two_one_four_mul_eq_qsum hn,
    show 4 * n + 2 = 2 * (2 * n + 1) by omega, show 4 * n = 2 * (2 * n) by omega,
    card_patternsQijT_three_one_two_mul (by omega) (by omega),
    card_patternsQijT_one_three_two_mul (by omega) (by omega),
    card_patternsQijT_three_one_two_mul (by omega) (by omega),
    card_patternsQijT_three_three_two_mul (by omega) (by omega),
    ← termA_def, ← termA_def, ← termC_def, ← termA_def]

/-- Vertical phase-count identity `c_{2,2}(4n) = a_{2,2}(4n + 1)` for `n ≥ 1`. -/
theorem termC_two_two_four_mul {n : ℕ} (hn : 1 ≤ n) :
    termC 2 2 (4 * n) = termA 2 2 (4 * n + 1) := by
  have h := (abc_equalities_four_mul hn).2.2.2.2.2.1
  exact h.2.symm.trans h.1.symm

/-- Vertical phase-count identity `c_{1,1}(4n + 1) = a_{2,1}(4n + 1)` for `n ≥ 1`. -/
theorem termC_one_one_four_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    termC 1 1 (4 * n + 1) = termA 2 1 (4 * n + 1) := by
  have h := (abc_equalities_four_mul hn).2.2.2.2.1
  exact h.2.1.symm.trans h.1.symm

/-- Vertical phase-count identity `c_{1,2}(4n + 1) = a_{2,2}(4n + 1)` for `n ≥ 1`. -/
theorem termC_one_two_four_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    termC 1 2 (4 * n + 1) = termA 2 2 (4 * n + 1) :=
  (abc_equalities_four_mul hn).2.2.2.2.2.1.1.symm

/-- Vertical phase-count identity `c_{2,1}(4n + 1) = a_{2,1}(4n + 2)` for `n ≥ 1`. -/
theorem termC_two_one_four_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    termC 2 1 (4 * n + 1) = termA 2 1 (4 * n + 2) := by
  have h := (abc_equalities_four_mul hn).2.2.2.2.2.2.2.1
  exact h.2.symm.trans h.1.symm

/-- Vertical phase-count recursion
`c_{2,2}(4n + 1) = a_{1,2}(2n) + a_{1,2}(2n) + a_{2,2}(2n + 1) + a_{2,2}(2n + 1)` for `n ≥ 1`. -/
theorem termC_two_two_four_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    termC 2 2 (4 * n + 1) =
      termA 1 2 (2 * n) + termA 1 2 (2 * n) + termA 2 2 (2 * n + 1) + termA 2 2 (2 * n + 1) := by
  rw [termC_two_two_four_mul_add_one_eq_qsum hn,
    show 4 * n + 2 = 2 * (2 * n + 1) by omega, show 4 * n = 2 * (2 * n) by omega,
    card_patternsQijT_one_three_two_mul (by omega) (by omega),
    card_patternsQijT_three_three_two_mul (by omega) (by omega),
    ← termA_def, ← termA_def]

/-- Vertical phase-count identity `c_{1,1}(4n + 2) = a_{2,1}(4n + 2)` for `n ≥ 1`. -/
theorem termC_one_one_four_mul_add_two {n : ℕ} (hn : 1 ≤ n) :
    termC 1 1 (4 * n + 2) = termA 2 1 (4 * n + 2) :=
  (abc_equalities_four_mul hn).2.2.2.2.2.2.2.1.1.symm

/-- Vertical phase-count identity `c_{1,2}(4n + 2) = a_{2,2}(4n + 2)` for `n ≥ 1`. -/
theorem termC_one_two_four_mul_add_two {n : ℕ} (hn : 1 ≤ n) :
    termC 1 2 (4 * n + 2) = termA 2 2 (4 * n + 2) := by
  have h := (abc_equalities_four_mul hn).2.2.2.2.2.2.2.2.1
  exact h.2.1.symm.trans h.1.symm

/-- Vertical phase-count recursion
`c_{2,1}(4n + 2) = a_{1,1}(2n + 2) + a_{2,2}(2n + 1) + a_{2,1}(2n + 2) + a_{2,2}(2n + 1)` for
`n ≥ 1`. -/
theorem termC_two_one_four_mul_add_two {n : ℕ} (hn : 1 ≤ n) :
    termC 2 1 (4 * n + 2) =
      termA 1 1 (2 * n + 2) + termA 2 2 (2 * n + 1) +
        termA 2 1 (2 * n + 2) + termA 2 2 (2 * n + 1) := by
  rw [termC_two_one_four_mul_add_two_eq_qsum hn,
    show 4 * n + 4 = 2 * (2 * n + 2) by omega, show 4 * n + 2 = 2 * (2 * n + 1) by omega,
    card_patternsQijT_one_one_two_mul (by omega) (by omega),
    card_patternsQijT_three_three_two_mul (by omega) (by omega),
    card_patternsQijT_three_one_two_mul (by omega) (by omega),
    ← termA_def, ← termA_def, ← termA_def]

/-- Vertical phase-count identity `c_{2,2}(4n + 2) = a_{2,2}(4n + 3)` for `n ≥ 1`. -/
theorem termC_two_two_four_mul_add_two {n : ℕ} (hn : 1 ≤ n) :
    termC 2 2 (4 * n + 2) = termA 2 2 (4 * n + 3) := by
  have h := (abc_equalities_four_mul hn).2.2.2.2.2.2.2.2.2.2.2
  exact h.2.symm.trans h.1.symm

/-- Vertical phase-count identity `c_{1,1}(4n + 3) = a_{2,1}(4n + 3)` for `n ≥ 1`. -/
theorem termC_one_one_four_mul_add_three {n : ℕ} (hn : 1 ≤ n) :
    termC 1 1 (4 * n + 3) = termA 2 1 (4 * n + 3) :=
  (abc_equalities_four_mul hn).2.2.2.2.2.2.2.2.2.2.1.1.symm

/-- Vertical phase-count identity `c_{1,2}(4n + 3) = a_{2,2}(4n + 3)` for `n ≥ 1`. -/
theorem termC_one_two_four_mul_add_three {n : ℕ} (hn : 1 ≤ n) :
    termC 1 2 (4 * n + 3) = termA 2 2 (4 * n + 3) :=
  (abc_equalities_four_mul hn).2.2.2.2.2.2.2.2.2.2.2.1.symm

/-- Vertical phase-count recursion
`c_{2,1}(4n + 3) = a_{2,1}(2n + 2) + a_{1,2}(2n + 2) + a_{2,1}(2n + 2) + a_{1,2}(2n + 2)` for
`n ≥ 1`. -/
theorem termC_two_one_four_mul_add_three {n : ℕ} (hn : 1 ≤ n) :
    termC 2 1 (4 * n + 3) =
      termA 2 1 (2 * n + 2) + termA 1 2 (2 * n + 2) +
        termA 2 1 (2 * n + 2) + termA 1 2 (2 * n + 2) := by
  rw [termC_two_one_four_mul_add_three_eq_qsum hn,
    show 4 * n + 4 = 2 * (2 * n + 2) by omega,
    card_patternsQijT_three_one_two_mul (by omega) (by omega),
    card_patternsQijT_one_three_two_mul (by omega) (by omega),
    ← termA_def, ← termA_def]

/-- Vertical phase-count recursion
`c_{2,2}(4n + 3) = a_{2,2}(2n + 1) + a_{1,2}(2n + 2) + a_{2,2}(2n + 1) + a_{1,2}(2n + 2)` for
`n ≥ 1`. -/
theorem termC_two_two_four_mul_add_three {n : ℕ} (hn : 1 ≤ n) :
    termC 2 2 (4 * n + 3) =
      termA 2 2 (2 * n + 1) + termA 1 2 (2 * n + 2) +
        termA 2 2 (2 * n + 1) + termA 1 2 (2 * n + 2) := by
  rw [termC_two_two_four_mul_add_three_eq_qsum hn,
    show 4 * n + 2 = 2 * (2 * n + 1) by omega, show 4 * n + 4 = 2 * (2 * n + 2) by omega,
    card_patternsQijT_three_three_two_mul (by omega) (by omega),
    card_patternsQijT_one_three_two_mul (by omega) (by omega),
    ← termA_def, ← termA_def]

/-- Complete 16-equation mod-4 vertical phase-count recursion system for `termC` (`n ≥ 1`). -/
theorem recursion_system_C {n : ℕ} (hn : 1 ≤ n) :
    termC 1 1 (4 * n) = termA 2 1 (4 * n) ∧
    termC 1 2 (4 * n) = termA 2 2 (4 * n) ∧
    termC 2 1 (4 * n) =
      termA 2 1 (2 * n) + termA 1 2 (2 * n) + termC 2 1 (2 * n) + termA 2 2 (2 * n + 1) ∧
    termC 2 2 (4 * n) = termA 2 2 (4 * n + 1) ∧
    termC 1 1 (4 * n + 1) = termA 2 1 (4 * n + 1) ∧
    termC 1 2 (4 * n + 1) = termA 2 2 (4 * n + 1) ∧
    termC 2 1 (4 * n + 1) = termA 2 1 (4 * n + 2) ∧
    termC 2 2 (4 * n + 1) =
      termA 1 2 (2 * n) + termA 1 2 (2 * n) + termA 2 2 (2 * n + 1) + termA 2 2 (2 * n + 1) ∧
    termC 1 1 (4 * n + 2) = termA 2 1 (4 * n + 2) ∧
    termC 1 2 (4 * n + 2) = termA 2 2 (4 * n + 2) ∧
    termC 2 1 (4 * n + 2) =
      termA 1 1 (2 * n + 2) + termA 2 2 (2 * n + 1) +
        termA 2 1 (2 * n + 2) + termA 2 2 (2 * n + 1) ∧
    termC 2 2 (4 * n + 2) = termA 2 2 (4 * n + 3) ∧
    termC 1 1 (4 * n + 3) = termA 2 1 (4 * n + 3) ∧
    termC 1 2 (4 * n + 3) = termA 2 2 (4 * n + 3) ∧
    termC 2 1 (4 * n + 3) =
      termA 2 1 (2 * n + 2) + termA 1 2 (2 * n + 2) +
        termA 2 1 (2 * n + 2) + termA 1 2 (2 * n + 2) ∧
    termC 2 2 (4 * n + 3) =
      termA 2 2 (2 * n + 1) + termA 1 2 (2 * n + 2) +
        termA 2 2 (2 * n + 1) + termA 1 2 (2 * n + 2) :=
  ⟨termC_one_one_four_mul hn, termC_one_two_four_mul hn, termC_two_one_four_mul hn,
    termC_two_two_four_mul hn, termC_one_one_four_mul_add_one hn,
    termC_one_two_four_mul_add_one hn, termC_two_one_four_mul_add_one hn,
    termC_two_two_four_mul_add_one hn, termC_one_one_four_mul_add_two hn,
    termC_one_two_four_mul_add_two hn, termC_two_one_four_mul_add_two hn,
    termC_two_two_four_mul_add_two hn, termC_one_one_four_mul_add_three hn,
    termC_one_two_four_mul_add_three hn, termC_two_one_four_mul_add_three hn,
    termC_two_two_four_mul_add_three hn⟩

end Papers.arxiv_2409_03068
