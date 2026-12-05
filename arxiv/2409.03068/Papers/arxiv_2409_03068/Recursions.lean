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
# Phase-Split Square and Horizontal Recursion Systems

This module formalizes the level-2 `patternsQijT` cardinality deductions and complete mod-4
recursion systems for the square phase-count sequences `termA` (`a_{i,j}(n)`) and horizontal
rectangular phase-count sequences `termB` (`b_{i,j}(n)`) of `infT` under standard Lean axioms:

1. Even-argument phase-equality bridges `termA_two_two_two_mul_eq_one_two`,
   `card_patternsQijT_three_three_four_mul_eq_one_three`, and
   `card_patternsQijT_one_three_add_two_four_mul`, plus bottom-row determination on
   `patternsPijT 2 2 ((2n + 2) × (2n))`.
2. All 13 `termA` and 5 `termB` intermediate level-2 `Q`-sum deductions.
3. All 16 individual equations and bundled `recursion_system_A` for `termA`, and all 16
   individual equations and bundled `recursion_system_B` for `termB`.

## Main declarations

* `Papers.«arxiv-2409.03068».termA_two_two_two_mul_eq_one_two`,
  `Papers.«arxiv-2409.03068».card_patternsQijT_three_three_four_mul_eq_one_three`,
  `Papers.«arxiv-2409.03068».card_patternsQijT_one_three_add_two_four_mul`
* `Papers.«arxiv-2409.03068».termA_one_one_four_mul` through
  `Papers.«arxiv-2409.03068».termA_two_two_four_mul_add_three`,
  `Papers.«arxiv-2409.03068».recursion_system_A`
* `Papers.«arxiv-2409.03068».termB_one_one_four_mul` through
  `Papers.«arxiv-2409.03068».termB_two_two_four_mul_add_three`,
  `Papers.«arxiv-2409.03068».recursion_system_B`

## Source correspondence

* Section 5 (`\label{sec:recursions}`): deductions `\label{eq:reca110}`--`\label{eq:reca220}`,
  `\label{eq:recb110}`, `\label{eq:reca111}`--`\label{eq:recb121}`,
  `\label{eq:reca122}`--`\label{eq:recb112}`, `\label{eq:reca113}`--`\label{eq:recb223}`, and
  systems `\label{eq:recsysA}` and `\label{eq:recsysB}` (`arXiv:2409.03068v1`).
-/

public section

namespace Papers.arxiv_2409_03068

/-! ### 1. Even-Dimension Phase Bridges and `P_{2,2}` Bottom-Row Determination -/

/-- For every `m ≥ 1`, the `(2, 2)` and `(1, 2)` square phase counts agree at `2 * m`. -/
theorem termA_two_two_two_mul_eq_one_two {m : ℕ} (hm : 1 ≤ m) :
    termA 2 2 (2 * m) = termA 1 2 (2 * m) := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · rw [Nat.mul_one, termA_two_two_two, termA_one_two_two]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h45 := card_patternsQijT_four_four_eq_one_two (n := k) (by omega)
    have hlhs : (patternsQijT 4 4 (4 * k + 1) (4 * k + 2)).card = termA 1 2 (2 * (k + 1)) := by
      rw [← card_patternsQijT_three_row_succ (by omega) (by omega),
        ← card_patternsQijT_two_row_succ (by omega) (by omega),
        ← card_patternsQijT_one_row_succ (by omega) (by omega),
        ← card_patternsQijT_three_col_succ (by omega) (by omega),
        ← card_patternsQijT_col_succ_of_mod_eq_one (m := 4 * k + 4) (n := 4 * k + 3)
          (by omega) (by omega) (by omega),
        show 4 * k + 4 = 2 * (2 * (k + 1)) by omega,
        card_patternsQijT_one_three_two_mul (by omega) (by omega), ← termA_def]
    have hrhs : (patternsQijT 1 2 (4 * k + 7) (4 * k + 7)).card = termA 2 2 (2 * (k + 1)) := by
      rw [show 4 * k + 7 = (4 * k + 6) + 1 by omega,
        card_patternsQijT_two_col_succ (by omega) (by omega),
        card_patternsQijT_row_succ_of_mod_eq_two (by omega) (by omega) (by omega),
        show 4 * k + 6 = 2 * (2 * (k + 1) + 1) by omega,
        card_patternsQijT_one_three_two_mul (by omega) (by omega), ← termA_def,
        termA_one_two_two_mul_add_one (by omega)]
    omega

/-- Level-2 phase equality `|Q_{3,3}(T, (4n) × (4n))| = |Q_{1,3}(T, (4n) × (4n))|` (`n ≥ 1`). -/
theorem card_patternsQijT_three_three_four_mul_eq_one_three {n : ℕ} (hn : 1 ≤ n) :
    (patternsQijT 3 3 (4 * n) (4 * n)).card = (patternsQijT 1 3 (4 * n) (4 * n)).card := by
  rw [show 4 * n = 2 * (2 * n) by omega, card_patternsQijT_three_three_two_mul (by omega)
    (by omega), card_patternsQijT_one_three_two_mul (by omega) (by omega),
    ← termA_def, ← termA_def, termA_two_two_two_mul_eq_one_two hn]

/-- Window equality `|Q_{1,3}(T, (4n + 2) × (4n))| = |Q_{1,3}(T, (4n) × (4n))|` (`n ≥ 1`). -/
theorem card_patternsQijT_one_three_add_two_four_mul {n : ℕ} (hn : 1 ≤ n) :
    (patternsQijT 1 3 (4 * n + 2) (4 * n)).card = (patternsQijT 1 3 (4 * n) (4 * n)).card := by
  rw [show 4 * n + 2 = 2 * (2 * n + 1) by omega, show 4 * n = 2 * (2 * n) by omega,
    card_patternsQijT_one_three_two_mul (by omega) (by omega),
    card_patternsQijT_one_three_two_mul (by omega) (by omega),
    ← termC_def, ← termA_def, termC_one_two_two_mul hn, termA_two_two_two_mul_eq_one_two hn]

private def lookupPair : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (k, v) :: rest, key => if k == key then v else lookupPair rest key

private def pairCode (a b : LetterA) : ℕ := a.toFin16.1 + 16 * b.toFin16.1
private def quadCode (a b c d : LetterA) : ℕ := pairCode a b + 256 * pairCode c d

private theorem letterA_eq_of_val {a₁ a₂ : LetterA} (h : a₁.toFin16.1 = a₂.toFin16.1) :
    a₁ = a₂ := LetterA.equivFin16.injective (Fin.ext h)

private theorem pairCode_inj {a₁ b₁ a₂ b₂ : LetterA} (h : pairCode a₁ b₁ = pairCode a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 := a₁.toFin16.2; have h2 := a₂.toFin16.2
  have h3 := b₁.toFin16.2; have h4 := b₂.toFin16.2
  dsimp only [pairCode] at h
  exact ⟨letterA_eq_of_val (by omega), letterA_eq_of_val (by omega)⟩

private def p22BotTbl : List (ℕ × ℕ) :=
  [(58004, 13), (62356, 13), (25364, 13), (29204, 13), (25349, 28), (29189, 28), (60060, 5),
   (64412, 5), (31245, 20), (27405, 20), (25108, 141), (29460, 141), (58260, 141), (62100, 141),
   (58245, 156), (62085, 156), (27164, 133), (31516, 133), (64141, 148), (60301, 148)]

private theorem checkP22BotTbl_eq : (codesT5.all fun k ↦
    let g := muSubst (decodeA2x2 k)
    lookupPair p22BotTbl (quadCode (g 0 1) (g 0 2) (g 1 1) (g 1 2)) ==
      pairCode (g 2 1) (g 2 2)) = true := by decide

private theorem muSubst_row_two_col_one_two_eq {y₁ y₂ : Pattern LetterA 2 2}
    (hy₁ : y₁ ∈ patternsInfT 2 2) (hy₂ : y₂ ∈ patternsInfT 2 2)
    (h01 : muSubst y₁ 0 1 = muSubst y₂ 0 1) (h02 : muSubst y₁ 0 2 = muSubst y₂ 0 2)
    (h11 : muSubst y₁ 1 1 = muSubst y₂ 1 1) (h12 : muSubst y₁ 1 2 = muSubst y₂ 1 2) :
    muSubst y₁ 2 1 = muSubst y₂ 2 1 ∧ muSubst y₁ 2 2 = muSubst y₂ 2 2 := by
  have hc₁ := List.all_eq_true.mp checkP22BotTbl_eq _
    (mem_patternsInfT_two_two_iff_encode_mem_codesT5.mp hy₁)
  have hc₂ := List.all_eq_true.mp checkP22BotTbl_eq _
    (mem_patternsInfT_two_two_iff_encode_mem_codesT5.mp hy₂)
  simp only [decodeA2x2_encodeA2x2, beq_iff_eq] at hc₁ hc₂
  exact pairCode_inj (by rw [← hc₁, ← hc₂, h01, h02, h11, h12])

private theorem muSubst_slice_apply {R C : ℕ} (X : Pattern LetterA R C)
    (p q : ℕ) (hp : p + 2 ≤ R) (hq : q + 2 ≤ C) (r c : Fin 4) :
    muSubst (X.subpattern p q 2 2 hp hq) r c =
      muSubst X ⟨2 * p + r.1, by omega⟩ ⟨2 * q + c.1, by omega⟩ := by
  simp only [expandBlock_apply, Pattern.subpattern_apply]
  rw [show (⟨(2 * p + r.1) / 2, by omega⟩ : Fin R) = ⟨p + r.1 / 2, by omega⟩ from
      Fin.ext (by dsimp only; omega),
    show (⟨(2 * q + c.1) / 2, by omega⟩ : Fin C) = ⟨q + c.1 / 2, by omega⟩ from
      Fin.ext (by dsimp only; omega),
    show (⟨(2 * p + r.1) % 2, by omega⟩ : Fin 2) = ⟨r.1 % 2, by omega⟩ from
      Fin.ext (by dsimp only; omega),
    show (⟨(2 * q + c.1) % 2, by omega⟩ : Fin 2) = ⟨c.1 % 2, by omega⟩ from
      Fin.ext (by dsimp only; omega)]

private theorem muSubst_entry_eq {R C : ℕ} {X₁ X₂ : Pattern LetterA R C}
    {r₁ r₂ : Fin (2 * R)} {c₁ c₂ : Fin (2 * C)}
    (hr : r₁.1 = r₂.1) (hc : c₁.1 = c₂.1) (h : muSubst X₁ r₂ c₂ = muSubst X₂ r₂ c₂) :
    muSubst X₁ r₁ c₁ = muSubst X₂ r₁ c₁ := by rwa [Fin.ext hr, Fin.ext hc]

private theorem card_patternsPijT_two_two_even_bot {n : ℕ} (hn : 1 ≤ n) :
    (patternsPijT 2 2 (2 * n + 2) (2 * n)).card = (patternsPijT 2 2 (2 * n + 1) (2 * n)).card := by
  let drop : Pattern LetterA (2 * n + 2) (2 * n) → Pattern LetterA (2 * n + 1) (2 * n) :=
    fun p ↦ p.subpattern 0 0 (2 * n + 1) (2 * n) (by omega) (by omega)
  have h1 := patternsPijT_eq_image_of_le (i := 2) (j := 2) (m := 2 * n + 2) (n := 2 * n)
    (m' := n + 2) (n' := n + 2) (by omega) (by omega) (by omega) (by omega)
  have h2 := patternsPijT_eq_image_of_le (i := 2) (j := 2) (m := 2 * n + 1) (n := 2 * n)
    (m' := n + 2) (n' := n + 2) (by omega) (by omega) (by omega) (by omega)
  have himg : (patternsPijT 2 2 (2 * n + 2) (2 * n)).image drop =
      patternsPijT 2 2 (2 * n + 1) (2 * n) := by
    rw [h1, h2, Finset.image_image]
    exact Finset.image_congr fun x _ ↦ by
      dsimp only [Function.comp_apply, drop]; rw [Pattern.subpattern_subpattern]
  rw [← himg]; symm
  refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hp_eq ↦ ?_
  rw [Finset.mem_coe, h1, Finset.mem_image] at hp₁ hp₂
  obtain ⟨x₁, hx₁, rfl⟩ := hp₁; obtain ⟨x₂, hx₂, rfl⟩ := hp₂
  have hagree : ∀ (r : Fin (2 * n + 1)) (c : Fin (2 * n)),
      muSubst x₁ ⟨1 + r.1, by have := r.2; omega⟩ ⟨1 + c.1, by have := c.2; omega⟩ =
      muSubst x₂ ⟨1 + r.1, by have := r.2; omega⟩ ⟨1 + c.1, by have := c.2; omega⟩ := fun r c ↦ by
    simpa only [drop, Pattern.subpattern_apply, Nat.zero_add] using
      congr_fun₂ (congr_arg Pattern.entry hp_eq) r c
  ext r c; simp only [Pattern.subpattern_apply]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ r.2) with hr_lt | hr_eq
  · exact hagree ⟨r.1, hr_lt⟩ c
  · let q := c.1 / 2
    have hq : q + 2 ≤ n + 2 := by dsimp [q]; have := c.2; omega
    have hcell : ∀ (a b : Fin 4), a.1 ≤ 1 → 1 ≤ b.1 ∧ b.1 ≤ 2 →
        muSubst (x₁.subpattern n q 2 2 (by omega) hq) a b =
        muSubst (x₂.subpattern n q 2 2 (by omega) hq) a b := fun a b ha hb ↦ by
      rw [muSubst_slice_apply, muSubst_slice_apply]
      exact muSubst_entry_eq (by dsimp; omega) (by dsimp [q]; omega)
        (hagree ⟨2 * n - 1 + a.1, by omega⟩ ⟨2 * q + (b.1 - 1), by dsimp [q]; have := c.2; omega⟩)
    have hpair := muSubst_row_two_col_one_two_eq
      (subpattern_mem_patternsInfT hx₁ n q (by omega) hq)
      (subpattern_mem_patternsInfT hx₂ n q (by omega) hq)
      (hcell 0 1 (by decide) ⟨by decide, by decide⟩) (hcell 0 2 (by decide) ⟨by decide, by decide⟩)
      (hcell 1 1 (by decide) ⟨by decide, by decide⟩) (hcell 1 2 (by decide) ⟨by decide, by decide⟩)
    rw [muSubst_slice_apply, muSubst_slice_apply, muSubst_slice_apply, muSubst_slice_apply] at hpair
    rcases (by omega : c.1 % 2 = 0 ∨ c.1 % 2 = 1) with hc0 | hc1
    · exact muSubst_entry_eq (by dsimp; omega) (by dsimp [q]; omega) hpair.1
    · exact muSubst_entry_eq (by dsimp; omega) (by dsimp [q]; omega) hpair.2

/-! ### 2. Internal Row, Column, and Aligned `Q`-Reduction Helpers -/

private theorem qRow_three_eq_one_add_two {j m c : ℕ} (hm : 4 ≤ m) (hc : 1 ≤ c) :
    (patternsQijT 3 j m c).card = (patternsQijT 1 j (m + 2) c).card := by
  rw [← card_patternsQijT_two_row_succ hm hc, ← card_patternsQijT_one_row_succ (by omega) hc]
private theorem qRow_two_four_mul {j n c : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) :
    (patternsQijT 2 j (4 * n) c).card = (patternsQijT 3 j (4 * n) c).card := by
  rw [← card_patternsQijT_row_succ_of_mod_eq_one (by omega) hc (by omega),
    card_patternsQijT_two_row_succ (by omega) hc]
private theorem qRow_four_four_mul {j n c : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) :
    (patternsQijT 4 j (4 * n) c).card = (patternsQijT 3 j (4 * n) c).card := by
  rw [← card_patternsQijT_three_row_succ (by omega) hc,
    card_patternsQijT_row_succ_of_mod_eq_two (by omega) hc (by omega)]
private theorem qRow_one_add_one {j n c : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) :
    (patternsQijT 1 j (4 * n + 1) c).card = (patternsQijT 1 j (4 * n + 2) c).card :=
  (card_patternsQijT_row_succ_of_mod_eq_one (by omega) hc (by omega)).symm
private theorem qRow_three_add_one {j n c : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) :
    (patternsQijT 3 j (4 * n + 1) c).card = (patternsQijT 3 j (4 * n) c).card :=
  card_patternsQijT_row_succ_of_mod_eq_two (by omega) hc (by omega)
private theorem qRow_two_add_two {j n c : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) :
    (patternsQijT 2 j (4 * n + 2) c).card = (patternsQijT 2 j (4 * n + 1) c).card :=
  card_patternsQijT_row_succ_of_mod_eq_two (by omega) hc (by omega)
private theorem qRow_four_add_two {j n c : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) :
    (patternsQijT 4 j (4 * n + 2) c).card = (patternsQijT 3 j (4 * n + 4) c).card := by
  rw [← card_patternsQijT_row_succ_of_mod_eq_one (by omega) hc (by omega),
    ← card_patternsQijT_three_row_succ (by omega) hc]
private theorem qRow_one_add_three {j n c : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) :
    (patternsQijT 1 j (4 * n + 3) c).card = (patternsQijT 1 j (4 * n + 2) c).card :=
  card_patternsQijT_row_succ_of_mod_eq_two (by omega) hc (by omega)
private theorem qRow_three_add_three {j n c : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) :
    (patternsQijT 3 j (4 * n + 3) c).card = (patternsQijT 3 j (4 * n + 4) c).card :=
  (card_patternsQijT_row_succ_of_mod_eq_one (by omega) hc (by omega)).symm

private theorem qCol_two_four_mul {i r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    (patternsQijT i 2 r (4 * m)).card = (patternsQijT i 3 r (4 * m)).card := by
  rw [show 4 * m = (4 * m - 1) + 1 by omega, card_patternsQijT_two_col_succ hr (by omega),
    card_patternsQijT_col_succ_of_mod_eq_one hr (by omega) (by omega)]
private theorem qCol_four_four_mul {i r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    (patternsQijT i 4 r (4 * m)).card = (patternsQijT i 3 r (4 * m)).card := by
  rw [← card_patternsQijT_three_col_succ hr (by omega),
    card_patternsQijT_col_succ_of_mod_eq_two hr (by omega) (by omega)]
private theorem qCol_one_add_one {i r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    (patternsQijT i 1 r (4 * n + 1)).card = (patternsQijT i 1 r (4 * n + 2)).card :=
  (card_patternsQijT_col_succ_of_mod_eq_one hr (by omega) (by omega)).symm
private theorem qCol_three_add_one {i r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    (patternsQijT i 3 r (4 * n + 1)).card = (patternsQijT i 3 r (4 * n)).card :=
  card_patternsQijT_col_succ_of_mod_eq_two hr (by omega) (by omega)
private theorem qCol_two_add_two_three {i r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    (patternsQijT i 2 r (4 * n + 2)).card = (patternsQijT i 3 r (4 * n + 2)).card := by
  rw [card_patternsQijT_two_col_succ hr (by omega),
    ← card_patternsQijT_col_succ_of_mod_eq_three hr (by omega) (by omega)]
private theorem qCol_three_add_two_eq_four_mul {i r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    (patternsQijT i 3 r (4 * n + 2)).card = (patternsQijT i 3 r (4 * n)).card := by
  rw [card_patternsQijT_col_succ_of_mod_eq_three hr (by omega) (by omega),
    card_patternsQijT_col_succ_of_mod_eq_two hr (by omega) (by omega)]
private theorem qCol_four_add_two {i r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    (patternsQijT i 4 r (4 * n + 2)).card = (patternsQijT i 3 r (4 * n + 4)).card := by
  rw [← card_patternsQijT_col_succ_of_mod_eq_one hr (by omega) (by omega),
    ← card_patternsQijT_three_col_succ hr (by omega)]
private theorem qCol_one_add_three {i r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    (patternsQijT i 1 r (4 * n + 3)).card = (patternsQijT i 1 r (4 * n + 2)).card :=
  card_patternsQijT_col_succ_of_mod_eq_two hr (by omega) (by omega)
private theorem qCol_three_add_three {i r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    (patternsQijT i 3 r (4 * n + 3)).card = (patternsQijT i 3 r (4 * n + 4)).card :=
  (card_patternsQijT_col_succ_of_mod_eq_one hr (by omega) (by omega)).symm

private theorem q_one_one_add_four_add_two {n : ℕ} (hn : 1 ≤ n) :
    (patternsQijT 1 1 (4 * n + 4) (4 * n + 2)).card =
      (patternsQijT 1 1 (4 * n + 4) (4 * n + 4)).card := by
  rw [show 4 * n + 4 = 2 * (2 * n + 2) by omega, show 4 * n + 2 = 2 * (2 * n + 1) by omega,
    card_patternsQijT_one_one_two_mul (by omega) (by omega),
    card_patternsQijT_one_one_two_mul (by omega) (by omega),
    ← termC_def, ← termA_def, termC_one_one_two_mul_add_one hn, termA_one_one_two_mul_add_two hn]
private theorem q_three_one_add_four_add_two {n : ℕ} (hn : 1 ≤ n) :
    (patternsQijT 3 1 (4 * n + 4) (4 * n + 2)).card =
      (patternsQijT 3 1 (4 * n + 4) (4 * n + 4)).card := by
  have h := termC_two_one_two_mul_sub_one (n := n + 1) (by omega)
  rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, show 2 * (n + 1) = 2 * n + 2 by omega] at h
  rw [show 4 * n + 4 = 2 * (2 * n + 2) by omega, show 4 * n + 2 = 2 * (2 * n + 1) by omega,
    card_patternsQijT_three_one_two_mul (by omega) (by omega),
    card_patternsQijT_three_one_two_mul (by omega) (by omega), ← termC_def, ← termA_def, h]
private theorem q_three_three_add_two_four_mul {n : ℕ} (hn : 1 ≤ n) :
    (patternsQijT 3 3 (4 * n + 2) (4 * n)).card =
      (patternsQijT 3 3 (4 * n + 2) (4 * n + 2)).card := by
  rw [show 4 * n + 2 = 2 * (2 * n + 1) by omega, show 4 * n = 2 * (2 * n) by omega,
    card_patternsQijT_three_three_two_mul (by omega) (by omega),
    card_patternsQijT_three_three_two_mul (by omega) (by omega),
    ← termC_def, ← termA_def, termC_two_two_two_mul hn]
private theorem q_three_three_add_four_four_mul {n : ℕ} (hn : 1 ≤ n) :
    (patternsQijT 3 3 (4 * n + 4) (4 * n)).card =
      (patternsQijT 3 3 (4 * n + 2) (4 * n + 2)).card := by
  rw [show 4 * n + 4 = 2 * (2 * n + 2) by omega, ← q_three_three_add_two_four_mul hn,
    show 4 * n + 2 = 2 * (2 * n + 1) by omega, show 4 * n = 2 * (2 * n) by omega,
    card_patternsQijT_three_three_two_mul (by omega) (by omega),
    card_patternsQijT_three_three_two_mul (by omega) (by omega),
    card_patternsPijT_two_two_even_bot hn]
private theorem q_three_three_add_four_eq_one_three {n : ℕ} (hn : 1 ≤ n) :
    (patternsQijT 3 3 (4 * n + 4) (4 * n + 4)).card =
      (patternsQijT 1 3 (4 * n + 4) (4 * n + 4)).card := by
  rw [show 4 * n + 4 = 4 * (n + 1) by omega]
  exact card_patternsQijT_three_three_four_mul_eq_one_three (by omega)

private theorem q11A {m : ℕ} (hm : 1 ≤ m) :
    (patternsQijT 1 1 (2 * m) (2 * m)).card = termA 1 1 m := by
  rw [card_patternsQijT_one_one_two_mul hm hm, termA_def]
private theorem q13A {m : ℕ} (hm : 1 ≤ m) :
    (patternsQijT 1 3 (2 * m) (2 * m)).card = termA 1 2 m := by
  rw [card_patternsQijT_one_three_two_mul hm hm, termA_def]
private theorem q31A {m : ℕ} (hm : 1 ≤ m) :
    (patternsQijT 3 1 (2 * m) (2 * m)).card = termA 2 1 m := by
  rw [card_patternsQijT_three_one_two_mul hm hm, termA_def]
private theorem q33A {m : ℕ} (hm : 1 ≤ m) :
    (patternsQijT 3 3 (2 * m) (2 * m)).card = termA 2 2 m := by
  rw [card_patternsQijT_three_three_two_mul hm hm, termA_def]
private theorem q11B {m : ℕ} (hm : 1 ≤ m) :
    (patternsQijT 1 1 (2 * m) (2 * (m + 1))).card = termB 1 1 m := by
  rw [card_patternsQijT_one_one_two_mul hm (by omega), termB_def]
private theorem q13B {m : ℕ} (hm : 1 ≤ m) :
    (patternsQijT 1 3 (2 * m) (2 * (m + 1))).card = termB 1 2 m := by
  rw [card_patternsQijT_one_three_two_mul hm (by omega), termB_def]

/-! ### 3. Intermediate Level-2 `Q`-Sum Deductions -/

/-- Level-2 `Q`-sum decomposition for `a_{1,1}(4n)` (`n ≥ 1`). -/
theorem termA_one_one_four_mul_eq_qsum {n : ℕ} (hn : 1 ≤ n) :
    termA 1 1 (4 * n) = (patternsQijT 1 1 (4 * n) (4 * n)).card +
      (patternsQijT 1 3 (4 * n) (4 * n)).card + (patternsQijT 3 1 (4 * n) (4 * n)).card +
      (patternsQijT 3 3 (4 * n) (4 * n)).card :=
  termA_eq_sum_patternsQijT (by decide) (by decide) (by omega)
/-- Level-2 `Q`-sum deduction for `a_{1,2}(4n)` (`n ≥ 1`). -/
theorem termA_one_two_four_mul_eq_qsum {n : ℕ} (hn : 1 ≤ n) :
    termA 1 2 (4 * n) = (patternsQijT 1 3 (4 * n) (4 * n)).card +
      (patternsQijT 1 3 (4 * n) (4 * n)).card + (patternsQijT 1 3 (4 * n) (4 * n)).card +
      (patternsQijT 1 3 (4 * n) (4 * n)).card := by
  rw [termA_eq_sum_patternsQijT (by decide) (by decide) (by omega), qCol_two_four_mul (by omega) hn,
    qCol_four_four_mul (by omega) hn, qCol_two_four_mul (by omega) hn,
    qCol_four_four_mul (by omega) hn, card_patternsQijT_three_three_four_mul_eq_one_three hn]
/-- Level-2 `Q`-sum deduction for `a_{2,1}(4n)` (`n ≥ 1`). -/
theorem termA_two_one_four_mul_eq_qsum {n : ℕ} (hn : 1 ≤ n) :
    termA 2 1 (4 * n) = (patternsQijT 3 1 (4 * n) (4 * n)).card +
      (patternsQijT 1 3 (4 * n) (4 * n)).card + (patternsQijT 3 1 (4 * n) (4 * n)).card +
      (patternsQijT 1 3 (4 * n) (4 * n)).card := by
  rw [termA_eq_sum_patternsQijT (by decide) (by decide) (by omega), qRow_two_four_mul hn (by omega),
    qRow_two_four_mul hn (by omega), qRow_four_four_mul hn (by omega),
    qRow_four_four_mul hn (by omega), card_patternsQijT_three_three_four_mul_eq_one_three hn]
/-- Level-2 `Q`-sum deduction for `a_{2,2}(4n)` (`n ≥ 1`). -/
theorem termA_two_two_four_mul_eq_qsum {n : ℕ} (hn : 1 ≤ n) :
    termA 2 2 (4 * n) = (patternsQijT 1 3 (4 * n) (4 * n)).card +
      (patternsQijT 1 3 (4 * n) (4 * n)).card + (patternsQijT 1 3 (4 * n) (4 * n)).card +
      (patternsQijT 1 3 (4 * n) (4 * n)).card := by
  rw [termA_eq_sum_patternsQijT (by decide) (by decide) (by omega), qRow_two_four_mul hn (by omega),
    qRow_two_four_mul hn (by omega), qRow_four_four_mul hn (by omega),
    qRow_four_four_mul hn (by omega), qCol_two_four_mul (by omega) hn,
    qCol_four_four_mul (by omega) hn, card_patternsQijT_three_three_four_mul_eq_one_three hn]
/-- Level-2 `Q`-sum deduction for `b_{1,1}(4n)` (`n ≥ 1`). -/
theorem termB_one_one_four_mul_eq_qsum {n : ℕ} (hn : 1 ≤ n) :
    termB 1 1 (4 * n) = (patternsQijT 1 1 (4 * n) (4 * n + 2)).card +
      (patternsQijT 1 3 (4 * n) (4 * n)).card + (patternsQijT 1 1 (4 * n + 2) (4 * n + 2)).card +
      (patternsQijT 1 3 (4 * n) (4 * n)).card := by
  rw [termB_eq_sum_patternsQijT (by decide) (by decide) (by omega), qCol_one_add_one (by omega) hn,
    qCol_three_add_one (by omega) hn, qCol_one_add_one (by omega) hn,
    qRow_three_eq_one_add_two (by omega) (by omega), qCol_three_add_one (by omega) hn,
    card_patternsQijT_three_three_four_mul_eq_one_three hn]

/-- Level-2 `Q`-sum deduction for `a_{1,1}(4n + 1)` (`n ≥ 1`). -/
theorem termA_one_one_four_mul_add_one_eq_qsum {n : ℕ} (hn : 1 ≤ n) :
    termA 1 1 (4 * n + 1) = (patternsQijT 1 1 (4 * n + 2) (4 * n + 2)).card +
      (patternsQijT 1 3 (4 * n) (4 * n)).card + (patternsQijT 1 1 (4 * n + 2) (4 * n + 2)).card +
      (patternsQijT 1 3 (4 * n) (4 * n)).card := by
  rw [termA_eq_sum_patternsQijT (by decide) (by decide) (by omega), qRow_one_add_one hn (by omega),
    qRow_one_add_one hn (by omega), qRow_three_add_one hn (by omega),
    qRow_three_add_one hn (by omega), qCol_one_add_one (by omega) hn,
    qCol_one_add_one (by omega) hn, qCol_three_add_one (by omega) hn,
    qCol_three_add_one (by omega) hn, qRow_three_eq_one_add_two (by omega) (by omega),
    card_patternsQijT_one_three_add_two_four_mul hn,
    card_patternsQijT_three_three_four_mul_eq_one_three hn]
/-- Level-2 `Q`-sum deduction for `a_{2,1}(4n + 1)` (`n ≥ 1`). -/
theorem termA_two_one_four_mul_add_one_eq_qsum {n : ℕ} (hn : 1 ≤ n) :
    termA 2 1 (4 * n + 1) = (patternsQijT 1 1 (4 * n + 2) (4 * n + 2)).card +
      (patternsQijT 1 3 (4 * n) (4 * n)).card + (patternsQijT 1 1 (4 * n + 4) (4 * n + 4)).card +
      (patternsQijT 3 3 (4 * n + 2) (4 * n + 2)).card := by
  rw [termA_eq_sum_patternsQijT (by decide) (by decide) (by omega),
    ← card_patternsQijT_one_row_succ (j := 1) (by omega) (by omega),
    card_patternsQijT_two_row_succ (j := 3) (by omega) (by omega),
    ← card_patternsQijT_three_row_succ (j := 1) (by omega) (by omega),
    ← card_patternsQijT_three_row_succ (j := 3) (by omega) (by omega),
    show 4 * n + 1 + 1 = 4 * n + 2 by omega,
    qRow_three_eq_one_add_two (j := 1) (m := 4 * n + 2) (by omega) (by omega),
    qCol_one_add_one (by omega) hn, qCol_one_add_one (by omega) hn,
    qCol_three_add_one (by omega) hn, qCol_three_add_one (by omega) hn,
    q_one_one_add_four_add_two hn, q_three_three_add_two_four_mul hn,
    card_patternsQijT_three_three_four_mul_eq_one_three hn]
/-- Level-2 `Q`-sum deduction for `a_{2,2}(4n + 1)` (`n ≥ 1`). -/
theorem termA_two_two_four_mul_add_one_eq_qsum {n : ℕ} (hn : 1 ≤ n) :
    termA 2 2 (4 * n + 1) = (patternsQijT 1 3 (4 * n) (4 * n)).card +
      (patternsQijT 1 3 (4 * n) (4 * n)).card + (patternsQijT 3 3 (4 * n + 2) (4 * n + 2)).card +
      (patternsQijT 3 3 (4 * n + 2) (4 * n + 2)).card := by
  rw [termA_eq_sum_patternsQijT (by decide) (by decide) (by omega),
    card_patternsQijT_two_row_succ (by omega) (by omega),
    card_patternsQijT_two_row_succ (by omega) (by omega),
    ← card_patternsQijT_three_row_succ (by omega) (by omega),
    ← card_patternsQijT_three_row_succ (by omega) (by omega),
    card_patternsQijT_two_col_succ (by omega) (by omega),
    card_patternsQijT_two_col_succ (by omega) (by omega),
    ← card_patternsQijT_three_col_succ (by omega) (by omega),
    ← card_patternsQijT_three_col_succ (by omega) (by omega),
    show 4 * n + 1 + 1 = 4 * n + 2 by omega,
    qCol_three_add_two_eq_four_mul (i := 3) (r := 4 * n) (by omega) hn,
    q_three_three_add_two_four_mul hn, card_patternsQijT_three_three_four_mul_eq_one_three hn]
/-- Level-2 `Q`-sum deduction for `b_{1,2}(4n + 1)` (`n ≥ 1`). -/
theorem termB_one_two_four_mul_add_one_eq_qsum {n : ℕ} (hn : 1 ≤ n) :
    termB 1 2 (4 * n + 1) = (patternsQijT 1 3 (4 * n) (4 * n)).card +
      (patternsQijT 1 3 (4 * n + 2) (4 * n + 4)).card + (patternsQijT 1 3 (4 * n) (4 * n)).card +
      (patternsQijT 1 3 (4 * n + 2) (4 * n + 4)).card := by
  rw [termB_eq_sum_patternsQijT (by decide) (by decide) (by omega), qRow_one_add_one hn (by omega),
    qRow_one_add_one hn (by omega), qRow_three_add_one hn (by omega),
    qRow_three_add_one hn (by omega), qRow_three_eq_one_add_two (by omega) (by omega),
    qRow_three_eq_one_add_two (by omega) (by omega), qCol_two_add_two_three (by omega) hn,
    qCol_three_add_two_eq_four_mul (by omega) hn, qCol_four_add_two (by omega) hn,
    card_patternsQijT_one_three_add_two_four_mul hn]

/-- Level-2 `Q`-sum deduction for `a_{1,2}(4n + 2)` (`n ≥ 1`). -/
theorem termA_one_two_four_mul_add_two_eq_qsum {n : ℕ} (hn : 1 ≤ n) :
    termA 1 2 (4 * n + 2) = (patternsQijT 1 3 (4 * n) (4 * n)).card +
      (patternsQijT 1 3 (4 * n + 2) (4 * n + 4)).card +
      (patternsQijT 3 3 (4 * n + 2) (4 * n + 2)).card +
      (patternsQijT 1 3 (4 * n + 4) (4 * n + 4)).card := by
  rw [termA_eq_sum_patternsQijT (by decide) (by decide) (by omega),
    qCol_two_add_two_three (by omega) hn, qCol_two_add_two_three (by omega) hn,
    qCol_three_add_two_eq_four_mul (i := 1) (by omega) hn,
    card_patternsQijT_one_three_add_two_four_mul hn, qCol_four_add_two (by omega) hn,
    qCol_four_add_two (by omega) hn,
    qRow_three_eq_one_add_two (j := 3) (m := 4 * n + 2) (c := 4 * n + 4) (by omega) (by omega)]
/-- Level-2 `Q`-sum deduction for `a_{2,1}(4n + 2)` (`n ≥ 1`). -/
theorem termA_two_one_four_mul_add_two_eq_qsum {n : ℕ} (hn : 1 ≤ n) :
    termA 2 1 (4 * n + 2) = (patternsQijT 1 1 (4 * n + 2) (4 * n + 2)).card +
      (patternsQijT 1 3 (4 * n) (4 * n)).card + (patternsQijT 3 1 (4 * n + 4) (4 * n + 4)).card +
      (patternsQijT 3 3 (4 * n + 2) (4 * n + 2)).card := by
  rw [termA_eq_sum_patternsQijT (by decide) (by decide) (by omega), qRow_two_add_two hn (by omega),
    qRow_two_add_two hn (by omega), ← card_patternsQijT_one_row_succ (j := 1) (by omega) (by omega),
    card_patternsQijT_two_row_succ (j := 3) (by omega) (by omega),
    qCol_three_add_two_eq_four_mul (i := 3) (r := 4 * n) (by omega) hn,
    qRow_four_add_two hn (by omega), qRow_four_add_two hn (by omega),
    show 4 * n + 1 + 1 = 4 * n + 2 by omega, q_three_one_add_four_add_two hn,
    qCol_three_add_two_eq_four_mul (i := 3) (r := 4 * n + 4) (by omega) hn,
    q_three_three_add_four_four_mul hn, card_patternsQijT_three_three_four_mul_eq_one_three hn]
/-- Level-2 `Q`-sum deduction for `a_{2,2}(4n + 2)` (`n ≥ 1`). -/
theorem termA_two_two_four_mul_add_two_eq_qsum {n : ℕ} (hn : 1 ≤ n) :
    termA 2 2 (4 * n + 2) = (patternsQijT 1 3 (4 * n) (4 * n)).card +
      (patternsQijT 1 3 (4 * n + 2) (4 * n + 4)).card +
      (patternsQijT 3 3 (4 * n + 2) (4 * n + 2)).card +
      (patternsQijT 1 3 (4 * n + 4) (4 * n + 4)).card := by
  rw [termA_eq_sum_patternsQijT (by decide) (by decide) (by omega), qRow_two_add_two hn (by omega),
    qRow_two_add_two hn (by omega), card_patternsQijT_two_row_succ (j := 2) (by omega) (by omega),
    ← card_patternsQijT_one_row_succ (j := 4) (by omega) (by omega),
    qRow_four_add_two hn (by omega), qRow_four_add_two hn (by omega),
    show 4 * n + 1 + 1 = 4 * n + 2 by omega, qCol_two_add_two_three (by omega) hn,
    qCol_two_add_two_three (by omega) hn,
    qCol_three_add_two_eq_four_mul (i := 3) (r := 4 * n) (by omega) hn,
    qCol_three_add_two_eq_four_mul (i := 3) (r := 4 * n + 4) (by omega) hn,
    qCol_four_add_two (by omega) hn, qCol_four_add_two (by omega) hn,
    q_three_three_add_four_four_mul hn, q_three_three_add_four_eq_one_three hn,
    card_patternsQijT_three_three_four_mul_eq_one_three hn]
/-- Level-2 `Q`-sum deduction for `b_{1,1}(4n + 2)` (`n ≥ 1`). -/
theorem termB_one_one_four_mul_add_two_eq_qsum {n : ℕ} (hn : 1 ≤ n) :
    termB 1 1 (4 * n + 2) = (patternsQijT 1 1 (4 * n + 2) (4 * n + 2)).card +
      (patternsQijT 1 3 (4 * n + 2) (4 * n + 4)).card +
      (patternsQijT 1 1 (4 * n + 4) (4 * n + 4)).card +
      (patternsQijT 1 3 (4 * n + 4) (4 * n + 4)).card := by
  rw [termB_eq_sum_patternsQijT (by decide) (by decide) (by omega),
    qCol_one_add_three (by omega) hn, qCol_one_add_three (by omega) hn,
    qCol_three_add_three (by omega) hn, qCol_three_add_three (by omega) hn,
    qRow_three_eq_one_add_two (by omega) (by omega),
    qRow_three_eq_one_add_two (by omega) (by omega), q_one_one_add_four_add_two hn]

/-- Level-2 `Q`-sum deduction for `a_{1,1}(4n + 3)` (`n ≥ 1`). -/
theorem termA_one_one_four_mul_add_three_eq_qsum {n : ℕ} (hn : 1 ≤ n) :
    termA 1 1 (4 * n + 3) = (patternsQijT 1 1 (4 * n + 2) (4 * n + 2)).card +
      (patternsQijT 1 3 (4 * n + 2) (4 * n + 4)).card +
      (patternsQijT 3 1 (4 * n + 4) (4 * n + 4)).card +
      (patternsQijT 1 3 (4 * n + 4) (4 * n + 4)).card := by
  rw [termA_eq_sum_patternsQijT (by decide) (by decide) (by omega),
    qRow_one_add_three hn (by omega), qRow_one_add_three hn (by omega),
    qRow_three_add_three hn (by omega), qRow_three_add_three hn (by omega),
    qCol_one_add_three (by omega) hn, qCol_one_add_three (by omega) hn,
    qCol_three_add_three (by omega) hn, qCol_three_add_three (by omega) hn,
    q_three_one_add_four_add_two hn, q_three_three_add_four_eq_one_three hn]
/-- Level-2 `Q`-sum deduction for `a_{2,1}(4n + 3)` (`n ≥ 1`). -/
theorem termA_two_one_four_mul_add_three_eq_qsum {n : ℕ} (hn : 1 ≤ n) :
    termA 2 1 (4 * n + 3) = (patternsQijT 1 1 (4 * n + 4) (4 * n + 4)).card +
      (patternsQijT 1 3 (4 * n + 4) (4 * n + 4)).card +
      (patternsQijT 3 1 (4 * n + 4) (4 * n + 4)).card +
      (patternsQijT 1 3 (4 * n + 4) (4 * n + 4)).card := by
  rw [termA_eq_sum_patternsQijT (by decide) (by decide) (by omega),
    ← card_patternsQijT_one_row_succ (by omega) (by omega),
    ← card_patternsQijT_one_row_succ (by omega) (by omega),
    ← card_patternsQijT_three_row_succ (by omega) (by omega),
    ← card_patternsQijT_three_row_succ (by omega) (by omega),
    show 4 * n + 3 + 1 = 4 * n + 4 by omega, qCol_one_add_three (by omega) hn,
    qCol_one_add_three (by omega) hn, qCol_three_add_three (by omega) hn,
    qCol_three_add_three (by omega) hn, q_one_one_add_four_add_two hn,
    q_three_one_add_four_add_two hn, q_three_three_add_four_eq_one_three hn]
/-- Level-2 `Q`-sum deduction for `a_{2,2}(4n + 3)` (`n ≥ 1`). -/
theorem termA_two_two_four_mul_add_three_eq_qsum {n : ℕ} (hn : 1 ≤ n) :
    termA 2 2 (4 * n + 3) = (patternsQijT 3 3 (4 * n + 2) (4 * n + 2)).card +
      (patternsQijT 1 3 (4 * n + 4) (4 * n + 4)).card +
      (patternsQijT 3 3 (4 * n + 2) (4 * n + 2)).card +
      (patternsQijT 1 3 (4 * n + 4) (4 * n + 4)).card := by
  rw [termA_eq_sum_patternsQijT (by decide) (by decide) (by omega),
    card_patternsQijT_two_row_succ (j := 2) (by omega) (by omega),
    ← card_patternsQijT_one_row_succ (j := 4) (by omega) (by omega),
    ← card_patternsQijT_three_row_succ (j := 2) (by omega) (by omega),
    ← card_patternsQijT_three_row_succ (j := 4) (by omega) (by omega),
    card_patternsQijT_two_col_succ (by omega) (by omega),
    card_patternsQijT_two_col_succ (by omega) (by omega),
    ← card_patternsQijT_three_col_succ (by omega) (by omega),
    ← card_patternsQijT_three_col_succ (by omega) (by omega),
    show 4 * n + 3 + 1 = 4 * n + 4 by omega,
    qCol_three_add_two_eq_four_mul (i := 3) (r := 4 * n + 4) (by omega) hn,
    q_three_three_add_four_four_mul hn, q_three_three_add_four_eq_one_three hn]
/-- Level-2 `Q`-sum deduction for `b_{1,2}(4n + 3)` (`n ≥ 1`). -/
theorem termB_one_two_four_mul_add_three_eq_qsum {n : ℕ} (hn : 1 ≤ n) :
    termB 1 2 (4 * n + 3) = (patternsQijT 1 3 (4 * n + 2) (4 * n + 4)).card +
      (patternsQijT 1 3 (4 * n + 2) (4 * n + 4)).card +
      (patternsQijT 1 3 (4 * n + 4) (4 * n + 4)).card +
      (patternsQijT 1 3 (4 * n + 4) (4 * n + 4)).card := by
  rw [termB_eq_sum_patternsQijT (by decide) (by decide) (by omega),
    qRow_one_add_three hn (by omega), qRow_one_add_three hn (by omega),
    qRow_three_add_three hn (by omega), qRow_three_add_three hn (by omega),
    show 4 * n + 3 + 1 = 4 * (n + 1) by omega, qCol_two_four_mul (by omega) (by omega),
    qCol_four_four_mul (by omega) (by omega), qCol_two_four_mul (by omega) (by omega),
    qCol_four_four_mul (by omega) (by omega), show 4 * (n + 1) = 4 * n + 4 by omega,
    q_three_three_add_four_eq_one_three hn]
/-- Level-2 `Q`-sum deduction for `b_{2,2}(4n + 3)` (`n ≥ 1`). -/
theorem termB_two_two_four_mul_add_three_eq_qsum {n : ℕ} (hn : 1 ≤ n) :
    termB 2 2 (4 * n + 3) = (patternsQijT 1 3 (4 * n + 4) (4 * n + 4)).card +
      (patternsQijT 1 3 (4 * n + 4) (4 * n + 4)).card +
      (patternsQijT 1 3 (4 * n + 4) (4 * n + 4)).card +
      (patternsQijT 1 3 (4 * n + 4) (4 * n + 4)).card := by
  rw [termB_eq_sum_patternsQijT (by decide) (by decide) (by omega),
    ← card_patternsQijT_one_row_succ (by omega) (by omega),
    ← card_patternsQijT_one_row_succ (by omega) (by omega),
    ← card_patternsQijT_three_row_succ (by omega) (by omega),
    ← card_patternsQijT_three_row_succ (by omega) (by omega),
    show 4 * n + 3 + 1 = 4 * (n + 1) by omega, qCol_two_four_mul (by omega) (by omega),
    qCol_four_four_mul (by omega) (by omega), qCol_two_four_mul (by omega) (by omega),
    qCol_four_four_mul (by omega) (by omega), show 4 * (n + 1) = 4 * n + 4 by omega,
    q_three_three_add_four_eq_one_three hn]

/-! ### 4. Mod-4 Recursion System A for `termA` -/

/-- Recursion `a_{1,1}(4n) = a_{1,1}(2n) + a_{1,2}(2n) + a_{2,1}(2n) + a_{2,2}(2n)` (`n ≥ 1`). -/
theorem termA_one_one_four_mul {n : ℕ} (hn : 1 ≤ n) : termA 1 1 (4 * n) =
    termA 1 1 (2 * n) + termA 1 2 (2 * n) + termA 2 1 (2 * n) + termA 2 2 (2 * n) := by
  rw [termA_one_one_four_mul_eq_qsum hn, show 4 * n = 2 * (2 * n) by omega,
    q11A (by omega), q13A (by omega), q31A (by omega), q33A (by omega)]
/-- Recursion `a_{1,2}(4n) = a_{1,2}(2n) + a_{1,2}(2n) + a_{1,2}(2n) + a_{1,2}(2n)` (`n ≥ 1`). -/
theorem termA_one_two_four_mul {n : ℕ} (hn : 1 ≤ n) : termA 1 2 (4 * n) =
    termA 1 2 (2 * n) + termA 1 2 (2 * n) + termA 1 2 (2 * n) + termA 1 2 (2 * n) := by
  rw [termA_one_two_four_mul_eq_qsum hn, show 4 * n = 2 * (2 * n) by omega, q13A (by omega)]
/-- Recursion `a_{2,1}(4n) = a_{2,1}(2n) + a_{1,2}(2n) + a_{2,1}(2n) + a_{1,2}(2n)` (`n ≥ 1`). -/
theorem termA_two_one_four_mul {n : ℕ} (hn : 1 ≤ n) : termA 2 1 (4 * n) =
    termA 2 1 (2 * n) + termA 1 2 (2 * n) + termA 2 1 (2 * n) + termA 1 2 (2 * n) := by
  rw [termA_two_one_four_mul_eq_qsum hn, show 4 * n = 2 * (2 * n) by omega,
    q31A (by omega), q13A (by omega)]
/-- Recursion `a_{2,2}(4n) = a_{1,2}(2n) + a_{1,2}(2n) + a_{1,2}(2n) + a_{1,2}(2n)` (`n ≥ 1`). -/
theorem termA_two_two_four_mul {n : ℕ} (hn : 1 ≤ n) : termA 2 2 (4 * n) =
    termA 1 2 (2 * n) + termA 1 2 (2 * n) + termA 1 2 (2 * n) + termA 1 2 (2 * n) := by
  rw [termA_two_two_four_mul_eq_qsum hn, show 4 * n = 2 * (2 * n) by omega, q13A (by omega)]

/-- Recursion for `a_{1,1}(4n + 1)` (`n ≥ 1`). -/
theorem termA_one_one_four_mul_add_one {n : ℕ} (hn : 1 ≤ n) : termA 1 1 (4 * n + 1) =
    termA 1 1 (2 * n + 1) + termA 1 2 (2 * n) + termA 1 1 (2 * n + 1) + termA 1 2 (2 * n) := by
  rw [termA_one_one_four_mul_add_one_eq_qsum hn, show 4 * n + 2 = 2 * (2 * n + 1) by omega,
    show 4 * n = 2 * (2 * n) by omega, q11A (by omega), q13A (by omega)]
/-- Recursion `a_{1,2}(4n + 1) = a_{2,2}(4n)` (`n ≥ 1`). -/
theorem termA_one_two_four_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    termA 1 2 (4 * n + 1) = termA 2 2 (4 * n) := (abc_equalities_four_mul hn).2.2.1.1.symm
/-- Recursion for `a_{2,1}(4n + 1)` (`n ≥ 1`). -/
theorem termA_two_one_four_mul_add_one {n : ℕ} (hn : 1 ≤ n) : termA 2 1 (4 * n + 1) =
    termA 1 1 (2 * n + 1) + termA 1 2 (2 * n) + termA 1 1 (2 * n + 2) + termA 2 2 (2 * n + 1) := by
  rw [termA_two_one_four_mul_add_one_eq_qsum hn, show 4 * n + 4 = 2 * (2 * n + 2) by omega,
    show 4 * n + 2 = 2 * (2 * n + 1) by omega, show 4 * n = 2 * (2 * n) by omega,
    q11A (by omega), q13A (by omega), q11A (by omega), q33A (by omega)]
/-- Recursion for `a_{2,2}(4n + 1)` (`n ≥ 1`). -/
theorem termA_two_two_four_mul_add_one {n : ℕ} (hn : 1 ≤ n) : termA 2 2 (4 * n + 1) =
    termA 1 2 (2 * n) + termA 1 2 (2 * n) + termA 2 2 (2 * n + 1) + termA 2 2 (2 * n + 1) := by
  rw [termA_two_two_four_mul_add_one_eq_qsum hn, show 4 * n + 2 = 2 * (2 * n + 1) by omega,
    show 4 * n = 2 * (2 * n) by omega, q13A (by omega), q33A (by omega)]

/-- Recursion `a_{1,1}(4n + 2) = a_{2,1}(4n + 1)` (`n ≥ 1`). -/
theorem termA_one_one_four_mul_add_two {n : ℕ} (hn : 1 ≤ n) :
    termA 1 1 (4 * n + 2) = termA 2 1 (4 * n + 1) := (abc_equalities_four_mul hn).2.2.2.2.1.1.symm
/-- Recursion for `a_{1,2}(4n + 2)` (`n ≥ 1`). -/
theorem termA_one_two_four_mul_add_two {n : ℕ} (hn : 1 ≤ n) : termA 1 2 (4 * n + 2) =
    termA 1 2 (2 * n) + termB 1 2 (2 * n + 1) + termA 2 2 (2 * n + 1) + termA 1 2 (2 * n + 2) := by
  rw [termA_one_two_four_mul_add_two_eq_qsum hn, show 4 * n + 4 = 2 * (2 * n + 2) by omega,
    show 4 * n + 2 = 2 * (2 * n + 1) by omega, show 4 * n = 2 * (2 * n) by omega,
    q13A (by omega), q13B (by omega), q33A (by omega), q13A (by omega)]
/-- Recursion for `a_{2,1}(4n + 2)` (`n ≥ 1`). -/
theorem termA_two_one_four_mul_add_two {n : ℕ} (hn : 1 ≤ n) : termA 2 1 (4 * n + 2) =
    termA 1 1 (2 * n + 1) + termA 1 2 (2 * n) + termA 2 1 (2 * n + 2) + termA 2 2 (2 * n + 1) := by
  rw [termA_two_one_four_mul_add_two_eq_qsum hn, show 4 * n + 4 = 2 * (2 * n + 2) by omega,
    show 4 * n + 2 = 2 * (2 * n + 1) by omega, show 4 * n = 2 * (2 * n) by omega,
    q11A (by omega), q13A (by omega), q31A (by omega), q33A (by omega)]
/-- Recursion for `a_{2,2}(4n + 2)` (`n ≥ 1`). -/
theorem termA_two_two_four_mul_add_two {n : ℕ} (hn : 1 ≤ n) : termA 2 2 (4 * n + 2) =
    termA 1 2 (2 * n) + termB 1 2 (2 * n + 1) + termA 2 2 (2 * n + 1) + termA 1 2 (2 * n + 2) := by
  rw [termA_two_two_four_mul_add_two_eq_qsum hn, show 4 * n + 4 = 2 * (2 * n + 2) by omega,
    show 4 * n + 2 = 2 * (2 * n + 1) by omega, show 4 * n = 2 * (2 * n) by omega,
    q13A (by omega), q13B (by omega), q33A (by omega), q13A (by omega)]

/-- Recursion for `a_{1,1}(4n + 3)` (`n ≥ 1`). -/
theorem termA_one_one_four_mul_add_three {n : ℕ} (hn : 1 ≤ n) : termA 1 1 (4 * n + 3) =
    termA 1 1 (2 * n + 1) + termB 1 2 (2 * n + 1) + termA 2 1 (2 * n + 2) +
      termA 1 2 (2 * n + 2) := by
  rw [termA_one_one_four_mul_add_three_eq_qsum hn, show 4 * n + 4 = 2 * (2 * n + 2) by omega,
    show 4 * n + 2 = 2 * (2 * n + 1) by omega, q11A (by omega), q13B (by omega),
    q31A (by omega), q13A (by omega)]
/-- Recursion `a_{1,2}(4n + 3) = a_{2,2}(4n + 2)` (`n ≥ 1`). -/
theorem termA_one_two_four_mul_add_three {n : ℕ} (hn : 1 ≤ n) :
    termA 1 2 (4 * n + 3) = termA 2 2 (4 * n + 2) :=
  (abc_equalities_four_mul hn).2.2.2.2.2.2.2.2.1.1.symm
/-- Recursion for `a_{2,1}(4n + 3)` (`n ≥ 1`). -/
theorem termA_two_one_four_mul_add_three {n : ℕ} (hn : 1 ≤ n) : termA 2 1 (4 * n + 3) =
    termA 1 1 (2 * n + 2) + termA 1 2 (2 * n + 2) + termA 2 1 (2 * n + 2) +
      termA 1 2 (2 * n + 2) := by
  rw [termA_two_one_four_mul_add_three_eq_qsum hn, show 4 * n + 4 = 2 * (2 * n + 2) by omega,
    q11A (by omega), q13A (by omega), q31A (by omega)]
/-- Recursion for `a_{2,2}(4n + 3)` (`n ≥ 1`). -/
theorem termA_two_two_four_mul_add_three {n : ℕ} (hn : 1 ≤ n) : termA 2 2 (4 * n + 3) =
    termA 2 2 (2 * n + 1) + termA 1 2 (2 * n + 2) + termA 2 2 (2 * n + 1) +
      termA 1 2 (2 * n + 2) := by
  rw [termA_two_two_four_mul_add_three_eq_qsum hn, show 4 * n + 4 = 2 * (2 * n + 2) by omega,
    show 4 * n + 2 = 2 * (2 * n + 1) by omega, q33A (by omega), q13A (by omega)]

/-- Complete 16-equation mod-4 recursion system for `termA` (`n ≥ 1`). -/
theorem recursion_system_A {n : ℕ} (hn : 1 ≤ n) :
    termA 1 1 (4 * n) =
      termA 1 1 (2 * n) + termA 1 2 (2 * n) + termA 2 1 (2 * n) + termA 2 2 (2 * n) ∧
    termA 1 2 (4 * n) =
      termA 1 2 (2 * n) + termA 1 2 (2 * n) + termA 1 2 (2 * n) + termA 1 2 (2 * n) ∧
    termA 2 1 (4 * n) =
      termA 2 1 (2 * n) + termA 1 2 (2 * n) + termA 2 1 (2 * n) + termA 1 2 (2 * n) ∧
    termA 2 2 (4 * n) =
      termA 1 2 (2 * n) + termA 1 2 (2 * n) + termA 1 2 (2 * n) + termA 1 2 (2 * n) ∧
    termA 1 1 (4 * n + 1) =
      termA 1 1 (2 * n + 1) + termA 1 2 (2 * n) + termA 1 1 (2 * n + 1) + termA 1 2 (2 * n) ∧
    termA 1 2 (4 * n + 1) = termA 2 2 (4 * n) ∧
    termA 2 1 (4 * n + 1) = termA 1 1 (2 * n + 1) + termA 1 2 (2 * n) +
      termA 1 1 (2 * n + 2) + termA 2 2 (2 * n + 1) ∧
    termA 2 2 (4 * n + 1) =
      termA 1 2 (2 * n) + termA 1 2 (2 * n) + termA 2 2 (2 * n + 1) + termA 2 2 (2 * n + 1) ∧
    termA 1 1 (4 * n + 2) = termA 2 1 (4 * n + 1) ∧
    termA 1 2 (4 * n + 2) = termA 1 2 (2 * n) + termB 1 2 (2 * n + 1) +
      termA 2 2 (2 * n + 1) + termA 1 2 (2 * n + 2) ∧
    termA 2 1 (4 * n + 2) = termA 1 1 (2 * n + 1) + termA 1 2 (2 * n) +
      termA 2 1 (2 * n + 2) + termA 2 2 (2 * n + 1) ∧
    termA 2 2 (4 * n + 2) = termA 1 2 (2 * n) + termB 1 2 (2 * n + 1) +
      termA 2 2 (2 * n + 1) + termA 1 2 (2 * n + 2) ∧
    termA 1 1 (4 * n + 3) = termA 1 1 (2 * n + 1) + termB 1 2 (2 * n + 1) +
      termA 2 1 (2 * n + 2) + termA 1 2 (2 * n + 2) ∧
    termA 1 2 (4 * n + 3) = termA 2 2 (4 * n + 2) ∧
    termA 2 1 (4 * n + 3) = termA 1 1 (2 * n + 2) + termA 1 2 (2 * n + 2) +
      termA 2 1 (2 * n + 2) + termA 1 2 (2 * n + 2) ∧
    termA 2 2 (4 * n + 3) = termA 2 2 (2 * n + 1) + termA 1 2 (2 * n + 2) +
      termA 2 2 (2 * n + 1) + termA 1 2 (2 * n + 2) :=
  ⟨termA_one_one_four_mul hn, termA_one_two_four_mul hn, termA_two_one_four_mul hn,
    termA_two_two_four_mul hn, termA_one_one_four_mul_add_one hn,
    termA_one_two_four_mul_add_one hn, termA_two_one_four_mul_add_one hn,
    termA_two_two_four_mul_add_one hn, termA_one_one_four_mul_add_two hn,
    termA_one_two_four_mul_add_two hn, termA_two_one_four_mul_add_two hn,
    termA_two_two_four_mul_add_two hn, termA_one_one_four_mul_add_three hn,
    termA_one_two_four_mul_add_three hn, termA_two_one_four_mul_add_three hn,
    termA_two_two_four_mul_add_three hn⟩

/-! ### 5. Mod-4 Recursion System B for `termB` -/

/-- Recursion for `b_{1,1}(4n)` (`n ≥ 1`). -/
theorem termB_one_one_four_mul {n : ℕ} (hn : 1 ≤ n) : termB 1 1 (4 * n) =
    termB 1 1 (2 * n) + termA 1 2 (2 * n) + termA 1 1 (2 * n + 1) + termA 1 2 (2 * n) := by
  rw [termB_one_one_four_mul_eq_qsum hn, show 4 * n + 2 = 2 * (2 * n + 1) by omega,
    show 4 * n = 2 * (2 * n) by omega, q11B (by omega), q13A (by omega), q11A (by omega)]
/-- Recursion `b_{1,2}(4n) = a_{1,2}(4n)` (`n ≥ 1`). -/
theorem termB_one_two_four_mul {n : ℕ} (hn : 1 ≤ n) :
    termB 1 2 (4 * n) = termA 1 2 (4 * n) := (abc_equalities_four_mul hn).1.symm
/-- Recursion `b_{2,1}(4n) = a_{1,1}(4n + 1)` (`n ≥ 1`). -/
theorem termB_two_one_four_mul {n : ℕ} (hn : 1 ≤ n) :
    termB 2 1 (4 * n) = termA 1 1 (4 * n + 1) := by
  have h := (abc_equalities_four_mul hn).2.2.2.1; omega
/-- Recursion `b_{2,2}(4n) = a_{2,2}(4n)` (`n ≥ 1`). -/
theorem termB_two_two_four_mul {n : ℕ} (hn : 1 ≤ n) :
    termB 2 2 (4 * n) = termA 2 2 (4 * n) := by
  have h := (abc_equalities_four_mul hn).2.2.1; omega

/-- Recursion `b_{1,1}(4n + 1) = a_{1,1}(4n + 1)` (`n ≥ 1`). -/
theorem termB_one_one_four_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    termB 1 1 (4 * n + 1) = termA 1 1 (4 * n + 1) := (abc_equalities_four_mul hn).2.2.2.1.1.symm
/-- Recursion for `b_{1,2}(4n + 1)` (`n ≥ 1`). -/
theorem termB_one_two_four_mul_add_one {n : ℕ} (hn : 1 ≤ n) : termB 1 2 (4 * n + 1) =
    termA 1 2 (2 * n) + termB 1 2 (2 * n + 1) + termA 1 2 (2 * n) + termB 1 2 (2 * n + 1) := by
  rw [termB_one_two_four_mul_add_one_eq_qsum hn, show 4 * n + 4 = 2 * (2 * n + 2) by omega,
    show 4 * n + 2 = 2 * (2 * n + 1) by omega, show 4 * n = 2 * (2 * n) by omega,
    q13A (by omega), q13B (by omega)]
/-- Recursion `b_{2,1}(4n + 1) = a_{2,1}(4n + 1)` (`n ≥ 1`). -/
theorem termB_two_one_four_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    termB 2 1 (4 * n + 1) = termA 2 1 (4 * n + 1) := by
  have h := (abc_equalities_four_mul hn).2.2.2.2.1; omega
/-- Recursion `b_{2,2}(4n + 1) = a_{1,2}(4n + 2)` (`n ≥ 1`). -/
theorem termB_two_two_four_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    termB 2 2 (4 * n + 1) = termA 1 2 (4 * n + 2) := by
  have h := (abc_equalities_four_mul hn).2.2.2.2.2.2.1; omega

/-- Recursion for `b_{1,1}(4n + 2)` (`n ≥ 1`). -/
theorem termB_one_one_four_mul_add_two {n : ℕ} (hn : 1 ≤ n) : termB 1 1 (4 * n + 2) =
    termA 1 1 (2 * n + 1) + termB 1 2 (2 * n + 1) + termA 1 1 (2 * n + 2) +
      termA 1 2 (2 * n + 2) := by
  rw [termB_one_one_four_mul_add_two_eq_qsum hn, show 4 * n + 4 = 2 * (2 * n + 2) by omega,
    show 4 * n + 2 = 2 * (2 * n + 1) by omega, q11A (by omega), q13B (by omega),
    q11A (by omega), q13A (by omega)]
/-- Recursion `b_{1,2}(4n + 2) = a_{1,2}(4n + 2)` (`n ≥ 1`). -/
theorem termB_one_two_four_mul_add_two {n : ℕ} (hn : 1 ≤ n) :
    termB 1 2 (4 * n + 2) = termA 1 2 (4 * n + 2) :=
  (abc_equalities_four_mul hn).2.2.2.2.2.2.1.1.symm
/-- Recursion `b_{2,1}(4n + 2) = a_{1,1}(4n + 3)` (`n ≥ 1`). -/
theorem termB_two_one_four_mul_add_two {n : ℕ} (hn : 1 ≤ n) :
    termB 2 1 (4 * n + 2) = termA 1 1 (4 * n + 3) := by
  have h := (abc_equalities_four_mul hn).2.2.2.2.2.2.2.2.2.1; omega
/-- Recursion `b_{2,2}(4n + 2) = a_{2,2}(4n + 2)` (`n ≥ 1`). -/
theorem termB_two_two_four_mul_add_two {n : ℕ} (hn : 1 ≤ n) :
    termB 2 2 (4 * n + 2) = termA 2 2 (4 * n + 2) := by
  have h := (abc_equalities_four_mul hn).2.2.2.2.2.2.2.2.1; omega

/-- Recursion `b_{1,1}(4n + 3) = a_{1,1}(4n + 3)` (`n ≥ 1`). -/
theorem termB_one_one_four_mul_add_three {n : ℕ} (hn : 1 ≤ n) :
    termB 1 1 (4 * n + 3) = termA 1 1 (4 * n + 3) :=
  (abc_equalities_four_mul hn).2.2.2.2.2.2.2.2.2.1.1.symm
/-- Recursion for `b_{1,2}(4n + 3)` (`n ≥ 1`). -/
theorem termB_one_two_four_mul_add_three {n : ℕ} (hn : 1 ≤ n) : termB 1 2 (4 * n + 3) =
    termB 1 2 (2 * n + 1) + termB 1 2 (2 * n + 1) + termA 1 2 (2 * n + 2) +
      termA 1 2 (2 * n + 2) := by
  rw [termB_one_two_four_mul_add_three_eq_qsum hn, show 4 * n + 4 = 2 * (2 * n + 2) by omega,
    show 4 * n + 2 = 2 * (2 * n + 1) by omega, q13B (by omega), q13A (by omega)]
/-- Recursion `b_{2,1}(4n + 3) = a_{2,1}(4n + 3)` (`n ≥ 1`). -/
theorem termB_two_one_four_mul_add_three {n : ℕ} (hn : 1 ≤ n) :
    termB 2 1 (4 * n + 3) = termA 2 1 (4 * n + 3) := by
  have h := (abc_equalities_four_mul hn).2.2.2.2.2.2.2.2.2.2.1; omega
/-- Recursion for `b_{2,2}(4n + 3)` (`n ≥ 1`). -/
theorem termB_two_two_four_mul_add_three {n : ℕ} (hn : 1 ≤ n) : termB 2 2 (4 * n + 3) =
    termA 1 2 (2 * n + 2) + termA 1 2 (2 * n + 2) + termA 1 2 (2 * n + 2) +
      termA 1 2 (2 * n + 2) := by
  rw [termB_two_two_four_mul_add_three_eq_qsum hn, show 4 * n + 4 = 2 * (2 * n + 2) by omega,
    q13A (by omega)]

/-- Complete 16-equation mod-4 recursion system for `termB` (`n ≥ 1`). -/
theorem recursion_system_B {n : ℕ} (hn : 1 ≤ n) :
    termB 1 1 (4 * n) =
      termB 1 1 (2 * n) + termA 1 2 (2 * n) + termA 1 1 (2 * n + 1) + termA 1 2 (2 * n) ∧
    termB 1 2 (4 * n) = termA 1 2 (4 * n) ∧
    termB 2 1 (4 * n) = termA 1 1 (4 * n + 1) ∧
    termB 2 2 (4 * n) = termA 2 2 (4 * n) ∧
    termB 1 1 (4 * n + 1) = termA 1 1 (4 * n + 1) ∧
    termB 1 2 (4 * n + 1) =
      termA 1 2 (2 * n) + termB 1 2 (2 * n + 1) + termA 1 2 (2 * n) + termB 1 2 (2 * n + 1) ∧
    termB 2 1 (4 * n + 1) = termA 2 1 (4 * n + 1) ∧
    termB 2 2 (4 * n + 1) = termA 1 2 (4 * n + 2) ∧
    termB 1 1 (4 * n + 2) = termA 1 1 (2 * n + 1) + termB 1 2 (2 * n + 1) +
      termA 1 1 (2 * n + 2) + termA 1 2 (2 * n + 2) ∧
    termB 1 2 (4 * n + 2) = termA 1 2 (4 * n + 2) ∧
    termB 2 1 (4 * n + 2) = termA 1 1 (4 * n + 3) ∧
    termB 2 2 (4 * n + 2) = termA 2 2 (4 * n + 2) ∧
    termB 1 1 (4 * n + 3) = termA 1 1 (4 * n + 3) ∧
    termB 1 2 (4 * n + 3) = termB 1 2 (2 * n + 1) + termB 1 2 (2 * n + 1) +
      termA 1 2 (2 * n + 2) + termA 1 2 (2 * n + 2) ∧
    termB 2 1 (4 * n + 3) = termA 2 1 (4 * n + 3) ∧
    termB 2 2 (4 * n + 3) = termA 1 2 (2 * n + 2) + termA 1 2 (2 * n + 2) +
      termA 1 2 (2 * n + 2) + termA 1 2 (2 * n + 2) :=
  ⟨termB_one_one_four_mul hn, termB_one_two_four_mul hn, termB_two_one_four_mul hn,
    termB_two_two_four_mul hn, termB_one_one_four_mul_add_one hn,
    termB_one_two_four_mul_add_one hn, termB_two_one_four_mul_add_one hn,
    termB_two_two_four_mul_add_one hn, termB_one_one_four_mul_add_two hn,
    termB_one_two_four_mul_add_two hn, termB_two_one_four_mul_add_two hn,
    termB_two_two_four_mul_add_two hn, termB_one_one_four_mul_add_three hn,
    termB_one_two_four_mul_add_three hn, termB_two_one_four_mul_add_three hn,
    termB_two_two_four_mul_add_three hn⟩

end Papers.arxiv_2409_03068
