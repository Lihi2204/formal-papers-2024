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

public import Papers.arxiv_2409_03068.PhaseCounts
import Mathlib.Tactic.FinCases

/-!
# One-Dimensional Level-2 Window Shift and Trim Cardinality Rules

This module proves the ten exact one-dimensional row and column window-modification cardinality
identities on the level-2 phase-split subpattern sets `patternsQijT` for the 2-dimensional
paperfolding supertile limit `infT` in Lean under standard Lean axioms. Each identity shows that
dropping a single top, bottom, left, or right boundary line from an `(m + 1) × n` or
`m × (n + 1)` level-2 window defines a bijection onto the resulting `m × n` level-2 window: six
rules follow from single-letter cell determination inside `mu2`, while four cross-block rules use
exact two-cell lookup functions verified over the `76`-element `2 × 2` plateau `codesT5`.

## Main declarations

* `Papers.«arxiv-2409.03068».card_patternsQijT_one_row_succ`,
  `Papers.«arxiv-2409.03068».card_patternsQijT_two_row_succ`,
  `Papers.«arxiv-2409.03068».card_patternsQijT_three_row_succ`
* `Papers.«arxiv-2409.03068».card_patternsQijT_row_succ_of_mod_eq_one`,
  `Papers.«arxiv-2409.03068».card_patternsQijT_row_succ_of_mod_eq_two`
* `Papers.«arxiv-2409.03068».card_patternsQijT_two_col_succ`,
  `Papers.«arxiv-2409.03068».card_patternsQijT_three_col_succ`
* `Papers.«arxiv-2409.03068».card_patternsQijT_col_succ_of_mod_eq_one`,
  `Papers.«arxiv-2409.03068».card_patternsQijT_col_succ_of_mod_eq_two`,
  `Papers.«arxiv-2409.03068».card_patternsQijT_col_succ_of_mod_eq_three`

## Source correspondence

* Section 5 (`\label{sec:recursions}`), Figures 14--36
  (`\label{fig:reca110}`--`\label{fig:recc223}`) and equations
  `\label{eq:reca110}`--`\label{eq:recc223}` (`arXiv:2409.03068v1`).
-/

public section

namespace Papers.arxiv_2409_03068

/-! ### 1. Index Congruence and `2 × 2` Cross-Block Cell Recovery -/

private theorem pattern_entry_congr {α : Type*} {R C : ℕ} (X : Pattern α R C)
    {r₁ r₂ : Fin R} {c₁ c₂ : Fin C} (hr : r₁.1 = r₂.1) (hc : c₁.1 = c₂.1) :
    X r₁ c₁ = X r₂ c₂ := by
  rw [Fin.ext hr, Fin.ext hc]

private theorem pattern_entry_eq {α : Type*} {R C : ℕ} {X Y : Pattern α R C}
    {r₁ r₂ : Fin R} {c₁ c₂ : Fin C} (hr : r₁.1 = r₂.1) (hc : c₁.1 = c₂.1)
    (h : X r₂ c₂ = Y r₂ c₂) : X r₁ c₁ = Y r₁ c₁ := by
  rwa [Fin.ext hr, Fin.ext hc]

private theorem mu2_entry_congr {R C : ℕ} (X : Pattern LetterA R C)
    {br₁ br₂ : Fin R} {bc₁ bc₂ : Fin C} {lr₁ lr₂ lc₁ lc₂ : Fin 4}
    (hbr : br₁.1 = br₂.1) (hbc : bc₁.1 = bc₂.1) (hlr : lr₁.1 = lr₂.1) (hlc : lc₁.1 = lc₂.1) :
    mu2 (X br₁ bc₁) lr₁ lc₁ = mu2 (X br₂ bc₂) lr₂ lc₂ := by
  rw [Fin.ext hbr, Fin.ext hbc, Fin.ext hlr, Fin.ext hlc]

private theorem mu2_entry_eq {R C : ℕ} {X Y : Pattern LetterA R C}
    {br₁ br₂ : Fin R} {bc₁ bc₂ : Fin C} {lr₁ lr₂ lc₁ lc₂ : Fin 4}
    (hbr : br₁.1 = br₂.1) (hbc : bc₁.1 = bc₂.1) (hlr : lr₁.1 = lr₂.1) (hlc : lc₁.1 = lc₂.1)
    (h : mu2 (X br₂ bc₂) lr₂ lc₂ = mu2 (Y br₂ bc₂) lr₂ lc₂) :
    mu2 (X br₁ bc₁) lr₁ lc₁ = mu2 (Y br₁ bc₁) lr₁ lc₁ := by
  rwa [Fin.ext hbr, Fin.ext hbc, Fin.ext hlr, Fin.ext hlc]

private theorem mu2Subst_subpattern_two_apply {R C : ℕ} (x : Pattern LetterA R C)
    (br bc : ℕ) (hbr : br + 2 ≤ R) (hbc : bc + 2 ≤ C) (u v : Fin 8) :
    mu2Subst (x.subpattern br bc 2 2 hbr hbc) u v =
      mu2Subst x ⟨4 * br + u.1, by have := u.2; omega⟩
        ⟨4 * bc + v.1, by have := v.2; omega⟩ := by
  simp only [mu2Subst_apply, Pattern.subpattern_apply]
  exact mu2_entry_congr x (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega)

private def recoverRow1 : LetterA → LetterA → LetterA
  | .B, .G | .B, .O => .H
  | .B, .H | .B, .P => .G
  | .E, .K => .L
  | .E, .L => .K
  | .J, .G | .J, .O => .P
  | .J, .H | .J, .P => .O
  | .M, .C => .D
  | _, _ => .C

private def recoverRow5 : LetterA → LetterA → LetterA
  | .C, _ => .D
  | .D, _ => .C
  | .G, .A | .O, .A => .H
  | .G, .I | .O, .I => .P
  | .H, .A | .P, .A => .G
  | .H, .I | .P, .I => .O
  | .K, _ => .L
  | _, _ => .K

private def recoverCol2 : LetterA → LetterA → LetterA
  | .C, .G | .C, .H | .K, .G => .O
  | .C, .O | .C, .P | .K, .O => .G
  | .D, .G | .D, .H | .L, .H => .P
  | .D, .O | .D, .P | .L, .P => .H
  | .E, .B => .J
  | .E, .J => .B
  | .N, .A => .I
  | _, _ => .A

private def recoverCol6 : LetterA → LetterA → LetterA
  | .A, _ => .I
  | .I, _ => .A
  | .B, _ => .J
  | .J, _ => .B
  | .G, .L | .H, .C | .H, .L => .P
  | .G, _ | .H, _ => .O
  | .O, .L | .P, .C | .P, .L => .H
  | _, _ => .G

private def checkRow1Code (k : ℕ) : Bool :=
  let g := mu2Subst (decodeA2x2 k)
  decide (recoverRow1 (g 2 0) (g 5 0) = g 1 0) &&
    decide (recoverRow1 (g 2 1) (g 5 1) = g 1 1) &&
    decide (recoverRow1 (g 2 2) (g 5 2) = g 1 2) &&
    decide (recoverRow1 (g 2 3) (g 5 3) = g 1 3)

private def checkRow5Code (k : ℕ) : Bool :=
  let g := mu2Subst (decodeA2x2 k)
  decide (recoverRow5 (g 1 0) (g 4 0) = g 5 0) &&
    decide (recoverRow5 (g 1 1) (g 4 1) = g 5 1) &&
    decide (recoverRow5 (g 1 2) (g 4 2) = g 5 2) &&
    decide (recoverRow5 (g 1 3) (g 4 3) = g 5 3)

private def checkCol2Code (k : ℕ) : Bool :=
  let g := mu2Subst (decodeA2x2 k)
  decide (recoverCol2 (g 0 3) (g 0 6) = g 0 2) &&
    decide (recoverCol2 (g 1 3) (g 1 6) = g 1 2) &&
    decide (recoverCol2 (g 2 3) (g 2 6) = g 2 2) &&
    decide (recoverCol2 (g 3 3) (g 3 6) = g 3 2)

private def checkCol6Code (k : ℕ) : Bool :=
  let g := mu2Subst (decodeA2x2 k)
  decide (recoverCol6 (g 0 2) (g 0 5) = g 0 6) &&
    decide (recoverCol6 (g 1 2) (g 1 5) = g 1 6) &&
    decide (recoverCol6 (g 2 2) (g 2 5) = g 2 6) &&
    decide (recoverCol6 (g 3 2) (g 3 5) = g 3 6)

private theorem checkRow1_codesT5 : codesT5.all checkRow1Code = true := by decide
private theorem checkRow5_codesT5 : codesT5.all checkRow5Code = true := by decide
private theorem checkCol2_codesT5 : codesT5.all checkCol2Code = true := by decide
private theorem checkCol6_codesT5 : codesT5.all checkCol6Code = true := by decide

private theorem recoverRow1_mu2Subst {y : Pattern LetterA 2 2} (hy : y ∈ patternsInfT 2 2)
    (c : Fin 4) :
    recoverRow1 (mu2Subst y 2 ⟨c.1, by omega⟩) (mu2Subst y 5 ⟨c.1, by omega⟩) =
      mu2Subst y 1 ⟨c.1, by omega⟩ := by
  have h := List.all_eq_true.mp checkRow1_codesT5 (encodeA2x2 y)
    (mem_patternsInfT_two_two_iff_encode_mem_codesT5.mp hy)
  dsimp only [checkRow1Code] at h
  rw [decodeA2x2_encodeA2x2] at h
  rcases by simpa only [Bool.and_eq_true, decide_eq_true_eq] using h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  fin_cases c <;> assumption

private theorem recoverRow5_mu2Subst {y : Pattern LetterA 2 2} (hy : y ∈ patternsInfT 2 2)
    (c : Fin 4) :
    recoverRow5 (mu2Subst y 1 ⟨c.1, by omega⟩) (mu2Subst y 4 ⟨c.1, by omega⟩) =
      mu2Subst y 5 ⟨c.1, by omega⟩ := by
  have h := List.all_eq_true.mp checkRow5_codesT5 (encodeA2x2 y)
    (mem_patternsInfT_two_two_iff_encode_mem_codesT5.mp hy)
  dsimp only [checkRow5Code] at h
  rw [decodeA2x2_encodeA2x2] at h
  rcases by simpa only [Bool.and_eq_true, decide_eq_true_eq] using h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  fin_cases c <;> assumption

private theorem recoverCol2_mu2Subst {y : Pattern LetterA 2 2} (hy : y ∈ patternsInfT 2 2)
    (r : Fin 4) :
    recoverCol2 (mu2Subst y ⟨r.1, by omega⟩ 3) (mu2Subst y ⟨r.1, by omega⟩ 6) =
      mu2Subst y ⟨r.1, by omega⟩ 2 := by
  have h := List.all_eq_true.mp checkCol2_codesT5 (encodeA2x2 y)
    (mem_patternsInfT_two_two_iff_encode_mem_codesT5.mp hy)
  dsimp only [checkCol2Code] at h
  rw [decodeA2x2_encodeA2x2] at h
  rcases by simpa only [Bool.and_eq_true, decide_eq_true_eq] using h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  fin_cases r <;> assumption

private theorem recoverCol6_mu2Subst {y : Pattern LetterA 2 2} (hy : y ∈ patternsInfT 2 2)
    (r : Fin 4) :
    recoverCol6 (mu2Subst y ⟨r.1, by omega⟩ 2) (mu2Subst y ⟨r.1, by omega⟩ 5) =
      mu2Subst y ⟨r.1, by omega⟩ 6 := by
  have h := List.all_eq_true.mp checkCol6_codesT5 (encodeA2x2 y)
    (mem_patternsInfT_two_two_iff_encode_mem_codesT5.mp hy)
  dsimp only [checkCol6Code] at h
  rw [decodeA2x2_encodeA2x2] at h
  rcases by simpa only [Bool.and_eq_true, decide_eq_true_eq] using h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  fin_cases r <;> assumption

private theorem mu2Subst_row_one_eq_of_two_five {y₁ y₂ : Pattern LetterA 2 2}
    (hy₁ : y₁ ∈ patternsInfT 2 2) (hy₂ : y₂ ∈ patternsInfT 2 2) (c : Fin 4)
    (h2 : mu2Subst y₁ 2 ⟨c.1, by omega⟩ = mu2Subst y₂ 2 ⟨c.1, by omega⟩)
    (h5 : mu2Subst y₁ 5 ⟨c.1, by omega⟩ = mu2Subst y₂ 5 ⟨c.1, by omega⟩) :
    mu2Subst y₁ 1 ⟨c.1, by omega⟩ = mu2Subst y₂ 1 ⟨c.1, by omega⟩ := by
  rw [← recoverRow1_mu2Subst hy₁ c, ← recoverRow1_mu2Subst hy₂ c, h2, h5]

private theorem mu2Subst_row_five_eq_of_one_four {y₁ y₂ : Pattern LetterA 2 2}
    (hy₁ : y₁ ∈ patternsInfT 2 2) (hy₂ : y₂ ∈ patternsInfT 2 2) (c : Fin 4)
    (h1 : mu2Subst y₁ 1 ⟨c.1, by omega⟩ = mu2Subst y₂ 1 ⟨c.1, by omega⟩)
    (h4 : mu2Subst y₁ 4 ⟨c.1, by omega⟩ = mu2Subst y₂ 4 ⟨c.1, by omega⟩) :
    mu2Subst y₁ 5 ⟨c.1, by omega⟩ = mu2Subst y₂ 5 ⟨c.1, by omega⟩ := by
  rw [← recoverRow5_mu2Subst hy₁ c, ← recoverRow5_mu2Subst hy₂ c, h1, h4]

private theorem mu2Subst_col_two_eq_of_three_six {y₁ y₂ : Pattern LetterA 2 2}
    (hy₁ : y₁ ∈ patternsInfT 2 2) (hy₂ : y₂ ∈ patternsInfT 2 2) (r : Fin 4)
    (h3 : mu2Subst y₁ ⟨r.1, by omega⟩ 3 = mu2Subst y₂ ⟨r.1, by omega⟩ 3)
    (h6 : mu2Subst y₁ ⟨r.1, by omega⟩ 6 = mu2Subst y₂ ⟨r.1, by omega⟩ 6) :
    mu2Subst y₁ ⟨r.1, by omega⟩ 2 = mu2Subst y₂ ⟨r.1, by omega⟩ 2 := by
  rw [← recoverCol2_mu2Subst hy₁ r, ← recoverCol2_mu2Subst hy₂ r, h3, h6]

private theorem mu2Subst_col_six_eq_of_two_five {y₁ y₂ : Pattern LetterA 2 2}
    (hy₁ : y₁ ∈ patternsInfT 2 2) (hy₂ : y₂ ∈ patternsInfT 2 2) (r : Fin 4)
    (h2 : mu2Subst y₁ ⟨r.1, by omega⟩ 2 = mu2Subst y₂ ⟨r.1, by omega⟩ 2)
    (h5 : mu2Subst y₁ ⟨r.1, by omega⟩ 5 = mu2Subst y₂ ⟨r.1, by omega⟩ 5) :
    mu2Subst y₁ ⟨r.1, by omega⟩ 6 = mu2Subst y₂ ⟨r.1, by omega⟩ 6 := by
  rw [← recoverCol6_mu2Subst hy₁ r, ← recoverCol6_mu2Subst hy₂ r, h2, h5]

/-! ### 2. Boundary-Line Restriction Bijection Skeletons on `patternsQijT` -/

private theorem card_patternsQijT_subpattern_bij
    {i₁ j₁ m₁ n₁ i₂ j₂ m₂ n₂ r₀ c₀ : ℕ}
    (hm₁ : 1 ≤ m₁) (hn₁ : 1 ≤ n₁) (hm₂ : 1 ≤ m₂) (hn₂ : 1 ≤ n₂)
    (hm_le : m₁ ≤ m₂ + 1) (hn_le : n₁ ≤ n₂ + 1)
    (hr₀ : r₀ + m₂ ≤ m₁) (hc₀ : c₀ + n₂ ≤ n₁)
    (hr_off : (i₁ - 1) % 4 + r₀ = (i₂ - 1) % 4)
    (hc_off : (j₁ - 1) % 4 + c₀ = (j₂ - 1) % 4)
    (hinj : ∀ {x₁ x₂ : Pattern LetterA (m₂ + 3) (n₂ + 3)},
      x₁ ∈ patternsInfT (m₂ + 3) (n₂ + 3) → x₂ ∈ patternsInfT (m₂ + 3) (n₂ + 3) →
      (∀ (r : Fin m₂) (c : Fin n₂),
        mu2Subst x₁ ⟨(i₁ - 1) % 4 + r₀ + r.1, by have := r.2; omega⟩
          ⟨(j₁ - 1) % 4 + c₀ + c.1, by have := c.2; omega⟩ =
        mu2Subst x₂ ⟨(i₁ - 1) % 4 + r₀ + r.1, by have := r.2; omega⟩
          ⟨(j₁ - 1) % 4 + c₀ + c.1, by have := c.2; omega⟩) →
      ∀ (r : Fin m₁) (c : Fin n₁),
        mu2Subst x₁ ⟨(i₁ - 1) % 4 + r.1, by have := r.2; omega⟩
          ⟨(j₁ - 1) % 4 + c.1, by have := c.2; omega⟩ =
        mu2Subst x₂ ⟨(i₁ - 1) % 4 + r.1, by have := r.2; omega⟩
          ⟨(j₁ - 1) % 4 + c.1, by have := c.2; omega⟩) :
    (patternsQijT i₁ j₁ m₁ n₁).card = (patternsQijT i₂ j₂ m₂ n₂).card := by
  let drop : Pattern LetterA m₁ n₁ → Pattern LetterA m₂ n₂ :=
    fun p ↦ p.subpattern r₀ c₀ m₂ n₂ hr₀ hc₀
  have hQ₁ := patternsQijT_eq_image_of_le (i := i₁) (j := j₁) (m := m₁) (n := n₁)
    (m' := m₂ + 3) (n' := n₂ + 3) hm₁ hn₁ (by omega) (by omega)
  have hQ₂ := patternsQijT_eq_image_of_le (i := i₂) (j := j₂) (m := m₂) (n := n₂)
    (m' := m₂ + 3) (n' := n₂ + 3) hm₂ hn₂ (by omega) (by omega)
  have himg : (patternsQijT i₁ j₁ m₁ n₁).image drop = patternsQijT i₂ j₂ m₂ n₂ := by
    rw [hQ₁, hQ₂, Finset.image_image]
    refine Finset.image_congr fun x _ ↦ ?_
    dsimp only [Function.comp_apply, drop]
    rw [Pattern.subpattern_subpattern]
    ext r c
    simp only [Pattern.subpattern_apply]
    exact pattern_entry_congr (mu2Subst x) (by dsimp only; omega) (by dsimp only; omega)
  rw [← himg]
  symm
  refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hp_eq ↦ ?_
  rw [Finset.mem_coe, hQ₁, Finset.mem_image] at hp₁ hp₂
  obtain ⟨x₁, hx₁, rfl⟩ := hp₁
  obtain ⟨x₂, hx₂, rfl⟩ := hp₂
  have hagree : ∀ (r : Fin m₂) (c : Fin n₂),
      mu2Subst x₁ ⟨(i₁ - 1) % 4 + r₀ + r.1, by have := r.2; omega⟩
        ⟨(j₁ - 1) % 4 + c₀ + c.1, by have := c.2; omega⟩ =
      mu2Subst x₂ ⟨(i₁ - 1) % 4 + r₀ + r.1, by have := r.2; omega⟩
        ⟨(j₁ - 1) % 4 + c₀ + c.1, by have := c.2; omega⟩ := by
    intro r c
    have hrc := congr_fun₂ (congr_arg Pattern.entry hp_eq) r c
    dsimp only [drop] at hrc
    simp only [Pattern.subpattern_apply] at hrc
    exact pattern_entry_eq (by dsimp only; omega) (by dsimp only; omega) hrc
  ext r c
  simp only [Pattern.subpattern_apply]
  exact hinj hx₁ hx₂ hagree r c

private theorem card_patternsQijT_dropTopRow {i i' j m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hi : (i - 1) % 4 + 1 = (i' - 1) % 4)
    (hdet : ∀ {x₁ x₂ : Pattern LetterA (m + 3) (n + 3)},
      x₁ ∈ patternsInfT (m + 3) (n + 3) → x₂ ∈ patternsInfT (m + 3) (n + 3) →
      (∀ (r : Fin m) (c : Fin n),
        mu2Subst x₁ ⟨(i - 1) % 4 + 1 + r.1, by have := r.2; omega⟩
          ⟨(j - 1) % 4 + c.1, by have := c.2; omega⟩ =
        mu2Subst x₂ ⟨(i - 1) % 4 + 1 + r.1, by have := r.2; omega⟩
          ⟨(j - 1) % 4 + c.1, by have := c.2; omega⟩) →
      ∀ c : Fin n,
        mu2Subst x₁ ⟨(i - 1) % 4, by omega⟩ ⟨(j - 1) % 4 + c.1, by have := c.2; omega⟩ =
        mu2Subst x₂ ⟨(i - 1) % 4, by omega⟩ ⟨(j - 1) % 4 + c.1, by have := c.2; omega⟩) :
    (patternsQijT i j (m + 1) n).card = (patternsQijT i' j m n).card := by
  refine card_patternsQijT_subpattern_bij (r₀ := 1) (c₀ := 0)
    (by omega) hn hm hn (by omega) (by omega) (by omega) (by omega) hi (by omega)
    fun hx₁ hx₂ hagree r c ↦ ?_
  rcases Nat.eq_zero_or_pos r.1 with hr0 | hr_pos
  · exact pattern_entry_eq (by dsimp only; omega) rfl (hdet hx₁ hx₂ hagree c)
  · exact pattern_entry_eq (by dsimp only; omega) rfl (hagree ⟨r.1 - 1, by have := r.2; omega⟩ c)

private theorem card_patternsQijT_dropBotRow {i j m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hdet : ∀ {x₁ x₂ : Pattern LetterA (m + 3) (n + 3)},
      x₁ ∈ patternsInfT (m + 3) (n + 3) → x₂ ∈ patternsInfT (m + 3) (n + 3) →
      (∀ (r : Fin m) (c : Fin n),
        mu2Subst x₁ ⟨(i - 1) % 4 + r.1, by have := r.2; omega⟩
          ⟨(j - 1) % 4 + c.1, by have := c.2; omega⟩ =
        mu2Subst x₂ ⟨(i - 1) % 4 + r.1, by have := r.2; omega⟩
          ⟨(j - 1) % 4 + c.1, by have := c.2; omega⟩) →
      ∀ c : Fin n,
        mu2Subst x₁ ⟨(i - 1) % 4 + m, by omega⟩ ⟨(j - 1) % 4 + c.1, by have := c.2; omega⟩ =
        mu2Subst x₂ ⟨(i - 1) % 4 + m, by omega⟩ ⟨(j - 1) % 4 + c.1, by have := c.2; omega⟩) :
    (patternsQijT i j (m + 1) n).card = (patternsQijT i j m n).card := by
  refine card_patternsQijT_subpattern_bij (r₀ := 0) (c₀ := 0)
    (by omega) hn hm hn (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    fun hx₁ hx₂ hagree r c ↦ ?_
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ r.2) with hr_lt | hr_eq
  · exact hagree ⟨r.1, hr_lt⟩ c
  · exact pattern_entry_eq (by dsimp only; omega) rfl (hdet hx₁ hx₂ hagree c)

private theorem card_patternsQijT_dropLeftCol {i j j' m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hj : (j - 1) % 4 + 1 = (j' - 1) % 4)
    (hdet : ∀ {x₁ x₂ : Pattern LetterA (m + 3) (n + 3)},
      x₁ ∈ patternsInfT (m + 3) (n + 3) → x₂ ∈ patternsInfT (m + 3) (n + 3) →
      (∀ (r : Fin m) (c : Fin n),
        mu2Subst x₁ ⟨(i - 1) % 4 + r.1, by have := r.2; omega⟩
          ⟨(j - 1) % 4 + 1 + c.1, by have := c.2; omega⟩ =
        mu2Subst x₂ ⟨(i - 1) % 4 + r.1, by have := r.2; omega⟩
          ⟨(j - 1) % 4 + 1 + c.1, by have := c.2; omega⟩) →
      ∀ r : Fin m,
        mu2Subst x₁ ⟨(i - 1) % 4 + r.1, by have := r.2; omega⟩ ⟨(j - 1) % 4, by omega⟩ =
        mu2Subst x₂ ⟨(i - 1) % 4 + r.1, by have := r.2; omega⟩ ⟨(j - 1) % 4, by omega⟩) :
    (patternsQijT i j m (n + 1)).card = (patternsQijT i j' m n).card := by
  refine card_patternsQijT_subpattern_bij (r₀ := 0) (c₀ := 1)
    hm (by omega) hm hn (by omega) (by omega) (by omega) (by omega) (by omega) hj
    fun hx₁ hx₂ hagree r c ↦ ?_
  rcases Nat.eq_zero_or_pos c.1 with hc0 | hc_pos
  · exact pattern_entry_eq rfl (by dsimp only; omega) (hdet hx₁ hx₂ hagree r)
  · exact pattern_entry_eq rfl (by dsimp only; omega) (hagree r ⟨c.1 - 1, by have := c.2; omega⟩)

private theorem card_patternsQijT_dropRightCol {i j m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hdet : ∀ {x₁ x₂ : Pattern LetterA (m + 3) (n + 3)},
      x₁ ∈ patternsInfT (m + 3) (n + 3) → x₂ ∈ patternsInfT (m + 3) (n + 3) →
      (∀ (r : Fin m) (c : Fin n),
        mu2Subst x₁ ⟨(i - 1) % 4 + r.1, by have := r.2; omega⟩
          ⟨(j - 1) % 4 + c.1, by have := c.2; omega⟩ =
        mu2Subst x₂ ⟨(i - 1) % 4 + r.1, by have := r.2; omega⟩
          ⟨(j - 1) % 4 + c.1, by have := c.2; omega⟩) →
      ∀ r : Fin m,
        mu2Subst x₁ ⟨(i - 1) % 4 + r.1, by have := r.2; omega⟩ ⟨(j - 1) % 4 + n, by omega⟩ =
        mu2Subst x₂ ⟨(i - 1) % 4 + r.1, by have := r.2; omega⟩ ⟨(j - 1) % 4 + n, by omega⟩) :
    (patternsQijT i j m (n + 1)).card = (patternsQijT i j m n).card := by
  refine card_patternsQijT_subpattern_bij (r₀ := 0) (c₀ := 0)
    hm (by omega) hm hn (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    fun hx₁ hx₂ hagree r c ↦ ?_
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ c.2) with hc_lt | hc_eq
  · exact hagree r ⟨c.1, hc_lt⟩
  · exact pattern_entry_eq rfl (by dsimp only; omega) (hdet hx₁ hx₂ hagree r)

/-! ### 3. Ten Exact 1D Row and Column `patternsQijT` Cardinality Identities -/

/-- Dropping the top row of any `(m + 1) × n` pattern in `patternsQijT 1 j (m + 1) n`
(`m, n ≥ 1`) is a bijection onto `patternsQijT 2 j m n`. -/
theorem card_patternsQijT_one_row_succ {j m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (patternsQijT 1 j (m + 1) n).card = (patternsQijT 2 j m n).card := by
  refine card_patternsQijT_dropTopRow hm hn rfl fun _ _ hagree c ↦ ?_
  have h0 := hagree ⟨0, hm⟩ c
  simp only [mu2Subst_apply] at h0 ⊢
  exact mu2_row_zero_eq_of_row_one_eq h0

/-- Dropping the top row of any `(m + 1) × n` pattern in `patternsQijT 2 j (m + 1) n` (`m ≥ 4`,
`n ≥ 1`) is a bijection onto `patternsQijT 3 j m n`. -/
theorem card_patternsQijT_two_row_succ {j m n : ℕ} (hm : 4 ≤ m) (hn : 1 ≤ n) :
    (patternsQijT 2 j (m + 1) n).card = (patternsQijT 3 j m n).card := by
  refine card_patternsQijT_dropTopRow (by omega) hn rfl fun {x₁ x₂} hx₁ hx₂ hagree c ↦ ?_
  let bc := ((j - 1) % 4 + c.1) / 4
  let rem : Fin 4 := ⟨((j - 1) % 4 + c.1) % 4, by omega⟩
  have hbc : bc + 2 ≤ n + 3 := by dsimp [bc]; have := c.2; omega
  have hy₁ := subpattern_mem_patternsInfT (m := 2) (n := 2) hx₁ 0 bc (by omega) hbc
  have hy₂ := subpattern_mem_patternsInfT (m := 2) (n := 2) hx₂ 0 bc (by omega) hbc
  have h2 : mu2Subst (x₁.subpattern 0 bc 2 2 (by omega) hbc) 2 ⟨rem.1, by omega⟩ =
      mu2Subst (x₂.subpattern 0 bc 2 2 (by omega) hbc) 2 ⟨rem.1, by omega⟩ := by
    rw [mu2Subst_subpattern_two_apply, mu2Subst_subpattern_two_apply]
    exact pattern_entry_eq (by dsimp only; omega) (by dsimp only [bc, rem]; omega)
      (hagree ⟨0, by omega⟩ c)
  have h5 : mu2Subst (x₁.subpattern 0 bc 2 2 (by omega) hbc) 5 ⟨rem.1, by omega⟩ =
      mu2Subst (x₂.subpattern 0 bc 2 2 (by omega) hbc) 5 ⟨rem.1, by omega⟩ := by
    rw [mu2Subst_subpattern_two_apply, mu2Subst_subpattern_two_apply]
    exact pattern_entry_eq (by dsimp only; omega) (by dsimp only [bc, rem]; omega)
      (hagree ⟨3, by omega⟩ c)
  have h1 := mu2Subst_row_one_eq_of_two_five hy₁ hy₂ rem h2 h5
  rw [mu2Subst_subpattern_two_apply, mu2Subst_subpattern_two_apply] at h1
  exact pattern_entry_eq (by dsimp only; omega) (by dsimp only [bc, rem]; omega) h1

/-- Dropping the top row of any `(m + 1) × n` pattern in `patternsQijT 3 j (m + 1) n`
(`m, n ≥ 1`) is a bijection onto `patternsQijT 4 j m n`. -/
theorem card_patternsQijT_three_row_succ {j m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (patternsQijT 3 j (m + 1) n).card = (patternsQijT 4 j m n).card := by
  refine card_patternsQijT_dropTopRow hm hn rfl fun _ _ hagree c ↦ ?_
  have h0 := hagree ⟨0, hm⟩ c
  simp only [mu2Subst_apply] at h0 ⊢
  exact mu2_row_two_eq_of_row_three_eq h0

/-- Dropping the bottom row of any `(m + 1) × n` pattern in `patternsQijT i j (m + 1) n`
(`m ≥ 4`, `n ≥ 1`) when `((i - 1) % 4 + m) % 4 = 1` is a bijection onto `patternsQijT i j m n`. -/
theorem card_patternsQijT_row_succ_of_mod_eq_one {i j m n : ℕ}
    (hm : 4 ≤ m) (hn : 1 ≤ n) (hmod : ((i - 1) % 4 + m) % 4 = 1) :
    (patternsQijT i j (m + 1) n).card = (patternsQijT i j m n).card := by
  refine card_patternsQijT_dropBotRow (by omega) hn fun {x₁ x₂} hx₁ hx₂ hagree c ↦ ?_
  let br := ((i - 1) % 4 + m) / 4 - 1
  let bc := ((j - 1) % 4 + c.1) / 4
  let rem : Fin 4 := ⟨((j - 1) % 4 + c.1) % 4, by omega⟩
  have hbr : br + 2 ≤ m + 3 := by dsimp [br]; omega
  have hbc : bc + 2 ≤ n + 3 := by dsimp [bc]; have := c.2; omega
  have hy₁ := subpattern_mem_patternsInfT (m := 2) (n := 2) hx₁ br bc hbr hbc
  have hy₂ := subpattern_mem_patternsInfT (m := 2) (n := 2) hx₂ br bc hbr hbc
  have h1 : mu2Subst (x₁.subpattern br bc 2 2 hbr hbc) 1 ⟨rem.1, by omega⟩ =
      mu2Subst (x₂.subpattern br bc 2 2 hbr hbc) 1 ⟨rem.1, by omega⟩ := by
    rw [mu2Subst_subpattern_two_apply, mu2Subst_subpattern_two_apply]
    exact pattern_entry_eq (by dsimp only [br]; omega) (by dsimp only [bc, rem]; omega)
      (hagree ⟨m - 4, by omega⟩ c)
  have h4 : mu2Subst (x₁.subpattern br bc 2 2 hbr hbc) 4 ⟨rem.1, by omega⟩ =
      mu2Subst (x₂.subpattern br bc 2 2 hbr hbc) 4 ⟨rem.1, by omega⟩ := by
    rw [mu2Subst_subpattern_two_apply, mu2Subst_subpattern_two_apply]
    exact pattern_entry_eq (by dsimp only [br]; omega) (by dsimp only [bc, rem]; omega)
      (hagree ⟨m - 1, by omega⟩ c)
  have h5 := mu2Subst_row_five_eq_of_one_four hy₁ hy₂ rem h1 h4
  rw [mu2Subst_subpattern_two_apply, mu2Subst_subpattern_two_apply] at h5
  exact pattern_entry_eq (by dsimp only [br]; omega) (by dsimp only [bc, rem]; omega) h5

/-- Dropping the bottom row of any `(m + 1) × n` pattern in `patternsQijT i j (m + 1) n`
(`m, n ≥ 1`) when `((i - 1) % 4 + m) % 4 = 2` is a bijection onto `patternsQijT i j m n`. -/
theorem card_patternsQijT_row_succ_of_mod_eq_two {i j m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hmod : ((i - 1) % 4 + m) % 4 = 2) :
    (patternsQijT i j (m + 1) n).card = (patternsQijT i j m n).card := by
  refine card_patternsQijT_dropBotRow hm hn fun {x₁ x₂} _ _ hagree c ↦ ?_
  have hprev := hagree ⟨m - 1, by omega⟩ c
  simp only [mu2Subst_apply] at hprev ⊢
  have h1 : mu2 (x₁ ⟨((i - 1) % 4 + m) / 4, by omega⟩
      ⟨((j - 1) % 4 + c.1) / 4, by have := c.2; omega⟩) 1 ⟨((j - 1) % 4 + c.1) % 4, by omega⟩ =
    mu2 (x₂ ⟨((i - 1) % 4 + m) / 4, by omega⟩
      ⟨((j - 1) % 4 + c.1) / 4, by have := c.2; omega⟩) 1 ⟨((j - 1) % 4 + c.1) % 4, by omega⟩ :=
    mu2_entry_eq (by dsimp only; omega) rfl (by dsimp only; omega) rfl hprev
  exact mu2_entry_eq rfl rfl (by dsimp only; omega) rfl (mu2_row_two_eq_of_row_one_eq h1)

/-- Dropping the leftmost column of any `m × (n + 1)` pattern in `patternsQijT i 2 m (n + 1)`
(`m, n ≥ 1`) is a bijection onto `patternsQijT i 3 m n`. -/
theorem card_patternsQijT_two_col_succ {i m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (patternsQijT i 2 m (n + 1)).card = (patternsQijT i 3 m n).card := by
  refine card_patternsQijT_dropLeftCol hm hn rfl fun _ _ hagree r ↦ ?_
  have h0 := hagree r ⟨0, hn⟩
  simp only [mu2Subst_apply] at h0 ⊢
  exact mu2_col_one_eq_of_col_two_eq h0

/-- Dropping the leftmost column of any `m × (n + 1)` pattern in `patternsQijT i 3 m (n + 1)`
(`m ≥ 1`, `n ≥ 4`) is a bijection onto `patternsQijT i 4 m n`. -/
theorem card_patternsQijT_three_col_succ {i m n : ℕ} (hm : 1 ≤ m) (hn : 4 ≤ n) :
    (patternsQijT i 3 m (n + 1)).card = (patternsQijT i 4 m n).card := by
  refine card_patternsQijT_dropLeftCol hm (by omega) rfl fun {x₁ x₂} hx₁ hx₂ hagree r ↦ ?_
  let br := ((i - 1) % 4 + r.1) / 4
  let rem : Fin 4 := ⟨((i - 1) % 4 + r.1) % 4, by omega⟩
  have hbr : br + 2 ≤ m + 3 := by dsimp [br]; have := r.2; omega
  have hy₁ := subpattern_mem_patternsInfT (m := 2) (n := 2) hx₁ br 0 hbr (by omega)
  have hy₂ := subpattern_mem_patternsInfT (m := 2) (n := 2) hx₂ br 0 hbr (by omega)
  have h3 : mu2Subst (x₁.subpattern br 0 2 2 hbr (by omega)) ⟨rem.1, by omega⟩ 3 =
      mu2Subst (x₂.subpattern br 0 2 2 hbr (by omega)) ⟨rem.1, by omega⟩ 3 := by
    rw [mu2Subst_subpattern_two_apply, mu2Subst_subpattern_two_apply]
    exact pattern_entry_eq (by dsimp only [br, rem]; omega) (by dsimp only; omega)
      (hagree r ⟨0, by omega⟩)
  have h6 : mu2Subst (x₁.subpattern br 0 2 2 hbr (by omega)) ⟨rem.1, by omega⟩ 6 =
      mu2Subst (x₂.subpattern br 0 2 2 hbr (by omega)) ⟨rem.1, by omega⟩ 6 := by
    rw [mu2Subst_subpattern_two_apply, mu2Subst_subpattern_two_apply]
    exact pattern_entry_eq (by dsimp only [br, rem]; omega) (by dsimp only; omega)
      (hagree r ⟨3, by omega⟩)
  have h2 := mu2Subst_col_two_eq_of_three_six hy₁ hy₂ rem h3 h6
  rw [mu2Subst_subpattern_two_apply, mu2Subst_subpattern_two_apply] at h2
  exact pattern_entry_eq (by dsimp only [br, rem]; omega) (by dsimp only; omega) h2

/-- Dropping the rightmost column of any `m × (n + 1)` pattern in `patternsQijT i j m (n + 1)`
(`m, n ≥ 1`) when `((j - 1) % 4 + n) % 4 = 1` is a bijection onto `patternsQijT i j m n`. -/
theorem card_patternsQijT_col_succ_of_mod_eq_one {i j m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hmod : ((j - 1) % 4 + n) % 4 = 1) :
    (patternsQijT i j m (n + 1)).card = (patternsQijT i j m n).card := by
  refine card_patternsQijT_dropRightCol hm hn fun {x₁ x₂} _ _ hagree r ↦ ?_
  have hprev := hagree r ⟨n - 1, by omega⟩
  simp only [mu2Subst_apply] at hprev ⊢
  have h0 : mu2 (x₁ ⟨((i - 1) % 4 + r.1) / 4, by have := r.2; omega⟩
      ⟨((j - 1) % 4 + n) / 4, by omega⟩) ⟨((i - 1) % 4 + r.1) % 4, by omega⟩ 0 =
    mu2 (x₂ ⟨((i - 1) % 4 + r.1) / 4, by have := r.2; omega⟩
      ⟨((j - 1) % 4 + n) / 4, by omega⟩) ⟨((i - 1) % 4 + r.1) % 4, by omega⟩ 0 :=
    mu2_entry_eq rfl (by dsimp only; omega) rfl (by dsimp only; omega) hprev
  exact mu2_entry_eq rfl rfl rfl (by dsimp only; omega) (mu2_col_one_eq_of_col_zero_eq h0)

/-- Dropping the rightmost column of any `m × (n + 1)` pattern in `patternsQijT i j m (n + 1)`
(`m ≥ 1`, `n ≥ 4`) when `((j - 1) % 4 + n) % 4 = 2` is a bijection onto
`patternsQijT i j m n`. -/
theorem card_patternsQijT_col_succ_of_mod_eq_two {i j m n : ℕ}
    (hm : 1 ≤ m) (hn : 4 ≤ n) (hmod : ((j - 1) % 4 + n) % 4 = 2) :
    (patternsQijT i j m (n + 1)).card = (patternsQijT i j m n).card := by
  refine card_patternsQijT_dropRightCol hm (by omega) fun {x₁ x₂} hx₁ hx₂ hagree r ↦ ?_
  let br := ((i - 1) % 4 + r.1) / 4
  let bc := ((j - 1) % 4 + n) / 4 - 1
  let rem : Fin 4 := ⟨((i - 1) % 4 + r.1) % 4, by omega⟩
  have hbr : br + 2 ≤ m + 3 := by dsimp [br]; have := r.2; omega
  have hbc : bc + 2 ≤ n + 3 := by dsimp [bc]; omega
  have hy₁ := subpattern_mem_patternsInfT (m := 2) (n := 2) hx₁ br bc hbr hbc
  have hy₂ := subpattern_mem_patternsInfT (m := 2) (n := 2) hx₂ br bc hbr hbc
  have h2 : mu2Subst (x₁.subpattern br bc 2 2 hbr hbc) ⟨rem.1, by omega⟩ 2 =
      mu2Subst (x₂.subpattern br bc 2 2 hbr hbc) ⟨rem.1, by omega⟩ 2 := by
    rw [mu2Subst_subpattern_two_apply, mu2Subst_subpattern_two_apply]
    exact pattern_entry_eq (by dsimp only [br, rem]; omega) (by dsimp only [bc]; omega)
      (hagree r ⟨n - 4, by omega⟩)
  have h5 : mu2Subst (x₁.subpattern br bc 2 2 hbr hbc) ⟨rem.1, by omega⟩ 5 =
      mu2Subst (x₂.subpattern br bc 2 2 hbr hbc) ⟨rem.1, by omega⟩ 5 := by
    rw [mu2Subst_subpattern_two_apply, mu2Subst_subpattern_two_apply]
    exact pattern_entry_eq (by dsimp only [br, rem]; omega) (by dsimp only [bc]; omega)
      (hagree r ⟨n - 1, by omega⟩)
  have h6 := mu2Subst_col_six_eq_of_two_five hy₁ hy₂ rem h2 h5
  rw [mu2Subst_subpattern_two_apply, mu2Subst_subpattern_two_apply] at h6
  exact pattern_entry_eq (by dsimp only [br, rem]; omega) (by dsimp only [bc]; omega) h6

/-- Dropping the rightmost column of any `m × (n + 1)` pattern in `patternsQijT i j m (n + 1)`
(`m, n ≥ 1`) when `((j - 1) % 4 + n) % 4 = 3` is a bijection onto `patternsQijT i j m n`. -/
theorem card_patternsQijT_col_succ_of_mod_eq_three {i j m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hmod : ((j - 1) % 4 + n) % 4 = 3) :
    (patternsQijT i j m (n + 1)).card = (patternsQijT i j m n).card := by
  refine card_patternsQijT_dropRightCol hm hn fun {x₁ x₂} _ _ hagree r ↦ ?_
  have hprev := hagree r ⟨n - 1, by omega⟩
  simp only [mu2Subst_apply] at hprev ⊢
  have h2 : mu2 (x₁ ⟨((i - 1) % 4 + r.1) / 4, by have := r.2; omega⟩
      ⟨((j - 1) % 4 + n) / 4, by omega⟩) ⟨((i - 1) % 4 + r.1) % 4, by omega⟩ 2 =
    mu2 (x₂ ⟨((i - 1) % 4 + r.1) / 4, by have := r.2; omega⟩
      ⟨((j - 1) % 4 + n) / 4, by omega⟩) ⟨((i - 1) % 4 + r.1) % 4, by omega⟩ 2 :=
    mu2_entry_eq rfl (by dsimp only; omega) rfl (by dsimp only; omega) hprev
  exact mu2_entry_eq rfl rfl rfl (by dsimp only; omega) (mu2_col_three_eq_of_col_two_eq h2)

end Papers.arxiv_2409_03068
