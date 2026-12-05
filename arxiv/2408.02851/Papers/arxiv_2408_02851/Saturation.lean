module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirabel Hu, Daniel Sleator, and William
   Tsin, "Wythoff's Nim with Finite Alterations", arXiv:2408.02851,
   https://arxiv.org/abs/2408.02851. Original paper copyright (c) 2024 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs formalized in Lean 4; no endorsement by the original authors or licensors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_02851.Bitstrings
public import Papers.arxiv_2408_02851.Defs

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Saturation and Wythoff Bitstring Evolution for Natural Columns

Formalization of Section 3 (`properties.tex`) and the saturation
example `fig:saturation` (`basic-analysis.tex`) of
Mirabel Hu, Daniel Sleator, and William Tsin, *"Wythoff's Nim with Finite Alterations"*
(`arXiv:2408.02851`).

## Main declarations

* `WythoffNim.rowCovered_eq_true_of_lt_lowerDiag`, `WythoffNim.row_fill_property`:
  coverage below `lowerDiag` and non-coverage above `upperDiag` after any natural column.
* `WythoffNim.unusedDiags`, `WythoffNim.diagDeficit`,
  `WythoffNim.colP_succ_cases_of_isNaturalCol`, `WythoffNim.IsSaturated.succ_of_isNaturalCol`,
  `WythoffNim.exists_isSaturated_of_isNaturalCol`: three-case natural transition, deficit
  reduction, saturation preservation, and the Saturation Lemma.
* `WythoffNim.columnString_succ_eq_wythoffUpdate`,
  `WythoffNim.columnString_add_eq_wythoffUpdate_iterate`, `WythoffNim.lowerDiag_add_of_isSaturated`,
  `WythoffNim.colP_add_succ_of_isSaturated`:
  the String Update Lemma and explicit orbit formulas for `lowerDiag` and `colP`.
* `WythoffNim.threeByThreeForcedZero`,
  `WythoffNim.threeByThreeForcedZero_saturation_at_seven`:
  concrete `3 × 3` alteration with `(0, 0)` forced P and the rest forced N, saturating at `7`.

## Source correspondence

* `properties.tex` lines 3–27:
  `rowCovered_eq_true_of_lt_lowerDiag`, `row_fill_property`.
* `properties.tex` lines 34–110:
  `colP_succ_cases_of_isNaturalCol`, `IsSaturated.succ_of_isNaturalCol`,
  `exists_isSaturated_of_isNaturalCol`.
* `properties.tex` lines 153–184:
  `columnString_succ_eq_wythoffUpdate`, `columnString_add_eq_wythoffUpdate_iterate`,
  `lowerDiag_add_of_isSaturated`, `colP_add_succ_of_isSaturated`.
* `basic-analysis.tex` lines 70–89:
  `threeByThreeForcedZero`, `threeByThreeForcedZero_saturation_at_seven`.

## Formalization Notes

All theorem and lemma statements in `properties.tex` hold as stated. Observation 2 in the informal
proof of `lemma:saturation` (`properties.tex` lines 76–79) attributes two neighboring unused rows to
a single Case 2 step, whereas Case 2 alone leaves `u_s + 1` unused and covers `u_s + 2`; the
rigorous proof obtains two adjacent unused rows from a Case 1 step (which cannot repeat)
immediately followed by a Case 2 step.
-/

@[expose] public section

namespace WythoffNim

/-! ## Row-Fill Property -/
section RowFill

private lemma isPPosition_zero_zero_of_isNaturalCol {G : WythoffAlteration}
    (ht : IsNaturalCol G 0) : isPPosition G (0, 0) = true := by
  rw [isPPosition_eq_true_iff_of_not_altered (not_mem_forcedP_of_isNaturalCol ht 0)
    (not_mem_forcedN_of_isNaturalCol ht 0)]
  intro q hq
  exfalso
  have := hq.sum_lt
  omega

/-- Row-fill lower half: after a natural column `t`, every row `y < ℓ_t` is covered. -/
theorem rowCovered_eq_true_of_lt_lowerDiag {G : WythoffAlteration} {t y : ℕ}
    (ht : IsNaturalCol G t) (hy : y < lowerDiag G t) : rowCovered G t y = true := by
  cases t with
  | zero =>
    have h0 : lowerDiag G 0 = 0 :=
      le_antisymm (lowerDiag_le_of_diagCovered (by
        rw [diagCovered_zero]; exact isPPosition_zero_zero_of_isNaturalCol ht)) (Nat.zero_le _)
    omega
  | succ s =>
    have hyc : y < colP G (s + 1) := lt_of_lt_of_le hy (lowerDiag_le_colP G (s + 1))
    have hprev :=
      ((isPPosition_succ_iff_of_isNaturalCol ht).1 (isPPosition_colP G (s + 1))).2 y hyc
    have hdiag : diagCovered G (s + 1) y = false := diagCovered_eq_false_of_lt_lowerDiag hy
    have hrow_s : rowCovered G s y = true := by
      by_contra hfalse
      have hrf : rowCovered G s y = false := Bool.eq_false_iff.mpr hfalse
      apply hprev
      refine ⟨hrf, ?_⟩
      cases y with
      | zero => exact Or.inl rfl
      | succ z =>
        right
        rw [diagCovered_succ_succ] at hdiag
        exact (Bool.or_eq_false_iff.1 hdiag).1
    rw [rowCovered_succ, hrow_s]
    rfl

/-- Row-fill property: after any natural column `t`, all rows `< ℓ_t` are covered and all
rows `> u_t` are uncovered. -/
theorem row_fill_property {G : WythoffAlteration} {t : ℕ} (ht : IsNaturalCol G t) :
    (∀ y < lowerDiag G t, rowCovered G t y = true) ∧
      (∀ y > upperDiag G t, rowCovered G t y = false) :=
  ⟨fun _ hy ↦ rowCovered_eq_true_of_lt_lowerDiag ht hy,
    fun _ hy ↦ rowCovered_eq_false_of_upperDiag_lt hy⟩

end RowFill

/-! ## Deficit, Natural Transition Cases, and Saturation Lemma -/
section Saturation

/-- Uncovered diagonals strictly between `lowerDiag G t` and `upperDiag G t` at column `t`. -/
def unusedDiags (G : WythoffAlteration) (t : ℕ) : Finset ℕ :=
  (Finset.Icc (lowerDiag G t) (upperDiag G t)).filter (fun y ↦ diagCovered G t y = false)

/-- Number of uncovered diagonals between `lowerDiag G t` and `upperDiag G t`. -/
def diagDeficit (G : WythoffAlteration) (t : ℕ) : ℕ := (unusedDiags G t).card

/-- Definitional unfolding of `unusedDiags`. -/
theorem unusedDiags_def (G : WythoffAlteration) (t : ℕ) : unusedDiags G t =
    (Finset.Icc (lowerDiag G t) (upperDiag G t)).filter (fun y ↦ diagCovered G t y = false) := rfl

/-- Definitional unfolding of `diagDeficit`. -/
theorem diagDeficit_def (G : WythoffAlteration) (t : ℕ) :
    diagDeficit G t = (unusedDiags G t).card := rfl

@[simp] theorem mem_unusedDiags_iff {G : WythoffAlteration} {t y : ℕ} :
    y ∈ unusedDiags G t ↔ lowerDiag G t ≤ y ∧ y ≤ upperDiag G t ∧ diagCovered G t y = false := by
  simp [unusedDiags_def, and_assoc]

/-- Every uncovered diagonal in `unusedDiags G t` lies strictly between `ℓ_t` and `u_t`. -/
theorem unusedDiags_strict_bounds {G : WythoffAlteration} {t y : ℕ}
    (hy : y ∈ unusedDiags G t) : lowerDiag G t < y ∧ y < upperDiag G t := by
  rw [mem_unusedDiags_iff] at hy
  have h1 : y ≠ lowerDiag G t := fun h ↦ by
    rw [h, diagCovered_lowerDiag] at hy; cases hy.2.2
  have h2 : y ≠ upperDiag G t := fun h ↦ by
    rw [h, diagCovered_upperDiag] at hy; cases hy.2.2
  omega

/-- Saturation holds at column `t` iff `diagDeficit G t = 0`. -/
theorem isSaturated_iff_diagDeficit_eq_zero {G : WythoffAlteration} {t : ℕ} :
    IsSaturated G t ↔ diagDeficit G t = 0 := by
  rw [isSaturated_iff, diagDeficit_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hsat y hy
    rw [mem_unusedDiags_iff] at hy
    have ht := hsat y hy.1 hy.2.1
    rw [ht] at hy; cases hy.2.2
  · intro h y hlo hhi
    by_contra hne
    have hf : diagCovered G t y = false := by cases hv : diagCovered G t y <;> simp_all
    exact h y (mem_unusedDiags_iff.2 ⟨hlo, hhi, hf⟩)

private lemma lower_upper_eq_of_bounds {G : WythoffAlteration} {t a b : ℕ}
    (ha_cov : diagCovered G t a = true) (hb_cov : diagCovered G t b = true)
    (hbounds : ∀ y, diagCovered G t y = true → a ≤ y ∧ y ≤ b) :
    lowerDiag G t = a ∧ upperDiag G t = b :=
  ⟨le_antisymm (lowerDiag_le_of_diagCovered ha_cov) (hbounds _ (diagCovered_lowerDiag G t)).1,
    le_antisymm (hbounds _ (diagCovered_upperDiag G t)).2 (le_upperDiag_of_diagCovered hb_cov)⟩

private lemma diagCovered_succ_iff_of_isNaturalCol {G : WythoffAlteration} {t z : ℕ}
    (ht : IsNaturalCol G (t + 1)) :
    diagCovered G (t + 1) z = true ↔
      (1 ≤ z ∧ diagCovered G t (z - 1) = true) ∨ z = colP G (t + 1) := by
  cases z with
  | zero =>
    rw [diagCovered_succ_zero, isPPosition_iff_eq_colP_of_isNaturalCol ht]
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ by omega) id⟩
  | succ z' =>
    rw [diagCovered_succ_succ, Bool.or_eq_true, isPPosition_iff_eq_colP_of_isNaturalCol ht]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨Nat.succ_pos _, h1⟩) Or.inr,
      fun h ↦ h.elim (fun ⟨_, h1⟩ ↦ Or.inl h1) Or.inr⟩

private lemma diagCovered_succ_false_iff_of_isNaturalCol {G : WythoffAlteration} {t z : ℕ}
    (ht : IsNaturalCol G (t + 1)) :
    diagCovered G (t + 1) z = false ↔
      (z = 0 ∨ diagCovered G t (z - 1) = false) ∧ z ≠ colP G (t + 1) := by
  rw [← Bool.not_eq_true, diagCovered_succ_iff_of_isNaturalCol ht]
  push Not
  simp only [Bool.not_eq_true]
  refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h h1 ↦ ?_⟩
  · cases z with
    | zero => exact Or.inl rfl
    | succ z' => exact Or.inr (h (Nat.succ_pos _))
  · exact h.elim (fun hz ↦ by omega) id

private lemma colP_succ_candidate_upper_add_two {G : WythoffAlteration} {t : ℕ}
    (ht : IsNaturalCol G (t + 1)) :
    colP G (t + 1) ≤ upperDiag G t + 2 := by
  by_contra hgt
  push Not at hgt
  have hcrit := ((isPPosition_succ_iff_of_isNaturalCol ht).1
    (isPPosition_colP G (t + 1))).2 (upperDiag G t + 2) hgt
  apply hcrit
  refine ⟨rowCovered_eq_false_of_upperDiag_lt (by omega), ?_⟩
  right
  exact diagCovered_eq_false_of_upperDiag_lt (by omega)

/-- Three-case classification for `colP G (t + 1)` when column `t` is natural. -/
theorem colP_succ_cases_of_isNaturalCol {G : WythoffAlteration} {t : ℕ}
    (ht : IsNaturalCol G t) :
    colP G (t + 1) = lowerDiag G t ∨
      colP G (t + 1) = upperDiag G t + 2 ∨
      (lowerDiag G t + 1 < colP G (t + 1) ∧ colP G (t + 1) < upperDiag G t + 1 ∧
        diagCovered G t (colP G (t + 1) - 1) = false) := by
  have ht1 := ht.succ
  have hcand := ((isPPosition_succ_iff_of_isNaturalCol ht1).1 (isPPosition_colP G (t + 1))).1
  have hge : lowerDiag G t ≤ colP G (t + 1) := by
    by_contra hlt
    push Not at hlt
    have hrow := rowCovered_eq_true_of_lt_lowerDiag ht hlt
    rw [hrow] at hcand; cases hcand.1
  have hle : colP G (t + 1) ≤ upperDiag G t + 2 := colP_succ_candidate_upper_add_two ht1
  have hne_lo : colP G (t + 1) ≠ lowerDiag G t + 1 := fun heq ↦ by
    have hcov := diagCovered_lowerDiag G t
    rcases hcand.2 with h0 | hd
    · omega
    · rw [heq] at hd; simp [hcov] at hd
  have hne_hi : colP G (t + 1) ≠ upperDiag G t + 1 := fun heq ↦ by
    have hcov := diagCovered_upperDiag G t
    rcases hcand.2 with h0 | hd
    · omega
    · rw [heq] at hd; simp [hcov] at hd
  rcases eq_or_lt_of_le hge with h1 | hgt_lo
  · exact Or.inl h1.symm
  · rcases eq_or_lt_of_le hle with h2 | hlt_hi
    · exact Or.inr (Or.inl h2)
    · right; right
      have hgt1 : lowerDiag G t + 1 < colP G (t + 1) := by omega
      have hlt1 : colP G (t + 1) < upperDiag G t + 1 := by omega
      refine ⟨hgt1, hlt1, ?_⟩
      rcases hcand.2 with h0 | hd
      · omega
      · exact hd

/-- `colP G (t + 1) = lowerDiag G t` iff row `lowerDiag G t` is uncovered at column `t`. -/
theorem colP_succ_eq_lowerDiag_iff {G : WythoffAlteration} {t : ℕ}
    (ht : IsNaturalCol G t) :
    colP G (t + 1) = lowerDiag G t ↔ rowCovered G t (lowerDiag G t) = false := by
  have ht1 := ht.succ
  constructor
  · intro heq
    have hcand := ((isPPosition_succ_iff_of_isNaturalCol ht1).1 (isPPosition_colP G (t + 1))).1
    exact (heq ▸ hcand).1
  · intro hrow
    apply colP_eq_of_isNaturalCol ht1
    rw [isPPosition_succ_iff_of_isNaturalCol ht1]
    refine ⟨⟨hrow, ?_⟩, fun y' hy' hc ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos (lowerDiag G t) with h0 | hpos
      · exact Or.inl h0
      · exact Or.inr (diagCovered_eq_false_of_lt_lowerDiag (by omega))
    · have ht_row := rowCovered_eq_true_of_lt_lowerDiag ht hy'
      rw [ht_row] at hc; cases hc.1

/-- Transition formulas in Case 1 (`colP G (t + 1) = lowerDiag G t`). -/
theorem transition_case1_of_isNaturalCol {G : WythoffAlteration} {t : ℕ}
    (ht : IsNaturalCol G t) (h1 : colP G (t + 1) = lowerDiag G t) :
    lowerDiag G (t + 1) = lowerDiag G t ∧
      upperDiag G (t + 1) = upperDiag G t + 1 ∧
      diagDeficit G (t + 1) = diagDeficit G t := by
  have ht1 := ht.succ
  have hlu := lowerDiag_le_upperDiag G t
  have hbounds : ∀ y, diagCovered G (t + 1) y = true →
      lowerDiag G t ≤ y ∧ y ≤ upperDiag G t + 1 := by
    intro y hy
    rw [diagCovered_succ_iff_of_isNaturalCol ht1] at hy
    rcases hy with ⟨hy1, hd⟩ | hyc
    · have := lowerDiag_le_of_diagCovered hd
      have := le_upperDiag_of_diagCovered hd
      omega
    · omega
  have hlo : diagCovered G (t + 1) (lowerDiag G t) = true :=
    (diagCovered_succ_iff_of_isNaturalCol ht1).2 (Or.inr h1.symm)
  have hhi : diagCovered G (t + 1) (upperDiag G t + 1) = true :=
    (diagCovered_succ_iff_of_isNaturalCol ht1).2
      (Or.inl ⟨Nat.succ_pos _, by simpa using diagCovered_upperDiag G t⟩)
  obtain ⟨hl', hu'⟩ := lower_upper_eq_of_bounds hlo hhi hbounds
  have himg : unusedDiags G (t + 1) = (unusedDiags G t).image (· + 1) := by
    ext z; simp only [mem_unusedDiags_iff, Finset.mem_image, hl', hu']
    constructor
    · rintro ⟨hzlo, hzhi, hz⟩
      rw [diagCovered_succ_false_iff_of_isNaturalCol ht1] at hz
      rcases eq_or_lt_of_le hzlo with rfl | hzgt
      · exact absurd h1.symm hz.2
      · refine ⟨z - 1, ⟨?_, ?_, ?_⟩, by omega⟩
        · omega
        · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hzhi) with hlt | heq
          · omega
          · rw [show z - 1 = upperDiag G t by omega, diagCovered_upperDiag] at hz
            rcases hz.1 with h0 | hd <;> [omega; cases hd]
        · rcases hz.1 with h0 | hd
          · omega
          · exact hd
    · rintro ⟨w, hw, rfl⟩
      have hw_strict := unusedDiags_strict_bounds (mem_unusedDiags_iff.2 hw)
      refine ⟨by omega, by omega, (diagCovered_succ_false_iff_of_isNaturalCol ht1).2 ⟨?_, by omega⟩⟩
      right; simpa using hw.2.2
  refine ⟨hl', hu', ?_⟩
  rw [diagDeficit_def, diagDeficit_def, himg,
    Finset.card_image_of_injective _ Nat.succ_injective]

/-- Transition formulas in Case 2 (`colP G (t + 1) = upperDiag G t + 2`). -/
theorem transition_case2_of_isNaturalCol {G : WythoffAlteration} {t : ℕ}
    (ht : IsNaturalCol G t) (h2 : colP G (t + 1) = upperDiag G t + 2) :
    lowerDiag G (t + 1) = lowerDiag G t + 1 ∧
      upperDiag G (t + 1) = upperDiag G t + 2 ∧
      diagDeficit G (t + 1) = diagDeficit G t := by
  have ht1 := ht.succ
  have hlu := lowerDiag_le_upperDiag G t
  have hbounds : ∀ y, diagCovered G (t + 1) y = true →
      lowerDiag G t + 1 ≤ y ∧ y ≤ upperDiag G t + 2 := by
    intro y hy
    rw [diagCovered_succ_iff_of_isNaturalCol ht1] at hy
    rcases hy with ⟨hy1, hd⟩ | hyc
    · have := lowerDiag_le_of_diagCovered hd
      have := le_upperDiag_of_diagCovered hd
      omega
    · omega
  have hlo : diagCovered G (t + 1) (lowerDiag G t + 1) = true :=
    (diagCovered_succ_iff_of_isNaturalCol ht1).2
      (Or.inl ⟨Nat.succ_pos _, by simpa using diagCovered_lowerDiag G t⟩)
  have hhi : diagCovered G (t + 1) (upperDiag G t + 2) = true :=
    (diagCovered_succ_iff_of_isNaturalCol ht1).2 (Or.inr h2.symm)
  obtain ⟨hl', hu'⟩ := lower_upper_eq_of_bounds hlo hhi hbounds
  have himg : unusedDiags G (t + 1) = (unusedDiags G t).image (· + 1) := by
    ext z; simp only [mem_unusedDiags_iff, Finset.mem_image, hl', hu']
    constructor
    · rintro ⟨hzlo, hzhi, hz⟩
      rw [diagCovered_succ_false_iff_of_isNaturalCol ht1] at hz
      have hne_u1 : z ≠ upperDiag G t + 1 := fun heq ↦ by
        rcases hz.1 with h0 | hd
        · omega
        · rw [heq] at hd; simp [diagCovered_upperDiag] at hd
      refine ⟨z - 1, ⟨by omega, by omega, ?_⟩, by omega⟩
      rcases hz.1 with h0 | hd <;> [omega; exact hd]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨by omega, by omega, (diagCovered_succ_false_iff_of_isNaturalCol ht1).2 ⟨?_, by omega⟩⟩
      right; simpa using hw.2.2
  refine ⟨hl', hu', ?_⟩
  rw [diagDeficit_def, diagDeficit_def, himg,
    Finset.card_image_of_injective _ Nat.succ_injective]

/-- Transition formulas in Case 3 (`lowerDiag G t + 1 < colP G (t + 1) < upperDiag G t + 1`). -/
theorem transition_case3_of_isNaturalCol {G : WythoffAlteration} {t : ℕ}
    (ht : IsNaturalCol G t)
    (h3 : lowerDiag G t + 1 < colP G (t + 1) ∧ colP G (t + 1) < upperDiag G t + 1 ∧
      diagCovered G t (colP G (t + 1) - 1) = false) :
    lowerDiag G (t + 1) = lowerDiag G t + 1 ∧
      upperDiag G (t + 1) = upperDiag G t + 1 ∧
      0 < diagDeficit G t ∧
      diagDeficit G (t + 1) = diagDeficit G t - 1 := by
  have ht1 := ht.succ
  have hlu := lowerDiag_le_upperDiag G t
  have hbounds : ∀ y, diagCovered G (t + 1) y = true →
      lowerDiag G t + 1 ≤ y ∧ y ≤ upperDiag G t + 1 := by
    intro y hy
    rw [diagCovered_succ_iff_of_isNaturalCol ht1] at hy
    rcases hy with ⟨hy1, hd⟩ | hyc
    · have := lowerDiag_le_of_diagCovered hd
      have := le_upperDiag_of_diagCovered hd
      omega
    · omega
  have hlo : diagCovered G (t + 1) (lowerDiag G t + 1) = true :=
    (diagCovered_succ_iff_of_isNaturalCol ht1).2
      (Or.inl ⟨Nat.succ_pos _, by simpa using diagCovered_lowerDiag G t⟩)
  have hhi : diagCovered G (t + 1) (upperDiag G t + 1) = true :=
    (diagCovered_succ_iff_of_isNaturalCol ht1).2
      (Or.inl ⟨Nat.succ_pos _, by simpa using diagCovered_upperDiag G t⟩)
  obtain ⟨hl', hu'⟩ := lower_upper_eq_of_bounds hlo hhi hbounds
  have hmem_prev : colP G (t + 1) - 1 ∈ unusedDiags G t :=
    mem_unusedDiags_iff.2 ⟨by omega, by omega, h3.2.2⟩
  have hmem_img : colP G (t + 1) ∈ (unusedDiags G t).image (· + 1) :=
    Finset.mem_image.2 ⟨colP G (t + 1) - 1, hmem_prev, by omega⟩
  have himg : unusedDiags G (t + 1) = ((unusedDiags G t).image (· + 1)).erase (colP G (t + 1)) := by
    ext z; simp only [mem_unusedDiags_iff, Finset.mem_erase, Finset.mem_image, hl', hu']
    constructor
    · rintro ⟨hzlo, hzhi, hz⟩
      rw [diagCovered_succ_false_iff_of_isNaturalCol ht1] at hz
      refine ⟨hz.2, z - 1, ⟨by omega, by omega, ?_⟩, by omega⟩
      rcases hz.1 with h0 | hd <;> [omega; exact hd]
    · rintro ⟨hzne, w, hw, rfl⟩
      refine ⟨by omega, by omega,
        (diagCovered_succ_false_iff_of_isNaturalCol ht1).2 ⟨?_, hzne⟩⟩
      right; simpa using hw.2.2
  have hpos : 0 < diagDeficit G t := Finset.card_pos.2 ⟨_, hmem_prev⟩
  refine ⟨hl', hu', hpos, ?_⟩
  rw [diagDeficit_def, diagDeficit_def, himg, Finset.card_erase_of_mem hmem_img,
    Finset.card_image_of_injective _ Nat.succ_injective]

/-- The diagonal deficit never increases along natural columns. -/
theorem diagDeficit_succ_le_of_isNaturalCol {G : WythoffAlteration} {t : ℕ}
    (ht : IsNaturalCol G t) : diagDeficit G (t + 1) ≤ diagDeficit G t := by
  rcases colP_succ_cases_of_isNaturalCol ht with h1 | h2 | h3
  · exact (transition_case1_of_isNaturalCol ht h1).2.2.le
  · exact (transition_case2_of_isNaturalCol ht h2).2.2.le
  · have := (transition_case3_of_isNaturalCol ht h3).2.2.2; omega

/-- Saturation persists from any natural saturated column to the next column. -/
theorem IsSaturated.succ_of_isNaturalCol {G : WythoffAlteration} {t : ℕ}
    (ht : IsNaturalCol G t) (hsat : IsSaturated G t) : IsSaturated G (t + 1) := by
  rw [isSaturated_iff_diagDeficit_eq_zero] at hsat ⊢
  exact Nat.eq_zero_of_le_zero ((diagDeficit_succ_le_of_isNaturalCol ht).trans_eq hsat)

/-- Saturation persists from any natural saturated column to all subsequent columns. -/
theorem IsSaturated.add_of_isNaturalCol {G : WythoffAlteration} {t : ℕ}
    (ht : IsNaturalCol G t) (hsat : IsSaturated G t) (k : ℕ) : IsSaturated G (t + k) := by
  induction k with
  | zero => exact hsat
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact ih.succ_of_isNaturalCol (ht.mono (Nat.le_add_right t k))

/-- If column `t` is natural and saturated, then `t' ≥ t` implies `IsSaturated G t'`. -/
theorem IsSaturated.ge_of_isNaturalCol {G : WythoffAlteration} {t t' : ℕ}
    (ht : IsNaturalCol G t) (hsat : IsSaturated G t) (hle : t ≤ t') : IsSaturated G t' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact hsat.add_of_isNaturalCol ht k

private lemma not_case1_of_prev_case1 {G : WythoffAlteration} {s : ℕ}
    (hs : IsNaturalCol G s) (h1 : colP G (s + 1) = lowerDiag G s) :
    colP G (s + 2) ≠ lowerDiag G (s + 1) := by
  have hl1 := (transition_case1_of_isNaturalCol hs h1).1
  rw [show s + 2 = (s + 1) + 1 by omega]
  intro h
  rw [colP_succ_eq_lowerDiag_iff hs.succ, hl1] at h
  have hcov : rowCovered G (s + 1) (lowerDiag G s) = true := by
    rw [rowCovered_succ, Bool.or_eq_true]
    exact Or.inr (h1 ▸ isPPosition_colP G (s + 1))
  rw [hcov] at h; cases h

private lemma exists_case1_from_no_case3 {G : WythoffAlteration} {t s : ℕ}
    (ht : IsNaturalCol G t) (hts : t ≤ s)
    (hno3 : ∀ m : ℕ, colP G (t + m + 1) = lowerDiag G (t + m) ∨
      colP G (t + m + 1) = upperDiag G (t + m) + 2) :
    ∃ k : ℕ, colP G (s + k + 1) = lowerDiag G (s + k) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hts
  by_cases ha1 : colP G (t + a + 1) = lowerDiag G (t + a)
  · exact ⟨0, by simpa using ha1⟩
  · have ha2 : colP G (t + a + 1) = upperDiag G (t + a) + 2 := (hno3 a).resolve_left ha1
    let y0 := upperDiag G (t + a) + 1
    have hnat_a := ht.mono (Nat.le_add_right t a)
    have htr_a := transition_case2_of_isNaturalCol hnat_a ha2
    have hrow_y0 : rowCovered G (t + a + 1) y0 = false := by
      rw [rowCovered_succ, Bool.or_eq_false_iff]
      refine ⟨rowCovered_eq_false_of_upperDiag_lt (by omega), ?_⟩
      cases hval : isPPosition G (t + a + 1, y0) with
      | false => rfl
      | true =>
        have hcol := colP_eq_of_isNaturalCol hnat_a.succ hval
        omega
    have hlu_a : lowerDiag G (t + a) ≤ upperDiag G (t + a) := lowerDiag_le_upperDiag G (t + a)
    let bound := y0 - lowerDiag G (t + a + 1)
    by_contra hnone
    push Not at hnone
    have hinv : ∀ j ≤ bound,
        lowerDiag G (t + a + 1 + j) = lowerDiag G (t + a + 1) + j ∧
        upperDiag G (t + a + 1 + j) ≥ y0 + 1 ∧
        rowCovered G (t + a + 1 + j) y0 = false := by
      intro j hj
      induction j with
      | zero => rw [Nat.add_zero]; exact ⟨rfl, by omega, hrow_y0⟩
      | succ j ih =>
        obtain ⟨hlj, huj, hrj⟩ := ih (Nat.le_of_succ_le hj)
        have hnat_j := ht.mono (by omega : t ≤ t + a + 1 + j)
        have hc1_j : colP G (t + a + 1 + j + 1) ≠ lowerDiag G (t + a + 1 + j) := by
          simpa [Nat.add_assoc] using hnone (1 + j)
        have hc2_j : colP G (t + a + 1 + j + 1) = upperDiag G (t + a + 1 + j) + 2 := by
          have := hno3 (a + 1 + j)
          rw [show t + (a + 1 + j) = t + a + 1 + j by omega] at this
          exact this.resolve_left hc1_j
        have htr_j := transition_case2_of_isNaturalCol hnat_j hc2_j
        rw [show t + a + 1 + (j + 1) = t + a + 1 + j + 1 by omega]
        refine ⟨by omega, by omega, ?_⟩
        rw [rowCovered_succ, Bool.or_eq_false_iff]
        refine ⟨hrj, ?_⟩
        cases hval : isPPosition G (t + a + 1 + j + 1, y0) with
        | false => rfl
        | true =>
          have hcol := colP_eq_of_isNaturalCol hnat_j.succ hval
          omega
    obtain ⟨hlb, _, hrb⟩ := hinv bound le_rfl
    have hle_y0 : lowerDiag G (t + a + 1) ≤ y0 := by omega
    have hl_eq : lowerDiag G (t + a + 1 + bound) = y0 := by omega
    have hc1_b : colP G (t + a + 1 + bound + 1) = lowerDiag G (t + a + 1 + bound) :=
      (colP_succ_eq_lowerDiag_iff (ht.mono (by omega : t ≤ t + a + 1 + bound))).2 (hl_eq ▸ hrb)
    exact hnone (1 + bound) (by simpa [Nat.add_assoc] using hc1_b)

private lemma deficit_decreases_of_pos {G : WythoffAlteration} {t : ℕ}
    (ht : IsNaturalCol G t) (hpos : 0 < diagDeficit G t) :
    ∃ t' ≥ t, diagDeficit G t' < diagDeficit G t := by
  by_contra hnondec
  push Not at hnondec
  have hconst : ∀ m : ℕ, diagDeficit G (t + m) = diagDeficit G t := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      have h1 := diagDeficit_succ_le_of_isNaturalCol (ht.mono (Nat.le_add_right t m))
      have h2 := hnondec (t + m + 1) (by omega)
      rw [show t + (m + 1) = t + m + 1 by omega]
      omega
  have hno3 : ∀ m : ℕ, colP G (t + m + 1) = lowerDiag G (t + m) ∨
      colP G (t + m + 1) = upperDiag G (t + m) + 2 := by
    intro m
    rcases colP_succ_cases_of_isNaturalCol (ht.mono (Nat.le_add_right t m)) with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · have htr := transition_case3_of_isNaturalCol (ht.mono (Nat.le_add_right t m)) h3
      have hm := hconst m; have hm1 := hconst (m + 1)
      rw [show t + (m + 1) = t + m + 1 by omega] at hm1
      omega
  obtain ⟨d0, hd0_mem⟩ := Finset.card_pos.1 hpos
  have hd0_strict := unusedDiags_strict_bounds hd0_mem
  have hd0_false := (mem_unusedDiags_iff.1 hd0_mem).2.2
  have hd_track : ∀ m : ℕ, lowerDiag G (t + m) < d0 + m ∧ d0 + m < upperDiag G (t + m) ∧
      diagCovered G (t + m) (d0 + m) = false := by
    intro m; induction m with
    | zero => exact ⟨hd0_strict.1, hd0_strict.2, hd0_false⟩
    | succ m ih =>
      obtain ⟨hlo, hhi, hcov⟩ := ih
      have hnat_m := ht.mono (Nat.le_add_right t m)
      rw [show t + (m + 1) = t + m + 1 by omega]
      rcases hno3 m with h1 | h2
      · have htr := transition_case1_of_isNaturalCol hnat_m h1
        refine ⟨by omega, by omega,
          (diagCovered_succ_false_iff_of_isNaturalCol hnat_m.succ).2 ⟨Or.inr (by simpa using hcov),
            by omega⟩⟩
      · have htr := transition_case2_of_isNaturalCol hnat_m h2
        refine ⟨by omega, by omega,
          (diagCovered_succ_false_iff_of_isNaturalCol hnat_m.succ).2 ⟨Or.inr (by simpa using hcov),
            by omega⟩⟩
  have hgap_mono : ∀ a b : ℕ, a ≤ b →
      upperDiag G (t + a) - (d0 + a) ≤ upperDiag G (t + b) - (d0 + b) := by
    intro a b hab; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction k with
    | zero => simp
    | succ k ih =>
      have hnat_ak := ht.mono (Nat.le_add_right t (a + k))
      rw [show t + (a + (k + 1)) = t + (a + k) + 1 by omega,
        show d0 + (a + (k + 1)) = d0 + (a + k) + 1 by omega]
      rcases hno3 (a + k) with h1 | h2
      · have htr := transition_case1_of_isNaturalCol hnat_ak h1
        have := (hd_track (a + k)).2.1; omega
      · have htr := transition_case2_of_isNaturalCol hnat_ak h2
        have := (hd_track (a + k)).2.1; omega
  obtain ⟨k0, hk0⟩ := exists_case1_from_no_case3 ht le_rfl hno3
  have hk0_2 : colP G (t + (k0 + 1) + 1) = upperDiag G (t + (k0 + 1)) + 2 :=
    (hno3 (k0 + 1)).resolve_left fun h ↦
      not_case1_of_prev_case1 (ht.mono (Nat.le_add_right t k0)) hk0
        (by simpa [Nat.add_assoc] using h)
  have htr_k0 := transition_case1_of_isNaturalCol (ht.mono (Nat.le_add_right t k0)) hk0
  have htr_k01 := transition_case2_of_isNaturalCol
    (ht.mono (Nat.le_add_right t (k0 + 1))) hk0_2
  have hgap2 : d0 + (k0 + 2) + 2 ≤ upperDiag G (t + (k0 + 2)) := by
    have := (hd_track k0).2.1
    rw [show t + (k0 + 1) = t + k0 + 1 by omega] at htr_k01
    rw [show t + (k0 + 2) = t + k0 + 1 + 1 by omega]
    omega
  obtain ⟨k1, hk1⟩ := exists_case1_from_no_case3 ht (by omega : t ≤ t + (k0 + 2)) hno3
  let m1 := k0 + 2 + k1
  have hm1_c1 : colP G (t + m1 + 1) = lowerDiag G (t + m1) := by
    simpa [m1, Nat.add_assoc] using hk1
  have hm1_c2 : colP G (t + (m1 + 1) + 1) = upperDiag G (t + (m1 + 1)) + 2 :=
    (hno3 (m1 + 1)).resolve_left fun h ↦
      not_case1_of_prev_case1 (ht.mono (Nat.le_add_right t m1)) hm1_c1
        (by simpa [Nat.add_assoc] using h)
  have hnat_m1 := ht.mono (Nat.le_add_right t m1)
  have htr_1 := transition_case1_of_isNaturalCol hnat_m1 hm1_c1
  have htr_2 := transition_case2_of_isNaturalCol hnat_m1.succ hm1_c2
  let y0 := upperDiag G (t + m1) + 1
  let m2 := m1 + 2
  have hgap_m1 : d0 + m1 + 2 ≤ upperDiag G (t + m1) := by
    have := hgap_mono (k0 + 2) m1 (by omega)
    have := (hd_track (k0 + 2)).2.1; have := (hd_track m1).2.1; omega
  have hm2_inv : rowCovered G (t + m2) y0 = false ∧
      rowCovered G (t + m2) (y0 + 1) = false ∧
      y0 + 2 ≤ upperDiag G (t + m2) := by
    have hrow_s1_y0 : rowCovered G (t + m1 + 1) y0 = false := by
      rw [rowCovered_succ, Bool.or_eq_false_iff]
      refine ⟨rowCovered_eq_false_of_upperDiag_lt (by omega), ?_⟩
      cases hv : isPPosition G (t + m1 + 1, y0) with
      | false => rfl
      | true =>
        have hcol := colP_eq_of_isNaturalCol hnat_m1.succ hv
        have := lowerDiag_le_upperDiag G (t + m1); omega
    have hrow_s1_y1 : rowCovered G (t + m1 + 1) (y0 + 1) = false := by
      rw [rowCovered_succ, Bool.or_eq_false_iff]
      refine ⟨rowCovered_eq_false_of_upperDiag_lt (by omega), ?_⟩
      cases hv : isPPosition G (t + m1 + 1, y0 + 1) with
      | false => rfl
      | true =>
        have hcol := colP_eq_of_isNaturalCol hnat_m1.succ hv
        have := lowerDiag_le_upperDiag G (t + m1); omega
    rw [show t + m2 = t + m1 + 1 + 1 by omega]
    refine ⟨?_, ?_, by omega⟩
    · rw [rowCovered_succ, Bool.or_eq_false_iff]; refine ⟨hrow_s1_y0, ?_⟩
      cases hv : isPPosition G (t + m1 + 1 + 1, y0) with
      | false => rfl
      | true =>
        have hcol := colP_eq_of_isNaturalCol hnat_m1.succ.succ hv
        rw [show t + m1 + 1 + 1 = t + (m1 + 1) + 1 by omega, hm1_c2,
          show t + (m1 + 1) = t + m1 + 1 by omega] at hcol
        omega
    · rw [rowCovered_succ, Bool.or_eq_false_iff]; refine ⟨hrow_s1_y1, ?_⟩
      cases hv : isPPosition G (t + m1 + 1 + 1, y0 + 1) with
      | false => rfl
      | true =>
        have hcol := colP_eq_of_isNaturalCol hnat_m1.succ.succ hv
        rw [show t + m1 + 1 + 1 = t + (m1 + 1) + 1 by omega, hm1_c2,
          show t + (m1 + 1) = t + m1 + 1 by omega] at hcol
        omega
  have hd_m2 : d0 + m2 < y0 := by dsimp only [m2, y0]; omega
  let Δ := y0 - (d0 + m2)
  have hΔ_pos : 0 < Δ := by omega
  have hwalk : ∀ j ≤ Δ - 1, rowCovered G (t + (m2 + j)) y0 = false ∧
      rowCovered G (t + (m2 + j)) (y0 + 1) = false ∧
      y0 + 2 ≤ upperDiag G (t + (m2 + j)) := by
    intro j hj
    induction j with
    | zero => simpa using hm2_inv
    | succ j ih =>
      obtain ⟨hry0, hry1, hui⟩ := ih (Nat.le_of_succ_le hj)
      have hnat_j := ht.mono (Nat.le_add_right t (m2 + j))
      have hd_j := (hd_track (m2 + j)).1
      have hd_j_lt : d0 + (m2 + j) < y0 := by omega
      have hlo_lt_y0 : lowerDiag G (t + (m2 + j)) < y0 := lt_trans hd_j hd_j_lt
      rw [show t + (m2 + (j + 1)) = t + (m2 + j) + 1 by omega]
      have hcol_ne0 : colP G (t + (m2 + j) + 1) ≠ y0 := by
        rcases hno3 (m2 + j) with h1 | h2 <;> omega
      have hcol_ne1 : colP G (t + (m2 + j) + 1) ≠ y0 + 1 := by
        rcases hno3 (m2 + j) with h1 | h2 <;> omega
      have hu_succ : y0 + 2 ≤ upperDiag G (t + (m2 + j) + 1) := by
        rcases hno3 (m2 + j) with h1 | h2
        · have := (transition_case1_of_isNaturalCol hnat_j h1).2.1; omega
        · have := (transition_case2_of_isNaturalCol hnat_j h2).2.1; omega
      refine ⟨?_, ?_, hu_succ⟩
      · rw [rowCovered_succ, Bool.or_eq_false_iff]; refine ⟨hry0, ?_⟩
        cases hv : isPPosition G (t + (m2 + j) + 1, y0) with
        | false => rfl
        | true => exact absurd (colP_eq_of_isNaturalCol hnat_j.succ hv) hcol_ne0
      · rw [rowCovered_succ, Bool.or_eq_false_iff]; refine ⟨hry1, ?_⟩
        cases hv : isPPosition G (t + (m2 + j) + 1, y0 + 1) with
        | false => rfl
        | true => exact absurd (colP_eq_of_isNaturalCol hnat_j.succ hv) hcol_ne1
  let mx := m2 + (Δ - 1)
  obtain ⟨hry0_x, hry1_x, hui_x⟩ := hwalk (Δ - 1) le_rfl
  have hd_x_eq : d0 + mx = y0 - 1 := by dsimp only [mx, Δ]; omega
  have hd_x := hd_track mx
  rw [hd_x_eq] at hd_x
  have hnat_x := ht.mono (Nat.le_add_right t mx)
  have hnot_c2_x : colP G (t + mx + 1) ≠ upperDiag G (t + mx) + 2 := fun h2 ↦ by
    have hmin := ((isPPosition_succ_iff_of_isNaturalCol hnat_x.succ).1
      (isPPosition_colP G (t + mx + 1))).2 y0 (by omega)
    exact hmin ⟨hry0_x, Or.inr hd_x.2.2⟩
  have hc1_x : colP G (t + mx + 1) = lowerDiag G (t + mx) :=
    (hno3 mx).resolve_right hnot_c2_x
  have htr_x := transition_case1_of_isNaturalCol hnat_x hc1_x
  have hnot_c1_x1 : colP G (t + (mx + 1) + 1) ≠ lowerDiag G (t + (mx + 1)) := fun h ↦
    not_case1_of_prev_case1 hnat_x hc1_x (by simpa [Nat.add_assoc] using h)
  have hc2_x1 : colP G (t + (mx + 1) + 1) = upperDiag G (t + (mx + 1)) + 2 :=
    (hno3 (mx + 1)).resolve_left hnot_c1_x1
  have hry1_x1 : rowCovered G (t + (mx + 1)) (y0 + 1) = false := by
    rw [show t + (mx + 1) = t + mx + 1 by omega, rowCovered_succ, Bool.or_eq_false_iff]
    refine ⟨hry1_x, ?_⟩
    cases hv : isPPosition G (t + mx + 1, y0 + 1) with
    | false => rfl
    | true => have hcol := colP_eq_of_isNaturalCol hnat_x.succ hv; omega
  have hdiag_x1 : diagCovered G (t + (mx + 1)) y0 = false := by
    have hd_next := (hd_track (mx + 1)).2.2
    simpa [show d0 + (mx + 1) = y0 by omega] using hd_next
  have hmin_x1 := ((isPPosition_succ_iff_of_isNaturalCol hnat_x.succ.succ).1
    (isPPosition_colP G (t + mx + 1 + 1))).2 (y0 + 1) (by
      rw [show t + mx + 1 + 1 = t + (mx + 1) + 1 by omega, hc2_x1]
      have : upperDiag G (t + (mx + 1)) = upperDiag G (t + mx) + 1 := by
        simpa [Nat.add_assoc] using htr_x.2.1
      omega)
  exact hmin_x1 ⟨by simpa [Nat.add_assoc] using hry1_x1,
    Or.inr (by simpa [Nat.add_assoc] using hdiag_x1)⟩

/-- **Saturation Lemma**: every altered Wythoff game has a natural column `t` from which all
subsequent columns are saturated. -/
theorem exists_isSaturated_of_isNaturalCol (G : WythoffAlteration) :
    ∃ t : ℕ, IsNaturalCol G t ∧ ∀ t' ≥ t, IsSaturated G t' := by
  suffices h : ∀ d : ℕ, ∀ t : ℕ, IsNaturalCol G t → diagDeficit G t = d →
      ∃ t' ≥ t, IsSaturated G t' by
    obtain ⟨t, hle, hsat⟩ :=
      h (diagDeficit G (alterationWidth G)) (alterationWidth G) le_rfl rfl
    have hnat : IsNaturalCol G t := (isNaturalCol_iff.2 le_rfl).mono hle
    exact ⟨t, hnat, fun t' ht' ↦ hsat.ge_of_isNaturalCol hnat ht'⟩
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro t ht hd
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · exact ⟨t, le_rfl, isSaturated_iff_diagDeficit_eq_zero.2 hd⟩
    · obtain ⟨t₁, ht₁, hlt⟩ := deficit_decreases_of_pos ht (hd ▸ hpos)
      obtain ⟨t₂, ht₂, hsat⟩ := ih (diagDeficit G t₁) (hd ▸ hlt) t₁ (ht.mono ht₁) rfl
      exact ⟨t₂, ht₁.trans ht₂, hsat⟩

end Saturation

/-! ## String Update Lemma and Orbit Formulas -/
section StringUpdate

private lemma rowCovered_succ_eq_of_ne_colP {G : WythoffAlteration} {t y : ℕ}
    (ht : IsNaturalCol G (t + 1)) (hne : y ≠ colP G (t + 1)) :
    rowCovered G (t + 1) y = rowCovered G t y := by
  rw [rowCovered_succ]
  have hf : isPPosition G (t + 1, y) = false := by
    by_contra h
    have htrue : isPPosition G (t + 1, y) = true := by
      cases hv : isPPosition G (t + 1, y) <;> simp_all
    exact hne (colP_eq_of_isNaturalCol ht htrue).symm
  simp [hf]

private lemma rowCovered_succ_colP {G : WythoffAlteration} {t : ℕ} :
    rowCovered G (t + 1) (colP G (t + 1)) = true := by
  rw [rowCovered_succ, Bool.or_eq_true]
  exact Or.inr (isPPosition_colP G (t + 1))

/-- **String Update Lemma**: from any saturated natural column `t`, the column bitstring
advances by one `wythoffUpdate`. -/
theorem columnString_succ_eq_wythoffUpdate {G : WythoffAlteration} {t : ℕ}
    (ht : IsNaturalCol G t) (hsat : IsSaturated G t) :
    columnString G (t + 1) = wythoffUpdate (columnString G t) := by
  have hlu := lowerDiag_le_upperDiag G t
  set ℓ := lowerDiag G t
  set u := upperDiag G t
  let tail := (List.range (u - ℓ)).map (fun j ↦ rowCovered G t (ℓ + 1 + j))
  have hS : columnString G t = rowCovered G t ℓ :: tail := by
    rw [columnString_def, show u - ℓ + 1 = 1 + (u - ℓ) by omega, List.range_add,
      List.map_append, List.range_one, List.map_singleton]
    simp only [tail, List.singleton_append, Nat.add_zero, List.map_map, Function.comp_def]
    congr 1; apply List.map_congr_left; intro j _; congr 1; omega
  cases hhead : rowCovered G t ℓ with
  | false =>
    have hc1 : colP G (t + 1) = ℓ := (colP_succ_eq_lowerDiag_iff ht).2 hhead
    have htr := transition_case1_of_isNaturalCol ht hc1
    rw [hS, hhead, wythoffUpdate_cons_false]
    apply List.ext_getElem
    · rw [length_columnString, htr.1, htr.2.1]; simp [tail]; omega
    · intro i hi1 hi2
      rw [getElem_columnString hi1, htr.1]
      rw [length_columnString, htr.1, htr.2.1] at hi1
      rcases i with _ | i
      · simpa [hc1] using rowCovered_succ_colP (G := G) (t := t)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 (by omega : i < u - ℓ + 1) with hlt | heq
        · have hrc : rowCovered G (t + 1) (ℓ + (i + 1)) = rowCovered G t (ℓ + (i + 1)) :=
            rowCovered_succ_eq_of_ne_colP ht.succ (by omega)
          rw [hrc, List.getElem_cons_succ, List.getElem_append_left (by simp [tail]; omega)]
          simp [tail, Nat.add_assoc, Nat.add_comm 1 i]
        · have hi_eq : i = u - ℓ := heq
          have hgt : u < ℓ + (i + 1) := by omega
          have hrc : rowCovered G (t + 1) (ℓ + (i + 1)) = false := by
            rw [rowCovered_succ_eq_of_ne_colP ht.succ (by omega)]
            exact rowCovered_eq_false_of_upperDiag_lt hgt
          rw [hrc, List.getElem_cons_succ, List.getElem_append_right (by simp [tail]; omega)]
          simp [tail, hi_eq]
  | true =>
    have hnot1 : colP G (t + 1) ≠ ℓ := fun h ↦ by
      have := (colP_succ_eq_lowerDiag_iff ht).1 h
      rw [hhead] at this; cases this
    have hnot3 : ¬ (ℓ + 1 < colP G (t + 1) ∧ colP G (t + 1) < u + 1 ∧
        diagCovered G t (colP G (t + 1) - 1) = false) := by
      rintro ⟨hlo, hhi, hcov⟩
      have hd := (hsat (colP G (t + 1) - 1)).2 ⟨by omega, by omega⟩
      rw [hd] at hcov; cases hcov
    have hc2 : colP G (t + 1) = u + 2 :=
      ((colP_succ_cases_of_isNaturalCol ht).resolve_left hnot1).resolve_right hnot3
    have htr := transition_case2_of_isNaturalCol ht hc2
    rw [hS, hhead, wythoffUpdate_cons_true]
    apply List.ext_getElem
    · rw [length_columnString, htr.1, htr.2.1]; simp [tail]; omega
    · intro i hi1 hi2
      rw [getElem_columnString hi1, htr.1]
      rw [length_columnString, htr.1, htr.2.1] at hi1
      rcases lt_trichotomy i (u - ℓ) with hlt | rfl | hgt
      · have hrc : rowCovered G (t + 1) (ℓ + 1 + i) = rowCovered G t (ℓ + 1 + i) :=
          rowCovered_succ_eq_of_ne_colP ht.succ (by omega)
        rw [hrc, List.getElem_append_left
          (by simp only [tail, List.length_map, List.length_range]; exact hlt)]
        simp [tail]
      · have hrc : rowCovered G (t + 1) (ℓ + 1 + (u - ℓ)) = false := by
          rw [rowCovered_succ_eq_of_ne_colP ht.succ (by omega)]
          exact rowCovered_eq_false_of_upperDiag_lt (by omega)
        rw [hrc, List.getElem_append_right (by simp [tail])]
        simp [tail]
      · have hi_eq : i = u - ℓ + 1 := by omega
        have hpos_eq : ℓ + 1 + i = u + 2 := by omega
        rw [hpos_eq, ← hc2, rowCovered_succ_colP, List.getElem_append_right (by simp [tail]; omega)]
        simp [tail, hi_eq]

/-- Iterated String Update Lemma: `columnString G (t + k) = wythoffUpdate^[k] (columnString G t)`
for all `k` starting from a saturated natural column `t`. -/
theorem columnString_add_eq_wythoffUpdate_iterate {G : WythoffAlteration} {t : ℕ}
    (ht : IsNaturalCol G t) (hsat : IsSaturated G t) (k : ℕ) :
    columnString G (t + k) = wythoffUpdate^[k] (columnString G t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ← ih]
    exact columnString_succ_eq_wythoffUpdate (ht.mono (Nat.le_add_right t k))
      (hsat.add_of_isNaturalCol ht k)

private lemma head?_columnString_cases {G : WythoffAlteration} {t : ℕ}
    (ht : IsNaturalCol G t) (hsat : IsSaturated G t) :
    ((columnString G t).head? = some false →
      colP G (t + 1) = lowerDiag G t ∧ lowerDiag G (t + 1) = lowerDiag G t) ∧
    ((columnString G t).head? = some true →
      colP G (t + 1) = upperDiag G t + 2 ∧ lowerDiag G (t + 1) = lowerDiag G t + 1) := by
  rw [head?_columnString, Option.some.injEq]
  constructor
  · intro hfalse
    have hc1 := (colP_succ_eq_lowerDiag_iff ht).2 hfalse
    exact ⟨hc1, (transition_case1_of_isNaturalCol ht hc1).1⟩
  · intro htrue
    have hnot1 : colP G (t + 1) ≠ lowerDiag G t := fun h ↦ by
      have h0 := (colP_succ_eq_lowerDiag_iff ht).1 h
      rw [h0] at htrue; cases htrue
    have hnot3 : ¬ (lowerDiag G t + 1 < colP G (t + 1) ∧ colP G (t + 1) < upperDiag G t + 1 ∧
        diagCovered G t (colP G (t + 1) - 1) = false) := by
      rintro ⟨hlo, hhi, hcov⟩
      have hd := (hsat (colP G (t + 1) - 1)).2 ⟨by omega, by omega⟩
      rw [hd] at hcov; cases hcov
    have hc2 := ((colP_succ_cases_of_isNaturalCol ht).resolve_left hnot1).resolve_right hnot3
    exact ⟨hc2, (transition_case2_of_isNaturalCol ht hc2).1⟩

/-- Along any saturated natural column orbit, `lowerDiag G (t + k)` equals `lowerDiag G t` plus
the number of `true`-head steps in `wythoffUpdate^[·] (columnString G t)`. -/
theorem lowerDiag_add_of_isSaturated {G : WythoffAlteration} {t : ℕ}
    (ht : IsNaturalCol G t) (hsat : IsSaturated G t) (k : ℕ) :
    lowerDiag G (t + k) = lowerDiag G t + trueHeads (columnString G t) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have htk := ht.mono (Nat.le_add_right t k)
    have hsk := hsat.add_of_isNaturalCol ht k
    have hstr := columnString_add_eq_wythoffUpdate_iterate ht hsat k
    have hcases := head?_columnString_cases htk hsk
    rw [← Nat.add_assoc, trueHeads_succ, ← hstr]
    cases hhead : (columnString G (t + k)).head? with
    | none => exact absurd (List.head?_eq_none_iff.1 hhead) (columnString_ne_nil G (t + k))
    | some b =>
      cases b with
      | false =>
        rw [(hcases.1 hhead).2, ih]
        simp
      | true =>
        rw [(hcases.2 hhead).2, ih]
        simp [Nat.add_assoc]

/-- Exact formula for `colP G (t + k + 1)` along a saturated natural column orbit in terms of
`lowerDiag G t`, `trueHeads`, and the head bit and length of `wythoffUpdate^[k] (columnString G t)`.
-/
theorem colP_add_succ_of_isSaturated {G : WythoffAlteration} {t : ℕ}
    (ht : IsNaturalCol G t) (hsat : IsSaturated G t) (k : ℕ) :
    ((wythoffUpdate^[k] (columnString G t)).head? = some false →
      colP G (t + k + 1) = lowerDiag G t + trueHeads (columnString G t) k) ∧
    ((wythoffUpdate^[k] (columnString G t)).head? = some true →
      colP G (t + k + 1) = lowerDiag G t + trueHeads (columnString G t) k +
        (wythoffUpdate^[k] (columnString G t)).length + 1) := by
  have htk := ht.mono (Nat.le_add_right t k)
  have hsk := hsat.add_of_isNaturalCol ht k
  have hstr := columnString_add_eq_wythoffUpdate_iterate ht hsat k
  have hcases := head?_columnString_cases htk hsk
  have hlo := lowerDiag_add_of_isSaturated ht hsat k
  have hlen := length_columnString G (t + k)
  have hlu := lowerDiag_le_upperDiag G (t + k)
  rw [← hstr]
  refine ⟨fun hf ↦ ?_, fun ht_head ↦ ?_⟩
  · rw [(hcases.1 hf).1, hlo]
  · rw [(hcases.2 ht_head).1, hlen]; omega

end StringUpdate

/-! ## Concrete Saturation Example -/
section Example

/-- The `3 × 3` alteration with `(0, 0)` forced P and all other positions in `[0, 2] × [0, 2]`
forced N. -/
def threeByThreeForcedZero : WythoffAlteration where
  forcedP := {(0, 0)}
  forcedN := (Finset.range 3 ×ˢ Finset.range 3).erase (0, 0)
  disjoint := by simp

/-- Definitional unfolding of `threeByThreeForcedZero`. -/
theorem threeByThreeForcedZero_def :
    threeByThreeForcedZero =
      ⟨{(0, 0)}, (Finset.range 3 ×ˢ Finset.range 3).erase (0, 0), by simp⟩ := rfl

private lemma threeByThree_width : alterationWidth threeByThreeForcedZero = 3 := by
  apply le_antisymm
  · rw [alterationWidth_le_iff]; intro p hp
    simp only [threeByThreeForcedZero, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase,
      Finset.mem_product, Finset.mem_range] at hp
    rcases hp with rfl | ⟨_, h1, _⟩ <;> omega
  · have hmem : (2, 0) ∈ threeByThreeForcedZero.forcedP ∪ threeByThreeForcedZero.forcedN := by
      simp [threeByThreeForcedZero]
    have := (alterationWidth_le_iff.1 le_rfl) (2, 0) hmem; omega

private lemma threeByThree_col0 :
    ∀ y, isPPosition threeByThreeForcedZero (0, y) = true ↔ y = 0 := by
  have h00 : isPPosition threeByThreeForcedZero (0, 0) = true :=
    isPPosition_of_mem_forcedP (by simp [threeByThreeForcedZero])
  intro y; refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ h00⟩
  by_contra hy0
  rcases (by omega : y = 1 ∨ y = 2 ∨ 3 ≤ y) with rfl | rfl | hy3
  · have := isPPosition_of_mem_forcedN (G := threeByThreeForcedZero) (p := (0, 1))
      (by simp [threeByThreeForcedZero]); simp_all
  · have := isPPosition_of_mem_forcedN (G := threeByThreeForcedZero) (p := (0, 2))
      (by simp [threeByThreeForcedZero]); simp_all
  · have := isPPosition_eq_false_of_move_not_mem_forcedP (G := threeByThreeForcedZero)
      (by simp [threeByThreeForcedZero, hy0]) (isWythoffMove_down (by omega : 0 < y)) h00
    simp_all

private lemma threeByThree_col1 :
    ∀ y, isPPosition threeByThreeForcedZero (1, y) = true ↔ y = 3 := by
  have h13 : isPPosition threeByThreeForcedZero (1, 3) = true := by
    rw [isPPosition_eq_true_iff_of_not_altered (by simp [threeByThreeForcedZero])
      (by simp [threeByThreeForcedZero])]
    rintro ⟨qx, qy⟩ hmv
    rw [isWythoffMove_pair_succ_iff] at hmv
    rcases hmv with ⟨hx, rfl⟩ | ⟨hx, hy⟩ | ⟨hx, _, hsum⟩
    · have := (threeByThree_col0 3).1; rw [show qx = 0 by omega]
      cases hv : isPPosition threeByThreeForcedZero (0, 3) <;> [rfl; simp_all]
    · rw [show qx = 1 by omega]
      exact isPPosition_of_mem_forcedN (by
        simp only [threeByThreeForcedZero, Finset.mem_erase, Finset.mem_product, Finset.mem_range]
        exact ⟨by simp, by omega, by omega⟩)
    · rw [show qx = 0 by omega, show qy = 2 by omega]
      exact isPPosition_of_mem_forcedN (by simp [threeByThreeForcedZero])
  intro y; refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ h13⟩
  by_contra hy3
  rcases (by omega : y ≤ 2 ∨ 4 ≤ y) with hy2 | hy4
  · have := isPPosition_of_mem_forcedN (G := threeByThreeForcedZero) (p := (1, y))
      (by simp only [threeByThreeForcedZero, Finset.mem_erase, Finset.mem_product,
        Finset.mem_range]; exact ⟨by simp, by omega, by omega⟩)
    simp_all
  · have := isPPosition_eq_false_of_move_not_mem_forcedP (G := threeByThreeForcedZero)
      (by simp [threeByThreeForcedZero]) (isWythoffMove_down (by omega : 3 < y)) h13
    simp_all

private lemma threeByThree_col2 :
    ∀ y, isPPosition threeByThreeForcedZero (2, y) = true ↔ y = 5 := by
  have h14 : isPPosition threeByThreeForcedZero (1, 4) = false := by
    cases hv : isPPosition threeByThreeForcedZero (1, 4) with
    | false => rfl
    | true => have := (threeByThree_col1 4).1 hv; omega
  have h25 : isPPosition threeByThreeForcedZero (2, 5) = true := by
    rw [isPPosition_eq_true_iff_of_not_altered (by simp [threeByThreeForcedZero])
      (by simp [threeByThreeForcedZero])]
    rintro ⟨qx, qy⟩ hmv
    rw [isWythoffMove_pair_succ_iff] at hmv
    rcases hmv with ⟨hx, rfl⟩ | ⟨hx, hy⟩ | ⟨hx, _, hsum⟩
    · interval_cases qx
      · cases hv : isPPosition threeByThreeForcedZero (0, 5) with
        | false => rfl
        | true => have := (threeByThree_col0 5).1 hv; omega
      · cases hv : isPPosition threeByThreeForcedZero (1, 5) with
        | false => rfl
        | true => have := (threeByThree_col1 5).1 hv; omega
    · rw [show qx = 2 by omega]
      rcases (by omega : qy ≤ 2 ∨ qy = 3 ∨ qy = 4) with hq2 | rfl | rfl
      · exact isPPosition_of_mem_forcedN (by
          simp only [threeByThreeForcedZero, Finset.mem_erase, Finset.mem_product,
            Finset.mem_range]; exact ⟨by simp, by omega, by omega⟩)
      · exact isPPosition_eq_false_of_move_not_mem_forcedP (by simp [threeByThreeForcedZero])
          (isWythoffMove_left (by omega : 1 < 2)) ((threeByThree_col1 3).2 rfl)
      · exact isPPosition_eq_false_of_move_not_mem_forcedP (by simp [threeByThreeForcedZero])
          (isWythoffMove_diag (by omega : 0 < 1) rfl rfl) ((threeByThree_col1 3).2 rfl)
    · interval_cases qx
      · rw [show qy = 3 by omega]
        cases hv : isPPosition threeByThreeForcedZero (0, 3) with
        | false => rfl
        | true => have := (threeByThree_col0 3).1 hv; omega
      · rw [show qy = 4 by omega]; exact h14
  intro y; refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ h25⟩
  by_contra hy5
  rcases (by omega : y ≤ 2 ∨ y = 3 ∨ y = 4 ∨ 6 ≤ y) with hy2 | rfl | rfl | hy6
  · have := isPPosition_of_mem_forcedN (G := threeByThreeForcedZero) (p := (2, y))
      (by simp only [threeByThreeForcedZero, Finset.mem_erase, Finset.mem_product,
        Finset.mem_range]; exact ⟨by simp, by omega, by omega⟩)
    simp_all
  · have := isPPosition_eq_false_of_move_not_mem_forcedP (G := threeByThreeForcedZero)
      (by simp [threeByThreeForcedZero]) (isWythoffMove_left (by omega : 1 < 2))
      ((threeByThree_col1 3).2 rfl)
    simp_all
  · have := isPPosition_eq_false_of_move_not_mem_forcedP (G := threeByThreeForcedZero)
      (by simp [threeByThreeForcedZero]) (isWythoffMove_diag (by omega : 0 < 1) rfl rfl)
      ((threeByThree_col1 3).2 rfl)
    simp_all
  · have := isPPosition_eq_false_of_move_not_mem_forcedP (G := threeByThreeForcedZero)
      (by simp [threeByThreeForcedZero]) (isWythoffMove_down (by omega : 5 < y)) h25
    simp_all

private lemma threeByThree_row2 :
    ∀ y, rowCovered threeByThreeForcedZero 2 y = true ↔ y = 0 ∨ y = 3 ∨ y = 5 := by
  intro y; rw [rowCovered_eq_true_iff]
  constructor
  · rintro ⟨x, hx, hP⟩; interval_cases x
    · exact Or.inl ((threeByThree_col0 y).1 hP)
    · exact Or.inr (Or.inl ((threeByThree_col1 y).1 hP))
    · exact Or.inr (Or.inr ((threeByThree_col2 y).1 hP))
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by omega, (threeByThree_col0 0).2 rfl⟩
    · exact ⟨1, by omega, (threeByThree_col1 3).2 rfl⟩
    · exact ⟨2, by omega, (threeByThree_col2 5).2 rfl⟩

private lemma threeByThree_diag2 :
    ∀ y, diagCovered threeByThreeForcedZero 2 y = true ↔ y = 2 ∨ y = 4 ∨ y = 5 := by
  intro y; rw [diagCovered_eq_true_iff]
  constructor
  · rintro ⟨x, hx, y', hy', hP⟩; interval_cases x
    · rw [(threeByThree_col0 y').1 hP] at hy'; exact Or.inl (by omega)
    · rw [(threeByThree_col1 y').1 hP] at hy'; exact Or.inr (Or.inl (by omega))
    · rw [(threeByThree_col2 y').1 hP] at hy'; exact Or.inr (Or.inr (by omega))
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by omega, 0, by simp, (threeByThree_col0 0).2 rfl⟩
    · exact ⟨1, by omega, 3, by simp, (threeByThree_col1 3).2 rfl⟩
    · exact ⟨2, by omega, 5, by simp, (threeByThree_col2 5).2 rfl⟩

private lemma threeByThree_step {t : ℕ} (ht : IsNaturalCol threeByThreeForcedZero (t + 1))
    (c : ℕ) (hc : colP threeByThreeForcedZero (t + 1) = c)
    (R D : Finset ℕ)
    (hR : ∀ y, rowCovered threeByThreeForcedZero t y = true ↔ y ∈ R)
    (hD : ∀ y, diagCovered threeByThreeForcedZero t y = true ↔ y ∈ D) :
    (∀ y, rowCovered threeByThreeForcedZero (t + 1) y = true ↔ y ∈ insert c R) ∧
    (∀ y, diagCovered threeByThreeForcedZero (t + 1) y = true ↔
      y ∈ insert c (D.image (· + 1))) := by
  refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [rowCovered_succ, Bool.or_eq_true, isPPosition_iff_eq_colP_of_isNaturalCol ht, hc, hR,
      Finset.mem_insert, or_comm]
  · rw [diagCovered_succ_iff_of_isNaturalCol ht, hc]
    simp only [Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (⟨hy1, hd⟩ | rfl)
      · right; exact ⟨y - 1, (hD (y - 1)).1 hd, by omega⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨d, hd, rfl⟩)
      · exact Or.inr rfl
      · exact Or.inl ⟨Nat.succ_pos d, (hD d).2 (by simpa using hd)⟩

private lemma threeByThree_find_col {t : ℕ} (ht : IsNaturalCol threeByThreeForcedZero (t + 1))
    (R D : Finset ℕ)
    (hR : ∀ y, rowCovered threeByThreeForcedZero t y = true ↔ y ∈ R)
    (hD : ∀ y, diagCovered threeByThreeForcedZero t y = true ↔ y ∈ D)
    {c : ℕ} (hc_notin_R : c ∉ R) (hc_diag : c = 0 ∨ c - 1 ∉ D)
    (hprev : ∀ y' ∈ Finset.range c, y' ∈ R ∨ (y' ≠ 0 ∧ y' - 1 ∈ D)) :
    colP threeByThreeForcedZero (t + 1) = c := by
  apply colP_eq_of_isNaturalCol ht
  rw [isPPosition_succ_iff_of_isNaturalCol ht]
  refine ⟨⟨by rw [← Bool.not_eq_true, hR]; exact hc_notin_R, ?_⟩, fun y' hy' hc ↦ ?_⟩
  · rcases hc_diag with rfl | hcD
    · exact Or.inl rfl
    · right; rw [← Bool.not_eq_true, hD]; exact hcD
  · rcases hprev y' (Finset.mem_range.2 hy') with hyR | ⟨hy0, hyD⟩
    · rw [(hR y').2 hyR] at hc; cases hc.1
    · rcases hc.2 with h0 | hd
      · exact hy0 h0
      · rw [(hD (y' - 1)).2 hyD] at hd; cases hd

/-- Concrete saturation witness: `threeByThreeForcedZero` has natural columns starting at `3`,
picks `colP` = `1, 8, 2, 7, 6` in columns `3..7`, is unsaturated at column `6`, and becomes
saturated at column `7` and all subsequent columns. -/
theorem threeByThreeForcedZero_saturation_at_seven :
    alterationWidth threeByThreeForcedZero = 3 ∧
      colP threeByThreeForcedZero 3 = 1 ∧
      colP threeByThreeForcedZero 4 = 8 ∧
      colP threeByThreeForcedZero 5 = 2 ∧
      colP threeByThreeForcedZero 6 = 7 ∧
      colP threeByThreeForcedZero 7 = 6 ∧
      ¬ IsSaturated threeByThreeForcedZero 6 ∧
      ∀ t ≥ 7, IsSaturated threeByThreeForcedZero t := by
  have hw := threeByThree_width
  have hnat3 : IsNaturalCol threeByThreeForcedZero 3 := by rw [isNaturalCol_iff, hw]
  have hR2 : ∀ y, rowCovered threeByThreeForcedZero 2 y = true ↔ y ∈ ({0, 3, 5} : Finset ℕ) := by
    intro y; rw [threeByThree_row2]; simp
  have hD2 : ∀ y, diagCovered threeByThreeForcedZero 2 y = true ↔ y ∈ ({2, 4, 5} : Finset ℕ) := by
    intro y; rw [threeByThree_diag2]; simp
  have hc3 : colP threeByThreeForcedZero 3 = 1 :=
    threeByThree_find_col hnat3 _ _ hR2 hD2 (by decide) (by decide) (by decide)
  obtain ⟨hR3, hD3⟩ := threeByThree_step hnat3 1 hc3 _ _ hR2 hD2
  have hc4 : colP threeByThreeForcedZero 4 = 8 :=
    threeByThree_find_col hnat3.succ _ _ hR3 hD3 (by decide) (by decide) (by decide)
  obtain ⟨hR4, hD4⟩ := threeByThree_step hnat3.succ 8 hc4 _ _ hR3 hD3
  have hc5 : colP threeByThreeForcedZero 5 = 2 :=
    threeByThree_find_col hnat3.succ.succ _ _ hR4 hD4 (by decide) (by decide) (by decide)
  obtain ⟨hR5, hD5⟩ := threeByThree_step hnat3.succ.succ 2 hc5 _ _ hR4 hD4
  have hc6 : colP threeByThreeForcedZero 6 = 7 :=
    threeByThree_find_col hnat3.succ.succ.succ _ _ hR5 hD5 (by decide) (by decide) (by decide)
  obtain ⟨hR6, hD6⟩ := threeByThree_step hnat3.succ.succ.succ 7 hc6 _ _ hR5 hD5
  have hc7 : colP threeByThreeForcedZero 7 = 6 :=
    threeByThree_find_col hnat3.succ.succ.succ.succ _ _ hR6 hD6 (by decide) (by decide) (by decide)
  obtain ⟨_, hD7⟩ := threeByThree_step hnat3.succ.succ.succ.succ 6 hc7 _ _ hR6 hD6
  have hnot_sat6 : ¬ IsSaturated threeByThreeForcedZero 6 := by
    intro hsat6
    have hlo6 : lowerDiag threeByThreeForcedZero 6 ≤ 3 :=
      lowerDiag_le_of_diagCovered ((hD6 3).2 (by decide))
    have hhi6 : 10 ≤ upperDiag threeByThreeForcedZero 6 :=
      le_upperDiag_of_diagCovered ((hD6 10).2 (by decide))
    have h5 := (hsat6 5).2 ⟨by omega, by omega⟩
    rw [hD6] at h5; exact absurd h5 (by decide)
  have hsat7 : IsSaturated threeByThreeForcedZero 7 := by
    rw [isSaturated_iff]
    intro y hlo hhi
    have hlo_ge : 4 ≤ lowerDiag threeByThreeForcedZero 7 := by
      have hy := (hD7 (lowerDiag threeByThreeForcedZero 7)).1 (diagCovered_lowerDiag _ _)
      have hge4 : ∀ d ∈ insert 6 ((Finset.image (· + 1)
          (insert 7 (Finset.image (· + 1) (insert 2 (Finset.image (· + 1)
            (insert 8 (Finset.image (· + 1) (insert 1 (Finset.image (· + 1)
              ({2, 4, 5} : Finset ℕ))))))))))), 4 ≤ d := by decide
      exact hge4 _ hy
    have hhi_le : upperDiag threeByThreeForcedZero 7 ≤ 11 := by
      have hy := (hD7 (upperDiag threeByThreeForcedZero 7)).1 (diagCovered_upperDiag _ _)
      have hle11 : ∀ d ∈ insert 6 ((Finset.image (· + 1)
          (insert 7 (Finset.image (· + 1) (insert 2 (Finset.image (· + 1)
            (insert 8 (Finset.image (· + 1) (insert 1 (Finset.image (· + 1)
              ({2, 4, 5} : Finset ℕ))))))))))), d ≤ 11 := by decide
      exact hle11 _ hy
    have hcov : ∀ z ∈ Finset.Icc 4 11,
        z ∈ insert 6 ((Finset.image (· + 1)
          (insert 7 (Finset.image (· + 1) (insert 2 (Finset.image (· + 1)
            (insert 8 (Finset.image (· + 1) (insert 1 (Finset.image (· + 1)
              ({2, 4, 5} : Finset ℕ))))))))))) := by decide
    exact (hD7 y).2 (hcov y (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
  have hnat7 : IsNaturalCol threeByThreeForcedZero 7 := hnat3.mono (by omega)
  exact ⟨hw, hc3, hc4, hc5, hc6, hc7, hnot_sat6, fun t ht ↦ hsat7.ge_of_isNaturalCol hnat7 ht⟩

end Example

end WythoffNim
