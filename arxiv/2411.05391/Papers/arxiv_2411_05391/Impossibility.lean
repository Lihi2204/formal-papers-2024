module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linard Hoessly, "Impossibility results for
   equating the Youden Index with average scoring rules and Tjur $R^2$-like metrics",
   arXiv:2411.05391 (v1), https://arxiv.org/abs/2411.05391v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05391.ContingencyLogistic

import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Impossibility Results for Equating Youden's Index with Scoring Metrics

Formalizes the main impossibility theorems and intermediate reductions of Section 3 under
standard Lean axioms:

1. **Impossibility for average scoring rules (Theorem 3.1)**:
   - Boundary reductions on admissible contingency tables with $a = b = 0$ and $c = d = 0$
     (`tableAvgScoringRule_zero_zero_eq`, `tableAvgScoringRule_eq_zero_zero`,
     `sourceTableAvgScoringRule_zero_zero_eq`, `sourceTableAvgScoringRule_eq_zero_zero`).
   - Nonexistence of any real-valued binary scoring rule $S$ whose average equals Youden's index
     across all admissible contingency tables (`no_scoringRule_avg_eq_youdenIndex`,
     `no_scoringRule_sourceTableAvg_eq_youdenIndex`) or across all admissible binary samples
     (`no_scoringRule_sampleAvg_eq_youdenIndex`), together with an explicit three-table obstruction
     (`exists_three_admissibleTables_avg_obstruction`).
2. **Impossibility for generalized Tjur $R^2$-like metrics (Theorem 3.2)**:
   - Density of interior rational probability ratios $\{c / (c + d) \mid c, d \ge 1\}$ in $[0, 1]$
     and $\Delta_1$ (`denseRange_unitIntervalRatio_succ`, `denseRange_ratioSimplex_succ`), extending
     equality of $S(\cdot, 0)$ and $S(\cdot, 1)$ on interior rational points to all of $\Delta_1$
     by continuity (`eq_of_eq_ratioSimplex_of_isContinuousScoringRule`).
   - Boundary evaluations at $a = b = 0$, $b = c = 0$, and $a = d = 0$, yielding impossibility
     for both the sample-faithful generalized Tjur metric
     (`no_continuousScoringRule_eval_eq_youdenIndex`,
     `no_continuousScoringRule_sampleEval_eq_youdenIndex`, and without continuity
     `no_scoringRule_eval_eq_youdenIndex`) and the verbatim printed contingency-table formula
     (`no_continuousScoringRule_sourceTableEval_eq_youdenIndex`).

## Main declarations

- Boundary reductions for average scoring rules: `youdenIndex_zero_zero`,
  `youdenIndex_eq_zero_zero`, `tableAvgScoringRule_zero_zero_eq`,
  `tableAvgScoringRule_eq_zero_zero`, `sourceTableAvgScoringRule_zero_zero_eq`,
  `sourceTableAvgScoringRule_eq_zero_zero`, `sourceTableAvgScoringRule_eq_zero_of_ne`.
- Impossibility for average scoring rules: `no_scoringRule_avg_eq_youdenIndex`,
  `no_scoringRule_sampleAvg_eq_youdenIndex`, `no_scoringRule_sourceTableAvg_eq_youdenIndex`,
  `exists_three_admissibleTables_avg_obstruction`.
- Rational density and continuity extension: `denseRange_unitIntervalRatio_succ`,
  `denseRange_ratioSimplex_succ`, `eq_of_eq_ratioSimplex_of_isContinuousScoringRule`.
- Boundary reductions and impossibility for Tjur $R^2$-like metrics:
  `tableEvalScoringRule_zero_zero_eq`, `sourceTableEvalScoringRule_zero_zero_eq`,
  `tableEvalScoringRule_zero_mid_eq`, `sourceTableEvalScoringRule_zero_mid_eq`,
  `tableEvalScoringRule_zero_outer_eq`, `sourceTableEvalScoringRule_zero_outer_eq`,
  `no_continuousScoringRule_eval_eq_youdenIndex`, `no_scoringRule_eval_eq_youdenIndex`,
  `no_continuousScoringRule_sampleEval_eq_youdenIndex`,
  `no_continuousScoringRule_sourceTableEval_eq_youdenIndex`.

## Source correspondence

From `arxiv_v14_Impossibility_Tjur_Youden.tex` (`arXiv:2411.05391v1`,
Section 3):

- Theorem 3.1 (lines 285–314), cases $a = b = 0$, $c = d = 0$, and contradiction:
  `tableAvgScoringRule_zero_zero_eq`,
  `tableAvgScoringRule_eq_zero_zero`, `sourceTableAvgScoringRule_zero_zero_eq`,
  `sourceTableAvgScoringRule_eq_zero_zero`, `sourceTableAvgScoringRule_eq_zero_of_ne`,
  `no_scoringRule_avg_eq_youdenIndex`, `no_scoringRule_sampleAvg_eq_youdenIndex`,
  `no_scoringRule_sourceTableAvg_eq_youdenIndex`, `exists_three_admissibleTables_avg_obstruction`.
- Theorem 3.2 (lines 316–351), case $a = b = 0$ and density of $(0, 1) \cap \mathbb{Q}$ in
  $[0, 1]$, case $b = c = 0$, case $a = d = 0$, and
  contradiction: `denseRange_unitIntervalRatio_succ`, `denseRange_ratioSimplex_succ`,
  `eq_of_eq_ratioSimplex_of_isContinuousScoringRule`, `tableEvalScoringRule_zero_zero_eq`,
  `sourceTableEvalScoringRule_zero_zero_eq`, `tableEvalScoringRule_zero_mid_eq`,
  `sourceTableEvalScoringRule_zero_mid_eq`, `tableEvalScoringRule_zero_outer_eq`,
  `sourceTableEvalScoringRule_zero_outer_eq`, `no_continuousScoringRule_eval_eq_youdenIndex`,
  `no_scoringRule_eval_eq_youdenIndex`, `no_continuousScoringRule_sampleEval_eq_youdenIndex`,
  `no_continuousScoringRule_sourceTableEval_eq_youdenIndex`.

## Formalization Notes

None (the label transposition in `\label{gen_score_applied}` and `\label{gen_Tjur_applied}` from
Section 2 is documented in `ContingencyLogistic.lean`; both the sample-faithful evaluations and
the verbatim printed formulas satisfy the impossibility theorems proved here).
-/

public section

namespace Papers.arxiv_2411_05391

/-! ### Theorem 3.1: Impossibility for Average Scoring Rules -/

/-- When $a = b = 0$ and $0 < d$, Youden's index vanishes. -/
lemma youdenIndex_zero_zero (c : ℕ) {d : ℕ} (hd : 0 < d) : youdenIndex 0 0 c d = 0 := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [youdenIndex_def]
  simp [div_self hd']

/-- When $c = d = 0$ and $0 < a$, Youden's index vanishes. -/
lemma youdenIndex_eq_zero_zero {a : ℕ} (ha : 0 < a) (b : ℕ) : youdenIndex a b 0 0 = 0 := by
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  rw [youdenIndex_def]
  simp [div_self ha']

/-- Case $a = b = 0$ for `tableAvgScoringRule`: equating `tableAvgScoringRule S 0 0 c d` with
`youdenIndex 0 0 c d` for positive counts $c, d$ forces
$S(\mathrm{ratioSimplex}\ c\ d, 0) = -(c / d) S(\mathrm{ratioSimplex}\ c\ d, 1)$. -/
lemma tableAvgScoringRule_zero_zero_eq
    {S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ} {c d : ℕ} (hc : 0 < c) (hd : 0 < d)
    (heq : tableAvgScoringRule S 0 0 c d = youdenIndex 0 0 c d) :
    S (ratioSimplex c d) 0 = -((c : ℝ) / (d : ℝ)) * S (ratioSimplex c d) 1 := by
  have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hcd' : (c : ℝ) + (d : ℝ) ≠ 0 := by positivity
  rw [tableAvgScoringRule_def, youdenIndex_zero_zero c hd] at heq
  simp only [Nat.cast_zero, zero_add, zero_mul, add_zero] at heq
  have hnum : (c : ℝ) * S (ratioSimplex c d) 1 + (d : ℝ) * S (ratioSimplex c d) 0 = 0 := by
    have hmul := congr_arg (fun x : ℝ ↦ ((c : ℝ) + (d : ℝ)) * x) heq
    rw [mul_zero, ← mul_assoc, mul_one_div_cancel hcd', one_mul] at hmul
    exact hmul
  field_simp [hd']
  linarith

/-- Case $c = d = 0$ for `tableAvgScoringRule`: equating `tableAvgScoringRule S a b 0 0` with
`youdenIndex a b 0 0` for positive counts $a, b$ forces
$S(\mathrm{ratioSimplex}\ a\ b, 0) = -(a / b) S(\mathrm{ratioSimplex}\ a\ b, 1)$. -/
lemma tableAvgScoringRule_eq_zero_zero
    {S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (heq : tableAvgScoringRule S a b 0 0 = youdenIndex a b 0 0) :
    S (ratioSimplex a b) 0 = -((a : ℝ) / (b : ℝ)) * S (ratioSimplex a b) 1 := by
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hab' : (a : ℝ) + (b : ℝ) ≠ 0 := by positivity
  rw [tableAvgScoringRule_def, youdenIndex_eq_zero_zero ha b] at heq
  simp only [Nat.cast_zero, add_zero, zero_mul] at heq
  have hnum : (a : ℝ) * S (ratioSimplex a b) 1 + (b : ℝ) * S (ratioSimplex a b) 0 = 0 := by
    have hmul := congr_arg (fun x : ℝ ↦ ((a : ℝ) + (b : ℝ)) * x) heq
    rw [mul_zero, ← mul_assoc, mul_one_div_cancel hab', one_mul] at hmul
    exact hmul
  field_simp [hb']
  linarith

/-- Case $a = b = 0$ for the verbatim printed expression `sourceTableAvgScoringRule`: equating
`sourceTableAvgScoringRule S 0 0 c d` with `youdenIndex 0 0 c d` for positive counts $c, d$ yields
$S(\mathrm{ratioSimplex}\ c\ d, 0) = -(d / c) S(\mathrm{ratioSimplex}\ c\ d, 1)$. -/
lemma sourceTableAvgScoringRule_zero_zero_eq
    {S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ} {c d : ℕ} (hc : 0 < c) (hd : 0 < d)
    (heq : sourceTableAvgScoringRule S 0 0 c d = youdenIndex 0 0 c d) :
    S (ratioSimplex c d) 0 = -((d : ℝ) / (c : ℝ)) * S (ratioSimplex c d) 1 := by
  have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hcd' : (c : ℝ) + (d : ℝ) ≠ 0 := by positivity
  rw [sourceTableAvgScoringRule_def, youdenIndex_zero_zero c hd] at heq
  simp only [Nat.cast_zero, zero_add, zero_mul, add_zero] at heq
  have hnum : (c : ℝ) * S (ratioSimplex c d) 0 + (d : ℝ) * S (ratioSimplex c d) 1 = 0 := by
    have hmul := congr_arg (fun x : ℝ ↦ ((c : ℝ) + (d : ℝ)) * x) heq
    rw [mul_zero, ← mul_assoc, mul_one_div_cancel hcd', one_mul] at hmul
    exact hmul
  field_simp [hc']
  linarith

/-- Case $c = d = 0$ for the verbatim printed expression `sourceTableAvgScoringRule`: equating
`sourceTableAvgScoringRule S a b 0 0` with `youdenIndex a b 0 0` for positive counts $a, b$ yields
$S(\mathrm{ratioSimplex}\ a\ b, 0) = -(a / b) S(\mathrm{ratioSimplex}\ a\ b, 1)$. -/
lemma sourceTableAvgScoringRule_eq_zero_zero
    {S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (heq : sourceTableAvgScoringRule S a b 0 0 = youdenIndex a b 0 0) :
    S (ratioSimplex a b) 0 = -((a : ℝ) / (b : ℝ)) * S (ratioSimplex a b) 1 := by
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hab' : (a : ℝ) + (b : ℝ) ≠ 0 := by positivity
  rw [sourceTableAvgScoringRule_def, youdenIndex_eq_zero_zero ha b] at heq
  simp only [Nat.cast_zero, add_zero, zero_mul] at heq
  have hnum : (a : ℝ) * S (ratioSimplex a b) 1 + (b : ℝ) * S (ratioSimplex a b) 0 = 0 := by
    have hmul := congr_arg (fun x : ℝ ↦ ((a : ℝ) + (b : ℝ)) * x) heq
    rw [mul_zero, ← mul_assoc, mul_one_div_cancel hab', one_mul] at hmul
    exact hmul
  field_simp [hb']
  linarith

/-- Combining the $a = b = 0$ and $c = d = 0$ equations for `sourceTableAvgScoringRule` at
distinct positive counts $a \neq b$ forces $S(\mathrm{ratioSimplex}\ a\ b, 1) = 0$ and
$S(\mathrm{ratioSimplex}\ a\ b, 0) = 0$. -/
lemma sourceTableAvgScoringRule_eq_zero_of_ne
    {S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (heq00 : sourceTableAvgScoringRule S 0 0 a b = youdenIndex 0 0 a b)
    (heq11 : sourceTableAvgScoringRule S a b 0 0 = youdenIndex a b 0 0) :
    S (ratioSimplex a b) 1 = 0 ∧ S (ratioSimplex a b) 0 = 0 := by
  have h1 := sourceTableAvgScoringRule_zero_zero_eq ha hb heq00
  have h2 := sourceTableAvgScoringRule_eq_zero_zero ha hb heq11
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hab' : (a : ℝ) ≠ (b : ℝ) := (Nat.cast_injective (R := ℝ)).ne hab
  have hdiff : ((a : ℝ) ^ 2 - (b : ℝ) ^ 2) * S (ratioSimplex a b) 1 = 0 := by
    have h12 : -((b : ℝ) / (a : ℝ)) * S (ratioSimplex a b) 1 =
        -((a : ℝ) / (b : ℝ)) * S (ratioSimplex a b) 1 := h1.symm.trans h2
    field_simp [ha', hb'] at h12
    linarith
  have hsq : (a : ℝ) ^ 2 - (b : ℝ) ^ 2 ≠ 0 := by
    intro h0
    have hmul : ((a : ℝ) - (b : ℝ)) * ((a : ℝ) + (b : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hsub | hadd
    · exact absurd (sub_eq_zero.mp hsub) hab'
    · linarith [show (0 : ℝ) < a by exact_mod_cast ha, show (0 : ℝ) < b by exact_mod_cast hb]
  have hs1 : S (ratioSimplex a b) 1 = 0 := (mul_eq_zero.mp hdiff).resolve_left hsq
  refine ⟨hs1, ?_⟩
  rw [h2, hs1, mul_zero]

/-- **Explicit three-table obstruction for average scoring rules**: even restricted to the
three admissible contingency tables `(2, 1, 0, 0)`, `(0, 0, 1, 2)`, and `(2, 1, 1, 2)`, no
binary scoring rule `S` satisfies `tableAvgScoringRule S a b c d = youdenIndex a b c d`. -/
theorem exists_three_admissibleTables_avg_obstruction
    (S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ) :
    ∃ a b c d : ℕ, (a, b, c, d) ∈ admissibleTables ∧
      tableAvgScoringRule S a b c d ≠ youdenIndex a b c d := by
  by_cases h1 : tableAvgScoringRule S 2 1 0 0 = youdenIndex 2 1 0 0
  · by_cases h2 : tableAvgScoringRule S 0 0 1 2 = youdenIndex 0 0 1 2
    · refine ⟨2, 1, 1, 2, by simp, ?_⟩
      have hs1 := tableAvgScoringRule_eq_zero_zero (by decide : 0 < 2) (by decide : 0 < 1) h1
      have hs2 := tableAvgScoringRule_zero_zero_eq (by decide : 0 < 1) (by decide : 0 < 2) h2
      rw [tableAvgScoringRule_def, youdenIndex_def, hs1, hs2]
      ring_nf
      norm_num
    · exact ⟨0, 0, 1, 2, by simp, h2⟩
  · exact ⟨2, 1, 0, 0, by simp, h1⟩

/-- **Theorem 3.1 (sample-faithful table average)**: there is no real-valued binary scoring rule
$S : \Delta_1 \times \{0, 1\} \to \mathbb{R}$ whose contingency-table average
`tableAvgScoringRule S a b c d` equals `youdenIndex a b c d` for all $(a, b, c, d) \in \mathcal{A}$.
-/
theorem no_scoringRule_avg_eq_youdenIndex :
    ¬ ∃ S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ,
      ∀ a b c d : ℕ, (a, b, c, d) ∈ admissibleTables →
        tableAvgScoringRule S a b c d = youdenIndex a b c d := by
  rintro ⟨S, hS⟩
  obtain ⟨a, b, c, d, hadm, hne⟩ := exists_three_admissibleTables_avg_obstruction S
  exact hne (hS a b c d hadm)

/-- **Theorem 3.1 (sample-level formulation)**: there is no real-valued binary scoring rule
$S : \Delta_1 \times \{0, 1\} \to \mathbb{R}$ such that `avgScoringRule S` at the logistic
regression predictions `logisticPredSimplex` equals `youdenIndex` for all admissible binary
samples $(\hat{y}, y)$. -/
theorem no_scoringRule_sampleAvg_eq_youdenIndex :
    ¬ ∃ S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ,
      ∀ (n : ℕ) (yhat y : Fin n → Fin 2),
        (countTP yhat y, countFP yhat y, countFN yhat y, countTN yhat y) ∈ admissibleTables →
        avgScoringRule S
            (fun i ↦ logisticPredSimplex (countTP yhat y) (countFP yhat y)
              (countFN yhat y) (countTN yhat y) (yhat i)) y =
          youdenIndex (countTP yhat y) (countFP yhat y) (countFN yhat y) (countTN yhat y) := by
  rintro ⟨S, hS⟩
  refine no_scoringRule_avg_eq_youdenIndex ⟨S, fun a b c d hadm ↦ ?_⟩
  obtain ⟨yhat, y, ha, hb, hc, hd⟩ := exists_sample_of_contingencyCounts a b c d
  have hadm' :
      (countTP yhat y, countFP yhat y, countFN yhat y, countTN yhat y) ∈ admissibleTables := by
    simpa [ha, hb, hc, hd] using hadm
  have hsample := hS (a + b + c + d) yhat y hadm'
  rw [avgScoringRule_logisticPredSimplex_eq_tableAvgScoringRule, ha, hb, hc, hd] at hsample
  exact hsample

/-- **Theorem 3.1 (verbatim printed expression `\label{gen_score_applied}`)**: there is no
real-valued binary scoring rule $S : \Delta_1 \times \{0, 1\} \to \mathbb{R}$ such that
`sourceTableAvgScoringRule S a b c d` equals `youdenIndex a b c d` for all
$(a, b, c, d) \in \mathcal{A}$. -/
theorem no_scoringRule_sourceTableAvg_eq_youdenIndex :
    ¬ ∃ S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ,
      ∀ a b c d : ℕ, (a, b, c, d) ∈ admissibleTables →
        sourceTableAvgScoringRule S a b c d = youdenIndex a b c d := by
  rintro ⟨S, hS⟩
  obtain ⟨h21_1, h21_0⟩ := sourceTableAvgScoringRule_eq_zero_of_ne
    (by decide : 0 < 2) (by decide : 0 < 1) (by decide : 2 ≠ 1)
    (hS 0 0 2 1 (by simp)) (hS 2 1 0 0 (by simp))
  obtain ⟨h12_1, h12_0⟩ := sourceTableAvgScoringRule_eq_zero_of_ne
    (by decide : 0 < 1) (by decide : 0 < 2) (by decide : 1 ≠ 2)
    (hS 0 0 1 2 (by simp)) (hS 1 2 0 0 (by simp))
  have hmain := hS 2 1 1 2 (by simp)
  rw [sourceTableAvgScoringRule_def, youdenIndex_def, h21_1, h21_0, h12_1, h12_0] at hmain
  norm_num at hmain

/-! ### Density of Interior Rational Ratios and Continuity Extension -/

/-- The family of interior rational ratios `unitIntervalRatio (c + 1) (d + 1)` for `(c, d) : ℕ × ℕ`
is dense in `unitInterval`. -/
theorem denseRange_unitIntervalRatio_succ :
    DenseRange (fun p : ℕ × ℕ ↦ unitIntervalRatio (p.1 + 1) (p.2 + 1)) := by
  rw [Metric.denseRange_iff]
  intro t ε hε
  obtain ⟨q, hq_lt, hq_gt⟩ := exists_rat_btwn
    (show max ((t : ℝ) - ε) 0 < min ((t : ℝ) + ε) 1 by
      refine max_lt_iff.mpr ⟨lt_min_iff.mpr ⟨by linarith, by linarith [t.2.2]⟩,
        lt_min_iff.mpr ⟨by linarith [t.2.1], zero_lt_one⟩⟩)
  simp only [max_lt_iff, lt_min_iff] at hq_lt hq_gt
  have hnum_pos : (0 : ℤ) < q.num := Rat.num_pos.mpr (by exact_mod_cast hq_lt.2)
  have hden_pos : 0 < q.den := q.den_pos
  have hnum_lt_den : q.num.natAbs < q.den := by
    have hnum_lt : q.num < (q.den : ℤ) := by
      have hq_lt1 : q < 1 := by exact_mod_cast hq_gt.2
      rw [Rat.lt_iff] at hq_lt1
      simpa using hq_lt1
    omega
  let c := q.num.natAbs - 1
  let d := q.den - q.num.natAbs - 1
  have hc1 : c + 1 = q.num.natAbs := Nat.sub_add_cancel (Int.natAbs_pos.mpr hnum_pos.ne')
  have hcd1 : (c + 1) + (d + 1) = q.den := by omega
  have hval : (unitIntervalRatio (c + 1) (d + 1) : ℝ) = (q : ℝ) := by
    rw [coe_unitIntervalRatio, ← Nat.cast_add, hcd1, hc1, Rat.cast_def, ← Int.cast_natCast,
      Int.ofNat_natAbs_of_nonneg hnum_pos.le]
  refine ⟨(c, d), ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq, hval, abs_lt]
  exact ⟨by linarith [hq_lt.1], by linarith [hq_gt.1]⟩

/-- The family of interior rational distributions `ratioSimplex (c + 1) (d + 1)` for
`(c, d) : ℕ × ℕ` is dense in `Convexity.StdSimplex ℝ (Fin 2)`. -/
theorem denseRange_ratioSimplex_succ :
    DenseRange (fun p : ℕ × ℕ ↦ ratioSimplex (p.1 + 1) (p.2 + 1)) :=
  simplexHomeomorphUnitIcc.symm.surjective.denseRange.comp
    denseRange_unitIntervalRatio_succ simplexHomeomorphUnitIcc.symm.continuous

/-- If a continuous binary scoring rule $S$ satisfies $S(p, 0) = S(p, 1)$ at every interior
rational distribution $p = \mathrm{ratioSimplex}\ c\ d$ ($c, d \ge 1$), then $S(p, 0) = S(p, 1)$
holds for all $p \in \Delta_1$. -/
theorem eq_of_eq_ratioSimplex_of_isContinuousScoringRule
    {S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ} (hS : IsContinuousScoringRule S)
    (hrat : ∀ c d : ℕ, 0 < c → 0 < d → S (ratioSimplex c d) 0 = S (ratioSimplex c d) 1)
    (p : Convexity.StdSimplex ℝ (Fin 2)) :
    S p 0 = S p 1 :=
  congr_fun
    (denseRange_ratioSimplex_succ.equalizer hS.1 hS.2
      (funext fun q ↦ hrat (q.1 + 1) (q.2 + 1) (Nat.succ_pos _) (Nat.succ_pos _))) p

/-! ### Theorem 3.2: Impossibility for Generalized Tjur $R^2$-Like Metrics -/

/-- Case $a = b = 0$ for `tableEvalScoringRule`: equating `tableEvalScoringRule S 0 0 c d` with
`youdenIndex 0 0 c d` for positive counts $c, d$ yields
$S(\mathrm{ratioSimplex}\ c\ d, 0) = S(\mathrm{ratioSimplex}\ c\ d, 1)$. -/
lemma tableEvalScoringRule_zero_zero_eq
    {S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ} {c d : ℕ} (hc : 0 < c) (hd : 0 < d)
    (heq : tableEvalScoringRule S 0 0 c d = youdenIndex 0 0 c d) :
    S (ratioSimplex c d) 0 = S (ratioSimplex c d) 1 := by
  have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [tableEvalScoringRule_def, youdenIndex_zero_zero c hd] at heq
  simp only [Nat.cast_zero, zero_add, zero_mul, one_div, inv_mul_cancel_left₀ hc',
    inv_mul_cancel_left₀ hd'] at heq
  linarith

/-- Case $a = b = 0$ for `sourceTableEvalScoringRule`: equating
`sourceTableEvalScoringRule S 0 0 c d` with `youdenIndex 0 0 c d` for positive counts $c, d$ yields
$S(\mathrm{ratioSimplex}\ c\ d, 0) = S(\mathrm{ratioSimplex}\ c\ d, 1)$. -/
lemma sourceTableEvalScoringRule_zero_zero_eq
    {S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ} {c d : ℕ} (hc : 0 < c) (hd : 0 < d)
    (heq : sourceTableEvalScoringRule S 0 0 c d = youdenIndex 0 0 c d) :
    S (ratioSimplex c d) 0 = S (ratioSimplex c d) 1 := by
  have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [sourceTableEvalScoringRule_def, youdenIndex_zero_zero c hd] at heq
  simp only [Nat.cast_zero, zero_add, zero_mul, one_div, inv_mul_cancel_left₀ hc',
    inv_mul_cancel_left₀ hd'] at heq
  linarith

/-- When $b = c = 0$ and $0 < a, 0 < d$, Youden's index equals $1$. -/
lemma youdenIndex_zero_mid {a d : ℕ} (ha : 0 < a) (hd : 0 < d) : youdenIndex a 0 0 d = 1 := by
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [youdenIndex_def]
  simp [div_self ha', div_self hd']

/-- Case $b = c = 0$ for `tableEvalScoringRule`: for positive counts $a, d$, equating
`tableEvalScoringRule S a 0 0 d` with `youdenIndex a 0 0 d` gives
$S(\mathrm{single}\ 1, 1) - S(\mathrm{single}\ 0, 0) = 1$. -/
lemma tableEvalScoringRule_zero_mid_eq
    {S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ} {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (heq : tableEvalScoringRule S a 0 0 d = youdenIndex a 0 0 d) :
    S (Convexity.StdSimplex.single 1) 1 - S (Convexity.StdSimplex.single 0) 0 = 1 := by
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [tableEvalScoringRule_def, youdenIndex_zero_mid ha hd] at heq
  simp only [Nat.cast_zero, add_zero, zero_add, zero_mul, ratioSimplex_zero_right ha,
    ratioSimplex_zero_left d, one_div, inv_mul_cancel_left₀ ha', inv_mul_cancel_left₀ hd'] at heq
  exact heq

/-- Case $b = c = 0$ for `sourceTableEvalScoringRule`: for positive counts $a, d$, equating
`sourceTableEvalScoringRule S a 0 0 d` with `youdenIndex a 0 0 d` gives
$S(\mathrm{single}\ 1, 1) - S(\mathrm{single}\ 0, 1) = 1$. -/
lemma sourceTableEvalScoringRule_zero_mid_eq
    {S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ} {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (heq : sourceTableEvalScoringRule S a 0 0 d = youdenIndex a 0 0 d) :
    S (Convexity.StdSimplex.single 1) 1 - S (Convexity.StdSimplex.single 0) 1 = 1 := by
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [sourceTableEvalScoringRule_def, youdenIndex_zero_mid ha hd] at heq
  simp only [Nat.cast_zero, add_zero, zero_add, zero_mul, ratioSimplex_zero_right ha,
    ratioSimplex_zero_left d, one_div, inv_mul_cancel_left₀ ha', inv_mul_cancel_left₀ hd'] at heq
  exact heq

/-- When $a = d = 0$, Youden's index equals $-1$. -/
lemma youdenIndex_zero_outer (b c : ℕ) : youdenIndex 0 b c 0 = -1 := by
  rw [youdenIndex_def]
  simp

/-- Case $a = d = 0$ for `tableEvalScoringRule`: for positive counts $b, c$, equating
`tableEvalScoringRule S 0 b c 0` with `youdenIndex 0 b c 0` gives
$S(\mathrm{single}\ 1, 1) - S(\mathrm{single}\ 0, 0) = -1$. -/
lemma tableEvalScoringRule_zero_outer_eq
    {S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ} {b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (heq : tableEvalScoringRule S 0 b c 0 = youdenIndex 0 b c 0) :
    S (Convexity.StdSimplex.single 1) 1 - S (Convexity.StdSimplex.single 0) 0 = -1 := by
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  rw [tableEvalScoringRule_def, youdenIndex_zero_outer b c] at heq
  simp only [Nat.cast_zero, zero_add, add_zero, zero_mul, ratioSimplex_zero_left b,
    ratioSimplex_zero_right hc, one_div, inv_mul_cancel_left₀ hb', inv_mul_cancel_left₀ hc'] at heq
  exact heq

/-- Case $a = d = 0$ for `sourceTableEvalScoringRule`: for positive counts $b, c$, equating
`sourceTableEvalScoringRule S 0 b c 0` with `youdenIndex 0 b c 0` gives
$S(\mathrm{single}\ 1, 0) - S(\mathrm{single}\ 0, 0) = -1$. -/
lemma sourceTableEvalScoringRule_zero_outer_eq
    {S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ} {b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (heq : sourceTableEvalScoringRule S 0 b c 0 = youdenIndex 0 b c 0) :
    S (Convexity.StdSimplex.single 1) 0 - S (Convexity.StdSimplex.single 0) 0 = -1 := by
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  rw [sourceTableEvalScoringRule_def, youdenIndex_zero_outer b c] at heq
  simp only [Nat.cast_zero, zero_add, add_zero, zero_mul, ratioSimplex_zero_left b,
    ratioSimplex_zero_right hc, one_div, inv_mul_cancel_left₀ hb', inv_mul_cancel_left₀ hc'] at heq
  exact heq

/-- **Theorem 3.2 (sample-faithful generalized Tjur evaluation, arbitrary scoring rules)**: for the
sample-faithful evaluation `tableEvalScoringRule`, no real-valued binary scoring rule $S$ (even
without continuity) can equal `youdenIndex` on both `(1, 0, 0, 1)` and `(0, 1, 1, 0)`. -/
theorem no_scoringRule_eval_eq_youdenIndex :
    ¬ ∃ S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ,
      ∀ a b c d : ℕ, (a, b, c, d) ∈ admissibleTables →
        tableEvalScoringRule S a b c d = youdenIndex a b c d := by
  rintro ⟨S, hS⟩
  have h1 := tableEvalScoringRule_zero_mid_eq (by decide : 0 < 1) (by decide : 0 < 1)
    (hS 1 0 0 1 (by simp))
  have h2 := tableEvalScoringRule_zero_outer_eq (by decide : 0 < 1) (by decide : 0 < 1)
    (hS 0 1 1 0 (by simp))
  linarith

/-- **Theorem 3.2 (sample-faithful generalized Tjur evaluation, continuous scoring rules)**: there
is no continuous real-valued binary scoring rule $S : \Delta_1 \times \{0, 1\} \to \mathbb{R}$
whose generalized Tjur evaluation `tableEvalScoringRule S a b c d` equals `youdenIndex a b c d`
for all $(a, b, c, d) \in \mathcal{A}$. -/
theorem no_continuousScoringRule_eval_eq_youdenIndex :
    ¬ ∃ S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ,
      IsContinuousScoringRule S ∧
      ∀ a b c d : ℕ, (a, b, c, d) ∈ admissibleTables →
        tableEvalScoringRule S a b c d = youdenIndex a b c d := by
  rintro ⟨S, _hcont, hS⟩
  exact no_scoringRule_eval_eq_youdenIndex ⟨S, hS⟩

/-- **Theorem 3.2 (sample-level formulation)**: there is no continuous real-valued binary scoring
rule $S : \Delta_1 \times \{0, 1\} \to \mathbb{R}$ such that `evalScoringRule S` at the logistic
regression predictions `logisticPredSimplex` equals `youdenIndex` for all admissible binary
samples $(\hat{y}, y)$. -/
theorem no_continuousScoringRule_sampleEval_eq_youdenIndex :
    ¬ ∃ S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ,
      IsContinuousScoringRule S ∧
      ∀ (n : ℕ) (yhat y : Fin n → Fin 2),
        (countTP yhat y, countFP yhat y, countFN yhat y, countTN yhat y) ∈ admissibleTables →
        evalScoringRule S
            (fun i ↦ logisticPredSimplex (countTP yhat y) (countFP yhat y)
              (countFN yhat y) (countTN yhat y) (yhat i)) y =
          youdenIndex (countTP yhat y) (countFP yhat y) (countFN yhat y) (countTN yhat y) := by
  rintro ⟨S, hcont, hS⟩
  refine no_continuousScoringRule_eval_eq_youdenIndex ⟨S, hcont, fun a b c d hadm ↦ ?_⟩
  obtain ⟨yhat, y, ha, hb, hc, hd⟩ := exists_sample_of_contingencyCounts a b c d
  have hadm' :
      (countTP yhat y, countFP yhat y, countFN yhat y, countTN yhat y) ∈ admissibleTables := by
    simpa [ha, hb, hc, hd] using hadm
  have hsample := hS (a + b + c + d) yhat y hadm'
  rw [evalScoringRule_logisticPredSimplex_eq_tableEvalScoringRule, ha, hb, hc, hd] at hsample
  exact hsample

/-- **Theorem 3.2 (verbatim printed expression `\label{gen_Tjur_applied}`)**: there is no
continuous real-valued binary scoring rule $S : \Delta_1 \times \{0, 1\} \to \mathbb{R}$ such that
`sourceTableEvalScoringRule S a b c d` equals `youdenIndex a b c d` for all
$(a, b, c, d) \in \mathcal{A}$. -/
theorem no_continuousScoringRule_sourceTableEval_eq_youdenIndex :
    ¬ ∃ S : Convexity.StdSimplex ℝ (Fin 2) → Fin 2 → ℝ,
      IsContinuousScoringRule S ∧
      ∀ a b c d : ℕ, (a, b, c, d) ∈ admissibleTables →
        sourceTableEvalScoringRule S a b c d = youdenIndex a b c d := by
  rintro ⟨S, hcont, hS⟩
  have hsymm := eq_of_eq_ratioSimplex_of_isContinuousScoringRule hcont
    fun c d hc hd ↦ sourceTableEvalScoringRule_zero_zero_eq hc hd
      (hS 0 0 c d (by simp [hc.ne', hd.ne']))
  have h1 := sourceTableEvalScoringRule_zero_mid_eq (by decide : 0 < 1) (by decide : 0 < 1)
    (hS 1 0 0 1 (by simp))
  have h2 := sourceTableEvalScoringRule_zero_outer_eq (by decide : 0 < 1) (by decide : 0 < 1)
    (hS 0 1 1 0 (by simp))
  rw [hsymm (Convexity.StdSimplex.single 1), hsymm (Convexity.StdSimplex.single 0)] at h2
  linarith

end Papers.arxiv_2411_05391
