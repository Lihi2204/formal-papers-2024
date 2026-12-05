module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harvey Diamond, Mark Kon, Louise Raphael,
   "Asymptotic Lower Bounds for the Feedback Arc Set Problem in Random Graphs",
   arXiv:2409.16443, https://arxiv.org/abs/2409.16443, DOI:
   https://doi.org/10.61091/jcmcc128-17. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Papers.arxiv_2409_16443.BasicInequalities

/-!
# Asymptotic Lower Bounds for the Feedback Arc Set Problem in Random Oriented Graphs

This module formalizes Sections 3 and 4 of Harvey Diamond, Mark Kon, and Louise Raphael,
*Asymptotic Lower Bounds for the Feedback Arc Set Problem in Random Graphs* (`arXiv:2409.16443`):

1. **Stirling upper bound and constant-factor rounding** (`log_factorial_le_stirling_upper`,
   `factorial_le_sqrt_two_pi_mul_exp`, `sqrt_two_pi_mul_exp_neg_add_inv_twelve_le_three`):
   proves the upper bound
   `log (n!) ≤ n log n - n + (1 / 2) log (2 π n) + 1 / (12 n)` for `n ≥ 1` from Mathlib's
   Stirling sequence estimates and establishes the constant rounding
   `√(2 π n) exp (-n + 1 / (12 n)) ≤ 3 √n exp (-n)`.
2. **Average vertex degree and Theorem 3.1** (`avgDegree`,
   `avgDegree_eq_sum_inDegree_add_outDegree_div`, `fasDeviation`, `fasLowerThreshold`,
   `measureReal_fasLeEvent_fasLowerThreshold_le_stirling_bound`,
   `measureReal_fasLeEvent_fasLowerThreshold_le_three_mul_sqrt_mul_exp_neg`,
   `fasGeEvent`, `fasGtEvent`,
   `one_sub_three_mul_sqrt_mul_exp_neg_le_measureReal_fasGeEvent`,
   `one_sub_three_mul_sqrt_mul_exp_neg_le_measureReal_fasGtEvent`,
   `tendsto_three_mul_sqrt_mul_exp_neg_zero`,
   `tendsto_one_sub_three_mul_sqrt_mul_exp_neg_one`):
   defines the average vertex degree `Δ_av = 2 M / n` and connects it to the sum of vertex
   in-degrees and out-degrees, proves the intermediate upper-tail bound from the proof of
   Theorem 3.1, and establishes the main probabilistic lower bound
   `Pr(Y^* ≥ M (1 / 2 - √(log n / Δ_av))) ≥ 1 - 3 √n exp (-n)` (Theorem 3.1).
3. **Asymptotic concentration near `M / 2` (Corollary 3.1.1 and Section 1 limit)**
   (`tendsto_measureReal_fasGeEvent_one`, `tendsto_measureReal_fasGtEvent_one`):
   proves that for every `ε > 0`, if `n log n / M(n) → 0` as `n → ∞` (with
   `0 < M(n) ≤ n.choose 2` eventually), then `Pr(Y^* ≥ M(n) (1 / 2 - ε)) → 1` and
   `Pr(Y^* > (M(n) / 2) (1 - ε)) → 1` as `n → ∞`.
4. **Section 4 comparison curves and non-vacuity witnesses** (`fasLowerBoundCurve`,
   `fasHeuristicCurve`, `erdosRenyiExpectedEdges`,
   `exists_tournament_sequence_corollary_witness`, `exists_positive_threshold_witness`):
   formalizes the theoretical lower-bound curve and the half-deviation heuristic curve compared
   against Hanauer's experimental data in Section 4, and provides concrete non-vacuity witnesses for
   Theorem 3.1 and Corollary 3.1.1.

## Main declarations

- `Papers.arxiv_2409_16443.log_factorial_le_stirling_upper`
- `Papers.arxiv_2409_16443.factorial_le_sqrt_two_pi_mul_exp`
- `Papers.arxiv_2409_16443.sqrt_two_pi_mul_exp_neg_add_inv_twelve_le_three`
- `Papers.arxiv_2409_16443.avgDegree`, `Papers.arxiv_2409_16443.fasDeviation`,
  `Papers.arxiv_2409_16443.fasLowerThreshold`
- `Papers.arxiv_2409_16443.avgDegree_eq_sum_inDegree_add_outDegree_div`
- `Papers.arxiv_2409_16443.measureReal_fasLeEvent_fasLowerThreshold_le_stirling_bound`
- `Papers.arxiv_2409_16443.measureReal_fasLeEvent_fasLowerThreshold_le_three_mul_sqrt_mul_exp_neg`
- `Papers.arxiv_2409_16443.fasGeEvent`, `Papers.arxiv_2409_16443.fasGtEvent`
- `Papers.arxiv_2409_16443.one_sub_three_mul_sqrt_mul_exp_neg_le_measureReal_fasGeEvent`
- `Papers.arxiv_2409_16443.one_sub_three_mul_sqrt_mul_exp_neg_le_measureReal_fasGtEvent`
- `Papers.arxiv_2409_16443.tendsto_three_mul_sqrt_mul_exp_neg_zero`
- `Papers.arxiv_2409_16443.tendsto_one_sub_three_mul_sqrt_mul_exp_neg_one`
- `Papers.arxiv_2409_16443.tendsto_measureReal_fasGeEvent_one`
- `Papers.arxiv_2409_16443.tendsto_measureReal_fasGtEvent_one`
- `Papers.arxiv_2409_16443.fasLowerBoundCurve`, `Papers.arxiv_2409_16443.fasHeuristicCurve`,
  `Papers.arxiv_2409_16443.erdosRenyiExpectedEdges`
- `Papers.arxiv_2409_16443.exists_tournament_sequence_corollary_witness`
- `Papers.arxiv_2409_16443.exists_positive_threshold_witness`

## Source correspondence

- `main.tex` (`arXiv:2409.16443`, `Publication Date: 2025-07-09`):
  - Section 3, Theorem 3.1 (`L190–202`): `log_factorial_le_stirling_upper`,
    `factorial_le_sqrt_two_pi_mul_exp`, `sqrt_two_pi_mul_exp_neg_add_inv_twelve_le_three`,
    `avgDegree`, `avgDegree_eq_sum_inDegree_add_outDegree_div`, `fasDeviation`, `fasLowerThreshold`,
    `measureReal_fasLeEvent_fasLowerThreshold_le_stirling_bound`,
    `measureReal_fasLeEvent_fasLowerThreshold_le_three_mul_sqrt_mul_exp_neg`,
    `one_sub_three_mul_sqrt_mul_exp_neg_le_measureReal_fasGeEvent`,
    `one_sub_three_mul_sqrt_mul_exp_neg_le_measureReal_fasGtEvent`,
    `tendsto_three_mul_sqrt_mul_exp_neg_zero`,
    `tendsto_one_sub_three_mul_sqrt_mul_exp_neg_one`.
  - Section 1 (`L102`) & Section 3, Corollary 3.1.1 (`L206–208`):
    `tendsto_measureReal_fasGeEvent_one`, `tendsto_measureReal_fasGtEvent_one`.
  - Section 4 (`L214–226`): `fasLowerBoundCurve`, `fasHeuristicCurve`, `erdosRenyiExpectedEdges`,
    `fasHeuristicCurve_eq_midpoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_16443

open Digraph Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset Nat Topology

/-! ### 1. Stirling Upper Bound and Constant Factor Rounding -/

section StirlingUpperBound

private noncomputable def stirlingLowerSeq (k : ℕ) : ℝ :=
  Real.log (Stirling.stirlingSeq (k + 1)) - 1 / (12 * ((k + 1 : ℕ) : ℝ))

private lemma monotone_stirlingLowerSeq : Monotone stirlingLowerSeq := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  dsimp only [stirlingLowerSeq]
  have hdiff := Stirling.log_stirlingSeq_sdiff_le (k + 1)
  have hpos1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
  have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have hfrac :
      1 / (12 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) =
        1 / (12 * ((k + 1 : ℕ) : ℝ)) - 1 / (12 * ((k + 1 + 1 : ℕ) : ℝ)) := by
    rw [hcast]
    field_simp [hpos1.ne', hpos2.ne']
    ring
  linarith

private lemma tendsto_stirlingLowerSeq :
    Tendsto stirlingLowerSeq atTop (𝓝 (Real.log (Real.sqrt Real.pi))) := by
  have h1 : Tendsto (fun k : ℕ ↦ Stirling.stirlingSeq (k + 1)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)
  have hlog :
      Tendsto (fun k : ℕ ↦ Real.log (Stirling.stirlingSeq (k + 1)))
        atTop (𝓝 (Real.log (Real.sqrt Real.pi))) :=
    (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp h1
  have hinv : Tendsto (fun k : ℕ ↦ 1 / (12 * ((k + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k : ℕ ↦ 12 * ((k + 1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop (by norm_num)
    exact (tendsto_inv_atTop_zero.comp hmul).congr fun _ ↦ by simp [one_div]
  have hsub := hlog.sub hinv
  rw [sub_zero] at hsub
  exact hsub

/-- **Stirling's upper bound (`main.tex:196`)**: for every `n ≥ 1`,
`log (n!) ≤ n log n - n + (1 / 2) log (2 π n) + 1 / (12 n)`. -/
theorem log_factorial_le_stirling_upper {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n ! : ℝ) ≤
      (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) +
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * (n : ℝ)) + 1 / (12 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : stirlingLowerSeq (n - 1) ≤ Real.log (Real.sqrt Real.pi) :=
    monotone_stirlingLowerSeq.ge_of_tendsto tendsto_stirlingLowerSeq (n - 1)
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  dsimp only [stirlingLowerSeq] at hle
  rw [hsub, Real.log_sqrt Real.pi_pos.le, Stirling.log_stirlingSeq_formula] at hle
  have hlog_div : Real.log ((n : ℝ) / Real.exp 1) = Real.log (n : ℝ) - 1 := by
    rw [Real.log_div hn_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have hlog_mul :
      Real.log (2 * Real.pi * (n : ℝ)) = Real.log (2 * (n : ℝ)) + Real.log Real.pi := by
    rw [show 2 * Real.pi * (n : ℝ) = (2 * (n : ℝ)) * Real.pi by ring,
      Real.log_mul (by positivity) Real.pi_pos.ne']
  rw [hlog_div] at hle
  linarith

/-- **Exponential form of Stirling's upper bound (`main.tex:196`)**:
for every `n ≥ 1`,
`n! ≤ √(2 π n) * exp (n log n - n + 1 / (12 n))`. -/
theorem factorial_le_sqrt_two_pi_mul_exp {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ) ≤
      Real.sqrt (2 * Real.pi * (n : ℝ)) *
        Real.exp ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 / (12 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h2pi_pos : 0 < 2 * Real.pi * (n : ℝ) := by positivity
  rw [← Real.exp_log hfact_pos]
  calc
    Real.exp (Real.log (n ! : ℝ))
      ≤ Real.exp ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) +
          (1 / 2 : ℝ) * Real.log (2 * Real.pi * (n : ℝ)) + 1 / (12 * (n : ℝ))) :=
        Real.exp_le_exp.mpr (log_factorial_le_stirling_upper hn)
    _ = Real.exp ((1 / 2 : ℝ) * Real.log (2 * Real.pi * (n : ℝ))) *
          Real.exp ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 / (12 * (n : ℝ))) := by
        rw [← Real.exp_add]
        ring_nf
    _ = Real.sqrt (2 * Real.pi * (n : ℝ)) *
          Real.exp ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 / (12 * (n : ℝ))) := by
        congr 1
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h2pi_pos]
        ring_nf

/-- **Constant-factor rounding (`main.tex:199–200`)**: for every
`n : ℕ`,
`√(2 π n) * exp (-n + 1 / (12 n)) ≤ 3 * √n * exp (-n)`. -/
theorem sqrt_two_pi_mul_exp_neg_add_inv_twelve_le_three (n : ℕ) :
    Real.sqrt (2 * Real.pi * (n : ℝ)) * Real.exp (-(n : ℝ) + 1 / (12 * (n : ℝ))) ≤
      3 * Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ)) := by
  by_cases hn0 : n = 0
  · subst hn0
    simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hinv_le : 1 / (12 * (n : ℝ)) ≤ 1 / 12 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      linarith
    have hexp_12 : Real.exp (1 / 12 : ℝ) ≤ 12 / 11 := by
      have h1 : (11 / 12 : ℝ) ≤ Real.exp (-1 / 12 : ℝ) := by
        linarith [Real.add_one_le_exp (-1 / 12 : ℝ)]
      have hmul : (11 / 12 : ℝ) * Real.exp (1 / 12 : ℝ) ≤ 1 := by
        calc
          (11 / 12 : ℝ) * Real.exp (1 / 12 : ℝ)
            ≤ Real.exp (-1 / 12 : ℝ) * Real.exp (1 / 12 : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = 1 := by
            rw [← Real.exp_add]
            norm_num
      linarith
    have hsqrt_2pi : Real.sqrt (2 * Real.pi) ≤ 11 / 4 := by
      have hpi : 2 * Real.pi ≤ (11 / 4 : ℝ) ^ 2 := by
        linarith [Real.pi_lt_d2]
      exact (Real.sqrt_le_sqrt hpi).trans_eq (Real.sqrt_sq (by norm_num))
    have hprod : Real.sqrt (2 * Real.pi) * Real.exp (1 / (12 * (n : ℝ))) ≤ 3 := by
      calc
        Real.sqrt (2 * Real.pi) * Real.exp (1 / (12 * (n : ℝ)))
          ≤ (11 / 4 : ℝ) * (12 / 11 : ℝ) :=
            mul_le_mul hsqrt_2pi ((Real.exp_le_exp.mpr hinv_le).trans hexp_12)
              (Real.exp_pos _).le (by norm_num)
        _ = 3 := by norm_num
    rw [Real.sqrt_mul (by positivity), Real.exp_add]
    calc
      (Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ)) *
          (Real.exp (-(n : ℝ)) * Real.exp (1 / (12 * (n : ℝ))))
        = (Real.sqrt (2 * Real.pi) * Real.exp (1 / (12 * (n : ℝ)))) *
            (Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ))) := by ring
      _ ≤ 3 * (Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ))) :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = 3 * Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ)) := by ring

end StirlingUpperBound

/-! ### 2. Average Vertex Degree and Theorem 3.1 -/

section Theorem31

/-- The average vertex degree `Δ_av = 2 M / n` of an `n`-vertex graph with `M` edges
(`main.tex:70, 190`). -/
noncomputable def avgDegree (n M : ℕ) : ℝ :=
  2 * (M : ℝ) / (n : ℝ)

/-- Definitional unfolding of `avgDegree`. -/
lemma avgDegree_def (n M : ℕ) :
    avgDegree n M = 2 * (M : ℝ) / (n : ℝ) := by
  rfl

/-- On any digraph `D` on `Fin n` with `D.arcCount = M`, the average over all vertices `v : Fin n`
of the total vertex degree `D.inDegree v + D.outDegree v` (`main.tex:81`) equals `avgDegree n M`. -/
theorem avgDegree_eq_sum_inDegree_add_outDegree_div {n M : ℕ} {D : Digraph (Fin n)}
    (hD : D.arcCount = M) :
    (∑ v : Fin n, ((D.inDegree v : ℝ) + (D.outDegree v : ℝ))) / (n : ℝ) = avgDegree n M := by
  rw [avgDegree_def, Finset.sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
    Digraph.sum_inDegree_eq_arcCount, Digraph.sum_outDegree_eq_arcCount, hD, two_mul]

/-- The feedback-arc deviation ratio `t = √(log n / Δ_av)` chosen in the proof of Theorem 3.1
(`main.tex:196`). -/
noncomputable def fasDeviation (n M : ℕ) : ℝ :=
  Real.sqrt (Real.log (n : ℝ) / avgDegree n M)

/-- Definitional unfolding of `fasDeviation`. -/
lemma fasDeviation_def (n M : ℕ) :
    fasDeviation n M = Real.sqrt (Real.log (n : ℝ) / avgDegree n M) := by
  rfl

/-- `fasDeviation n M` is always non-negative. -/
theorem fasDeviation_nonneg (n M : ℕ) : 0 ≤ fasDeviation n M := by
  rw [fasDeviation_def]
  exact Real.sqrt_nonneg _

/-- Equivalent form `fasDeviation n M = √(n log n / (2 M))` noted at
`main.tex:205`. -/
theorem fasDeviation_eq_sqrt_mul_log_div (n M : ℕ) :
    fasDeviation n M = Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / (2 * (M : ℝ))) := by
  rw [fasDeviation_def, avgDegree_def, div_div_eq_mul_div, mul_comm (Real.log (n : ℝ))]

/-- The lower-bound threshold `M (1 / 2 - √(log n / Δ_av))` of Theorem 3.1
(`main.tex:191, 199`). -/
noncomputable def fasLowerThreshold (n M : ℕ) : ℝ :=
  (M : ℝ) * (1 / 2 - fasDeviation n M)

/-- Definitional unfolding of `fasLowerThreshold`. -/
lemma fasLowerThreshold_def (n M : ℕ) :
    fasLowerThreshold n M = (M : ℝ) * (1 / 2 - fasDeviation n M) := by
  rfl

/-- **Intermediate Stirling tail bound in the proof of Theorem 3.1
(`main.tex:199`, first inequality)**: for `0 < M`,
`Pr(Y^* ≤ M (1 / 2 - √(log n / Δ_av))) ≤ √(2 π n) * exp (-n + 1 / (12 n))`. -/
theorem measureReal_fasLeEvent_fasLowerThreshold_le_stirling_bound {n M : ℕ} (hM : 0 < M) :
    (orientedErdosRenyiMeasure n M).real (fasLeEvent n (fasLowerThreshold n M)) ≤
      Real.sqrt (2 * Real.pi * (n : ℝ)) * Real.exp (-(n : ℝ) + 1 / (12 * (n : ℝ))) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hgt : (0 : ℕ).choose 2 < M := by simpa using hM
    rw [orientedErdosRenyiMeasure_of_gt hgt, measureReal_zero, Pi.zero_apply]
    simp
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hEq1 := measureReal_fasLeEvent_le_factorial_mul_exp n M (fasDeviation_nonneg n M)
    rw [← fasLowerThreshold_def] at hEq1
    have hcancel : 2 * (M : ℝ) * (fasDeviation n M) ^ 2 = (n : ℝ) * Real.log (n : ℝ) := by
      rw [fasDeviation_eq_sqrt_mul_log_div, Real.sq_sqrt (by positivity)]
      field_simp [hM_pos.ne']
    have hexp_eq :
        -2 * (M : ℝ) * (fasDeviation n M) ^ 2 = -((n : ℝ) * Real.log (n : ℝ)) := by
      linarith
    calc
      (orientedErdosRenyiMeasure n M).real (fasLeEvent n (fasLowerThreshold n M))
        ≤ (n ! : ℝ) * Real.exp (-2 * (M : ℝ) * (fasDeviation n M) ^ 2) := hEq1
      _ = (n ! : ℝ) * Real.exp (-((n : ℝ) * Real.log (n : ℝ))) := by rw [hexp_eq]
      _ ≤ (Real.sqrt (2 * Real.pi * (n : ℝ)) *
            Real.exp ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 / (12 * (n : ℝ)))) *
            Real.exp (-((n : ℝ) * Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right (factorial_le_sqrt_two_pi_mul_exp hn1) (Real.exp_pos _).le
      _ = Real.sqrt (2 * Real.pi * (n : ℝ)) *
            Real.exp (-(n : ℝ) + 1 / (12 * (n : ℝ))) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring

/-- **Intermediate tail bound in the proof of Theorem 3.1
(`main.tex:199`, second inequality)**: for `0 < M`,
`Pr(Y^* ≤ M (1 / 2 - √(log n / Δ_av))) ≤ 3 * √n * exp (-n)`. -/
theorem measureReal_fasLeEvent_fasLowerThreshold_le_three_mul_sqrt_mul_exp_neg {n M : ℕ}
    (hM : 0 < M) :
    (orientedErdosRenyiMeasure n M).real (fasLeEvent n (fasLowerThreshold n M)) ≤
      3 * Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ)) :=
  (measureReal_fasLeEvent_fasLowerThreshold_le_stirling_bound hM).trans
    (sqrt_two_pi_mul_exp_neg_add_inv_twelve_le_three n)

/-- The event `{D | k ≤ Y^*(D)}` on `Digraph (Fin n)` where the minimum feedback arc set has size
at least `k`. -/
def fasGeEvent (n : ℕ) (k : ℝ) : Set (Digraph (Fin n)) :=
  {D : Digraph (Fin n) | k ≤ (D.feedbackArcNumber : ℝ)}

/-- Definitional unfolding of `fasGeEvent`. -/
lemma fasGeEvent_def (n : ℕ) (k : ℝ) :
    fasGeEvent n k = {D : Digraph (Fin n) | k ≤ (D.feedbackArcNumber : ℝ)} := by
  rfl

/-- Membership characterization for `fasGeEvent`. -/
@[simp, grind =]
theorem mem_fasGeEvent_iff {n : ℕ} {k : ℝ} {D : Digraph (Fin n)} :
    D ∈ fasGeEvent n k ↔ k ≤ (D.feedbackArcNumber : ℝ) := by
  rfl

/-- The event `{D | k < Y^*(D)}` on `Digraph (Fin n)` where the minimum feedback arc set has size
strictly greater than `k`. -/
def fasGtEvent (n : ℕ) (k : ℝ) : Set (Digraph (Fin n)) :=
  {D : Digraph (Fin n) | k < (D.feedbackArcNumber : ℝ)}

/-- Definitional unfolding of `fasGtEvent`. -/
lemma fasGtEvent_def (n : ℕ) (k : ℝ) :
    fasGtEvent n k = {D : Digraph (Fin n) | k < (D.feedbackArcNumber : ℝ)} := by
  rfl

/-- Membership characterization for `fasGtEvent`. -/
@[simp, grind =]
theorem mem_fasGtEvent_iff {n : ℕ} {k : ℝ} {D : Digraph (Fin n)} :
    D ∈ fasGtEvent n k ↔ k < (D.feedbackArcNumber : ℝ) := by
  rfl

/-- The complement of `fasLeEvent n k` is `fasGtEvent n k`. -/
@[simp]
theorem compl_fasLeEvent (n : ℕ) (k : ℝ) : (fasLeEvent n k)ᶜ = fasGtEvent n k := by
  ext D
  simp [mem_fasLeEvent_iff, mem_fasGtEvent_iff]

/-- `fasGtEvent n k` is contained in `fasGeEvent n k`. -/
theorem fasGtEvent_subset_fasGeEvent (n : ℕ) (k : ℝ) :
    fasGtEvent n k ⊆ fasGeEvent n k :=
  fun _ h ↦ mem_fasGeEvent_iff.mpr (le_of_lt (mem_fasGtEvent_iff.mp h))

/-- **Strict lower-bound form of Theorem 3.1**: for `0 < M ≤ n.choose 2`,
`1 - 3 * √n * exp (-n) ≤ Pr(Y^* > M (1 / 2 - √(log n / Δ_av)))`. -/
theorem one_sub_three_mul_sqrt_mul_exp_neg_le_measureReal_fasGtEvent {n M : ℕ}
    (hM0 : 0 < M) (hM : M ≤ n.choose 2) :
    1 - 3 * Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ)) ≤
      (orientedErdosRenyiMeasure n M).real (fasGtEvent n (fasLowerThreshold n M)) := by
  have : IsProbabilityMeasure (orientedErdosRenyiMeasure n M) :=
    isProbabilityMeasure_orientedErdosRenyiMeasure hM
  rw [← compl_fasLeEvent,
    probReal_compl_eq_one_sub (measurableSet_fasLeEvent n (fasLowerThreshold n M))]
  linarith [measureReal_fasLeEvent_fasLowerThreshold_le_three_mul_sqrt_mul_exp_neg (n := n) hM0]

/-- **Theorem 3.1 (`main.tex:190–202`)**: for any `n : ℕ` and
`M ≤ n.choose 2`, if `Δ_av = 2 M / n` denotes the average vertex degree and `Y^*` is the size of
the minimum feedback arc set under `orientedErdosRenyiMeasure n M`, then
`Pr(Y^* ≥ M (1 / 2 - √(log n / Δ_av))) ≥ 1 - 3 * √n * exp (-n)`. -/
theorem one_sub_three_mul_sqrt_mul_exp_neg_le_measureReal_fasGeEvent {n M : ℕ}
    (hM : M ≤ n.choose 2) :
    1 - 3 * Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ)) ≤
      (orientedErdosRenyiMeasure n M).real (fasGeEvent n (fasLowerThreshold n M)) := by
  have : IsProbabilityMeasure (orientedErdosRenyiMeasure n M) :=
    isProbabilityMeasure_orientedErdosRenyiMeasure hM
  by_cases hM0 : M = 0
  · subst hM0
    have huniv : fasGeEvent n (fasLowerThreshold n 0) = Set.univ := by
      ext D
      simp [fasLowerThreshold_def]
    rw [huniv, probReal_univ]
    have hnonneg : 0 ≤ 3 * Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ)) := by positivity
    linarith
  · exact (one_sub_three_mul_sqrt_mul_exp_neg_le_measureReal_fasGtEvent
      (Nat.pos_of_ne_zero hM0) hM).trans
      (measureReal_mono (fasGtEvent_subset_fasGeEvent n (fasLowerThreshold n M))
        (measure_ne_top _ _))

/-- The error bound `3 * √n * exp (-n)` in Theorem 3.1 tends to `0` as `n → ∞`. -/
theorem tendsto_three_mul_sqrt_mul_exp_neg_zero :
    Tendsto (fun n : ℕ ↦ 3 * Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ (1 : ℕ) * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h1_nat : Tendsto (fun n : ℕ ↦ 3 * ((n : ℝ) * Real.exp (-(n : ℝ)))) atTop (𝓝 0) := by
    simpa using (h1.comp tendsto_natCast_atTop_atTop).const_mul 3
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) h1_nat
  have hsqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    rcases n with _ | n
    · simp
    · have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      exact (Real.sqrt_le_sqrt (by nlinarith : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2)).trans_eq
        (Real.sqrt_sq (by positivity))
  calc
    3 * Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ))
      ≤ 3 * (n : ℝ) * Real.exp (-(n : ℝ)) := by gcongr
    _ = 3 * ((n : ℝ) * Real.exp (-(n : ℝ))) := by ring

/-- The probability lower bound `1 - 3 * √n * exp (-n)` in Theorem 3.1 converges to `1` as
`n → ∞` (`main.tex:200`). -/
theorem tendsto_one_sub_three_mul_sqrt_mul_exp_neg_one :
    Tendsto (fun n : ℕ ↦ 1 - 3 * Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ))) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.sub tendsto_three_mul_sqrt_mul_exp_neg_zero

end Theorem31

/-! ### 3. Corollary 3.1.1 and Asymptotic Concentration Near `M / 2` -/

section Corollary311

/-- **Strict form of Corollary 3.1.1 (`main.tex:102, 206–208`)**:
for any `ε > 0` and edge-count sequence `M : ℕ → ℕ` with `0 < M n ≤ n.choose 2` eventually, if
`n log n / M n → 0` as `n → ∞`, then
`Pr(Y^* > (M n / 2) * (1 - ε)) → 1` as `n → ∞`. -/
theorem tendsto_measureReal_fasGtEvent_one {ε : ℝ} (hε : 0 < ε) {M : ℕ → ℕ}
    (hM : ∀ᶠ n : ℕ in atTop, 0 < M n ∧ M n ≤ n.choose 2)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ) / (M n : ℝ)) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦
        (orientedErdosRenyiMeasure n (M n)).real
          (fasGtEvent n (((M n : ℝ) / 2) * (1 - ε))))
      atTop (𝓝 1) := by
  have hdev_lim : Tendsto (fun n : ℕ ↦ fasDeviation n (M n)) atTop (𝓝 0) := by
    have hhalf :
        Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ((n : ℝ) * Real.log (n : ℝ) / (M n : ℝ)))
          atTop (𝓝 0) := by
      simpa using hlim.const_mul (1 / 2 : ℝ)
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hhalf
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [fasDeviation_eq_sqrt_mul_log_div]
    congr 1
    ring
  have hdev_ev : ∀ᶠ n : ℕ in atTop, fasDeviation n (M n) ≤ ε / 4 :=
    hdev_lim.eventually (ge_mem_nhds (by positivity))
  have h_ev_bounds :
      ∀ᶠ n : ℕ in atTop,
        1 - 3 * Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ)) ≤
          (orientedErdosRenyiMeasure n (M n)).real
            (fasGtEvent n (((M n : ℝ) / 2) * (1 - ε))) ∧
        (orientedErdosRenyiMeasure n (M n)).real
          (fasGtEvent n (((M n : ℝ) / 2) * (1 - ε))) ≤ 1 := by
    filter_upwards [hM, hdev_ev] with n ⟨hMn_pos, hMn_le⟩ hdev
    have : IsProbabilityMeasure (orientedErdosRenyiMeasure n (M n)) :=
      isProbabilityMeasure_orientedErdosRenyiMeasure hMn_le
    refine ⟨?_, ?_⟩
    · have hsub :
          fasGeEvent n (fasLowerThreshold n (M n)) ⊆
            fasGtEvent n (((M n : ℝ) / 2) * (1 - ε)) := by
        intro D hD
        rw [mem_fasGeEvent_iff, fasLowerThreshold_def] at hD
        rw [mem_fasGtEvent_iff]
        have hM_pos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr hMn_pos
        have hstrict :
            ((M n : ℝ) / 2) * (1 - ε) < (M n : ℝ) * (1 / 2 - fasDeviation n (M n)) := by
          nlinarith
        exact hstrict.trans_le hD
      exact (one_sub_three_mul_sqrt_mul_exp_neg_le_measureReal_fasGeEvent hMn_le).trans
        (measureReal_mono hsub (measure_ne_top _ _))
    · simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_one_sub_three_mul_sqrt_mul_exp_neg_one tendsto_const_nhds
    (h_ev_bounds.mono fun _ h ↦ h.1) (h_ev_bounds.mono fun _ h ↦ h.2)

/-- **Corollary 3.1.1 (`main.tex:206–208`)**: for any `ε > 0` and
edge-count sequence `M : ℕ → ℕ` with `0 < M n ≤ n.choose 2` eventually, if
`n log n / M n → 0` as `n → ∞`, then
`Pr(Y^* ≥ M n * (1 / 2 - ε)) → 1` as `n → ∞`. -/
theorem tendsto_measureReal_fasGeEvent_one {ε : ℝ} (hε : 0 < ε) {M : ℕ → ℕ}
    (hM : ∀ᶠ n : ℕ in atTop, 0 < M n ∧ M n ≤ n.choose 2)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ) / (M n : ℝ)) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦
        (orientedErdosRenyiMeasure n (M n)).real
          (fasGeEvent n ((M n : ℝ) * (1 / 2 - ε))))
      atTop (𝓝 1) := by
  have hgt := tendsto_measureReal_fasGtEvent_one (ε := 2 * ε) (by positivity) hM hlim
  have h_ev :
      ∀ᶠ n : ℕ in atTop,
        (orientedErdosRenyiMeasure n (M n)).real
            (fasGtEvent n (((M n : ℝ) / 2) * (1 - 2 * ε))) ≤
          (orientedErdosRenyiMeasure n (M n)).real
            (fasGeEvent n ((M n : ℝ) * (1 / 2 - ε))) ∧
        (orientedErdosRenyiMeasure n (M n)).real
          (fasGeEvent n ((M n : ℝ) * (1 / 2 - ε))) ≤ 1 := by
    filter_upwards [hM] with n ⟨_, hMn_le⟩
    have : IsProbabilityMeasure (orientedErdosRenyiMeasure n (M n)) :=
      isProbabilityMeasure_orientedErdosRenyiMeasure hMn_le
    refine ⟨?_, ?_⟩
    · have hEq : ((M n : ℝ) / 2) * (1 - 2 * ε) = (M n : ℝ) * (1 / 2 - ε) := by ring
      rw [hEq]
      exact measureReal_mono (fasGtEvent_subset_fasGeEvent n ((M n : ℝ) * (1 / 2 - ε)))
        (measure_ne_top _ _)
    · simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hgt tendsto_const_nhds (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2)

end Corollary311

/-! ### 4. Section 4 Experimental Comparison Curves and Non-Vacuity Witnesses -/

section ExperimentalCurvesAndWitnesses

/-- The theoretical lower-bound curve `M * (1 / 2 - √(log n / (2 M / n)))` plotted in orange in
Section 4 (`main.tex:215, 224`). -/
noncomputable def fasLowerBoundCurve (n M : ℝ) : ℝ :=
  M * (1 / 2 - Real.sqrt (Real.log n / (2 * M / n)))

/-- Definitional unfolding of `fasLowerBoundCurve`. -/
lemma fasLowerBoundCurve_def (n M : ℝ) :
    fasLowerBoundCurve n M = M * (1 / 2 - Real.sqrt (Real.log n / (2 * M / n))) := by
  rfl

/-- Compatibility between `fasLowerBoundCurve` and `fasLowerThreshold` on natural parameters
`n, M : ℕ`. -/
@[simp]
theorem fasLowerBoundCurve_natCast (n M : ℕ) :
    fasLowerBoundCurve (n : ℝ) (M : ℝ) = fasLowerThreshold n M := by
  rfl

/-- The half-deviation heuristic curve `Y^*_av ≈ M * (1 / 2 - (1 / 2) √(log n / (2 M / n)))`
plotted in red in Section 4 (`main.tex:71, 216, 225`). -/
noncomputable def fasHeuristicCurve (n M : ℝ) : ℝ :=
  M * (1 / 2 - (1 / 2) * Real.sqrt (Real.log n / (2 * M / n)))

/-- Definitional unfolding of `fasHeuristicCurve`. -/
lemma fasHeuristicCurve_def (n M : ℝ) :
    fasHeuristicCurve n M = M * (1 / 2 - (1 / 2) * Real.sqrt (Real.log n / (2 * M / n))) := by
  rfl

/-- The expected edge count `M = p * n (n - 1) / 2` of the Erdős–Rényi model `ER(n, p)` used in
Section 4 to compare Theorem 3.1 with Hanauer's experimental curves
(`main.tex:212, 221`). -/
noncomputable def erdosRenyiExpectedEdges (n p : ℝ) : ℝ :=
  p * (n * (n - 1) / 2)

/-- Definitional unfolding of `erdosRenyiExpectedEdges`. -/
lemma erdosRenyiExpectedEdges_def (n p : ℝ) :
    erdosRenyiExpectedEdges n p = p * (n * (n - 1) / 2) := by
  rfl

/-- The heuristic approximation `fasHeuristicCurve n M` is the exact midpoint between the
theoretical lower bound `fasLowerBoundCurve n M` and the expected random-order feedback arc count
`M / 2` (`main.tex:216`). -/
theorem fasHeuristicCurve_eq_midpoint (n M : ℝ) :
    fasHeuristicCurve n M = (fasLowerBoundCurve n M + M / 2) / 2 := by
  rw [fasHeuristicCurve_def, fasLowerBoundCurve_def]
  ring

/-- In the effective regime where `0 < M` and `0 < √(log n / (2 M / n)) < 1 / 2`
(`main.tex:205`), the theoretical lower bound is strictly positive
and strictly separated from the heuristic curve and `M / 2`:
`0 < fasLowerBoundCurve n M < fasHeuristicCurve n M < M / 2`. -/
theorem fasLowerBoundCurve_lt_fasHeuristicCurve_lt_half {n M : ℝ} (hM : 0 < M)
    (hpos : 0 < Real.sqrt (Real.log n / (2 * M / n)))
    (hlt : Real.sqrt (Real.log n / (2 * M / n)) < 1 / 2) :
    0 < fasLowerBoundCurve n M ∧
      fasLowerBoundCurve n M < fasHeuristicCurve n M ∧
      fasHeuristicCurve n M < M / 2 := by
  rw [fasLowerBoundCurve_def, fasHeuristicCurve_def]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- **Non-vacuity witness for Corollary 3.1.1 (random tournament regime `M(n) = n.choose 2`)**:
the edge-count sequence `M n = n.choose 2` satisfies all hypotheses of Corollary 3.1.1
(`0 < M n ≤ n.choose 2` for `n ≥ 2` and `n log n / M n → 0`), so for every `ε > 0`,
`Pr(Y^* ≥ M n * (1 / 2 - ε)) → 1` as `n → ∞`. -/
theorem exists_tournament_sequence_corollary_witness :
    let M : ℕ → ℕ := fun n ↦ n.choose 2
    (∀ᶠ n : ℕ in atTop, 0 < M n ∧ M n ≤ n.choose 2) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ) / (M n : ℝ)) atTop (𝓝 0) ∧
      ∀ {ε : ℝ}, 0 < ε →
        Tendsto
          (fun n : ℕ ↦
            (orientedErdosRenyiMeasure n (M n)).real
              (fasGeEvent n ((M n : ℝ) * (1 / 2 - ε))))
          atTop (𝓝 1) := by
  intro M
  have hM_ev : ∀ᶠ n : ℕ in atTop, 0 < M n ∧ M n ≤ n.choose 2 := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
    exact ⟨Nat.choose_pos hn2, le_rfl⟩
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ) / (M n : ℝ)) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun n : ℕ ↦ 4 * (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      have hreal : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa using (hreal.comp tendsto_natCast_atTop_atTop).const_mul 4
    refine squeeze_zero' ?_ ?_ hlog_div
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
      have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      positivity
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hchoose : (M n : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        have h2 := congrArg (Nat.cast (R := ℝ)) (two_mul_choose_two_eq n)
        have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        dsimp only [M]
        push_cast [hsub1] at h2
        linarith
      have hn_half : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      have hM_ge : (n : ℝ) ^ 2 / 4 ≤ (M n : ℝ) := by
        rw [hchoose]
        nlinarith
      calc
        (n : ℝ) * Real.log (n : ℝ) / (M n : ℝ)
          ≤ (n : ℝ) * Real.log (n : ℝ) / ((n : ℝ) ^ 2 / 4) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hM_ge
        _ = 4 * (Real.log (n : ℝ) / (n : ℝ)) := by
            field_simp [hn_pos.ne']
  exact ⟨hM_ev, hlim, fun hε ↦ tendsto_measureReal_fasGeEvent_one hε hM_ev hlim⟩

/-- **Concrete finite non-vacuity witness for Theorem 3.1 (`n = 16, M = 120`)**: at `n = 16` and
`M = 16.choose 2 = 120`, both the feedback-arc lower threshold `fasLowerThreshold 16 120` and the
probability lower bound `1 - 3 √16 exp (-16)` are strictly positive. -/
theorem exists_positive_threshold_witness :
    0 < (16 : ℕ).choose 2 ∧
      0 < fasLowerThreshold 16 ((16 : ℕ).choose 2) ∧
      0 < 1 - 3 * Real.sqrt (16 : ℝ) * Real.exp (-(16 : ℝ)) ∧
      1 - 3 * Real.sqrt (16 : ℝ) * Real.exp (-(16 : ℝ)) ≤
        (orientedErdosRenyiMeasure 16 ((16 : ℕ).choose 2)).real
          (fasGeEvent 16 (fasLowerThreshold 16 ((16 : ℕ).choose 2))) := by
  have hM : (16 : ℕ).choose 2 = 120 := by decide
  refine ⟨by rw [hM]; norm_num, ?_, ?_,
    one_sub_three_mul_sqrt_mul_exp_neg_le_measureReal_fasGeEvent le_rfl⟩
  · rw [hM, fasLowerThreshold_def, fasDeviation_def, avgDegree_def]
    have hlog16 : Real.log (16 : ℝ) < 15 / 4 := by
      have h2 : Real.log (2 : ℝ) < 15 / 16 := by
        have hlt : (2 : ℝ) < Real.exp (15 / 16) := by
          have hhalf : (47 / 32 : ℝ) ≤ Real.exp (15 / 32) := by
            linarith [Real.add_one_le_exp (15 / 32 : ℝ)]
          have hmul : (47 / 32 : ℝ) * (47 / 32 : ℝ) ≤ Real.exp (15 / 16) := by
            calc
              (47 / 32 : ℝ) * (47 / 32 : ℝ)
                ≤ Real.exp (15 / 32) * Real.exp (15 / 32) :=
                  mul_le_mul hhalf hhalf (by norm_num) (Real.exp_pos _).le
              _ = Real.exp (15 / 16) := by
                  rw [← Real.exp_add]
                  norm_num
          linarith
        exact (Real.log_lt_log (by norm_num) hlt).trans_eq (Real.log_exp _)
      have h16 : Real.log (16 : ℝ) = 4 * Real.log (2 : ℝ) := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
      linarith
    have hdiv : Real.log (16 : ℝ) / (2 * (120 : ℝ) / (16 : ℝ)) < (1 / 2 : ℝ) ^ 2 := by
      linarith
    have hsqrt : Real.sqrt (Real.log (16 : ℝ) / (2 * (120 : ℝ) / (16 : ℝ))) < 1 / 2 := by
      exact (Real.sqrt_lt_sqrt (by positivity) hdiv).trans_eq (Real.sqrt_sq (by norm_num))
    linarith
  · have hsqrt16 : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hexp16 : Real.exp (-(16 : ℝ)) < 1 / 12 := by
      have h1 : (17 : ℝ) ≤ Real.exp (16 : ℝ) := by
        linarith [Real.add_one_le_exp (16 : ℝ)]
      have h2 : Real.exp (-(16 : ℝ)) * 17 ≤ 1 := by
        calc
          Real.exp (-(16 : ℝ)) * 17
            ≤ Real.exp (-(16 : ℝ)) * Real.exp (16 : ℝ) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith
    rw [hsqrt16]
    linarith

end ExperimentalCurvesAndWitnesses

end Papers.arxiv_2409_16443
