module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Payel Bhattacharjee, Ravi Tandon, "CURATE:
   Scaling-up Differentially Private Causal Graph Discovery", arXiv:2409.19060 (v1),
   https://arxiv.org/abs/2409.19060. Original paper copyright (c) 2024 Payel Bhattacharjee,
   Ravi Tandon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19060.ConstraintCurateOPT
public import Papers.arxiv_2409_19060.KendallSensitivity
public import Papers.arxiv_2409_19060.ScoreCurate

namespace Papers.arxiv_2409_19060

open ProbabilityTheory InformationTheory
open scoped BigOperators

public section

/-!
# Source Discrepancy Counterexamples and Sharp Repairs

Formalizes concrete, machine-checked counterexamples on genuine carriers for the five
mathematical discrepancies in Bhattacharjee and Tandon (2024), *CURATE: Scaling-up Differentially
Private Causal Graph Discovery* (`arXiv:2409.19060v1`), documented under `## Formalization Notes`
in `Papers/arxiv_2409_19060/README.md`, together with the degenerate `t_i = 0` non-attainment
counterexample for Equation `(3)`:

1. **Exponential-schedule summation upper bound (`main.tex:566`)**:
   Summing `exp(i / I)` over `i = 0, ..., I` has `I + 1` terms and exceeds `I * exp(1)` at
   `I = 1` (`1 + exp(1) > exp(1)`). Restricting to the `I` iterations `i = 0, ..., I - 1`
   restores the upper bound `I * exp(1)`.
2. **Multiplicative schedule monotonicity for `ε₀ < 1` (`main.tex:341, 346, 575`)**:
   For `0 < ε₀ < 1`, the schedule `ε_i = ε₀^(1 + i / I)` decreases with `i` rather than
   increasing, witnessed at `ε₀ = 1/2`, `I = 2`, `i = 0` vs `i = 1`.
3. **Appendix B denominator and final `p`-value bound
   (`\label{deltawi}`, `main.tex:529, 538–543`)**:
   Replacing `∑_{j ≠ i} w_j + w_i'` by `∑_{j = 1}^k w_j + w_i'` in `\label{deltawi}`
   (`main.tex:529`) produces a smaller expression that fails to upper-bound the true weight
   variation, witnessed for `k = 1` and `m₀ = 2` (`w₀ = 1`, `w₀' = 27/11`), and the final bound
   in `main.tex:538–543` is violated for `k = 1`, `m₀ = 4` under single-observation insertion.
4. **Kendall's `τ` per-bin sensitivity (`main.tex:526`)**:
   Both row replacement (`n = 3`, variation `4/3 > 2/(3 - 1) = 1`) and single-observation
   insertion (`n = 4`, variation `4/5 > 2/(4 - 1) = 2/3`) exceed `2 / (n_i - 1)`, whereas the
   sharp bounds are `4 / n` for replacement and `4 / (n + 1)` for insertion.
5. **Clipped gradient `ℓ₂`-sensitivity formula (`main.tex:216`)**:
   The written formula `√(d (d - 1) s) / n` misplaces `s` inside the square root and fails for
   `d = 2`, `n = 1`, `s = 4` (`4 √2 > √8`), whereas the repaired bound is `√(d (d - 1)) * s / n`.
6. **Degenerate `t_i = 0` test-count non-attainment for Equation `(3)` (`main.tex:259`)**:
   When `d = 3`, `i = 1`, `t_1 = 0` (reachable when order-0 deletes all edges, `e₁ = 0`), and
   `c₁ = c₂ = 1 / 2 ∈ (0, 1)`, every constant schedule `x ≥ 0` is feasible and achieves objective
   `1 / 2 + exp (-x) > 1 / 2`, so no feasible schedule attains a global minimum.
-/

section Erratum1ExponentialSum

/-- Unrepaired `(I + 1)`-term exponential schedule sum `∑_{i=0}^I exp(i / I)` from
Appendix C (`main.tex:566`). -/
noncomputable def expScheduleSum (I : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (I + 1), Real.exp ((i : ℝ) / (I : ℝ))

lemma expScheduleSum_def (I : ℕ) :
    expScheduleSum I = ∑ i ∈ Finset.range (I + 1), Real.exp ((i : ℝ) / (I : ℝ)) := by rfl

/-- Repaired `I`-term exponential schedule sum `∑_{i=0}^{I-1} exp(i / I)` over `I` iterations. -/
noncomputable def expScheduleSumRepaired (I : ℕ) : ℝ :=
  ∑ i ∈ Finset.range I, Real.exp ((i : ℝ) / (I : ℝ))

lemma expScheduleSumRepaired_def (I : ℕ) :
    expScheduleSumRepaired I = ∑ i ∈ Finset.range I, Real.exp ((i : ℝ) / (I : ℝ)) := by rfl

/-- **Erratum 1 Counterexample (`main.tex:566`)**:
`∑_{i=0}^I exp(i / I) ≤ I * exp(1)` fails at `I = 1`, where the sum equals `1 + exp(1)`. -/
theorem counterexample_exponential_sum_index :
    ¬ (∀ I : ℕ, 1 ≤ I → expScheduleSum I ≤ (I : ℝ) * Real.exp 1) := by
  intro hall
  have h1 := hall 1 (le_refl 1)
  rw [expScheduleSum_def] at h1
  simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.cast_zero, Nat.cast_one, Real.exp_zero, div_one, zero_add, one_mul] at h1
  linarith

/-- **Erratum 1 Repair**: summing over the `I` iterations `i ∈ {0, ..., I - 1}` satisfies
`∑_{i=0}^{I-1} exp(i / I) ≤ I * exp(1)` for every `I ≥ 1`. -/
theorem repaired_exponential_sum_bound {I : ℕ} (hI : 1 ≤ I) :
    expScheduleSumRepaired I ≤ (I : ℝ) * Real.exp 1 := by
  have hI_pos : 0 < (I : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hI)
  rw [expScheduleSumRepaired_def]
  calc
    ∑ i ∈ Finset.range I, Real.exp ((i : ℝ) / (I : ℝ))
      ≤ ∑ _i ∈ Finset.range I, Real.exp 1 := by
          refine Finset.sum_le_sum fun i hi ↦ Real.exp_le_exp.mpr ?_
          have hi_lt : (i : ℝ) ≤ (I : ℝ) := by
            exact_mod_cast (Nat.le_of_lt (Finset.mem_range.mp hi))
          exact (div_le_one hI_pos).mpr hi_lt
    _ = (I : ℝ) * Real.exp 1 := by simp

end Erratum1ExponentialSum

section Erratum2MultiplicativeSchedule

/-- **Erratum 2 Counterexample (`main.tex:341, 346, 575`)**:
for `ε₀ = 1 / 2 < 1` and `I = 2`, the multiplicative schedule `multiplicativeBudget ε₀ I i`
decreases strictly from `i = 0` to `i = 1` (`(1 / 2)^(3 / 2) < (1 / 2)^1`) rather than
increasing. -/
theorem counterexample_multiplicative_not_increasing_lt_one :
    multiplicativeBudget (1 / 2) 2 1 < multiplicativeBudget (1 / 2) 2 0 :=
  multiplicativeBudget_strictAnti_of_lt_one (by norm_num) (by norm_num) (by omega)
    (show 0 < 1 by omega)

end Erratum2MultiplicativeSchedule

section Erratum3AppendixBDenominator

/-- **Erratum 3a Counterexample (`\label{deltawi}`, `main.tex:529`)**:
for `k = 1` bin of size `m₀ = 2` (`w₀ = kendallBinWeight 2 = 1`,
`w₀' = kendallBinWeight 3 = 27 / 11`), the second line of `\label{deltawi}` underestimates the
true weight variation `|w₀' / √w₀' - w₀ / √w₀|`. -/
theorem counterexample_appendixB_weight_denominator :
    let w₀ : ℝ := kendallBinWeight 2
    let w₀' : ℝ := kendallBinWeight 3
    ¬ (|w₀' / Real.sqrt w₀' - w₀ / Real.sqrt w₀| ≤
        |w₀' / Real.sqrt (w₀ + w₀')| - |w₀ / Real.sqrt w₀|) := by
  dsimp only
  have hw0 : kendallBinWeight 2 = 1 := by norm_num [kendallBinWeight_def]
  have hw0' : kendallBinWeight 3 = 27 / 11 := by norm_num [kendallBinWeight_def]
  rw [hw0, hw0']
  intro hle
  have h1 : (1 : ℝ) / Real.sqrt 1 = 1 := by simp
  have hdiv : (27 / 11 : ℝ) / Real.sqrt (27 / 11) = Real.sqrt (27 / 11) :=
    Real.div_sqrt
  have hgt1 : (1 : ℝ) < Real.sqrt (27 / 11) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos_rhs : 0 < (27 / 11 : ℝ) / Real.sqrt (1 + 27 / 11) := by positivity
  rw [h1, hdiv, abs_of_pos (by linarith), abs_one, abs_of_pos hpos_rhs] at hle
  have hsqrt_le : Real.sqrt (27 / 11) ≤ (27 / 11 : ℝ) / Real.sqrt (1 + 27 / 11) := by
    linarith
  have hprod_le : Real.sqrt (27 / 11) * Real.sqrt (1 + 27 / 11) ≤ 27 / 11 :=
    (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mp hsqrt_le
  have hsq_le :
      (Real.sqrt (27 / 11) * Real.sqrt (1 + 27 / 11)) ^ 2 ≤ (27 / 11 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hprod_le 2
  rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq_le
  norm_num at hsq_le

/-- **Erratum 3b Counterexample (`main.tex:538–543`)**:
for `k = 1` bin of size `m₀ = 4`, `z = ![(0, 1), (1, 3), (2, 2), (3, 0)]`
(`kendallUStat z = -1 / 3`), and inserted observation `w = (4, 4)`
(`kendallUStat (Fin.cons w z) = 1 / 5`), the true `p`-value change strictly exceeds Appendix B's
claimed bound `(2 / √(4π)) * (|9 * 4 * 5 / (2 * 15)| - |9 * 16 / (2 * 13)|) / (4 - 1)`. -/
theorem counterexample_appendixB_final_pvalue_bound :
    let z : Fin 4 → ℝ × ℝ := ![(0, 1), (1, 3), (2, 2), (3, 0)]
    let w : ℝ × ℝ := (4, 4)
    (2 / Real.sqrt (4 * Real.pi)) *
        ((|9 * 4 * 5 / (2 * 15)| - |9 * 16 / (2 * 13)|) / (4 - 1)) <
      |weightedKendallTauPValue (fun _ : Fin 1 ↦ 5) (fun _ : Fin 1 ↦ kendallUStat (Fin.cons w z)) -
        weightedKendallTauPValue (fun _ : Fin 1 ↦ 4) (fun _ : Fin 1 ↦ kendallUStat z)| := by
  dsimp only
  let z : Fin 4 → ℝ × ℝ := ![(0, 1), (1, 3), (2, 2), (3, 0)]
  let w : ℝ × ℝ := (4, 4)
  have hz : kendallUStat z = -1 / 3 := by
    rw [kendallUStat_def, Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, ne_eq, not_true_eq_false, ↓reduceIte,
      Fin.isValue, zero_ne_one, not_false_eq_true, Fin.reduceEq, one_ne_zero,
      concordanceKernel_def, z]
    norm_num [Real.sign_of_pos, Real.sign_of_neg]
  have hwz : kendallUStat (Fin.cons w z) = 1 / 5 := by
    rw [kendallUStat_cons_eq (by decide : 2 ≤ 4) z w, hz]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Fin.isValue, concordanceKernel_def, w, z]
    norm_num [Real.sign_of_pos]
  let a : ℝ := weightedKendallTau (fun _ : Fin 1 ↦ 4) (fun _ : Fin 1 ↦ kendallUStat z)
  let b : ℝ :=
    weightedKendallTau (fun _ : Fin 1 ↦ 5) (fun _ : Fin 1 ↦ kendallUStat (Fin.cons w z))
  have ha_eq : a = Real.sqrt (54 / 13) * (-1 / 3) := by
    have hw4 : kendallBinWeight 4 = 54 / 13 := by norm_num [kendallBinWeight_def]
    simp only [a, weightedKendallTau_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hw4, hz]
    rw [mul_div_right_comm, Real.div_sqrt]
  have hb_eq : b = Real.sqrt 6 * (1 / 5) := by
    have hw5 : kendallBinWeight 5 = 6 := by norm_num [kendallBinWeight_def]
    simp only [b, weightedKendallTau_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hw5, hwz]
    rw [mul_div_right_comm, Real.div_sqrt]
  have hsqrt54_gt : (2 : ℝ) < Real.sqrt (54 / 13) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt54_lt : Real.sqrt (54 / 13) < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt6_gt : (2 : ℝ) < Real.sqrt 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt6_lt : Real.sqrt 6 < 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ha_ge : -1 ≤ a := by linarith
  have hb_le : b ≤ 1 := by linarith
  have hgap : (16 / 15 : ℝ) < b - a := by linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope stdGaussianCDF (gaussianPDFReal 0 1)
    (by linarith : a < b)
    (fun x _ ↦ (hasDerivAt_stdGaussianCDF x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hasDerivAt_stdGaussianCDF x)
  have hc_abs : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
  have hpdf_ge : gaussianPDFReal 0 1 1 ≤ gaussianPDFReal 0 1 c := by
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hmvt : (16 / 15 : ℝ) * gaussianPDFReal 0 1 1 ≤
      |weightedKendallTauPValue (fun _ : Fin 1 ↦ 5) (fun _ : Fin 1 ↦ kendallUStat (Fin.cons w z)) -
        weightedKendallTauPValue (fun _ : Fin 1 ↦ 4) (fun _ : Fin 1 ↦ kendallUStat z)| := by
    have hdiff_eq : stdGaussianCDF b - stdGaussianCDF a = gaussianPDFReal 0 1 c * (b - a) := by
      rw [hslope, div_mul_cancel₀ _ (by linarith : b - a ≠ 0)]
    have hpos_diff : 0 ≤ stdGaussianCDF b - stdGaussianCDF a := by
      rw [hdiff_eq]
      exact mul_nonneg (gaussianPDFReal_zero_one_nonneg c) (by linarith)
    rw [weightedKendallTauPValue_def, weightedKendallTauPValue_def]
    change (16 / 15 : ℝ) * gaussianPDFReal 0 1 1 ≤ |stdGaussianCDF b - stdGaussianCDF a|
    rw [abs_of_nonneg hpos_diff, hdiff_eq]
    calc
      (16 / 15 : ℝ) * gaussianPDFReal 0 1 1
        ≤ (b - a) * gaussianPDFReal 0 1 1 :=
          mul_le_mul_of_nonneg_right hgap.le (gaussianPDFReal_zero_one_nonneg 1)
      _ ≤ (b - a) * gaussianPDFReal 0 1 c :=
          mul_le_mul_of_nonneg_left hpdf_ge (by linarith)
      _ = gaussianPDFReal 0 1 c * (b - a) := mul_comm _ _
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-1 ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (-1 ^ 2 / 2)]
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hnum_lt : (2 / 13 : ℝ) / Real.sqrt Real.pi < (16 / 15 : ℝ) * gaussianPDFReal 0 1 1 := by
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
    rw [Real.sqrt_mul (by norm_num), mul_inv, div_eq_mul_inv]
    have h1 : (2 / 13 : ℝ) < (16 / 15 : ℝ) * ((Real.sqrt 2)⁻¹ * Real.exp (-1 ^ 2 / 2)) := by
      have hinv2 : (2 / 3 : ℝ) < (Real.sqrt 2)⁻¹ := by
        rw [lt_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
        linarith
      nlinarith
    calc
      (2 / 13 : ℝ) * (Real.sqrt Real.pi)⁻¹
        < ((16 / 15 : ℝ) * ((Real.sqrt 2)⁻¹ * Real.exp (-1 ^ 2 / 2))) * (Real.sqrt Real.pi)⁻¹ :=
          mul_lt_mul_of_pos_right h1 (inv_pos.mpr hpi_pos)
      _ = (16 / 15 : ℝ) * ((Real.sqrt 2)⁻¹ * (Real.sqrt Real.pi)⁻¹ * Real.exp (-1 ^ 2 / 2)) := by
          ring
  have hrhs_eq :
      (2 / Real.sqrt (4 * Real.pi)) *
          ((|9 * 4 * 5 / (2 * 15)| - |9 * 16 / (2 * 13)|) / (4 - 1)) =
        (2 / 13 : ℝ) / Real.sqrt Real.pi := by
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h4pi : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
      rw [Real.sqrt_mul (by norm_num), h4]
    rw [h4pi]
    norm_num [abs_of_pos]
    ring
  linarith

end Erratum3AppendixBDenominator

section Erratum4KendallSensitivity

/-- **Erratum 4a Counterexample (`main.tex:526`)**:
for `n = 3`, replacing the third observation in `z = ![(0, 0), (1, 1), (2, 2)]` with `(2, -2)`
to form `z' = ![(0, 0), (1, 1), (2, -2)]` yields neighboring datasets (`AdjacentDatasets z z'`)
whose `kendallUStat` values differ by `4 / 3 > 2 / (3 - 1) = 1`. -/
theorem counterexample_kendallUStat_replacement_gt_two_div_sub_one :
    let z : Fin 3 → ℝ × ℝ := ![(0, 0), (1, 1), (2, 2)]
    let z' : Fin 3 → ℝ × ℝ := ![(0, 0), (1, 1), (2, -2)]
    AdjacentDatasets z z' ∧ 2 / ((3 : ℝ) - 1) < |kendallUStat z - kendallUStat z'| := by
  dsimp only
  let z : Fin 3 → ℝ × ℝ := ![(0, 0), (1, 1), (2, 2)]
  let z' : Fin 3 → ℝ × ℝ := ![(0, 0), (1, 1), (2, -2)]
  refine ⟨?_, ?_⟩
  · rw [adjacentDatasets_iff]
    refine ⟨2, fun i hi ↦ ?_⟩
    fin_cases i
    · rfl
    · rfl
    · exact False.elim (hi rfl)
  · have hz : kendallUStat z = 1 := by
      rw [kendallUStat_def, Finset.sum_filter, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, ne_eq, not_true_eq_false, ↓reduceIte,
        Fin.isValue, zero_ne_one, not_false_eq_true, Fin.reduceEq, one_ne_zero,
        concordanceKernel_def, z]
      norm_num [Real.sign_of_pos]
    have hz' : kendallUStat z' = -1 / 3 := by
      rw [kendallUStat_def, Finset.sum_filter, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, ne_eq, not_true_eq_false, ↓reduceIte,
        Fin.isValue, zero_ne_one, not_false_eq_true, Fin.reduceEq, one_ne_zero,
        concordanceKernel_def, z']
      norm_num [Real.sign_of_pos, Real.sign_of_neg]
    change 2 / ((3 : ℝ) - 1) < |kendallUStat z - kendallUStat z'|
    rw [hz, hz']
    norm_num

/-- **Erratum 4b Counterexample (`main.tex:526`)**:
for `n = 4`, `z = ![(0, 0), (1, 1), (2, 2), (3, 3)]`, and inserted observation `w = (-1, 10)`,
inserting `w` changes `kendallUStat` from `1` to `1 / 5` (variation `4 / 5`), exceeding
`2 / (4 - 1) = 2 / 3`. -/
theorem counterexample_kendallUStat_insert_gt_two_div_sub_one :
    let z : Fin 4 → ℝ × ℝ := ![(0, 0), (1, 1), (2, 2), (3, 3)]
    let w : ℝ × ℝ := (-1, 10)
    2 / ((4 : ℝ) - 1) < |kendallUStat (Fin.cons w z) - kendallUStat z| := by
  dsimp only
  let z : Fin 4 → ℝ × ℝ := ![(0, 0), (1, 1), (2, 2), (3, 3)]
  let w : ℝ × ℝ := (-1, 10)
  have hz : kendallUStat z = 1 := by
    rw [kendallUStat_def, Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, ne_eq, not_true_eq_false, ↓reduceIte,
      Fin.isValue, zero_ne_one, not_false_eq_true, Fin.reduceEq, one_ne_zero,
      concordanceKernel_def, z]
    norm_num [Real.sign_of_pos]
  have hwz : kendallUStat (Fin.cons w z) = 1 / 5 := by
    rw [kendallUStat_cons_eq (by decide : 2 ≤ 4) z w, hz]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Fin.isValue, concordanceKernel_def, w, z]
    norm_num [Real.sign_of_neg]
  change 2 / ((4 : ℝ) - 1) < |kendallUStat (Fin.cons w z) - kendallUStat z|
  rw [hz, hwz]
  norm_num

end Erratum4KendallSensitivity

section Erratum5ClippedGradSqrtTypo

/-- **Erratum 5 Counterexample (`main.tex:216`)**:
for `d = 2`, `n = 1`, `s = 4`, constant matrix gradient `g x = (fun _ _ ↦ x)`, and neighboring
single-row datasets `D = ![-2]` and `D' = ![2]`, the diagonal-zeroed clipped mean gradient has
Frobenius sensitivity `√32 = 4 √2`, strictly exceeding the written formula `√(d (d - 1) s) / n =
√8 = 2 √2` while satisfying the repaired bound `√(d (d - 1)) * s / n = √32`. -/
theorem counterexample_clippedGrad_sqrt_typo :
    let g : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦ Matrix.of fun _ _ ↦ x
    let D : Fin 1 → ℝ := ![(-2 : ℝ)]
    let D' : Fin 1 → ℝ := ![(2 : ℝ)]
    AdjacentDatasets D D' ∧
      Real.sqrt ((2 : ℝ) * ((2 : ℝ) - 1) * 4) / (1 : ℝ) <
        Matrix.matrixFrobNorm
          (zeroDiag (clippedGradAvg g 4 D) - zeroDiag (clippedGradAvg g 4 D')) := by
  dsimp only
  let g : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦ Matrix.of fun _ _ ↦ x
  let D : Fin 1 → ℝ := ![(-2 : ℝ)]
  let D' : Fin 1 → ℝ := ![(2 : ℝ)]
  refine ⟨?_, ?_⟩
  · rw [adjacentDatasets_iff]
    exact ⟨0, fun i hi ↦ False.elim (hi (Fin.eq_zero i))⟩
  · have hclipD : zeroDiag (clippedGradAvg g 4 D) =
        Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else -2 := by
      ext i j
      rw [zeroDiag_apply, clippedGradAvg_def]
      simp only [Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul, clipMatrix_def, g, D,
        Matrix.cons_val_zero, Nat.cast_one, inv_one, one_mul, Matrix.of_apply]
      split_ifs with hij <;> norm_num
    have hclipD' : zeroDiag (clippedGradAvg g 4 D') =
        Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 2 := by
      ext i j
      rw [zeroDiag_apply, clippedGradAvg_def]
      simp only [Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul, clipMatrix_def, g, D',
        Matrix.cons_val_zero, Nat.cast_one, inv_one, one_mul, Matrix.of_apply]
      split_ifs with hij <;> norm_num
    have hnorm : Matrix.matrixFrobNorm
        (zeroDiag (clippedGradAvg g 4 D) - zeroDiag (clippedGradAvg g 4 D')) = Real.sqrt 32 := by
      rw [hclipD, hclipD', Matrix.matrixFrobNorm_def]
      congr 1
      simp only [Matrix.sub_apply, Matrix.of_apply, Fin.sum_univ_two]
      norm_num
    rw [hnorm]
    have hlhs : Real.sqrt ((2 : ℝ) * ((2 : ℝ) - 1) * 4) / (1 : ℝ) = Real.sqrt 8 := by
      rw [div_one]
      congr 1
      norm_num
    rw [hlhs]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end Erratum5ClippedGradSqrtTypo

section OptDegenerateTestCount

/-- When `t = fun _ ↦ 0`, every constant nonnegative budget schedule `fun _ ↦ x` (`0 ≤ x`) is
feasible for `OPT` (`d = 3`, `i = 1`, `εTot = 1`, `δ' = 1 / 2`) because
`orderCurateEps 0 x (1 / 2) = 0`. -/
theorem const_isFeasibleCurateBudget_of_t_zero {x : ℝ} (hx : 0 ≤ x) :
    IsFeasibleCurateBudget 1 3 (fun _ ↦ 0) 1 (1 / 2) (fun _ ↦ x) := by
  rw [isFeasibleCurateBudget_iff]
  refine ⟨by decide, by norm_num, by norm_num, fun _ ↦ hx, fun _ _ _ ↦ le_rfl, ?_⟩
  simp

/-- Closed-form objective `curateOptObjective 1 3 (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) 1 1 1 1 ε =
1 / 2 + exp (-ε 1)` for the `d = 3, i = 1` instance of Equation `(3)` with `c₁ = c₂ = 1 / 2 ∈
(0, 1)`. -/
theorem curateOptObjective_one_three_eq (ε : ℕ → ℝ) :
    curateOptObjective 1 3 (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) 1 1 1 1 ε =
      1 / 2 + Real.exp (-ε 1) := by
  rw [curateOptObjective_def, multiOrderErrorSurrogate_def]
  simp [qBoundTypeI_def, qBoundTypeII_def]
  ring

/-- **Eq. `(3)` (`t_i = 0`) Minimizer Non-Attainment Counterexample (`main.tex:259`)**:
for `d = 3`, `i = 1`, `t = 0` (reachable when order-0 deletes all edges, `e₁ = 0`),
`c₁ = c₂ = 1 / 2 ∈ (0, 1)` (satisfying Lemma 1), `T = β₁ = β₂ = Δ₁ = εTot = 1`, and
`δ' = 1 / 2`, every constant schedule `fun _ ↦ x` (`x ≥ 0`) is feasible and drives
`curateOptObjective` to `1 / 2 + exp (-x) → 1 / 2` while every feasible schedule has objective
`> 1 / 2`; hence no feasible schedule attains a global minimum. -/
theorem counterexample_curateOpt_no_minimizer_when_t_zero :
    let t : ℕ → ℝ := fun _ ↦ 0
    let c₁ : ℕ → ℝ := fun _ ↦ 1 / 2
    let c₂ : ℕ → ℝ := fun _ ↦ 1 / 2
    (∀ j, c₁ j ∈ Set.Ioo 0 1 ∧ c₂ j ∈ Set.Ioo 0 1) ∧
      ¬ ∃ εStar, IsFeasibleCurateBudget 1 3 t 1 (1 / 2) εStar ∧
        ∀ ε, IsFeasibleCurateBudget 1 3 t 1 (1 / 2) ε →
          curateOptObjective 1 3 c₁ c₂ 1 1 1 1 εStar ≤
            curateOptObjective 1 3 c₁ c₂ 1 1 1 1 ε := by
  dsimp only
  let t : ℕ → ℝ := fun _ ↦ 0
  let c₁ : ℕ → ℝ := fun _ ↦ 1 / 2
  let c₂ : ℕ → ℝ := fun _ ↦ 1 / 2
  refine ⟨fun _ ↦ ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
  rintro ⟨εStar, _, hmin⟩
  let x : ℝ := max 0 (εStar 1 + 1)
  have hx_nonneg : 0 ≤ x := le_max_left 0 _
  have hfeas_x : IsFeasibleCurateBudget 1 3 t 1 (1 / 2) (fun _ ↦ x) :=
    const_isFeasibleCurateBudget_of_t_zero hx_nonneg
  have hle := hmin (fun _ ↦ x) hfeas_x
  rw [curateOptObjective_one_three_eq, curateOptObjective_one_three_eq] at hle
  have hlt : -x < -εStar 1 := by
    have : εStar 1 < x := lt_of_lt_of_le (lt_add_one (εStar 1)) (le_max_right 0 _)
    linarith
  exact (Real.exp_lt_exp.mpr hlt).not_ge (by linarith)

end OptDegenerateTestCount

end

end Papers.arxiv_2409_19060
