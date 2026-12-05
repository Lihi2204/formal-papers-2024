module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smitha S., Sudheesh K. Kattumannil,
   Sreedevi E. P, "Weighted cumulative residual Entropy Generating Function and its properties",
   arXiv:2402.06571, https://arxiv.org/abs/2402.06571. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.06571/README.md.
-/

public import Papers.arxiv_2402_06571.Characterizations
public import Papers.arxiv_2402_06571.Properties

/-!
# Counterexamples for Source Statement Discrepancies

Compiling counterexamples on genuine `TauCeti.Probability` laws witnessing each boundary-interval
or parameter-restriction discrepancy documented in `README.md#formalization-notes` for
`main.tex` (`arXiv:2402.06571`).

## Main declarations

- `counterexample_example1_cregf_ne`: `Uniform(0, 2)` and `Uniform(2, 4)` have distinct `cregf`
  at `s = 1` (`1 ≠ 3`), and `wcregf` of `Uniform(2, 4)` at `s = 1` is `14 / 3 ≠ 8 / 3`.
- `counterexample_table1_uniform`, `counterexample_table1_pareto`,
  `counterexample_affine_shift`: left-endpoint `[0, a]`, `[0, 1]`, and `[0, b]` contributions
  omitted in Table 1 (Uniform, Pareto) and the affine transformation identity.
- `counterexample_table2_lomax`: Lomax `dwcregf` at `m = 1, n = 3, s = 1, t = 1` evaluates to
  `3 ≠ 6` (outer denominator `n * s - 1` rather than `n * s - 2`).
- `counterexample_theorem2_eq_at_one`, `counterexample_theorem2_reverse_lt`: Theorem 2 fails at
  `s = 1` (equality holds) and reverses strictly for `0 < s < 1` (`expMeasure 1` at `s = 1 / 2`).
- `counterexample_theorem3_reverse_lt`: Theorem 3 reverses strictly for `0 < s < 1`
  (`expMeasure 1` at `s = 1 / 2, t = 0`).
- `counterexample_theorem6_non_rayleigh_at_one`: at `s = 1`, `expMeasure 1` satisfies
  `1 * dwcregf (expMeasure 1) 1 t = weightedMRL (expMeasure 1) t` for all `t`, yet `expMeasure 1`
  is not a Rayleigh law.

## Source correspondence

Cited from `main.tex` (`arXiv:2402.06571`):
- Section 2, Example 1 (`main.tex:124-136`): `counterexample_example1_cregf_ne`,
  `counterexample_example1_wcregf`.
- Section 2, Table 1 (`main.tex:146, 150`) and affine property (`main.tex:161`):
  `counterexample_table1_uniform`, `counterexample_table1_pareto`, `counterexample_affine_shift`.
- Section 3, Table 2 Lomax row (`main.tex:206`): `counterexample_table2_lomax`.
- Section 3, Theorem 2 (`main.tex:219-221`): `counterexample_theorem2_eq_at_one`,
  `counterexample_theorem2_reverse_lt`.
- Section 3, Theorem 3 (`main.tex:224-226`): `counterexample_theorem3_reverse_lt`.
- Section 3, Theorem 6 (`main.tex:281-287`): `counterexample_theorem6_non_rayleigh_at_one`.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2402_06571

/-! ### Section 2 counterexamples -/

section SectionTwoErrata

/-- Example 1 (`main.tex:126, 134`): `Uniform(0, 2)` and `Uniform(2, 4)` do not share the same
`cregf`; at `s = 1`, their values are `1` and `3`. -/
theorem counterexample_example1_cregf_ne :
    cregf (TauCeti.Probability.uniformMeasure 0 2) 1 = 1 ∧
      cregf (TauCeti.Probability.uniformMeasure 2 4) 1 = 3 ∧
      cregf (TauCeti.Probability.uniformMeasure 0 2) 1 ≠
        cregf (TauCeti.Probability.uniformMeasure 2 4) 1 := by
  rw [cregf_uniformMeasure_zero_two zero_lt_one, cregf_uniformMeasure_two_four zero_lt_one]
  norm_num

/-- Example 1 (`main.tex:130`): for `Y ~ Uniform(2, 4)` at `s = 1`, `wcregf` equals `14 / 3`
rather than `4 * (1 + 3) / ((1 + 1) * (1 + 2)) = 8 / 3` because of the `[0, 2]` interval. -/
theorem counterexample_example1_wcregf :
    wcregf (TauCeti.Probability.uniformMeasure 2 4) 1 = 14 / 3 ∧
      wcregf (TauCeti.Probability.uniformMeasure 2 4) 1 ≠
        4 * ((1 : ℝ) + 3) / (((1 : ℝ) + 1) * ((1 : ℝ) + 2)) := by
  rw [wcregf_uniformMeasure_two_four zero_lt_one]
  norm_num

/-- Table 1, Uniform row (`main.tex:146`): for `Uniform(1, 3)` at `s = 1`, `wcregf` equals
`13 / 6` rather than `(3 - 1) * (1 * 1 + 1 + 3) / ((1 + 1) * (1 + 2)) = 5 / 3`. -/
theorem counterexample_table1_uniform :
    wcregf (TauCeti.Probability.uniformMeasure 1 3) 1 = 13 / 6 ∧
      wcregf (TauCeti.Probability.uniformMeasure 1 3) 1 ≠
        ((3 : ℝ) - 1) * (1 * 1 + 1 + 3) / (((1 : ℝ) + 1) * ((1 : ℝ) + 2)) := by
  rw [wcregf_uniformMeasure zero_le_one (by norm_num : (1 : ℝ) < 3) zero_lt_one]
  norm_num

/-- Table 1, Pareto row (`main.tex:150`): for `paretoMeasure 1 3` (`\lambda = 3`) at `s = 1`,
`wcregf` equals `3 / 2` rather than `1 / (3 * 1 - 2) = 1`. -/
theorem counterexample_table1_pareto :
    wcregf (paretoMeasure 1 3) 1 = 3 / 2 ∧
      wcregf (paretoMeasure 1 3) 1 ≠ 1 / ((3 : ℝ) * 1 - 2) := by
  rw [wcregf_paretoMeasure (by norm_num : (0 : ℝ) < 3) (by norm_num : (2 : ℝ) < 3 * 1)]
  norm_num

/-- Affine transformation (`main.tex:161`): for `X ~ expMeasure 1` and `Y = 1 * X + 1` at
`s = 1`, `wcregf` of `Y` equals `5 / 2` rather than `1^2 * 1 + 1 * 1 * 1 = 2`. -/
theorem counterexample_affine_shift :
    wcregf ((expMeasure 1).map fun x : ℝ ↦ 1 * x + 1) 1 = 5 / 2 ∧
      wcregf ((expMeasure 1).map fun x : ℝ ↦ 1 * x + 1) 1 ≠
        (1 : ℝ) ^ 2 * wcregf (expMeasure 1) 1 + 1 * 1 * cregf (expMeasure 1) 1 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have h0 : expMeasure 1 (Set.Iio 0) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr
      ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx hlt ↦ hx.not_gt hlt)
  rw [wcregf_map_affine h0 zero_lt_one zero_le_one zero_lt_one
      (integrableOn_survivalFun_rpow_expMeasure zero_lt_one zero_lt_one)
      (integrableOn_mul_survivalFun_rpow_expMeasure zero_lt_one zero_lt_one),
    wcregf_expMeasure zero_lt_one zero_lt_one, cregf_expMeasure zero_lt_one zero_lt_one]
  norm_num

end SectionTwoErrata

/-! ### Section 3 counterexamples -/

section SectionThreeErrata

/-- Table 2, Lomax row (`main.tex:206`): for `lomaxMeasure 1 3` at `s = 1, t = 1`, `dwcregf`
equals `3` rather than `((1 + 1) / (3 * 1 - 2)) * (1 + (1 + 1) / (3 * 1 - 2)) = 6`. -/
theorem counterexample_table2_lomax :
    dwcregf (lomaxMeasure 1 3) 1 1 = 3 ∧
      dwcregf (lomaxMeasure 1 3) 1 1 ≠
        ((1 + 1 : ℝ) / (3 * 1 - 2)) * (1 + (1 + 1 : ℝ) / (3 * 1 - 2)) := by
  rw [dwcregf_lomaxMeasure zero_lt_one (by norm_num : (0 : ℝ) < 3)
      (by norm_num : (2 : ℝ) < 3 * 1) zero_le_one]
  norm_num

private lemma wcregf_expMeasure_one_eq_weightedMRL_zero :
    wcregf (expMeasure 1) 1 = weightedMRL (expMeasure 1) 0 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have h0 : expMeasure 1 (Set.Iio 0) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr
      ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx hlt ↦ hx.not_gt hlt)
  exact wcregf_eq_weightedMRL_zero
    (survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0)

/-- Theorem 2 at `s = 1` (`main.tex:220`): for `expMeasure 1`, `wcregf (expMeasure 1) 1` equals
`weightedMRL (expMeasure 1) 0` (`1 = 1`), refuting strict inequality for all `s > 0`. -/
theorem counterexample_theorem2_eq_at_one :
    wcregf (expMeasure 1) 1 = weightedMRL (expMeasure 1) 0 ∧
      ¬ (wcregf (expMeasure 1) 1 < weightedMRL (expMeasure 1) 0) := by
  rw [wcregf_expMeasure_one_eq_weightedMRL_zero]
  exact ⟨rfl, lt_irrefl _⟩

/-- Theorem 2 for `0 < s < 1` (`main.tex:220`): for `expMeasure 1` at `s = 1 / 2`,
`weightedMRL (expMeasure 1) 0 = 1 < 4 = wcregf (expMeasure 1) (1 / 2)`. -/
theorem counterexample_theorem2_reverse_lt :
    weightedMRL (expMeasure 1) 0 = 1 ∧
      wcregf (expMeasure 1) (1 / 2) = 4 ∧
      weightedMRL (expMeasure 1) 0 < wcregf (expMeasure 1) (1 / 2) := by
  rw [← wcregf_expMeasure_one_eq_weightedMRL_zero, wcregf_expMeasure zero_lt_one zero_lt_one,
    wcregf_expMeasure zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

/-- Theorem 3 for `0 < s < 1` (`main.tex:225`): for `expMeasure 1` at `s = 1 / 2, t = 0`,
`weightedMRL (expMeasure 1) 0 = 1 < 4 = dwcregf (expMeasure 1) (1 / 2) 0`. -/
theorem counterexample_theorem3_reverse_lt :
    weightedMRL (expMeasure 1) 0 < dwcregf (expMeasure 1) (1 / 2) 0 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have h0 : expMeasure 1 (Set.Iio 0) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr
      ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx hlt ↦ hx.not_gt hlt)
  rw [dwcregf_zero (survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0),
    ← wcregf_expMeasure_one_eq_weightedMRL_zero, wcregf_expMeasure zero_lt_one zero_lt_one,
    wcregf_expMeasure zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

/-- Theorem 6 at `s = 1` (`main.tex:284`): `expMeasure 1` satisfies
`1 * dwcregf (expMeasure 1) 1 t = weightedMRL (expMeasure 1) t` for all `t : ℝ`, yet
`expMeasure 1` is not a Rayleigh distribution. -/
theorem counterexample_theorem6_non_rayleigh_at_one :
    (∀ t : ℝ, 1 * dwcregf (expMeasure 1) 1 t = weightedMRL (expMeasure 1) t) ∧
      ¬ ∃ σ > 0, expMeasure 1 = rayleighMeasure σ := by
  refine ⟨fun t ↦ by rw [one_mul, dwcregf_one_eq_weightedMRL], ?_⟩
  rintro ⟨σ, hσ, heq⟩
  have h1 : survivalFun (expMeasure 1) 1 = survivalFun (rayleighMeasure σ) 1 := by rw [heq]
  have h2 : survivalFun (expMeasure 1) 2 = survivalFun (rayleighMeasure σ) 2 := by rw [heq]
  rw [survivalFun_expMeasure_of_nonneg zero_lt_one zero_le_one,
    survivalFun_rayleighMeasure_of_nonneg hσ zero_le_one] at h1
  rw [survivalFun_expMeasure_of_nonneg zero_lt_one (by norm_num : (0 : ℝ) ≤ 2),
    survivalFun_rayleighMeasure_of_nonneg hσ (by norm_num : (0 : ℝ) ≤ 2)] at h2
  have he1 := Real.exp_injective h1
  have he2 := Real.exp_injective h2
  have h1' : (2 * σ ^ 2)⁻¹ = 1 := by
    have : -(1 : ℝ) * 1 = -(1 : ℝ) ^ 2 / (2 * σ ^ 2) := he1
    linarith [show -(1 : ℝ) * 1 = -1 by norm_num,
      show -(1 : ℝ) ^ 2 / (2 * σ ^ 2) = -(2 * σ ^ 2)⁻¹ by ring]
  have h2' : 2 = 4 * (2 * σ ^ 2)⁻¹ := by
    have : -(1 : ℝ) * 2 = -(2 : ℝ) ^ 2 / (2 * σ ^ 2) := he2
    linarith [show -(1 : ℝ) * 2 = -2 by norm_num,
      show -(2 : ℝ) ^ 2 / (2 * σ ^ 2) = -(4 * (2 * σ ^ 2)⁻¹) by ring]
  linarith

end SectionThreeErrata

end Papers.arxiv_2402_06571
