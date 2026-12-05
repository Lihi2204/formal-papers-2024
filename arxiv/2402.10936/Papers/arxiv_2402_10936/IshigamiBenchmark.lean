module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Calos García-Marino, Carmen
   Calvo-Jurado, Enrique García-Macías, "Sparse Polynomial Chaos Expansion for Universal
   Stochastic Kriging", arXiv:2402.10936 (v1), https://arxiv.org/abs/2402.10936, DOI:
   https://doi.org/10.1016/j.cam.2024.115794. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2402_10936.BenchmarkMetrics
public import Papers.arxiv_2402_10936.LeastAngleRegression
public import Papers.arxiv_2402_10936.LeaveOneOut
public import Papers.arxiv_2402_10936.StochasticKrigingOptimality

/-!
# 3D Stochastic Ishigami Benchmark and End-to-End LAR-PCE SK Witness (`arXiv:2402.10936v1`)

Formalization of Case Study III on the 3D stochastic Ishigami function
(`\label{P3_problem_section}`, lines 521–574) together with an integrated
end-to-end 2D four-corner LAR-PCE Stochastic Kriging witness from J. C. García-Merino,
C. Calvo-Jurado, and E. García-Macías, *Sparse Polynomial Chaos Expansion for Universal Stochastic
Kriging* (`arXiv:2402.10936v1`, `aa_R_manuscript_clean.tex`), proved
under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2402_10936`)

* **Case Study III (3D Stochastic Ishigami Function)**: `ishigamiMean`, `ishigamiMean_def`,
  `continuous_ishigamiMean`,
  `abs_ishigamiMean_le_of_mem_Icc`, `ishigamiNoiseStd`, `ishigamiNoiseStd_def`,
  `ishigamiNoiseStd_nonneg`, `ishigamiNoiseStd_sq`, `ishigamiUniformMeasure`,
  `ishigamiUniformMeasure_def`, `isProbabilityMeasure_ishigamiUniformMeasure`,
  `integrable_ishigamiMean`, `integral_ishigamiMean_eq`,
  `card_hyperbolicIndexSet_three_four_four_fifths`,
  `card_hyperbolicIndexSet_three_seven_four_fifths`.
* **Integrated end-to-end LAR-PCE SK witness**: `larPceSk_end_to_end_witness`, connecting
  `totalDegreeIndexSet`, `pceInfoMatrix`, `pceLooError`, `IsStandardizedDesign`, `lassoSqObj`,
  `gaussianCorrelationMatrix`, `skDiagNoiseCov` (with `eggboxNoiseVar`), `skTotalCov`, `skPred`,
  `skMSE`, `validationERMSE`, and `validationNMAE`.

## Source correspondence

Section 4.3 (`lines 521–574`) and integrated Section 3–4 workflow of
`aa_R_manuscript_clean.tex`:
* `\label{Ishigami_def}` (`lines 525–531`): `ishigamiMean`, `abs_ishigamiMean_le_of_mem_Icc`,
  `ishigamiNoiseStd`, `ishigamiUniformMeasure`, `integral_ishigamiMean_eq`.
* `\label{P3_problem_section}` (`lines 533–535`):
  `card_hyperbolicIndexSet_three_four_four_fifths`,
  `card_hyperbolicIndexSet_three_seven_four_fifths`.
* Integrated LAR-PCE SK workflow (`Sections 2–4`): `larPceSk_end_to_end_witness`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2402_10936

/-! ### 1. Case Study III: 3D Stochastic Ishigami Function -/

section IshigamiBenchmark

/-- Deterministic mean response
$f(x_1, x_2, x_3) = \sin(x_1) + 7 \sin^2(x_2) + \frac{1}{10} x_3^4 \sin(x_1)$ of the 3D Ishigami
benchmark. -/
noncomputable def ishigamiMean (x : Fin 3 → ℝ) : ℝ :=
  Real.sin (x 0) + 7 * Real.sin (x 1) ^ 2 + (1 / 10 : ℝ) * x 2 ^ 4 * Real.sin (x 0)

/-- Definitional unfolding of `ishigamiMean`. -/
theorem ishigamiMean_def (x : Fin 3 → ℝ) :
    ishigamiMean x =
      Real.sin (x 0) + 7 * Real.sin (x 1) ^ 2 + (1 / 10 : ℝ) * x 2 ^ 4 * Real.sin (x 0) := by
  delta ishigamiMean; rfl

/-- Continuity of `ishigamiMean` on `Fin 3 → ℝ`. -/
@[fun_prop]
theorem continuous_ishigamiMean : Continuous ishigamiMean := by
  unfold ishigamiMean; fun_prop

/-- Sharp uniform box bound $|f(x)| \le 8 + \pi^4 / 10$ for $x \in [-\pi, \pi]^3$. -/
theorem abs_ishigamiMean_le_of_mem_Icc {x : Fin 3 → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (-Real.pi) Real.pi) :
    |ishigamiMean x| ≤ 8 + Real.pi ^ 4 / 10 := by
  have hs0 : |Real.sin (x 0)| ≤ 1 := Real.abs_sin_le_one (x 0)
  have hs1 : Real.sin (x 1) ^ 2 ≤ 1 := Real.sin_sq_le_one (x 1)
  have hx2_pow : x 2 ^ 4 ≤ Real.pi ^ 4 := by
    have hp := pow_le_pow_left₀ (abs_nonneg (x 2)) (abs_le.mpr (hx 2)) 4
    rwa [Even.pow_abs (by decide : Even 4)] at hp
  have ht2 : |7 * Real.sin (x 1) ^ 2| ≤ 7 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]; linarith
  have ht3 : |(1 / 10 : ℝ) * x 2 ^ 4 * Real.sin (x 0)| ≤ Real.pi ^ 4 / 10 := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (by positivity))]
    nlinarith [abs_nonneg (Real.sin (x 0)), pow_nonneg Real.pi_pos.le 4]
  rw [ishigamiMean_def]
  linarith [abs_add_le (Real.sin (x 0) + 7 * Real.sin (x 1) ^ 2)
    ((1 / 10 : ℝ) * x 2 ^ 4 * Real.sin (x 0)),
    abs_add_le (Real.sin (x 0)) (7 * Real.sin (x 1) ^ 2)]

/-- Intrinsic noise standard deviation $\sigma_\varepsilon(x) = \sqrt{|f(x)|}$ of the stochastic
Ishigami simulator. -/
noncomputable def ishigamiNoiseStd (x : Fin 3 → ℝ) : ℝ :=
  Real.sqrt |ishigamiMean x|

/-- Definitional unfolding of `ishigamiNoiseStd`. -/
theorem ishigamiNoiseStd_def (x : Fin 3 → ℝ) :
    ishigamiNoiseStd x = Real.sqrt |ishigamiMean x| := by
  delta ishigamiNoiseStd; rfl

/-- Nonnegativity of `ishigamiNoiseStd`. -/
theorem ishigamiNoiseStd_nonneg (x : Fin 3 → ℝ) : 0 ≤ ishigamiNoiseStd x :=
  Real.sqrt_nonneg _

/-- Squared `ishigamiNoiseStd` recovers $|f(x)|$. -/
theorem ishigamiNoiseStd_sq (x : Fin 3 → ℝ) :
    ishigamiNoiseStd x ^ 2 = |ishigamiMean x| :=
  Real.sq_sqrt (abs_nonneg _)

/-- Product uniform probability measure on the 3D Ishigami cube $[-\pi, \pi]^3$. -/
noncomputable def ishigamiUniformMeasure : Measure (Fin 3 → ℝ) :=
  Measure.pi fun _ ↦
    (ENNReal.ofReal (2 * Real.pi))⁻¹ •
      (MeasureTheory.volume.restrict (Set.Icc (-Real.pi) Real.pi))

/-- Definitional unfolding of `ishigamiUniformMeasure`. -/
theorem ishigamiUniformMeasure_def :
    ishigamiUniformMeasure =
      Measure.pi fun _ ↦
        (ENNReal.ofReal (2 * Real.pi))⁻¹ •
          (MeasureTheory.volume.restrict (Set.Icc (-Real.pi) Real.pi)) := by
  delta ishigamiUniformMeasure; rfl

private noncomputable def unifPi1D : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ •
    (MeasureTheory.volume.restrict (Set.Icc (-Real.pi) Real.pi))

private lemma isProbabilityMeasure_unifPi1D : IsProbabilityMeasure unifPi1D := by
  refine ⟨?_⟩
  rw [unifPi1D, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Icc, sub_neg_eq_add, ← two_mul]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h2pi).ne' ENNReal.ofReal_ne_top

/-- `ishigamiUniformMeasure` is a probability measure on `Fin 3 → ℝ`. -/
theorem isProbabilityMeasure_ishigamiUniformMeasure :
    IsProbabilityMeasure ishigamiUniformMeasure := by
  have : IsProbabilityMeasure unifPi1D := isProbabilityMeasure_unifPi1D
  change IsProbabilityMeasure (Measure.pi fun _ : Fin 3 ↦ unifPi1D)
  infer_instance

attribute [local instance] isProbabilityMeasure_ishigamiUniformMeasure

private lemma integrable_unifPi1D_of_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g unifPi1D := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  exact hg.continuousOn.integrableOn_Icc.smul_measure
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr h2pi).ne')

private lemma integral_unifPi1D_eq (g : ℝ → ℝ) :
    ∫ t, g t ∂unifPi1D = (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, g t := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [unifPi1D, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal h2pi.le,
    smul_eq_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]

private lemma integral_unifPi1D_sin : ∫ t : ℝ, Real.sin t ∂unifPi1D = 0 := by
  rw [integral_unifPi1D_eq, integral_sin, Real.cos_neg, sub_self, mul_zero]

private lemma integral_unifPi1D_sin_sq : ∫ t : ℝ, Real.sin t ^ 2 ∂unifPi1D = 1 / 2 := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rw [integral_unifPi1D_eq, integral_sin_sq]
  simp only [Real.sin_neg, Real.sin_pi, neg_zero, zero_mul, sub_zero, zero_add, sub_neg_eq_add]
  field_simp [hpi]
  ring

private lemma ishigami_term1_eq_prod :
    (fun x : Fin 3 → ℝ ↦ Real.sin (x 0)) =
      fun x ↦ ∏ i : Fin 3, if i = 0 then Real.sin (x i) else (1 : ℝ) := by
  ext x; rw [Fin.prod_univ_three]; simp

private lemma ishigami_term2_eq_prod :
    (fun x : Fin 3 → ℝ ↦ 7 * Real.sin (x 1) ^ 2) =
      fun x ↦ (7 : ℝ) * ∏ i : Fin 3, if i = 1 then Real.sin (x i) ^ 2 else (1 : ℝ) := by
  ext x; rw [Fin.prod_univ_three]; simp

private lemma ishigami_term3_eq_prod :
    (fun x : Fin 3 → ℝ ↦ (1 / 10 : ℝ) * x 2 ^ 4 * Real.sin (x 0)) =
      fun x ↦ (1 / 10 : ℝ) * ∏ i : Fin 3,
        if i = 0 then Real.sin (x i) else if i = 2 then x i ^ 4 else (1 : ℝ) := by
  ext x
  rw [Fin.prod_univ_three]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one]
  ring

private lemma integrable_ishigami_term1 :
    Integrable (fun x : Fin 3 → ℝ ↦ Real.sin (x 0)) ishigamiUniformMeasure := by
  have hprob := isProbabilityMeasure_unifPi1D
  have hsf : ∀ _ : Fin 3, SigmaFinite unifPi1D := fun _ ↦ inferInstance
  change Integrable _ (Measure.pi fun _ : Fin 3 ↦ unifPi1D)
  rw [ishigami_term1_eq_prod]
  refine Integrable.fintype_prod (μ := fun _ : Fin 3 ↦ unifPi1D)
    (f := fun i (t : ℝ) ↦ if i = 0 then Real.sin t else (1 : ℝ)) fun i ↦ ?_
  split_ifs <;> exact integrable_unifPi1D_of_continuous (by fun_prop)

private lemma integrable_ishigami_term2 :
    Integrable (fun x : Fin 3 → ℝ ↦ 7 * Real.sin (x 1) ^ 2) ishigamiUniformMeasure := by
  have hprob := isProbabilityMeasure_unifPi1D
  have hsf : ∀ _ : Fin 3, SigmaFinite unifPi1D := fun _ ↦ inferInstance
  change Integrable _ (Measure.pi fun _ : Fin 3 ↦ unifPi1D)
  rw [ishigami_term2_eq_prod]
  refine Integrable.const_mul
    (Integrable.fintype_prod (μ := fun _ : Fin 3 ↦ unifPi1D)
      (f := fun i (t : ℝ) ↦ if i = 1 then Real.sin t ^ 2 else (1 : ℝ)) fun i ↦ ?_) (7 : ℝ)
  split_ifs <;> exact integrable_unifPi1D_of_continuous (by fun_prop)

private lemma integrable_ishigami_term3 :
    Integrable (fun x : Fin 3 → ℝ ↦ (1 / 10 : ℝ) * x 2 ^ 4 * Real.sin (x 0))
      ishigamiUniformMeasure := by
  have hprob := isProbabilityMeasure_unifPi1D
  have hsf : ∀ _ : Fin 3, SigmaFinite unifPi1D := fun _ ↦ inferInstance
  change Integrable _ (Measure.pi fun _ : Fin 3 ↦ unifPi1D)
  rw [ishigami_term3_eq_prod]
  refine Integrable.const_mul
    (Integrable.fintype_prod (μ := fun _ : Fin 3 ↦ unifPi1D)
      (f := fun i (t : ℝ) ↦ if i = 0 then Real.sin t else if i = 2 then t ^ 4 else (1 : ℝ))
      fun i ↦ ?_) (1 / 10 : ℝ)
  split_ifs <;> exact integrable_unifPi1D_of_continuous (by fun_prop)

/-- Integrability of `ishigamiMean` with respect to `ishigamiUniformMeasure`. -/
theorem integrable_ishigamiMean : Integrable ishigamiMean ishigamiUniformMeasure := by
  have hsum := (integrable_ishigami_term1.add integrable_ishigami_term2).add
    integrable_ishigami_term3
  exact hsum.congr (Filter.Eventually.of_forall fun x ↦ (ishigamiMean_def x).symm)

/-- Exact expectation $\mathbb{E}[f(X)] = 7 / 2$ of the 3D Ishigami function under the uniform
distribution on $[-\pi, \pi]^3$. -/
theorem integral_ishigamiMean_eq :
    ∫ x, ishigamiMean x ∂ishigamiUniformMeasure = 7 / 2 := by
  have hprob := isProbabilityMeasure_unifPi1D
  have hsf : ∀ _ : Fin 3, SigmaFinite unifPi1D := fun _ ↦ inferInstance
  have hadd1 : ∫ x : Fin 3 → ℝ,
      ((Real.sin (x 0) + 7 * Real.sin (x 1) ^ 2) + (1 / 10 : ℝ) * x 2 ^ 4 * Real.sin (x 0))
        ∂ishigamiUniformMeasure =
      (∫ x : Fin 3 → ℝ, (Real.sin (x 0) + 7 * Real.sin (x 1) ^ 2) ∂ishigamiUniformMeasure) +
        ∫ x : Fin 3 → ℝ, (1 / 10 : ℝ) * x 2 ^ 4 * Real.sin (x 0) ∂ishigamiUniformMeasure :=
    integral_add (integrable_ishigami_term1.add integrable_ishigami_term2)
      integrable_ishigami_term3
  have hadd2 : ∫ x : Fin 3 → ℝ, (Real.sin (x 0) + 7 * Real.sin (x 1) ^ 2)
      ∂ishigamiUniformMeasure =
      (∫ x : Fin 3 → ℝ, Real.sin (x 0) ∂ishigamiUniformMeasure) +
        ∫ x : Fin 3 → ℝ, 7 * Real.sin (x 1) ^ 2 ∂ishigamiUniformMeasure :=
    integral_add integrable_ishigami_term1 integrable_ishigami_term2
  simp_rw [ishigamiMean_def]
  rw [hadd1, hadd2]
  have hi1 : ∫ x : Fin 3 → ℝ, Real.sin (x 0) ∂ishigamiUniformMeasure = 0 := by
    change ∫ x, _ ∂(Measure.pi fun _ : Fin 3 ↦ unifPi1D) = 0
    rw [ishigami_term1_eq_prod, integral_fintype_prod_eq_prod (μ := fun _ : Fin 3 ↦ unifPi1D)
      (f := fun i (t : ℝ) ↦ if i = 0 then Real.sin t else 1), Fin.prod_univ_three]
    simp [integral_unifPi1D_sin]
  have hi2 : ∫ x : Fin 3 → ℝ, 7 * Real.sin (x 1) ^ 2 ∂ishigamiUniformMeasure = 7 / 2 := by
    change ∫ x, _ ∂(Measure.pi fun _ : Fin 3 ↦ unifPi1D) = 7 / 2
    rw [ishigami_term2_eq_prod, integral_const_mul,
      integral_fintype_prod_eq_prod (μ := fun _ : Fin 3 ↦ unifPi1D)
        (f := fun i (t : ℝ) ↦ if i = 1 then Real.sin t ^ 2 else 1), Fin.prod_univ_three]
    simp [integral_unifPi1D_sin_sq]
    norm_num
  have hi3 : ∫ x : Fin 3 → ℝ, (1 / 10 : ℝ) * x 2 ^ 4 * Real.sin (x 0)
      ∂ishigamiUniformMeasure = 0 := by
    change ∫ x, _ ∂(Measure.pi fun _ : Fin 3 ↦ unifPi1D) = 0
    rw [ishigami_term3_eq_prod, integral_const_mul,
      integral_fintype_prod_eq_prod (μ := fun _ : Fin 3 ↦ unifPi1D)
        (f := fun i (t : ℝ) ↦ if i = 0 then Real.sin t else if i = 2 then t ^ 4 else 1),
      Fin.prod_univ_three]
    simp [integral_unifPi1D_sin]
  rw [hi1, hi2, hi3]
  norm_num

private lemma pow5_rpow_four_fifths_ishigami (n : ℕ) :
    ((n : ℝ) ^ (4 / 5 : ℝ)) ^ (5 : ℕ) = (n ^ 4 : ℕ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
    show (4 / 5 : ℝ) * (5 : ℕ) = (4 : ℕ) by norm_num, Real.rpow_natCast, Nat.cast_pow]

private lemma mem_hyperbolicIndexSet_three_four_fifths_iff {p : ℕ} {α : Fin 3 → ℕ} :
    α ∈ hyperbolicIndexSet 3 p (4 / 5) ↔
      α 0 ≤ p ∧ α 1 ≤ p ∧ α 2 ≤ p ∧
        ((α 0 : ℝ) ^ (4 / 5 : ℝ) + (α 1 : ℝ) ^ (4 / 5 : ℝ) + (α 2 : ℝ) ^ (4 / 5 : ℝ) ≤
          (p : ℝ) ^ (4 / 5 : ℝ)) := by
  have hq : (0 : ℝ) < 4 / 5 := by norm_num
  have hterm : ∀ n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (4 / 5 : ℝ)) =
      (n : ℝ) ^ (4 / 5 : ℝ) := fun n ↦ by
    split_ifs with h0
    · simp [h0, Real.zero_rpow hq.ne']
    · rfl
  have hsum_eq : (if α 0 = 0 then (0 : ℝ) else (α 0 : ℝ) ^ (4 / 5 : ℝ)) +
      (if α 1 = 0 then (0 : ℝ) else (α 1 : ℝ) ^ (4 / 5 : ℝ)) +
      (if α 2 = 0 then (0 : ℝ) else (α 2 : ℝ) ^ (4 / 5 : ℝ)) =
      (α 0 : ℝ) ^ (4 / 5 : ℝ) + (α 1 : ℝ) ^ (4 / 5 : ℝ) + (α 2 : ℝ) ^ (4 / 5 : ℝ) := by
    rw [hterm, hterm, hterm]
  rw [hyperbolicIndexSet_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun ⟨hr, hle⟩ ↦ ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp (hr 0)),
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (hr 1)),
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (hr 2)), ?_⟩,
    fun ⟨h0, h1, h2, hle⟩ ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · rw [qQuasiNorm_def, Fin.sum_univ_three, hsum_eq] at hle
    have hnn : 0 ≤ (α 0 : ℝ) ^ (4 / 5 : ℝ) + (α 1 : ℝ) ^ (4 / 5 : ℝ) +
        (α 2 : ℝ) ^ (4 / 5 : ℝ) := by positivity
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hle hq.le
    rwa [← Real.rpow_mul hnn, one_div_mul_cancel hq.ne', Real.rpow_one] at hp
  · fin_cases i
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le h0)
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le h1)
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le h2)
  · rw [qQuasiNorm_def, Fin.sum_univ_three, hsum_eq]
    have hnn : 0 ≤ (α 0 : ℝ) ^ (4 / 5 : ℝ) + (α 1 : ℝ) ^ (4 / 5 : ℝ) +
        (α 2 : ℝ) ^ (4 / 5 : ℝ) := by positivity
    have hp := Real.rpow_le_rpow hnn hle (by norm_num : (0 : ℝ) ≤ 1 / (4 / 5))
    rwa [← Real.rpow_mul (Nat.cast_nonneg p), mul_one_div_cancel hq.ne', Real.rpow_one] at hp

private def IshigamiFourRel (a b c : ℕ) : Prop :=
  (a + b + c ≤ 3) ∨
    (a = 4 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 4 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 4)

private instance instDecidableIshigamiFourRel (a b c : ℕ) : Decidable (IshigamiFourRel a b c) := by
  unfold IshigamiFourRel; infer_instance

private def ishigamiLb7 : ℕ → ℕ
  | 0 => 0
  | 1 => 1000
  | 2 => 1741
  | 3 => 2408
  | 4 => 3031
  | 5 => 3623
  | 6 => 4192
  | _ => 4743

private def ishigamiUb7 : ℕ → ℕ
  | 0 => 0
  | 1 => 1000
  | 2 => 1742
  | 3 => 2409
  | 4 => 3032
  | 5 => 3624
  | 6 => 4194
  | _ => 4744

private lemma ishigami_rpow_bracket {n : ℕ} (hn : n ≤ 7) :
    (ishigamiLb7 n : ℝ) ≤ 1000 * (n : ℝ) ^ (4 / 5 : ℝ) ∧
      1000 * (n : ℝ) ^ (4 / 5 : ℝ) ≤ (ishigamiUb7 n : ℝ) := by
  have lb (k : ℕ) (r : ℝ) (hr : 0 ≤ r) (h : r ^ (5 : ℕ) ≤ (k ^ 4 : ℕ)) :
      r ≤ (k : ℝ) ^ (4 / 5 : ℝ) :=
    (pow_le_pow_iff_left₀ hr (by positivity) (by norm_num : (5 : ℕ) ≠ 0)).mp
      (by rwa [pow5_rpow_four_fifths_ishigami k])
  have ub (k : ℕ) (r : ℝ) (hr : 0 ≤ r) (h : ((k ^ 4 : ℕ) : ℝ) ≤ r ^ (5 : ℕ)) :
      (k : ℝ) ^ (4 / 5 : ℝ) ≤ r :=
    (pow_le_pow_iff_left₀ (by positivity) hr (by norm_num : (5 : ℕ) ≠ 0)).mp
      (by rwa [pow5_rpow_four_fifths_ishigami k])
  interval_cases n
  · refine ⟨?_, ?_⟩ <;> norm_num [ishigamiLb7, ishigamiUb7]
  · refine ⟨?_, ?_⟩ <;> norm_num [ishigamiLb7, ishigamiUb7]
  · refine ⟨?_, ?_⟩
    · have := lb 2 (1741 / 1000) (by norm_num) (by norm_num)
      norm_num [ishigamiLb7]; linarith
    · have := ub 2 (1742 / 1000) (by norm_num) (by norm_num)
      norm_num [ishigamiUb7]; linarith
  · refine ⟨?_, ?_⟩
    · have := lb 3 (2408 / 1000) (by norm_num) (by norm_num)
      norm_num [ishigamiLb7]; linarith
    · have := ub 3 (2409 / 1000) (by norm_num) (by norm_num)
      norm_num [ishigamiUb7]; linarith
  · refine ⟨?_, ?_⟩
    · have := lb 4 (3031 / 1000) (by norm_num) (by norm_num)
      norm_num [ishigamiLb7]; linarith
    · have := ub 4 (3032 / 1000) (by norm_num) (by norm_num)
      norm_num [ishigamiUb7]; linarith
  · refine ⟨?_, ?_⟩
    · have := lb 5 (3623 / 1000) (by norm_num) (by norm_num)
      norm_num [ishigamiLb7]; linarith
    · have := ub 5 (3624 / 1000) (by norm_num) (by norm_num)
      norm_num [ishigamiUb7]; linarith
  · refine ⟨?_, ?_⟩
    · have := lb 6 (4192 / 1000) (by norm_num) (by norm_num)
      norm_num [ishigamiLb7]; linarith
    · have := ub 6 (4194 / 1000) (by norm_num) (by norm_num)
      norm_num [ishigamiUb7]; linarith
  · refine ⟨?_, ?_⟩
    · have := lb 7 (4743 / 1000) (by norm_num) (by norm_num)
      norm_num [ishigamiLb7]; linarith
    · have := ub 7 (4744 / 1000) (by norm_num) (by norm_num)
      norm_num [ishigamiUb7]; linarith

private lemma rpow_four_fifths_iff_ishigamiFourRel {a b c : ℕ} (ha : a ≤ 4) (hb : b ≤ 4)
    (hc : c ≤ 4) :
    ((a : ℝ) ^ (4 / 5 : ℝ) + (b : ℝ) ^ (4 / 5 : ℝ) + (c : ℝ) ^ (4 / 5 : ℝ) ≤
      (4 : ℝ) ^ (4 / 5 : ℝ)) ↔ IshigamiFourRel a b c := by
  have hbra := ishigami_rpow_bracket (by omega : a ≤ 7)
  have hbrb := ishigami_rpow_bracket (by omega : b ≤ 7)
  have hbrc := ishigami_rpow_bracket (by omega : c ≤ 7)
  have hbr4 := ishigami_rpow_bracket (by omega : 4 ≤ 7)
  constructor
  · intro hineq
    by_contra hnot
    have hq : ∀ x y z : Fin 8, x.1 ≤ 4 → y.1 ≤ 4 → z.1 ≤ 4 → ¬ IshigamiFourRel x.1 y.1 z.1 →
        ishigamiUb7 4 < ishigamiLb7 x.1 + ishigamiLb7 y.1 + ishigamiLb7 z.1 := by decide
    have hlt : ((ishigamiUb7 4 : ℕ) : ℝ) <
        ((ishigamiLb7 a + ishigamiLb7 b + ishigamiLb7 c : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (hq ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ ha hb hc hnot)
    push_cast at hlt
    linarith [hbra.1, hbrb.1, hbrc.1, hbr4.2]
  · intro hrel
    by_cases htop :
        (a = 4 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 4 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 4)
    · rcases htop with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
    · have hq : ∀ x y z : Fin 8, x.1 ≤ 4 → y.1 ≤ 4 → z.1 ≤ 4 → IshigamiFourRel x.1 y.1 z.1 →
          ¬ ((x.1 = 4 ∧ y.1 = 0 ∧ z.1 = 0) ∨ (x.1 = 0 ∧ y.1 = 4 ∧ z.1 = 0) ∨
            (x.1 = 0 ∧ y.1 = 0 ∧ z.1 = 4)) →
          ishigamiUb7 x.1 + ishigamiUb7 y.1 + ishigamiUb7 z.1 ≤ ishigamiLb7 4 := by decide
      have hle : ((ishigamiUb7 a + ishigamiUb7 b + ishigamiUb7 c : ℕ) : ℝ) ≤
          ((ishigamiLb7 4 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (hq ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ ha hb hc hrel htop)
      push_cast at hle
      linarith [hbra.2, hbrb.2, hbrc.2, hbr4.1]

/-- **Exact Scenario 1 hyperbolic PCE basis count for Case Study III**
(`\label{P3_problem_section}`, line 535): at $M = 3$, $p = 4$, and $q = 4 / 5$,
$\mathrm{card}(\mathcal{A}^{3, 4, 4/5}) = 23$. -/
theorem card_hyperbolicIndexSet_three_four_four_fifths :
    (hyperbolicIndexSet 3 4 (4 / 5)).card = 23 := by
  have heq : hyperbolicIndexSet 3 4 (4 / 5) =
      (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range 5).filter
        (fun β ↦ IshigamiFourRel (β 0) (β 1) (β 2)) := by
    ext α
    rw [mem_hyperbolicIndexSet_three_four_fifths_iff, Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨ha, hb, hc, hineq⟩
      refine ⟨fun i ↦ ?_, (rpow_four_fifths_iff_ishigamiFourRel ha hb hc).mp hineq⟩
      fin_cases i
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le ha)
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hb)
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hc)
    · rintro ⟨hr, hpred⟩
      have ha : α 0 ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hr 0))
      have hb : α 1 ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hr 1))
      have hc : α 2 ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hr 2))
      exact ⟨ha, hb, hc, (rpow_four_fifths_iff_ishigamiFourRel ha hb hc).mpr hpred⟩
  rw [heq]; decide

private def IshigamiSevenRel (a b c : ℕ) : Prop :=
  (a + b + c ≤ 5) ∨
    (a = 6 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 6 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 6) ∨
    (a = 5 ∧ b = 1 ∧ c = 0) ∨ (a = 5 ∧ b = 0 ∧ c = 1) ∨
    (a = 1 ∧ b = 5 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 5) ∨
    (a = 0 ∧ b = 5 ∧ c = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 5) ∨
    (a = 7 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 7 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 7)

private instance instDecidableIshigamiSevenRel (a b c : ℕ) :
    Decidable (IshigamiSevenRel a b c) := by
  unfold IshigamiSevenRel; infer_instance

private lemma rpow_four_fifths_iff_ishigamiSevenRel {a b c : ℕ} (ha : a ≤ 7) (hb : b ≤ 7)
    (hc : c ≤ 7) :
    ((a : ℝ) ^ (4 / 5 : ℝ) + (b : ℝ) ^ (4 / 5 : ℝ) + (c : ℝ) ^ (4 / 5 : ℝ) ≤
      (7 : ℝ) ^ (4 / 5 : ℝ)) ↔ IshigamiSevenRel a b c := by
  have hbra := ishigami_rpow_bracket ha
  have hbrb := ishigami_rpow_bracket hb
  have hbrc := ishigami_rpow_bracket hc
  have hbr7 := ishigami_rpow_bracket (by omega : 7 ≤ 7)
  constructor
  · intro hineq
    by_contra hnot
    have hq : ∀ x y z : Fin 8, ¬ IshigamiSevenRel x.1 y.1 z.1 →
        ishigamiUb7 7 < ishigamiLb7 x.1 + ishigamiLb7 y.1 + ishigamiLb7 z.1 := by decide
    have hlt : ((ishigamiUb7 7 : ℕ) : ℝ) <
        ((ishigamiLb7 a + ishigamiLb7 b + ishigamiLb7 c : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (hq ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ hnot)
    push_cast at hlt
    linarith [hbra.1, hbrb.1, hbrc.1, hbr7.2]
  · intro hrel
    by_cases htop :
        (a = 7 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 7 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 7)
    · rcases htop with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
    · have hq : ∀ x y z : Fin 8, IshigamiSevenRel x.1 y.1 z.1 →
          ¬ ((x.1 = 7 ∧ y.1 = 0 ∧ z.1 = 0) ∨ (x.1 = 0 ∧ y.1 = 7 ∧ z.1 = 0) ∨
            (x.1 = 0 ∧ y.1 = 0 ∧ z.1 = 7)) →
          ishigamiUb7 x.1 + ishigamiUb7 y.1 + ishigamiUb7 z.1 ≤ ishigamiLb7 7 := by
        decide
      have hle : ((ishigamiUb7 a + ishigamiUb7 b + ishigamiUb7 c : ℕ) : ℝ) ≤
          ((ishigamiLb7 7 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (hq ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ hrel htop)
      push_cast at hle
      linarith [hbra.2, hbrb.2, hbrc.2, hbr7.1]

/-- **Exact Scenario 3 hyperbolic PCE basis count for Case Study III**
(`\label{P3_problem_section}`, line 535): at $M = 3$, $p = 7$, and $q = 4 / 5$,
$\mathrm{card}(\mathcal{A}^{3, 7, 4/5}) = 68$. -/
theorem card_hyperbolicIndexSet_three_seven_four_fifths :
    (hyperbolicIndexSet 3 7 (4 / 5)).card = 68 := by
  have heq : hyperbolicIndexSet 3 7 (4 / 5) =
      (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range 8).filter
        (fun β ↦ IshigamiSevenRel (β 0) (β 1) (β 2)) := by
    ext α
    rw [mem_hyperbolicIndexSet_three_four_fifths_iff, Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨ha, hb, hc, hineq⟩
      refine ⟨fun i ↦ ?_, (rpow_four_fifths_iff_ishigamiSevenRel ha hb hc).mp hineq⟩
      fin_cases i
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le ha)
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hb)
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hc)
    · rintro ⟨hr, hpred⟩
      have ha : α 0 ≤ 7 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hr 0))
      have hb : α 1 ≤ 7 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hr 1))
      have hc : α 2 ≤ 7 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hr 2))
      exact ⟨ha, hb, hc, (rpow_four_fifths_iff_ishigamiSevenRel ha hb hc).mpr hpred⟩
  rw [heq]; decide

end IshigamiBenchmark

/-! ### 2. End-to-End LAR-PCE Stochastic Kriging Benchmark Witness -/

section EndToEndWitness

private lemma skPred_mulVec_eq {k s : ℕ} {Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ}
    (hSigma : (skTotalCov Sigma_Z Sigma_eps).PosDef) {Psi : Matrix (Fin k) (Fin s) ℝ}
    (hPsi : Function.Injective Psi.mulVec) (b psi : Fin s → ℝ) (c : Fin k → ℝ) :
    skPred Sigma_Z Sigma_eps Psi (Psi *ᵥ b) psi c = psi ⬝ᵥ b := by
  have hres0 : glsResidualSq (skTotalCov Sigma_Z Sigma_eps) Psi (Psi *ᵥ b) b = 0 := by
    rw [glsResidualSq_def, sub_self, Matrix.mulVec_zero, dotProduct_zero]
  have hle := glsResidualSq_glsEstimator_le hSigma hPsi (Psi *ᵥ b) b
  have hnn := glsResidualSq_nonneg hSigma.posSemidef Psi (Psi *ᵥ b)
    (glsEstimator (skTotalCov Sigma_Z Sigma_eps) Psi (Psi *ᵥ b))
  have heq : glsResidualSq (skTotalCov Sigma_Z Sigma_eps) Psi (Psi *ᵥ b) b =
      glsResidualSq (skTotalCov Sigma_Z Sigma_eps) Psi (Psi *ᵥ b)
        (glsEstimator (skTotalCov Sigma_Z Sigma_eps) Psi (Psi *ᵥ b)) := by linarith
  have hb : skBetaHat Sigma_Z Sigma_eps Psi (Psi *ᵥ b) = b := by
    rw [skBetaHat_def]
    exact ((glsResidualSq_eq_glsEstimator_iff hSigma hPsi (Psi *ᵥ b) b).mp heq).symm
  rw [skPred_def, hb, sub_self, Matrix.mulVec_zero, dotProduct_zero, add_zero]

/-- **End-to-end LAR-PCE Stochastic Kriging benchmark witness**:
on the four 2D corners `pts = ![![-1, -1], ![1, -1], ![-1, 1], ![1, 1]]` (`pts_e` in
`EuclideanSpace ℝ (Fin 2)`), linear Legendre index set `A = totalDegreeIndexSet 2 1`,
`pceInfoMatrix`, standardized active submatrix `Psi_std`, isotropic `gaussianCorrelationMatrix`,
and heteroscedastic `skDiagNoiseCov` from `eggboxNoiseVar`:
1. `pceInfoMatrix A legendrePCEBasis pts` has invertible Gram matrix, zero LOO error on the affine
   signal `y_aff = ![1, 2, 3, 4]`, and closed-form LOO error `16 / 3 > 0` on the non-affine corner
   indicator `y = ![0, 0, 0, 1]`;
2. `Psi_std` satisfies `IsStandardizedDesign` and `![0, 1]` globally minimizes
   `lassoSqObj Psi_std y_aff 2` (sparse LASSO/LAR feature selection);
3. `skTotalCov Sigma_Z Sigma_eps` is positive definite, `skPred` reproduces `y_aff` with zero
   `validationERMSE`, `0 < skMSE` holds at the origin, and the SK surrogate on non-affine `y` has
   strictly positive `validationERMSE` and `validationNMAE`. -/
theorem larPceSk_end_to_end_witness :
    let pts : Fin 4 → Fin 2 → ℝ := ![![-1, -1], ![1, -1], ![-1, 1], ![1, 1]]
    let pts_e : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦ WithLp.toLp 2 (pts i)
    let A : Finset (Fin 2 → ℕ) := totalDegreeIndexSet 2 1
    let idx : Fin 3 → Fin 2 → ℕ := ![![0, 0], ![1, 0], ![0, 1]]
    let Psi : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun i j ↦ legendrePCEBasis (idx j) (pts i)
    let Psi_std : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ Psi i j.succ / (2 * Real.sqrt 3)
    let Sigma_Z := gaussianCorrelationMatrix pts_e 1
    let Sigma_eps := skDiagNoiseCov (fun i ↦ eggboxNoiseVar (pts i)) (fun _ ↦ 10)
    let y_aff : Fin 4 → ℝ := ![1, 2, 3, 4]
    let y : Fin 4 → ℝ := ![0, 0, 0, 1]
    let y_bar : Fin 4 → ℝ := ![0, 0, 0, 2]
    let Mhat_aff : Fin 4 → ℝ := fun i ↦
      skPred Sigma_Z Sigma_eps Psi y_aff (Psi.row i) (gaussianCrossCorrVec pts_e 1 (pts_e i))
    let Mhat : Fin 4 → ℝ := fun i ↦
      skPred Sigma_Z Sigma_eps Psi y (Psi.row i) (gaussianCrossCorrVec pts_e 1 (pts_e i))
    IsUnit (gramMatrix (pceInfoMatrix A legendrePCEBasis pts)).det ∧
      pceLooError A legendrePCEBasis pts y_aff = 0 ∧
      pceLooError A legendrePCEBasis pts y = 16 / 3 ∧
      IsStandardizedDesign Psi_std ∧
      IsMinOn (lassoSqObj Psi_std y_aff 2) Set.univ ![0, 1] ∧
      (skTotalCov Sigma_Z Sigma_eps).PosDef ∧
      0 < skMSE 2 Sigma_Z Sigma_eps Psi
        (fun j ↦ legendrePCEBasis (idx j) 0) (gaussianCrossCorrVec pts_e 1 0) ∧
      validationERMSE Mhat_aff y_aff = 0 ∧
      0 < validationERMSE Mhat y ∧
      0 < validationNMAE Mhat y y_bar := by
  intro pts pts_e A idx Psi Psi_std Sigma_Z Sigma_eps y_aff y y_bar Mhat_aff Mhat
  obtain ⟨_, _, hunit, _, _, hlev, hloo_y, _, _⟩ := pceLoo_two_four_legendre_witness
  have hrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hPsi_eval : ∀ (i : Fin 4) (j : Fin 3), Psi i j =
      ![![1, -Real.sqrt 3, -Real.sqrt 3],
        ![1, Real.sqrt 3, -Real.sqrt 3],
        ![1, -Real.sqrt 3, Real.sqrt 3],
        ![1, Real.sqrt 3, Real.sqrt 3]] i j := fun i j ↦ by
    dsimp [Psi]; rw [legendrePCEBasis_def, Fin.prod_univ_two]
    fin_cases i <;> fin_cases j <;> simp [idx, pts] <;> norm_num
  have hPsi_std_eval : ∀ (i : Fin 4) (j : Fin 2), Psi_std i j =
      ![![-1 / 2, -1 / 2], ![1 / 2, -1 / 2], ![-1 / 2, 1 / 2], ![1 / 2, 1 / 2]] i j := by
    intro i j; dsimp [Psi_std]; rw [hPsi_eval i j.succ]
    fin_cases i <;> fin_cases j <;> simp <;> field_simp [hrt3_ne]
  have hstd : IsStandardizedDesign Psi_std := by
    rw [isStandardizedDesign_iff]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;>
      fin_cases j <;> simp [Fin.sum_univ_four, hPsi_std_eval] <;> norm_num
  have hlasso : IsMinOn (lassoSqObj Psi_std y_aff 2) Set.univ ![0, 1] := by
    rw [isMinOn_lassoSqObj_iff_kkt Psi_std y_aff (by norm_num)]
    have hcorr : Psi_stdᵀ *ᵥ (y_aff - Psi_std *ᵥ ![0, 1]) = ![1, 1] := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
        Matrix.transpose_apply, Pi.sub_apply, hPsi_std_eval, y_aff]
      fin_cases j <;> norm_num
    rw [hcorr]
    refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩ <;> fin_cases j <;> norm_num at *
  have hy_aff_col : ∃ a : {α : Fin 2 → ℕ // α ∈ A} → ℝ,
      pceInfoMatrix A legendrePCEBasis pts *ᵥ a = y_aff := by
    classical
    have hmem0 : ![0, 0] ∈ A := by
      rw [mem_totalDegreeIndexSet_iff, multiDeg_def, Fin.sum_univ_two]; norm_num
    have hmem1 : ![1, 0] ∈ A := by
      rw [mem_totalDegreeIndexSet_iff, multiDeg_def, Fin.sum_univ_two]; norm_num
    have hmem2 : ![0, 1] ∈ A := by
      rw [mem_totalDegreeIndexSet_iff, multiDeg_def, Fin.sum_univ_two]; norm_num
    let c_full : (Fin 2 → ℕ) → ℝ := fun α ↦
      if α = ![0, 0] then 5 / 2
      else if α = ![1, 0] then 1 / (2 * Real.sqrt 3)
      else if α = ![0, 1] then 1 / Real.sqrt 3
      else 0
    refine ⟨fun α ↦ c_full α.1, ?_⟩
    ext i
    rw [pceInfoMatrix_mulVec, pceExpansion_def]
    have hsub : ({![0, 0], ![1, 0], ![0, 1]} : Finset (Fin 2 → ℕ)) ⊆ A := by
      intro α hα; simp only [Finset.mem_insert, Finset.mem_singleton] at hα
      rcases hα with rfl | rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub (fun α _ hnot ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [c_full, hnot.1, hnot.2.1, hnot.2.2])]
    have hne01 : (![0, 0] : Fin 2 → ℕ) ≠ ![1, 0] := fun h ↦ by
      have := congrFun h 0; norm_num at this
    have hne02 : (![0, 0] : Fin 2 → ℕ) ≠ ![0, 1] := fun h ↦ by
      have := congrFun h 1; norm_num at this
    have hne12 : (![1, 0] : Fin 2 → ℕ) ≠ ![0, 1] := fun h ↦ by
      have := congrFun h 0; norm_num at this
    rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
      Finset.sum_singleton]
    have hl0 : legendrePCEBasis ![0, 0] (pts i) = Psi i 0 := rfl
    have hl1 : legendrePCEBasis ![1, 0] (pts i) = Psi i 1 := rfl
    have hl2 : legendrePCEBasis ![0, 1] (pts i) = Psi i 2 := rfl
    rw [hl0, hl1, hl2, hPsi_eval i 0, hPsi_eval i 1, hPsi_eval i 2]
    simp only [c_full, ↓reduceIte, hne01.symm, hne02.symm, hne12.symm]
    fin_cases i <;> simp [y_aff] <;> field_simp [hrt3_ne] <;> ring
  have hloo_aff : pceLooError A legendrePCEBasis pts y_aff = 0 := by
    have htss_aff : 0 < totalSumSq y_aff :=
      (totalSumSq_pos_iff y_aff).mpr ⟨0, 1, by norm_num [y_aff]⟩
    rw [pceLooError_eq_looError]
    exact (looError_eq_zero_iff_exists_mulVec hunit htss_aff (fun i ↦ (hlev i).2.ne)).mpr
      hy_aff_col
  have hpts_inj : Function.Injective pts_e := by
    intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
    fin_cases i <;> fin_cases j <;> simp [pts_e, pts] at h0 h1 ⊢ <;> linarith
  have hZ : Sigma_Z.PosDef := posDef_gaussianCorrelationMatrix hpts_inj one_pos
  have hEps : Sigma_eps.PosDef :=
    posDef_skDiagNoiseCov (fun i ↦ eggboxNoiseVar_pos (pts i)) (fun _ ↦ by decide)
  have hSigma : (skTotalCov Sigma_Z Sigma_eps).PosDef :=
    posDef_skTotalCov_of_posDef_left hZ hEps.posSemidef
  have hPsi_inj : Function.Injective Psi.mulVec := by
    intro u v huv
    have hsub : Psi *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hr (i : Fin 4) := congrFun hsub i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hPsi_eval, Pi.sub_apply,
      Pi.zero_apply] at hr
    have hr0 := hr 0; have hr1 := hr 1; have hr2 := hr 2; have hr3 := hr 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hr0 hr1 hr2 hr3
    have hd0 : u 0 - v 0 = 0 := by linarith
    have hd1 : Real.sqrt 3 * (u 1 - v 1) = 0 := by linarith
    have hd2 : Real.sqrt 3 * (u 2 - v 2) = 0 := by linarith
    ext j
    fin_cases j
    · exact sub_eq_zero.mp hd0
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_left hrt3_ne)
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hd2).resolve_left hrt3_ne)
  let c0 := gaussianCrossCorrVec pts_e 1 0
  let pts5 : Fin 1 ⊕ Fin 4 → EuclideanSpace ℝ (Fin 2) := Sum.elim (fun _ ↦ 0) pts_e
  have hZ_blk : (Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ))
      (Matrix.of fun (_ : Fin 1) j ↦ c0 j) (Matrix.of fun i (_ : Fin 1) ↦ c0 i)
      Sigma_Z).PosSemidef := by
    have heq : Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ))
        (Matrix.of fun (_ : Fin 1) j ↦ c0 j) (Matrix.of fun i (_ : Fin 1) ↦ c0 i) Sigma_Z =
        (Matrix.of (gaussianCorrelation (M := 2) 1)).submatrix pts5 pts5 := by
      ext (i | i) (j | j)
      · simp [pts5]
      · simp [pts5, c0, gaussianCrossCorrVec_apply]
      · simp [pts5, c0, gaussianCrossCorrVec_apply, gaussianCorrelation_symm]
      · simp [pts5, Sigma_Z, gaussianCorrelationMatrix_apply]
    exact heq ▸ (isStrictlyPosDef_gaussianCorrelation (M := 2) one_pos).posSemidef.submatrix pts5
  have hS1_swap : (Matrix.fromBlocks (skTotalCov Sigma_Z Sigma_eps)
      (Matrix.of fun i (_ : Fin 1) ↦ c0 i) (Matrix.of fun (_ : Fin 1) j ↦ c0 j)
      (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ))).PosSemidef := by
    convert (posSemidef_skJointCov hZ_blk hEps.posSemidef).submatrix
      (Equiv.sumComm (Fin 4) (Fin 1)) using 1
    rw [skJointCov_def]
    ext (i | i) (j | j) <;> rfl
  have hmse1 := skMSE_nonneg hSigma hPsi_inj hS1_swap (fun j ↦ legendrePCEBasis (idx j) 0)
  have hmse_pos : 0 < skMSE 2 Sigma_Z Sigma_eps Psi
      (fun j ↦ legendrePCEBasis (idx j) 0) c0 := by
    rw [skMSE_def] at hmse1 ⊢; linarith
  have hy_aff_psi : y_aff = Psi *ᵥ ![5 / 2, 1 / (2 * Real.sqrt 3), 1 / Real.sqrt 3] := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hPsi_eval]
    fin_cases i <;> simp [y_aff] <;> field_simp [hrt3_ne] <;> ring
  have hMhat_aff_eq : Mhat_aff = y_aff := by
    ext i; dsimp [Mhat_aff]; rw [hy_aff_psi, skPred_mulVec_eq hSigma hPsi_inj]; rfl
  have herm_aff : validationERMSE Mhat_aff y_aff = 0 :=
    (validationERMSE_zero_iff Mhat_aff y_aff).mpr hMhat_aff_eq
  have hMhat_ne : Mhat ≠ y := by
    intro h_eq
    let β_y := skBetaHat Sigma_Z Sigma_eps Psi y
    let r_y := y - Psi *ᵥ β_y
    let w_y := (skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ r_y
    have hDw : (Sigma_Z + Sigma_eps) *ᵥ w_y = r_y := by
      rw [← skTotalCov_def, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hSigma.det_pos.ne'.isUnit, Matrix.one_mulVec]
    have hEps_w : Sigma_eps *ᵥ w_y = 0 := by
      ext i
      have hi := congrFun h_eq i
      have hcol : gaussianCrossCorrVec pts_e 1 (pts_e i) ⬝ᵥ w_y = (Sigma_Z *ᵥ w_y) i := by
        rw [gaussianCrossCorrVec_eq_col, dotProduct]
        simp only [Sigma_Z, Matrix.col_apply, Matrix.mulVec, dotProduct,
          gaussianCorrelationMatrix_apply, gaussianCorrelation_symm]
      have hpred : Mhat i = (Psi *ᵥ β_y) i + (Sigma_Z *ᵥ w_y) i := by
        dsimp [Mhat]; rw [skPred_def, hcol]; rfl
      have hrow := congrFun hDw i
      simp only [Matrix.add_mulVec, Pi.add_apply, r_y, Pi.sub_apply] at hrow
      rw [hpred] at hi
      change (Sigma_eps *ᵥ w_y) i = 0
      linarith
    have hw0 : w_y = 0 := by
      by_contra hw_ne
      have hpos := hEps.dotProduct_mulVec_pos hw_ne
      rw [hEps_w, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    have hr0 : r_y = 0 := by rw [← hDw, hw0, Matrix.mulVec_zero]
    have hy_psi : y = Psi *ᵥ β_y := sub_eq_zero.mp hr0
    have hy0 := congrFun hy_psi 0; have hy1 := congrFun hy_psi 1
    have hy2 := congrFun hy_psi 2; have hy3 := congrFun hy_psi 3
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hPsi_eval, y,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hy0 hy1 hy2 hy3
    linarith
  have herm_pos : 0 < validationERMSE Mhat y :=
    lt_of_le_of_ne (validationERMSE_nonneg Mhat y)
      (fun h0 ↦ hMhat_ne ((validationERMSE_zero_iff Mhat y).mp h0.symm))
  have hσ_pos : 0 < validationNoiseStd y_bar y := by
    have hne_bar : y_bar ≠ y := fun h ↦ by
      have := congrFun h 3; norm_num [y_bar, y] at this
    exact lt_of_le_of_ne (validationNoiseStd_nonneg y_bar y)
      (fun h0 ↦ hne_bar ((validationNoiseStd_zero_iff y_bar y).mp h0.symm))
  have hnmae_pos : 0 < validationNMAE Mhat y y_bar :=
    lt_of_le_of_ne (validationNMAE_nonneg Mhat y y_bar)
      (fun h0 ↦ hMhat_ne ((validationNMAE_eq_zero_iff (by decide) hσ_pos).mp h0.symm))
  exact ⟨hunit, hloo_aff, hloo_y, hstd, hlasso, hSigma, hmse_pos, herm_aff, herm_pos, hnmae_pos⟩

end EndToEndWitness

end Papers.arxiv_2402_10936
