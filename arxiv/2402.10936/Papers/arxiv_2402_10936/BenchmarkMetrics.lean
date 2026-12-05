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

public import PaperLib.Probability.Queueing.StrategicPricing
public import PaperLib.Statistics.Estimation.IntervalRegression.BandLoss
public import Papers.arxiv_2402_10936.PolynomialChaos

/-!
# Validation Metrics, M/M/1 Queue, Neyman Allocation, and 2D Eggbox (`arXiv:2402.10936v1`)

Formalization of the general Section 4 validation error metrics (`\label{errormetrics}`,
lines 362–372), Case Study I on the M/M/1 queue and standard-deviation-proportional Neyman
replication allocation (`\label{MM1}`, lines 375–467),
and Case Study II on the 2D noisy eggbox surface (`\label{P2_problem_section}`,
lines 468–520) from J. C. García-Merino, C. Calvo-Jurado, and E. García-Macías,
*Sparse Polynomial Chaos Expansion for Universal Stochastic Kriging* (`arXiv:2402.10936v1`,
`aa_R_manuscript_clean.tex`), proved under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2402_10936`)

* **Validation error metrics**: `validationERMSE`, `validationNoiseStd`,
  `validationNMAE`, `validationERMSE_nonneg`, `validationERMSE_sq`, `validationERMSE_zero_iff`,
  `validationNoiseStd_nonneg`, `validationNoiseStd_sq`, `validationNoiseStd_zero_iff`,
  `validationNMAE_nonneg`, `abs_sub_div_le_validationNMAE`, `validationNMAE_le_validationERMSE`,
  `validationERMSE_le_mul_validationNMAE`, `validationNMAE_eq_zero_iff`.
* **Case Study I (M/M/1 Queue & Neyman Budget Allocation)**: `mm1Response`,
  `mm1Response_eq_mm1SojournTime`, `mm1Response_pos`,
  `mm1Response_strictMonoOn`, `mm1IntrinsicVar`, `mm1IntrinsicVar_pos`,
  `mm1IntrinsicVar_strictMonoOn`, `mm1_scenario_budgets`, `neymanAlloc`, `neymanAlloc_pos`,
  `sum_neymanAlloc_eq`, `sum_div_neymanAlloc_eq`, `sum_div_neymanAlloc_le`,
  `sum_div_eq_neymanAlloc_iff`.
* **Case Study II (2D Eggbox Surface & Hyperbolic Truncation Counts)**: `eggboxMean`,
  `continuous_eggboxMean`,
  `abs_eggboxMean_le_two`, `eggboxNoiseVar`, `continuous_eggboxNoiseVar`,
  `eggboxNoiseVar_eq_two_sub_cos`, `eggboxNoiseVar_mem_Icc`, `eggboxNoiseVar_pos`,
  `eggbox_truncation_card_witness`, `card_hyperbolicIndexSet_two_five_four_fifths`.

## Source correspondence

Section 4 (`lines 358–520`) of `aa_R_manuscript_clean.tex`:
* `\label{errormetrics}` (`lines 362–372`): `validationERMSE`, `validationNoiseStd`,
  `validationNMAE`, `abs_sub_div_le_validationNMAE`, `validationNMAE_le_validationERMSE`,
  `validationERMSE_le_mul_validationNMAE`, `validationNMAE_eq_zero_iff`.
* `\label{MM1}`, `\label{MM1_Budget}` (`lines 375–467`):
  `mm1Response`, `mm1Response_eq_mm1SojournTime`, `mm1IntrinsicVar`,
  `mm1IntrinsicVar_strictMonoOn`, `mm1_scenario_budgets`, `neymanAlloc`,
  `sum_neymanAlloc_eq`, `sum_div_neymanAlloc_le`, `sum_div_eq_neymanAlloc_iff`.
* `\label{P2_problem_section}`, `\label{P2_def}` (`lines 468–520`, esp. line 495):
  `eggboxMean`, `abs_eggboxMean_le_two`, `eggboxNoiseVar`, `eggboxNoiseVar_mem_Icc`,
  `eggbox_truncation_card_witness`, `card_hyperbolicIndexSet_two_five_four_fifths`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory PaperLib.Statistics ProbabilityTheory
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2402_10936

/-! ### 1. Validation Error Metrics -/

section ValidationMetrics

/-- Empirical root mean squared error
$\mathrm{ERMSE} = \sqrt{\frac{1}{K} \sum_{i=1}^K (\widehat{\mathcal{M}}_i - \mathcal{M}_i)^2}$
over a $K$-point validation set. -/
noncomputable def validationERMSE {K : ℕ} (Mhat M : Fin K → ℝ) : ℝ :=
  sampleRMSE Finset.univ (fun i ↦ Mhat i - M i)
lemma validationERMSE_def {K : ℕ} (Mhat M : Fin K → ℝ) :
    validationERMSE Mhat M = sampleRMSE Finset.univ (fun i ↦ Mhat i - M i) := rfl

/-- Nonnegativity of `validationERMSE`. -/
theorem validationERMSE_nonneg {K : ℕ} (Mhat M : Fin K → ℝ) :
    0 ≤ validationERMSE Mhat M := by
  rw [validationERMSE_def]; exact sampleRMSE_nonneg Finset.univ _

/-- Squared `validationERMSE` equals the empirical mean squared validation residual
$\frac{1}{K} \sum_{i=1}^K (\widehat{\mathcal{M}}_i - \mathcal{M}_i)^2$. -/
theorem validationERMSE_sq {K : ℕ} (Mhat M : Fin K → ℝ) :
    (validationERMSE Mhat M) ^ 2 = (∑ i : Fin K, (Mhat i - M i) ^ 2) / (K : ℝ) := by
  rw [validationERMSE_def, sampleRMSE_sq, Finset.card_univ, Fintype.card_fin]

/-- `validationERMSE Mhat M` vanishes if and only if `Mhat = M`. -/
theorem validationERMSE_zero_iff {K : ℕ} (Mhat M : Fin K → ℝ) :
    validationERMSE Mhat M = 0 ↔ Mhat = M := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [validationERMSE_def, Finset.univ_eq_empty, sampleRMSE_empty]
    simp [Subsingleton.elim Mhat M]
  · have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    rw [validationERMSE_def, sampleRMSE_zero_iff hne]
    refine ⟨fun h ↦ funext fun i ↦ sub_eq_zero.mp (h i (Finset.mem_univ i)),
      fun h i _ ↦ by rw [h, sub_self]⟩

/-- Validation noise root mean squared deviation
$\sigma_{VS} = \sqrt{\frac{1}{K} \sum_{i=1}^K (\overline{\mathcal{M}}_i - \mathcal{M}_i)^2}$. -/
noncomputable def validationNoiseStd {K : ℕ} (Mbar M : Fin K → ℝ) : ℝ :=
  sampleRMSE Finset.univ (fun i ↦ Mbar i - M i)
lemma validationNoiseStd_def {K : ℕ} (Mbar M : Fin K → ℝ) :
    validationNoiseStd Mbar M = sampleRMSE Finset.univ (fun i ↦ Mbar i - M i) := rfl

/-- Nonnegativity of `validationNoiseStd`. -/
theorem validationNoiseStd_nonneg {K : ℕ} (Mbar M : Fin K → ℝ) :
    0 ≤ validationNoiseStd Mbar M := by
  rw [validationNoiseStd_def]; exact sampleRMSE_nonneg Finset.univ _

/-- Squared `validationNoiseStd` equals $\frac{1}{K} \sum_{i=1}^K (\overline{\mathcal{M}}_i -
\mathcal{M}_i)^2$. -/
theorem validationNoiseStd_sq {K : ℕ} (Mbar M : Fin K → ℝ) :
    (validationNoiseStd Mbar M) ^ 2 = (∑ i : Fin K, (Mbar i - M i) ^ 2) / (K : ℝ) := by
  rw [validationNoiseStd_def, sampleRMSE_sq, Finset.card_univ, Fintype.card_fin]

/-- `validationNoiseStd Mbar M` vanishes if and only if `Mbar = M`. -/
theorem validationNoiseStd_zero_iff {K : ℕ} (Mbar M : Fin K → ℝ) :
    validationNoiseStd Mbar M = 0 ↔ Mbar = M :=
  validationERMSE_zero_iff Mbar M

/-- Normalized maximum absolute error
$\mathrm{NMAE} = \max_{1 \le i \le K}
\frac{|\widehat{\mathcal{M}}_i - \mathcal{M}_i|}{K \sigma_{VS}}$
over a $K$-point validation set. -/
noncomputable def validationNMAE {K : ℕ} (Mhat M Mbar : Fin K → ℝ) : ℝ :=
  if hK : (Finset.univ : Finset (Fin K)).Nonempty then
    (Finset.univ.sup' hK fun i ↦ |Mhat i - M i|) /
      ((K : ℝ) * validationNoiseStd Mbar M)
  else 0
lemma validationNMAE_def {K : ℕ} (Mhat M Mbar : Fin K → ℝ) :
    validationNMAE Mhat M Mbar =
      if hK : (Finset.univ : Finset (Fin K)).Nonempty then
        (Finset.univ.sup' hK fun i ↦ |Mhat i - M i|) /
          ((K : ℝ) * validationNoiseStd Mbar M)
      else 0 := rfl

/-- Nonnegativity of `validationNMAE`. -/
theorem validationNMAE_nonneg {K : ℕ} (Mhat M Mbar : Fin K → ℝ) :
    0 ≤ validationNMAE Mhat M Mbar := by
  rw [validationNMAE_def]
  by_cases hne : (Finset.univ : Finset (Fin K)).Nonempty
  · simp only [hne, ↓reduceDIte]
    have ⟨i₀, hi₀⟩ := hne
    have hsup : 0 ≤ Finset.univ.sup' hne fun i ↦ |Mhat i - M i| :=
      (abs_nonneg (Mhat i₀ - M i₀)).trans
        (Finset.le_sup' (fun i : Fin K ↦ |Mhat i - M i|) hi₀)
    exact div_nonneg hsup (mul_nonneg (Nat.cast_nonneg K) (validationNoiseStd_nonneg Mbar M))
  · simp [hne]

/-- Pointwise normalized residual bound
$|\widehat{\mathcal{M}}_i - \mathcal{M}_i| / (K \sigma_{VS}) \le \mathrm{NMAE}$ when
$0 < \sigma_{VS}$. -/
theorem abs_sub_div_le_validationNMAE {K : ℕ} {Mhat M Mbar : Fin K → ℝ}
    (hσ : 0 < validationNoiseStd Mbar M) (i : Fin K) :
    |Mhat i - M i| / ((K : ℝ) * validationNoiseStd Mbar M) ≤ validationNMAE Mhat M Mbar := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨i, Finset.mem_univ i⟩
  have hden : 0 < (K : ℝ) * validationNoiseStd Mbar M :=
    mul_pos (Nat.cast_pos.mpr i.pos) hσ
  rw [validationNMAE_def]
  simp only [hne, ↓reduceDIte]
  exact div_le_div_of_nonneg_right
    (Finset.le_sup' (fun j : Fin K ↦ |Mhat j - M j|) (Finset.mem_univ i)) hden.le

/-- Upper bound $\mathrm{NMAE} \le \mathrm{ERMSE} / (\sqrt{K}\,\sigma_{VS})$ when $0 < K$ and
$0 < \sigma_{VS}$. -/
theorem validationNMAE_le_validationERMSE {K : ℕ} {Mhat M Mbar : Fin K → ℝ}
    (hK : 0 < K) (hσ : 0 < validationNoiseStd Mbar M) :
    validationNMAE Mhat M Mbar ≤
      validationERMSE Mhat M / (Real.sqrt (K : ℝ) * validationNoiseStd Mbar M) := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsup_le : (Finset.univ.sup' hne fun i ↦ |Mhat i - M i|) ≤
      Real.sqrt (K : ℝ) * validationERMSE Mhat M := by
    refine Finset.sup'_le hne _ fun i _ ↦ ?_
    have hsq_le : (Mhat i - M i) ^ 2 ≤ (K : ℝ) * (validationERMSE Mhat M) ^ 2 := by
      rw [validationERMSE_sq, mul_div_cancel₀ _ hK_pos.ne']
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (Mhat j - M j)) (Finset.mem_univ i)
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul hK_pos.le,
      Real.sqrt_sq (validationERMSE_nonneg Mhat M)] at hsqrt
  rw [validationNMAE_def]
  simp only [hne, ↓reduceDIte]
  calc
    (Finset.univ.sup' hne fun i ↦ |Mhat i - M i|) / ((K : ℝ) * validationNoiseStd Mbar M)
        ≤ (Real.sqrt (K : ℝ) * validationERMSE Mhat M) /
            ((K : ℝ) * validationNoiseStd Mbar M) :=
          div_le_div_of_nonneg_right hsup_le (mul_pos hK_pos hσ).le
    _ = validationERMSE Mhat M / (Real.sqrt (K : ℝ) * validationNoiseStd Mbar M) := by
          rw [show ((K : ℝ) * validationNoiseStd Mbar M) =
              Real.sqrt (K : ℝ) * (Real.sqrt (K : ℝ) * validationNoiseStd Mbar M) by
                rw [← mul_assoc, Real.mul_self_sqrt hK_pos.le],
            mul_div_mul_left _ _ (Real.sqrt_pos.mpr hK_pos).ne']

/-- Reverse bound $\mathrm{ERMSE} \le (K \sigma_{VS}) \cdot \mathrm{NMAE}$ when $0 < K$ and
$0 < \sigma_{VS}$. -/
theorem validationERMSE_le_mul_validationNMAE {K : ℕ} {Mhat M Mbar : Fin K → ℝ}
    (hK : 0 < K) (hσ : 0 < validationNoiseStd Mbar M) :
    validationERMSE Mhat M ≤
      ((K : ℝ) * validationNoiseStd Mbar M) * validationNMAE Mhat M Mbar := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hden_pos : 0 < (K : ℝ) * validationNoiseStd Mbar M := mul_pos hK_pos hσ
  set M_sup := Finset.univ.sup' hne fun i ↦ |Mhat i - M i|
  have hsup_nn : 0 ≤ M_sup :=
    (abs_nonneg _).trans
      (Finset.le_sup' (fun i : Fin K ↦ |Mhat i - M i|) (Finset.mem_univ ⟨0, hK⟩))
  have hrhs : ((K : ℝ) * validationNoiseStd Mbar M) * validationNMAE Mhat M Mbar = M_sup := by
    rw [validationNMAE_def]
    simp only [hne, ↓reduceDIte]
    exact mul_div_cancel₀ _ hden_pos.ne'
  rw [hrhs, ← Real.sqrt_sq (validationERMSE_nonneg Mhat M), ← Real.sqrt_sq hsup_nn]
  refine Real.sqrt_le_sqrt ?_
  rw [validationERMSE_sq, div_le_iff₀ hK_pos]
  calc
    ∑ i : Fin K, (Mhat i - M i) ^ 2
        ≤ ∑ _i : Fin K, M_sup ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sq_abs (Mhat i - M i)]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (Finset.le_sup' (fun j : Fin K ↦ |Mhat j - M j|) (Finset.mem_univ i)) 2
    _ = M_sup ^ 2 * (K : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- Under $0 < K$ and $0 < \sigma_{VS}$, `validationNMAE Mhat M Mbar = 0` if and only if
`Mhat = M`. -/
theorem validationNMAE_eq_zero_iff {K : ℕ} {Mhat M Mbar : Fin K → ℝ}
    (hK : 0 < K) (hσ : 0 < validationNoiseStd Mbar M) :
    validationNMAE Mhat M Mbar = 0 ↔ Mhat = M := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hden_pos : 0 < (K : ℝ) * validationNoiseStd Mbar M := mul_pos (Nat.cast_pos.mpr hK) hσ
  rw [validationNMAE_def]
  simp only [hne, ↓reduceDIte, div_eq_zero_iff, or_iff_left hden_pos.ne']
  constructor
  · intro hsup
    ext i
    have hi : |Mhat i - M i| ≤ 0 :=
      (Finset.le_sup' (fun j : Fin K ↦ |Mhat j - M j|) (Finset.mem_univ i)).trans_eq hsup
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hi)
  · intro h
    subst h
    apply le_antisymm
    · exact Finset.sup'_le hne _ fun i _ ↦ by simp
    · have h0 := Finset.le_sup' (fun i : Fin K ↦ |Mhat i - Mhat i|) (Finset.mem_univ ⟨0, hK⟩)
      simp at h0 ⊢

end ValidationMetrics

/-! ### 2. Case Study I: M/M/1 Queue and Neyman Budget Allocation -/

section MM1AndNeyman

/-- Expected steady-state waiting time $y(x) = (1 - x)^{-1}$ of an M/M/1 queue with unit service
rate as a function of arrival rate $x < 1$. -/
noncomputable def mm1Response (x : ℝ) : ℝ := 1 / (1 - x)
lemma mm1Response_def (x : ℝ) : mm1Response x = 1 / (1 - x) := rfl

/-- Exact identification of `mm1Response x` with `ProbabilityTheory.mm1SojournTime x 1 1` at unit
service rate and unit joining cutoff. -/
theorem mm1Response_eq_mm1SojournTime (x : ℝ) :
    mm1Response x = mm1SojournTime x 1 1 := by
  rw [mm1Response_def, mm1SojournTime_def, mul_one, one_div]

/-- Strict positivity of `mm1Response x` for $x < 1$. -/
theorem mm1Response_pos {x : ℝ} (hx : x < 1) : 0 < mm1Response x := by
  rw [mm1Response_def]; exact one_div_pos.mpr (sub_pos.mpr hx)

/-- Strict monotonicity of `mm1Response` on $(-\infty, 1)$. -/
theorem mm1Response_strictMonoOn : StrictMonoOn mm1Response (Set.Iio 1) := by
  intro x₁ _ x₂ hx₂ hlt
  rw [mm1Response_def, mm1Response_def]
  exact one_div_lt_one_div_of_lt (sub_pos.mpr hx₂) (sub_lt_sub_left hlt 1)

/-- Asymptotic intrinsic simulation variance $V(x) = \frac{2x(1 + x)}{T(1 - x)^4}$ of the M/M/1
waiting-time estimator over run-length $T$. -/
noncomputable def mm1IntrinsicVar (T x : ℝ) : ℝ :=
  2 * x * (1 + x) / (T * (1 - x) ^ 4)
lemma mm1IntrinsicVar_def (T x : ℝ) :
    mm1IntrinsicVar T x = 2 * x * (1 + x) / (T * (1 - x) ^ 4) := rfl

/-- Strict positivity of `mm1IntrinsicVar T x` for $T > 0$ and $x \in (0, 1)$. -/
theorem mm1IntrinsicVar_pos {T x : ℝ} (hT : 0 < T) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < mm1IntrinsicVar T x := by
  rw [mm1IntrinsicVar_def]
  exact div_pos (by nlinarith) (mul_pos hT (pow_pos (sub_pos.mpr hx1) 4))

/-- Strict monotonicity of `mm1IntrinsicVar T` on $[0, 1)$ for $T > 0$. -/
theorem mm1IntrinsicVar_strictMonoOn {T : ℝ} (hT : 0 < T) :
    StrictMonoOn (mm1IntrinsicVar T) (Set.Ico 0 1) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  rw [mm1IntrinsicVar_def, mm1IntrinsicVar_def]
  have hx₁0 : 0 ≤ x₁ := hx₁.1
  have hsub₂ : 0 < 1 - x₂ := sub_pos.mpr hx₂.2
  have hnum_nn : 0 ≤ 2 * x₁ * (1 + x₁) := by nlinarith
  have hnum_lt : 2 * x₁ * (1 + x₁) < 2 * x₂ * (1 + x₂) := by nlinarith
  have hpow_lt : (1 - x₂) ^ 4 < (1 - x₁) ^ 4 :=
    pow_lt_pow_left₀ (sub_lt_sub_left hlt 1) hsub₂.le (by decide)
  have hden₂ : 0 < T * (1 - x₂) ^ 4 := mul_pos hT (pow_pos hsub₂ 4)
  exact (div_le_div_of_nonneg_left hnum_nn hden₂
    (mul_le_mul_of_nonneg_left hpow_lt.le hT.le)).trans_lt (div_lt_div_of_pos_right hnum_lt hden₂)

/-- Constant total simulation effort $k \cdot T = 60000$ across the three M/M/1 sampling scenarios
(Scenario 1: $10 \times 6000$, Scenario 2: $30 \times 2000$, Scenario 3: $50 \times 1200$;
`\label{MM1_One_rep}`). -/
theorem mm1_scenario_budgets :
    (10 : ℕ) * 6000 = 60000 ∧ 30 * 2000 = 60000 ∧ 50 * 1200 = 60000 := by norm_num

/-- Standard-deviation-proportional (Neyman) replication allocation
$n_i = \frac{C \sqrt{V_i}}{\sum_{j=1}^k \sqrt{V_j}}$ assigning total replication budget $C$ across
$k$ design sites with variances $V_i$ (`\label{MM1_Budget}`, line 435). -/
noncomputable def neymanAlloc {k : ℕ} (V : Fin k → ℝ) (C : ℝ) (i : Fin k) : ℝ :=
  C * Real.sqrt (V i) / ∑ j : Fin k, Real.sqrt (V j)
lemma neymanAlloc_def {k : ℕ} (V : Fin k → ℝ) (C : ℝ) (i : Fin k) :
    neymanAlloc V C i = C * Real.sqrt (V i) / ∑ j : Fin k, Real.sqrt (V j) := rfl

private lemma sum_sqrt_pos_of_pos {k : ℕ} {V : Fin k → ℝ} (hV : ∀ j, 0 < V j) (i : Fin k) :
    0 < ∑ j : Fin k, Real.sqrt (V j) :=
  lt_of_lt_of_le (Real.sqrt_pos.mpr (hV i))
    (Finset.single_le_sum (fun j _ ↦ Real.sqrt_nonneg (V j)) (Finset.mem_univ i))

/-- Strict positivity of `neymanAlloc V C i` when all site variances $V_j > 0$ and budget $C >
0$. -/
theorem neymanAlloc_pos {k : ℕ} {V : Fin k → ℝ} (hV : ∀ j, 0 < V j) {C : ℝ} (hC : 0 < C)
    (i : Fin k) : 0 < neymanAlloc V C i := by
  rw [neymanAlloc_def]
  exact div_pos (mul_pos hC (Real.sqrt_pos.mpr (hV i))) (sum_sqrt_pos_of_pos hV i)

/-- Exact budget conservation $\sum_{i=1}^k n_i = C$ of `neymanAlloc` for $k > 0$ and positive
site variances. -/
theorem sum_neymanAlloc_eq {k : ℕ} (hk : 0 < k) {V : Fin k → ℝ} (hV : ∀ i, 0 < V i) (C : ℝ) :
    ∑ i : Fin k, neymanAlloc V C i = C := by
  have hS : 0 < ∑ j : Fin k, Real.sqrt (V j) := sum_sqrt_pos_of_pos hV ⟨0, hk⟩
  simp_rw [neymanAlloc_def, ← Finset.sum_div, ← Finset.mul_sum]
  exact mul_div_cancel_right₀ C hS.ne'

/-- Closed-form total estimator variance under `neymanAlloc`:
$\sum_{i=1}^k \frac{V_i}{n_i^*} = \frac{(\sum_{i=1}^k \sqrt{V_i})^2}{C}$. -/
theorem sum_div_neymanAlloc_eq {k : ℕ} {V : Fin k → ℝ} (hV : ∀ i, 0 < V i) {C : ℝ} (hC : 0 < C) :
    ∑ i : Fin k, V i / neymanAlloc V C i = (∑ i : Fin k, Real.sqrt (V i)) ^ 2 / C := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hS : 0 < ∑ j : Fin k, Real.sqrt (V j) := sum_sqrt_pos_of_pos hV ⟨0, hk⟩
    have hterm : ∀ i : Fin k,
        V i / neymanAlloc V C i = (∑ j : Fin k, Real.sqrt (V j)) * Real.sqrt (V i) / C :=
      fun i ↦ by
        let r := Real.sqrt (V i)
        have hr : 0 < r := Real.sqrt_pos.mpr (hV i)
        have hVi : V i = r * r := (Real.mul_self_sqrt (hV i).le).symm
        change V i / (C * r / ∑ j : Fin k, Real.sqrt (V j)) =
          (∑ j : Fin k, Real.sqrt (V j)) * r / C
        rw [hVi]
        field_simp [hr.ne', hS.ne', hC.ne']
    simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum, ← sq]

private lemma sum_div_sub_neymanAlloc_eq {k : ℕ} (hk : 0 < k) {V n : Fin k → ℝ}
    (hV : ∀ i, 0 < V i) (hn : ∀ i, 0 < n i) {C : ℝ} (hsum : ∑ i, n i = C) :
    (∑ i, V i / n i) - (∑ i, V i / neymanAlloc V C i) =
      ((∑ j, Real.sqrt (V j)) / C) ^ 2 * ∑ i, (n i - neymanAlloc V C i) ^ 2 / n i := by
  let i₀ : Fin k := ⟨0, hk⟩
  have hC : 0 < C := by
    rw [← hsum]
    exact lt_of_lt_of_le (hn i₀) (Finset.single_le_sum (fun j _ ↦ (hn j).le) (Finset.mem_univ i₀))
  let S := ∑ j : Fin k, Real.sqrt (V j)
  have hS : 0 < S := sum_sqrt_pos_of_pos hV i₀
  have hsum_star : ∑ i, neymanAlloc V C i = C := sum_neymanAlloc_eq hk hV C
  have hV_eq : ∀ i, V i = (S / C) ^ 2 * (neymanAlloc V C i) ^ 2 := fun i ↦ by
    have hna : neymanAlloc V C i = C * Real.sqrt (V i) / S := rfl
    have hsq : Real.sqrt (V i) ^ 2 = V i := Real.sq_sqrt (hV i).le
    rw [hna]
    field_simp [hS.ne', hC.ne']
    linarith [hsq]
  have hpt : ∀ i, (S / C) ^ 2 * ((n i - neymanAlloc V C i) ^ 2 / n i) =
      V i / n i + (S / C) ^ 2 * n i - 2 * (S / C) ^ 2 * neymanAlloc V C i := fun i ↦ by
    have hni : n i ≠ 0 := (hn i).ne'
    rw [hV_eq i]
    field_simp [hni]
    ring
  change (∑ i, V i / n i) - (∑ i, V i / neymanAlloc V C i) =
     (S / C) ^ 2 * ∑ i, (n i - neymanAlloc V C i) ^ 2 / n i
  rw [Finset.mul_sum]
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hsum, hsum_star, sum_div_neymanAlloc_eq hV hC]
  change (∑ i, V i / n i) - S ^ 2 / C =
    (∑ i, V i / n i) + (S / C) ^ 2 * C - 2 * (S / C) ^ 2 * C
  field_simp [hC.ne']
  ring

/-- **Cauchy–Schwarz optimality of Neyman replication allocation**: among all positive allocations
$n_i > 0$ satisfying $\sum_{i=1}^k n_i = C$, `neymanAlloc V C` minimizes the total site-mean
estimator variance $\sum_{i=1}^k V_i / n_i$. -/
theorem sum_div_neymanAlloc_le {k : ℕ} {V n : Fin k → ℝ} (hV : ∀ i, 0 < V i)
    (hn : ∀ i, 0 < n i) {C : ℝ} (hsum : ∑ i, n i = C) :
    ∑ i, V i / neymanAlloc V C i ≤ ∑ i, V i / n i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [← sub_nonneg, sum_div_sub_neymanAlloc_eq hk hV hn hsum]
    exact mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hn i).le)

/-- **Unique optimality of Neyman replication allocation**: for positive variances $V_i > 0$ and
positive allocations $n_i > 0$ with $\sum_{i=1}^k n_i = C$, equality
$\sum_{i=1}^k V_i / n_i = \sum_{i=1}^k V_i / n_i^*$ holds if and only if `n = neymanAlloc V C`. -/
theorem sum_div_eq_neymanAlloc_iff {k : ℕ} {V n : Fin k → ℝ} (hV : ∀ i, 0 < V i)
    (hn : ∀ i, 0 < n i) {C : ℝ} (hsum : ∑ i, n i = C) :
    ∑ i, V i / n i = ∑ i, V i / neymanAlloc V C i ↔ n = neymanAlloc V C := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Subsingleton.elim n (neymanAlloc V C)]
  · let i₀ : Fin k := ⟨0, hk⟩
    have hC : 0 < C := by
      rw [← hsum]
      exact lt_of_lt_of_le (hn i₀)
        (Finset.single_le_sum (fun j _ ↦ (hn j).le) (Finset.mem_univ i₀))
    have hscale_pos : 0 < ((∑ j, Real.sqrt (V j)) / C) ^ 2 :=
      sq_pos_of_pos (div_pos (sum_sqrt_pos_of_pos hV i₀) hC)
    rw [← sub_eq_zero, sum_div_sub_neymanAlloc_eq hk hV hn hsum,
      mul_eq_zero, or_iff_right hscale_pos.ne',
      Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ div_nonneg (sq_nonneg _) (hn i).le)]
    constructor
    · intro h
      ext i
      have hi := h i (Finset.mem_univ i)
      rw [div_eq_zero_iff, or_iff_left (hn i).ne', sq_eq_zero_iff, sub_eq_zero] at hi
      exact hi
    · rintro rfl i _
      simp

end MM1AndNeyman

/-! ### 3. Case Study II: Two-Dimensional Eggbox Surface -/

section EggboxBenchmark

/-- Deterministic mean response $f(x_1, x_2) = \sin(9 x_1^2) + \sin(9 x_2^2)$ of the 2D eggbox
benchmark. -/
noncomputable def eggboxMean (x : Fin 2 → ℝ) : ℝ :=
  Real.sin (9 * x 0 ^ 2) + Real.sin (9 * x 1 ^ 2)
lemma eggboxMean_def (x : Fin 2 → ℝ) :
    eggboxMean x = Real.sin (9 * x 0 ^ 2) + Real.sin (9 * x 1 ^ 2) := rfl

/-- Continuity of `eggboxMean` on `Fin 2 → ℝ`. -/
@[fun_prop]
theorem continuous_eggboxMean : Continuous eggboxMean :=
  ((Real.continuous_sin.comp (continuous_const.mul ((continuous_apply 0).pow 2))).add
    (Real.continuous_sin.comp (continuous_const.mul ((continuous_apply 1).pow 2))))

/-- Uniform amplitude bound $|f(x_1, x_2)| \le 2$ for `eggboxMean`. -/
theorem abs_eggboxMean_le_two (x : Fin 2 → ℝ) : |eggboxMean x| ≤ 2 := by
  rw [eggboxMean_def]
  linarith [abs_add_le (Real.sin (9 * x 0 ^ 2)) (Real.sin (9 * x 1 ^ 2)),
    Real.abs_sin_le_one (9 * x 0 ^ 2), Real.abs_sin_le_one (9 * x 1 ^ 2)]

/-- Heteroscedastic intrinsic noise variance
$V(x_1, x_2) = 2 + \cos(\pi + (x_1 + x_2) / 2)$ of the 2D eggbox simulator. -/
noncomputable def eggboxNoiseVar (x : Fin 2 → ℝ) : ℝ :=
  2 + Real.cos (Real.pi + (x 0 + x 1) / 2)
lemma eggboxNoiseVar_def (x : Fin 2 → ℝ) :
    eggboxNoiseVar x = 2 + Real.cos (Real.pi + (x 0 + x 1) / 2) := rfl

/-- Continuity of `eggboxNoiseVar` on `Fin 2 → ℝ`. -/
@[fun_prop]
theorem continuous_eggboxNoiseVar : Continuous eggboxNoiseVar :=
  continuous_const.add (Real.continuous_cos.comp
    (continuous_const.add (((continuous_apply 0).add (continuous_apply 1)).div_const 2)))

/-- Trigonometric simplification $2 + \cos(\pi + (x_1 + x_2)/2) = 2 - \cos((x_1 + x_2)/2)$. -/
theorem eggboxNoiseVar_eq_two_sub_cos (x : Fin 2 → ℝ) :
    eggboxNoiseVar x = 2 - Real.cos ((x 0 + x 1) / 2) := by
  rw [eggboxNoiseVar_def, add_comm Real.pi, Real.cos_add_pi]; ring

/-- Range enclosure `eggboxNoiseVar x ∈ [1, 3]` for all `x : Fin 2 → ℝ`. -/
theorem eggboxNoiseVar_mem_Icc (x : Fin 2 → ℝ) :
    eggboxNoiseVar x ∈ Set.Icc 1 3 := by
  rw [eggboxNoiseVar_def]
  exact ⟨by linarith [Real.neg_one_le_cos (Real.pi + (x 0 + x 1) / 2)],
    by linarith [Real.cos_le_one (Real.pi + (x 0 + x 1) / 2)]⟩

/-- Strict positivity `0 < eggboxNoiseVar x` everywhere on `Fin 2 → ℝ`. -/
theorem eggboxNoiseVar_pos (x : Fin 2 → ℝ) : 0 < eggboxNoiseVar x :=
  lt_of_lt_of_le zero_lt_one (eggboxNoiseVar_mem_Icc x).1

/-- Total-degree basis cardinalities in dimension $M = 2$ for Scenarios 1–3 ($p = 5, 8, 10$ giving
$21, 45, 66$) and strict hyperbolic truncation inclusion $\mathcal{A}^{2, 5, 4/5} \subset
\mathcal{A}^{2, 5}$ (`\label{P2_problem_section}`, line 485). -/
theorem eggbox_truncation_card_witness :
    (totalDegreeIndexSet 2 5).card = 21 ∧
      (totalDegreeIndexSet 2 8).card = 45 ∧
      (totalDegreeIndexSet 2 10).card = 66 ∧
      hyperbolicIndexSet 2 5 (4 / 5) ⊂ totalDegreeIndexSet 2 5 := by
  refine ⟨card_totalDegreeIndexSet_two_five, ?_, ?_, ?_⟩
  · rw [card_totalDegreeIndexSet]; decide
  · rw [card_totalDegreeIndexSet]; decide
  · rw [Finset.ssubset_iff_of_subset
      (hyperbolicIndexSet_subset_totalDegreeIndexSet (by norm_num) (by norm_num))]
    exact ⟨![3, 2], mem_totalDegreeIndexSet_two_five_three_two,
      notMem_hyperbolicIndexSet_two_five_four_fifths⟩

private lemma pow5_rpow_four_fifths (n : ℕ) :
    ((n : ℝ) ^ (4 / 5 : ℝ)) ^ (5 : ℕ) = (n ^ 4 : ℕ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
    show (4 / 5 : ℝ) * (5 : ℕ) = (4 : ℕ) by norm_num, Real.rpow_natCast, Nat.cast_pow]

private lemma mem_hyperbolicIndexSet_two_four_fifths_iff {p : ℕ} {α : Fin 2 → ℕ} :
    α ∈ hyperbolicIndexSet 2 p (4 / 5) ↔
      α 0 ≤ p ∧ α 1 ≤ p ∧
        ((α 0 : ℝ) ^ (4 / 5 : ℝ) + (α 1 : ℝ) ^ (4 / 5 : ℝ) ≤ (p : ℝ) ^ (4 / 5 : ℝ)) := by
  have hq : (0 : ℝ) < 4 / 5 := by norm_num
  have hterm : ∀ n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (4 / 5 : ℝ)) =
      (n : ℝ) ^ (4 / 5 : ℝ) := fun n ↦ by
    split_ifs with h0
    · simp [h0, Real.zero_rpow hq.ne']
    · rfl
  have hsum_eq : (if α 0 = 0 then (0 : ℝ) else (α 0 : ℝ) ^ (4 / 5 : ℝ)) +
      (if α 1 = 0 then (0 : ℝ) else (α 1 : ℝ) ^ (4 / 5 : ℝ)) =
      (α 0 : ℝ) ^ (4 / 5 : ℝ) + (α 1 : ℝ) ^ (4 / 5 : ℝ) := by rw [hterm, hterm]
  rw [hyperbolicIndexSet_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun ⟨hr, hle⟩ ↦ ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp (hr 0)),
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (hr 1)), ?_⟩, fun ⟨h0, h1, hle⟩ ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · rw [qQuasiNorm_def, Fin.sum_univ_two, hsum_eq] at hle
    have hnn : 0 ≤ (α 0 : ℝ) ^ (4 / 5 : ℝ) + (α 1 : ℝ) ^ (4 / 5 : ℝ) := by positivity
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hle hq.le
    rwa [← Real.rpow_mul hnn, one_div_mul_cancel hq.ne', Real.rpow_one] at hp
  · fin_cases i
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le h0)
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le h1)
  · rw [qQuasiNorm_def, Fin.sum_univ_two, hsum_eq]
    have hnn : 0 ≤ (α 0 : ℝ) ^ (4 / 5 : ℝ) + (α 1 : ℝ) ^ (4 / 5 : ℝ) := by positivity
    have hp := Real.rpow_le_rpow hnn hle (by norm_num : (0 : ℝ) ≤ 1 / (4 / 5))
    rwa [← Real.rpow_mul (Nat.cast_nonneg p), mul_one_div_cancel hq.ne', Real.rpow_one] at hp

private def EggboxFiveRel (a b : ℕ) : Prop :=
  (a = 0 ∧ b ≤ 5) ∨ (a = 1 ∧ b ≤ 3) ∨ (a = 2 ∧ b ≤ 2) ∨ (a = 3 ∧ b ≤ 1) ∨ (a ≤ 5 ∧ b = 0)

private instance instDecidableEggboxFiveRel (a b : ℕ) : Decidable (EggboxFiveRel a b) := by
  unfold EggboxFiveRel; infer_instance

private lemma rpow_four_fifths_iff_eggboxFiveRel {a b : ℕ} (ha : a ≤ 5) (hb : b ≤ 5) :
    ((a : ℝ) ^ (4 / 5 : ℝ) + (b : ℝ) ^ (4 / 5 : ℝ) ≤ (5 : ℝ) ^ (4 / 5 : ℝ)) ↔
      EggboxFiveRel a b := by
  have lb (n : ℕ) (r : ℝ) (hr : 0 ≤ r) (h : r ^ (5 : ℕ) < (n ^ 4 : ℕ)) :
      r < (n : ℝ) ^ (4 / 5 : ℝ) :=
    (pow_lt_pow_iff_left₀ hr (by positivity) (by norm_num : (5 : ℕ) ≠ 0)).mp
      (by rwa [pow5_rpow_four_fifths n])
  have ub (n : ℕ) (r : ℝ) (hr : 0 ≤ r) (h : ((n ^ 4 : ℕ) : ℝ) < r ^ (5 : ℕ)) :
      (n : ℝ) ^ (4 / 5 : ℝ) < r :=
    (pow_lt_pow_iff_left₀ (by positivity) hr (by norm_num : (5 : ℕ) ≠ 0)).mp
      (by rwa [pow5_rpow_four_fifths n])
  have h0 : ((0 : ℕ) : ℝ) ^ (4 / 5 : ℝ) = 0 := by norm_num
  have h1 : ((1 : ℕ) : ℝ) ^ (4 / 5 : ℝ) = 1 := by norm_num
  have h2l := lb 2 (174 / 100) (by norm_num) (by norm_num)
  have h2u := ub 2 (175 / 100) (by norm_num) (by norm_num)
  have h3l := lb 3 (240 / 100) (by norm_num) (by norm_num)
  have h3u := ub 3 (241 / 100) (by norm_num) (by norm_num)
  have h4l := lb 4 (303 / 100) (by norm_num) (by norm_num)
  have h4u := ub 4 (304 / 100) (by norm_num) (by norm_num)
  have h5l := lb 5 (362 / 100) (by norm_num) (by norm_num)
  have h5u := ub 5 (363 / 100) (by norm_num) (by norm_num)
  norm_num at h2l h2u h3l h3u h4l h4u h5l h5u
  interval_cases a <;> interval_cases b
  all_goals
    constructor
    · intro hineq
      first
      | decide
      | (exfalso; norm_num at h0 h1 hineq; done)
      | (exfalso; norm_num at h0 h1 hineq; linarith)
    · intro hrel
      first
      | (exfalso; revert hrel; decide)
      | (norm_num at h0 h1 ⊢; done)
      | (norm_num at h0 h1 ⊢; linarith)

/-- **Exact Scenario 1 hyperbolic PCE basis count for Case Study II**
(`\label{P2_problem_section}`, line 495): at $M = 2$, $p = 5$, and $q = 4 / 5$,
$\mathrm{card}(\mathcal{A}^{2, 5, 4/5}) = 17$. -/
theorem card_hyperbolicIndexSet_two_five_four_fifths :
    (hyperbolicIndexSet 2 5 (4 / 5)).card = 17 := by
  have heq : hyperbolicIndexSet 2 5 (4 / 5) =
      (Fintype.piFinset fun _ : Fin 2 ↦ Finset.range 6).filter
        (fun β ↦ EggboxFiveRel (β 0) (β 1)) := by
    ext α
    rw [mem_hyperbolicIndexSet_two_four_fifths_iff, Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨ha, hb, hineq⟩
      refine ⟨fun i ↦ ?_, (rpow_four_fifths_iff_eggboxFiveRel ha hb).mp hineq⟩
      fin_cases i
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le ha)
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hb)
    · rintro ⟨hr, hpred⟩
      have ha : α 0 ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hr 0))
      have hb : α 1 ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hr 1))
      exact ⟨ha, hb, (rpow_four_fifths_iff_eggboxFiveRel ha hb).mpr hpred⟩
  rw [heq]; decide

end EggboxBenchmark

end Papers.arxiv_2402_10936
