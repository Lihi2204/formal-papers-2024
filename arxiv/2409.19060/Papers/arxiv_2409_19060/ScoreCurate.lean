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

public import Papers.arxiv_2409_19060.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Papers.arxiv_2409_19060

open MeasureTheory ProbabilityTheory InformationTheory
open scoped Matrix

public section

/-!
# Adaptive Privacy Budgeting for Score-Based CURATE

Formalizes Section 3.2 (`\label{sec3.2}`, Lemma 2 `\label{sc_curate_lemma2}`) and Appendix C of
Bhattacharjee and Tandon (2024), *CURATE: Scaling-up Differentially Private Causal Graph Discovery*
(`arXiv:2409.19060v1`), including additive, exponential, and multiplicative privacy budget
schedules, closed-form iteration counts across high-privacy (`0 < ε₀ < 1`) and low-privacy
(`1 < ε₀`) regimes, and high-privacy iteration count dominance of the multiplicative schedule.
(Algorithm 2 `Adaptive Priv-Minimize` and its Analytic Gaussian step/cumulative DP guarantees are
formalized in `Papers.arxiv_2409_19060.AdaptiveGaussianStep`.)
-/

section AdaptiveSchedules

/-- **Additive Increment privacy budget schedule (Section 3.2, main.tex:340)**:
allocates `ε_i = ε₀ (1 + i / I)` at iteration `i` out of `I` total iterations. -/
noncomputable def additiveBudget (ε₀ : ℝ) (I i : ℕ) : ℝ :=
  ε₀ * (1 + (i : ℝ) / (I : ℝ))

lemma additiveBudget_def (ε₀ : ℝ) (I i : ℕ) :
    additiveBudget ε₀ I i = ε₀ * (1 + (i : ℝ) / (I : ℝ)) := by rfl

@[simp]
lemma additiveBudget_zero (ε₀ : ℝ) (I : ℕ) : additiveBudget ε₀ I 0 = ε₀ := by
  rw [additiveBudget_def]
  simp

/-- For `0 < ε₀` and `0 < I`, the additive privacy budget schedule is strictly increasing in `i`. -/
theorem additiveBudget_strictMono {ε₀ : ℝ} {I : ℕ} (hε : 0 < ε₀) (hI : 0 < I) :
    StrictMono (additiveBudget ε₀ I) := by
  intro i j hij
  rw [additiveBudget_def, additiveBudget_def]
  have hI_pos : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr hI
  have hij_real : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  have hdiv : (i : ℝ) / (I : ℝ) < (j : ℝ) / (I : ℝ) := div_lt_div_of_pos_right hij_real hI_pos
  exact mul_lt_mul_of_pos_left (by linarith) hε

/-- **Exponential Increment privacy budget schedule (Section 3.2, main.tex:341)**:
allocates `ε_i = ε₀ exp(i / I)` at iteration `i` out of `I` total iterations. -/
noncomputable def exponentialBudget (ε₀ : ℝ) (I i : ℕ) : ℝ :=
  ε₀ * Real.exp ((i : ℝ) / (I : ℝ))

lemma exponentialBudget_def (ε₀ : ℝ) (I i : ℕ) :
    exponentialBudget ε₀ I i = ε₀ * Real.exp ((i : ℝ) / (I : ℝ)) := by rfl

@[simp]
lemma exponentialBudget_zero (ε₀ : ℝ) (I : ℕ) : exponentialBudget ε₀ I 0 = ε₀ := by
  rw [exponentialBudget_def]
  simp

/-- For `0 < ε₀` and `0 < I`, the exponential privacy budget schedule is strictly increasing
in `i`. -/
theorem exponentialBudget_strictMono {ε₀ : ℝ} {I : ℕ} (hε : 0 < ε₀) (hI : 0 < I) :
    StrictMono (exponentialBudget ε₀ I) := by
  intro i j hij
  rw [exponentialBudget_def, exponentialBudget_def]
  have hI_pos : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr hI
  have hij_real : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  have hdiv : (i : ℝ) / (I : ℝ) < (j : ℝ) / (I : ℝ) := div_lt_div_of_pos_right hij_real hI_pos
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hdiv) hε

/-- **Multiplicative Increment privacy budget schedule (Section 3.2, main.tex:341)**:
allocates `ε_i = ε₀ ^ (1 + i / I)` at iteration `i` out of `I` total iterations. -/
noncomputable def multiplicativeBudget (ε₀ : ℝ) (I i : ℕ) : ℝ :=
  ε₀ ^ (1 + (i : ℝ) / (I : ℝ))

lemma multiplicativeBudget_def (ε₀ : ℝ) (I i : ℕ) :
    multiplicativeBudget ε₀ I i = ε₀ ^ (1 + (i : ℝ) / (I : ℝ)) := by rfl

@[simp]
lemma multiplicativeBudget_zero (ε₀ : ℝ) (I : ℕ) :
    multiplicativeBudget ε₀ I 0 = ε₀ := by
  rw [multiplicativeBudget_def]
  simp [Real.rpow_one]

/-- In the low-privacy regime (`1 < ε₀`), the multiplicative privacy budget schedule is strictly
increasing in `i`. -/
theorem multiplicativeBudget_strictMono_of_one_lt {ε₀ : ℝ} {I : ℕ} (hε : 1 < ε₀) (hI : 0 < I) :
    StrictMono (multiplicativeBudget ε₀ I) := by
  intro i j hij
  rw [multiplicativeBudget_def, multiplicativeBudget_def]
  have hI_pos : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr hI
  have hij_real : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  have hdiv : (i : ℝ) / (I : ℝ) < (j : ℝ) / (I : ℝ) := div_lt_div_of_pos_right hij_real hI_pos
  exact Real.rpow_lt_rpow_of_exponent_lt hε (by linarith)

/-- In the high-privacy regime (`0 < ε₀ < 1`), the multiplicative privacy budget schedule is
strictly decreasing in `i`. -/
theorem multiplicativeBudget_strictAnti_of_lt_one {ε₀ : ℝ} {I : ℕ}
    (hε0 : 0 < ε₀) (hε1 : ε₀ < 1) (hI : 0 < I) :
    StrictAnti (multiplicativeBudget ε₀ I) := by
  intro i j hij
  rw [multiplicativeBudget_def, multiplicativeBudget_def]
  have hI_pos : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr hI
  have hij_real : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  have hdiv : (i : ℝ) / (I : ℝ) < (j : ℝ) / (I : ℝ) := div_lt_div_of_pos_right hij_real hI_pos
  exact Real.rpow_lt_rpow_of_exponent_gt hε0 hε1 (by linarith)

end AdaptiveSchedules

section Lemma2

/-- Closed-form iteration count `I_add = (ε_Total + ε₀ / 2) / (ε₀ + ε₀ / 2)` for the additive
increment schedule (Lemma 2, main.tex:344). -/
noncomputable def additiveMaxIter (εTot ε₀ : ℝ) : ℝ :=
  (εTot + ε₀ / 2) / (ε₀ + ε₀ / 2)

lemma additiveMaxIter_def (εTot ε₀ : ℝ) :
    additiveMaxIter εTot ε₀ = (εTot + ε₀ / 2) / (ε₀ + ε₀ / 2) := by rfl

/-- Closed-form iteration count `I_exp = ε_Total / (ε₀ exp(1))` for the exponential increment
schedule (Lemma 2, main.tex:344). -/
noncomputable def exponentialMaxIter (εTot ε₀ : ℝ) : ℝ :=
  εTot / (ε₀ * Real.exp 1)

lemma exponentialMaxIter_def (εTot ε₀ : ℝ) :
    exponentialMaxIter εTot ε₀ = εTot / (ε₀ * Real.exp 1) := by rfl

/-- Closed-form iteration count `I_mul = log(ε₀) / log(1 - ε₀ (1 - ε₀) / ε_Total)` in the
high-privacy regime `ε₀ < 1` for the multiplicative increment schedule (Lemma 2, main.tex:344). -/
noncomputable def multiplicativeMaxIterLow (εTot ε₀ : ℝ) : ℝ :=
  Real.log ε₀ / Real.log (1 - ε₀ * (1 - ε₀) / εTot)

lemma multiplicativeMaxIterLow_def (εTot ε₀ : ℝ) :
    multiplicativeMaxIterLow εTot ε₀ = Real.log ε₀ / Real.log (1 - ε₀ * (1 - ε₀) / εTot) := by rfl

/-- Closed-form iteration count `I_mul = log(ε₀) / log(1 + ε₀ (ε₀ - 1) / ε_Total)` in the
low-privacy regime `ε₀ > 1` for the multiplicative increment schedule (Lemma 2, main.tex:344). -/
noncomputable def multiplicativeMaxIterHigh (εTot ε₀ : ℝ) : ℝ :=
  Real.log ε₀ / Real.log (1 + ε₀ * (ε₀ - 1) / εTot)

lemma multiplicativeMaxIterHigh_def (εTot ε₀ : ℝ) :
    multiplicativeMaxIterHigh εTot ε₀ = Real.log ε₀ / Real.log (1 + ε₀ * (ε₀ - 1) / εTot) := by rfl

private lemma sum_range_nat_cast_mul_two {I : ℕ} (hI : 0 < I) :
    (∑ i ∈ Finset.range I, (i : ℝ)) * 2 = (I : ℝ) * ((I : ℝ) - 1) := by
  have hnat : (∑ i ∈ Finset.range I, i) * 2 = I * (I - 1) := Finset.sum_range_id_mul_two I
  have hcast : (((∑ i ∈ Finset.range I, i) * 2 : ℕ) : ℝ) = ((I * (I - 1) : ℕ) : ℝ) :=
    congrArg Nat.cast hnat
  have h1 : 1 ≤ I := hI
  simpa [Nat.cast_sub h1] using hcast

/-- **Lemma 2, Part 1a (Appendix C, main.tex:555)**:
exact arithmetic-series identity for the cumulative additive budget across `I > 0` iterations. -/
theorem sc_curate_lemma2_additive_sum_form (ε₀ : ℝ) {I : ℕ} (hI : 0 < I) :
    ∑ i ∈ Finset.range I, additiveBudget ε₀ I i =
      ((I : ℝ) / 2) * (2 * ε₀ + ((I : ℝ) - 1) * (ε₀ / (I : ℝ))) := by
  have hI_ne : (I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hI)
  have hsum :
      ∑ i ∈ Finset.range I, additiveBudget ε₀ I i =
        (I : ℝ) * ε₀ + (ε₀ / (I : ℝ)) * ∑ i ∈ Finset.range I, (i : ℝ) := by
    simp only [additiveBudget_def]
    calc
      ∑ i ∈ Finset.range I, ε₀ * (1 + (i : ℝ) / (I : ℝ))
        = ∑ i ∈ Finset.range I, (ε₀ + (ε₀ / (I : ℝ)) * (i : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = (∑ _i ∈ Finset.range I, ε₀) +
            ∑ i ∈ Finset.range I, (ε₀ / (I : ℝ)) * (i : ℝ) := Finset.sum_add_distrib
      _ = (I : ℝ) * ε₀ + (ε₀ / (I : ℝ)) * ∑ i ∈ Finset.range I, (i : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
  rw [hsum]
  have hid := sum_range_nat_cast_mul_two hI
  calc
    (I : ℝ) * ε₀ + (ε₀ / (I : ℝ)) * ∑ i ∈ Finset.range I, (i : ℝ)
      = (I : ℝ) * ε₀ + (ε₀ / (2 * (I : ℝ))) * ((∑ i ∈ Finset.range I, (i : ℝ)) * 2) := by
        ring
    _ = (I : ℝ) * ε₀ + (ε₀ / (2 * (I : ℝ))) * ((I : ℝ) * ((I : ℝ) - 1)) := by
        rw [hid]
    _ = ((I : ℝ) / 2) * (2 * ε₀ + ((I : ℝ) - 1) * (ε₀ / (I : ℝ))) := by
        field_simp

/-- Simplified closed form `∑_{i=0}^{I-1} ε_i = I (ε₀ + ε₀ / 2) - ε₀ / 2` for the additive
increment schedule (`0 < I`). -/
theorem sc_curate_lemma2_additive_sum (ε₀ : ℝ) {I : ℕ} (hI : 0 < I) :
    ∑ i ∈ Finset.range I, additiveBudget ε₀ I i = (I : ℝ) * (ε₀ + ε₀ / 2) - ε₀ / 2 := by
  rw [sc_curate_lemma2_additive_sum_form ε₀ hI]
  have hI_ne : (I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hI)
  field_simp
  ring

/-- **Lemma 2, Part 1b (main.tex:344 & Appendix C, main.tex:557)**:
for `0 < ε₀` and `0 < I`, the cumulative additive budget equals `ε_Total` if and only if
`I = I_add`. -/
theorem sc_curate_lemma2_additive {εTot ε₀ : ℝ} (hε : 0 < ε₀) {I : ℕ} (hI : 0 < I) :
    ∑ i ∈ Finset.range I, additiveBudget ε₀ I i = εTot ↔
      (I : ℝ) = additiveMaxIter εTot ε₀ := by
  rw [sc_curate_lemma2_additive_sum ε₀ hI, additiveMaxIter_def]
  have hden : 0 < ε₀ + ε₀ / 2 := by linarith
  constructor
  · intro h
    rw [eq_div_iff hden.ne']
    linarith
  · intro h
    have hmul : (I : ℝ) * (ε₀ + ε₀ / 2) = εTot + ε₀ / 2 := (eq_div_iff hden.ne').mp h
    linarith

/-- Cumulative additive budget feasibility `∑_{i=0}^{I-1} ε_i ≤ ε_Total ↔ I ≤ I_add`. -/
theorem sc_curate_lemma2_additive_le_iff {εTot ε₀ : ℝ} (hε : 0 < ε₀) {I : ℕ} (hI : 0 < I) :
    ∑ i ∈ Finset.range I, additiveBudget ε₀ I i ≤ εTot ↔
      (I : ℝ) ≤ additiveMaxIter εTot ε₀ := by
  rw [sc_curate_lemma2_additive_sum ε₀ hI, additiveMaxIter_def]
  have hden : 0 < ε₀ + ε₀ / 2 := by linarith
  constructor
  · intro h
    rw [le_div_iff₀ hden]
    linarith
  · intro h
    have hmul : (I : ℝ) * (ε₀ + ε₀ / 2) ≤ εTot + ε₀ / 2 := (le_div_iff₀ hden).mp h
    linarith

/-- **Lemma 2, Part 2a (Appendix C, main.tex:565)**:
each term `i < I` of the exponential increment schedule is bounded by `ε₀ exp(1)`. -/
theorem exponentialBudget_le_mul_exp_one {ε₀ : ℝ} (hε : 0 < ε₀) {I i : ℕ}
    (hI : 0 < I) (hi : i < I) :
    exponentialBudget ε₀ I i ≤ ε₀ * Real.exp 1 := by
  rw [exponentialBudget_def]
  have hI_pos : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr hI
  have hi_le : (i : ℝ) ≤ (I : ℝ) := Nat.cast_le.mpr (le_of_lt hi)
  have hdiv : (i : ℝ) / (I : ℝ) ≤ 1 := (div_le_one hI_pos).mpr hi_le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiv) hε.le

/-- **Lemma 2, Part 2b (Appendix C, main.tex:566–570)**:
the cumulative exponential budget across `I` iterations is bounded above by `I exp(1) ε₀`. -/
theorem sc_curate_lemma2_exponential_sum_le {ε₀ : ℝ} (hε : 0 < ε₀) {I : ℕ} (hI : 0 < I) :
    ∑ i ∈ Finset.range I, exponentialBudget ε₀ I i ≤ (I : ℝ) * Real.exp 1 * ε₀ := by
  calc
    ∑ i ∈ Finset.range I, exponentialBudget ε₀ I i
      ≤ ∑ _i ∈ Finset.range I, (ε₀ * Real.exp 1) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact exponentialBudget_le_mul_exp_one hε hI (Finset.mem_range.mp hi)
    _ = (I : ℝ) * (ε₀ * Real.exp 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (I : ℝ) * Real.exp 1 * ε₀ := by ring

/-- **Lemma 2, Part 2c (main.tex:344 & Appendix C, main.tex:571)**:
if `I ≤ I_exp = ε_Total / (ε₀ exp(1))`, then the cumulative exponential privacy budget stays
within `ε_Total`. -/
theorem sc_curate_lemma2_exponential {εTot ε₀ : ℝ} (hε : 0 < ε₀) {I : ℕ} (hI : 0 < I)
    (hIter : (I : ℝ) ≤ exponentialMaxIter εTot ε₀) :
    ∑ i ∈ Finset.range I, exponentialBudget ε₀ I i ≤ εTot := by
  rw [exponentialMaxIter_def] at hIter
  have hden : 0 < ε₀ * Real.exp 1 := mul_pos hε (Real.exp_pos 1)
  have hmul : (I : ℝ) * (ε₀ * Real.exp 1) ≤ εTot := (le_div_iff₀ hden).mp hIter
  calc
    ∑ i ∈ Finset.range I, exponentialBudget ε₀ I i
      ≤ (I : ℝ) * Real.exp 1 * ε₀ := sc_curate_lemma2_exponential_sum_le hε hI
    _ = (I : ℝ) * (ε₀ * Real.exp 1) := by ring
    _ ≤ εTot := hmul

private lemma multiplicativeBudget_eq_mul_rpow {ε₀ : ℝ} (hε : 0 < ε₀) (I i : ℕ) :
    multiplicativeBudget ε₀ I i = ε₀ * (ε₀ ^ ((1 : ℝ) / (I : ℝ))) ^ i := by
  rw [multiplicativeBudget_def, Real.rpow_add hε, Real.rpow_one]
  congr 1
  have hdiv : (i : ℝ) / (I : ℝ) = ((1 : ℝ) / (I : ℝ)) * (i : ℝ) := by ring
  rw [hdiv, Real.rpow_mul hε.le, Real.rpow_natCast]

private lemma rpow_inv_natCast_pow {ε₀ : ℝ} (hε : 0 < ε₀) {I : ℕ} (hI : 0 < I) :
    (ε₀ ^ ((1 : ℝ) / (I : ℝ))) ^ I = ε₀ := by
  have hI_ne : (I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hI)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
  have hmul : ((1 : ℝ) / (I : ℝ)) * (I : ℝ) = 1 := one_div_mul_cancel hI_ne
  rw [hmul, Real.rpow_one]

/-- **Lemma 2, Part 3a (Appendix C, main.tex:587)**:
geometric-series closed form `∑_{i=0}^{I-1} ε₀^{1 + i/I} = ε₀ (ε₀ - 1) / (ε₀^{1/I} - 1)` for
`0 < ε₀`, `ε₀ ≠ 1`, `0 < I`. -/
theorem sc_curate_lemma2_multiplicative_sum_gt_one_form {ε₀ : ℝ}
    (hε : 0 < ε₀) (hne : ε₀ ≠ 1) {I : ℕ} (hI : 0 < I) :
    ∑ i ∈ Finset.range I, multiplicativeBudget ε₀ I i =
      ε₀ * (ε₀ - 1) / (ε₀ ^ ((1 : ℝ) / (I : ℝ)) - 1) := by
  set r : ℝ := ε₀ ^ ((1 : ℝ) / (I : ℝ))
  have hr_pow : r ^ I = ε₀ := rpow_inv_natCast_pow hε hI
  have hr_ne : r ≠ 1 := by
    intro hr1
    apply hne
    rw [← hr_pow, hr1, one_pow]
  calc
    ∑ i ∈ Finset.range I, multiplicativeBudget ε₀ I i
      = ∑ i ∈ Finset.range I, ε₀ * r ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ multiplicativeBudget_eq_mul_rpow hε I i
    _ = ε₀ * ∑ i ∈ Finset.range I, r ^ i := by rw [← Finset.mul_sum]
    _ = ε₀ * ((r ^ I - 1) / (r - 1)) := by rw [geom_sum_eq hr_ne I]
    _ = ε₀ * (ε₀ - 1) / (r - 1) := by
        rw [hr_pow]
        ring

/-- **Lemma 2, Part 3b (Appendix C, main.tex:579)**:
geometric-series closed form `∑_{i=0}^{I-1} ε₀^{1 + i/I} = ε₀ (1 - ε₀) / (1 - ε₀^{1/I})` for
`0 < ε₀`, `ε₀ ≠ 1`, `0 < I`. -/
theorem sc_curate_lemma2_multiplicative_sum_lt_one_form {ε₀ : ℝ}
    (hε : 0 < ε₀) (hne : ε₀ ≠ 1) {I : ℕ} (hI : 0 < I) :
    ∑ i ∈ Finset.range I, multiplicativeBudget ε₀ I i =
      ε₀ * (1 - ε₀) / (1 - ε₀ ^ ((1 : ℝ) / (I : ℝ))) := by
  rw [sc_curate_lemma2_multiplicative_sum_gt_one_form hε hne hI]
  set r : ℝ := ε₀ ^ ((1 : ℝ) / (I : ℝ))
  have hr_pow : r ^ I = ε₀ := rpow_inv_natCast_pow hε hI
  have hr_ne : r ≠ 1 := by
    intro hr1
    apply hne
    rw [← hr_pow, hr1, one_pow]
  have h1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr_ne
  have h2 : 1 - r ≠ 0 := sub_ne_zero.mpr hr_ne.symm
  field_simp
  ring

/-- **Lemma 2, Part 3c (high-privacy regime `0 < ε₀ < 1`, main.tex:344 & Appendix C,
main.tex:583)**:
for `0 < ε₀ < 1`, `ε₀ < ε_Total`, and `0 < I`, the cumulative multiplicative budget equals
`ε_Total` if and only if `I = I_mul = log(ε₀) / log(1 - ε₀ (1 - ε₀) / ε_Total)`. -/
theorem sc_curate_lemma2_multiplicative_lt_one {εTot ε₀ : ℝ}
    (hε0 : 0 < ε₀) (hε1 : ε₀ < 1) (hTot : ε₀ < εTot) {I : ℕ} (hI : 0 < I) :
    ∑ i ∈ Finset.range I, multiplicativeBudget ε₀ I i = εTot ↔
      (I : ℝ) = multiplicativeMaxIterLow εTot ε₀ := by
  rw [sc_curate_lemma2_multiplicative_sum_lt_one_form hε0 hε1.ne hI, multiplicativeMaxIterLow_def]
  set r : ℝ := ε₀ ^ ((1 : ℝ) / (I : ℝ))
  set c : ℝ := 1 - ε₀ * (1 - ε₀) / εTot
  have hI_pos : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr hI
  have hTot_pos : 0 < εTot := lt_trans hε0 hTot
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hε0 _
  have hr_lt_one : r < 1 := Real.rpow_lt_one hε0.le hε1 (div_pos zero_lt_one hI_pos)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
  have hnum_pos : 0 < ε₀ * (1 - ε₀) := mul_pos hε0 (sub_pos.mpr hε1)
  have hnum_lt_Tot : ε₀ * (1 - ε₀) < εTot := by nlinarith
  have hc_pos : 0 < c := by
    simp only [c]
    rw [sub_pos, div_lt_one hTot_pos]
    exact hnum_lt_Tot
  have hc_lt_one : c < 1 := by
    simp only [c]
    rw [sub_lt_self_iff]
    exact div_pos hnum_pos hTot_pos
  have hlogc_ne : Real.log c ≠ 0 := ne_of_lt (Real.log_neg hc_pos hc_lt_one)
  have hlogr : Real.log r = ((1 : ℝ) / (I : ℝ)) * Real.log ε₀ := Real.log_rpow hε0 _
  calc
    ε₀ * (1 - ε₀) / (1 - r) = εTot
      ↔ ε₀ * (1 - ε₀) = εTot * (1 - r) := div_eq_iff h1r_pos.ne'
    _ ↔ ε₀ * (1 - ε₀) / εTot = 1 - r :=
        ⟨fun h ↦ (div_eq_iff hTot_pos.ne').mpr (by linarith),
         fun h ↦ by have := (div_eq_iff hTot_pos.ne').mp h; linarith⟩
    _ ↔ r = c := by
        simp only [c]
        constructor <;> intro h <;> linarith
    _ ↔ Real.log r = Real.log c :=
        ⟨congrArg Real.log, fun h ↦ Real.log_injOn_pos hr_pos hc_pos h⟩
    _ ↔ ((1 : ℝ) / (I : ℝ)) * Real.log ε₀ = Real.log c := by rw [hlogr]
    _ ↔ Real.log ε₀ = (I : ℝ) * Real.log c := by
        rw [one_div, inv_mul_eq_iff_eq_mul₀ hI_pos.ne']
    _ ↔ (I : ℝ) = Real.log ε₀ / Real.log c :=
        ⟨fun h ↦ (eq_div_iff hlogc_ne).mpr h.symm, fun h ↦ ((eq_div_iff hlogc_ne).mp h).symm⟩

/-- Cumulative multiplicative budget feasibility `∑_{i=0}^{I-1} ε_i ≤ ε_Total ↔ I ≤ I_mul` in the
high-privacy regime `0 < ε₀ < 1` (`ε₀ < ε_Total`, `0 < I`). -/
theorem sc_curate_lemma2_multiplicative_lt_one_le_iff {εTot ε₀ : ℝ}
    (hε0 : 0 < ε₀) (hε1 : ε₀ < 1) (hTot : ε₀ < εTot) {I : ℕ} (hI : 0 < I) :
    ∑ i ∈ Finset.range I, multiplicativeBudget ε₀ I i ≤ εTot ↔
      (I : ℝ) ≤ multiplicativeMaxIterLow εTot ε₀ := by
  rw [sc_curate_lemma2_multiplicative_sum_lt_one_form hε0 hε1.ne hI, multiplicativeMaxIterLow_def]
  set r : ℝ := ε₀ ^ ((1 : ℝ) / (I : ℝ))
  set c : ℝ := 1 - ε₀ * (1 - ε₀) / εTot
  have hI_pos : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr hI
  have hTot_pos : 0 < εTot := lt_trans hε0 hTot
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hε0 _
  have hr_lt_one : r < 1 := Real.rpow_lt_one hε0.le hε1 (div_pos zero_lt_one hI_pos)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
  have hnum_pos : 0 < ε₀ * (1 - ε₀) := mul_pos hε0 (sub_pos.mpr hε1)
  have hnum_lt_Tot : ε₀ * (1 - ε₀) < εTot := by nlinarith
  have hc_pos : 0 < c := by
    simp only [c]
    rw [sub_pos, div_lt_one hTot_pos]
    exact hnum_lt_Tot
  have hc_lt_one : c < 1 := by
    simp only [c]
    rw [sub_lt_self_iff]
    exact div_pos hnum_pos hTot_pos
  have hlogc_neg : Real.log c < 0 := Real.log_neg hc_pos hc_lt_one
  have hlogr : Real.log r = ((1 : ℝ) / (I : ℝ)) * Real.log ε₀ := Real.log_rpow hε0 _
  calc
    ε₀ * (1 - ε₀) / (1 - r) ≤ εTot
      ↔ ε₀ * (1 - ε₀) ≤ εTot * (1 - r) := div_le_iff₀ h1r_pos
    _ ↔ ε₀ * (1 - ε₀) / εTot ≤ 1 - r := (div_le_iff₀' hTot_pos).symm
    _ ↔ r ≤ c := by
        simp only [c]
        constructor <;> intro h <;> linarith
    _ ↔ Real.log r ≤ Real.log c := (Real.log_le_log_iff hr_pos hc_pos).symm
    _ ↔ ((1 : ℝ) / (I : ℝ)) * Real.log ε₀ ≤ Real.log c := by rw [hlogr]
    _ ↔ Real.log ε₀ ≤ (I : ℝ) * Real.log c := by
        rw [one_div, inv_mul_eq_div, div_le_iff₀' hI_pos]
    _ ↔ (I : ℝ) * (-Real.log c) ≤ -Real.log ε₀ := by
        constructor <;> intro h <;> linarith
    _ ↔ (I : ℝ) ≤ (-Real.log ε₀) / (-Real.log c) := (le_div_iff₀ (neg_pos.mpr hlogc_neg)).symm
    _ ↔ (I : ℝ) ≤ Real.log ε₀ / Real.log c := by rw [neg_div_neg_eq]

/-- **Lemma 2, Part 3d (low-privacy regime `1 < ε₀`, main.tex:344 & Appendix C, main.tex:589)**:
for `1 < ε₀`, `0 < ε_Total`, and `0 < I`, the cumulative multiplicative budget equals `ε_Total`
if and only if `I = I_mul = log(ε₀) / log(1 + ε₀ (ε₀ - 1) / ε_Total)`. -/
theorem sc_curate_lemma2_multiplicative_gt_one {εTot ε₀ : ℝ}
    (hε : 1 < ε₀) (hTot : 0 < εTot) {I : ℕ} (hI : 0 < I) :
    ∑ i ∈ Finset.range I, multiplicativeBudget ε₀ I i = εTot ↔
      (I : ℝ) = multiplicativeMaxIterHigh εTot ε₀ := by
  have hε0 : 0 < ε₀ := lt_trans zero_lt_one hε
  rw [sc_curate_lemma2_multiplicative_sum_gt_one_form hε0 hε.ne' hI, multiplicativeMaxIterHigh_def]
  set r : ℝ := ε₀ ^ ((1 : ℝ) / (I : ℝ))
  set c : ℝ := 1 + ε₀ * (ε₀ - 1) / εTot
  have hI_pos : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr hI
  have hr_gt_one : 1 < r := Real.one_lt_rpow hε (div_pos zero_lt_one hI_pos)
  have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt_one
  have hr1_pos : 0 < r - 1 := sub_pos.mpr hr_gt_one
  have hnum_pos : 0 < ε₀ * (ε₀ - 1) := mul_pos hε0 (sub_pos.mpr hε)
  have hc_gt_one : 1 < c := by
    simp only [c]
    exact lt_add_of_pos_right 1 (div_pos hnum_pos hTot)
  have hc_pos : 0 < c := lt_trans zero_lt_one hc_gt_one
  have hlogc_ne : Real.log c ≠ 0 := ne_of_gt (Real.log_pos hc_gt_one)
  have hlogr : Real.log r = ((1 : ℝ) / (I : ℝ)) * Real.log ε₀ := Real.log_rpow hε0 _
  calc
    ε₀ * (ε₀ - 1) / (r - 1) = εTot
      ↔ ε₀ * (ε₀ - 1) = εTot * (r - 1) := div_eq_iff hr1_pos.ne'
    _ ↔ ε₀ * (ε₀ - 1) / εTot = r - 1 :=
        ⟨fun h ↦ (div_eq_iff hTot.ne').mpr (by linarith),
         fun h ↦ by have := (div_eq_iff hTot.ne').mp h; linarith⟩
    _ ↔ r = c := by
        simp only [c]
        constructor <;> intro h <;> linarith
    _ ↔ Real.log r = Real.log c :=
        ⟨congrArg Real.log, fun h ↦ Real.log_injOn_pos hr_pos hc_pos h⟩
    _ ↔ ((1 : ℝ) / (I : ℝ)) * Real.log ε₀ = Real.log c := by rw [hlogr]
    _ ↔ Real.log ε₀ = (I : ℝ) * Real.log c := by
        rw [one_div, inv_mul_eq_iff_eq_mul₀ hI_pos.ne']
    _ ↔ (I : ℝ) = Real.log ε₀ / Real.log c :=
        ⟨fun h ↦ (eq_div_iff hlogc_ne).mpr h.symm, fun h ↦ ((eq_div_iff hlogc_ne).mp h).symm⟩

/-- Cumulative multiplicative budget feasibility `∑_{i=0}^{I-1} ε_i ≤ ε_Total ↔ I ≤ I_mul` in the
low-privacy regime `1 < ε₀` (`0 < ε_Total`, `0 < I`). -/
theorem sc_curate_lemma2_multiplicative_gt_one_le_iff {εTot ε₀ : ℝ}
    (hε : 1 < ε₀) (hTot : 0 < εTot) {I : ℕ} (hI : 0 < I) :
    ∑ i ∈ Finset.range I, multiplicativeBudget ε₀ I i ≤ εTot ↔
      (I : ℝ) ≤ multiplicativeMaxIterHigh εTot ε₀ := by
  have hε0 : 0 < ε₀ := lt_trans zero_lt_one hε
  rw [sc_curate_lemma2_multiplicative_sum_gt_one_form hε0 hε.ne' hI, multiplicativeMaxIterHigh_def]
  set r : ℝ := ε₀ ^ ((1 : ℝ) / (I : ℝ))
  set c : ℝ := 1 + ε₀ * (ε₀ - 1) / εTot
  have hI_pos : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr hI
  have hr_gt_one : 1 < r := Real.one_lt_rpow hε (div_pos zero_lt_one hI_pos)
  have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt_one
  have hr1_pos : 0 < r - 1 := sub_pos.mpr hr_gt_one
  have hnum_pos : 0 < ε₀ * (ε₀ - 1) := mul_pos hε0 (sub_pos.mpr hε)
  have hc_gt_one : 1 < c := by
    simp only [c]
    exact lt_add_of_pos_right 1 (div_pos hnum_pos hTot)
  have hc_pos : 0 < c := lt_trans zero_lt_one hc_gt_one
  have hlogc_pos : 0 < Real.log c := Real.log_pos hc_gt_one
  have hlogr : Real.log r = ((1 : ℝ) / (I : ℝ)) * Real.log ε₀ := Real.log_rpow hε0 _
  calc
    ε₀ * (ε₀ - 1) / (r - 1) ≤ εTot
      ↔ ε₀ * (ε₀ - 1) ≤ εTot * (r - 1) := div_le_iff₀ hr1_pos
    _ ↔ ε₀ * (ε₀ - 1) / εTot ≤ r - 1 := (div_le_iff₀' hTot).symm
    _ ↔ c ≤ r := by
        simp only [c]
        constructor <;> intro h <;> linarith
    _ ↔ Real.log c ≤ Real.log r := (Real.log_le_log_iff hc_pos hr_pos).symm
    _ ↔ Real.log c ≤ ((1 : ℝ) / (I : ℝ)) * Real.log ε₀ := by rw [hlogr]
    _ ↔ (I : ℝ) * Real.log c ≤ Real.log ε₀ := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀' hI_pos]
    _ ↔ (I : ℝ) ≤ Real.log ε₀ / Real.log c := (le_div_iff₀ hlogc_pos).symm

private lemma one_lt_multiplicativeMaxIterLow {εTot ε₀ : ℝ}
    (hε0 : 0 < ε₀) (hε1 : ε₀ < 1) (hTot : ε₀ < εTot) :
    1 < multiplicativeMaxIterLow εTot ε₀ := by
  have hTot_pos : 0 < εTot := lt_trans hε0 hTot
  set u : ℝ := ε₀ * (1 - ε₀) / εTot
  have hu_pos : 0 < u := div_pos (mul_pos hε0 (sub_pos.mpr hε1)) hTot_pos
  have hu_lt : u < 1 - ε₀ := by
    have hmul : ε₀ * (1 - ε₀) < εTot * (1 - ε₀) :=
      mul_lt_mul_of_pos_right hTot (sub_pos.mpr hε1)
    exact (div_lt_iff₀ hTot_pos).mpr (by linarith)
  have h1u_pos : 0 < 1 - u := by linarith
  have h1u_lt_one : 1 - u < 1 := by linarith
  have hε0_lt_1u : ε₀ < 1 - u := by linarith
  have hlog_lt : Real.log ε₀ < Real.log (1 - u) := Real.log_lt_log hε0 hε0_lt_1u
  have hlog1u_neg : Real.log (1 - u) < 0 := Real.log_neg h1u_pos h1u_lt_one
  rw [multiplicativeMaxIterLow_def]
  calc
    (1 : ℝ) < (-Real.log ε₀) / (-Real.log (1 - u)) := by
      rw [one_lt_div (neg_pos.mpr hlog1u_neg)]
      linarith
    _ = Real.log ε₀ / Real.log (1 - u) := by rw [neg_div_neg_eq]

/-- **High-privacy regime iteration advantage over exponential schedule (Section 3.2,
main.tex:346)**:
in the high-privacy regime `0 < ε₀ < 1` with `ε₀ < ε_Total`, the multiplicative increment
method supports strictly more iterations than the exponential increment method
(`I_exp < I_mul`). -/
theorem exponentialMaxIter_lt_multiplicativeMaxIterLow {εTot ε₀ : ℝ}
    (hε0 : 0 < ε₀) (hε1 : ε₀ < 1) (hTot : ε₀ < εTot) :
    exponentialMaxIter εTot ε₀ < multiplicativeMaxIterLow εTot ε₀ := by
  have hTot_pos : 0 < εTot := lt_trans hε0 hTot
  have hexp_le : exponentialMaxIter εTot ε₀ ≤ (1 / 2) * (εTot / ε₀) := by
    rw [exponentialMaxIter_def]
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hhalf : (1 / 2) * (εTot / ε₀) = εTot / (2 * ε₀) := by ring
    rw [hhalf, div_le_div_iff₀ (mul_pos hε0 (Real.exp_pos 1)) (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_left h2_le_e hε0.le) hTot_pos.le
  rcases le_or_gt εTot (2 * ε₀) with hle2 | hgt2
  · have hhalf_le_one : (1 / 2) * (εTot / ε₀) ≤ 1 := by
      have hrewrite : (1 / 2) * (εTot / ε₀) = εTot / (2 * ε₀) := by ring
      rw [hrewrite, div_le_one (by positivity)]
      exact hle2
    exact lt_of_le_of_lt (hexp_le.trans hhalf_le_one)
      (one_lt_multiplicativeMaxIterLow hε0 hε1 hTot)
  · set u : ℝ := ε₀ * (1 - ε₀) / εTot
    have hu_pos : 0 < u := div_pos (mul_pos hε0 (sub_pos.mpr hε1)) hTot_pos
    have hu_lt : u < 1 - ε₀ := by
      have hmul : ε₀ * (1 - ε₀) < εTot * (1 - ε₀) :=
        mul_lt_mul_of_pos_right hTot (sub_pos.mpr hε1)
      exact (div_lt_iff₀ hTot_pos).mpr (by linarith)
    have h1u_pos : 0 < 1 - u := by linarith
    have h1u_lt_one : 1 - u < 1 := by linarith
    have hlog1u_neg : Real.log (1 - u) < 0 := Real.log_neg h1u_pos h1u_lt_one
    have hneg_log1u_pos : 0 < -Real.log (1 - u) := neg_pos.mpr hlog1u_neg
    have hneg_log1u_le : -Real.log (1 - u) ≤ u / (1 - u) := by
      have hbase := Real.one_sub_inv_le_log_of_pos h1u_pos
      have hinv : (1 - u)⁻¹ - 1 = u / (1 - u) := by
        field_simp
        ring
      linarith
    have hlog_eps_lt : 1 - ε₀ < -Real.log ε₀ := by
      linarith [Real.log_lt_sub_one_of_pos hε0 hε1.ne]
    have hratio_pos : 0 < (1 - u) / u := div_pos h1u_pos hu_pos
    have h1u_div_u : (1 - u) / u = εTot / (ε₀ * (1 - ε₀)) - 1 := by
      have h1 : (1 - u) / u = 1 / u - 1 := by
        field_simp
      rw [h1]
      simp only [u, one_div_div]
    have hprod_eq : (1 - ε₀) * (εTot / (ε₀ * (1 - ε₀)) - 1) = εTot / ε₀ - (1 - ε₀) := by
      have h1e_ne : 1 - ε₀ ≠ 0 := (sub_pos.mpr hε1).ne'
      field_simp [hε0.ne', h1e_ne]
    have hratio_gt2 : 2 < εTot / ε₀ := (lt_div_iff₀ hε0).mpr (by linarith)
    have hlin : (1 / 2) * (εTot / ε₀) < εTot / ε₀ - (1 - ε₀) := by linarith
    calc
      exponentialMaxIter εTot ε₀
        ≤ (1 / 2) * (εTot / ε₀) := hexp_le
      _ < εTot / ε₀ - (1 - ε₀) := hlin
      _ = (1 - ε₀) * ((1 - u) / u) := by rw [h1u_div_u, hprod_eq]
      _ < (-Real.log ε₀) * ((1 - u) / u) :=
          mul_lt_mul_of_pos_right hlog_eps_lt hratio_pos
      _ = (-Real.log ε₀) / (u / (1 - u)) := by
          field_simp
      _ ≤ (-Real.log ε₀) / (-Real.log (1 - u)) :=
          div_le_div_of_nonneg_left (by linarith) hneg_log1u_pos hneg_log1u_le
      _ = Real.log ε₀ / Real.log (1 - u) := by rw [neg_div_neg_eq]
      _ = multiplicativeMaxIterLow εTot ε₀ := (multiplicativeMaxIterLow_def _ _).symm

/-- **High-privacy regime iteration advantage over additive schedule (Section 3.2,
main.tex:346)**:
in the high-privacy regime `0 < ε₀ < 1` with `ε₀ < ε_Total`, the multiplicative increment
method also supports strictly more iterations than the additive increment method
(`I_add < I_mul`). -/
theorem additiveMaxIter_lt_multiplicativeMaxIterLow {εTot ε₀ : ℝ}
    (hε0 : 0 < ε₀) (hε1 : ε₀ < 1) (hTot : ε₀ < εTot) :
    additiveMaxIter εTot ε₀ < multiplicativeMaxIterLow εTot ε₀ := by
  have hTot_pos : 0 < εTot := lt_trans hε0 hTot
  have hadd_gt_one : 1 < additiveMaxIter εTot ε₀ := by
    rw [additiveMaxIter_def, one_lt_div (by linarith)]
    linarith
  have hadd_pos : 0 < additiveMaxIter εTot ε₀ := lt_trans zero_lt_one hadd_gt_one
  set r : ℝ := (additiveMaxIter εTot ε₀)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hadd_pos
  have hr_lt_one : r < 1 := inv_lt_one_of_one_lt₀ hadd_gt_one
  have hbern : ε₀ ^ r ≤ 1 - r * (1 - ε₀) := by
    have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := r) (w₂ := 1 - r)
      (p₁ := ε₀) (p₂ := 1) hr_pos.le (by linarith) hε0.le zero_le_one (by ring)
    simp only [Real.one_rpow, mul_one] at hgm
    linarith
  have hr_mul_gt : ε₀ * (1 - ε₀) / εTot < r * (1 - ε₀) := by
    have hr_gt : ε₀ / εTot < r := by
      have hr_eq : r = (ε₀ + ε₀ / 2) / (εTot + ε₀ / 2) := by
        simp only [r, additiveMaxIter_def, inv_div]
      rw [hr_eq, div_lt_div_iff₀ hTot_pos (by linarith)]
      nlinarith
    have heq : ε₀ * (1 - ε₀) / εTot = (ε₀ / εTot) * (1 - ε₀) := by ring
    rw [heq]
    exact mul_lt_mul_of_pos_right hr_gt (sub_pos.mpr hε1)
  set c : ℝ := 1 - ε₀ * (1 - ε₀) / εTot
  have hc_pos : 0 < c := by
    simp only [c]
    rw [sub_pos, div_lt_one hTot_pos]
    nlinarith
  have hc_lt_one : c < 1 := by
    simp only [c]
    rw [sub_lt_self_iff]
    exact div_pos (mul_pos hε0 (sub_pos.mpr hε1)) hTot_pos
  have hrpow_lt_c : ε₀ ^ r < c := by
    simp only [c]
    linarith
  have hlog_lt : r * Real.log ε₀ < Real.log c := by
    rw [← Real.log_rpow hε0]
    exact Real.log_lt_log (Real.rpow_pos_of_pos hε0 r) hrpow_lt_c
  have hlogc_neg : Real.log c < 0 := Real.log_neg hc_pos hc_lt_one
  rw [multiplicativeMaxIterLow_def]
  calc
    additiveMaxIter εTot ε₀ = r⁻¹ := (inv_inv _).symm
    _ < (-Real.log ε₀) / (-Real.log c) := by
        rw [← one_div, div_lt_div_iff₀ hr_pos (neg_pos.mpr hlogc_neg)]
        linarith
    _ = Real.log ε₀ / Real.log c := by rw [neg_div_neg_eq]

end Lemma2

end

end Papers.arxiv_2409_19060
