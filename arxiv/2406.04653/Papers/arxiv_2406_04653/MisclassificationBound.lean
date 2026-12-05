module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher E. Miles, Robert J. Webber,
   "Variational Markov chain mixtures with automatic component selection", arXiv:2406.04653
   (v1), https://arxiv.org/abs/2406.04653, DOI: https://doi.org/10.1007/s11222-026-10842-8.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04653.MarkovMixtureModel
public import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Kullback–Leibler Misclassification Error Lower Bound for Markov Chain Mixture Models

Formalizes Theorem 1 (`\label{sec:analysis}`, lines 479–585) of `arXiv:2406.04653v1` under
standard Lean axioms, without
strict positivity assumptions on priors, initial distributions, or transition matrices:

1. **Log-Jensen, KL Divergence, Harmonic Weight, and `InformationTheory.klDiv` Bridge**:
   `sum_mul_log_le_log_sum_mul`, `finiteKL`, `harmonicWeight`, `expNegFiniteKL`, `trajectoryKL`,
   `expNegTrajectoryKL`, `klDiv_toPMF_toMeasure_eq_ofReal_finiteKL_of_ac`,
   `klDiv_toPMF_toMeasure_eq_top_of_not_ac`, `expNegFiniteKL_eq_klDiv`.
2. **Randomized Estimators and MAP Optimality**: `generalRandomizedMisclassificationProb`,
   `randomizedMisclassificationProb`, `generalMisclassificationProb_eq_randomized`,
   `map_misclassificationProb_eq`, `map_misclassificationProb_le_randomized`.
3. **Unrestricted Theorem 1 & Strictly Positive Corollaries**: Eq. (6) without positive-marginal
   hypotheses, unrestricted Theorem 1 (`misclassification_error_lower_bound_general_randomized`,
   `misclassification_error_lower_bound_general`, `misclassification_error_lower_bound_randomized`,
   `misclassification_error_lower_bound`), and strictly positive corollaries (`*_of_pos`).
4. **Non-Vacuity Witnesses**: strictly positive (`witness_misclassification_error_pos`) and
   zero-entry (`witness_zero_entry_misclassification_error`) 2-component, 2-state chains.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix ENNReal Topology
open Filter Finset ProbabilityTheory MeasureTheory

namespace Papers.arxiv_2406_04653

/-! ### 1. Discrete Log-Jensen Inequality, Finite/Trajectory KL, and Harmonic Prior Weight -/

section FiniteAndTrajectoryKL

variable {Ω S : Type*}

/-- Discrete log-Jensen inequality on the support of `P`: if $f(y) > 0$ whenever $P(y) > 0$, then
$\sum_y P(y) \log f(y) \le \log(\sum_y P(y) f(y))$. -/
theorem sum_mul_log_le_log_sum_mul_of_pos [Fintype Ω] {P f : Ω → ℝ}
    (hP : IsProbDist P) (hf : ∀ y, 0 < P y → 0 < f y) :
    (∑ y : Ω, P y * Real.log (f y)) ≤ Real.log (∑ y : Ω, P y * f y) := by
  set S := ∑ y : Ω, P y * f y
  obtain ⟨y₀, hy₀⟩ := hP.exists_pos
  have hS : 0 < S := sum_pos' (fun y _ ↦ (eq_or_lt_of_le (hP.nonneg y)).elim
    (fun h ↦ by simp [← h]) (fun hp ↦ mul_nonneg hp.le (hf y hp).le))
    ⟨y₀, mem_univ y₀, mul_pos hy₀ (hf y₀ hy₀)⟩
  have hsum : (∑ y : Ω, P y * (Real.log (f y) - Real.log S)) ≤
      ∑ y : Ω, P y * (f y / S - 1) := sum_le_sum fun y _ ↦
    (eq_or_lt_of_le (hP.nonneg y)).elim (fun h ↦ by simp [← h]) fun hp ↦ by
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hf y hp) hS)
      rw [Real.log_div (hf y hp).ne' hS.ne'] at hlog
      exact mul_le_mul_of_nonneg_left hlog hp.le
  have hLHS : (∑ y : Ω, P y * (Real.log (f y) - Real.log S)) =
      (∑ y : Ω, P y * Real.log (f y)) - Real.log S := by
    simp_rw [mul_sub]; rw [sum_sub_distrib, ← sum_mul, hP.sum_eq_one, one_mul]
  have hRHS : (∑ y : Ω, P y * (f y / S - 1)) = 0 := by
    simp_rw [show ∀ y : Ω, P y * (f y / S - 1) = (P y * f y) / S - P y from fun _ ↦ by ring]
    rw [sum_sub_distrib, ← sum_div, hP.sum_eq_one, div_self hS.ne', sub_self]
  linarith

/-- Discrete log-Jensen inequality for strictly positive $f$ (`\label{thm:1}`, lines 550–568). -/
theorem sum_mul_log_le_log_sum_mul [Fintype Ω] {P f : Ω → ℝ}
    (hP : IsProbDist P) (hf : ∀ y, 0 < f y) :
    (∑ y : Ω, P y * Real.log (f y)) ≤ Real.log (∑ y : Ω, P y * f y) :=
  sum_mul_log_le_log_sum_mul_of_pos hP fun y _ ↦ hf y

/-- Kullback–Leibler divergence $\mathrm{D}_{\rm KL}(P \Vert Q) = \sum_y P(y)\log(P(y)/Q(y))$
(`\label{thm:1}`, lines 494–497). -/
noncomputable def finiteKL [Fintype Ω] (P Q : Ω → ℝ) : ℝ :=
  ∑ y : Ω, P y * Real.log (P y / Q y)

lemma finiteKL_def [Fintype Ω] (P Q : Ω → ℝ) :
    finiteKL P Q = ∑ y : Ω, P y * Real.log (P y / Q y) := by rfl

@[simp, grind =]
theorem finiteKL_self [Fintype Ω] (P : Ω → ℝ) : finiteKL P P = 0 := by
  rw [finiteKL_def]; exact sum_eq_zero fun y _ ↦ by by_cases h : P y = 0 <;> simp [h]

private lemma sum_mul_log_inv_ratio_eq_neg_finiteKL_of_ac [Fintype Ω] {P Q : Ω → ℝ}
    (hP_nonneg : ∀ y, 0 ≤ P y) (hac : ∀ y, 0 < P y → 0 < Q y) :
    (∑ y : Ω, P y * Real.log (Q y / P y)) = -finiteKL P Q := by
  rw [finiteKL_def, ← sum_neg_distrib]
  refine sum_congr rfl fun y _ ↦ (eq_or_lt_of_le (hP_nonneg y)).elim (fun h ↦ by simp [← h])
    fun hp ↦ by rw [Real.log_div (hac y hp).ne' hp.ne', Real.log_div hp.ne' (hac y hp).ne']; ring

/-- Expected log-likelihood ratio identity for strictly positive $P, Q$ (lines 559–562). -/
theorem sum_mul_log_inv_ratio_eq_neg_finiteKL [Fintype Ω] {P Q : Ω → ℝ}
    (hP_pos : ∀ y, 0 < P y) (hQ_pos : ∀ y, 0 < Q y) :
    (∑ y : Ω, P y * Real.log (Q y / P y)) = -finiteKL P Q :=
  sum_mul_log_inv_ratio_eq_neg_finiteKL_of_ac (fun y ↦ (hP_pos y).le) (fun y _ ↦ hQ_pos y)

private lemma finiteKL_nonneg_of_ac [Fintype Ω] {P Q : Ω → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) (hac : ∀ y, 0 < P y → 0 < Q y) :
    0 ≤ finiteKL P Q := by
  have hj := sum_mul_log_le_log_sum_mul_of_pos hP (fun y hy ↦ div_pos (hac y hy) hy)
  obtain ⟨y₀, hy₀⟩ := hP.exists_pos
  have hpos : 0 < ∑ y : Ω, P y * (Q y / P y) :=
    sum_pos' (fun y _ ↦ (eq_or_lt_of_le (hP.nonneg y)).elim (fun h ↦ by simp [← h])
      (fun hp ↦ by rw [mul_div_cancel₀ (Q y) hp.ne']; exact hQ.nonneg y))
      ⟨y₀, mem_univ y₀, by rw [mul_div_cancel₀ (Q y₀) hy₀.ne']; exact hac y₀ hy₀⟩
  have hle : (∑ y : Ω, P y * (Q y / P y)) ≤ 1 := by
    rw [← hQ.sum_eq_one]; exact sum_le_sum fun y _ ↦ by
      by_cases h0 : P y = 0
      · simp [h0, hQ.nonneg y]
      · rw [mul_div_cancel₀ (Q y) h0]
  have hlog : Real.log (∑ y : Ω, P y * (Q y / P y)) ≤ 0 := by
    simpa [Real.log_one] using Real.log_le_log hpos hle
  rw [sum_mul_log_inv_ratio_eq_neg_finiteKL_of_ac hP.nonneg hac] at hj; linarith

/-- Gibbs' inequality for strictly positive finite probability distributions $P, Q$. -/
theorem finiteKL_nonneg [Fintype Ω] {P Q : Ω → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q)
    (hP_pos : ∀ y, 0 < P y) (hQ_pos : ∀ y, 0 < Q y) : 0 ≤ finiteKL P Q := by
  have hj := sum_mul_log_le_log_sum_mul hP (fun y ↦ div_pos (hQ_pos y) (hP_pos y))
  have hc : (∑ y : Ω, P y * (Q y / P y)) = 1 := by
    simp_rw [fun y ↦ mul_div_cancel₀ (Q y) (hP_pos y).ne']; exact hQ.sum_eq_one
  rw [sum_mul_log_inv_ratio_eq_neg_finiteKL hP_pos hQ_pos, hc, Real.log_one] at hj; linarith

/-- Harmonic prior weight $\frac{a b}{a + b}$, extending $(a^{-1} + b^{-1})^{-1}$ continuously to
$a, b \ge 0$ (`\label{thm:1}`, line 491). -/
noncomputable def harmonicWeight (a b : ℝ) : ℝ := (a * b) / (a + b)

lemma harmonicWeight_def (a b : ℝ) : harmonicWeight a b = (a * b) / (a + b) := by rfl

/-- For $a, b > 0$, `harmonicWeight a b = (a⁻¹ + b⁻¹)⁻¹`. -/
theorem harmonicWeight_eq_inv_add_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    harmonicWeight a b = (a⁻¹ + b⁻¹)⁻¹ := by
  rw [harmonicWeight_def]; have := ha.ne'; have := hb.ne'; have := (add_pos ha hb).ne'
  field_simp; ring

theorem harmonicWeight_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ harmonicWeight a b :=
  div_nonneg (mul_nonneg ha hb) (add_nonneg ha hb)

theorem harmonicWeight_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < harmonicWeight a b :=
  div_pos (mul_pos ha hb) (add_pos ha hb)

@[simp, grind =]
theorem harmonicWeight_zero_left (b : ℝ) : harmonicWeight 0 b = 0 := by
  rw [harmonicWeight_def, zero_mul, zero_div]

@[simp, grind =]
theorem harmonicWeight_zero_right (a : ℝ) : harmonicWeight a 0 = 0 := by
  rw [harmonicWeight_def, mul_zero, zero_div]

/-- Exponential negative KL factor $\mathrm{e}^{-\mathrm{D}_{\rm KL}(P \Vert Q)}$ with
$\mathrm{e}^{-\infty} = 0$ when $P \not\ll Q$ (`\label{thm:1}`, line 491). -/
noncomputable def expNegFiniteKL [Fintype Ω] (P Q : Ω → ℝ) : ℝ := by
  classical exact if ∀ y, 0 < P y → 0 < Q y then Real.exp (-finiteKL P Q) else 0

lemma expNegFiniteKL_def [Fintype Ω] (P Q : Ω → ℝ) :
    expNegFiniteKL P Q = by
      classical exact if ∀ y, 0 < P y → 0 < Q y then Real.exp (-finiteKL P Q) else 0 := by rfl

theorem expNegFiniteKL_of_ac [Fintype Ω] {P Q : Ω → ℝ} (hac : ∀ y, 0 < P y → 0 < Q y) :
    expNegFiniteKL P Q = Real.exp (-finiteKL P Q) := by
  classical rw [expNegFiniteKL_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hac h

theorem expNegFiniteKL_of_not_ac [Fintype Ω] {P Q : Ω → ℝ} (hnac : ¬ ∀ y, 0 < P y → 0 < Q y) :
    expNegFiniteKL P Q = 0 := by
  classical rw [expNegFiniteKL_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnac

theorem expNegFiniteKL_nonneg [Fintype Ω] (P Q : Ω → ℝ) : 0 ≤ expNegFiniteKL P Q := by
  classical rw [expNegFiniteKL_def]; split_ifs <;> positivity

/-- Full measure-theoretic bridge under absolute continuity: when $P(y) > 0 \Rightarrow Q(y) > 0$,
`InformationTheory.klDiv` equals `ENNReal.ofReal (finiteKL P Q)`. -/
theorem klDiv_toPMF_toMeasure_eq_ofReal_finiteKL_of_ac [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {P Q : Ω → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) (hac : ∀ y, 0 < P y → 0 < Q y) :
    InformationTheory.klDiv hP.toPMF.toMeasure hQ.toPMF.toMeasure =
      ENNReal.ofReal (finiteKL P Q) := by
  set μ := hP.toPMF.toMeasure; set ν := hQ.toPMF.toMeasure
  have hrealP : ∀ y, μ.real {y} = P y := fun y ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ y (MeasurableSet.singleton y),
      hP.toReal_toPMF_apply]
  have hrealQ : ∀ y, ν.real {y} = Q y := fun y ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ y (MeasurableSet.singleton y),
      hQ.toReal_toPMF_apply]
  have hP0 : ∀ y, Q y = 0 → P y = 0 := fun y hQy ↦
    (eq_or_lt_of_le (hP.nonneg y)).elim Eq.symm fun hp ↦ absurd hQy (hac y hp).ne'
  have hμν : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← MeasureTheory.sum_measure_singleton]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hνy := measure_mono_null
      (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hy)) hs
    have hPy : P y = 0 := hP0 y (by rw [← hrealQ y, Measure.real, hνy]; simp)
    rw [← hrealP y, Measure.real] at hPy
    exact ((ENNReal.toReal_eq_zero_iff _).mp hPy).resolve_right (measure_ne_top μ _)
  rw [InformationTheory.klDiv_of_ac_of_integrable hμν Integrable.of_finite,
    integral_fintype (f := llr μ ν) (μ := μ) Integrable.of_finite, probReal_univ, probReal_univ,
    add_sub_cancel_right, finiteKL_def]
  congr 1; refine sum_congr rfl fun y _ ↦ ?_
  by_cases hQ0 : Q y = 0
  · simp [hrealP y, hP0 y hQ0]
  · have hν_ne : ν {y} ≠ 0 := fun hz ↦ hQ0 (by rw [← hrealQ y, Measure.real, hz]; simp)
    simp only [smul_eq_mul]
    rw [Measure.llr_eq_log_real_div_real_singleton μ ν y hν_ne (measure_ne_top ν _),
      hrealP y, hrealQ y]

/-- Measure-theoretic bridge identifying `finiteKL P Q` with `InformationTheory.klDiv` when
$Q > 0$. -/
theorem klDiv_toPMF_toMeasure_eq_ofReal_finiteKL [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {P Q : Ω → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) (hQ_pos : ∀ y, 0 < Q y) :
    InformationTheory.klDiv hP.toPMF.toMeasure hQ.toPMF.toMeasure =
      ENNReal.ofReal (finiteKL P Q) :=
  klDiv_toPMF_toMeasure_eq_ofReal_finiteKL_of_ac hP hQ fun y _ ↦ hQ_pos y

/-- When $P$ assigns positive mass to an atom where $Q = 0$, `InformationTheory.klDiv` is `⊤`. -/
theorem klDiv_toPMF_toMeasure_eq_top_of_not_ac [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {P Q : Ω → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) (hnac : ∃ y, 0 < P y ∧ Q y = 0) :
    InformationTheory.klDiv hP.toPMF.toMeasure hQ.toPMF.toMeasure = ⊤ := by
  obtain ⟨y, hPy, hQy⟩ := hnac
  refine InformationTheory.klDiv_of_not_ac fun hac ↦ (ENNReal.ofReal_pos.mpr hPy).ne' ?_
  have hQ0 : hQ.toPMF.toMeasure {y} = 0 := by
    rw [PMF.toMeasure_apply_singleton _ y (MeasurableSet.singleton y), hQ.toPMF_apply, hQy,
      ENNReal.ofReal_zero]
  simpa [PMF.toMeasure_apply_singleton _ y (MeasurableSet.singleton y), hP.toPMF_apply] using
    hac hQ0

/-- Exact identification of `expNegFiniteKL P Q` with Mathlib's `InformationTheory.klDiv`. -/
theorem expNegFiniteKL_eq_klDiv [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {P Q : Ω → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) :
    expNegFiniteKL P Q =
      if InformationTheory.klDiv hP.toPMF.toMeasure hQ.toPMF.toMeasure = ⊤ then 0
      else Real.exp
        (-(InformationTheory.klDiv hP.toPMF.toMeasure hQ.toPMF.toMeasure).toReal) := by
  by_cases hac : ∀ y, 0 < P y → 0 < Q y
  · rw [expNegFiniteKL_of_ac hac, klDiv_toPMF_toMeasure_eq_ofReal_finiteKL_of_ac hP hQ hac,
      ite_eq_right_iff.mpr fun h ↦ absurd h ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (finiteKL_nonneg_of_ac hP hQ hac)]
  · have hnac : ∃ y, 0 < P y ∧ Q y = 0 := by
      push Not at hac; obtain ⟨y, hPy, hQy⟩ := hac
      exact ⟨y, hPy, le_antisymm hQy (hQ.nonneg y)⟩
    rw [expNegFiniteKL_of_not_ac hac, klDiv_toPMF_toMeasure_eq_top_of_not_ac hP hQ hnac]; simp

/-- Trajectory KL divergence $\mathrm{D}_{\rm KL}(\mathbb{P}_i \Vert \mathbb{P}_j)$
(`\label{thm:1}`, lines 494–503). -/
noncomputable def trajectoryKL [Fintype S] (T : ℕ) (ν_i ν_j : S → ℝ)
    (P_i P_j : Matrix S S ℝ) : ℝ :=
  finiteKL (trajectoryProb (T := T) ν_i P_i) (trajectoryProb (T := T) ν_j P_j)

lemma trajectoryKL_def [Fintype S] (T : ℕ) (ν_i ν_j : S → ℝ) (P_i P_j : Matrix S S ℝ) :
    trajectoryKL T ν_i ν_j P_i P_j =
      finiteKL (trajectoryProb (T := T) ν_i P_i) (trajectoryProb (T := T) ν_j P_j) := by rfl

@[simp, grind =]
theorem trajectoryKL_self [Fintype S] (T : ℕ) (ν : S → ℝ) (P : Matrix S S ℝ) :
    trajectoryKL T ν ν P P = 0 := finiteKL_self _

theorem trajectoryKL_nonneg [Fintype S] (T : ℕ) {ν_i ν_j : S → ℝ} {P_i P_j : Matrix S S ℝ}
    (hν_i : IsProbDist ν_i) (hν_j : IsProbDist ν_j)
    (hν_i_pos : ∀ α, 0 < ν_i α) (hν_j_pos : ∀ α, 0 < ν_j α)
    (hP_i : IsStochasticMatrix P_i) (hP_j : IsStochasticMatrix P_j)
    (hP_i_pos : ∀ α β, 0 < P_i α β) (hP_j_pos : ∀ α β, 0 < P_j α β) :
    0 ≤ trajectoryKL T ν_i ν_j P_i P_j :=
  finiteKL_nonneg (isProbDist_trajectoryProb hν_i hP_i) (isProbDist_trajectoryProb hν_j hP_j)
    (trajectoryProb_pos hν_i_pos hP_i_pos) (trajectoryProb_pos hν_j_pos hP_j_pos)

/-- Exponential negative trajectory KL factor with $\mathrm{e}^{-\infty} = 0$ when
$\mathbb{P}_i \not\ll \mathbb{P}_j$ (`\label{thm:1}`, line 491). -/
noncomputable def expNegTrajectoryKL [Fintype S] (T : ℕ) (ν_i ν_j : S → ℝ)
    (P_i P_j : Matrix S S ℝ) : ℝ :=
  expNegFiniteKL (trajectoryProb (T := T) ν_i P_i) (trajectoryProb (T := T) ν_j P_j)

lemma expNegTrajectoryKL_def [Fintype S] (T : ℕ) (ν_i ν_j : S → ℝ) (P_i P_j : Matrix S S ℝ) :
    expNegTrajectoryKL T ν_i ν_j P_i P_j =
      expNegFiniteKL (trajectoryProb (T := T) ν_i P_i) (trajectoryProb (T := T) ν_j P_j) := by rfl

theorem expNegTrajectoryKL_nonneg [Fintype S] (T : ℕ) (ν_i ν_j : S → ℝ)
    (P_i P_j : Matrix S S ℝ) : 0 ≤ expNegTrajectoryKL T ν_i ν_j P_i P_j :=
  expNegFiniteKL_nonneg _ _

end FiniteAndTrajectoryKL

/-! ### 2. Randomized Estimators and MAP Optimality -/

section RandomizedAndMAP

variable {κ Ω S : Type*} {T : ℕ}

/-- Misclassification probability $\mathbb{P}\{\hat{Z}(\bm{Y}) \ne Z\}$ for a deterministic
estimator $\hat{Z} : \Omega \to \kappa$ (`\label{thm:1}`, lines 486–491, 584). -/
def generalMisclassificationProb [Fintype κ] [Fintype Ω] [DecidableEq κ]
    (μ : κ → ℝ) (P : κ → Ω → ℝ) (ZHat : Ω → κ) : ℝ :=
  ∑ i : κ, ∑ y : Ω, if ZHat y ≠ i then μ i * P i y else 0

lemma generalMisclassificationProb_def [Fintype κ] [Fintype Ω] [DecidableEq κ]
    (μ : κ → ℝ) (P : κ → Ω → ℝ) (ZHat : Ω → κ) :
    generalMisclassificationProb μ P ZHat =
      ∑ i : κ, ∑ y : Ω, if ZHat y ≠ i then μ i * P i y else 0 := by rfl

/-- Misclassification probability for a deterministic estimator in the Markov chain mixture model
(`\label{thm:1}`, lines 486–492). -/
def misclassificationProb [Fintype κ] [Fintype S] [DecidableEq κ]
    (μ : κ → ℝ) (ν : κ → S → ℝ) (P : κ → Matrix S S ℝ)
    (ZHat : (Fin (T + 1) → S) → κ) : ℝ :=
  generalMisclassificationProb μ (fun i ↦ trajectoryProb (ν i) (P i)) ZHat

lemma misclassificationProb_def [Fintype κ] [Fintype S] [DecidableEq κ]
    (μ : κ → ℝ) (ν : κ → S → ℝ) (P : κ → Matrix S S ℝ)
    (ZHat : (Fin (T + 1) → S) → κ) :
    misclassificationProb μ ν P ZHat =
      generalMisclassificationProb μ (fun i ↦ trajectoryProb (ν i) (P i)) ZHat := by rfl

/-- Misclassification probability $\sum_{y, i} \mu(i) P_i(y)(1 - K(y, i))$ for a randomized
estimator $K : \Omega \to \kappa \to \mathbb{R}$ (`\label{thm:1}`, lines 486–487). -/
def generalRandomizedMisclassificationProb [Fintype κ] [Fintype Ω]
    (μ : κ → ℝ) (P : κ → Ω → ℝ) (K : Ω → κ → ℝ) : ℝ :=
  ∑ y : Ω, ∑ i : κ, μ i * P i y * (1 - K y i)

lemma generalRandomizedMisclassificationProb_def [Fintype κ] [Fintype Ω]
    (μ : κ → ℝ) (P : κ → Ω → ℝ) (K : Ω → κ → ℝ) :
    generalRandomizedMisclassificationProb μ P K =
      ∑ y : Ω, ∑ i : κ, μ i * P i y * (1 - K y i) := by rfl

/-- Off-diagonal sum form: when each `K y` is a probability distribution,
$1 - K(y, i) = \sum_{j \ne i} K(y, j)$. -/
theorem generalRandomizedMisclassificationProb_eq_sum_ne
    [Fintype κ] [Fintype Ω] [DecidableEq κ]
    (μ : κ → ℝ) (P : κ → Ω → ℝ) {K : Ω → κ → ℝ} (hK : ∀ y, IsProbDist (K y)) :
    generalRandomizedMisclassificationProb μ P K =
      ∑ y : Ω, ∑ i : κ, μ i * P i y * ∑ j ∈ Finset.univ.erase i, K y j := by
  rw [generalRandomizedMisclassificationProb_def]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun i _ ↦ by
    rw [Finset.sum_erase_eq_sub (mem_univ i), (hK y).sum_eq_one]

/-- Misclassification probability for a randomized estimator in the Markov chain mixture model
(`\label{thm:1}`, lines 486–492). -/
def randomizedMisclassificationProb [Fintype κ] [Fintype S]
    (μ : κ → ℝ) (ν : κ → S → ℝ) (P : κ → Matrix S S ℝ)
    (K : (Fin (T + 1) → S) → κ → ℝ) : ℝ :=
  generalRandomizedMisclassificationProb μ (fun i ↦ trajectoryProb (ν i) (P i)) K

lemma randomizedMisclassificationProb_def [Fintype κ] [Fintype S]
    (μ : κ → ℝ) (ν : κ → S → ℝ) (P : κ → Matrix S S ℝ)
    (K : (Fin (T + 1) → S) → κ → ℝ) :
    randomizedMisclassificationProb μ ν P K =
      generalRandomizedMisclassificationProb μ (fun i ↦ trajectoryProb (ν i) (P i)) K := by rfl

/-- Every deterministic estimator $\hat{Z}$ coincides with the point-mass randomized kernel
$K(y, j) = \mathds{1}\{\hat{Z}(y) = j\}$. -/
theorem generalMisclassificationProb_eq_randomized [Fintype κ] [Fintype Ω] [DecidableEq κ]
    (μ : κ → ℝ) (P : κ → Ω → ℝ) (ZHat : Ω → κ) :
    generalMisclassificationProb μ P ZHat =
      generalRandomizedMisclassificationProb μ P (fun y j ↦ if ZHat y = j then 1 else 0) := by
  rw [generalMisclassificationProb_def, generalRandomizedMisclassificationProb_def, sum_comm]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun i _ ↦ by by_cases h : ZHat y = i <;> simp [h]

private lemma generalMisclassificationProb_eq_sum_sub [Fintype κ] [Fintype Ω] [DecidableEq κ]
    (μ : κ → ℝ) (P : κ → Ω → ℝ) (ZHat : Ω → κ) :
    generalMisclassificationProb μ P ZHat =
      ∑ y : Ω, (bayesMarginalDensity μ P y - bayesDiscriminant μ P (ZHat y) y) := by
  rw [generalMisclassificationProb_def, sum_comm]; refine sum_congr rfl fun y _ ↦ ?_
  rw [bayesMarginalDensity_apply, ← Finset.sum_erase_eq_sub (mem_univ (ZHat y)),
    ← Finset.sum_filter]
  exact sum_congr (by ext i; simp [ne_comm]) fun _ _ ↦ rfl

/-- Exact misclassification probability of the MAP classifier `mapClassify μ P` (`\label{thm:1}`,
lines 511–518). -/
theorem map_misclassificationProb_eq {k : ℕ} [NeZero k] [Fintype Ω]
    (μ : Fin k → ℝ) (P : Fin k → Ω → ℝ) :
    generalMisclassificationProb μ P (mapClassify μ P) =
      ∑ y : Ω, (bayesMarginalDensity μ P y -
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ bayesDiscriminant μ P i y)) := by
  rw [generalMisclassificationProb_eq_sum_sub]
  exact sum_congr rfl fun y _ ↦ by rw [bayesDiscriminant_mapClassify_eq_sup']

/-- **Optimality of the MAP classifier** (`\label{thm:1}`, lines 511–518): `mapClassify μ P`
minimizes misclassification probability over all randomized estimators $K$. -/
theorem map_misclassificationProb_le_randomized {k : ℕ} [NeZero k] [Fintype Ω]
    (μ : Fin k → ℝ) (P : Fin k → Ω → ℝ) {K : Ω → Fin k → ℝ} (hK : ∀ y, IsProbDist (K y)) :
    generalMisclassificationProb μ P (mapClassify μ P) ≤
      generalRandomizedMisclassificationProb μ P K := by
  rw [map_misclassificationProb_eq, generalRandomizedMisclassificationProb_def]
  refine sum_le_sum fun y _ ↦ ?_
  have hrew : (∑ i : Fin k, μ i * P i y * (1 - K y i)) =
      bayesMarginalDensity μ P y - ∑ i : Fin k, bayesDiscriminant μ P i y * K y i := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib, bayesMarginalDensity_apply,
      bayesDiscriminant_apply]
  rw [hrew, sub_le_sub_iff_left]
  calc (∑ i : Fin k, bayesDiscriminant μ P i y * K y i)
      ≤ ∑ i : Fin k,
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ bayesDiscriminant μ P j y) * K y i :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun j ↦ bayesDiscriminant μ P j y) (mem_univ i)) ((hK y).nonneg i)
    _ = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ bayesDiscriminant μ P j y) := by
        rw [← mul_sum, (hK y).sum_eq_one, mul_one]

end RandomizedAndMAP

/-! ### 3. Unrestricted Proof of Theorem 1 (Misclassification Error Lower Bound) -/

section MisclassificationBound

variable {κ Ω S : Type*} {T : ℕ}

/-- Whenever $\mathbb{P}(y) > 0$, the Bayes posterior is a probability distribution on $\kappa$. -/
theorem isProbDist_bayesPosterior [Fintype κ] {μ : κ → ℝ} {P : κ → Ω → ℝ} {y : Ω}
    (hμ : ∀ i, 0 ≤ μ i) (hP : ∀ i, 0 ≤ P i y) (hmarg : 0 < bayesMarginalDensity μ P y) :
    IsProbDist (fun i ↦ bayesPosterior μ P i y) :=
  ⟨fun i ↦ div_nonneg (mul_nonneg (hμ i) (hP i)) hmarg.le, sum_bayesPosterior_eq_one hmarg.ne'⟩

/-- Conditional misclassification identity (`\label{thm:1}`, lines 516–518, 533–534). -/
theorem generalMisclassificationProb_eq_sum_one_sub_bayesPosterior
    [Fintype κ] [Fintype Ω] [DecidableEq κ]
    {μ : κ → ℝ} {P : κ → Ω → ℝ} (hmarg : ∀ y, 0 < bayesMarginalDensity μ P y) (ZHat : Ω → κ) :
    generalMisclassificationProb μ P ZHat =
      ∑ y : Ω, bayesMarginalDensity μ P y * (1 - bayesPosterior μ P (ZHat y) y) := by
  rw [generalMisclassificationProb_eq_sum_sub]
  exact sum_congr rfl fun y _ ↦ by
    rw [bayesPosterior_apply, mul_sub, mul_one, mul_div_cancel₀ _ (hmarg y).ne']

theorem half_mul_one_sub_sq_le_one_sub (α : ℝ) : (1 - α ^ 2) / 2 ≤ 1 - α := by
  linarith [sq_nonneg (1 - α)]

/-- Simplex quadratic lower bound (`\label{thm:1}`, lines 520–528). -/
theorem half_sum_mul_one_sub_le_one_sub [Fintype κ] {q : κ → ℝ} (hq : IsProbDist q) (z : κ) :
    (1 / 2 : ℝ) * (∑ i : κ, q i * (1 - q i)) ≤ 1 - q z := by
  have hsq : (∑ i : κ, q i * (1 - q i)) = 1 - ∑ i : κ, q i ^ 2 := by
    simp_rw [show ∀ i : κ, q i * (1 - q i) = q i - q i ^ 2 from fun _ ↦ by ring]
    rw [sum_sub_distrib, hq.sum_eq_one]
  linarith [single_le_sum (fun i _ ↦ sq_nonneg (q i)) (mem_univ z),
    half_mul_one_sub_sq_le_one_sub (q z)]

/-- Randomized simplex quadratic lower bound. -/
theorem half_sum_mul_one_sub_le_sum_mul_one_sub [Fintype κ] {q r : κ → ℝ}
    (hq : IsProbDist q) (hr : IsProbDist r) :
    (1 / 2 : ℝ) * (∑ i : κ, q i * (1 - q i)) ≤ ∑ i : κ, q i * (1 - r i) := by
  have havg : (∑ z : κ, r z * ((1 / 2 : ℝ) * ∑ i : κ, q i * (1 - q i))) ≤
      ∑ z : κ, r z * (1 - q z) := sum_le_sum fun z _ ↦
    mul_le_mul_of_nonneg_left (half_sum_mul_one_sub_le_one_sub hq z) (hr.nonneg z)
  rw [← sum_mul, hr.sum_eq_one, one_mul] at havg
  have hrhs : (∑ z : κ, r z * (1 - q z)) = ∑ i : κ, q i * (1 - r i) := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib, hr.sum_eq_one, hq.sum_eq_one]
    congr 1; exact sum_congr rfl fun i _ ↦ mul_comm (r i) (q i)
  rwa [hrhs] at havg

/-- Equation (6) (`\label{eq:formula}`, lines 530–538) for randomized estimators without
positive-marginal assumptions. -/
theorem half_sum_cond_err_le_generalRandomizedMisclassificationProb
    [Fintype κ] [Fintype Ω] {μ : κ → ℝ} {P : κ → Ω → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hP : ∀ i y, 0 ≤ P i y)
    {K : Ω → κ → ℝ} (hK : ∀ y, IsProbDist (K y)) :
    (1 / 2 : ℝ) * (∑ i : κ, μ i * ∑ y : Ω, P i y * (1 - bayesPosterior μ P i y)) ≤
      generalRandomizedMisclassificationProb μ P K := by
  rw [generalRandomizedMisclassificationProb_def, show (1 / 2 : ℝ) *
      (∑ i : κ, μ i * ∑ y : Ω, P i y * (1 - bayesPosterior μ P i y)) =
      ∑ y : Ω, (1 / 2 : ℝ) * ∑ i : κ, μ i * P i y * (1 - bayesPosterior μ P i y) by
    simp_rw [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring]
  refine sum_le_sum fun y _ ↦ ?_
  have hm0 : 0 ≤ bayesMarginalDensity μ P y := by
    rw [bayesMarginalDensity_apply]; exact sum_nonneg fun i _ ↦ mul_nonneg (hμ i) (hP i y)
  rcases eq_or_lt_of_le hm0 with h0 | hmpos
  · have hz : ∀ i : κ, μ i * P i y = 0 := fun i ↦
      (sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hμ j) (hP j y)).mp
        (by simpa [bayesMarginalDensity_apply, bayesDiscriminant_apply] using h0.symm)
        i (mem_univ i)
    simp [hz]
  · have hp : ∀ i : κ, bayesMarginalDensity μ P y * bayesPosterior μ P i y = μ i * P i y :=
      fun i ↦ by rw [bayesPosterior_apply, bayesDiscriminant_apply, mul_div_cancel₀ _ hmpos.ne']
    rw [show (1 / 2 : ℝ) * (∑ i : κ, μ i * P i y * (1 - bayesPosterior μ P i y)) =
        bayesMarginalDensity μ P y * ((1 / 2 : ℝ) *
          ∑ i : κ, bayesPosterior μ P i y * (1 - bayesPosterior μ P i y)) by
        simp_rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by rw [← hp i]; ring,
      show (∑ i : κ, μ i * P i y * (1 - K y i)) =
        bayesMarginalDensity μ P y * ∑ i : κ, bayesPosterior μ P i y * (1 - K y i) by
        rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by rw [← hp i]; ring]
    exact mul_le_mul_of_nonneg_left (half_sum_mul_one_sub_le_sum_mul_one_sub
      (isProbDist_bayesPosterior hμ (fun i ↦ hP i y) hmpos) (hK y)) hmpos.le

/-- Equation (6) for deterministic estimators without positive-marginal
assumptions. -/
theorem half_sum_cond_err_le_generalMisclassificationProb
    [Fintype κ] [Fintype Ω] [DecidableEq κ] {μ : κ → ℝ} {P : κ → Ω → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hP : ∀ i y, 0 ≤ P i y) (ZHat : Ω → κ) :
    (1 / 2 : ℝ) * (∑ i : κ, μ i * ∑ y : Ω, P i y * (1 - bayesPosterior μ P i y)) ≤
      generalMisclassificationProb μ P ZHat := by
  rw [generalMisclassificationProb_eq_randomized]
  exact half_sum_cond_err_le_generalRandomizedMisclassificationProb hμ hP fun y ↦ by
    simpa [eq_comm] using isProbDist_ite_eq (ZHat y)

/-- Equation (6) for Markov chain mixtures without positive-marginal
assumptions. -/
theorem half_sum_cond_err_le_misclassificationProb
    [Fintype κ] [Fintype S] [DecidableEq κ]
    {μ : κ → ℝ} {ν : κ → S → ℝ} {P : κ → Matrix S S ℝ}
    (hμ : IsProbDist μ) (hν : ∀ i, IsProbDist (ν i)) (hP : ∀ i, IsStochasticMatrix (P i))
    (ZHat : (Fin (T + 1) → S) → κ) :
    (1 / 2 : ℝ) * (∑ i : κ, μ i * ∑ Y : Fin (T + 1) → S,
        trajectoryProb (ν i) (P i) Y * (1 - posteriorLabelProb μ ν P i Y)) ≤
      misclassificationProb μ ν P ZHat := by
  simp_rw [posteriorLabelProb_eq_bayesPosterior, misclassificationProb_def]
  exact half_sum_cond_err_le_generalMisclassificationProb hμ.nonneg
    (fun i Y ↦ trajectoryProb_nonneg (hν i) (hP i) Y) ZHat

/-- Pairwise posterior complement lower bound (`\label{thm:1}`, lines 543–549). -/
theorem pairwise_ratio_le_one_sub_bayesPosterior [Fintype κ]
    {μ : κ → ℝ} {P : κ → Ω → ℝ} {i j : κ} {y : Ω}
    (hij : j ≠ i) (hμ : ∀ l, 0 ≤ μ l) (hP : ∀ l, 0 ≤ P l y)
    (hpos : 0 < μ i * P i y + μ j * P j y) :
    (μ j * P j y) / (μ i * P i y + μ j * P j y) ≤ 1 - bayesPosterior μ P i y := by
  classical
  have hle_M : μ i * P i y + μ j * P j y ≤ bayesMarginalDensity μ P y := by
    rw [show μ i * P i y + μ j * P j y = ∑ l ∈ ({i, j} : Finset κ), bayesDiscriminant μ P l y by
      rw [sum_pair hij.symm, bayesDiscriminant_apply, bayesDiscriminant_apply],
      bayesMarginalDensity_apply]
    exact sum_le_univ_sum_of_nonneg fun l ↦ mul_nonneg (hμ l) (hP l)
  have hdiv := div_le_div_of_nonneg_left (mul_nonneg (hμ i) (hP i)) hpos hle_M
  rw [bayesPosterior_apply, bayesDiscriminant_apply,
    show (μ j * P j y) / (μ i * P i y + μ j * P j y) =
      1 - (μ i * P i y) / (μ i * P i y + μ j * P j y) by
      rw [one_sub_div hpos.ne', add_sub_cancel_left]]
  linarith

private lemma one_sub_bayesPosterior_nonneg [Fintype κ]
    {μ : κ → ℝ} {P : κ → Ω → ℝ} {i : κ} {y : Ω}
    (hμ : ∀ l, 0 ≤ μ l) (hP : ∀ l, 0 ≤ P l y) : 0 ≤ 1 - bayesPosterior μ P i y := by
  have hm : 0 ≤ bayesMarginalDensity μ P y := by
    rw [bayesMarginalDensity_apply]; exact sum_nonneg fun l _ ↦ mul_nonneg (hμ l) (hP l)
  rcases eq_or_lt_of_le hm with h0 | hp
  · rw [bayesPosterior_apply, ← h0, div_zero, sub_zero]; exact zero_le_one
  · rw [bayesPosterior_apply, sub_nonneg, div_le_one hp, bayesMarginalDensity_apply]
    exact single_le_sum (fun l _ ↦ mul_nonneg (hμ l) (hP l)) (mem_univ i)

theorem sum_mul_ratio_eq_one [Fintype Ω] {P_i P_j : Ω → ℝ}
    (hPi_pos : ∀ y, 0 < P_i y) (hPj : IsProbDist P_j) :
    (∑ y : Ω, P_i y * (P_j y / P_i y)) = 1 := by
  simp_rw [fun y ↦ mul_div_cancel₀ (P_j y) (hPi_pos y).ne']; exact hPj.sum_eq_one

/-- Second log-Jensen step in Theorem 1 under $P_i \ll P_j$ (`\label{thm:1}`, lines 564–574). -/
theorem sum_mul_log_add_ratio_le_log_div_add_one [Fintype Ω]
    {μ_i μ_j : ℝ} {P_i P_j : Ω → ℝ} (hμi : 0 < μ_i) (hμj : 0 < μ_j)
    (hPi : IsProbDist P_i) (hPj : IsProbDist P_j) (hac : ∀ y, 0 < P_i y → 0 < P_j y) :
    (∑ y : Ω, P_i y * Real.log (μ_i / μ_j + P_j y / P_i y)) ≤ Real.log (μ_i / μ_j + 1) := by
  have hj := sum_mul_log_le_log_sum_mul_of_pos hPi
    (fun y hy ↦ add_pos (div_pos hμi hμj) (div_pos (hac y hy) hy))
  obtain ⟨y₀, hy₀⟩ := hPi.exists_pos
  have hpos : 0 < ∑ y : Ω, P_i y * (μ_i / μ_j + P_j y / P_i y) :=
    sum_pos' (fun y _ ↦ (eq_or_lt_of_le (hPi.nonneg y)).elim (fun h ↦ by simp [← h])
      (fun hp ↦ mul_nonneg hp.le (add_pos (div_pos hμi hμj) (div_pos (hac y hp) hp)).le))
      ⟨y₀, mem_univ y₀, mul_pos hy₀ (add_pos (div_pos hμi hμj) (div_pos (hac y₀ hy₀) hy₀))⟩
  have hle : (∑ y : Ω, P_i y * (μ_i / μ_j + P_j y / P_i y)) ≤ μ_i / μ_j + 1 := by
    simp_rw [mul_add]; rw [sum_add_distrib, ← sum_mul, hPi.sum_eq_one, one_mul, add_le_add_iff_left,
      ← hPj.sum_eq_one]
    exact sum_le_sum fun y _ ↦ by
      by_cases h0 : P_i y = 0
      · simp [h0, hPj.nonneg y]
      · rw [mul_div_cancel₀ (P_j y) h0]
  exact le_trans hj (Real.log_le_log hpos hle)

/-- Pairwise KL lower bound on conditional error given $Z = i$ under $P_i \ll P_j$
(`\label{thm:1}`, lines 550–579). -/
theorem exp_neg_finiteKL_div_le_cond_err [Fintype κ] [Fintype Ω]
    {μ : κ → ℝ} {P : κ → Ω → ℝ} {i j : κ} (hij : j ≠ i)
    (hμ_nonneg : ∀ l, 0 ≤ μ l) (hP_nonneg : ∀ l y, 0 ≤ P l y)
    (hμi : 0 < μ i) (hμj : 0 < μ j) (hPi : IsProbDist (P i)) (hPj : IsProbDist (P j))
    (hac : ∀ y, 0 < P i y → 0 < P j y) :
    Real.exp (-finiteKL (P i) (P j)) / (μ i / μ j + 1) ≤
      ∑ y : Ω, P i y * (1 - bayesPosterior μ P i y) := by
  set g : Ω → ℝ := fun y ↦ (μ j * P j y) / (μ i * P i y + μ j * P j y)
  have hg_pos : ∀ y, 0 < P i y → 0 < g y := fun y hy ↦
    div_pos (mul_pos hμj (hac y hy)) (add_pos (mul_pos hμi hy) (mul_pos hμj (hac y hy)))
  have hg_le : (∑ y : Ω, P i y * g y) ≤ ∑ y : Ω, P i y * (1 - bayesPosterior μ P i y) :=
    sum_le_sum fun y _ ↦ (eq_or_lt_of_le (hPi.nonneg y)).elim (fun h ↦ by simp [← h]) fun hp ↦
      mul_le_mul_of_nonneg_left (pairwise_ratio_le_one_sub_bayesPosterior hij hμ_nonneg
        (fun l ↦ hP_nonneg l y) (add_pos (mul_pos hμi hp) (mul_pos hμj (hac y hp)))) hp.le
  obtain ⟨y₀, hy₀⟩ := hPi.exists_pos
  have hEg_pos : 0 < ∑ y : Ω, P i y * g y :=
    sum_pos' (fun y _ ↦ (eq_or_lt_of_le (hPi.nonneg y)).elim (fun h ↦ by simp [← h])
      (fun hp ↦ mul_nonneg hp.le (hg_pos y hp).le))
      ⟨y₀, mem_univ y₀, mul_pos hy₀ (hg_pos y₀ hy₀)⟩
  have hsum_log : (∑ y : Ω, P i y * Real.log (g y)) =
      -finiteKL (P i) (P j) - ∑ y : Ω, P i y * Real.log (μ i / μ j + P j y / P i y) := by
    rw [← sum_mul_log_inv_ratio_eq_neg_finiteKL_of_ac hPi.nonneg hac, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ ↦ (eq_or_lt_of_le (hPi.nonneg y)).elim (fun h ↦ by simp [← h])
      fun hp ↦ by
        have hgj : g y = (P j y / P i y) / (μ i / μ j + P j y / P i y) := by
          dsimp only [g]; have := hμj.ne'; have := hp.ne'; field_simp
        rw [hgj, Real.log_div (div_pos (hac y hp) hp).ne'
          (add_pos (div_pos hμi hμj) (div_pos (hac y hp) hp)).ne']; ring
  have hexp := Real.exp_le_exp.mpr (show -finiteKL (P i) (P j) - Real.log (μ i / μ j + 1) ≤
      Real.log (∑ y : Ω, P i y * g y) by
    linarith [sum_mul_log_le_log_sum_mul_of_pos hPi hg_pos, hsum_log,
      sum_mul_log_add_ratio_le_log_div_add_one hμi hμj hPi hPj hac])
  rw [Real.exp_sub, Real.exp_log (add_pos (div_pos hμi hμj) zero_lt_one), Real.exp_log hEg_pos]
    at hexp
  exact le_trans hexp hg_le

/-- Unrestricted prior-weighted pairwise KL lower bound requiring no strict positivity. -/
theorem expNegFiniteKL_mul_harmonicWeight_le_mul_cond_err
    [Fintype κ] [Fintype Ω] {μ : κ → ℝ} {P : κ → Ω → ℝ} {i j : κ} (hij : j ≠ i)
    (hμ_nonneg : ∀ l, 0 ≤ μ l) (hP_nonneg : ∀ l y, 0 ≤ P l y)
    (hPi : IsProbDist (P i)) (hPj : IsProbDist (P j)) :
    expNegFiniteKL (P i) (P j) * harmonicWeight (μ i) (μ j) ≤
      μ i * ∑ y : Ω, P i y * (1 - bayesPosterior μ P i y) := by
  have hRHS : 0 ≤ μ i * ∑ y : Ω, P i y * (1 - bayesPosterior μ P i y) :=
    mul_nonneg (hμ_nonneg i) (sum_nonneg fun y _ ↦ mul_nonneg (hPi.nonneg y)
      (one_sub_bayesPosterior_nonneg hμ_nonneg fun l ↦ hP_nonneg l y))
  rcases eq_or_lt_of_le (hμ_nonneg i) with hμi0 | hμi
  · simp [← hμi0]
  · rcases eq_or_lt_of_le (hμ_nonneg j) with hμj0 | hμj
    · rw [← hμj0, harmonicWeight_zero_right, mul_zero]; exact hRHS
    · by_cases hac : ∀ y, 0 < P i y → 0 < P j y
      · rw [expNegFiniteKL_of_ac hac, show Real.exp (-finiteKL (P i) (P j)) *
            harmonicWeight (μ i) (μ j) =
            μ i * (Real.exp (-finiteKL (P i) (P j)) / (μ i / μ j + 1)) by
          rw [harmonicWeight_def]; have := hμj.ne'; have := (add_pos hμi hμj).ne'; field_simp]
        exact mul_le_mul_of_nonneg_left
          (exp_neg_finiteKL_div_le_cond_err hij hμ_nonneg hP_nonneg hμi hμj hPi hPj hac) hμi.le
      · rw [expNegFiniteKL_of_not_ac hac, zero_mul]; exact hRHS

lemma erase_univ_nonempty [Fintype κ] [DecidableEq κ] [Nontrivial κ] (i : κ) :
    (Finset.univ.erase i).Nonempty := by
  obtain ⟨j, hj⟩ := exists_ne i; exact ⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩⟩

/-- **Unrestricted Theorem 1 for general finite mixtures and randomized estimators**
(`\label{thm:1}`, lines 484–497, 584), requiring zero strict positivity assumptions. -/
theorem misclassification_error_lower_bound_general_randomized
    [Fintype κ] [DecidableEq κ] [Nontrivial κ] [Fintype Ω]
    {μ : κ → ℝ} {P : κ → Ω → ℝ} {K : Ω → κ → ℝ}
    (hμ : IsProbDist μ) (hP : ∀ i, IsProbDist (P i)) (hK : ∀ y, IsProbDist (K y)) :
    (1 / 2 : ℝ) * (∑ i : κ, (Finset.univ.erase i).sup' (erase_univ_nonempty i)
        (fun j ↦ expNegFiniteKL (P i) (P j) * harmonicWeight (μ i) (μ j))) ≤
      generalRandomizedMisclassificationProb μ P K :=
  le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ Finset.sup'_le _ _ fun j hj ↦
      expNegFiniteKL_mul_harmonicWeight_le_mul_cond_err (mem_erase.mp hj).1
        hμ.nonneg (fun l y ↦ (hP l).nonneg y) (hP i) (hP j)) (by positivity))
    (half_sum_cond_err_le_generalRandomizedMisclassificationProb hμ.nonneg
      (fun i y ↦ (hP i).nonneg y) hK)

/-- **Unrestricted Theorem 1 for general finite mixtures and deterministic estimators**
(`\label{thm:1}`, lines 484–497, 584). -/
theorem misclassification_error_lower_bound_general
    [Fintype κ] [DecidableEq κ] [Nontrivial κ] [Fintype Ω]
    {μ : κ → ℝ} {P : κ → Ω → ℝ}
    (hμ : IsProbDist μ) (hP : ∀ i, IsProbDist (P i)) (ZHat : Ω → κ) :
    (1 / 2 : ℝ) * (∑ i : κ, (Finset.univ.erase i).sup' (erase_univ_nonempty i)
        (fun j ↦ expNegFiniteKL (P i) (P j) * harmonicWeight (μ i) (μ j))) ≤
      generalMisclassificationProb μ P ZHat := by
  rw [generalMisclassificationProb_eq_randomized]
  exact misclassification_error_lower_bound_general_randomized hμ hP fun y ↦ by
    simpa [eq_comm] using isProbDist_ite_eq (ZHat y)

/-- **Unrestricted Theorem 1 for Markov chain mixtures and randomized estimators**
(`\label{thm:1}`, lines 484–504), with zero strict positivity assumptions. -/
theorem misclassification_error_lower_bound_randomized
    [Fintype κ] [DecidableEq κ] [Nontrivial κ] [Fintype S]
    {μ : κ → ℝ} {ν : κ → S → ℝ} {P : κ → Matrix S S ℝ}
    {K : (Fin (T + 1) → S) → κ → ℝ}
    (hμ : IsProbDist μ) (hν : ∀ i, IsProbDist (ν i)) (hP : ∀ i, IsStochasticMatrix (P i))
    (hK : ∀ Y, IsProbDist (K Y)) :
    (1 / 2 : ℝ) * (∑ i : κ, (Finset.univ.erase i).sup' (erase_univ_nonempty i)
        (fun j ↦ expNegTrajectoryKL T (ν i) (ν j) (P i) (P j) * harmonicWeight (μ i) (μ j))) ≤
      randomizedMisclassificationProb μ ν P K :=
  misclassification_error_lower_bound_general_randomized hμ
    (fun i ↦ isProbDist_trajectoryProb (hν i) (hP i)) hK

/-- **Unrestricted Theorem 1 (Misclassification error bound for Markov chain mixture models)**
(`\label{thm:1}`, lines 484–504): zero strict positivity assumptions on $\mu, \nu_i, P_i$. -/
theorem misclassification_error_lower_bound
    [Fintype κ] [DecidableEq κ] [Nontrivial κ] [Fintype S]
    {μ : κ → ℝ} {ν : κ → S → ℝ} {P : κ → Matrix S S ℝ}
    (hμ : IsProbDist μ) (hν : ∀ i, IsProbDist (ν i)) (hP : ∀ i, IsStochasticMatrix (P i))
    (ZHat : (Fin (T + 1) → S) → κ) :
    (1 / 2 : ℝ) * (∑ i : κ, (Finset.univ.erase i).sup' (erase_univ_nonempty i)
        (fun j ↦ expNegTrajectoryKL T (ν i) (ν j) (P i) (P j) * harmonicWeight (μ i) (μ j))) ≤
      misclassificationProb μ ν P ZHat :=
  misclassification_error_lower_bound_general hμ
    (fun i ↦ isProbDist_trajectoryProb (hν i) (hP i)) ZHat

/-- Strictly positive display form of **Theorem 1** for general finite mixtures (lines 490–491). -/
theorem misclassification_error_lower_bound_general_of_pos
    [Fintype κ] [DecidableEq κ] [Nontrivial κ] [Fintype Ω]
    {μ : κ → ℝ} {P : κ → Ω → ℝ}
    (hμ : IsProbDist μ) (hμ_pos : ∀ i, 0 < μ i)
    (hP : ∀ i, IsProbDist (P i)) (hP_pos : ∀ i y, 0 < P i y) (ZHat : Ω → κ) :
    (1 / 2 : ℝ) * (∑ i : κ, (Finset.univ.erase i).sup' (erase_univ_nonempty i)
        (fun j ↦ Real.exp (-finiteKL (P i) (P j)) / ((μ i)⁻¹ + (μ j)⁻¹))) ≤
      generalMisclassificationProb μ P ZHat := by
  have heq : ∀ i j : κ, expNegFiniteKL (P i) (P j) * harmonicWeight (μ i) (μ j) =
      Real.exp (-finiteKL (P i) (P j)) / ((μ i)⁻¹ + (μ j)⁻¹) := fun i j ↦ by
    rw [expNegFiniteKL_of_ac (fun y _ ↦ hP_pos j y),
      harmonicWeight_eq_inv_add_inv (hμ_pos i) (hμ_pos j), div_eq_mul_inv]
  simpa only [heq] using misclassification_error_lower_bound_general hμ hP ZHat

/-- Strictly positive display form of **Theorem 1** for Markov chain mixtures (lines 484–504). -/
theorem misclassification_error_lower_bound_of_pos
    [Fintype κ] [DecidableEq κ] [Nontrivial κ] [Fintype S]
    {μ : κ → ℝ} {ν : κ → S → ℝ} {P : κ → Matrix S S ℝ}
    (hμ : IsProbDist μ) (hμ_pos : ∀ i, 0 < μ i)
    (hν : ∀ i, IsProbDist (ν i)) (hν_pos : ∀ i α, 0 < ν i α)
    (hP : ∀ i, IsStochasticMatrix (P i)) (hP_pos : ∀ i α β, 0 < P i α β)
    (ZHat : (Fin (T + 1) → S) → κ) :
    (1 / 2 : ℝ) * (∑ i : κ, (Finset.univ.erase i).sup' (erase_univ_nonempty i)
        (fun j ↦ Real.exp (-trajectoryKL T (ν i) (ν j) (P i) (P j)) /
          ((μ i)⁻¹ + (μ j)⁻¹))) ≤
      misclassificationProb μ ν P ZHat :=
  misclassification_error_lower_bound_general_of_pos hμ hμ_pos
    (fun i ↦ isProbDist_trajectoryProb (hν i) (hP i))
    (fun i ↦ trajectoryProb_pos (hν_pos i) (hP_pos i)) ZHat

end MisclassificationBound

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witnesses for Theorem 1 -/

section NonVacuityWitness

/-- Uniform 2-component mixture prior $\mu = (1/2, 1/2)$ on `Fin 2`. -/
noncomputable def witnessWeight : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Uniform 2-state initial distributions $\nu_i = (1/2, 1/2)$ on `Fin 2`. -/
noncomputable def witnessInit : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2

/-- Distinct strictly positive row-stochastic $2 \times 2$ transition matrices. -/
noncomputable def witnessTrans (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦
    if i = 0 then (if α = β then 3 / 4 else 1 / 4) else (if α = β then 1 / 4 else 3 / 4)

/-- 2-component transition matrices where component $0$ has absorbing state `0`
(`[[1, 0], [1/2, 1/2]]`) and component $1$ is strictly positive (`[[1/4, 3/4], [3/4, 1/4]]`). -/
noncomputable def witnessZeroTrans (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦
    if i = 0 then (if α = 0 then (if β = 0 then 1 else 0) else 1 / 2)
    else (if α = β then 1 / 4 else 3 / 4)

private lemma isProbDist_witnessWeight : IsProbDist witnessWeight :=
  ⟨fun _ ↦ by norm_num [witnessWeight], by norm_num [witnessWeight, Fin.sum_univ_two]⟩

private lemma isProbDist_witnessInit (i : Fin 2) : IsProbDist (witnessInit i) :=
  ⟨fun _ ↦ by norm_num [witnessInit], by norm_num [witnessInit, Fin.sum_univ_two]⟩

/-- Non-vacuity witness for strictly positive **Theorem 1** on
`(witnessWeight, witnessInit, witnessTrans)`. -/
theorem witness_misclassification_error_pos (T : ℕ)
    (ZHat : (Fin (T + 1) → Fin 2) → Fin 2) :
    0 < (1 / 2 : ℝ) * (∑ i : Fin 2, (Finset.univ.erase i).sup' (erase_univ_nonempty i)
        (fun j ↦ Real.exp (-trajectoryKL T (witnessInit i) (witnessInit j)
          (witnessTrans i) (witnessTrans j)) /
          ((witnessWeight i)⁻¹ + (witnessWeight j)⁻¹))) ∧
    (1 / 2 : ℝ) * (∑ i : Fin 2, (Finset.univ.erase i).sup' (erase_univ_nonempty i)
        (fun j ↦ Real.exp (-trajectoryKL T (witnessInit i) (witnessInit j)
          (witnessTrans i) (witnessTrans j)) /
          ((witnessWeight i)⁻¹ + (witnessWeight j)⁻¹))) ≤
      misclassificationProb witnessWeight witnessInit witnessTrans ZHat := by
  have hw : ∀ i : Fin 2, 0 < witnessWeight i := fun _ ↦ by norm_num [witnessWeight]
  have hst : ∀ i : Fin 2, IsStochasticMatrix (witnessTrans i) := fun i ↦
    ⟨fun α β ↦ by fin_cases i <;> fin_cases α <;> fin_cases β <;> norm_num [witnessTrans],
     fun α ↦ by fin_cases i <;> fin_cases α <;> norm_num [witnessTrans, Fin.sum_univ_two]⟩
  refine ⟨?_, misclassification_error_lower_bound_of_pos isProbDist_witnessWeight hw
    isProbDist_witnessInit (fun _ _ ↦ by norm_num [witnessInit]) hst
    (fun i α β ↦ by fin_cases i <;> fin_cases α <;> fin_cases β <;> norm_num [witnessTrans]) ZHat⟩
  refine mul_pos (by positivity) (sum_pos (fun i _ ↦ ?_) univ_nonempty)
  obtain ⟨j, hj⟩ := erase_univ_nonempty i
  exact lt_of_lt_of_le (div_pos (Real.exp_pos _)
      (add_pos (inv_pos.mpr (hw i)) (inv_pos.mpr (hw j))))
    (Finset.le_sup' (fun j ↦ Real.exp (-trajectoryKL T (witnessInit i) (witnessInit j)
      (witnessTrans i) (witnessTrans j)) / ((witnessWeight i)⁻¹ + (witnessWeight j)⁻¹)) hj)

/-- Non-vacuity witness for unrestricted **Theorem 1** where component $0$ has a zero transition
entry (`witnessZeroTrans 0 0 1 = 0`) and component $1$ is strictly positive, yielding a strictly
positive lower bound for every estimator $\hat{Z}$. -/
theorem witness_zero_entry_misclassification_error (T : ℕ)
    (ZHat : (Fin (T + 1) → Fin 2) → Fin 2) :
    witnessZeroTrans 0 0 1 = 0 ∧
    0 < (1 / 2 : ℝ) * (∑ i : Fin 2, (Finset.univ.erase i).sup' (erase_univ_nonempty i)
        (fun j ↦ expNegTrajectoryKL T (witnessInit i) (witnessInit j)
          (witnessZeroTrans i) (witnessZeroTrans j) *
          harmonicWeight (witnessWeight i) (witnessWeight j))) ∧
    (1 / 2 : ℝ) * (∑ i : Fin 2, (Finset.univ.erase i).sup' (erase_univ_nonempty i)
        (fun j ↦ expNegTrajectoryKL T (witnessInit i) (witnessInit j)
          (witnessZeroTrans i) (witnessZeroTrans j) *
          harmonicWeight (witnessWeight i) (witnessWeight j))) ≤
      misclassificationProb witnessWeight witnessInit witnessZeroTrans ZHat := by
  have hst : ∀ i : Fin 2, IsStochasticMatrix (witnessZeroTrans i) := fun i ↦
    ⟨fun α β ↦ by fin_cases i <;> fin_cases α <;> fin_cases β <;> norm_num [witnessZeroTrans],
     fun α ↦ by fin_cases i <;> fin_cases α <;> norm_num [witnessZeroTrans, Fin.sum_univ_two]⟩
  refine ⟨by norm_num [witnessZeroTrans], ?_,
    misclassification_error_lower_bound isProbDist_witnessWeight isProbDist_witnessInit hst ZHat⟩
  refine mul_pos (by positivity) (sum_pos' (fun i _ ↦ ?_) ⟨(0 : Fin 2), mem_univ 0, ?_⟩)
  · obtain ⟨j, hj⟩ := erase_univ_nonempty i
    exact le_trans (mul_nonneg (expNegTrajectoryKL_nonneg _ _ _ _ _)
      (harmonicWeight_nonneg (isProbDist_witnessWeight.nonneg i)
        (isProbDist_witnessWeight.nonneg j)))
      (Finset.le_sup' (fun j ↦ expNegTrajectoryKL T (witnessInit i) (witnessInit j)
        (witnessZeroTrans i) (witnessZeroTrans j) *
        harmonicWeight (witnessWeight i) (witnessWeight j)) hj)
  · have h1 : (1 : Fin 2) ∈ Finset.univ.erase (0 : Fin 2) := mem_erase.mpr ⟨by decide, mem_univ 1⟩
    have hac : ∀ Y : Fin (T + 1) → Fin 2,
        0 < trajectoryProb (witnessInit 0) (witnessZeroTrans 0) Y →
          0 < trajectoryProb (witnessInit 1) (witnessZeroTrans 1) Y := fun Y _ ↦
      trajectoryProb_pos (fun _ ↦ by norm_num [witnessInit])
        (fun α β ↦ by fin_cases α <;> fin_cases β <;> norm_num [witnessZeroTrans]) Y
    refine lt_of_lt_of_le ?_ (Finset.le_sup' (fun j ↦ expNegTrajectoryKL T (witnessInit 0)
      (witnessInit j) (witnessZeroTrans 0) (witnessZeroTrans j) *
      harmonicWeight (witnessWeight 0) (witnessWeight j)) h1)
    rw [expNegTrajectoryKL_def, expNegFiniteKL_of_ac hac]
    exact mul_pos (Real.exp_pos _)
      (harmonicWeight_pos (by norm_num [witnessWeight]) (by norm_num [witnessWeight]))

end NonVacuityWitness

end Papers.arxiv_2406_04653
