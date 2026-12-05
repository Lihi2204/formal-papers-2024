module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Bernardi, Alberto Lanconelli,
   Christopher S. A. Lauria, Berk Tan Perçin, "Non trivial optimal sampling rate for estimating
   a Lipschitz-continuous function in presence of mean-reverting Ornstein-Uhlenbeck noise",
   arXiv:2405.10795 (v1), https://arxiv.org/abs/2405.10795. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2405_10795.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Static Drift Comparison: Arithmetic Mean and Global Maximum Likelihood Estimator

Formalizes Section 3 and Sections 4.2–4.3 of `mean_reverting_OU.tex` (`arXiv:2405.10795v1`),
analyzing the static regime (`K = 0`, constant drift `mStar(t) = m₀`) under stationary
Ornstein-Uhlenbeck noise with parameters `θ > 0` and `σ > 0` under standard Lean axioms.

## Main declarations

- `arithmeticMeanEstimator`: sample arithmetic mean `(1 / N) ∑_{i=1}^N X_{i/N}`.
- `timeVaryingEstimator` & `timeVaryingEstimator_eq_arithmeticMean`: recursive scheme with
  time-varying learning rate `α_t = 1 / t` and its coincidence with the arithmetic mean.
- `arithmeticMeanMSE` & `mse_arithmeticMean_eq`: exact mean square error formula `\eqref{LLN}`
  of the arithmetic mean under stationary Ornstein-Uhlenbeck observations.
- `ouCovMatrix` & `ouPrecisionMatrix`: stationary Ornstein-Uhlenbeck covariance matrix `C` and
  its explicit tridiagonal inverse `A = C⁻¹`.
- `ouCovMatrix_mul_ouPrecisionMatrix` & `ouPrecisionMatrix_mul_ouCovMatrix`: verification that
  `C * A = 1` and `A * C = 1`.
- `sum_ouPrecisionMatrix` & `sum_ouPrecisionMatrix_pos`: closed-form entry sum of `A` and its
  strict positivity.
- `gaussianLikelihood`, `globalMLE`, `globalMLE_eq_argmax`, & `gaussianLikelihood_eq_max_iff`:
  multivariate Gaussian likelihood, global maximum likelihood estimator `\hat{M}`, and strict
  global optimality characterization.
- `globalMSEMLE` & `mse_globalMLE_eq`: exact mean square error formula `\eqref{MLE}` of the
  global maximum likelihood estimator.

## Source correspondence

- `mean_reverting_OU.tex` (`arXiv:2405.10795v1`), Section 3.1:
  equation `\eqref{LLN}` and time-varying learning rate `1 / t` remark; Section 3.2: global MLE
  likelihood maximization (lines 264–270) and equation `\eqref{MLE}`; Sections 4.2–4.3:
  derivations of `\eqref{LLN}` and `\eqref{MLE}` (lines 404–468).
-/

namespace Papers.arxiv_2405_10795

open MeasureTheory ProbabilityTheory Matrix

public section

/-! ### Section 3.1 & Section 4.2: Arithmetic Mean and Time-Varying Learning Rate -/

/-- Sample arithmetic mean `(1 / N) ∑_{i=1}^N X_{i/N}` of the discrete observations. -/
@[expose] noncomputable def arithmeticMeanEstimator {Ω : Type*} (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    ℝ :=
  (1 / (N : ℝ)) * ∑ i ∈ Finset.Icc 1 N, X i ω

/-- Unapplied function identity for `arithmeticMeanEstimator`. -/
theorem arithmeticMeanEstimator_def {Ω : Type*} (X : ℕ → Ω → ℝ) (N : ℕ) :
    arithmeticMeanEstimator X N = fun ω ↦ (1 / (N : ℝ)) * ∑ i ∈ Finset.Icc 1 N, X i ω :=
  rfl

/-- Pointwise evaluation of `arithmeticMeanEstimator`. -/
@[simp]
theorem arithmeticMeanEstimator_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    arithmeticMeanEstimator X N ω = (1 / (N : ℝ)) * ∑ i ∈ Finset.Icc 1 N, X i ω :=
  rfl

/-- Recursive estimation scheme `\hat{m}_1 = X_1` and
`\hat{m}_t = (1 - 1 / t) \hat{m}_{t-1} + (1 / t) X_t` using time-varying learning rate `1 / t`. -/
@[expose] noncomputable def timeVaryingEstimator {Ω : Type*} (X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | 1, ω => X 1 ω
  | t + 2, ω =>
      (1 - 1 / ((t + 2 : ℕ) : ℝ)) * timeVaryingEstimator X (t + 1) ω +
        (1 / ((t + 2 : ℕ) : ℝ)) * X (t + 2) ω

@[simp]
theorem timeVaryingEstimator_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    timeVaryingEstimator X 0 ω = 0 :=
  rfl

@[simp]
theorem timeVaryingEstimator_one {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    timeVaryingEstimator X 1 ω = X 1 ω :=
  rfl

theorem timeVaryingEstimator_succ_succ {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    timeVaryingEstimator X (t + 2) ω =
      (1 - 1 / ((t + 2 : ℕ) : ℝ)) * timeVaryingEstimator X (t + 1) ω +
        (1 / ((t + 2 : ℕ) : ℝ)) * X (t + 2) ω :=
  rfl

/-- For every `N ≥ 1`, the recursive scheme with time-varying learning rate `1 / t` coincides
with the sample arithmetic mean `(1 / N) ∑_{i=1}^N X_{i/N}`. -/
theorem timeVaryingEstimator_eq_arithmeticMean {Ω : Type*} (X : ℕ → Ω → ℝ) :
    ∀ {N : ℕ}, 1 ≤ N → ∀ ω : Ω,
      timeVaryingEstimator X N ω = arithmeticMeanEstimator X N ω
  | 0, hN, _ => by omega
  | 1, _, ω => by simp [arithmeticMeanEstimator]
  | t + 2, _, ω => by
      have ih := timeVaryingEstimator_eq_arithmeticMean X (N := t + 1) (by omega) ω
      rw [timeVaryingEstimator_succ_succ, ih, arithmeticMeanEstimator_apply,
        arithmeticMeanEstimator_apply]
      have hIcc : Finset.Icc 1 (t + 2) = insert (t + 2) (Finset.Icc 1 (t + 1)) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hNotMem : t + 2 ∉ Finset.Icc 1 (t + 1) := by simp
      rw [hIcc, Finset.sum_insert hNotMem]
      have ht1_ne : ((t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hCoeff :
          (1 - 1 / ((t + 2 : ℕ) : ℝ)) * (1 / ((t + 1 : ℕ) : ℝ)) =
            1 / ((t + 2 : ℕ) : ℝ) := by
        have hCast : ((t + 2 : ℕ) : ℝ) = ((t + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hCast]
        field_simp [ht1_ne]
        ring
      calc
        (1 - 1 / ((t + 2 : ℕ) : ℝ)) *
            ((1 / ((t + 1 : ℕ) : ℝ)) * ∑ i ∈ Finset.Icc 1 (t + 1), X i ω) +
          (1 / ((t + 2 : ℕ) : ℝ)) * X (t + 2) ω
          = ((1 - 1 / ((t + 2 : ℕ) : ℝ)) * (1 / ((t + 1 : ℕ) : ℝ))) *
              ∑ i ∈ Finset.Icc 1 (t + 1), X i ω +
            (1 / ((t + 2 : ℕ) : ℝ)) * X (t + 2) ω := by ring
        _ = (1 / ((t + 2 : ℕ) : ℝ)) * (X (t + 2) ω + ∑ i ∈ Finset.Icc 1 (t + 1), X i ω) := by
            rw [hCoeff]
            ring

/-- Closed-form mean square error `\eqref{LLN}` of the sample arithmetic mean for `N ≥ 1`
stationary Ornstein-Uhlenbeck observations with constant drift. -/
@[expose] noncomputable def arithmeticMeanMSE (θ σ : ℝ) (N : ℕ) : ℝ :=
  (1 / (N : ℝ) ^ 2) * (σ ^ 2 / (2 * θ)) *
    (((N : ℝ) * Real.exp (-(θ / N)) - (N : ℝ) * Real.exp (θ / N) + 2 - 2 * Real.exp (-θ)) /
      ((1 - Real.exp (θ / N)) * (1 - Real.exp (-(θ / N)))))

/-- Formula definition for `arithmeticMeanMSE`. -/
theorem arithmeticMeanMSE_def (θ σ : ℝ) (N : ℕ) :
    arithmeticMeanMSE θ σ N =
      (1 / (N : ℝ) ^ 2) * (σ ^ 2 / (2 * θ)) *
        (((N : ℝ) * Real.exp (-(θ / N)) - (N : ℝ) * Real.exp (θ / N) + 2 - 2 * Real.exp (-θ)) /
          ((1 - Real.exp (θ / N)) * (1 - Real.exp (-(θ / N))))) :=
  rfl

private lemma sum_Ico_r_pow_sub {r : ℝ} (hr : r ≠ 1) :
    ∀ n : ℕ, 1 ≤ n → ∑ j ∈ Finset.Ico 1 n, r ^ (n - j) = (r - r ^ n) / (1 - r)
  | 0, hn => by omega
  | 1, _ => by simp
  | n + 2, _ => by
      have ih := sum_Ico_r_pow_sub hr (n + 1) (by omega)
      have hIco : Finset.Ico 1 (n + 2) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hNotMem : n + 1 ∉ Finset.Ico 1 (n + 1) := by simp
      rw [hIco, Finset.sum_insert hNotMem]
      have hShift :
          ∑ j ∈ Finset.Ico 1 (n + 1), r ^ (n + 2 - j) =
            r * ∑ j ∈ Finset.Ico 1 (n + 1), r ^ (n + 1 - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_Ico] at hj
        have hExp : n + 2 - j = (n + 1 - j) + 1 := by omega
        rw [hExp, pow_succ']
      have hOne : n + 2 - (n + 1) = 1 := by omega
      have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
      rw [hOne, pow_one, hShift, ih, pow_succ']
      field_simp [h1r]
      ring

private lemma sum_Icc_r_pow {r : ℝ} (hr : r ≠ 1) :
    ∀ N : ℕ, ∑ i ∈ Finset.Icc 1 N, r ^ i = (r - r ^ (N + 1)) / (1 - r)
  | 0 => by simp
  | N + 1 => by
      have ih := sum_Icc_r_pow hr N
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hNotMem : N + 1 ∉ Finset.Icc 1 N := by simp
      have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
      rw [hIcc, Finset.sum_insert hNotMem, ih, pow_succ']
      field_simp [h1r]
      ring

private lemma double_sum_exp_abs_sub {θ : ℝ} (hθ : 0 < θ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
        Real.exp (-(θ / N) * |(i : ℝ) - (j : ℝ)|) =
      ((N : ℝ) * Real.exp (-(θ / N)) - (N : ℝ) * Real.exp (θ / N) + 2 - 2 * Real.exp (-θ)) /
        ((1 - Real.exp (θ / N)) * (1 - Real.exp (-(θ / N)))) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  set a : ℝ := θ / N
  have ha_pos : 0 < a := div_pos hθ hN_pos
  set r : ℝ := Real.exp (-a)
  set q : ℝ := Real.exp a
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_ne : r ≠ 1 := hr_lt_one.ne
  have hq_gt_one : 1 < q := Real.one_lt_exp_iff.mpr ha_pos
  have hq_ne : q ≠ 1 := hq_gt_one.ne'
  have hqr : q * r = 1 := by
    simp only [q, r, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hrN : r ^ N = Real.exp (-θ) := by
    simp only [r, a, ← Real.exp_nat_mul]
    congr 1
    field_simp [hN_ne]
  have hTerm : ∀ i j : ℕ, Real.exp (-a * |(i : ℝ) - (j : ℝ)|) =
      r ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
    intro i j
    simp only [r, ← Real.exp_nat_mul]
    congr 1
    have hAbs : ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℕ) : ℝ) = |(i : ℝ) - (j : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    rw [hAbs]
    ring
  simp_rw [hTerm]
  have hSplitRow : ∀ i ∈ Finset.Icc 1 N,
      ∑ j ∈ Finset.Icc 1 N, r ^ Int.natAbs ((i : ℤ) - (j : ℤ)) =
        1 + (∑ j ∈ Finset.Ico 1 i, r ^ (i - j)) +
          ∑ j ∈ Finset.Ioc i N, r ^ (j - i) := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    have hUnion : Finset.Icc 1 N = Finset.Ico 1 i ∪ ({i} ∪ Finset.Ioc i N) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton,
        Finset.mem_Ioc]
      omega
    have hDisj1 : Disjoint (Finset.Ico 1 i) ({i} ∪ Finset.Ioc i N) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioc] at hj1 hj2
      omega
    have hDisj2 : Disjoint ({i} : Finset ℕ) (Finset.Ioc i N) := by simp
    rw [hUnion, Finset.sum_union hDisj1, Finset.sum_union hDisj2, Finset.sum_singleton]
    have hDiag : r ^ Int.natAbs ((i : ℤ) - (i : ℤ)) = 1 := by simp
    have hLow : ∑ j ∈ Finset.Ico 1 i, r ^ Int.natAbs ((i : ℤ) - (j : ℤ)) =
        ∑ j ∈ Finset.Ico 1 i, r ^ (i - j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Ico] at hj
      congr 1
      omega
    have hHigh : ∑ j ∈ Finset.Ioc i N, r ^ Int.natAbs ((i : ℤ) - (j : ℤ)) =
        ∑ j ∈ Finset.Ioc i N, r ^ (j - i) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Ioc] at hj
      congr 1
      omega
    rw [hDiag, hLow, hHigh]
    ring
  rw [Finset.sum_congr rfl hSplitRow]
  simp_rw [Finset.sum_add_distrib]
  have hDiagSum : ∑ _i ∈ Finset.Icc 1 N, (1 : ℝ) = (N : ℝ) := by simp
  have hSwap :
      ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Ioc i N, r ^ (j - i) =
        ∑ j ∈ Finset.Icc 1 N, ∑ i ∈ Finset.Ico 1 j, r ^ (j - i) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_Ico] at hp ⊢
      omega
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico, Finset.mem_Ioc] at hp ⊢
      omega
    · intro p _; rfl
    · intro p _; rfl
    · intro p _; rfl
  rw [hDiagSum, hSwap]
  have hTri :
      ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Ico 1 i, r ^ (i - j) =
        ∑ i ∈ Finset.Icc 1 N, (r - r ^ i) / (1 - r) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi
    exact sum_Ico_r_pow_sub hr_ne i hi.1
  rw [hTri]
  have hTriEval :
      ∑ i ∈ Finset.Icc 1 N, (r - r ^ i) / (1 - r) =
        ((N : ℝ) * r - (r - r ^ (N + 1)) / (1 - r)) / (1 - r) := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
    simp only [Nat.add_sub_cancel, nsmul_eq_mul]
    rw [sum_Icc_r_pow hr_ne N]
    ring
  rw [hTriEval, pow_succ', ← hrN]
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr_ne.symm
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq_ne.symm
  field_simp [h1r, h1q]
  linear_combination (2 - 2 * r ^ N - (N : ℝ) * (1 - r)) * hqr

private lemma integrable_finset_sum_apply {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_apply {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_apply s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Exact mean square error `\eqref{LLN}` (Section 3.1 & Section 4.2) of the arithmetic mean
estimator for `N ≥ 1` stationary Ornstein-Uhlenbeck observations with constant drift `m₀`. -/
theorem mse_arithmeticMean_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ σ : ℝ} (hθ : 0 < θ) {N : ℕ} (hN : 1 ≤ N) (m₀ : ℝ)
    {X : ℕ → Ω → ℝ} (hOU : IsOrnsteinUhlenbeckSample P θ σ N (fun _ ↦ m₀) X) :
    ∫ ω, (arithmeticMeanEstimator X N ω - m₀) ^ 2 ∂P = arithmeticMeanMSE θ σ N := by
  have hOU' := (isOrnsteinUhlenbeckSample_iff P θ σ N (fun _ ↦ m₀) X).mp hOU
  have : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have h1 := hOU'.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
    have hMap := Measure.map_apply_of_aemeasurable h1.aemeasurable MeasurableSet.univ
    rw [h1.map_eq, measure_univ] at hMap
    simpa using hMap.symm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hDiff : ∀ ω : Ω,
      arithmeticMeanEstimator X N ω - m₀ =
        (1 / (N : ℝ)) * ∑ i ∈ Finset.Icc 1 N, (X i ω - m₀) := by
    intro ω
    rw [arithmeticMeanEstimator_apply, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
    simp only [Nat.add_sub_cancel, nsmul_eq_mul]
    field_simp [hN_ne]
  have hSq : ∀ ω : Ω,
      (arithmeticMeanEstimator X N ω - m₀) ^ 2 =
        (1 / (N : ℝ) ^ 2) * ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
          (X i ω - m₀) * (X j ω - m₀) := by
    intro ω
    rw [hDiff ω, mul_pow, one_div, inv_pow, ← one_div,
      sq (∑ i ∈ Finset.Icc 1 N, (X i ω - m₀)), Finset.sum_mul]
    congr 1
    simp_rw [Finset.mul_sum]
  have hIntPair : ∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N,
      Integrable (fun ω ↦ (X i ω - m₀) * (X j ω - m₀)) P := by
    intro i hi j hj
    have hXi : MemLp (fun ω ↦ X i ω - m₀) 2 P :=
      (memLp_two_of_isOrnsteinUhlenbeckSample hOU hi).sub (memLp_const m₀)
    have hXj : MemLp (fun ω ↦ X j ω - m₀) 2 P :=
      (memLp_two_of_isOrnsteinUhlenbeckSample hOU hj).sub (memLp_const m₀)
    exact hXi.integrable_mul hXj
  simp_rw [hSq]
  rw [integral_const_mul, integral_finset_sum_apply _ (fun i hi ↦
    integrable_finset_sum_apply _ (fun j hj ↦ hIntPair i hi j hj))]
  have hTerm : ∀ i ∈ Finset.Icc 1 N,
      ∫ ω, ∑ j ∈ Finset.Icc 1 N, (X i ω - m₀) * (X j ω - m₀) ∂P =
        ∑ j ∈ Finset.Icc 1 N,
          (σ ^ 2 / (2 * θ)) * Real.exp (-(θ / N) * |(i : ℝ) - (j : ℝ)|) := by
    intro i hi
    rw [integral_finset_sum_apply _ (fun j hj ↦ hIntPair i hi j hj)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hMeanI : P[X i] = m₀ := integral_of_isOrnsteinUhlenbeckSample hOU hi
    have hMeanJ : P[X j] = m₀ := integral_of_isOrnsteinUhlenbeckSample hOU hj
    have hCov : cov[X i, X j; P] =
        ∫ ω, (X i ω - m₀) * (X j ω - m₀) ∂P := by
      rw [covariance, hMeanI, hMeanJ]
    rw [← hCov, hOU'.2 i hi j hj]
  rw [Finset.sum_congr rfl hTerm]
  simp_rw [← Finset.mul_sum]
  rw [← mul_assoc, double_sum_exp_abs_sub hθ hN, arithmeticMeanMSE_def]

/-! ### Section 3.2 & Section 4.3: Covariance Matrix, Tridiagonal Inverse, and Global MLE -/

/-- Stationary Ornstein-Uhlenbeck covariance matrix `C = (c_{ij})_{1 ≤ i, j ≤ N}` with
`c_{ij} = (σ^2 / (2θ)) exp(-(θ / N) |i - j|)`. -/
@[expose] noncomputable def ouCovMatrix (θ σ : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦
    (σ ^ 2 / (2 * θ)) * Real.exp (-(θ / N) * |(i : ℝ) - (j : ℝ)|)

@[simp]
theorem ouCovMatrix_apply (θ σ : ℝ) (N : ℕ) (i j : Fin N) :
    ouCovMatrix θ σ N i j =
      (σ ^ 2 / (2 * θ)) * Real.exp (-(θ / N) * |(i : ℝ) - (j : ℝ)|) :=
  rfl

/-- Symmetry of the Ornstein-Uhlenbeck covariance matrix `ouCovMatrix`. -/
theorem isSymm_ouCovMatrix (θ σ : ℝ) (N : ℕ) : (ouCovMatrix θ σ N).IsSymm := by
  ext i j
  simp [ouCovMatrix, abs_sub_comm]

/-- Explicit tridiagonal precision matrix `A = C⁻¹` (equation in Section 4.3, line 449). -/
@[expose] noncomputable def ouPrecisionMatrix (θ σ : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  if N = 1 then
    Matrix.of fun _ _ ↦ 2 * θ / σ ^ 2
  else
    let r := Real.exp (-(θ / N))
    let s := (2 * θ) / (σ ^ 2 * (1 - Real.exp (-2 * (θ / N))))
    Matrix.of fun i j : Fin N ↦
      if i = j then
        if i.1 = 0 ∨ i.1 = N - 1 then s else s * (1 + r ^ 2)
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then
        s * (-r)
      else
        0

/-- Symmetry of the tridiagonal precision matrix `ouPrecisionMatrix`. -/
theorem isSymm_ouPrecisionMatrix (θ σ : ℝ) (N : ℕ) : (ouPrecisionMatrix θ σ N).IsSymm := by
  by_cases hN1 : N = 1
  · subst hN1
    ext i j
    fin_cases i
    fin_cases j
    rfl
  · ext i j
    simp only [transpose_apply, ouPrecisionMatrix, hN1, ↓reduceIte, of_apply]
    split_ifs <;> first | rfl | omega

private def tridiagKernel (r : ℝ) (N : ℕ) (i j : Fin N) : ℝ :=
  if i = j then
    if i.1 = 0 ∨ i.1 = N - 1 then 1 else 1 + r ^ 2
  else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then
    -r
  else
    0

private lemma tridiagKernel_symm (r : ℝ) (N : ℕ) (i j : Fin N) :
    tridiagKernel r N i j = tridiagKernel r N j i := by
  simp only [tridiagKernel]
  split_ifs <;> first | rfl | omega

private lemma tridiagKernel_eq_zero_of_dist_gt_one (r : ℝ) (N : ℕ) {i j : Fin N}
    (h1 : i ≠ j) (h2 : i.1 + 1 ≠ j.1) (h3 : j.1 + 1 ≠ i.1) :
    tridiagKernel r N i j = 0 := by
  simp [tridiagKernel, h1, h2, h3]

private lemma sum_tridiagKernel_mul (r : ℝ) {N : ℕ} (hN : 2 ≤ N) (f : Fin N → ℝ) (k : Fin N) :
    ∑ j : Fin N, tridiagKernel r N j k * f j =
      if hk0 : k.1 = 0 then
        f ⟨0, by omega⟩ - r * f ⟨1, by omega⟩
      else if hkL : k.1 = N - 1 then
        f ⟨N - 1, by omega⟩ - r * f ⟨N - 2, by omega⟩
      else
        (1 + r ^ 2) * f k - r * f ⟨k.1 - 1, by omega⟩ - r * f ⟨k.1 + 1, by omega⟩ := by
  by_cases hk0 : k.1 = 0
  · simp only [hk0, ↓reduceDIte]
    have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
    rw [hk_eq]
    let k1 : Fin N := ⟨1, by omega⟩
    have h01 : (⟨0, by omega⟩ : Fin N) ≠ k1 := by
      intro h
      have := congrArg Fin.val h
      simp [k1] at this
    have hRest : ∀ j ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin N)).erase k1,
        tridiagKernel r N j ⟨0, by omega⟩ * f j = 0 := by
      intro j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
      have hj0 : j ≠ ⟨0, by omega⟩ := hj.2
      have hj1 : j.1 ≠ 1 := fun h ↦ hj.1 (Fin.ext h)
      rw [tridiagKernel_eq_zero_of_dist_gt_one r N hj0 (by omega) (by omega), zero_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ k1⟩),
      Finset.sum_eq_zero hRest]
    have hK0 : tridiagKernel r N ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by simp [tridiagKernel]
    have hK1 : tridiagKernel r N k1 ⟨0, by omega⟩ = -r := by
      simp [tridiagKernel, k1, h01.symm]
    simp only [hK0, hK1, add_zero, one_mul, k1]
    ring
  · simp only [hk0, ↓reduceDIte]
    by_cases hkLast : k.1 = N - 1
    · simp only [hkLast, ↓reduceDIte]
      have hk_eq : k = ⟨N - 1, by omega⟩ := Fin.ext hkLast
      conv_lhs => rw [hk_eq]
      let kPrev : Fin N := ⟨N - 2, by omega⟩
      have hDiff : kPrev ≠ ⟨N - 1, by omega⟩ := by
        intro h
        have := congrArg Fin.val h
        simp [kPrev] at this
        omega
      have hRest : ∀ j ∈ (Finset.univ.erase (⟨N - 1, by omega⟩ : Fin N)).erase kPrev,
          tridiagKernel r N j ⟨N - 1, by omega⟩ * f j = 0 := by
        intro j hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
        have hjLast : j ≠ ⟨N - 1, by omega⟩ := hj.2
        have hjPrev : j.1 ≠ N - 2 := fun h ↦ hj.1 (Fin.ext h)
        rw [tridiagKernel_eq_zero_of_dist_gt_one r N hjLast (by omega) (by omega), zero_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨N - 1, by omega⟩ : Fin N)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hDiff, Finset.mem_univ kPrev⟩),
        Finset.sum_eq_zero hRest]
      have hKLast : tridiagKernel r N ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩ = 1 := by
        simp [tridiagKernel]
      have hKPrev : tridiagKernel r N kPrev ⟨N - 1, by omega⟩ = -r := by
        have hStep : kPrev.1 + 1 = N - 1 := by simp [kPrev]; omega
        simp [tridiagKernel, hDiff, hStep]
      simp only [hKLast, hKPrev, add_zero, one_mul, kPrev]
      ring
    · simp only [hkLast, ↓reduceDIte]
      have hk_lo : 1 ≤ k.1 := by omega
      have hk_hi : k.1 < N - 1 := by omega
      let kPrev : Fin N := ⟨k.1 - 1, by omega⟩
      let kNext : Fin N := ⟨k.1 + 1, by omega⟩
      have hPrev_ne : kPrev ≠ k := by
        intro h
        have := congrArg Fin.val h
        simp [kPrev] at this
        omega
      have hNext_ne : kNext ≠ k := by
        intro h
        have := congrArg Fin.val h
        simp [kNext] at this
      have hNext_ne_prev : kNext ≠ kPrev := by
        intro h
        have := congrArg Fin.val h
        simp [kPrev, kNext] at this
        omega
      have hRest : ∀ j ∈ ((Finset.univ.erase k).erase kPrev).erase kNext,
          tridiagKernel r N j k * f j = 0 := by
        intro j hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
        have hj0 : j ≠ k := hj.2.2
        have hj1 : j.1 ≠ k.1 - 1 := fun h ↦ hj.2.1 (Fin.ext h)
        have hj2 : j.1 ≠ k.1 + 1 := fun h ↦ hj.1 (Fin.ext h)
        rw [tridiagKernel_eq_zero_of_dist_gt_one r N hj0 (by omega) (by omega), zero_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hPrev_ne, Finset.mem_univ kPrev⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hNext_ne_prev,
          Finset.mem_erase.mpr ⟨hNext_ne, Finset.mem_univ kNext⟩⟩),
        Finset.sum_eq_zero hRest]
      have hKMid : tridiagKernel r N k k = 1 + r ^ 2 := by
        simp [tridiagKernel, hk0, hkLast]
      have hKPrev : tridiagKernel r N kPrev k = -r := by
        have hStep : kPrev.1 + 1 = k.1 := by simp [kPrev]; omega
        simp [tridiagKernel, hPrev_ne, hStep]
      have hKNext : tridiagKernel r N kNext k = -r := by
        have hStep : k.1 + 1 = kNext.1 := by simp [kNext]
        simp [tridiagKernel, hNext_ne, hStep]
      simp only [hKMid, hKPrev, hKNext, add_zero, kPrev, kNext]
      ring

private lemma sum_geom_tridiag_mul_col (r : ℝ) {N : ℕ} (hN : 2 ≤ N) (i k : Fin N) :
    ∑ j : Fin N, r ^ Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) * tridiagKernel r N j k =
      if i = k then 1 - r ^ 2 else 0 := by
  have hSwap :
      ∑ j : Fin N, r ^ Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) * tridiagKernel r N j k =
        ∑ j : Fin N, tridiagKernel r N j k * r ^ Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hSwap, sum_tridiagKernel_mul r hN]
  by_cases hk0 : k.1 = 0
  · simp only [hk0, ↓reduceDIte]
    by_cases hi0 : i = k
    · subst hi0
      simp [hk0]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0)]
      have hi_pos : 1 ≤ i.1 := by
        have : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext (h.trans hk0.symm))
        omega
      have hDist0 : Int.natAbs ((i.1 : ℤ) - 0) = i.1 := by omega
      have hDist1 : Int.natAbs ((i.1 : ℤ) - 1) = i.1 - 1 := by omega
      simp only [Nat.cast_zero, Nat.cast_one]
      rw [hDist0, hDist1]
      have hPow : r ^ i.1 = r ^ (i.1 - 1) * r := by
        conv_lhs => rw [show i.1 = (i.1 - 1) + 1 by omega, pow_succ]
      rw [hPow]
      ring
  · simp only [hk0, ↓reduceDIte]
    by_cases hkL : k.1 = N - 1
    · simp only [hkL, ↓reduceDIte]
      by_cases hiL : i = k
      · subst hiL
        have hD : Int.natAbs (((N - 1 : ℕ) : ℤ) - ((N - 2 : ℕ) : ℤ)) = 1 := by omega
        simp [hkL, hD]
        ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hiL)]
        have hi_lt : i.1 ≤ N - 2 := by
          have : i.1 ≠ N - 1 := fun h ↦ hiL (Fin.ext (h.trans hkL.symm))
          omega
        have hDist0 : Int.natAbs ((i.1 : ℤ) - ((N - 1 : ℕ) : ℤ)) = (N - 1) - i.1 := by omega
        have hDist1 : Int.natAbs ((i.1 : ℤ) - ((N - 2 : ℕ) : ℤ)) = (N - 2) - i.1 := by omega
        rw [hDist0, hDist1]
        have hPow : r ^ ((N - 1) - i.1) = r ^ ((N - 2) - i.1) * r := by
          conv_lhs => rw [show (N - 1) - i.1 = ((N - 2) - i.1) + 1 by omega, pow_succ]
        rw [hPow]
        ring
    · simp only [hkL, ↓reduceDIte]
      by_cases hik : i = k
      · subst hik
        have hD1 : Int.natAbs ((i.1 : ℤ) - ((i.1 - 1 : ℕ) : ℤ)) = 1 := by omega
        have hD2 : Int.natAbs ((i.1 : ℤ) - ((i.1 + 1 : ℕ) : ℤ)) = 1 := by omega
        simp only [↓reduceIte, sub_self, Int.natAbs_zero, pow_zero, mul_one, hD1, hD2, pow_one]
        ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hik)]
        have hik_val : i.1 ≠ k.1 := fun h ↦ hik (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hik_val with hilt | higt
        · have hD0 : Int.natAbs ((i.1 : ℤ) - (k.1 : ℤ)) = (k.1 - 1 - i.1) + 1 := by omega
          have hD1 : Int.natAbs ((i.1 : ℤ) - ((k.1 - 1 : ℕ) : ℤ)) = k.1 - 1 - i.1 := by omega
          have hD2 : Int.natAbs ((i.1 : ℤ) - ((k.1 + 1 : ℕ) : ℤ)) = (k.1 - 1 - i.1) + 2 := by omega
          rw [hD0, hD1, hD2]
          set d := k.1 - 1 - i.1
          have hP1 : r ^ (d + 1) = r ^ d * r := pow_succ r d
          have hP2 : r ^ (d + 2) = r ^ d * r ^ 2 := by
            rw [show d + 2 = (d + 1) + 1 by omega, pow_succ, hP1]
            ring
          rw [hP1, hP2]
          ring
        · have hD0 : Int.natAbs ((i.1 : ℤ) - (k.1 : ℤ)) = (i.1 - (k.1 + 1)) + 1 := by omega
          have hD1 : Int.natAbs ((i.1 : ℤ) - ((k.1 - 1 : ℕ) : ℤ)) = (i.1 - (k.1 + 1)) + 2 := by
            omega
          have hD2 : Int.natAbs ((i.1 : ℤ) - ((k.1 + 1 : ℕ) : ℤ)) = i.1 - (k.1 + 1) := by omega
          rw [hD0, hD1, hD2]
          set d := i.1 - (k.1 + 1)
          have hP1 : r ^ (d + 1) = r ^ d * r := pow_succ r d
          have hP2 : r ^ (d + 2) = r ^ d * r ^ 2 := by
            rw [show d + 2 = (d + 1) + 1 by omega, pow_succ, hP1]
            ring
          rw [hP1, hP2]
          ring

private lemma ouStepParams_props {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) {N : ℕ} (hN : 1 ≤ N) :
    let r : ℝ := Real.exp (-(θ / N))
    let s : ℝ := (2 * θ) / (σ ^ 2 * (1 - Real.exp (-2 * (θ / N))))
    r ^ 2 = Real.exp (-2 * (θ / N)) ∧ 0 < r ∧ r < 1 ∧ 0 < 1 - r ^ 2 ∧ 0 < s := by
  intro r s
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hr_sq : r ^ 2 = Real.exp (-2 * (θ / N)) := by
    simp only [r, ← Real.exp_nat_mul]
    ring_nf
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < θ / N := div_pos hθ hN_pos
    linarith)
  have hr_pos : 0 < r := Real.exp_pos _
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hs_pos : 0 < s := by
    simp only [s, ← hr_sq]
    positivity
  exact ⟨hr_sq, hr_pos, hr_lt_one, h1r2_pos, hs_pos⟩

/-- Right-inverse identity `C * A = 1` for the Ornstein-Uhlenbeck covariance matrix `C` and
tridiagonal precision matrix `A` (Section 4.3). -/
theorem ouCovMatrix_mul_ouPrecisionMatrix {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ)
    {N : ℕ} (hN : 1 ≤ N) :
    ouCovMatrix θ σ N * ouPrecisionMatrix θ σ N = 1 := by
  by_cases hN1 : N = 1
  · subst hN1
    ext i j
    fin_cases i
    fin_cases j
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, ouCovMatrix_apply, Fin.val_zero, sub_self, abs_zero, mul_zero,
      Real.exp_zero, mul_one, ouPrecisionMatrix, ↓reduceIte, of_apply, one_apply_eq]
    field_simp [hθ.ne', hσ.ne']
  · have hN2 : 2 ≤ N := by omega
    set r : ℝ := Real.exp (-(θ / N))
    set s : ℝ := (2 * θ) / (σ ^ 2 * (1 - Real.exp (-2 * (θ / N))))
    obtain ⟨(hr_sq : r ^ 2 = _), -, -, (h1r2_pos : 0 < 1 - r ^ 2), -⟩ :=
      ouStepParams_props hθ hσ hN
    have h1r2_ne : 1 - r ^ 2 ≠ 0 := h1r2_pos.ne'
    ext i k
    simp only [Matrix.mul_apply, ouCovMatrix_apply, ouPrecisionMatrix, hN1, ↓reduceIte, of_apply]
    have hCov : ∀ j : Fin N,
        (σ ^ 2 / (2 * θ)) * Real.exp (-(θ / N) * |(i : ℝ) - (j : ℝ)|) =
          (σ ^ 2 / (2 * θ)) * r ^ Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) := by
      intro j
      congr 1
      simp only [r, ← Real.exp_nat_mul]
      congr 1
      have hAbs : ((Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) : ℕ) : ℝ) = |(i : ℝ) - (j : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      rw [hAbs]
      ring
    have hPrec : ∀ j : Fin N,
        (if j = k then if j.1 = 0 ∨ j.1 = N - 1 then s else s * (1 + r ^ 2)
         else if j.1 + 1 = k.1 ∨ k.1 + 1 = j.1 then s * (-r) else 0) =
          s * tridiagKernel r N j k := by
      intro j
      simp only [tridiagKernel]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [hCov j, hPrec j]]
    have hFactor :
        ∑ j : Fin N, ((σ ^ 2 / (2 * θ)) * r ^ Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ))) *
            (s * tridiagKernel r N j k) =
          ((σ ^ 2 / (2 * θ)) * s) *
            ∑ j : Fin N, r ^ Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) * tridiagKernel r N j k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hFactor, sum_geom_tridiag_mul_col r hN2 i k]
    have hScale : (σ ^ 2 / (2 * θ)) * s * (1 - r ^ 2) = 1 := by
      simp only [s, ← hr_sq]
      field_simp [hθ.ne', hσ.ne', h1r2_ne]
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte, one_apply_eq]
      exact hScale
    · simp [hik, one_apply_ne hik]

/-- Left-inverse identity `A * C = 1` obtained by symmetry of `C` and `A`. -/
theorem ouPrecisionMatrix_mul_ouCovMatrix {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ)
    {N : ℕ} (hN : 1 ≤ N) :
    ouPrecisionMatrix θ σ N * ouCovMatrix θ σ N = 1 := by
  have hRight := ouCovMatrix_mul_ouPrecisionMatrix hθ hσ hN
  have hSymA : (ouPrecisionMatrix θ σ N)ᵀ = ouPrecisionMatrix θ σ N :=
    isSymm_ouPrecisionMatrix θ σ N
  have hSymC : (ouCovMatrix θ σ N)ᵀ = ouCovMatrix θ σ N :=
    isSymm_ouCovMatrix θ σ N
  calc
    ouPrecisionMatrix θ σ N * ouCovMatrix θ σ N
      = (ouPrecisionMatrix θ σ N)ᵀ * (ouCovMatrix θ σ N)ᵀ := by rw [hSymA, hSymC]
    _ = (ouCovMatrix θ σ N * ouPrecisionMatrix θ σ N)ᵀ := (Matrix.transpose_mul _ _).symm
    _ = (1 : Matrix (Fin N) (Fin N) ℝ)ᵀ := by rw [hRight]
    _ = 1 := Matrix.transpose_one

/-- `ouPrecisionMatrix` equals the matrix inverse of `ouCovMatrix`. -/
theorem ouPrecisionMatrix_eq_inv_ouCovMatrix {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ)
    {N : ℕ} (hN : 1 ≤ N) :
    ouPrecisionMatrix θ σ N = (ouCovMatrix θ σ N)⁻¹ :=
  (Matrix.inv_eq_right_inv (ouCovMatrix_mul_ouPrecisionMatrix hθ hσ hN)).symm

private lemma row_sum_tridiagKernel (r : ℝ) {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    ∑ j : Fin N, tridiagKernel r N i j =
      if i.1 = 0 ∨ i.1 = N - 1 then 1 - r else (1 - r) ^ 2 := by
  have h1 : ∑ j : Fin N, tridiagKernel r N i j =
      ∑ j : Fin N, tridiagKernel r N j i * (1 : ℝ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [tridiagKernel_symm]
  rw [h1, sum_tridiagKernel_mul r hN]
  by_cases hi0 : i.1 = 0
  · simp [hi0]
  · by_cases hiL : i.1 = N - 1
    · simp [hiL]
    · simp only [hi0, hiL, or_self, ↓reduceDIte, ↓reduceIte]
      ring

private lemma sum_tridiagKernel (r : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    ∑ i : Fin N, ∑ j : Fin N, tridiagKernel r N i j =
      2 * (1 - r) + ((N : ℝ) - 2) * (1 - r) ^ 2 := by
  simp_rw [row_sum_tridiagKernel r hN]
  let i0 : Fin N := ⟨0, by omega⟩
  let iLast : Fin N := ⟨N - 1, by omega⟩
  have hDiff : iLast ≠ i0 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, iLast] at this
    omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hDiff, Finset.mem_univ iLast⟩)]
  have h0 : (if i0.1 = 0 ∨ i0.1 = N - 1 then 1 - r else (1 - r) ^ 2) = 1 - r := by simp [i0]
  have hL : (if iLast.1 = 0 ∨ iLast.1 = N - 1 then 1 - r else (1 - r) ^ 2) = 1 - r := by
    simp [iLast]
  have hMid :
      ∑ i ∈ (Finset.univ.erase i0).erase iLast,
          (if i.1 = 0 ∨ i.1 = N - 1 then 1 - r else (1 - r) ^ 2) =
        ∑ _i ∈ (Finset.univ.erase i0).erase iLast, (1 - r) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
    have hi0 : i.1 ≠ 0 := fun h ↦ hi.2 (Fin.ext h)
    have hiL : i.1 ≠ N - 1 := fun h ↦ hi.1 (Fin.ext h)
    simp [hi0, hiL]
  rw [h0, hL, hMid, Finset.sum_const, nsmul_eq_mul]
  have hCard : ((Finset.univ.erase i0).erase iLast).card = N - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hDiff, Finset.mem_univ iLast⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin]
    omega
  have hCast : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := Nat.cast_sub hN
  rw [hCard, hCast]
  ring

/-- Closed-form sum of all entries of the tridiagonal precision matrix `A = C⁻¹`
(Section 4.3, line 463). -/
theorem sum_ouPrecisionMatrix {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ i : Fin N, ∑ j : Fin N, ouPrecisionMatrix θ σ N i j =
      (2 * θ / (σ ^ 2 * (1 - Real.exp (-2 * (θ / N))))) *
        ((N : ℝ) + ((N : ℝ) - 2) * Real.exp (-2 * (θ / N)) -
          2 * ((N : ℝ) - 1) * Real.exp (-(θ / N))) := by
  by_cases hN1 : N = 1
  · subst hN1
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      ouPrecisionMatrix, ↓reduceIte, of_apply, Nat.cast_one, div_one]
    have hExp_lt : Real.exp (-2 * θ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hDen : 1 - Real.exp (-2 * θ) ≠ 0 := sub_ne_zero.mpr hExp_lt.ne'
    have hAlg : (1 : ℝ) + (1 - 2) * Real.exp (-2 * θ) - 2 * (1 - 1) * Real.exp (-θ) =
        1 - Real.exp (-(θ * 2)) := by ring_nf
    rw [hAlg]
    have hDen' : 1 - Real.exp (-(θ * 2)) ≠ 0 := by
      convert hDen using 3
      ring
    have hDen'' : 1 - Real.exp (-(2 * θ)) ≠ 0 := by
      convert hDen using 3
      ring
    field_simp [hσ.ne', hDen']
  · have hN2 : 2 ≤ N := by omega
    set r : ℝ := Real.exp (-(θ / N))
    set s : ℝ := (2 * θ) / (σ ^ 2 * (1 - Real.exp (-2 * (θ / N))))
    have hr_sq : r ^ 2 = Real.exp (-2 * (θ / N)) := by
      simp only [r, ← Real.exp_nat_mul]
      ring_nf
    simp only [ouPrecisionMatrix, hN1, ↓reduceIte, of_apply]
    have hEntry : ∀ i j : Fin N,
        (if i = j then if i.1 = 0 ∨ i.1 = N - 1 then s else s * (1 + r ^ 2)
         else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then s * (-r) else 0) =
          s * tridiagKernel r N i j := by
      intro i j
      simp only [tridiagKernel]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hEntry i j]
    simp_rw [← Finset.mul_sum]
    rw [sum_tridiagKernel r hN2, ← hr_sq]
    ring

/-- Strict positivity of the total entry sum `∑_{i,j} a_{ij} > 0` of the precision matrix. -/
theorem sum_ouPrecisionMatrix_pos {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) {N : ℕ} (hN : 1 ≤ N) :
    0 < ∑ i : Fin N, ∑ j : Fin N, ouPrecisionMatrix θ σ N i j := by
  by_cases hN1 : N = 1
  · subst hN1
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      ouPrecisionMatrix, ↓reduceIte, of_apply]
    positivity
  · have hN2 : 2 ≤ N := by omega
    set r : ℝ := Real.exp (-(θ / N))
    set s : ℝ := (2 * θ) / (σ ^ 2 * (1 - Real.exp (-2 * (θ / N))))
    obtain ⟨(hr_sq : r ^ 2 = _), -, (hr_lt_one : r < 1), -, (hs_pos : 0 < s)⟩ :=
      ouStepParams_props hθ hσ hN
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
    rw [sum_ouPrecisionMatrix hθ hσ hN]
    have hRewrite :
        (2 * θ / (σ ^ 2 * (1 - Real.exp (-2 * (θ / N))))) *
          ((N : ℝ) + ((N : ℝ) - 2) * Real.exp (-2 * (θ / N)) -
            2 * ((N : ℝ) - 1) * Real.exp (-(θ / N))) =
          s * (2 * (1 - r) + ((N : ℝ) - 2) * (1 - r) ^ 2) := by
      simp only [s, r, ← hr_sq]
      ring
    rw [hRewrite]
    have hN2_real : (0 : ℝ) ≤ (N : ℝ) - 2 := by
      have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN2
      linarith
    have hQuadPos : 0 < 2 * (1 - r) + ((N : ℝ) - 2) * (1 - r) ^ 2 := by positivity
    exact mul_pos hs_pos hQuadPos

private lemma tridiagKernel_quad_form (r : ℝ) {N : ℕ} (hN : 2 ≤ N) (x : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, tridiagKernel r N i j * x i * x j =
      (1 - r ^ 2) * x ⟨0, by omega⟩ ^ 2 +
        ∑ k ∈ (Finset.range (N - 1)).attach,
          (x ⟨k.1 + 1, by have := Finset.mem_range.mp k.2; omega⟩ -
            r * x ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) ^ 2 := by
  let y : ℕ → ℝ := fun k ↦ if h : k < N then x ⟨k, h⟩ else 0
  have hy_fin : ∀ i : Fin N, x i = y i.1 := fun i ↦
    (dite_eq_left_iff.mpr (fun h ↦ absurd i.2 h)).symm
  have hy_nat : ∀ k : ℕ, (hk : k < N) → x ⟨k, hk⟩ = y k := fun k hk ↦
    (dite_eq_left_iff.mpr (fun h ↦ absurd hk h)).symm
  have hRow : ∀ i : Fin N,
      ∑ j : Fin N, tridiagKernel r N i j * x i * x j =
        (if i.1 = 0 ∨ i.1 = N - 1 then y i.1 ^ 2 else (1 + r ^ 2) * y i.1 ^ 2) -
          (if 0 < i.1 then r * y i.1 * y (i.1 - 1) else 0) -
          (if i.1 + 1 < N then r * y i.1 * y (i.1 + 1) else 0) := by
    intro i
    have hFactor : ∑ j : Fin N, tridiagKernel r N i j * x i * x j =
        x i * ∑ j : Fin N, tridiagKernel r N j i * x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [tridiagKernel_symm]
      ring
    rw [hFactor, sum_tridiagKernel_mul r hN]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceDIte, hy_fin i, hy_nat 0 (by omega), hy_nat 1 (by omega),
        true_or, ↓reduceIte, lt_self_iff_false, show (0 : ℕ) + 1 < N by omega]
      ring
    · simp only [hi0, ↓reduceDIte]
      by_cases hiL : i.1 = N - 1
      · simp only [hiL, ↓reduceDIte, hy_fin i, hy_nat (N - 1) (by omega),
          hy_nat (N - 2) (by omega), or_true, ↓reduceIte,
          show 0 < N - 1 by omega, show ¬ ((N - 1) + 1 < N) by omega,
          show (N - 1) - 1 = N - 2 by omega]
        ring
      · simp only [hiL, ↓reduceDIte, hy_fin i, hy_nat (i.1 - 1) (by omega),
          hy_nat (i.1 + 1) (by omega), false_or, ↓reduceIte,
          show 0 < i.1 by omega, show i.1 + 1 < N by omega]
        ring
  rw [Finset.sum_congr rfl fun i _ ↦ hRow i]
  simp_rw [Finset.sum_sub_distrib]
  have hDiag :
      ∑ i : Fin N, (if i.1 = 0 ∨ i.1 = N - 1 then y i.1 ^ 2 else (1 + r ^ 2) * y i.1 ^ 2) =
        (∑ k ∈ Finset.range N, y k ^ 2) +
          r ^ 2 * ∑ k ∈ Finset.Ioo 0 (N - 1), y k ^ 2 := by
    have hSplit : ∀ i : Fin N,
        (if i.1 = 0 ∨ i.1 = N - 1 then y i.1 ^ 2 else (1 + r ^ 2) * y i.1 ^ 2) =
          y i.1 ^ 2 + (if i.1 = 0 ∨ i.1 = N - 1 then 0 else r ^ 2 * y i.1 ^ 2) := by
      intro i
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun i _ ↦ hSplit i), Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_bij (fun (i : Fin N) _ ↦ i.1) ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.mem_range.mpr i.2
      · intro i₁ _ i₂ _ hEq
        exact Fin.ext hEq
      · intro k hk
        exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
      · intro _ _
        rfl
    · have hFilt :
          (∑ i : Fin N, if i.1 = 0 ∨ i.1 = N - 1 then 0 else r ^ 2 * y i.1 ^ 2) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ (i.1 = 0 ∨ i.1 = N - 1)),
              r ^ 2 * y i.1 ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> rfl
      rw [hFilt, Finset.mul_sum]
      refine Finset.sum_bij (fun (i : Fin N) _ ↦ i.1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_Ioo]
        omega
      · intro i₁ _ i₂ _ hEq
        exact Fin.ext hEq
      · intro k hk
        simp only [Finset.mem_Ioo] at hk
        refine ⟨⟨k, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro _ _
        simp
  have hSub :
      ∑ i : Fin N, (if 0 < i.1 then r * y i.1 * y (i.1 - 1) else 0) =
        ∑ k ∈ Finset.range (N - 1), r * y (k + 1) * y k := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun (i : Fin N) _ ↦ i.1 - 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_range]
      omega
    · intro i₁ hi₁ i₂ hi₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact Fin.ext (by omega)
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨⟨k + 1, by omega⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hBack : (i.1 - 1) + 1 = i.1 := by omega
      rw [hBack]
  have hSup :
      ∑ i : Fin N, (if i.1 + 1 < N then r * y i.1 * y (i.1 + 1) else 0) =
        ∑ k ∈ Finset.range (N - 1), r * y k * y (k + 1) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun (i : Fin N) _ ↦ i.1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_range]
      omega
    · intro i₁ _ i₂ _ hEq
      exact Fin.ext hEq
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨⟨k, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro _ _
      rfl
  rw [hDiag, hSub, hSup, hy_nat 0 (by omega)]
  have hRhsNat :
      ∑ k ∈ (Finset.range (N - 1)).attach,
          (x ⟨k.1 + 1, by have := Finset.mem_range.mp k.2; omega⟩ -
            r * x ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) ^ 2 =
        ∑ k ∈ Finset.range (N - 1), (y (k + 1) - r * y k) ^ 2 := by
    have hEq :
        ∑ k ∈ (Finset.range (N - 1)).attach,
            (x ⟨k.1 + 1, by have := Finset.mem_range.mp k.2; omega⟩ -
              r * x ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) ^ 2 =
          ∑ k ∈ (Finset.range (N - 1)).attach, (y (k.1 + 1) - r * y k.1) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk := Finset.mem_range.mp k.2
      rw [hy_nat (k.1 + 1) (by omega), hy_nat k.1 (by omega)]
    rw [hEq, Finset.sum_attach (Finset.range (N - 1)) (fun k ↦ (y (k + 1) - r * y k) ^ 2)]
  rw [hRhsNat]
  have hExpand :
      ∑ k ∈ Finset.range (N - 1), (y (k + 1) - r * y k) ^ 2 =
        (∑ k ∈ Finset.range (N - 1), y (k + 1) ^ 2) +
          (r ^ 2 * ∑ k ∈ Finset.range (N - 1), y k ^ 2) -
          (∑ k ∈ Finset.range (N - 1), r * y (k + 1) * y k) -
          (∑ k ∈ Finset.range (N - 1), r * y k * y (k + 1)) := by
    have hTerm : ∀ k ∈ Finset.range (N - 1),
        (y (k + 1) - r * y k) ^ 2 =
          y (k + 1) ^ 2 + r ^ 2 * y k ^ 2 - r * y (k + 1) * y k - r * y k * y (k + 1) := by
      intro k _
      ring
    rw [Finset.sum_congr rfl hTerm]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hExpand]
  have hSumAll :
      ∑ k ∈ Finset.range N, y k ^ 2 =
        y 0 ^ 2 + ∑ k ∈ Finset.range (N - 1), y (k + 1) ^ 2 := by
    have hN_eq : N = (N - 1) + 1 := by omega
    conv_lhs => rw [hN_eq, Finset.sum_range_succ']
    ring
  have hSumInit :
      ∑ k ∈ Finset.range (N - 1), y k ^ 2 =
        y 0 ^ 2 + ∑ k ∈ Finset.Ioo 0 (N - 1), y k ^ 2 := by
    have hRange : Finset.range (N - 1) = insert 0 (Finset.Ioo 0 (N - 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
      omega
    rw [hRange, Finset.sum_insert (by simp)]
  rw [hSumAll, hSumInit]
  ring

/-- Positive definiteness of the tridiagonal precision matrix `ouPrecisionMatrix` for
`N ≥ 1`, `θ > 0`, and `σ > 0`. -/
theorem posDef_ouPrecisionMatrix {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) {N : ℕ} (hN : 1 ≤ N) :
    (ouPrecisionMatrix θ σ N).PosDef := by
  have hHerm : (ouPrecisionMatrix θ σ N).IsHermitian := by
    ext i j
    exact congrFun (congrFun (isSymm_ouPrecisionMatrix θ σ N) i) j
  refine ⟨hHerm, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  rw [Finsupp.sum_fintype x (fun i xi ↦ x.sum fun j xj ↦ xi * ouPrecisionMatrix θ σ N i j * xj)
    (fun _ ↦ by simp)]
  have hInner : ∀ i : Fin N,
      (x.sum fun j xj ↦ x i * ouPrecisionMatrix θ σ N i j * xj) =
        ∑ j : Fin N, x i * ouPrecisionMatrix θ σ N i j * x j := fun i ↦
    Finsupp.sum_fintype x (fun j xj ↦ x i * ouPrecisionMatrix θ σ N i j * xj) (fun _ ↦ by simp)
  rw [Finset.sum_congr rfl fun i _ ↦ hInner i]
  by_cases hN1 : N = 1
  · subst hN1
    have hx0 : x 0 ≠ 0 := by
      intro h
      apply hx
      refine Finsupp.ext fun i ↦ ?_
      fin_cases i
      exact h
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      ouPrecisionMatrix, ↓reduceIte, of_apply]
    have hPos : 0 < (2 * θ / σ ^ 2) * x 0 ^ 2 := by positivity
    linarith [show x 0 * (2 * θ / σ ^ 2) * x 0 = (2 * θ / σ ^ 2) * x 0 ^ 2 by ring]
  · have hN2 : 2 ≤ N := by omega
    set r : ℝ := Real.exp (-(θ / N))
    set s : ℝ := (2 * θ) / (σ ^ 2 * (1 - Real.exp (-2 * (θ / N))))
    obtain ⟨-, -, -, (h1r2_pos : 0 < 1 - r ^ 2), (hs_pos : 0 < s)⟩ :=
      ouStepParams_props hθ hσ hN
    have hRewrite :
        ∑ i : Fin N, ∑ j : Fin N, x i * ouPrecisionMatrix θ σ N i j * x j =
          s * ∑ i : Fin N, ∑ j : Fin N, tridiagKernel r N i j * x i * x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [ouPrecisionMatrix, hN1, ↓reduceIte, of_apply, tridiagKernel]
      split_ifs <;> ring
    rw [hRewrite, tridiagKernel_quad_form r hN2 x]
    refine mul_pos hs_pos ?_
    have hNonneg :
        0 ≤ (1 - r ^ 2) * x ⟨0, by omega⟩ ^ 2 +
          ∑ k ∈ (Finset.range (N - 1)).attach,
            (x ⟨k.1 + 1, by have := Finset.mem_range.mp k.2; omega⟩ -
              r * x ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) ^ 2 := by
      refine add_nonneg (mul_nonneg h1r2_pos.le (sq_nonneg _)) ?_
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine lt_of_le_of_ne hNonneg ?_
    intro hZero
    symm at hZero
    have hBoth := (add_eq_zero_iff_of_nonneg (mul_nonneg h1r2_pos.le (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hZero
    have hx0 : x ⟨0, by omega⟩ = 0 := by
      rcases mul_eq_zero.mp hBoth.1 with h | h
      · linarith
      · exact sq_eq_zero_iff.mp h
    have hStep : ∀ k : ℕ, (hk : k < N - 1) → x ⟨k + 1, by omega⟩ = r * x ⟨k, by omega⟩ := by
      intro k hk
      have hTerm := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hBoth.2
        ⟨k, Finset.mem_range.mpr hk⟩ (Finset.mem_attach _ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hTerm)
    have hAllZero : ∀ m : ℕ, (hm : m < N) → x ⟨m, hm⟩ = 0 := by
      intro m
      induction m with
      | zero => intro _; exact hx0
      | succ m ih =>
          intro hm
          rw [hStep m (by omega), ih (by omega), mul_zero]
    apply hx
    refine Finsupp.ext fun i ↦ ?_
    exact hAllZero i.1 i.2

/-- Strict positivity of the determinant `|C| > 0` of the Ornstein-Uhlenbeck covariance
matrix for `N ≥ 1`, `θ > 0`, and `σ > 0`. -/
theorem det_ouCovMatrix_pos {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) {N : ℕ} (hN : 1 ≤ N) :
    0 < (ouCovMatrix θ σ N).det := by
  have hDetPrec : 0 < (ouPrecisionMatrix θ σ N).det :=
    (posDef_ouPrecisionMatrix hθ hσ hN).det_pos
  have hProd : (ouCovMatrix θ σ N).det * (ouPrecisionMatrix θ σ N).det = 1 := by
    rw [← Matrix.det_mul, ouCovMatrix_mul_ouPrecisionMatrix hθ hσ hN, Matrix.det_one]
  nlinarith

/-- Multivariate Gaussian likelihood
`(2π |C|)^{-N/2} exp(-½ ∑_{i,j} a_{ij} (X_{i/N} - m)(X_{j/N} - m))` for constant mean `m`
(Section 3.2, line 264). -/
@[expose] noncomputable def gaussianLikelihood {Ω : Type*} (θ σ : ℝ) (X : ℕ → Ω → ℝ)
    (N : ℕ) (ω : Ω) (m : ℝ) : ℝ :=
  (1 / ((2 * Real.pi * (ouCovMatrix θ σ N).det) ^ ((N : ℝ) / 2))) *
    Real.exp (-(1 / 2 : ℝ) *
      ∑ i : Fin N, ∑ j : Fin N,
        ouPrecisionMatrix θ σ N i j * (X (i.1 + 1) ω - m) * (X (j.1 + 1) ω - m))

/-- Formula definition for `gaussianLikelihood`. -/
theorem gaussianLikelihood_def {Ω : Type*} (θ σ : ℝ) (X : ℕ → Ω → ℝ)
    (N : ℕ) (ω : Ω) (m : ℝ) :
    gaussianLikelihood θ σ X N ω m =
      (1 / ((2 * Real.pi * (ouCovMatrix θ σ N).det) ^ ((N : ℝ) / 2))) *
        Real.exp (-(1 / 2 : ℝ) *
          ∑ i : Fin N, ∑ j : Fin N,
            ouPrecisionMatrix θ σ N i j * (X (i.1 + 1) ω - m) * (X (j.1 + 1) ω - m)) :=
  rfl

/-- Global maximum likelihood estimator `\hat{M} = (∑_{i,j} a_{ij} X_{j/N}) / (∑_{i,j} a_{ij})`
for the static drift `mStar` (Section 3.2, line 269). -/
@[expose] noncomputable def globalMLE {Ω : Type*} (θ σ : ℝ) (X : ℕ → Ω → ℝ)
    (N : ℕ) (ω : Ω) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N, ouPrecisionMatrix θ σ N i j * X (j.1 + 1) ω) /
    (∑ i : Fin N, ∑ j : Fin N, ouPrecisionMatrix θ σ N i j)

/-- Formula definition for `globalMLE`. -/
theorem globalMLE_def {Ω : Type*} (θ σ : ℝ) (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    globalMLE θ σ X N ω =
      (∑ i : Fin N, ∑ j : Fin N, ouPrecisionMatrix θ σ N i j * X (j.1 + 1) ω) /
        (∑ i : Fin N, ∑ j : Fin N, ouPrecisionMatrix θ σ N i j) :=
  rfl

private lemma quad_form_complete_square {Ω : Type*} {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ)
    (X : ℕ → Ω → ℝ) {N : ℕ} (hN : 1 ≤ N) (ω : Ω) (m : ℝ) :
    (∑ i : Fin N, ∑ j : Fin N,
      ouPrecisionMatrix θ σ N i j * (X (i.1 + 1) ω - m) * (X (j.1 + 1) ω - m)) =
    (∑ i : Fin N, ∑ j : Fin N,
      ouPrecisionMatrix θ σ N i j * (X (i.1 + 1) ω - globalMLE θ σ X N ω) *
        (X (j.1 + 1) ω - globalMLE θ σ X N ω)) +
    (∑ i : Fin N, ∑ j : Fin N, ouPrecisionMatrix θ σ N i j) *
      (m - globalMLE θ σ X N ω) ^ 2 := by
  set A := ouPrecisionMatrix θ σ N
  set S := ∑ i : Fin N, ∑ j : Fin N, A i j
  set mHat := globalMLE θ σ X N ω
  have hS_pos : 0 < S := sum_ouPrecisionMatrix_pos hθ hσ hN
  have hS_ne : S ≠ 0 := hS_pos.ne'
  have hRight : ∑ i : Fin N, ∑ j : Fin N, A i j * X (j.1 + 1) ω = S * mHat := by
    rw [mul_comm]
    exact (div_mul_cancel₀ _ hS_ne).symm
  have hLeft : ∑ i : Fin N, ∑ j : Fin N, A i j * X (i.1 + 1) ω = S * mHat := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_).trans hRight
    have hSym : A i j = A j i :=
      congrFun (congrFun (isSymm_ouPrecisionMatrix θ σ N) j) i
    rw [hSym]
  have hExpand : ∀ u : ℝ,
      (∑ i : Fin N, ∑ j : Fin N, A i j * (X (i.1 + 1) ω - u) * (X (j.1 + 1) ω - u)) =
        (∑ i : Fin N, ∑ j : Fin N, A i j * X (i.1 + 1) ω * X (j.1 + 1) ω) -
          2 * S * mHat * u + S * u ^ 2 := by
    intro u
    have hTerm : ∀ i : Fin N, ∀ j : Fin N,
        A i j * (X (i.1 + 1) ω - u) * (X (j.1 + 1) ω - u) =
          A i j * X (i.1 + 1) ω * X (j.1 + 1) ω -
            u * (A i j * X (i.1 + 1) ω) -
            u * (A i j * X (j.1 + 1) ω) +
            u ^ 2 * A i j := by
      intro i j
      ring
    simp_rw [hTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hLeft, hRight]
    ring
  rw [hExpand m, hExpand mHat]
  ring

/-- Global optimality of `globalMLE` (Section 3.2, lines 264–270): `globalMLE θ σ X N ω`
maximizes `gaussianLikelihood θ σ X N ω m` over all `m ∈ ℝ`. -/
theorem globalMLE_eq_argmax {Ω : Type*} {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ)
    (X : ℕ → Ω → ℝ) {N : ℕ} (hN : 1 ≤ N) (ω : Ω) (m : ℝ) :
    gaussianLikelihood θ σ X N ω m ≤ gaussianLikelihood θ σ X N ω (globalMLE θ σ X N ω) := by
  have hDet_pos : 0 < (ouCovMatrix θ σ N).det := det_ouCovMatrix_pos hθ hσ hN
  have hPre_pos : 0 < 1 / ((2 * Real.pi * (ouCovMatrix θ σ N).det) ^ ((N : ℝ) / 2)) := by
    refine div_pos zero_lt_one (Real.rpow_pos_of_pos ?_ _)
    positivity
  have hS_pos : 0 < ∑ i : Fin N, ∑ j : Fin N, ouPrecisionMatrix θ σ N i j :=
    sum_ouPrecisionMatrix_pos hθ hσ hN
  rw [gaussianLikelihood_def, gaussianLikelihood_def]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hPre_pos.le
  rw [quad_form_complete_square hθ hσ X hN ω m]
  have hNonneg : 0 ≤ (∑ i : Fin N, ∑ j : Fin N, ouPrecisionMatrix θ σ N i j) *
      (m - globalMLE θ σ X N ω) ^ 2 :=
    mul_nonneg hS_pos.le (sq_nonneg _)
  linarith [hNonneg]

/-- Strict uniqueness of the global maximum likelihood maximizer: `gaussianLikelihood` attains
its maximum value at `m` if and only if `m = globalMLE θ σ X N ω`. -/
theorem gaussianLikelihood_eq_max_iff {Ω : Type*} {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ)
    (X : ℕ → Ω → ℝ) {N : ℕ} (hN : 1 ≤ N) (ω : Ω) (m : ℝ) :
    gaussianLikelihood θ σ X N ω m = gaussianLikelihood θ σ X N ω (globalMLE θ σ X N ω) ↔
      m = globalMLE θ σ X N ω := by
  have hDet_pos : 0 < (ouCovMatrix θ σ N).det := det_ouCovMatrix_pos hθ hσ hN
  have hPre_ne : 1 / ((2 * Real.pi * (ouCovMatrix θ σ N).det) ^ ((N : ℝ) / 2)) ≠ 0 := by
    refine (div_pos zero_lt_one (Real.rpow_pos_of_pos ?_ _)).ne'
    positivity
  have hS_pos : 0 < ∑ i : Fin N, ∑ j : Fin N, ouPrecisionMatrix θ σ N i j :=
    sum_ouPrecisionMatrix_pos hθ hσ hN
  rw [gaussianLikelihood_def, gaussianLikelihood_def, mul_eq_mul_left_iff]
  simp only [hPre_ne, or_false, Real.exp_eq_exp]
  rw [quad_form_complete_square hθ hσ X hN ω m]
  constructor
  · intro hEq
    have hZero : (∑ i : Fin N, ∑ j : Fin N, ouPrecisionMatrix θ σ N i j) *
        (m - globalMLE θ σ X N ω) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hZero with hS0 | hSq0
    · exact absurd hS0 hS_pos.ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hSq0)
  · intro hm
    simp [hm]

/-- Closed-form mean square error `\eqref{MLE}` (Section 3.2 & Section 4.3) of the global
maximum likelihood estimator for `N ≥ 1` stationary Ornstein-Uhlenbeck observations. -/
@[expose] noncomputable def globalMSEMLE (θ σ : ℝ) (N : ℕ) : ℝ :=
  (σ ^ 2 * (1 - Real.exp (-2 * (θ / N)))) /
    (2 * θ * ((N : ℝ) + ((N : ℝ) - 2) * Real.exp (-2 * (θ / N)) -
      2 * ((N : ℝ) - 1) * Real.exp (-(θ / N))))

/-- Formula definition for `globalMSEMLE`. -/
theorem globalMSEMLE_def (θ σ : ℝ) (N : ℕ) :
    globalMSEMLE θ σ N =
      (σ ^ 2 * (1 - Real.exp (-2 * (θ / N)))) /
        (2 * θ * ((N : ℝ) + ((N : ℝ) - 2) * Real.exp (-2 * (θ / N)) -
          2 * ((N : ℝ) - 1) * Real.exp (-(θ / N)))) :=
  rfl

/-- Exact mean square error `\eqref{MLE}` (Section 3.2 & Section 4.3) of the global maximum
likelihood estimator for `N ≥ 1` stationary Ornstein-Uhlenbeck observations with constant
drift `m₀`. -/
theorem mse_globalMLE_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) {N : ℕ} (hN : 1 ≤ N) (m₀ : ℝ)
    {X : ℕ → Ω → ℝ} (hOU : IsOrnsteinUhlenbeckSample P θ σ N (fun _ ↦ m₀) X) :
    ∫ ω, (globalMLE θ σ X N ω - m₀) ^ 2 ∂P = globalMSEMLE θ σ N := by
  have hOU' := (isOrnsteinUhlenbeckSample_iff P θ σ N (fun _ ↦ m₀) X).mp hOU
  have : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have h1 := hOU'.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
    have hMap := Measure.map_apply_of_aemeasurable h1.aemeasurable MeasurableSet.univ
    rw [h1.map_eq, measure_univ] at hMap
    simpa using hMap.symm
  set A := ouPrecisionMatrix θ σ N
  set C := ouCovMatrix θ σ N
  set S := ∑ i : Fin N, ∑ j : Fin N, A i j
  have hS_pos : 0 < S := sum_ouPrecisionMatrix_pos hθ hσ hN
  have hS_ne : S ≠ 0 := hS_pos.ne'
  have hDiff : ∀ ω : Ω,
      globalMLE θ σ X N ω - m₀ =
        (1 / S) * ∑ i : Fin N, ∑ j : Fin N, A i j * (X (j.1 + 1) ω - m₀) := by
    intro ω
    change (∑ i : Fin N, ∑ j : Fin N, A i j * X (j.1 + 1) ω) / S - m₀ = _
    have hSplit :
        ∑ i : Fin N, ∑ j : Fin N, A i j * X (j.1 + 1) ω =
          (∑ i : Fin N, ∑ j : Fin N, A i j * (X (j.1 + 1) ω - m₀)) + S * m₀ := by
      simp only [S]
      rw [Finset.sum_mul]
      simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hSplit]
    field_simp [hS_ne]
    ring
  have hSq : ∀ ω : Ω,
      (globalMLE θ σ X N ω - m₀) ^ 2 =
        (1 / S ^ 2) *
          ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            A i j * A k l * ((X (j.1 + 1) ω - m₀) * (X (l.1 + 1) ω - m₀)) := by
    intro ω
    rw [hDiff ω, mul_pow, one_div, inv_pow, ← one_div,
      sq (∑ i : Fin N, ∑ j : Fin N, A i j * (X (j.1 + 1) ω - m₀)), Finset.sum_mul]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hMem : ∀ j : Fin N, MemLp (fun ω ↦ X (j.1 + 1) ω - m₀) 2 P := by
    intro j
    have hj : j.1 + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, j.2⟩
    exact (memLp_two_of_isOrnsteinUhlenbeckSample hOU hj).sub (memLp_const m₀)
  have hInt4 : ∀ i j k l : Fin N,
      Integrable (fun ω ↦ A i j * A k l * ((X (j.1 + 1) ω - m₀) * (X (l.1 + 1) ω - m₀))) P :=
    fun i j k l ↦ ((hMem j).integrable_mul (hMem l)).const_mul _
  simp_rw [hSq]
  rw [integral_const_mul,
    integral_finset_sum_apply _ (fun i _ ↦ integrable_finset_sum_apply _
      (fun j _ ↦ integrable_finset_sum_apply _ (fun k _ ↦
        integrable_finset_sum_apply _ (fun l _ ↦ hInt4 i j k l))))]
  simp_rw [integral_finset_sum_apply _ (fun j _ ↦ integrable_finset_sum_apply _
      (fun k _ ↦ integrable_finset_sum_apply _ (fun l _ ↦ hInt4 _ j k l))),
    integral_finset_sum_apply _ (fun k _ ↦
      integrable_finset_sum_apply _ (fun l _ ↦ hInt4 _ _ k l)),
    integral_finset_sum_apply _ (fun l _ ↦ hInt4 _ _ _ l)]
  have hExp : ∀ i j k l : Fin N,
      ∫ ω, A i j * A k l * ((X (j.1 + 1) ω - m₀) * (X (l.1 + 1) ω - m₀)) ∂P =
        A i j * A k l * C j l := by
    intro i j k l
    rw [integral_const_mul]
    congr 1
    have hj : j.1 + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, j.2⟩
    have hl : l.1 + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, l.2⟩
    have hMeanJ : P[X (j.1 + 1)] = m₀ := integral_of_isOrnsteinUhlenbeckSample hOU hj
    have hMeanL : P[X (l.1 + 1)] = m₀ := integral_of_isOrnsteinUhlenbeckSample hOU hl
    have hCov : cov[X (j.1 + 1), X (l.1 + 1); P] =
        ∫ ω, (X (j.1 + 1) ω - m₀) * (X (l.1 + 1) ω - m₀) ∂P := by
      rw [covariance, hMeanJ, hMeanL]
    rw [← hCov, hOU'.2 _ hj _ hl]
    change (σ ^ 2 / (2 * θ)) *
        Real.exp (-(θ / N) * |((j.1 + 1 : ℕ) : ℝ) - ((l.1 + 1 : ℕ) : ℝ)|) =
      (σ ^ 2 / (2 * θ)) * Real.exp (-(θ / N) * |(j : ℝ) - (l : ℝ)|)
    congr 4
    push_cast
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ hExp i j k l]
  have hInv : A * C = 1 := ouPrecisionMatrix_mul_ouCovMatrix hθ hσ hN
  have hCollapse :
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, A i j * A k l * C j l = S := by
    have hRearrange :
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, A i j * A k l * C j l =
          ∑ i : Fin N, ∑ k : Fin N, ∑ l : Fin N, A k l * ∑ j : Fin N, A i j * C j l := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hRearrange]
    have hInner : ∀ i k l : Fin N,
        A k l * ∑ j : Fin N, A i j * C j l = if l = i then A k i else 0 := by
      intro i k l
      have hAC : ∑ j : Fin N, A i j * C j l = (A * C) i l := rfl
      rw [hAC, hInv]
      by_cases hli : l = i
      · subst hli
        simp
      · simp [hli, one_apply_ne (Ne.symm hli)]
    simp_rw [hInner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
  rw [hCollapse]
  have hRecip : (1 / S ^ 2) * S = 1 / S := by
    field_simp [hS_ne]
  rw [hRecip]
  have hS_val := sum_ouPrecisionMatrix hθ hσ hN
  change 1 / (∑ i : Fin N, ∑ j : Fin N, ouPrecisionMatrix θ σ N i j) = globalMSEMLE θ σ N
  rw [hS_val, globalMSEMLE_def]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hExp_lt : Real.exp (-2 * (θ / N)) < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < θ / N := div_pos hθ hN_pos
    linarith)
  have hDen1 : 1 - Real.exp (-2 * (θ / N)) ≠ 0 := sub_ne_zero.mpr hExp_lt.ne'
  have hDen2 : (N : ℝ) + ((N : ℝ) - 2) * Real.exp (-2 * (θ / N)) -
      2 * ((N : ℝ) - 1) * Real.exp (-(θ / N)) ≠ 0 := by
    intro hZero
    rw [hZero, mul_zero] at hS_val
    linarith [hS_pos]
  field_simp [hθ.ne', hσ.ne', hDen1, hDen2]

end

end Papers.arxiv_2405_10795
