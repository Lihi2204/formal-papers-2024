module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Rader, Terry Lyons, and Patrick Kidger,
   "Optimistix: modular optimisation in JAX and Equinox", arXiv:2402.09983 (v1),
   https://arxiv.org/abs/2402.09983. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.LogProfile
public import Mathlib.Data.Fin.VecNotation

/-!
# Mixed-Tolerance Cauchy Termination and Performance-Profile Analysis

Formalization of the mixed-tolerance Cauchy stopping criteria, accuracy-gated Dolan–Moré runtime
and compile-time performance profiles, logarithmic profile scaling on `[1, 2^7]`, and three-solver
performance-profile rank reversal from Optimistix (`arXiv:2402.09983v1`).

## Main declarations

- Mixed-tolerance Cauchy termination and known-minimum accuracy:
  `Optimization.mixedAbsTolScale`, `Optimization.mixedTolVec`,
  `Optimization.optimistixCauchyStop`, `Optimization.optimistixInftyCauchyStop`,
  `Optimization.knownMinAccuracyStop`, `Optimization.paperSignedKnownMinRatio`,
  `Optimization.paperSignedObjStepRatio`, `Optimization.mixedAbsTolScale_of_nonneg`,
  `Optimization.mixedAbsTolScale_pos`, `Optimization.knownMinAccuracyStop_iff`,
  `Optimization.optimistixInftyCauchyStop_iff_forall`,
  `Optimization.optimistixInftyCauchyStop_self`,
  `Optimization.eventually_optimistixInftyCauchyStop_of_tendsto`,
  `Optimization.paperSignedKnownMinRatio_neg_min_accepts_arbitrary_error`,
  `Optimization.paperSignedObjStepRatio_denom_zero_at_neg_ratio`.
- Dolan–Moré runtime and compile-time performance profiles:
  `Optimization.solvesToKnownMin`, `Optimization.perfRatio_solvesToKnownMin_of_not_stop`,
  `Optimization.perfProfile_eq_zero_of_lt_one`,
  `Optimization.compilePerfProfile_one_eq_one_of_forall_le`,
  `Optimization.compilePerfProfile_one_eq_zero_of_forall_lt`,
  `Optimization.perfProfile_eq_solved_fraction_of_ge_maxSolvedPerfRatio`,
  `Optimization.logPerfProfile_nat_eq_perfProfile_two_pow`,
  `Optimization.logPerfProfile_plot_window_Icc_zero_seven`,
  `Optimization.not_perfRatio_le_two_pow_seven_of_slow`.
- Three-solver performance-profile rank reversal:
  `Optimization.rankReversalCost`, `Optimization.rankReversalCost_pos`,
  `Optimization.rankReversal_three_vs_two_solvers`,
  `Optimization.exists_three_solver_perfProfile_rank_reversal`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2402.09983v1`):

- Section 6 (`\label{sec:termination}`): mixed absolute/relative Cauchy stopping criterion with
  customizable aggregation map `normFn` and default `ℓ∞` norm (`mixedAbsTolScale`, `mixedTolVec`,
  `optimistixCauchyStop`, `optimistixInftyCauchyStop`, `optimistixInftyCauchyStop_iff_forall`,
  `optimistixInftyCauchyStop_self`, `eventually_optimistixInftyCauchyStop_of_tendsto`).
- Section 7.2 (`\label{sec:experiments}`) and Appendix A.1 (`\label{appendix:comparison}`):
  accuracy-gated runtime and compile-time Dolan–Moré performance profiles, vanishing below `τ = 1`,
  uniform compile-time dominance at `τ = 1`, large-`τ` solved-proportion identity, and base-2
  logarithmic plot window `[1, 2^7]` (`solvesToKnownMin`, `perfProfile_eq_zero_of_lt_one`,
  `compilePerfProfile_one_eq_one_of_forall_le`,
  `perfProfile_eq_solved_fraction_of_ge_maxSolvedPerfRatio`,
  `logPerfProfile_nat_eq_perfProfile_two_pow`, `logPerfProfile_plot_window_Icc_zero_seven`).
- Appendix A.1 (`\label{appendix:comparison}`): rank reversal between a three-optimiser comparison
  and a direct two-optimiser comparison (`rankReversalCost`,
  `rankReversal_three_vs_two_solvers`, `exists_three_solver_perfProfile_rank_reversal`).

-/

@[expose] public section

open Filter Set Optimization
open scoped Topology

namespace Papers.arxiv_2402_09983

open MonotoneEquation (minSolverCost perfRatio perfProfile)

/-! ### Section 1: Mixed-Tolerance Cauchy Termination and Known-Minimum Accuracy -/

section MixedTolerance

/-- Hairer–Nørsett–Wanner positive mixed absolute/relative tolerance scale `εa + εr * |u|`. -/
def mixedAbsTolScale (εa εr u : ℝ) : ℝ :=
  εa + εr * |u|

theorem mixedAbsTolScale_def (εa εr u : ℝ) :
    mixedAbsTolScale εa εr u = εa + εr * |u| := rfl

@[simp, grind =]
theorem mixedAbsTolScale_zero (εa εr : ℝ) :
    mixedAbsTolScale εa εr 0 = εa := by
  simp [mixedAbsTolScale_def]

@[simp, grind =]
theorem mixedAbsTolScale_neg (εa εr u : ℝ) :
    mixedAbsTolScale εa εr (-u) = mixedAbsTolScale εa εr u := by
  simp [mixedAbsTolScale_def]

@[simp, grind =]
theorem mixedAbsTolScale_abs (εa εr u : ℝ) :
    mixedAbsTolScale εa εr |u| = mixedAbsTolScale εa εr u := by
  simp [mixedAbsTolScale_def]

/-- For nonnegative reference values `0 ≤ u`, the absolute-value mixed tolerance scale coincides
with the linear expression `εa + εr * u`. -/
theorem mixedAbsTolScale_of_nonneg {εa εr u : ℝ} (hu : 0 ≤ u) :
    mixedAbsTolScale εa εr u = εa + εr * u := by
  rw [mixedAbsTolScale_def, abs_of_nonneg hu]

/-- Under nonnegative relative tolerance `0 ≤ εr`, `mixedAbsTolScale εa εr u` is bounded below by
the absolute tolerance `εa`. -/
theorem le_mixedAbsTolScale {εa εr : ℝ} (hεr : 0 ≤ εr) (u : ℝ) :
    εa ≤ mixedAbsTolScale εa εr u := by
  rw [mixedAbsTolScale_def]
  linarith [mul_nonneg hεr (abs_nonneg u)]

/-- Strict positivity of `mixedAbsTolScale εa εr u` for `0 < εa` and `0 ≤ εr`. -/
theorem mixedAbsTolScale_pos {εa εr : ℝ} (hεa : 0 < εa) (hεr : 0 ≤ εr) (u : ℝ) :
    0 < mixedAbsTolScale εa εr u :=
  lt_of_lt_of_le hεa (le_mixedAbsTolScale hεr u)

/-- Elementwise mixed-tolerance normalized step `(xNext i - xCur i) / (εa + εr * |xCur i|)`. -/
noncomputable def mixedTolVec {ι : Type*} (εa εr : ℝ) (xNext xCur : ι → ℝ) : ι → ℝ :=
  fun i ↦ (xNext i - xCur i) / mixedAbsTolScale εa εr (xCur i)

theorem mixedTolVec_def {ι : Type*} (εa εr : ℝ) (xNext xCur : ι → ℝ) :
    mixedTolVec εa εr xNext xCur =
      fun i ↦ (xNext i - xCur i) / mixedAbsTolScale εa εr (xCur i) := rfl

@[simp, grind =]
theorem mixedTolVec_apply {ι : Type*} (εa εr : ℝ) (xNext xCur : ι → ℝ) (i : ι) :
    mixedTolVec εa εr xNext xCur i =
      (xNext i - xCur i) / mixedAbsTolScale εa εr (xCur i) := rfl

@[simp, grind =]
theorem mixedTolVec_self {ι : Type*} (εa εr : ℝ) (x : ι → ℝ) :
    mixedTolVec εa εr x x = 0 := by
  ext i
  simp

/-- Mixed-tolerance Cauchy termination criterion parameterized by a user-supplied vector
aggregation function `normFn : (ι → ℝ) → ℝ`. -/
def optimistixCauchyStop {ι : Type*} (normFn : (ι → ℝ) → ℝ) (εa εr : ℝ)
    (fNext fCur : ℝ) (xNext xCur : ι → ℝ) : Prop :=
  |(fNext - fCur) / mixedAbsTolScale εa εr fCur| < 1 ∧
    normFn (mixedTolVec εa εr xNext xCur) < 1

theorem optimistixCauchyStop_def {ι : Type*} (normFn : (ι → ℝ) → ℝ) (εa εr : ℝ)
    (fNext fCur : ℝ) (xNext xCur : ι → ℝ) :
    optimistixCauchyStop normFn εa εr fNext fCur xNext xCur =
      (|(fNext - fCur) / mixedAbsTolScale εa εr fCur| < 1 ∧
        normFn (mixedTolVec εa εr xNext xCur) < 1) := rfl

@[simp, grind =]
theorem optimistixCauchyStop_iff {ι : Type*} (normFn : (ι → ℝ) → ℝ) (εa εr : ℝ)
    (fNext fCur : ℝ) (xNext xCur : ι → ℝ) :
    optimistixCauchyStop normFn εa εr fNext fCur xNext xCur ↔
      |(fNext - fCur) / mixedAbsTolScale εa εr fCur| < 1 ∧
        normFn (mixedTolVec εa εr xNext xCur) < 1 := Iff.rfl

/-- Default `ℓ∞` mixed-tolerance Cauchy termination criterion using the supremum norm `‖·‖` on
`ι → ℝ`. -/
def optimistixInftyCauchyStop {ι : Type*} [Fintype ι] (εa εr : ℝ)
    (fNext fCur : ℝ) (xNext xCur : ι → ℝ) : Prop :=
  optimistixCauchyStop (fun v ↦ ‖v‖) εa εr fNext fCur xNext xCur

theorem optimistixInftyCauchyStop_def {ι : Type*} [Fintype ι] (εa εr : ℝ)
    (fNext fCur : ℝ) (xNext xCur : ι → ℝ) :
    optimistixInftyCauchyStop εa εr fNext fCur xNext xCur =
      optimistixCauchyStop (fun v ↦ ‖v‖) εa εr fNext fCur xNext xCur := rfl

/-- Repaired known-minimum accuracy criterion `|fFound - fOpt| / (εa + εr * |fOpt|) < 1`. -/
def knownMinAccuracyStop (εa εr fFound fOpt : ℝ) : Prop :=
  |fFound - fOpt| / mixedAbsTolScale εa εr fOpt < 1

theorem knownMinAccuracyStop_def (εa εr fFound fOpt : ℝ) :
    knownMinAccuracyStop εa εr fFound fOpt =
      (|fFound - fOpt| / mixedAbsTolScale εa εr fOpt < 1) := rfl

/-- Literal un-absoluted known-minimum ratio `|fFound - fOpt| / (εa + εr * fOpt)`. -/
noncomputable def paperSignedKnownMinRatio (εa εr fFound fOpt : ℝ) : ℝ :=
  |fFound - fOpt| / (εa + εr * fOpt)

theorem paperSignedKnownMinRatio_def (εa εr fFound fOpt : ℝ) :
    paperSignedKnownMinRatio εa εr fFound fOpt = |fFound - fOpt| / (εa + εr * fOpt) := rfl

/-- Literal un-absoluted objective-step ratio `|(fNext - fCur) / (εa + εr * fCur)|`. -/
noncomputable def paperSignedObjStepRatio (εa εr fNext fCur : ℝ) : ℝ :=
  |(fNext - fCur) / (εa + εr * fCur)|

theorem paperSignedObjStepRatio_def (εa εr fNext fCur : ℝ) :
    paperSignedObjStepRatio εa εr fNext fCur = |(fNext - fCur) / (εa + εr * fCur)| := rfl

/-- When the optimal objective value is nonnegative (`0 ≤ fOpt`), `knownMinAccuracyStop` agrees
with `paperSignedKnownMinRatio < 1`. -/
theorem knownMinAccuracyStop_iff_paperSigned_of_nonneg {εa εr fFound fOpt : ℝ}
    (hfOpt : 0 ≤ fOpt) :
    knownMinAccuracyStop εa εr fFound fOpt ↔
      paperSignedKnownMinRatio εa εr fFound fOpt < 1 := by
  rw [knownMinAccuracyStop_def, paperSignedKnownMinRatio_def, mixedAbsTolScale_of_nonneg hfOpt]

/-- When the current objective value is nonnegative (`0 ≤ fCur`), `paperSignedObjStepRatio` agrees
with the `mixedAbsTolScale`-normalized objective step magnitude. -/
theorem paperSignedObjStepRatio_eq_of_nonneg {εa εr fNext fCur : ℝ} (hfCur : 0 ≤ fCur) :
    paperSignedObjStepRatio εa εr fNext fCur =
      |(fNext - fCur) / mixedAbsTolScale εa εr fCur| := by
  rw [paperSignedObjStepRatio_def, mixedAbsTolScale_of_nonneg hfCur]

private lemma abs_div_mixedAbsTolScale_lt_one_iff {εa εr : ℝ} (hεa : 0 < εa) (hεr : 0 ≤ εr)
    (a b : ℝ) :
    |(a - b) / mixedAbsTolScale εa εr b| < 1 ↔ |a - b| < εa + εr * |b| := by
  have hs : 0 < mixedAbsTolScale εa εr b := mixedAbsTolScale_pos hεa hεr b
  rw [abs_div, abs_of_pos hs, div_lt_one hs, mixedAbsTolScale_def]

/-- Under `0 < εa` and `0 ≤ εr`, `knownMinAccuracyStop εa εr fFound fOpt` holds if and only if
`|fFound - fOpt| < εa + εr * |fOpt|`. -/
theorem knownMinAccuracyStop_iff {εa εr : ℝ} (hεa : 0 < εa) (hεr : 0 ≤ εr)
    (fFound fOpt : ℝ) :
    knownMinAccuracyStop εa εr fFound fOpt ↔ |fFound - fOpt| < εa + εr * |fOpt| := by
  rw [knownMinAccuracyStop_def, div_lt_one (mixedAbsTolScale_pos hεa hεr fOpt),
    mixedAbsTolScale_def]

/-- Under `0 < εa` and `0 ≤ εr`, `optimistixInftyCauchyStop` holds if and only if both the
objective step and every coordinate step satisfy their mixed absolute/relative tolerance bounds. -/
theorem optimistixInftyCauchyStop_iff_forall {ι : Type*} [Fintype ι] {εa εr : ℝ}
    (hεa : 0 < εa) (hεr : 0 ≤ εr) (fNext fCur : ℝ) (xNext xCur : ι → ℝ) :
    optimistixInftyCauchyStop εa εr fNext fCur xNext xCur ↔
      |fNext - fCur| < εa + εr * |fCur| ∧
        ∀ i : ι, |xNext i - xCur i| < εa + εr * |xCur i| := by
  rw [optimistixInftyCauchyStop_def, optimistixCauchyStop_iff,
    abs_div_mixedAbsTolScale_lt_one_iff hεa hεr, pi_norm_lt_iff zero_lt_one]
  refine and_congr_right' (forall_congr' fun i ↦ ?_)
  rw [mixedTolVec_apply, Real.norm_eq_abs, abs_div_mixedAbsTolScale_lt_one_iff hεa hεr]

/-- Any stationary iterate `x_{k+1} = x_k` with `f_{k+1} = f_k` immediately terminates under
`optimistixCauchyStop` whenever `0 < εa`, `0 ≤ εr`, and `normFn 0 < 1`. -/
theorem optimistixCauchyStop_self {ι : Type*} {normFn : (ι → ℝ) → ℝ} {εa εr : ℝ}
    (hεa : 0 < εa) (hεr : 0 ≤ εr) (hnorm : normFn 0 < 1) (fVal : ℝ) (x : ι → ℝ) :
    optimistixCauchyStop normFn εa εr fVal fVal x x := by
  rw [optimistixCauchyStop_iff, abs_div_mixedAbsTolScale_lt_one_iff hεa hεr, mixedTolVec_self]
  refine ⟨?_, hnorm⟩
  rw [sub_self, abs_zero, ← mixedAbsTolScale_def]
  exact mixedAbsTolScale_pos hεa hεr fVal

/-- Any stationary iterate `x_{k+1} = x_k` with `f_{k+1} = f_k` immediately terminates under the
default `ℓ∞` criterion `optimistixInftyCauchyStop` for `0 < εa` and `0 ≤ εr`. -/
theorem optimistixInftyCauchyStop_self {ι : Type*} [Fintype ι] {εa εr : ℝ}
    (hεa : 0 < εa) (hεr : 0 ≤ εr) (fVal : ℝ) (x : ι → ℝ) :
    optimistixInftyCauchyStop εa εr fVal fVal x x := by
  rw [optimistixInftyCauchyStop_def]
  exact optimistixCauchyStop_self hεa hεr (by simp) fVal x

/-- Eventual mixed-tolerance Cauchy termination: if an iterate sequence `x : ℕ → ι → ℝ` converges
to `xLim` and `f : (ι → ℝ) → ℝ` is continuous at `xLim`, then for all tolerances `0 < εa` and
`0 ≤ εr`, `optimistixInftyCauchyStop` holds eventually along consecutive iterates. -/
theorem eventually_optimistixInftyCauchyStop_of_tendsto {ι : Type*} [Fintype ι]
    {x : ℕ → ι → ℝ} {xLim : ι → ℝ} {f : (ι → ℝ) → ℝ} {εa εr : ℝ}
    (hx : Tendsto x atTop (𝓝 xLim)) (hf : ContinuousAt f xLim)
    (hεa : 0 < εa) (hεr : 0 ≤ εr) :
    ∀ᶠ k in atTop, optimistixInftyCauchyStop εa εr (f (x (k + 1))) (f (x k)) (x (k + 1)) (x k) := by
  have hx_diff : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) := by
    simpa [sub_self] using (hx.comp (tendsto_add_atTop_nat 1)).sub hx
  have hf_seq : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xLim)) := hf.tendsto.comp hx
  have hf_diff : Tendsto (fun k ↦ f (x (k + 1)) - f (x k)) atTop (𝓝 0) := by
    simpa [sub_self] using (hf_seq.comp (tendsto_add_atTop_nat 1)).sub hf_seq
  have ev_x : ∀ᶠ k in atTop, ‖x (k + 1) - x k‖ < εa :=
    (hx_diff.eventually (Metric.ball_mem_nhds (0 : ι → ℝ) hεa)).mono fun _ hk ↦ by
      simpa [Metric.mem_ball, dist_zero_right] using hk
  have ev_f : ∀ᶠ k in atTop, |f (x (k + 1)) - f (x k)| < εa :=
    (hf_diff.eventually (Metric.ball_mem_nhds (0 : ℝ) hεa)).mono fun _ hk ↦ by
      simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hk
  filter_upwards [ev_f, ev_x] with k hfk hxk
  rw [optimistixInftyCauchyStop_iff_forall hεa hεr]
  refine ⟨lt_of_lt_of_le hfk ?_, fun i ↦ ?_⟩
  · rw [← mixedAbsTolScale_def]
    exact le_mixedAbsTolScale hεr (f (x k))
  · have hxi : |x (k + 1) i - x k i| < εa := by
      simpa [Real.norm_eq_abs] using (pi_norm_lt_iff hεa).1 hxk i
    rw [← mixedAbsTolScale_def]
    exact lt_of_lt_of_le hxi (le_mixedAbsTolScale hεr (x k i))

/-- Counterexample witnessing the sign discrepancy in the un-absoluted known-minimum ratio: on the
smooth strictly convex quadratic `f(x) = x 0 ^ 2 + x 1 ^ 2 - 1` on `Fin 2 → ℝ` (unique global
minimizer `xStar = 0` with `f xStar = -1`) and positive tolerances `εa = 1e-6`, `εr = 1e-5`,
the denominator `εa + εr * f xStar = -9e-6` is strictly negative and nonzero, so
`paperSignedKnownMinRatio` is strictly less than `1` at every point `xN : Fin 2 → ℝ`, whereas at
`xFar = ![1000, 0]` the objective error is `1000000` and `knownMinAccuracyStop` rejects `xFar`. -/
theorem paperSignedKnownMinRatio_neg_min_accepts_arbitrary_error :
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2 - 1
    let xStar : Fin 2 → ℝ := 0
    let xFar : Fin 2 → ℝ := ![1000, 0]
    let εa : ℝ := 1e-6
    let εr : ℝ := 1e-5
    0 < εa ∧ 0 < εr ∧
    (∀ x : Fin 2 → ℝ, f xStar ≤ f x ∧ (f x = f xStar ↔ x = xStar)) ∧
    εa + εr * f xStar ≠ 0 ∧
    εa + εr * f xStar < 0 ∧
    (∀ xN : Fin 2 → ℝ, paperSignedKnownMinRatio εa εr (f xN) (f xStar) < 1) ∧
    1000000 ≤ |f xFar - f xStar| ∧
    ¬ knownMinAccuracyStop εa εr (f xFar) (f xStar) := by
  dsimp only
  have hden_lt : (1e-6 : ℝ) + 1e-5 * ((0 : Fin 2 → ℝ) 0 ^ 2 + (0 : Fin 2 → ℝ) 1 ^ 2 - 1) < 0 := by
    norm_num
  refine ⟨by norm_num, by norm_num, fun x ↦ ⟨?_, ?_⟩, hden_lt.ne, hden_lt, fun xN ↦ ?_, ?_, ?_⟩
  · simp only [Pi.zero_apply]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · constructor
    · intro hEq
      simp only [Pi.zero_apply] at hEq
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      ext i
      fin_cases i <;> simp [hx0, hx1]
    · rintro rfl
      rfl
  · rw [paperSignedKnownMinRatio_def]
    exact lt_of_le_of_lt (div_nonpos_of_nonneg_of_nonpos (abs_nonneg _) hden_lt.le) zero_lt_one
  · norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [knownMinAccuracyStop_iff (by norm_num) (by norm_num)]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- For any positive tolerances `0 < εa` and `0 < εr`, at `fCur = -εa / εr` the un-absoluted step
denominator `εa + εr * fCur` vanishes, whereas `mixedAbsTolScale εa εr (-εa / εr) = 2 * εa > 0`. -/
theorem paperSignedObjStepRatio_denom_zero_at_neg_ratio {εa εr : ℝ}
    (hεa : 0 < εa) (hεr : 0 < εr) :
    εa + εr * (-εa / εr) = 0 ∧
      mixedAbsTolScale εa εr (-εa / εr) = 2 * εa ∧
      0 < mixedAbsTolScale εa εr (-εa / εr) := by
  have hzero : εa + εr * (-εa / εr) = 0 := by
    field_simp [hεr.ne']
    ring
  have hscale : mixedAbsTolScale εa εr (-εa / εr) = 2 * εa := by
    rw [mixedAbsTolScale_def, neg_div, abs_neg, abs_of_pos (div_pos hεa hεr)]
    field_simp [hεr.ne']
    ring
  exact ⟨hzero, hscale, by linarith⟩

end MixedTolerance

/-! ### Section 2: Dolan–Moré Runtime and Compile-Time Performance Profiles -/

section Profiles

/-- Accuracy-gated solve predicate for benchmark problems with known minimum value `fOpt p`:
solver `s` accurately solves `p` when `knownMinAccuracyStop εa εr (fVal s p) (fOpt p)` holds. -/
def solvesToKnownMin {σ ι : Type*} (εa εr : ℝ) (fVal : σ → ι → ℝ) (fOpt : ι → ℝ)
    (s : σ) (p : ι) : Prop :=
  knownMinAccuracyStop εa εr (fVal s p) (fOpt p)

theorem solvesToKnownMin_def {σ ι : Type*} (εa εr : ℝ) (fVal : σ → ι → ℝ) (fOpt : ι → ℝ)
    (s : σ) (p : ι) :
    solvesToKnownMin εa εr fVal fOpt s p =
      knownMinAccuracyStop εa εr (fVal s p) (fOpt p) := rfl

@[simp, grind =]
theorem solvesToKnownMin_iff {σ ι : Type*} (εa εr : ℝ) (fVal : σ → ι → ℝ) (fOpt : ι → ℝ)
    (s : σ) (p : ι) :
    solvesToKnownMin εa εr fVal fOpt s p ↔
      knownMinAccuracyStop εa εr (fVal s p) (fOpt p) := Iff.rfl

/-- When `s` fails the known-minimum accuracy gate on problem `p`, its Dolan–Moré performance
ratio is `⊤` (infinite runtime penalty). -/
theorem perfRatio_solvesToKnownMin_of_not_stop {σ ι : Type*} (S : Finset σ) (εa εr : ℝ)
    (fVal : σ → ι → ℝ) (fOpt : ι → ℝ) (R : σ → ι → ℝ) {s : σ} {p : ι}
    (hfail : ¬ knownMinAccuracyStop εa εr (fVal s p) (fOpt p)) :
    perfRatio S (solvesToKnownMin εa εr fVal fOpt) R s p = ⊤ :=
  MonotoneEquation.perfRatio_eq_top_of_not_solves S (solvesToKnownMin εa εr fVal fOpt) R hfail

/-- For any factor `τ < 1`, the Dolan–Moré performance profile of every solver `s ∈ S` vanishes
under positive successful solver costs. -/
theorem perfProfile_eq_zero_of_lt_one {σ ι : Type*} (S : Finset σ) (P : Finset ι)
    (solves : σ → ι → Prop) (R : σ → ι → ℝ) {s : σ} {τ : ℝ}
    (hs : s ∈ S) (hpos : ∀ s' ∈ S, ∀ p ∈ P, solves s' p → 0 < R s' p) (hτ : τ < 1) :
    perfProfile S P solves R s τ = 0 := by
  classical
  rw [MonotoneEquation.perfProfile_def]
  have hempty : P.filter (fun p ↦ perfRatio S solves R s p ≤ (τ : WithTop ℝ)) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun p hp hle ↦ ?_
    have h1 : ((1 : ℝ) : WithTop ℝ) ≤ perfRatio S solves R s p :=
      MonotoneEquation.one_le_perfRatio S solves R hs fun s' hs' hsol' ↦ hpos s' hs' p hp hsol'
    exact not_lt_of_ge (le_trans h1 hle) (WithTop.coe_lt_coe.2 hτ)
  simp [hempty]

/-- Uniform compile-time dominance: on a nonempty problem set `P`, if solver `s₀ ∈ S` has positive
compile times and achieves compile time at most that of every solver in `S` on every problem in
`P`, then its compile-time performance profile at `τ = 1` equals `1`. -/
theorem compilePerfProfile_one_eq_one_of_forall_le {σ ι : Type*} (S : Finset σ) (P : Finset ι)
    (C : σ → ι → ℝ) {s₀ : σ} (hP : P.Nonempty) (hs₀ : s₀ ∈ S)
    (hpos : ∀ s' ∈ S, ∀ p ∈ P, 0 < C s' p)
    (hle : ∀ s ∈ S, ∀ p ∈ P, C s₀ p ≤ C s p) :
    perfProfile S P (fun _ _ ↦ True) C s₀ 1 = 1 := by
  refine MonotoneEquation.perfProfile_eq_one_of_forall S P (fun _ _ ↦ True) C hP fun p hp ↦ ?_
  have hmin : C s₀ p = minSolverCost S (fun _ _ ↦ True) C p :=
    le_antisymm
      (MonotoneEquation.le_minSolverCost S (fun _ _ ↦ True) C ⟨s₀, hs₀, trivial⟩
        fun s hs _ ↦ hle s hs p hp)
      (MonotoneEquation.minSolverCost_le S (fun _ _ ↦ True) C hs₀ trivial)
  have hEq : perfRatio S (fun _ _ ↦ True) C s₀ p = (1 : WithTop ℝ) :=
    (MonotoneEquation.perfRatio_eq_one_iff S (fun _ _ ↦ True) C hs₀
      fun s' hs' _ ↦ hpos s' hs' p hp).2 ⟨trivial, hmin⟩
  exact hEq.le

/-- Strict compile-time dominance counterpart: if solver `s₀ ∈ S` has strictly smaller compile time
than solver `s ∈ S` on every problem in `P`, then the compile-time performance profile of `s` at
`τ = 1` equals `0`. -/
theorem compilePerfProfile_one_eq_zero_of_forall_lt {σ ι : Type*} (S : Finset σ) (P : Finset ι)
    (C : σ → ι → ℝ) {s₀ s : σ} (hs₀ : s₀ ∈ S) (hs : s ∈ S)
    (hpos : ∀ s' ∈ S, ∀ p ∈ P, 0 < C s' p)
    (hlt : ∀ p ∈ P, C s₀ p < C s p) :
    perfProfile S P (fun _ _ ↦ True) C s 1 = 0 := by
  classical
  rw [MonotoneEquation.perfProfile_one_eq S P (fun _ _ ↦ True) C hs
    fun s' hs' p hp _ ↦ hpos s' hs' p hp, div_eq_zero_iff]
  left
  norm_cast
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro p hp ⟨_, hEq⟩
  have hle := MonotoneEquation.minSolverCost_le S (fun _ _ ↦ True) C hs₀ (p := p) trivial
  linarith [hlt p hp]

/-- Large-`τ` solved-proportion identity: for `s ∈ S` and any threshold `τ` at least
`maxSolvedPerfRatio S P solves R`, the Dolan–Moré performance profile `perfProfile S P solves R s τ`
equals the exact fraction of problems in `P` solved by `s`. -/
theorem perfProfile_eq_solved_fraction_of_ge_maxSolvedPerfRatio {σ ι : Type*}
    (S : Finset σ) (P : Finset ι) (solves : σ → ι → Prop) (R : σ → ι → ℝ)
    {s : σ} {τ : ℝ} [DecidablePred (solves s)]
    (hs : s ∈ S) (hτ : maxSolvedPerfRatio S P solves R ≤ τ) :
    perfProfile S P solves R s τ = ((P.filter (solves s)).card : ℝ) / (P.card : ℝ) := by
  classical
  rw [MonotoneEquation.perfProfile_def]
  congr 3
  ext p
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro hp
  by_cases hsol : solves s p
  · rw [MonotoneEquation.perfRatio_of_solves S solves R hsol, WithTop.coe_le_coe]
    exact iff_of_true
      (le_trans (div_minSolverCost_le_maxSolvedPerfRatio S P solves R hs hp hsol) hτ) hsol
  · rw [MonotoneEquation.perfRatio_eq_top_of_not_solves S solves R hsol]
    simp [hsol]

/-- Base-2 logarithmic plot identity at integer exponents `k : ℕ`: whenever the failure cap
`β * maxSolvedPerfRatio S P solves R` strictly exceeds `2 ^ k`, `logPerfProfile` at `k` equals
`perfProfile` at `2 ^ k`. -/
theorem logPerfProfile_nat_eq_perfProfile_two_pow {σ ι : Type*}
    (S : Finset σ) (P : Finset ι) (solves : σ → ι → Prop) (R : σ → ι → ℝ)
    {β : ℝ} {s : σ} {k : ℕ}
    (hpos : ∀ s' ∈ S, ∀ p' ∈ P, solves s' p' → 0 < R s' p')
    (hs : s ∈ S) (hcap : (2 : ℝ) ^ k < β * maxSolvedPerfRatio S P solves R) :
    logPerfProfile S P solves R β s (k : ℝ) = perfProfile S P solves R s (2 ^ k) := by
  classical
  rw [logPerfProfile_def, MonotoneEquation.perfProfile_def]
  congr 3
  ext p
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro hp
  by_cases hsol : solves s p
  · have hr_pos : 0 < R s p / minSolverCost S solves R p :=
      div_pos (hpos s hs p hp hsol) (MonotoneEquation.minSolverCost_pos S solves R
        ⟨s, hs, hsol⟩ fun s' hs' hsol' ↦ hpos s' hs' p hp hsol')
    rw [cappedPerfRatio_of_solves S P solves R hsol,
      MonotoneEquation.perfRatio_of_solves S solves R hsol, WithTop.coe_le_coe,
      Real.logb_le_iff_le_rpow one_lt_two hr_pos, Real.rpow_natCast]
  · rw [cappedPerfRatio_of_not_solves S P solves R hsol,
      MonotoneEquation.perfRatio_eq_top_of_not_solves S solves R hsol]
    have hgt : (k : ℝ) < Real.logb 2 (β * maxSolvedPerfRatio S P solves R) := by
      have hk : Real.logb 2 ((2 : ℝ) ^ k) = (k : ℝ) := by
        rw [← Real.rpow_natCast, Real.logb_rpow zero_lt_two (by norm_num)]
      rw [← hk]
      exact Real.logb_lt_logb one_lt_two (by positivity) hcap
    exact ⟨fun hle ↦ absurd hle (not_le_of_gt hgt), by simp⟩

/-- Base-2 logarithmic plot correspondence across the experimental window `τ ∈ [0, 7]`
(`2 ^ τ ∈ [1, 2 ^ 7]`): for any cap multiplier `128 < β`, `logPerfProfile` agrees with
`perfProfile` at `2 ^ τ` throughout `[0, 7]`, taking endpoint values `perfProfile ... 1` at `τ = 0`
and `perfProfile ... 128` at `τ = 7`. -/
theorem logPerfProfile_plot_window_Icc_zero_seven {σ ι : Type*}
    (S : Finset σ) (P : Finset ι) (solves : σ → ι → Prop) (R : σ → ι → ℝ)
    {β : ℝ} {s : σ}
    (hex : ∃ s' ∈ S, ∃ p' ∈ P, solves s' p')
    (hpos : ∀ s' ∈ S, ∀ p' ∈ P, solves s' p' → 0 < R s' p')
    (hs : s ∈ S) (hβ : 128 < β) :
    (∀ τ ∈ Set.Icc (0 : ℝ) 7,
      (2 : ℝ) ^ τ ∈ Set.Icc (1 : ℝ) (2 ^ 7) ∧
        logPerfProfile S P solves R β s τ = perfProfile S P solves R s ((2 : ℝ) ^ τ)) ∧
    logPerfProfile S P solves R β s 0 = perfProfile S P solves R s 1 ∧
    logPerfProfile S P solves R β s 7 = perfProfile S P solves R s 128 := by
  have hmax : 1 ≤ maxSolvedPerfRatio S P solves R :=
    one_le_maxSolvedPerfRatio S P solves R hex hpos
  have hwin : ∀ τ ∈ Set.Icc (0 : ℝ) 7,
      (2 : ℝ) ^ τ ∈ Set.Icc (1 : ℝ) (2 ^ 7) ∧
        logPerfProfile S P solves R β s τ = perfProfile S P solves R s ((2 : ℝ) ^ τ) := by
    rintro τ ⟨hτ0, hτ7⟩
    have hrpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ τ := by
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hτ0
    have hrpow_le : (2 : ℝ) ^ τ ≤ (2 : ℝ) ^ (7 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num [hτ7])
    refine ⟨⟨hrpow_ge, hrpow_le⟩, ?_⟩
    classical
    rw [logPerfProfile_def, MonotoneEquation.perfProfile_def]
    congr 3
    ext p
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hp
    by_cases hsol : solves s p
    · have hr_pos : 0 < R s p / minSolverCost S solves R p :=
        div_pos (hpos s hs p hp hsol) (MonotoneEquation.minSolverCost_pos S solves R
          ⟨s, hs, hsol⟩ fun s' hs' hsol' ↦ hpos s' hs' p hp hsol')
      rw [cappedPerfRatio_of_solves S P solves R hsol,
        MonotoneEquation.perfRatio_of_solves S solves R hsol, WithTop.coe_le_coe,
        Real.logb_le_iff_le_rpow one_lt_two hr_pos]
    · rw [cappedPerfRatio_of_not_solves S P solves R hsol,
        MonotoneEquation.perfRatio_eq_top_of_not_solves S solves R hsol]
      have hcap_gt : (2 : ℝ) ^ τ < β * maxSolvedPerfRatio S P solves R := by
        have h128 : (2 : ℝ) ^ (7 : ℕ) = 128 := by norm_num
        nlinarith
      have hgt : τ < Real.logb 2 (β * maxSolvedPerfRatio S P solves R) := by
        have hτ_eq : Real.logb 2 ((2 : ℝ) ^ τ) = τ := Real.logb_rpow zero_lt_two (by norm_num)
        rw [← hτ_eq]
        exact Real.logb_lt_logb one_lt_two (Real.rpow_pos_of_pos zero_lt_two τ) hcap_gt
      exact ⟨fun hle ↦ absurd hle (not_le_of_gt hgt), by simp⟩
  have h0 : logPerfProfile S P solves R β s 0 = perfProfile S P solves R s 1 := by
    have := (hwin 0 ⟨le_rfl, by norm_num⟩).2
    rwa [Real.rpow_zero] at this
  have h7 : logPerfProfile S P solves R β s 7 = perfProfile S P solves R s 128 := by
    have := (hwin 7 ⟨by norm_num, le_rfl⟩).2
    rwa [show ((2 : ℝ) ^ (7 : ℝ)) = 128 by norm_num] at this
  exact ⟨hwin, h0, h7⟩

/-- Plot-window truncation: if a solver `s` solves problem `p` with runtime strictly exceeding
`128 * minSolverCost S solves R p` (for instance `> 250` times slower than the fastest solver on
`p`), then `p` does not appear on the `[1, 2 ^ 7]` performance-profile window. -/
theorem not_perfRatio_le_two_pow_seven_of_slow {σ ι : Type*}
    (S : Finset σ) (solves : σ → ι → Prop) (R : σ → ι → ℝ) {s : σ} {p : ι}
    (hs : s ∈ S) (hpos : ∀ s' ∈ S, solves s' p → 0 < R s' p)
    (hslow : 128 * minSolverCost S solves R p < R s p) :
    ¬ perfRatio S solves R s p ≤ (((2 : ℝ) ^ (7 : ℕ) : ℝ) : WithTop ℝ) := by
  by_cases hsol : solves s p
  · rw [MonotoneEquation.perfRatio_of_solves S solves R hsol, WithTop.coe_le_coe]
    have hm_pos := MonotoneEquation.minSolverCost_pos S solves R ⟨s, hs, hsol⟩ hpos
    rw [not_le, lt_div_iff₀ hm_pos]
    linarith [show ((2 : ℝ) ^ (7 : ℕ)) = 128 by norm_num]
  · rw [MonotoneEquation.perfRatio_eq_top_of_not_solves S solves R hsol]
    simp

end Profiles

/-! ### Section 3: Three-Solver Performance-Profile Rank Reversal -/

section RankReversal

/-- Three-solver, three-problem positive runtime matrix witnessing Dolan–Moré rank reversal when
comparing all three solvers `Fin 3` versus comparing solvers `1` and `2` directly:
- Problem `0`: costs `(2, 2, 12)`
- Problem `1`: costs `(1, 5, 4)`
- Problem `2`: costs `(1, 6, 5)`. -/
def rankReversalCost (s p : Fin 3) : ℝ :=
  if p = 0 then (if s = 0 then 2 else if s = 1 then 2 else 12)
  else if p = 1 then (if s = 0 then 1 else if s = 1 then 5 else 4)
  else (if s = 0 then 1 else if s = 1 then 6 else 5)

theorem rankReversalCost_def (s p : Fin 3) :
    rankReversalCost s p =
      if p = 0 then (if s = 0 then 2 else if s = 1 then 2 else 12)
      else if p = 1 then (if s = 0 then 1 else if s = 1 then 5 else 4)
      else (if s = 0 then 1 else if s = 1 then 6 else 5) := rfl

/-- Strict positivity of every entry of `rankReversalCost`. -/
theorem rankReversalCost_pos (s p : Fin 3) : 0 < rankReversalCost s p := by
  fin_cases s <;> fin_cases p <;> norm_num [rankReversalCost]

private lemma minSolverCost_true_eq {σ ι : Type*} {S : Finset σ} {cost : σ → ι → ℝ}
    {p : ι} {c : ℝ} (hex : ∃ s ∈ S, cost s p = c) (hle : ∀ s ∈ S, c ≤ cost s p) :
    minSolverCost S (fun _ _ ↦ True) cost p = c := by
  obtain ⟨s, hs, rfl⟩ := hex
  exact le_antisymm (MonotoneEquation.minSolverCost_le S (fun _ _ ↦ True) cost hs trivial)
    (MonotoneEquation.le_minSolverCost S (fun _ _ ↦ True) cost ⟨s, hs, trivial⟩
      fun s' hs' _ ↦ hle s' hs')

private lemma perfRatio_true_eq {σ ι : Type*} (S : Finset σ) (cost : σ → ι → ℝ)
    (s : σ) (p : ι) (r : ℝ) {m : ℝ} (hm : minSolverCost S (fun _ _ ↦ True) cost p = m)
    (hr : cost s p / m = r) :
    perfRatio S (fun _ _ ↦ True) cost s p = (r : WithTop ℝ) := by
  rw [MonotoneEquation.perfRatio_of_solves S (fun _ _ ↦ True) cost trivial, hm, hr]

private lemma perfProfile_fin3_eq_sum (S : Finset (Fin 3)) (s : Fin 3) (τ : ℝ) :
    perfProfile S (Finset.univ : Finset (Fin 3)) (fun _ _ ↦ True) rankReversalCost s τ =
      (((if perfRatio S (fun _ _ ↦ True) rankReversalCost s 0 ≤ (τ : WithTop ℝ) then 1 else 0) +
        (if perfRatio S (fun _ _ ↦ True) rankReversalCost s 1 ≤ (τ : WithTop ℝ) then 1 else 0) +
        (if perfRatio S (fun _ _ ↦ True) rankReversalCost s 2 ≤ (τ : WithTop ℝ) then 1 else 0) :
          ℕ) : ℝ) / 3 := by
  classical
  rw [MonotoneEquation.perfProfile_def, Finset.card_filter, Fin.sum_univ_three]
  norm_num

private lemma minSolverCost_S3_zero :
    minSolverCost (Finset.univ : Finset (Fin 3)) (fun _ _ ↦ True) rankReversalCost 0 = 2 :=
  minSolverCost_true_eq ⟨0, Finset.mem_univ _, by norm_num [rankReversalCost]⟩
    fun s _ ↦ by fin_cases s <;> norm_num [rankReversalCost]

private lemma minSolverCost_S3_one :
    minSolverCost (Finset.univ : Finset (Fin 3)) (fun _ _ ↦ True) rankReversalCost 1 = 1 :=
  minSolverCost_true_eq ⟨0, Finset.mem_univ _, by norm_num [rankReversalCost]⟩
    fun s _ ↦ by fin_cases s <;> norm_num [rankReversalCost]

private lemma minSolverCost_S3_two :
    minSolverCost (Finset.univ : Finset (Fin 3)) (fun _ _ ↦ True) rankReversalCost 2 = 1 :=
  minSolverCost_true_eq ⟨0, Finset.mem_univ _, by norm_num [rankReversalCost]⟩
    fun s _ ↦ by fin_cases s <;> norm_num [rankReversalCost]

private lemma minSolverCost_S12_zero :
    minSolverCost ({1, 2} : Finset (Fin 3)) (fun _ _ ↦ True) rankReversalCost 0 = 2 :=
  minSolverCost_true_eq ⟨1, by simp, by norm_num [rankReversalCost]⟩
    fun s hs ↦ by fin_cases s <;> simp at hs <;> norm_num [rankReversalCost]

private lemma minSolverCost_S12_one :
    minSolverCost ({1, 2} : Finset (Fin 3)) (fun _ _ ↦ True) rankReversalCost 1 = 4 :=
  minSolverCost_true_eq ⟨2, by simp, by norm_num [rankReversalCost]⟩
    fun s hs ↦ by fin_cases s <;> simp at hs <;> norm_num [rankReversalCost]

private lemma minSolverCost_S12_two :
    minSolverCost ({1, 2} : Finset (Fin 3)) (fun _ _ ↦ True) rankReversalCost 2 = 5 :=
  minSolverCost_true_eq ⟨2, by simp, by norm_num [rankReversalCost]⟩
    fun s hs ↦ by fin_cases s <;> simp at hs <;> norm_num [rankReversalCost]

/-- Dolan–Moré performance-profile rank reversal on `rankReversalCost`:
1. Across all three solvers `S₃ = Finset.univ`, solver `0` globally dominates solver `1` and
   solver `1` globally dominates solver `2` at every threshold `τ : ℝ`, with strict separation
   `(1, 1 / 3, 0)` throughout `τ ∈ [1, 4)` (making solver `1` second best and solver `2` third
   best).
2. When solvers `1` and `2` are compared directly on `S₁₂ = {1, 2}`, solver `2` achieves `2 / 3`
   while solver `1` achieves `1 / 3` throughout `τ ∈ [1, 6 / 5)` (reversing their order). -/
theorem rankReversal_three_vs_two_solvers :
    let S₃ : Finset (Fin 3) := Finset.univ
    let P₃ : Finset (Fin 3) := Finset.univ
    let S₁₂ : Finset (Fin 3) := {1, 2}
    (∀ τ : ℝ, perfProfile S₃ P₃ (fun _ _ ↦ True) rankReversalCost 2 τ ≤
      perfProfile S₃ P₃ (fun _ _ ↦ True) rankReversalCost 1 τ) ∧
    (∀ τ : ℝ, perfProfile S₃ P₃ (fun _ _ ↦ True) rankReversalCost 1 τ ≤
      perfProfile S₃ P₃ (fun _ _ ↦ True) rankReversalCost 0 τ) ∧
    (∀ τ ∈ Set.Ico (1 : ℝ) 4,
      perfProfile S₃ P₃ (fun _ _ ↦ True) rankReversalCost 0 τ = 1 ∧
      perfProfile S₃ P₃ (fun _ _ ↦ True) rankReversalCost 1 τ = 1 / 3 ∧
      perfProfile S₃ P₃ (fun _ _ ↦ True) rankReversalCost 2 τ = 0) ∧
    (∀ τ ∈ Set.Ico (1 : ℝ) (6 / 5),
      perfProfile S₁₂ P₃ (fun _ _ ↦ True) rankReversalCost 2 τ = 2 / 3 ∧
      perfProfile S₁₂ P₃ (fun _ _ ↦ True) rankReversalCost 1 τ = 1 / 3) := by
  dsimp only
  set S₃ : Finset (Fin 3) := Finset.univ
  set S₁₂ : Finset (Fin 3) := {1, 2}
  have hr3_00 := perfRatio_true_eq S₃ rankReversalCost 0 0 1 minSolverCost_S3_zero
    (by norm_num [rankReversalCost])
  have hr3_01 := perfRatio_true_eq S₃ rankReversalCost 0 1 1 minSolverCost_S3_one
    (by norm_num [rankReversalCost])
  have hr3_02 := perfRatio_true_eq S₃ rankReversalCost 0 2 1 minSolverCost_S3_two
    (by norm_num [rankReversalCost])
  have hr3_10 := perfRatio_true_eq S₃ rankReversalCost 1 0 1 minSolverCost_S3_zero
    (by norm_num [rankReversalCost])
  have hr3_11 := perfRatio_true_eq S₃ rankReversalCost 1 1 5 minSolverCost_S3_one
    (by norm_num [rankReversalCost])
  have hr3_12 := perfRatio_true_eq S₃ rankReversalCost 1 2 6 minSolverCost_S3_two
    (by norm_num [rankReversalCost])
  have hr3_20 := perfRatio_true_eq S₃ rankReversalCost 2 0 6 minSolverCost_S3_zero
    (by norm_num [rankReversalCost])
  have hr3_21 := perfRatio_true_eq S₃ rankReversalCost 2 1 4 minSolverCost_S3_one
    (by norm_num [rankReversalCost])
  have hr3_22 := perfRatio_true_eq S₃ rankReversalCost 2 2 5 minSolverCost_S3_two
    (by norm_num [rankReversalCost])
  have hr12_10 := perfRatio_true_eq S₁₂ rankReversalCost 1 0 1 minSolverCost_S12_zero
    (by norm_num [rankReversalCost])
  have hr12_11 := perfRatio_true_eq S₁₂ rankReversalCost 1 1 (5 / 4) minSolverCost_S12_one
    (by norm_num [rankReversalCost])
  have hr12_12 := perfRatio_true_eq S₁₂ rankReversalCost 1 2 (6 / 5) minSolverCost_S12_two
    (by norm_num [rankReversalCost])
  have hr12_20 := perfRatio_true_eq S₁₂ rankReversalCost 2 0 6 minSolverCost_S12_zero
    (by norm_num [rankReversalCost])
  have hr12_21 := perfRatio_true_eq S₁₂ rankReversalCost 2 1 1 minSolverCost_S12_one
    (by norm_num [rankReversalCost])
  have hr12_22 := perfRatio_true_eq S₁₂ rankReversalCost 2 2 1 minSolverCost_S12_two
    (by norm_num [rankReversalCost])
  refine ⟨fun τ ↦ ?_, fun τ ↦ ?_, ?_, ?_⟩
  · rw [perfProfile_fin3_eq_sum S₃ 2 τ, perfProfile_fin3_eq_sum S₃ 1 τ,
      hr3_20, hr3_21, hr3_22, hr3_10, hr3_11, hr3_12]
    simp only [WithTop.coe_le_coe]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    exact_mod_cast (by
      have h41 : (if (4 : ℝ) ≤ τ then 1 else 0) ≤ (if (1 : ℝ) ≤ τ then 1 else 0) := by
        split_ifs <;> linarith
      omega :
        (if (6 : ℝ) ≤ τ then 1 else 0) + (if (4 : ℝ) ≤ τ then 1 else 0) +
          (if (5 : ℝ) ≤ τ then 1 else 0) ≤
        (if (1 : ℝ) ≤ τ then 1 else 0) + (if (5 : ℝ) ≤ τ then 1 else 0) +
          (if (6 : ℝ) ≤ τ then 1 else 0))
  · rw [perfProfile_fin3_eq_sum S₃ 1 τ, perfProfile_fin3_eq_sum S₃ 0 τ,
      hr3_10, hr3_11, hr3_12, hr3_00, hr3_01, hr3_02]
    simp only [WithTop.coe_le_coe]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    exact_mod_cast (by
      have h51 : (if (5 : ℝ) ≤ τ then 1 else 0) ≤ (if (1 : ℝ) ≤ τ then 1 else 0) := by
        split_ifs <;> linarith
      have h61 : (if (6 : ℝ) ≤ τ then 1 else 0) ≤ (if (1 : ℝ) ≤ τ then 1 else 0) := by
        split_ifs <;> linarith
      omega :
        (if (1 : ℝ) ≤ τ then 1 else 0) + (if (5 : ℝ) ≤ τ then 1 else 0) +
          (if (6 : ℝ) ≤ τ then 1 else 0) ≤
        (if (1 : ℝ) ≤ τ then 1 else 0) + (if (1 : ℝ) ≤ τ then 1 else 0) +
          (if (1 : ℝ) ≤ τ then 1 else 0))
  · rintro τ ⟨hτ1, hτ4⟩
    rw [perfProfile_fin3_eq_sum S₃ 0 τ, perfProfile_fin3_eq_sum S₃ 1 τ,
      perfProfile_fin3_eq_sum S₃ 2 τ,
      hr3_00, hr3_01, hr3_02, hr3_10, hr3_11, hr3_12, hr3_20, hr3_21, hr3_22]
    simp only [WithTop.coe_le_coe, hτ1, ↓reduceIte,
      show ¬ (4 : ℝ) ≤ τ by linarith, show ¬ (5 : ℝ) ≤ τ by linarith,
      show ¬ (6 : ℝ) ≤ τ by linarith]
    norm_num
  · rintro τ ⟨hτ1, hτ65⟩
    rw [perfProfile_fin3_eq_sum S₁₂ 2 τ, perfProfile_fin3_eq_sum S₁₂ 1 τ,
      hr12_20, hr12_21, hr12_22, hr12_10, hr12_11, hr12_12]
    simp only [WithTop.coe_le_coe, hτ1, ↓reduceIte,
      show ¬ (6 : ℝ) ≤ τ by linarith, show ¬ (5 / 4 : ℝ) ≤ τ by linarith,
      show ¬ (6 / 5 : ℝ) ≤ τ by linarith]
    norm_num

/-- Existential formulation of three-solver Dolan–Moré performance-profile rank reversal: there
exists a strictly positive `3 × 3` runtime matrix `R` on which solver `1` globally dominates
solver `2` across all `τ : ℝ` (and strictly dominates solver `2` on `[1, 4)`) in the three-solver
comparison, yet solver `2` strictly dominates solver `1` on `[1, 6 / 5)` in their direct pairwise
comparison. -/
theorem exists_three_solver_perfProfile_rank_reversal :
    ∃ R : Fin 3 → Fin 3 → ℝ,
      (∀ s p, 0 < R s p) ∧
      (∀ τ : ℝ,
        perfProfile Finset.univ Finset.univ (fun _ _ ↦ True) R 2 τ ≤
          perfProfile Finset.univ Finset.univ (fun _ _ ↦ True) R 1 τ) ∧
      (∀ τ : ℝ,
        perfProfile Finset.univ Finset.univ (fun _ _ ↦ True) R 1 τ ≤
          perfProfile Finset.univ Finset.univ (fun _ _ ↦ True) R 0 τ) ∧
      (∀ τ ∈ Set.Ico (1 : ℝ) 4,
        perfProfile Finset.univ Finset.univ (fun _ _ ↦ True) R 2 τ <
          perfProfile Finset.univ Finset.univ (fun _ _ ↦ True) R 1 τ ∧
        perfProfile Finset.univ Finset.univ (fun _ _ ↦ True) R 1 τ <
          perfProfile Finset.univ Finset.univ (fun _ _ ↦ True) R 0 τ) ∧
      (∀ τ ∈ Set.Ico (1 : ℝ) (6 / 5),
        perfProfile ({1, 2} : Finset (Fin 3)) Finset.univ (fun _ _ ↦ True) R 1 τ <
          perfProfile ({1, 2} : Finset (Fin 3)) Finset.univ (fun _ _ ↦ True) R 2 τ) := by
  obtain ⟨hle21, hle10, hS3, hS12⟩ := rankReversal_three_vs_two_solvers
  refine ⟨rankReversalCost, rankReversalCost_pos, hle21, hle10, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · obtain ⟨h0, h1, h2⟩ := hS3 τ hτ
    rw [h0, h1, h2]
    norm_num
  · obtain ⟨h2, h1⟩ := hS12 τ hτ
    rw [h1, h2]
    norm_num

end RankReversal

end Papers.arxiv_2402_09983
