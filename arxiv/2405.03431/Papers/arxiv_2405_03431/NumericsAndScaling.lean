module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fajman, Maciej Maliborski, Maximilian
   Ofner, Todd Oliynyk, Zoe Wyatt, "Phase transition between shock formation and stability in
   cosmological fluids", arXiv:2405.03431 (v1), https://arxiv.org/abs/2405.03431v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2405_03431.FluidSystem
public import Papers.arxiv_2405_03431.RelativisticEuler
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Pseudospectral Diagnostics, Benchmark Data, and Breaking-Time Scaling Laws

Formalizes the numerical diagnostics, benchmark initial data, parameter-space test points,
asymptotic breaking-time scaling laws, and parameter-boundary behavior from Section IV of
`arXiv:2405.03431v1`, proved completely under standard Lean axioms.

## Source correspondence

- Section IV (`fluid_instabilities.tex:378-444`), and `\label{eq:scaling2}`.

## Source comparison notes

- At `fluid_instabilities.tex:425`, the combined breaking-time formula prints a positive exponent
  $\varepsilon^{(K + 2/3)/(\alpha_*(K) - \alpha)}$, which tends to $0$ as $\varepsilon \to 0^+$
  (`tendsto_printedSubcriticalBreakingTimeScale_zero`) and stays $< 1$ on $(0, 1)$, contrasting with
  `\label{eq:scaling1}` and `\label{fig:n3n4}`; exponentiating `\label{eq:scaling1}` and
  `\label{eq:scaling2}` gives the negative-exponent `subcriticalBreakingTimeScale` diverging to
  $+\infty$ as $\varepsilon \to 0^+$.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_03431

open scoped Topology

/-! ### 1. Pseudospectral Collocation Grid and Logarithmic Time -/

/-- Fourier pseudospectral collocation point $x_j = 2\pi j / N$ on $[0, 2\pi)$. -/
def collocationGridPoint (N j : ℕ) : ℝ := 2 * Real.pi * (j : ℝ) / (N : ℝ)
theorem collocationGridPoint_def :
    collocationGridPoint = fun N j : ℕ ↦ 2 * Real.pi * (j : ℝ) / (N : ℝ) := by rfl
@[simp, grind =] theorem collocationGridPoint_apply (N j : ℕ) :
    collocationGridPoint N j = 2 * Real.pi * (j : ℝ) / (N : ℝ) := by rfl

theorem collocationGridPoint_zero (N : ℕ) : collocationGridPoint N 0 = 0 := by simp
theorem collocationGridPoint_nonneg (N j : ℕ) : 0 ≤ collocationGridPoint N j := by
  rw [collocationGridPoint_apply]; positivity
theorem collocationGridPoint_lt_two_pi {N j : ℕ} (hj : j < N) :
    collocationGridPoint N j < 2 * Real.pi := by
  rw [collocationGridPoint_apply, div_lt_iff₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < N)]
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hj) Real.two_pi_pos
theorem collocationGridPoint_mem_Ico {N j : ℕ} (hj : j < N) :
    collocationGridPoint N j ∈ Set.Ico 0 (2 * Real.pi) :=
  ⟨collocationGridPoint_nonneg N j, collocationGridPoint_lt_two_pi hj⟩
theorem collocationGridPoint_succ_sub (N j : ℕ) :
    collocationGridPoint N (j + 1) - collocationGridPoint N j = 2 * Real.pi / (N : ℝ) := by
  simp only [collocationGridPoint_apply, Nat.cast_add, Nat.cast_one]; ring
theorem strictMono_collocationGridPoint {N : ℕ} (hN : 0 < N) :
    StrictMono (collocationGridPoint N) := fun _ _ hab ↦ by
  simp only [collocationGridPoint_apply]
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hab) Real.two_pi_pos) (Nat.cast_pos.mpr hN)
theorem collocationGridPoint_128_mem_Ico {j : ℕ} (hj : j < 128) :
    collocationGridPoint 128 j ∈ Set.Ico 0 (2 * Real.pi) := collocationGridPoint_mem_Ico hj
theorem collocationGridPoint_128_spacing (j : ℕ) :
    collocationGridPoint 128 (j + 1) - collocationGridPoint 128 j = Real.pi / 64 := by
  rw [collocationGridPoint_succ_sub]; norm_num; ring

/-- Logarithmic time coordinate $\tau(t) = \ln t$ used in numerical integration. -/
def logarithmicTime (t : ℝ) : ℝ := Real.log t
theorem logarithmicTime_def : logarithmicTime = fun t ↦ Real.log t := by rfl
@[simp, grind =] theorem logarithmicTime_apply (t : ℝ) : logarithmicTime t = Real.log t := by rfl

theorem logarithmicTime_one : logarithmicTime 1 = 0 := by simp
theorem strictMonoOn_logarithmicTime_Ioi : StrictMonoOn logarithmicTime (Set.Ioi 0) :=
  fun _ ha _ _ hab ↦ Real.log_lt_log ha hab
theorem hasDerivAt_logarithmicTime {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt logarithmicTime t⁻¹ t := by
  rw [logarithmicTime_def]; exact Real.hasDerivAt_log ht
theorem exp_logarithmicTime {t : ℝ} (ht : 0 < t) : Real.exp (logarithmicTime t) = t :=
  Real.exp_log ht
theorem logarithmicTime_exp (τ : ℝ) : logarithmicTime (Real.exp τ) = τ := Real.log_exp τ
theorem logarithmicTime_nonneg_of_one_le {t : ℝ} (ht : 1 ≤ t) : 0 ≤ logarithmicTime t :=
  Real.log_nonneg ht
theorem tendsto_logarithmicTime_atTop :
    Filter.Tendsto logarithmicTime Filter.atTop Filter.atTop := by
  rw [logarithmicTime_def]; exact Real.tendsto_log_atTop

/-! ### 2. Diagnostic Sobolev Ratio and Shock-Formation Thresholds -/

/-- Diagnostic Sobolev norm ratio $\|(v, L)\|_3 / \|(v, L)\|_0$ monitored during evolution. -/
def diagnosticSobolevRatio (K : ℝ) (v L : ℝ → ℝ) : ℝ :=
  weightedSobolevEnergy K 3 v L / weightedSobolevEnergy K 0 v L
theorem diagnosticSobolevRatio_def : diagnosticSobolevRatio = fun K v L ↦
    weightedSobolevEnergy K 3 v L / weightedSobolevEnergy K 0 v L := by rfl
@[simp, grind =] theorem diagnosticSobolevRatio_apply (K : ℝ) (v L : ℝ → ℝ) :
    diagnosticSobolevRatio K v L =
      weightedSobolevEnergy K 3 v L / weightedSobolevEnergy K 0 v L := by rfl

theorem diagnosticSobolevRatio_nonneg {K : ℝ} (hK : 0 ≤ K) (v L : ℝ → ℝ) :
    0 ≤ diagnosticSobolevRatio K v L :=
  div_nonneg (weightedSobolevEnergy_nonneg hK 3 v L) (weightedSobolevEnergy_nonneg hK 0 v L)

/-- Smooth-state criterion: positive base energy $\|(v, L)\|_0 > 0$ and ratio $< 10^{-3}$. -/
def IsSmoothRatioState (K : ℝ) (v L : ℝ → ℝ) : Prop :=
  0 < weightedSobolevEnergy K 0 v L ∧ diagnosticSobolevRatio K v L < (10 : ℝ) ^ (-3 : ℤ)
theorem isSmoothRatioState_def : IsSmoothRatioState = fun K v L ↦
    0 < weightedSobolevEnergy K 0 v L ∧ diagnosticSobolevRatio K v L < (10 : ℝ) ^ (-3 : ℤ) := by
  rfl
@[simp, grind =] theorem isSmoothRatioState_iff (K : ℝ) (v L : ℝ → ℝ) :
    IsSmoothRatioState K v L ↔
      0 < weightedSobolevEnergy K 0 v L ∧ diagnosticSobolevRatio K v L < (10 : ℝ) ^ (-3 : ℤ) := by
  rfl

/-- Shock-forming criterion: positive base energy $\|(v, L)\|_0 > 0$ and ratio $> 10^6$. -/
def IsShockFormingRatioState (K : ℝ) (v L : ℝ → ℝ) : Prop :=
  0 < weightedSobolevEnergy K 0 v L ∧ (10 : ℝ) ^ (6 : ℕ) < diagnosticSobolevRatio K v L
theorem isShockFormingRatioState_def : IsShockFormingRatioState = fun K v L ↦
    0 < weightedSobolevEnergy K 0 v L ∧ (10 : ℝ) ^ (6 : ℕ) < diagnosticSobolevRatio K v L := by
  rfl
@[simp, grind =] theorem isShockFormingRatioState_iff (K : ℝ) (v L : ℝ → ℝ) :
    IsShockFormingRatioState K v L ↔
      0 < weightedSobolevEnergy K 0 v L ∧ (10 : ℝ) ^ (6 : ℕ) < diagnosticSobolevRatio K v L := by
  rfl

/-- Smooth and shock-forming ratio thresholds are mutually exclusive. -/
theorem not_isSmoothRatioState_and_isShockFormingRatioState (K : ℝ) (v L : ℝ → ℝ) :
    ¬ (IsSmoothRatioState K v L ∧ IsShockFormingRatioState K v L) := by
  rintro ⟨⟨_, hsm⟩, ⟨_, hsh⟩⟩
  have h10 : (10 : ℝ) ^ (-3 : ℤ) < (10 : ℝ) ^ (6 : ℕ) := by norm_num
  linarith

/-- The zero profile $(0, 0)$ satisfies neither threshold because its base energy vanishes. -/
theorem not_threshold_zero (K : ℝ) :
    ¬ IsSmoothRatioState K (fun _ ↦ 0) (fun _ ↦ 0) ∧
      ¬ IsShockFormingRatioState K (fun _ ↦ 0) (fun _ ↦ 0) := by
  have hz : weightedSobolevEnergy K 0 (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
    simp [weightedSobolevEnergy_apply, periodicL2Sq_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linarith [h.1]

/-! ### 3. Sinusoidal Benchmark Initial Data and Parameter-Space Test Points -/

/-- Benchmark sinusoidal initial velocity profile $v_0(x) = \varepsilon \sin x$ at $t = 1$. -/
def sinusoidalInitVel (ε x : ℝ) : ℝ := ε * Real.sin x
theorem sinusoidalInitVel_def : sinusoidalInitVel = fun ε x ↦ ε * Real.sin x := by rfl
@[simp, grind =] theorem sinusoidalInitVel_apply (ε x : ℝ) :
    sinusoidalInitVel ε x = ε * Real.sin x := by rfl

/-- Benchmark zero initial logarithmic density profile $L_0(x) = 0$ at $t = 1$. -/
def sinusoidalInitLogRho (_ : ℝ) : ℝ := 0
theorem sinusoidalInitLogRho_def : sinusoidalInitLogRho = fun _ ↦ (0 : ℝ) := by rfl
@[simp, grind =] theorem sinusoidalInitLogRho_apply (x : ℝ) :
    sinusoidalInitLogRho x = 0 := by rfl

theorem periodic_sinusoidalInitVel (ε : ℝ) :
    Function.Periodic (sinusoidalInitVel ε) (2 * Real.pi) := fun x ↦ by
  simp [Real.sin_add_two_pi]
theorem periodic_sinusoidalInitLogRho :
    Function.Periodic sinusoidalInitLogRho (2 * Real.pi) := fun _ ↦ rfl
theorem contDiff_sinusoidalInitVel (ε : ℝ) : ContDiff ℝ ⊤ (sinusoidalInitVel ε) := by
  rw [sinusoidalInitVel_def]; exact contDiff_const.mul Real.contDiff_sin
theorem contDiff_sinusoidalInitLogRho : ContDiff ℝ ⊤ sinusoidalInitLogRho := by
  rw [sinusoidalInitLogRho_def]; exact contDiff_const
theorem abs_sinusoidalInitVel_le (ε x : ℝ) : |sinusoidalInitVel ε x| ≤ |ε| := by
  rw [sinusoidalInitVel_apply, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg ε) (Real.abs_sin_le_one x)
theorem abs_sinusoidalInitVel_lt_one {ε : ℝ} (hε : |ε| < 1) (x : ℝ) :
    |sinusoidalInitVel ε x| < 1 := (abs_sinusoidalInitVel_le ε x).trans_lt hε
theorem periodicMean2Pi_sinusoidalInitVel (ε : ℝ) :
    periodicMean2Pi (sinusoidalInitVel ε) = 0 := by
  rw [periodicMean2Pi_apply, sinusoidalInitVel_def, intervalIntegral.integral_const_mul,
    integral_sin, Real.cos_zero, Real.cos_two_pi, sub_self, mul_zero, mul_zero]
theorem periodicMean2Pi_sinusoidalInitLogRho :
    periodicMean2Pi sinusoidalInitLogRho = 0 := by
  rw [sinusoidalInitLogRho_def, periodicMean2Pi_const]

/-- Exact squared periodic $L^2$ norm $\int_0^{2\pi} \sin^2 x\,dx = \pi$. -/
theorem periodicL2Sq_sin : periodicL2Sq Real.sin = Real.pi := by
  rw [periodicL2Sq_apply, integral_sin_sq]
  simp only [Real.sin_zero, Real.cos_zero, mul_one, Real.sin_two_pi, Real.cos_two_pi,
    sub_self, sub_zero]
  ring

/-- Exact squared periodic $L^2$ norm $\int_0^{2\pi} \cos^2 x\,dx = \pi$. -/
theorem periodicL2Sq_cos : periodicL2Sq Real.cos = Real.pi := by
  rw [periodicL2Sq_apply, integral_cos_sq]
  simp only [Real.cos_two_pi, Real.sin_two_pi, mul_zero, Real.cos_zero, Real.sin_zero,
    sub_self, sub_zero]
  ring

theorem iteratedDeriv_sinusoidalInitVel (k : ℕ) (ε : ℝ) :
    iteratedDeriv k (sinusoidalInitVel ε) = fun x ↦ ε * iteratedDeriv k Real.sin x := by
  induction k with
  | zero => ext x; simp [sinusoidalInitVel_apply]
  | succ k ih =>
    ext x
    rw [iteratedDeriv_succ, ih, deriv_const_mul _ (Real.differentiable_iteratedDeriv_sin k x),
      iteratedDeriv_succ]

theorem iteratedDeriv_sinusoidalInitLogRho (k : ℕ) :
    iteratedDeriv k sinusoidalInitLogRho = fun _ ↦ 0 := by
  induction k with
  | zero => ext x; simp [sinusoidalInitLogRho_apply]
  | succ k ih => ext x; rw [iteratedDeriv_succ, ih, deriv_const]

theorem deriv_sinusoidalInitVel (ε x : ℝ) :
    deriv (sinusoidalInitVel ε) x = ε * Real.cos x := by
  simpa [iteratedDeriv_one] using congr_fun (iteratedDeriv_sinusoidalInitVel 1 ε) x

theorem second_deriv_sinusoidalInitVel (ε x : ℝ) :
    deriv (deriv (sinusoidalInitVel ε)) x = -(ε * Real.sin x) := by
  have h := congr_fun (iteratedDeriv_sinusoidalInitVel 2 ε) x
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h
  have hs : iteratedDeriv (2 * 1) Real.sin x = -Real.sin x := by
    rw [Real.iteratedDeriv_even_sin]; simp
  rw [show (2 : ℕ) = 2 * 1 by rfl, hs] at h
  linarith

private lemma periodicL2Sq_const_mul (c : ℝ) (g : ℝ → ℝ) :
    periodicL2Sq (fun x ↦ c * g x) = c ^ 2 * periodicL2Sq g := by
  simp only [periodicL2Sq_apply, mul_pow, intervalIntegral.integral_const_mul]

/-- Exact squared periodic $L^2$ norm of every $k$-th derivative of $v_0(x) = \varepsilon \sin x$.
-/
theorem periodicL2Sq_iteratedDeriv_sinusoidalInitVel (k : ℕ) (ε : ℝ) :
    periodicL2Sq (iteratedDeriv k (sinusoidalInitVel ε)) = Real.pi * ε ^ 2 := by
  rw [iteratedDeriv_sinusoidalInitVel]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hsin : (fun x ↦ ε * iteratedDeriv (2 * m) Real.sin x) =
        fun x ↦ (ε * (-1 : ℝ) ^ m) * Real.sin x := by
      ext x; rw [Real.iteratedDeriv_even_sin m]; simp [mul_assoc]
    rw [hsin, periodicL2Sq_const_mul, periodicL2Sq_sin, mul_pow, ← pow_mul, mul_comm m 2,
      pow_mul, neg_one_sq, one_pow, mul_one, mul_comm]
  · have hcos : (fun x ↦ ε * iteratedDeriv (2 * m + 1) Real.sin x) =
        fun x ↦ (ε * (-1 : ℝ) ^ m) * Real.cos x := by
      ext x; rw [Real.iteratedDeriv_odd_sin m]; simp [mul_assoc]
    rw [hcos, periodicL2Sq_const_mul, periodicL2Sq_cos, mul_pow, ← pow_mul, mul_comm m 2,
      pow_mul, neg_one_sq, one_pow, mul_one, mul_comm]

theorem periodicL2Sq_iteratedDeriv_sinusoidalInitLogRho (k : ℕ) :
    periodicL2Sq (iteratedDeriv k sinusoidalInitLogRho) = 0 := by
  rw [iteratedDeriv_sinusoidalInitLogRho, periodicL2Sq_apply]; simp

/-- Exact second-order perturbation norm $\|(v_0, L_0)\|_{(2)} = 2\sqrt{\pi}|\varepsilon|$ for
sinusoidal initial data. -/
theorem perturbationH2Norm_sinusoidalInit (ε : ℝ) :
    perturbationH2Norm (sinusoidalInitVel ε) sinusoidalInitLogRho =
      2 * Real.sqrt Real.pi * |ε| := by
  have hd1 : deriv (sinusoidalInitVel ε) = iteratedDeriv 1 (sinusoidalInitVel ε) := by
    rw [iteratedDeriv_one]
  have hd2 : deriv (deriv (sinusoidalInitVel ε)) = iteratedDeriv 2 (sinusoidalInitVel ε) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hL1 : deriv sinusoidalInitLogRho = fun _ ↦ 0 := by
    ext x; rw [sinusoidalInitLogRho_def, deriv_const]
  have hL2 : deriv (deriv sinusoidalInitLogRho) = fun _ ↦ 0 := by ext x; rw [hL1, deriv_const]
  have hn (k : ℕ) :
      periodicL2Norm (iteratedDeriv k (sinusoidalInitVel ε)) = Real.sqrt Real.pi * |ε| := by
    rw [periodicL2Norm_apply, periodicL2Sq_iteratedDeriv_sinusoidalInitVel,
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq_eq_abs]
  rw [perturbationH2Norm_apply, hd2, hd1, hn 1, hn 2, hL2, hL1]
  simp [periodicL2Norm_apply, periodicL2Sq_apply]; ring

/-- Exact $k$-th order weighted Sobolev energy $\|(v_0, L_0)\|_k = (1 + K)^2 \pi \varepsilon^2$
for sinusoidal initial data. -/
theorem weightedSobolevEnergy_sinusoidalInit (K : ℝ) (k : ℕ) (ε : ℝ) :
    weightedSobolevEnergy K k (sinusoidalInitVel ε) sinusoidalInitLogRho =
      (1 + K) ^ 2 * Real.pi * ε ^ 2 := by
  rw [weightedSobolevEnergy_apply, periodicL2Sq_iteratedDeriv_sinusoidalInitVel,
    periodicL2Sq_iteratedDeriv_sinusoidalInitLogRho, mul_zero, add_zero, mul_assoc]

/-- For $K \ge 0$ and $\varepsilon \ne 0$, the initial diagnostic ratio equals $1$. -/
theorem diagnosticSobolevRatio_sinusoidalInit {K ε : ℝ} (hK : 0 ≤ K) (hε : ε ≠ 0) :
    diagnosticSobolevRatio K (sinusoidalInitVel ε) sinusoidalInitLogRho = 1 := by
  rw [diagnosticSobolevRatio_apply, weightedSobolevEnergy_sinusoidalInit,
    weightedSobolevEnergy_sinusoidalInit]
  have h1K : 0 < 1 + K := by linarith
  have hpi := Real.pi_pos
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  exact div_self (by positivity)

/-- Sinusoidal initial data triggers neither the smooth nor the shock-forming ratio threshold. -/
theorem not_threshold_sinusoidalInit {K : ℝ} (hK : 0 ≤ K) (ε : ℝ) :
    ¬ IsSmoothRatioState K (sinusoidalInitVel ε) sinusoidalInitLogRho ∧
      ¬ IsShockFormingRatioState K (sinusoidalInitVel ε) sinusoidalInitLogRho := by
  by_cases hε : ε = 0
  · subst hε
    have hz : weightedSobolevEnergy K 0 (sinusoidalInitVel 0) sinusoidalInitLogRho = 0 := by
      rw [weightedSobolevEnergy_sinusoidalInit]; ring
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linarith [h.1]
  · have hr := diagnosticSobolevRatio_sinusoidalInit hK hε
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hlt : (1 : ℝ) < (10 : ℝ) ^ (-3 : ℤ) := hr ▸ h.2; norm_num at hlt
    · have hgt : (10 : ℝ) ^ (6 : ℕ) < (1 : ℝ) := hr ▸ h.2; norm_num at hgt

/-- Benchmark unstable pair $(0.7, 1/6)$ lies in `IsInCouplingInstabilityRegion` and
`IsInUnstableFluidRegion` with $\alpha < \alpha_{\mathrm{crit}}(1/6)$. -/
theorem benchmark_unstable_param :
    IsInCouplingInstabilityRegion (7 / 10) (1 / 6) ∧
      IsInUnstableFluidRegion (7 / 10) (1 / 6) ∧
      (7 / 10 : ℝ) < criticalExpansionRate (1 / 6) := by
  have hdec : IsDeceleratedFluidParam (7 / 10) (1 / 6) := by
    rw [isDeceleratedFluidParam_iff]; norm_num
  have hcoup : IsInCouplingInstabilityRegion (7 / 10) (1 / 6) := by
    rw [isInCouplingInstabilityRegion_iff, criticalSoundSpeedSq_apply, burgersThresholdSq_apply]
    exact ⟨hdec, by norm_num, by norm_num⟩
  refine ⟨hcoup, isInUnstableFluidRegion_of_isInCouplingInstabilityRegion hcoup, ?_⟩
  rw [criticalExpansionRate_apply]; norm_num

/-- Benchmark stable pair $(0.9, 1/6)$ lies in `IsInStableFluidRegion` with
$\alpha_{\mathrm{crit}}(1/6) < \alpha$. -/
theorem benchmark_stable_param :
    IsInStableFluidRegion (9 / 10) (1 / 6) ∧ criticalExpansionRate (1 / 6) < (9 / 10 : ℝ) := by
  have hst : IsInStableFluidRegion (9 / 10) (1 / 6) := by
    rw [isInStableFluidRegion_iff, isDeceleratedFluidParam_iff, criticalSoundSpeedSq_apply]
    exact ⟨by norm_num, by norm_num⟩
  refine ⟨hst, ?_⟩; rw [criticalExpansionRate_apply]; norm_num

/-- All four sample values $\alpha \in \{0.05, 0.4, 0.6, 0.65\}$ at $K = 1/6$ lie in
`IsInUnstableFluidRegion` strictly below $\alpha_{\mathrm{crit}}(1/6) = 4/5$. -/
theorem fig3a_sample_params_unstable :
    ∀ α ∈ ({0.05, 0.4, 0.6, 0.65} : Set ℝ),
      IsInUnstableFluidRegion α (1 / 6) ∧ α < criticalExpansionRate (1 / 6) := by
  intro α hα
  rw [isInUnstableFluidRegion_iff, isDeceleratedFluidParam_iff, criticalSoundSpeedSq_apply,
    criticalExpansionRate_apply]
  rcases hα with rfl | rfl | rfl | rfl <;> norm_num

/-! ### 4. Asymptotic Breaking-Time Scaling Laws and Boundary Behavior -/

/-- Logarithmic breaking-time scaling fit $-A \ln \varepsilon + B$ for $\varepsilon \to 0^+$. -/
def logBreakingTimeScalingFit (A B ε : ℝ) : ℝ := -A * Real.log ε + B
theorem logBreakingTimeScalingFit_def :
    logBreakingTimeScalingFit = fun A B ε ↦ -A * Real.log ε + B := by rfl
@[simp, grind =] theorem logBreakingTimeScalingFit_apply (A B ε : ℝ) :
    logBreakingTimeScalingFit A B ε = -A * Real.log ε + B := by rfl

/-- For $A > 0$, $-A \ln \varepsilon + B$ diverges to $+\infty$ as $\varepsilon \to 0^+$. -/
theorem tendsto_logBreakingTimeScalingFit_atTop {A : ℝ} (hA : 0 < A) (B : ℝ) :
    Filter.Tendsto (logBreakingTimeScalingFit A B) (𝓝[>] 0) Filter.atTop := by
  rw [logBreakingTimeScalingFit_def]
  have hlog : Filter.Tendsto (fun ε : ℝ ↦ (-A) * Real.log ε) (𝓝[>] 0) Filter.atTop := by
    have h := (Filter.tendsto_const_mul_atTop_of_neg (neg_lt_zero.mpr hA)).mpr
      Real.tendsto_log_nhdsGT_zero
    simpa only [neg_mul] using h
  exact hlog.atTop_add tendsto_const_nhds

/-- Inverse-gap scaling fit $D / (\alpha_* - \alpha)$ for the logarithmic slope $A(\alpha)$ as
$\alpha \to \alpha_*^-$. -/
def breakingTimeSlopeFit (D α_star α : ℝ) : ℝ := D / (α_star - α)
theorem breakingTimeSlopeFit_def :
    breakingTimeSlopeFit = fun D α_star α ↦ D / (α_star - α) := by rfl
@[simp, grind =] theorem breakingTimeSlopeFit_apply (D α_star α : ℝ) :
    breakingTimeSlopeFit D α_star α = D / (α_star - α) := by rfl

theorem breakingTimeSlopeFit_pos {D α_star α : ℝ} (hD : 0 < D) (hα : α < α_star) :
    0 < breakingTimeSlopeFit D α_star α := div_pos hD (sub_pos.mpr hα)

theorem strictMonoOn_breakingTimeSlopeFit {D : ℝ} (hD : 0 < D) (α_star : ℝ) :
    StrictMonoOn (breakingTimeSlopeFit D α_star) (Set.Iio α_star) :=
  fun _ _ _ hα₂ hlt ↦ div_lt_div_of_pos_left hD (sub_pos.mpr hα₂) (sub_lt_sub_left hlt α_star)

/-- As $\alpha$ approaches $\alpha_*$ from below, $D / (\alpha_* - \alpha) \to +\infty$. -/
theorem tendsto_breakingTimeSlopeFit_atTop {D : ℝ} (hD : 0 < D) (α_star : ℝ) :
    Filter.Tendsto (breakingTimeSlopeFit D α_star) (𝓝[<] α_star) Filter.atTop := by
  rw [breakingTimeSlopeFit_def]
  have hsub : Filter.Tendsto (fun α : ℝ ↦ α_star - α) (𝓝[<] α_star) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun α : ℝ ↦ α_star - α) := continuous_const.sub continuous_id
      simpa using (hc.continuousAt (x := α_star)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with α hα; exact sub_pos.mpr hα
  exact ((tendsto_inv_nhdsGT_zero.comp hsub).const_mul_atTop hD).congr
    fun α ↦ (div_eq_mul_inv D (α_star - α)).symm

/-- Repaired subcritical breaking-time power-law scaling
$e^B \varepsilon^{-(K + 2/3)/(\alpha_{\mathrm{crit}}(K) - \alpha)}$. -/
def subcriticalBreakingTimeScale (K α B ε : ℝ) : ℝ :=
  Real.exp B * ε ^ (-(K + 2 / 3) / (criticalExpansionRate K - α))
theorem subcriticalBreakingTimeScale_def : subcriticalBreakingTimeScale = fun K α B ε ↦
    Real.exp B * ε ^ (-(K + 2 / 3) / (criticalExpansionRate K - α)) := by rfl
@[simp, grind =] theorem subcriticalBreakingTimeScale_apply (K α B ε : ℝ) :
    subcriticalBreakingTimeScale K α B ε =
      Real.exp B * ε ^ (-(K + 2 / 3) / (criticalExpansionRate K - α)) := by rfl

/-- Exponential equivalence linking `subcriticalBreakingTimeScale` to `logBreakingTimeScalingFit`
and `breakingTimeSlopeFit` with $D = K + 2/3$ and $\alpha_* = \alpha_{\mathrm{crit}}(K)$. -/
theorem subcriticalBreakingTimeScale_eq_exp_logBreakingTimeScalingFit
    {K α B ε : ℝ} (hε : 0 < ε) :
    subcriticalBreakingTimeScale K α B ε =
      Real.exp (logBreakingTimeScalingFit
        (breakingTimeSlopeFit (K + 2 / 3) (criticalExpansionRate K) α) B ε) := by
  rw [subcriticalBreakingTimeScale_apply, logBreakingTimeScalingFit_apply,
    breakingTimeSlopeFit_apply, Real.exp_add, mul_comm (Real.exp _), Real.rpow_def_of_pos hε]
  ring_nf

/-- For $K \ge 0$ and $\alpha < \alpha_{\mathrm{crit}}(K)$, the repaired power-law breaking time
diverges to $+\infty$ as $\varepsilon \to 0^+$. -/
theorem tendsto_subcriticalBreakingTimeScale_atTop {K α : ℝ} (hK : 0 ≤ K)
    (hα : α < criticalExpansionRate K) (B : ℝ) :
    Filter.Tendsto (subcriticalBreakingTimeScale K α B) (𝓝[>] 0) Filter.atTop := by
  rw [subcriticalBreakingTimeScale_def]
  have hexp_neg : -(K + 2 / 3) / (criticalExpansionRate K - α) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hα)
  exact (tendsto_rpow_neg_nhdsGT_zero hexp_neg).const_mul_atTop (Real.exp_pos B)

theorem exp_lt_subcriticalBreakingTimeScale {K α : ℝ} (hK : 0 ≤ K)
    (hα : α < criticalExpansionRate K) (B : ℝ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Real.exp B < subcriticalBreakingTimeScale K α B ε := by
  rw [subcriticalBreakingTimeScale_apply]
  have hexp_neg : -(K + 2 / 3) / (criticalExpansionRate K - α) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hα)
  exact lt_mul_of_one_lt_right (Real.exp_pos B)
    (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hε₀ hε₁ hexp_neg)

/-- Literal printed subcritical power-law expression
$\varepsilon^{(K + 2/3)/(\alpha_{\mathrm{crit}}(K) - \alpha)}$ with positive exponent. -/
def printedSubcriticalBreakingTimeScale (K α ε : ℝ) : ℝ :=
  ε ^ ((K + 2 / 3) / (criticalExpansionRate K - α))
theorem printedSubcriticalBreakingTimeScale_def :
    printedSubcriticalBreakingTimeScale = fun K α ε ↦
      ε ^ ((K + 2 / 3) / (criticalExpansionRate K - α)) := by rfl
@[simp, grind =] theorem printedSubcriticalBreakingTimeScale_apply (K α ε : ℝ) :
    printedSubcriticalBreakingTimeScale K α ε =
      ε ^ ((K + 2 / 3) / (criticalExpansionRate K - α)) := by rfl

/-- Refutation of the literal printed subcritical power-law formula: under all standing
assumptions `IsDeceleratedFluidParam α K` and $\alpha < \alpha_{\mathrm{crit}}(K)$,
`printedSubcriticalBreakingTimeScale K α` converges to $0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_printedSubcriticalBreakingTimeScale_zero {α K : ℝ}
    (hparam : IsDeceleratedFluidParam α K) (hα : α < criticalExpansionRate K) :
    Filter.Tendsto (printedSubcriticalBreakingTimeScale K α) (𝓝[>] 0) (𝓝 0) := by
  rw [printedSubcriticalBreakingTimeScale_def]
  have hK₀ : 0 ≤ K := ((isDeceleratedFluidParam_iff α K).mp hparam).2.2.1
  have hexp_pos : 0 < (K + 2 / 3) / (criticalExpansionRate K - α) :=
    div_pos (by linarith) (sub_pos.mpr hα)
  exact (Filter.tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hexp_pos

theorem printedSubcriticalBreakingTimeScale_lt_one {α K ε : ℝ}
    (hparam : IsDeceleratedFluidParam α K) (hα : α < criticalExpansionRate K)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    printedSubcriticalBreakingTimeScale K α ε < 1 := by
  rw [printedSubcriticalBreakingTimeScale_apply]
  have hK₀ : 0 ≤ K := ((isDeceleratedFluidParam_iff α K).mp hparam).2.2.1
  exact Real.rpow_lt_one hε₀.le hε₁ (div_pos (by linarith) (sub_pos.mpr hα))

/-- Under all standing assumptions, no constant prefactor $e^B$ reconciles the literal printed
formula with the exponentiated logarithmic fit near $0^+$. -/
theorem not_exists_printedSubcritical_eq_exp_logFit {α K : ℝ}
    (hparam : IsDeceleratedFluidParam α K) (hα : α < criticalExpansionRate K) :
    ¬ ∃ B : ℝ, ∀ᶠ ε in 𝓝[>] 0,
      printedSubcriticalBreakingTimeScale K α ε =
        Real.exp (logBreakingTimeScalingFit
          (breakingTimeSlopeFit (K + 2 / 3) (criticalExpansionRate K) α) B ε) := by
  rintro ⟨B, hB⟩
  have hK₀ : 0 ≤ K := ((isDeceleratedFluidParam_iff α K).mp hparam).2.2.1
  have hlt1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), printedSubcriticalBreakingTimeScale K α ε < 1 :=
    (tendsto_printedSubcriticalBreakingTimeScale_zero hparam hα).eventually
      (gt_mem_nhds one_pos)
  have hgt1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 < subcriticalBreakingTimeScale K α B ε :=
    (tendsto_subcriticalBreakingTimeScale_atTop hK₀ hα B).eventually
      (Filter.eventually_gt_atTop 1)
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 : ℝ) < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε_pos, hε_eq, hε_lt, hε_gt⟩ := (hpos.and (hB.and (hlt1.and hgt1))).exists
  rw [← subcriticalBreakingTimeScale_eq_exp_logBreakingTimeScalingFit hε_pos] at hε_eq
  linarith

/-- Non-vacuity witness at $(0.7, 1/6)$ jointly inhabiting all standing hypotheses while
contrasting the printed $< 1$ and repaired $> 1$ behaviors on $(0, 1)$. -/
theorem printedSubcriticalBreakingTimeScale_nonvacuous_witness :
    IsDeceleratedFluidParam (7 / 10) (1 / 6) ∧ (7 / 10 : ℝ) < criticalExpansionRate (1 / 6) ∧
      IsInUnstableFluidRegion (7 / 10) (1 / 6) ∧
      Filter.Tendsto (printedSubcriticalBreakingTimeScale (1 / 6) (7 / 10)) (𝓝[>] 0) (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 →
        printedSubcriticalBreakingTimeScale (1 / 6) (7 / 10) ε < 1 ∧
          1 < subcriticalBreakingTimeScale (1 / 6) (7 / 10) 0 ε) := by
  have hbench := benchmark_unstable_param
  have hparam : IsDeceleratedFluidParam (7 / 10) (1 / 6) :=
    ((isInUnstableFluidRegion_iff _ _).mp hbench.2.1).1
  have hK₀ : (0 : ℝ) ≤ 1 / 6 := ((isDeceleratedFluidParam_iff _ _).mp hparam).2.2.1
  have hα : (7 / 10 : ℝ) < criticalExpansionRate (1 / 6) := hbench.2.2
  refine ⟨hparam, hα, hbench.2.1,
    tendsto_printedSubcriticalBreakingTimeScale_zero hparam hα, fun ε hε₀ hε₁ ↦ ?_⟩
  refine ⟨printedSubcriticalBreakingTimeScale_lt_one hparam hα hε₀ hε₁, ?_⟩
  simpa using exp_lt_subcriticalBreakingTimeScale hK₀ hα 0 hε₀ hε₁

/-- Critical-line breaking-time scaling $\exp(e^B / \varepsilon)$ along
$\alpha = \alpha_{\mathrm{crit}}(K)$. -/
def criticalLineBreakingTimeScale (B ε : ℝ) : ℝ := Real.exp (Real.exp B / ε)
theorem criticalLineBreakingTimeScale_def :
    criticalLineBreakingTimeScale = fun B ε ↦ Real.exp (Real.exp B / ε) := by rfl
@[simp, grind =] theorem criticalLineBreakingTimeScale_apply (B ε : ℝ) :
    criticalLineBreakingTimeScale B ε = Real.exp (Real.exp B / ε) := by rfl

theorem one_lt_criticalLineBreakingTimeScale {B ε : ℝ} (hε : 0 < ε) :
    1 < criticalLineBreakingTimeScale B ε := by
  rw [criticalLineBreakingTimeScale_apply, Real.one_lt_exp_iff]
  exact div_pos (Real.exp_pos B) hε

/-- On the critical curve, $\exp(e^B / \varepsilon)$ diverges to $+\infty$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_criticalLineBreakingTimeScale_atTop (B : ℝ) :
    Filter.Tendsto (criticalLineBreakingTimeScale B) (𝓝[>] 0) Filter.atTop := by
  rw [criticalLineBreakingTimeScale_def]
  have hdiv : Filter.Tendsto (fun ε : ℝ ↦ Real.exp B / ε) (𝓝[>] 0) Filter.atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop (Real.exp_pos B)
  exact Real.tendsto_exp_atTop.comp hdiv

theorem eq_criticalExpansionRate_iff_eq_criticalSoundSpeedSq {α K : ℝ}
    (hα : 0 < α) (hK : K < 1) :
    α = criticalExpansionRate K ↔ K = criticalSoundSpeedSq α := by
  rw [criticalExpansionRate_apply, criticalSoundSpeedSq_apply]
  have h3α : 3 * α ≠ 0 := by positivity
  have h3K : 3 * (1 - K) ≠ 0 := by linarith
  constructor <;> intro h
  · have hm : α * (3 * (1 - K)) = 2 := (eq_div_iff h3K).mp h; field_simp; linarith
  · have hm : (1 - K) * (3 * α) = 2 := (eq_div_iff h3α).mp (by linarith)
    exact eq_div_of_mul_eq h3K (by linarith)

theorem dust_isInStableFluidRegion_iff {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IsInStableFluidRegion α 0 ↔ 2 / 3 < α := by
  rw [isInStableFluidRegion_iff, isDeceleratedFluidParam_iff, criticalSoundSpeedSq_apply]
  constructor
  · rintro ⟨_, hlt⟩
    have hmul := (div_lt_one (by positivity : 0 < 3 * α)).mp (by linarith : 2 / (3 * α) < 1)
    linarith
  · intro hα
    have hdiv : 2 / (3 * α) < 1 := (div_lt_one (by positivity : 0 < 3 * α)).mpr (by linarith)
    exact ⟨⟨hα₀, hα₁, le_rfl, by norm_num⟩, by linarith⟩

/-- Parameter-space boundary summary: radiation instability on $K = 1/3$, stability for $K < 1/3$
at $\alpha = 1$ with transition point $(1, 1/3)$, and the discontinuity along $K = 0$ on
$1/2 < \alpha < 2/3$. -/
theorem boundary_behavior_summary :
    criticalSoundSpeedSq 1 = 1 / 3 ∧
      (∀ α : ℝ, 0 < α → α < 1 → IsInUnstableFluidRegion α (1 / 3)) ∧
      (∀ K : ℝ, 0 ≤ K → K < 1 / 3 → K < criticalSoundSpeedSq 1) ∧
      (∀ δ : ℝ, 0 < δ →
        (∃ α K : ℝ, |α - 1| < δ ∧ |K - 1 / 3| < δ ∧ IsInStableFluidRegion α K) ∧
        (∃ α K : ℝ, |α - 1| < δ ∧ |K - 1 / 3| < δ ∧ IsInUnstableFluidRegion α K)) ∧
      (∀ α : ℝ, 2 / 3 < α → α < 1 → IsInStableFluidRegion α 0) ∧
      (∀ α : ℝ, 1 / 2 < α → α < 2 / 3 →
        (1 < 2 * α ∧ barotropicSoundSpeed 0 = 0 ∧ ¬ IsInStableFluidRegion α 0) ∧
        (∀ K : ℝ, 0 < K → K ≤ 1 / 3 →
          criticalSoundSpeedSq α < K ∧ IsInUnstableFluidRegion α K) ∧
        (∀ ε : ℝ, 0 < ε →
          ∃ K : ℝ, 0 < K ∧ K ≤ 1 / 3 ∧
            barotropicSoundSpeed K < ε ∧ IsInUnstableFluidRegion α K)) := by
  refine ⟨criticalSoundSpeedSq_endpoints.2, fun α hα₀ hα₁ ↦
      isInUnstableFluidRegion_radiation hα₀ hα₁,
    fun K _ hK₁ ↦ by rw [criticalSoundSpeedSq_endpoints.2]; exact hK₁, ?_,
    fun α hα₀ hα₁ ↦ (dust_isInStableFluidRegion_iff (by linarith) hα₁).mpr hα₀,
    fun α hα₀ hα₁ ↦ dust_vs_positive_soundSpeed_intermediate_epoch hα₀ hα₁.le⟩
  intro δ hδ
  refine ⟨?_, ?_⟩
  · set η : ℝ := min (δ / 3) (1 / 12)
    have hη₀ : 0 < η := lt_min (by positivity) (by norm_num)
    have hη₁ : η ≤ δ / 3 := min_le_left _ _
    have hη₂ : η ≤ 1 / 12 := min_le_right _ _
    refine ⟨1 - η, 1 / 3 - 2 * η, ?_, ?_, ?_⟩
    · rw [abs_of_neg (by linarith), show -(1 - η - 1) = η by ring]; linarith
    · rw [abs_of_neg (by linarith), show -(1 / 3 - 2 * η - 1 / 3) = 2 * η by ring]; linarith
    · rw [isInStableFluidRegion_iff, isDeceleratedFluidParam_iff, criticalSoundSpeedSq_apply]
      have hdiv : 2 / (3 * (1 - η)) < 2 / 3 + 2 * η :=
        (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
      exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩
  · set η : ℝ := min (δ / 2) (1 / 2)
    have hη₀ : 0 < η := lt_min (by positivity) (by norm_num)
    have hη₁ : η ≤ δ / 2 := min_le_left _ _
    have hη₂ : η ≤ 1 / 2 := min_le_right _ _
    refine ⟨1 - η, 1 / 3, ?_, by simpa using hδ,
      isInUnstableFluidRegion_radiation (by linarith) (by linarith)⟩
    rw [abs_of_neg (by linarith), show -(1 - η - 1) = η by ring]; linarith

end Papers.arxiv_2405_03431
