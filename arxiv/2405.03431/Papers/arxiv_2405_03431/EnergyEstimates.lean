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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2405_03431.FluidSystem
public import Papers.arxiv_2405_03431.PeriodicFourier
public import Papers.arxiv_2405_03431.RelativisticEuler
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Bootstrap Bounds, Mean-Velocity Decay, and Corrected Energy Coercivity

Formalizes Section III of `arXiv:2405.03431v1` under standard Lean axioms: bootstrap exponents,
$L^\infty$ periodic Sobolev bounds, rescaled mean-velocity ODE, cubic absorption,
integrating-factor ODE decay, coercivity of $E_c$ and $E_c^{(2)}$, and energy decay integration.

## Source correspondence
- Section III (`\label{bootstrap}` and lines 289--366).
-/

public section
noncomputable section
namespace Papers.arxiv_2405_03431

open MeasureTheory Set

/-! ### 1. Bootstrap Exponents and Bootstrap Bounds -/

/-- Admissible bootstrap exponent `δ` obeying `0 < δ < (2/5) K` and
`10 δ < α (1 - 3K) - 2 (1 - α)`. -/
def IsBootstrapExponent (α K δ : ℝ) : Prop :=
  0 < δ ∧ δ < 2 / 5 * K ∧ 10 * δ < α * (1 - 3 * K) - 2 * (1 - α)
theorem isBootstrapExponent_def : IsBootstrapExponent = fun α K δ ↦
    0 < δ ∧ δ < 2 / 5 * K ∧ 10 * δ < α * (1 - 3 * K) - 2 * (1 - α) := by rfl
@[simp, grind =] theorem isBootstrapExponent_iff (α K δ : ℝ) : IsBootstrapExponent α K δ ↔
    0 < δ ∧ δ < 2 / 5 * K ∧ 10 * δ < α * (1 - 3 * K) - 2 * (1 - α) := by rfl

/-- Existence of a valid bootstrap parameter `δ` for `0 < K < 1/3` and
`2 (1 - α) < α (1 - 3K)`. -/
theorem exists_bootstrap_delta {α K : ℝ} (hK₀ : 0 < K) (_hK₁ : K < 1 / 3)
    (hgap : 2 * (1 - α) < α * (1 - 3 * K)) : ∃ δ : ℝ, IsBootstrapExponent α K δ := by
  refine ⟨min (K / 5) ((α * (1 - 3 * K) - 2 * (1 - α)) / 20), ?_⟩
  have hm := min_le_right (K / 5) ((α * (1 - 3 * K) - 2 * (1 - α)) / 20)
  rw [isBootstrapExponent_iff]
  exact ⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by linarith),
    by linarith⟩

/-- Existence of a valid bootstrap parameter `δ` in the stable fluid region with `0 < K`. -/
theorem exists_bootstrap_delta_of_stable {α K : ℝ} (hstab : IsInStableFluidRegion α K)
    (hK₀ : 0 < K) : ∃ δ : ℝ, IsBootstrapExponent α K δ := by
  have hchar := ((isInStableFluidRegion_char_equiv α K).2.1).mp hstab
  have hparam := (isDeceleratedFluidParam_iff α K).mp hchar.1
  exact exists_bootstrap_delta hK₀ (by nlinarith [hparam.1, hparam.2.1, hchar.2]) hchar.2

/-- Bootstrap decay bounds for `perturbationH2Norm` and `|periodicMean2Pi (v t)|` on `[1, T]`. -/
def SatisfiesBootstrapBounds (α K δ C₁ C₂ T : ℝ) (v L : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (1 : ℝ) T, perturbationH2Norm (v t) (L t) ≤ C₁ * t ^ (-α * (1 - 3 * K) / 2 + δ) ∧
    |periodicMean2Pi (v t)| ≤ C₂ * t ^ (-α * (1 - 3 * K) + δ)
theorem satisfiesBootstrapBounds_def : SatisfiesBootstrapBounds = fun α K δ C₁ C₂ T v L ↦
    ∀ t ∈ Set.Icc (1 : ℝ) T, perturbationH2Norm (v t) (L t) ≤ C₁ * t ^ (-α * (1 - 3 * K) / 2 + δ)
      ∧ |periodicMean2Pi (v t)| ≤ C₂ * t ^ (-α * (1 - 3 * K) + δ) := by rfl
@[simp, grind =] theorem satisfiesBootstrapBounds_iff (α K δ C₁ C₂ T : ℝ) (v L : ℝ → ℝ → ℝ) :
    SatisfiesBootstrapBounds α K δ C₁ C₂ T v L ↔ ∀ t ∈ Set.Icc (1 : ℝ) T,
      perturbationH2Norm (v t) (L t) ≤ C₁ * t ^ (-α * (1 - 3 * K) / 2 + δ) ∧
        |periodicMean2Pi (v t)| ≤ C₂ * t ^ (-α * (1 - 3 * K) + δ) := by rfl

/-! ### 2. Periodic $L^\infty$ Sobolev Bounds in Terms of `perturbationH2Norm` -/

private lemma periodicL2Norm_le_h2 (v L : ℝ → ℝ) :
    periodicL2Norm (deriv v) ≤ perturbationH2Norm v L ∧
      periodicL2Norm (deriv (deriv v)) ≤ perturbationH2Norm v L ∧
      periodicL2Norm (deriv (deriv L)) ≤ perturbationH2Norm v L := by
  rw [perturbationH2Norm_apply]
  have h1 := periodicL2Norm_nonneg (deriv v); have h2 := periodicL2Norm_nonneg (deriv (deriv v))
  have h3 := periodicL2Norm_nonneg (deriv L); have h4 := periodicL2Norm_nonneg (deriv (deriv L))
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Pointwise deviation of `v` from its periodic mean bounded by `√(2π) ‖(v, L)‖_{(2)}`. -/
theorem abs_sub_periodicMean2Pi_le_perturbationH2Norm {v L : ℝ → ℝ}
    (hv_per : Function.Periodic v (2 * Real.pi)) (hv_reg : ContDiff ℝ 1 v) (x : ℝ) :
    |v x - periodicMean2Pi v| ≤ Real.sqrt (2 * Real.pi) * perturbationH2Norm v L := by
  have hbd := abs_sub_mean_le_sqrt_two_pi_mul_l2_deriv hv_per hv_reg x
  rw [← periodicMean2Pi_apply, ← periodicL2Sq_apply, ← periodicL2Norm_apply] at hbd
  exact hbd.trans (mul_le_mul_of_nonneg_left (periodicL2Norm_le_h2 v L).1 (Real.sqrt_nonneg _))

/-- Pointwise $L^\infty$ bound `|v x| ≤ |periodicMean2Pi v| + √(2π) ‖(v, L)‖_{(2)}`. -/
theorem abs_le_mean_add_perturbationH2Norm {v L : ℝ → ℝ}
    (hv_per : Function.Periodic v (2 * Real.pi)) (hv_reg : ContDiff ℝ 1 v) (x : ℝ) :
    |v x| ≤ |periodicMean2Pi v| + Real.sqrt (2 * Real.pi) * perturbationH2Norm v L := by
  have htri := abs_add_le (v x - periodicMean2Pi v) (periodicMean2Pi v)
  rw [sub_add_cancel] at htri
  linarith [abs_sub_periodicMean2Pi_le_perturbationH2Norm (L := L) hv_per hv_reg x]

/-- Pointwise $L^\infty$ bound on `deriv v` in terms of `perturbationH2Norm v L`. -/
theorem abs_deriv_vel_le_perturbationH2Norm {v L : ℝ → ℝ}
    (hv_per : Function.Periodic v (2 * Real.pi)) (hv_reg : ContDiff ℝ 2 v) (x : ℝ) :
    |deriv v x| ≤ Real.sqrt (2 * Real.pi) * perturbationH2Norm v L := by
  have hbd := abs_deriv_le_sqrt_two_pi_mul_l2_deriv_deriv hv_per hv_reg x
  rw [← periodicL2Sq_apply, ← periodicL2Norm_apply] at hbd
  exact hbd.trans (mul_le_mul_of_nonneg_left (periodicL2Norm_le_h2 v L).2.1 (Real.sqrt_nonneg _))

/-- Pointwise $L^\infty$ bound on `deriv L` in terms of `perturbationH2Norm v L`. -/
theorem abs_deriv_logRho_le_perturbationH2Norm {v L : ℝ → ℝ}
    (hL_per : Function.Periodic L (2 * Real.pi)) (hL_reg : ContDiff ℝ 2 L) (x : ℝ) :
    |deriv L x| ≤ Real.sqrt (2 * Real.pi) * perturbationH2Norm v L := by
  have hbd := abs_deriv_le_sqrt_two_pi_mul_l2_deriv_deriv hL_per hL_reg x
  rw [← periodicL2Sq_apply, ← periodicL2Norm_apply] at hbd
  exact hbd.trans (mul_le_mul_of_nonneg_left (periodicL2Norm_le_h2 v L).2.2 (Real.sqrt_nonneg _))

/-- Pointwise $L^\infty$ bounds on both `deriv v` and `deriv L` via `perturbationH2Norm v L`. -/
theorem abs_deriv_le_perturbationH2Norm {v L : ℝ → ℝ}
    (hv_per : Function.Periodic v (2 * Real.pi)) (hL_per : Function.Periodic L (2 * Real.pi))
    (hv_reg : ContDiff ℝ 2 v) (hL_reg : ContDiff ℝ 2 L) (x : ℝ) :
    |deriv v x| ≤ Real.sqrt (2 * Real.pi) * perturbationH2Norm v L ∧
      |deriv L x| ≤ Real.sqrt (2 * Real.pi) * perturbationH2Norm v L :=
  ⟨abs_deriv_vel_le_perturbationH2Norm hv_per hv_reg x,
    abs_deriv_logRho_le_perturbationH2Norm hL_per hL_reg x⟩

/-! ### 3. Rescaled Mean Velocity `\widehat{v}`, Cubic Absorption, and ODE Decay -/

/-- Rescaled mean velocity $\widehat{v}(t) = t^{\alpha(1 - 3K) - \delta/2} \overline{v}(t)$. -/
def rescaledMeanVel (α K δ : ℝ) (v : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ (α * (1 - 3 * K) - δ / 2) * periodicMean2Pi (v t)
theorem rescaledMeanVel_def : rescaledMeanVel = fun α K δ v t ↦
    t ^ (α * (1 - 3 * K) - δ / 2) * periodicMean2Pi (v t) := by rfl
@[simp, grind =] theorem rescaledMeanVel_apply (α K δ : ℝ) (v : ℝ → ℝ → ℝ) (t : ℝ) :
    rescaledMeanVel α K δ v t = t ^ (α * (1 - 3 * K) - δ / 2) * periodicMean2Pi (v t) := by rfl

/-- Nonlinear mean-velocity integral remainder in the `\widehat{v}` ODE. -/
def rescaledMeanVelRem (wSrc : ℝ → ℝ) (α K : ℝ) (v L : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  periodicMean2Pi (fun x ↦ (v t x ^ 2 / (1 - K * v t x ^ 2)) *
    meanVelPolyWith (wSrc t * t ^ α) α K (deriv (L t) x) (v t x))
theorem rescaledMeanVelRem_def : rescaledMeanVelRem = fun wSrc α K v L t ↦
    periodicMean2Pi (fun x ↦ (v t x ^ 2 / (1 - K * v t x ^ 2)) *
      meanVelPolyWith (wSrc t * t ^ α) α K (deriv (L t) x) (v t x)) := by rfl
@[simp, grind =] theorem rescaledMeanVelRem_apply (wSrc : ℝ → ℝ) (α K : ℝ) (v L : ℝ → ℝ → ℝ)
    (t : ℝ) : rescaledMeanVelRem wSrc α K v L t = periodicMean2Pi (fun x ↦ (v t x ^ 2 /
      (1 - K * v t x ^ 2)) * meanVelPolyWith (wSrc t * t ^ α) α K (deriv (L t) x) (v t x)) := by
  rfl

/-- Exact ODE within a convex time domain `S ⊆ (0, ∞)` for `rescaledMeanVel`. -/
theorem hasDerivWithinAt_rescaledMeanVel {wSrc : ℝ → ℝ} {α K δ : ℝ} (hK₀ : 0 ≤ K) (hK₁ : K < 1)
    {S : Set ℝ} (hS_conv : Convex ℝ S) (hS_pos : ∀ s ∈ S, 0 < s) (hw_cont : ContinuousOn wSrc S)
    {v L : ℝ → ℝ → ℝ} (hsol : IsParameterizedEulerSolutionOn wSrc α K S v L)
    (hv_diff : ∀ s ∈ S, ContDiff ℝ 1 (v s)) (hL_diff : ∀ s ∈ S, ContDiff ℝ 1 (L s))
    (hv_joint : ContinuousOn v.uncurry (S ×ˢ Set.Icc 0 (2 * Real.pi)))
    (hdv_joint : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (v p.1) p.2) (S ×ˢ Set.Icc 0 (2 * Real.pi)))
    (hdL_joint : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (L p.1) p.2) (S ×ˢ Set.Icc 0 (2 * Real.pi)))
    {t : ℝ} (ht : t ∈ S) :
    HasDerivWithinAt (rescaledMeanVel α K δ v) (-(δ / (2 * t)) * rescaledMeanVel α K δ v t +
      t ^ (α * (1 - 3 * K) - δ / 2 - α) * rescaledMeanVelRem wSrc α K v L t) S t := by
  have ht_pos : 0 < t := hS_pos t ht; set p : ℝ := α * (1 - 3 * K) - δ / 2
  have hp_d := (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht_pos.ne')).hasDerivWithinAt (s := S)
  have hm_d := hasDerivWithinAt_periodicMean2Pi_of_parameterizedEulerOn hK₀ hK₁ hS_conv
    hS_pos hw_cont hsol hv_diff hL_diff hv_joint hdv_joint hdL_joint ht
  refine (hp_d.mul hm_d).congr_deriv ?_
  rw [show periodicMean2Pi (fun x ↦ (v t x ^ 2 * t ^ (-α) / (1 - K * v t x ^ 2)) *
      meanVelPolyWith (wSrc t * t ^ α) α K (deriv (L t) x) (v t x)) =
      t ^ (-α) * rescaledMeanVelRem wSrc α K v L t by
      rw [rescaledMeanVelRem_apply, ← periodicMean2Pi_smul]; congr 1; ext x; ring,
    rescaledMeanVel_apply, Real.rpow_sub ht_pos, Real.rpow_one,
    ← show t ^ p * t ^ (-α) = t ^ (p - α) by rw [← Real.rpow_add ht_pos, sub_eq_add_neg]]
  dsimp [p]; field_simp [ht_pos.ne']; ring

/-- Pointwise `HasDerivAt` form of the `rescaledMeanVel` ODE for `IsParameterizedEulerSolution`
at `t > 1`. -/
theorem hasDerivAt_rescaledMeanVel {wSrc : ℝ → ℝ} {α K δ : ℝ} (hK₀ : 0 ≤ K) (hK₁ : K < 1)
    (hw_cont : ContinuousOn wSrc (Set.Ioi 1)) {v L : ℝ → ℝ → ℝ}
    (hsol : IsParameterizedEulerSolution wSrc α K v L) (hv_diff : ∀ s ≥ 1, ContDiff ℝ 1 (v s))
    (hL_diff : ∀ s ≥ 1, ContDiff ℝ 1 (L s))
    (hv_joint : ContinuousOn v.uncurry (Set.Ici 1 ×ˢ Set.Icc 0 (2 * Real.pi)))
    (hdv_joint : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (v p.1) p.2)
      (Set.Ici 1 ×ˢ Set.Icc 0 (2 * Real.pi)))
    (hdL_joint : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (L p.1) p.2)
      (Set.Ici 1 ×ˢ Set.Icc 0 (2 * Real.pi))) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (rescaledMeanVel α K δ v) (-(δ / (2 * t)) * rescaledMeanVel α K δ v t +
      t ^ (α * (1 - 3 * K) - δ / 2 - α) * rescaledMeanVelRem wSrc α K v L t) t := by
  rw [isParameterizedEulerSolution_iff] at hsol
  have hsub := Set.prod_mono (Set.Ioi_subset_Ici_self : Set.Ioi (1 : ℝ) ⊆ Set.Ici 1)
    (Set.Subset.rfl : Set.Icc (0 : ℝ) (2 * Real.pi) ⊆ Set.Icc 0 (2 * Real.pi))
  have hsolOn : IsParameterizedEulerSolutionOn wSrc α K (Set.Ioi 1) v L :=
    (isParameterizedEulerSolutionOn_iff _ _ _ _ _ _).mpr ⟨fun s hs ↦ hsol.1 s hs.le,
      fun s hs ↦ hsol.2.1 s hs.le, fun s hs x ↦
        ⟨(hsol.2.2 s hs.le x).1.mono Set.Ioi_subset_Ici_self,
          (hsol.2.2 s hs.le x).2.mono Set.Ioi_subset_Ici_self⟩⟩
  exact (hasDerivWithinAt_rescaledMeanVel (δ := δ) hK₀ hK₁ (convex_Ioi 1)
    (fun s hs ↦ by linarith [hs.out]) hw_cont hsolOn (fun s hs ↦ hv_diff s hs.le)
    (fun s hs ↦ hL_diff s hs.le) (hv_joint.mono hsub) (hdv_joint.mono hsub)
    (hdL_joint.mono hsub) ht).hasDerivAt (Ioi_mem_nhds ht)

/-- Cubic polynomial absorption on the nonlinear integral term of `(rescaledMeanVel α K δ v)'`,
before and after multiplying by the integrating factor `t ^ (δ / 2)`. -/
theorem rescaledMeanVel_cubic_absorption {wSrc : ℝ → ℝ} {α K δ C₁ C₂ t : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (hδ : IsBootstrapExponent α K δ) (ht : 1 ≤ t)
    {v L : ℝ → ℝ → ℝ} (hv_per : Function.Periodic (v t) (2 * Real.pi))
    (hL_per : Function.Periodic (L t) (2 * Real.pi)) (hv_diff : ContDiff ℝ 1 (v t))
    (hL_diff : ContDiff ℝ 2 (L t)) (hv_half : ∀ x : ℝ, |v t x| ≤ 1 / 2)
    (hw_bound : |wSrc t * t ^ α| ≤ 1)
    (hboot_H2 : perturbationH2Norm (v t) (L t) ≤ C₁ * t ^ (-α * (1 - 3 * K) / 2 + δ))
    (hboot_mean : |periodicMean2Pi (v t)| ≤ C₂ * t ^ (-α * (1 - 3 * K) + δ)) :
    |t ^ (α * (1 - 3 * K) - δ / 2 - α) * rescaledMeanVelRem wSrc α K v L t| ≤
        8 * Real.pi * Real.sqrt (2 * Real.pi) * (C₁ + C₂) ^ 3 *
          t ^ (-1 - (α * (1 - 3 * K) - 2 * (1 - α)) / 4) ∧
      |t ^ (δ / 2) * (t ^ (α * (1 - 3 * K) - δ / 2 - α) * rescaledMeanVelRem wSrc α K v L t)| ≤
        8 * Real.pi * Real.sqrt (2 * Real.pi) * (C₁ + C₂) ^ 3 *
          t ^ (-1 - (α * (1 - 3 * K) - 2 * (1 - α)) / 5) := by
  have ht_pos : 0 < t := by linarith
  rcases hδ with ⟨hδ_pos, -, hδ_gap⟩
  have h1m3K : 0 < α * (1 - 3 * K) := mul_pos hα₀ (by linarith)
  have hC₁_nn : 0 ≤ C₁ := nonneg_of_mul_nonneg_left
    ((perturbationH2Norm_nonneg _ _).trans hboot_H2) (Real.rpow_pos_of_pos ht_pos _)
  have hC₂_nn : 0 ≤ C₂ := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans hboot_mean) (Real.rpow_pos_of_pos ht_pos _)
  set B : ℝ := Real.sqrt (2 * Real.pi) * (C₁ + C₂) * t ^ (-α * (1 - 3 * K) / 2 + δ)
  have h4 := mul_le_mul_of_nonneg_left hboot_H2 (Real.sqrt_nonneg (2 * Real.pi))
  have hmean : |periodicMean2Pi (v t)| ≤
      Real.sqrt (2 * Real.pi) * C₂ * t ^ (-α * (1 - 3 * K) / 2 + δ) := by
    have hm : |periodicMean2Pi (v t)| ≤ C₂ * t ^ (-α * (1 - 3 * K) / 2 + δ) := hboot_mean.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) hC₂_nn)
    have hrt : 1 ≤ Real.sqrt (2 * Real.pi) := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
    nlinarith [mul_nonneg hC₂_nn (Real.rpow_nonneg ht_pos.le (-α * (1 - 3 * K) / 2 + δ))]
  have hv_bd : ∀ x, |v t x| ≤ B := fun x ↦ by
    have := abs_le_mean_add_perturbationH2Norm (L := L t) hv_per hv_diff x; dsimp [B]; linarith
  have hdL_bd : ∀ x, |deriv (L t) x| ≤ B := fun x ↦ by
    have := abs_deriv_logRho_le_perturbationH2Norm (v := v t) hL_per hL_diff x
    have : 0 ≤ Real.sqrt (2 * Real.pi) * C₂ * t ^ (-α * (1 - 3 * K) / 2 + δ) := by positivity
    dsimp [B]; linarith
  set f : ℝ → ℝ := fun x ↦ (v t x ^ 2 / (1 - K * v t x ^ 2)) *
    meanVelPolyWith (wSrc t * t ^ α) α K (deriv (L t) x) (v t x)
  have hf_cont : Continuous f := by
    have hdL_c := hL_diff.continuous_deriv (by norm_num); have hv_c := hv_diff.continuous
    have hden : ∀ x, 1 - K * v t x ^ 2 ≠ 0 := fun x ↦ by have := abs_le.mp (hv_half x); nlinarith
    refine Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) hden) ?_
    simp only [meanVelPolyWith_apply]; fun_prop
  have hm := (intervalIntegral.abs_integral_le_integral_abs (f := f) (a := 0) (b := 2 * Real.pi)
    (μ := volume) Real.two_pi_pos.le).trans (intervalIntegral.integral_mono_on
    Real.two_pi_pos.le (μ := volume) (hf_cont.abs.intervalIntegrable _ _)
    ((continuous_const (y := 4 * B ^ 3)).intervalIntegrable _ _) fun x _ ↦ by
      have := pow_le_pow_left₀ (abs_nonneg _) (hv_bd x) 3
      have := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hv_bd x) 2) (hdL_bd x)
        (abs_nonneg _) (by positivity)
      exact (abs_mul_meanVelPolyWith_le (dL := deriv (L t) x) hα₀.le hα₁.le hK₀.le hK₁.le
        hw_bound (hv_half x)).trans (by linarith [show B ^ 2 * B = B ^ 3 by ring]))
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
  have hrem_bd' : |rescaledMeanVelRem wSrc α K v L t| ≤ 8 * Real.pi * Real.sqrt (2 * Real.pi) *
      (C₁ + C₂) ^ 3 * t ^ (3 * (-α * (1 - 3 * K) / 2 + δ)) := by
    rw [rescaledMeanVelRem_apply, periodicMean2Pi_apply, abs_mul,
      abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
    refine ((mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq
      (inv_mul_cancel_left₀ Real.two_pi_pos.ne' _)).trans_eq ?_
    have hr3 : (t ^ (-α * (1 - 3 * K) / 2 + δ)) ^ 3 = t ^ (3 * (-α * (1 - 3 * K) / 2 + δ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; ring_nf
    dsimp [B]; rw [mul_pow, mul_pow, hr3, show Real.sqrt (2 * Real.pi) ^ 3 =
      Real.sqrt (2 * Real.pi) ^ 2 * Real.sqrt (2 * Real.pi) by ring,
      Real.sq_sqrt Real.two_pi_pos.le]; ring
  have hstep (a b e₁ e₂ : ℝ) (ha : |a| ≤ 8 * Real.pi * Real.sqrt (2 * Real.pi) * (C₁ + C₂) ^ 3 *
      t ^ e₁) (he : b + e₁ ≤ e₂) :
      |t ^ b * a| ≤ 8 * Real.pi * Real.sqrt (2 * Real.pi) * (C₁ + C₂) ^ 3 * t ^ e₂ := by
    have hC_nn : 0 ≤ 8 * Real.pi * Real.sqrt (2 * Real.pi) * (C₁ + C₂) ^ 3 := by
      have := Real.two_pi_pos.le; have := Real.sqrt_nonneg (2 * Real.pi); positivity
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
    refine (mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg ht_pos.le _)).trans ?_
    rw [mul_left_comm, ← Real.rpow_add ht_pos]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht he) hC_nn
  have h1 : |t ^ (α * (1 - 3 * K) - δ / 2 - α) * rescaledMeanVelRem wSrc α K v L t| ≤
      8 * Real.pi * Real.sqrt (2 * Real.pi) * (C₁ + C₂) ^ 3 *
        t ^ (-1 - (α * (1 - 3 * K) - 2 * (1 - α)) / 4) := hstep _ _ _ _ hrem_bd' (by linarith)
  exact ⟨h1, hstep _ _ _ _ h1 (by linarith)⟩

private lemma upper_bound_of_hasDerivWithinAt_le_rpow {T₀ T γ M : ℝ} (hT₀ : 1 ≤ T₀) (hγ : 0 < γ)
    (hM : 0 ≤ M) {g g' : ℝ → ℝ}
    (hg : ∀ s ∈ Set.Icc T₀ T, HasDerivWithinAt g (g' s) (Set.Icc T₀ T) s)
    (hg' : ∀ s ∈ Set.Icc T₀ T, g' s ≤ M * s ^ (-1 - γ)) :
    ∀ t ∈ Set.Icc T₀ T, g t ≤ g T₀ + M / γ := by
  let B : ℝ → ℝ := fun s ↦ g T₀ + (M / γ) * (T₀ ^ (-γ) - s ^ (-γ))
  have hB_cont : ContinuousOn B (Set.Icc T₀ T) := continuousOn_const.add (continuousOn_const.mul
    (continuousOn_const.sub (ContinuousOn.rpow_const continuousOn_id fun s hs ↦
      Or.inl (by linarith [hs.1]))))
  have hB_deriv : ∀ s ∈ Set.Ico T₀ T, HasDerivWithinAt B (M * s ^ (-1 - γ)) (Set.Ici s) s := by
    intro s hs
    have hr := Real.hasDerivAt_rpow_const (p := -γ) (Or.inl (by linarith [hs.1] : s ≠ 0))
    refine (((hr.const_sub (T₀ ^ (-γ))).const_mul (M / γ) |>.const_add (g T₀)).congr_deriv
      ?_).hasDerivWithinAt
    rw [show -γ - 1 = -1 - γ by ring]; field_simp [hγ.ne']
  have h_le := image_le_of_deriv_right_le_deriv_boundary (fun s hs ↦ (hg s hs).continuousWithinAt)
    (fun s hs ↦ (hg s (Set.Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs))
    (by simp [B]) hB_cont hB_deriv (fun s hs ↦ hg' s (Set.Ico_subset_Icc_self hs))
  intro t ht
  have hT₀_le : T₀ ^ (-γ) ≤ 1 := by
    rw [Real.rpow_neg (by linarith)]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hT₀ hγ.le)
  have ht_nn : 0 ≤ t ^ (-γ) := Real.rpow_nonneg (by linarith [ht.1]) (-γ)
  have hMγ : 0 ≤ M / γ := div_nonneg hM hγ.le
  exact (h_le ht).trans (by dsimp [B]; nlinarith)

/-- ODE integration on `[T₀, T]` (`1 ≤ T₀`) using integrating factor `t ^ (δ / 2)` for
`\widehat{v}`, avoiding differentiating `|·|` by bounding both `w` and `-w`. -/
theorem meanVel_decay_of_rescaled_diff_ineq {α K δ C C₁ C₂ T₀ T : ℝ} (hT₀ : 1 ≤ T₀)
    (hgap : 2 * (1 - α) < α * (1 - 3 * K)) (hC : 0 ≤ C) (hC₁₂ : 0 ≤ C₁ + C₂) {v : ℝ → ℝ → ℝ}
    {R : ℝ → ℝ} (hd : ∀ s ∈ Set.Icc T₀ T, HasDerivWithinAt (rescaledMeanVel α K δ v)
      (-(δ / (2 * s)) * rescaledMeanVel α K δ v s + R s) (Set.Icc T₀ T) s)
    (hR : ∀ s ∈ Set.Icc T₀ T, |s ^ (δ / 2) * R s| ≤
      C * (C₁ + C₂) ^ 3 * s ^ (-1 - (α * (1 - 3 * K) - 2 * (1 - α)) / 5)) :
    ∀ t ∈ Set.Icc T₀ T, |periodicMean2Pi (v t)| ≤ t ^ (-α * (1 - 3 * K)) *
      (T₀ ^ (α * (1 - 3 * K)) * |periodicMean2Pi (v T₀)| +
        (5 * C / (α * (1 - 3 * K) - 2 * (1 - α))) * (C₁ + C₂) ^ 3) := by
  let w : ℝ → ℝ := fun s ↦ s ^ (δ / 2) * rescaledMeanVel α K δ v s
  have hw_deriv : ∀ s ∈ Set.Icc T₀ T,
      HasDerivWithinAt w (s ^ (δ / 2) * R s) (Set.Icc T₀ T) s := fun s hs ↦ by
    have hs_pos : 0 < s := by linarith [hs.1]
    have hp := (Real.hasDerivAt_rpow_const (p := δ / 2) (Or.inl hs_pos.ne')).hasDerivWithinAt
      (s := Set.Icc T₀ T)
    refine (hp.mul (hd s hs)).congr_deriv ?_
    rw [Real.rpow_sub hs_pos, Real.rpow_one]; field_simp [hs_pos.ne']; ring
  set γ : ℝ := (α * (1 - 3 * K) - 2 * (1 - α)) / 5; have hγ : 0 < γ := by dsimp [γ]; linarith
  set M : ℝ := C * (C₁ + C₂) ^ 3; have hM : 0 ≤ M := by positivity
  have hpos := upper_bound_of_hasDerivWithinAt_le_rpow hT₀ hγ hM hw_deriv
    (fun s hs ↦ (le_abs_self _).trans (hR s hs))
  have hneg := upper_bound_of_hasDerivWithinAt_le_rpow hT₀ hγ hM
    (fun s hs ↦ (hw_deriv s hs).neg) (fun s hs ↦ (neg_le_abs _).trans (hR s hs))
  have hw_eq (s : ℝ) (hs : 0 < s) : |w s| = s ^ (α * (1 - 3 * K)) * |periodicMean2Pi (v s)| := by
    dsimp [w]; rw [rescaledMeanVel_apply, ← mul_assoc, ← Real.rpow_add hs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hs _)]; ring_nf
  intro t ht; have ht_pos : 0 < t := by linarith [ht.1]
  have hw_abs : |w t| ≤ |w T₀| + M / γ :=
    abs_le.mpr ⟨by linarith [neg_le_abs (w T₀), show -w t ≤ -w T₀ + M / γ from hneg t ht],
      by linarith [hpos t ht, le_abs_self (w T₀)]⟩
  rw [hw_eq t ht_pos, hw_eq T₀ (by linarith), show M / γ = (5 * C /
    (α * (1 - 3 * K) - 2 * (1 - α))) * (C₁ + C₂) ^ 3 by dsimp [M, γ]; field_simp] at hw_abs
  have hmul := mul_le_mul_of_nonneg_left hw_abs (Real.rpow_nonneg ht_pos.le (-α * (1 - 3 * K)))
  rwa [← mul_assoc, ← Real.rpow_add ht_pos, show -α * (1 - 3 * K) + α * (1 - 3 * K) = 0 by ring,
    Real.rpow_zero, one_mul] at hmul

/-! ### 4. Corrected Energy Functionals and Coercivity Equivalence -/

/-- Cross-term coefficient $c = \frac{1}{2} \frac{\alpha (1 - 3K)}{1 + K}$ in `E_c`. -/
def energyCrossCoeff (α K : ℝ) : ℝ := (1 / 2) * α * (1 - 3 * K) / (1 + K)
theorem energyCrossCoeff_def :
    energyCrossCoeff = fun α K ↦ (1 / 2) * α * (1 - 3 * K) / (1 + K) := by rfl
@[simp, grind =] theorem energyCrossCoeff_apply (α K : ℝ) :
    energyCrossCoeff α K = (1 / 2) * α * (1 - 3 * K) / (1 + K) := by rfl

/-- First-order unweighted base fluid energy. -/
def baseFluidEnergy (K : ℝ) (v L : ℝ → ℝ) : ℝ :=
  (1 / 2) * periodicL2Sq (deriv v) + (K / (2 * (1 + K) ^ 2)) * periodicL2Sq (deriv L)
theorem baseFluidEnergy_def : baseFluidEnergy = fun K v L ↦
    (1 / 2) * periodicL2Sq (deriv v) + (K / (2 * (1 + K) ^ 2)) * periodicL2Sq (deriv L) := by rfl
@[simp, grind =] theorem baseFluidEnergy_apply (K : ℝ) (v L : ℝ → ℝ) : baseFluidEnergy K v L =
    (1 / 2) * periodicL2Sq (deriv v) + (K / (2 * (1 + K) ^ 2)) * periodicL2Sq (deriv L) := by rfl

/-- Second-order unweighted base fluid energy `E_0^{(2)}[v, L]`. -/
def baseFluidEnergy2 (K : ℝ) (v L : ℝ → ℝ) : ℝ :=
  baseFluidEnergy K v L + baseFluidEnergy K (deriv v) (deriv L)
theorem baseFluidEnergy2_def : baseFluidEnergy2 = fun K v L ↦
    baseFluidEnergy K v L + baseFluidEnergy K (deriv v) (deriv L) := by rfl
@[simp, grind =] theorem baseFluidEnergy2_apply (K : ℝ) (v L : ℝ → ℝ) : baseFluidEnergy2 K v L =
    baseFluidEnergy K v L + baseFluidEnergy K (deriv v) (deriv L) := by rfl

/-- Corrected first-order energy functional $E_c[v, L](t)$ with weight $(1 - v^2)^2$. -/
def correctedFluidEnergy (α K t : ℝ) (v L : ℝ → ℝ) : ℝ :=
  (1 / 2) * periodicL2Sq (deriv v) + (K / (2 * (1 + K) ^ 2)) *
    (∫ x in (0 : ℝ)..(2 * Real.pi), (1 - v x ^ 2) ^ 2 * deriv L x ^ 2) +
    energyCrossCoeff α K * t ^ (-(1 - α)) * ∫ x in (0 : ℝ)..(2 * Real.pi), v x * deriv L x
theorem correctedFluidEnergy_def : correctedFluidEnergy = fun α K t v L ↦ (1 / 2) *
    periodicL2Sq (deriv v) + (K / (2 * (1 + K) ^ 2)) * (∫ x in (0 : ℝ)..(2 * Real.pi),
    (1 - v x ^ 2) ^ 2 * deriv L x ^ 2) + energyCrossCoeff α K * t ^ (-(1 - α)) *
    ∫ x in (0 : ℝ)..(2 * Real.pi), v x * deriv L x := by rfl
@[simp, grind =] theorem correctedFluidEnergy_apply (α K t : ℝ) (v L : ℝ → ℝ) :
    correctedFluidEnergy α K t v L = (1 / 2) * periodicL2Sq (deriv v) + (K / (2 * (1 + K) ^ 2)) *
    (∫ x in (0 : ℝ)..(2 * Real.pi), (1 - v x ^ 2) ^ 2 * deriv L x ^ 2) + energyCrossCoeff α K *
    t ^ (-(1 - α)) * ∫ x in (0 : ℝ)..(2 * Real.pi), v x * deriv L x := by rfl

/-- Linearized-metric weighted corrected energy with external weight `(1 - weight^2)^2`. -/
def linWeightedFluidEnergy (α K t : ℝ) (weight v L : ℝ → ℝ) : ℝ :=
  (1 / 2) * periodicL2Sq (deriv v) + (K / (2 * (1 + K) ^ 2)) *
    (∫ x in (0 : ℝ)..(2 * Real.pi), (1 - weight x ^ 2) ^ 2 * deriv L x ^ 2) +
    energyCrossCoeff α K * t ^ (-(1 - α)) * ∫ x in (0 : ℝ)..(2 * Real.pi), v x * deriv L x
theorem linWeightedFluidEnergy_def : linWeightedFluidEnergy = fun α K t weight v L ↦ (1 / 2) *
    periodicL2Sq (deriv v) + (K / (2 * (1 + K) ^ 2)) * (∫ x in (0 : ℝ)..(2 * Real.pi),
    (1 - weight x ^ 2) ^ 2 * deriv L x ^ 2) + energyCrossCoeff α K * t ^ (-(1 - α)) *
    ∫ x in (0 : ℝ)..(2 * Real.pi), v x * deriv L x := by rfl
@[simp, grind =] theorem linWeightedFluidEnergy_apply (α K t : ℝ) (weight v L : ℝ → ℝ) :
    linWeightedFluidEnergy α K t weight v L = (1 / 2) * periodicL2Sq (deriv v) +
    (K / (2 * (1 + K) ^ 2)) * (∫ x in (0 : ℝ)..(2 * Real.pi), (1 - weight x ^ 2) ^ 2 *
    deriv L x ^ 2) + energyCrossCoeff α K * t ^ (-(1 - α)) *
    ∫ x in (0 : ℝ)..(2 * Real.pi), v x * deriv L x := by rfl

/-- Literal second-order corrected energy $E_c^{(2)}[v, L](t)$. -/
def correctedFluidEnergy2 (α K t : ℝ) (v L : ℝ → ℝ) : ℝ :=
  correctedFluidEnergy α K t v L + correctedFluidEnergy α K t (deriv v) (deriv L)
theorem correctedFluidEnergy2_def : correctedFluidEnergy2 = fun α K t v L ↦
    correctedFluidEnergy α K t v L + correctedFluidEnergy α K t (deriv v) (deriv L) := by rfl
@[simp, grind =] theorem correctedFluidEnergy2_apply (α K t : ℝ) (v L : ℝ → ℝ) :
    correctedFluidEnergy2 α K t v L =
      correctedFluidEnergy α K t v L + correctedFluidEnergy α K t (deriv v) (deriv L) := by rfl

/-- Second-order corrected energy using linearized metric weight `(1 - v^2)^2` on 2nd order. -/
def linWeightedFluidEnergy2 (α K t : ℝ) (v L : ℝ → ℝ) : ℝ :=
  correctedFluidEnergy α K t v L + linWeightedFluidEnergy α K t v (deriv v) (deriv L)
theorem linWeightedFluidEnergy2_def : linWeightedFluidEnergy2 = fun α K t v L ↦
    correctedFluidEnergy α K t v L + linWeightedFluidEnergy α K t v (deriv v) (deriv L) := by rfl
@[simp, grind =] theorem linWeightedFluidEnergy2_apply (α K t : ℝ) (v L : ℝ → ℝ) :
    linWeightedFluidEnergy2 α K t v L = correctedFluidEnergy α K t v L +
      linWeightedFluidEnergy α K t v (deriv v) (deriv L) := by rfl

/-- Coercivity time threshold $\max\{1, (4\alpha(1 - 3K) / \sqrt{K})^{1/(1 - \alpha)}\}$. -/
def energyCoerciveThreshold (α K : ℝ) : ℝ :=
  max 1 ((4 * α * (1 - 3 * K) / Real.sqrt K) ^ ((1 - α)⁻¹))
theorem energyCoerciveThreshold_def : energyCoerciveThreshold = fun α K ↦
    max 1 ((4 * α * (1 - 3 * K) / Real.sqrt K) ^ ((1 - α)⁻¹)) := by rfl
@[simp, grind =] theorem energyCoerciveThreshold_apply (α K : ℝ) : energyCoerciveThreshold α K =
    max 1 ((4 * α * (1 - 3 * K) / Real.sqrt K) ^ ((1 - α)⁻¹)) := by rfl

/-- Nonnegativity of `baseFluidEnergy` for `K ≥ 0`. -/
theorem baseFluidEnergy_nonneg {K : ℝ} (hK : 0 ≤ K) (v L : ℝ → ℝ) :
    0 ≤ baseFluidEnergy K v L := by
  rw [baseFluidEnergy_apply]
  exact add_nonneg (mul_nonneg (by norm_num) (periodicL2Sq_nonneg _))
    (mul_nonneg (by positivity) (periodicL2Sq_nonneg _))

/-- Nonnegativity of `baseFluidEnergy2` for `K ≥ 0`. -/
theorem baseFluidEnergy2_nonneg {K : ℝ} (hK : 0 ≤ K) (v L : ℝ → ℝ) : 0 ≤ baseFluidEnergy2 K v L :=
  add_nonneg (baseFluidEnergy_nonneg hK v L) (baseFluidEnergy_nonneg hK (deriv v) (deriv L))

/-- Explicit two-sided equivalence between `baseFluidEnergy2 K v L` and
`perturbationH2Norm v L ^ 2`. -/
theorem baseFluidEnergy2_equiv_sq_perturbationH2Norm {K : ℝ} (hK : 0 < K) (v L : ℝ → ℝ) :
    (K / (8 * (1 + K) ^ 2)) * perturbationH2Norm v L ^ 2 ≤ baseFluidEnergy2 K v L ∧
      baseFluidEnergy2 K v L ≤ (1 / 2) * perturbationH2Norm v L ^ 2 := by
  set a := periodicL2Norm (deriv v); set b := periodicL2Norm (deriv (deriv v))
  set c := periodicL2Norm (deriv L); set d := periodicL2Norm (deriv (deriv L))
  have ha := periodicL2Norm_nonneg (deriv v); have hb := periodicL2Norm_nonneg (deriv (deriv v))
  have hc := periodicL2Norm_nonneg (deriv L); have hd := periodicL2Norm_nonneg (deriv (deriv L))
  have hK_le : K / (2 * (1 + K) ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hcs4 : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
      sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
  have hsum : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ (a + b + c + d) ^ 2 := by
    nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg ha hd,
      mul_nonneg hb hc, mul_nonneg hb hd, mul_nonneg hc hd]
  rw [baseFluidEnergy2_apply, baseFluidEnergy_apply, baseFluidEnergy_apply, ← sq_periodicL2Norm,
    ← sq_periodicL2Norm, ← sq_periodicL2Norm, ← sq_periodicL2Norm, perturbationH2Norm_apply]
  have hmul := mul_le_mul_of_nonneg_left hcs4 (by positivity : 0 ≤ K / (8 * (1 + K) ^ 2))
  rw [show K / (8 * (1 + K) ^ 2) * (4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) =
    (K / (2 * (1 + K) ^ 2)) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) by
    field_simp [show 1 + K ≠ 0 by linarith]; ring] at hmul
  change _ ≤ (1 / 2 * a ^ 2 + K / (2 * (1 + K) ^ 2) * c ^ 2) +
    (1 / 2 * b ^ 2 + K / (2 * (1 + K) ^ 2) * d ^ 2) ∧ _
  exact ⟨hmul.trans (by nlinarith [sq_nonneg a, sq_nonneg b]), by
    linarith [mul_le_mul_of_nonneg_right hK_le (add_nonneg (sq_nonneg c) (sq_nonneg d))]⟩

private lemma abs_integral_mul_deriv_le_l2_mul_l2 {v L : ℝ → ℝ}
    (hv_per : Function.Periodic v (2 * Real.pi)) (hL_per : Function.Periodic L (2 * Real.pi))
    (hv_reg : ContDiff ℝ 1 v) (hL_reg : ContDiff ℝ 1 L) :
    |∫ x in (0 : ℝ)..(2 * Real.pi), v x * deriv L x| ≤
      periodicL2Norm (deriv v) * periodicL2Norm (deriv L) := by
  set μ : ℝ := periodicMean2Pi v; have hcv := hv_reg.continuous
  have hcdL := hL_reg.continuous_deriv (by norm_num)
  rw [show (∫ x in (0 : ℝ)..(2 * Real.pi), v x * deriv L x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), (v x - μ) * deriv L x by
    rw [show (fun x ↦ (v x - μ) * deriv L x) = fun x ↦ v x * deriv L x - μ * deriv L x by
      ext x; ring, intervalIntegral.integral_sub (f := fun x ↦ v x * deriv L x)
      (g := fun x ↦ μ * deriv L x) ((hcv.mul hcdL).intervalIntegrable _ _)
      ((continuous_const.mul hcdL).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      integral_deriv_eq_zero_of_periodic hL_per hL_reg, mul_zero, sub_zero]]
  have hp := poincare_periodic_2pi hv_per hv_reg; rw [← periodicMean2Pi_apply] at hp
  exact (abs_integral_mul_le_periodicL2Norm_mul (hcv.sub continuous_const) hcdL).trans
    (mul_le_mul_of_nonneg_right (by
      rw [periodicL2Norm_apply, periodicL2Norm_apply, periodicL2Sq_apply, periodicL2Sq_apply]
      exact Real.sqrt_le_sqrt hp) (periodicL2Norm_nonneg _))

private lemma cross_term_le_eighth_base {α K t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (ht : energyCoerciveThreshold α K ≤ t) {v L : ℝ → ℝ}
    (hv_per : Function.Periodic v (2 * Real.pi)) (hL_per : Function.Periodic L (2 * Real.pi))
    (hv_reg : ContDiff ℝ 1 v) (hL_reg : ContDiff ℝ 1 L) :
    |energyCrossCoeff α K * t ^ (-(1 - α)) * ∫ x in (0 : ℝ)..(2 * Real.pi), v x * deriv L x| ≤
      (1 / 8) * baseFluidEnergy K v L := by
  have ht_pos : 0 < t := by linarith [(le_max_left _ _).trans ht]
  have hA_pos : 0 < 4 * α * (1 - 3 * K) / Real.sqrt K :=
    div_pos (mul_pos (mul_pos (by norm_num) hα₀) (by linarith)) (Real.sqrt_pos.mpr hK₀)
  have h1mα : 0 < 1 - α := sub_pos.mpr hα₁
  have ht_pow : 4 * α * (1 - 3 * K) / Real.sqrt K ≤ t ^ (1 - α) := by
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hA_pos.le _) ((le_max_right _ _).trans ht)
      h1mα.le
    rwa [← Real.rpow_mul hA_pos.le, inv_mul_cancel₀ h1mα.ne', Real.rpow_one] at hr
  have hc_pos : 0 < energyCrossCoeff α K := by
    rw [energyCrossCoeff_apply]
    exact div_pos (mul_pos (by positivity) (by linarith)) (by linarith)
  have hcoeff : energyCrossCoeff α K * t ^ (-(1 - α)) ≤ Real.sqrt K / (8 * (1 + K)) := by
    rw [Real.rpow_neg ht_pos.le]
    refine (mul_le_mul_of_nonneg_left ((inv_anti₀ hA_pos ht_pow).trans_eq (inv_div _ _))
      hc_pos.le).trans_eq ?_
    rw [energyCrossCoeff_apply]
    field_simp [hα₀.ne', show 1 - 3 * K ≠ 0 by linarith, show 1 + K ≠ 0 by linarith]; ring
  set a := periodicL2Norm (deriv v); set b := periodicL2Norm (deriv L)
  have hab_base : (Real.sqrt K / (1 + K)) * (a * b) ≤ baseFluidEnergy K v L := by
    rw [baseFluidEnergy_apply, ← sq_periodicL2Norm, ← sq_periodicL2Norm]
    have hsq : 0 ≤ (1 / 2 : ℝ) * (a - (Real.sqrt K / (1 + K)) * b) ^ 2 := by positivity
    rw [show (1 / 2 : ℝ) * (a - (Real.sqrt K / (1 + K)) * b) ^ 2 = (1 / 2) * a ^ 2 +
      (K / (2 * (1 + K) ^ 2)) * b ^ 2 - (Real.sqrt K / (1 + K)) * (a * b) by
      field_simp [show 1 + K ≠ 0 by linarith]; ring_nf; rw [Real.sq_sqrt hK₀.le]] at hsq
    change _ ≤ (1 / 2) * a ^ 2 + (K / (2 * (1 + K) ^ 2)) * b ^ 2; linarith
  rw [abs_mul, abs_mul, abs_of_pos hc_pos, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
  refine (mul_le_mul hcoeff (abs_integral_mul_deriv_le_l2_mul_l2 hv_per hL_per hv_reg hL_reg)
    (abs_nonneg _) (by positivity)).trans ?_
  rw [show Real.sqrt K / (8 * (1 + K)) * (a * b) =
    (1 / 8) * ((Real.sqrt K / (1 + K)) * (a * b)) by field_simp [show 1 + K ≠ 0 by linarith]]
  exact mul_le_mul_of_nonneg_left hab_base (by norm_num)

/-- Coercivity bounds `(1/4) E_0 ≤ E_c^{lin} ≤ (3/2) E_0` for `linWeightedFluidEnergy`. -/
theorem linWeightedFluidEnergy_coercive_bounds {α K t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (ht : energyCoerciveThreshold α K ≤ t)
    {weight v L : ℝ → ℝ} (hw_cont : Continuous weight) (hw_half : ∀ x : ℝ, |weight x| ≤ 1 / 2)
    (hv_per : Function.Periodic v (2 * Real.pi)) (hL_per : Function.Periodic L (2 * Real.pi))
    (hv_reg : ContDiff ℝ 1 v) (hL_reg : ContDiff ℝ 1 L) :
    (1 / 4) * baseFluidEnergy K v L ≤ linWeightedFluidEnergy α K t weight v L ∧
      linWeightedFluidEnergy α K t weight v L ≤ (3 / 2) * baseFluidEnergy K v L := by
  have hcdL := hL_reg.continuous_deriv (by norm_num)
  have hint_c : Continuous (fun x ↦ (1 - weight x ^ 2) ^ 2 * deriv L x ^ 2) := by fun_prop
  have hwt_lo : (9 / 16 : ℝ) * periodicL2Sq (deriv L) ≤
      ∫ x in (0 : ℝ)..(2 * Real.pi), (1 - weight x ^ 2) ^ 2 * deriv L x ^ 2 := by
    rw [periodicL2Sq_apply, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on Real.two_pi_pos.le (((hcdL.pow 2).const_mul
      _).intervalIntegrable _ _) (hint_c.intervalIntegrable _ _) fun x _ ↦ by
        have hsq : weight x ^ 2 ≤ 1 / 4 := by have := abs_le.mp (hw_half x); nlinarith
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (weight x)]) (sq_nonneg _)
  have hwt_hi : (∫ x in (0 : ℝ)..(2 * Real.pi), (1 - weight x ^ 2) ^ 2 * deriv L x ^ 2) ≤
      periodicL2Sq (deriv L) := by
    rw [periodicL2Sq_apply]
    exact intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hint_c.intervalIntegrable _ _) ((hcdL.pow 2).intervalIntegrable _ _) fun x _ ↦ by
        have hsq : weight x ^ 2 ≤ 1 / 4 := by have := abs_le.mp (hw_half x); nlinarith
        exact (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (weight x)])
          (sq_nonneg _)).trans_eq (one_mul _)
  have hcross := abs_le.mp (cross_term_le_eighth_base hα₀ hα₁ hK₀ hK₁ ht hv_per hL_per
    hv_reg hL_reg)
  have hK_nn : 0 ≤ K / (2 * (1 + K) ^ 2) := by positivity
  have hv_sq_nn := periodicL2Sq_nonneg (deriv v)
  have hbase_nn := baseFluidEnergy_nonneg hK₀.le v L
  rw [linWeightedFluidEnergy_apply]; rw [baseFluidEnergy_apply] at hbase_nn hcross ⊢
  exact ⟨by linarith [hcross.1, mul_le_mul_of_nonneg_left hwt_lo hK_nn],
    by linarith [hcross.2, mul_le_mul_of_nonneg_left hwt_hi hK_nn]⟩

/-- Coercivity bounds `(1/4) E_0 ≤ E_c ≤ (3/2) E_0` for `correctedFluidEnergy`. -/
theorem correctedFluidEnergy_coercive_bounds {α K t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (ht : energyCoerciveThreshold α K ≤ t)
    {v L : ℝ → ℝ} (hv_per : Function.Periodic v (2 * Real.pi))
    (hL_per : Function.Periodic L (2 * Real.pi))
    (hv_reg : ContDiff ℝ 1 v) (hL_reg : ContDiff ℝ 1 L) (hv_half : ∀ x : ℝ, |v x| ≤ 1 / 2) :
    (1 / 4) * baseFluidEnergy K v L ≤ correctedFluidEnergy α K t v L ∧
      correctedFluidEnergy α K t v L ≤ (3 / 2) * baseFluidEnergy K v L := by
  simpa [correctedFluidEnergy_apply, linWeightedFluidEnergy_apply] using
    linWeightedFluidEnergy_coercive_bounds hα₀ hα₁ hK₀ hK₁ ht hv_reg.continuous hv_half hv_per
      hL_per hv_reg hL_reg

private lemma contDiff_one_deriv_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  simpa using ((contDiff_nat_succ_iff_contDiff_one_iteratedDeriv (n := 1)).mp hf).2

/-- Coercivity bounds `(1/4) E_0^{(2)} ≤ E_c^{(2)} ≤ (3/2) E_0^{(2)}` for literal
`correctedFluidEnergy2` when `t ≥ energyCoerciveThreshold α K`, `|v x| ≤ 1/2`, and
`|deriv v x| ≤ 1/2`. -/
theorem correctedFluidEnergy2_coercive_bounds {α K t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (ht : energyCoerciveThreshold α K ≤ t)
    {v L : ℝ → ℝ} (hv_per : Function.Periodic v (2 * Real.pi))
    (hL_per : Function.Periodic L (2 * Real.pi)) (hv_reg : ContDiff ℝ 2 v)
    (hL_reg : ContDiff ℝ 2 L) (hv_half : ∀ x : ℝ, |v x| ≤ 1 / 2)
    (hdv_half : ∀ x : ℝ, |deriv v x| ≤ 1 / 2) :
    (1 / 4) * baseFluidEnergy2 K v L ≤ correctedFluidEnergy2 α K t v L ∧
      correctedFluidEnergy2 α K t v L ≤ (3 / 2) * baseFluidEnergy2 K v L := by
  have hb1 := correctedFluidEnergy_coercive_bounds hα₀ hα₁ hK₀ hK₁ ht hv_per hL_per
    (hv_reg.of_le (by norm_num)) (hL_reg.of_le (by norm_num)) hv_half
  have hb2 := correctedFluidEnergy_coercive_bounds hα₀ hα₁ hK₀ hK₁ ht
    (periodic_deriv_two_pi hv_per) (periodic_deriv_two_pi hL_per)
    (contDiff_one_deriv_of_two hv_reg) (contDiff_one_deriv_of_two hL_reg) hdv_half
  rw [correctedFluidEnergy2_apply, baseFluidEnergy2_apply]
  exact ⟨by linarith [hb1.1, hb2.1], by linarith [hb1.2, hb2.2]⟩

/-- Coercivity bounds `(1/4) E_0^{(2)} ≤ E_c^{(2),\mathrm{lin}} ≤ (3/2) E_0^{(2)}` for
`linWeightedFluidEnergy2`, requiring only `|v x| ≤ 1/2`. -/
theorem linWeightedFluidEnergy2_coercive_bounds {α K t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (ht : energyCoerciveThreshold α K ≤ t)
    {v L : ℝ → ℝ} (hv_per : Function.Periodic v (2 * Real.pi))
    (hL_per : Function.Periodic L (2 * Real.pi))
    (hv_reg : ContDiff ℝ 2 v) (hL_reg : ContDiff ℝ 2 L) (hv_half : ∀ x : ℝ, |v x| ≤ 1 / 2) :
    (1 / 4) * baseFluidEnergy2 K v L ≤ linWeightedFluidEnergy2 α K t v L ∧
      linWeightedFluidEnergy2 α K t v L ≤ (3 / 2) * baseFluidEnergy2 K v L := by
  have hv1 : ContDiff ℝ 1 v := hv_reg.of_le (by norm_num)
  have hb1 := correctedFluidEnergy_coercive_bounds hα₀ hα₁ hK₀ hK₁ ht hv_per hL_per
    hv1 (hL_reg.of_le (by norm_num)) hv_half
  have hb2 := linWeightedFluidEnergy_coercive_bounds hα₀ hα₁ hK₀ hK₁ ht hv1.continuous hv_half
    (periodic_deriv_two_pi hv_per) (periodic_deriv_two_pi hL_per)
    (contDiff_one_deriv_of_two hv_reg) (contDiff_one_deriv_of_two hL_reg)
  rw [linWeightedFluidEnergy2_apply, baseFluidEnergy2_apply]
  exact ⟨by linarith [hb1.1, hb2.1], by linarith [hb1.2, hb2.2]⟩

/-! ### 5. Weighted Energy ODE Integration and `perturbationH2Norm` Decay -/

/-- Integration of the weighted energy differential inequality `\eqref{360}` on `[T₀, T]`. -/
theorem correctedFluidEnergy2_decay_of_weighted_diff_ineq {α K δ C C₂ T₀ T : ℝ}
    (hα₁ : α < 1) (hδ : IsBootstrapExponent α K δ) (hT₀ : 1 ≤ T₀) (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂)
    {v : ℝ → ℝ → ℝ} {E dW : ℝ → ℝ}
    (hboot_mean : ∀ s ∈ Set.Icc T₀ T, |periodicMean2Pi (v s)| ≤ C₂ * s ^ (-α * (1 - 3 * K) + δ))
    (hdW : ∀ s ∈ Set.Icc T₀ T,
      HasDerivWithinAt (fun τ : ℝ ↦ τ ^ (α * (1 - 3 * K) - δ / 2) * E τ) (dW s) (Set.Icc T₀ T) s)
    (hdW_le : ∀ s ∈ Set.Icc T₀ T, dW s ≤
      C * (s ^ (1 - α) / s) * s ^ (α * (1 - 3 * K) - δ / 2) * |periodicMean2Pi (v s)| ^ 3) :
    ∀ t ∈ Set.Icc T₀ T, E t ≤ t ^ (-(α * (1 - 3 * K) - δ / 2)) *
      (T₀ ^ (α * (1 - 3 * K) - δ / 2) * E T₀ +
        (α * (1 - 3 * K) - 2 * (1 - α))⁻¹ * C * C₂ ^ 3) := by
  rcases hδ with ⟨hδ_pos, -, hδ_gap⟩
  set γ : ℝ := α * (1 - 3 * K) - 2 * (1 - α); have hγ : 0 < γ := by linarith
  have hM : 0 ≤ C * C₂ ^ 3 := by positivity
  have hdW_bound : ∀ s ∈ Set.Icc T₀ T, dW s ≤ C * C₂ ^ 3 * s ^ (-1 - γ) := fun s hs ↦ by
    have hs1 : 1 ≤ s := hT₀.trans hs.1; have hs_pos : 0 < s := by linarith
    have hstep1 := (hdW_le s hs).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (hboot_mean s hs) 3) (by positivity))
    rw [show s ^ (1 - α) / s = s ^ (-α) by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one s, ← Real.rpow_add hs_pos]; ring_nf,
      mul_pow, show (s ^ (-α * (1 - 3 * K) + δ)) ^ 3 = s ^ (3 * (-α * (1 - 3 * K) + δ)) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]; ring_nf,
      show C * s ^ (-α) * s ^ (α * (1 - 3 * K) - δ / 2) *
          (C₂ ^ 3 * s ^ (3 * (-α * (1 - 3 * K) + δ))) =
        C * C₂ ^ 3 * s ^ (-α + (α * (1 - 3 * K) - δ / 2) + 3 * (-α * (1 - 3 * K) + δ)) by
        rw [Real.rpow_add hs_pos, Real.rpow_add hs_pos]; ring] at hstep1
    have hαK : 0 < α * (1 - 3 * K) := by linarith [sub_pos.mpr hα₁]
    exact hstep1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs1
      (by dsimp [γ]; linarith)) hM)
  have hW_bd := upper_bound_of_hasDerivWithinAt_le_rpow hT₀ hγ hM hdW hdW_bound
  intro t ht; have ht_pos : 0 < t := by linarith [ht.1]
  have hmul := mul_le_mul_of_nonneg_left (hW_bd t ht)
    (Real.rpow_nonneg ht_pos.le (-(α * (1 - 3 * K) - δ / 2)))
  rwa [← mul_assoc, ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, one_mul,
    show C * C₂ ^ 3 / γ = γ⁻¹ * C * C₂ ^ 3 by ring] at hmul

/-- Extracting the `perturbationH2Norm` decay bound from any coercive energy bound on `E`. -/
theorem perturbationH2Norm_decay_of_coercive_energy {α K δ C C₂ T₀ t : ℝ} (hK₀ : 0 < K)
    (ht_pos : 0 < t) {v L : ℝ → ℝ → ℝ} {E : ℝ → ℝ}
    (hcoer : (K / (32 * (1 + K) ^ 2)) * perturbationH2Norm (v t) (L t) ^ 2 ≤ E t)
    (hdecay : E t ≤ t ^ (-(α * (1 - 3 * K) - δ / 2)) *
      (T₀ ^ (α * (1 - 3 * K) - δ / 2) * E T₀ + (α * (1 - 3 * K) - 2 * (1 - α))⁻¹ * C * C₂ ^ 3)) :
    perturbationH2Norm (v t) (L t) ≤ Real.sqrt ((32 * (1 + K) ^ 2 / K) *
      (T₀ ^ (α * (1 - 3 * K) - δ / 2) * E T₀ + (α * (1 - 3 * K) - 2 * (1 - α))⁻¹ * C * C₂ ^ 3)) *
        t ^ (-α * (1 - 3 * K) / 2 + δ / 4) := by
  set M₀ : ℝ := T₀ ^ (α * (1 - 3 * K) - δ / 2) * E T₀ +
    (α * (1 - 3 * K) - 2 * (1 - α))⁻¹ * C * C₂ ^ 3
  have h1pK : 0 < 1 + K := by linarith
  have hM₀_nn : 0 ≤ M₀ := nonneg_of_mul_nonneg_right
    (((mul_nonneg (by positivity) (sq_nonneg _)).trans hcoer).trans hdecay)
    (Real.rpow_pos_of_pos ht_pos _)
  have hmul := mul_le_mul_of_nonneg_left (hcoer.trans hdecay)
    (by positivity : 0 ≤ 32 * (1 + K) ^ 2 / K)
  rw [← mul_assoc, show (32 * (1 + K) ^ 2 / K) * (K / (32 * (1 + K) ^ 2)) = 1 by field_simp,
    one_mul] at hmul
  have hsqrt := Real.sqrt_le_sqrt (hmul.trans_eq (by
    ring : _ = (32 * (1 + K) ^ 2 / K) * M₀ * t ^ (-(α * (1 - 3 * K) - δ / 2))))
  rw [Real.sqrt_sq (perturbationH2Norm_nonneg _ _),
    Real.sqrt_mul (mul_nonneg (by positivity) hM₀_nn),
    Real.sqrt_eq_rpow (t ^ (-(α * (1 - 3 * K) - δ / 2))), ← Real.rpow_mul ht_pos.le] at hsqrt
  refine hsqrt.trans_eq ?_; congr 1; ring_nf

private lemma quarter_base_to_h2norm {K : ℝ} (hK₀ : 0 < K) {v L : ℝ → ℝ} {e : ℝ}
    (hcoer : (1 / 4) * baseFluidEnergy2 K v L ≤ e) :
    (K / (32 * (1 + K) ^ 2)) * perturbationH2Norm v L ^ 2 ≤ e := calc
  _ = (1 / 4 : ℝ) * ((K / (8 * (1 + K) ^ 2)) * perturbationH2Norm v L ^ 2) := by
    field_simp [show 1 + K ≠ 0 by linarith]; ring
  _ ≤ (1 / 4 : ℝ) * baseFluidEnergy2 K v L := mul_le_mul_of_nonneg_left
    (baseFluidEnergy2_equiv_sq_perturbationH2Norm hK₀ v L).1 (by norm_num)
  _ ≤ e := hcoer

/-- Extracting the `perturbationH2Norm` decay bound from `\eqref{360}` for
`correctedFluidEnergy2`. -/
theorem perturbationH2Norm_decay_of_energy_and_mean_ineq {α K δ C C₂ T₀ T t : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (hδ : IsBootstrapExponent α K δ)
    (hT₀ : energyCoerciveThreshold α K ≤ T₀) (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂) {v L : ℝ → ℝ → ℝ}
    (hboot_mean : ∀ s ∈ Set.Icc T₀ T, |periodicMean2Pi (v s)| ≤ C₂ * s ^ (-α * (1 - 3 * K) + δ))
    {dW : ℝ → ℝ} (hdW : ∀ s ∈ Set.Icc T₀ T, HasDerivWithinAt
      (fun τ : ℝ ↦ τ ^ (α * (1 - 3 * K) - δ / 2) * correctedFluidEnergy2 α K τ (v τ) (L τ))
      (dW s) (Set.Icc T₀ T) s)
    (hdW_le : ∀ s ∈ Set.Icc T₀ T, dW s ≤
      C * (s ^ (1 - α) / s) * s ^ (α * (1 - 3 * K) - δ / 2) * |periodicMean2Pi (v s)| ^ 3)
    (ht : t ∈ Set.Icc T₀ T) (hv_per : Function.Periodic (v t) (2 * Real.pi))
    (hL_per : Function.Periodic (L t) (2 * Real.pi)) (hv_reg : ContDiff ℝ 2 (v t))
    (hL_reg : ContDiff ℝ 2 (L t)) (hv_half : ∀ x : ℝ, |v t x| ≤ 1 / 2)
    (hdv_half : ∀ x : ℝ, |deriv (v t) x| ≤ 1 / 2) :
    perturbationH2Norm (v t) (L t) ≤ Real.sqrt ((32 * (1 + K) ^ 2 / K) *
      (T₀ ^ (α * (1 - 3 * K) - δ / 2) * correctedFluidEnergy2 α K T₀ (v T₀) (L T₀) +
        (α * (1 - 3 * K) - 2 * (1 - α))⁻¹ * C * C₂ ^ 3)) *
        t ^ (-α * (1 - 3 * K) / 2 + δ / 4) := by
  have hT₀_ge1 : 1 ≤ T₀ := (le_max_left _ _).trans hT₀
  exact perturbationH2Norm_decay_of_coercive_energy (E := fun τ ↦ correctedFluidEnergy2 α K τ
    (v τ) (L τ)) (T₀ := T₀) hK₀ (by linarith [ht.1, hT₀_ge1]) (quarter_base_to_h2norm hK₀
      (correctedFluidEnergy2_coercive_bounds hα₀ hα₁ hK₀ hK₁ (hT₀.trans ht.1) hv_per hL_per
        hv_reg hL_reg hv_half hdv_half).1)
    (correctedFluidEnergy2_decay_of_weighted_diff_ineq (E := fun τ ↦ correctedFluidEnergy2 α K τ
      (v τ) (L τ)) hα₁ hδ hT₀_ge1 hC hC₂ hboot_mean hdW hdW_le t ht)

/-- Extracting the `perturbationH2Norm` decay bound from `\eqref{360}` for
`linWeightedFluidEnergy2`, requiring only `|v t x| ≤ 1/2`. -/
theorem perturbationH2Norm_decay_of_linWeighted_energy_and_mean_ineq {α K δ C C₂ T₀ T t : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (hδ : IsBootstrapExponent α K δ)
    (hT₀ : energyCoerciveThreshold α K ≤ T₀) (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂) {v L : ℝ → ℝ → ℝ}
    (hboot_mean : ∀ s ∈ Set.Icc T₀ T, |periodicMean2Pi (v s)| ≤ C₂ * s ^ (-α * (1 - 3 * K) + δ))
    {dW : ℝ → ℝ} (hdW : ∀ s ∈ Set.Icc T₀ T, HasDerivWithinAt
      (fun τ : ℝ ↦ τ ^ (α * (1 - 3 * K) - δ / 2) * linWeightedFluidEnergy2 α K τ (v τ) (L τ))
      (dW s) (Set.Icc T₀ T) s)
    (hdW_le : ∀ s ∈ Set.Icc T₀ T, dW s ≤
      C * (s ^ (1 - α) / s) * s ^ (α * (1 - 3 * K) - δ / 2) * |periodicMean2Pi (v s)| ^ 3)
    (ht : t ∈ Set.Icc T₀ T) (hv_per : Function.Periodic (v t) (2 * Real.pi))
    (hL_per : Function.Periodic (L t) (2 * Real.pi)) (hv_reg : ContDiff ℝ 2 (v t))
    (hL_reg : ContDiff ℝ 2 (L t)) (hv_half : ∀ x : ℝ, |v t x| ≤ 1 / 2) :
    perturbationH2Norm (v t) (L t) ≤ Real.sqrt ((32 * (1 + K) ^ 2 / K) *
      (T₀ ^ (α * (1 - 3 * K) - δ / 2) * linWeightedFluidEnergy2 α K T₀ (v T₀) (L T₀) +
        (α * (1 - 3 * K) - 2 * (1 - α))⁻¹ * C * C₂ ^ 3)) *
        t ^ (-α * (1 - 3 * K) / 2 + δ / 4) := by
  have hT₀_ge1 : 1 ≤ T₀ := (le_max_left _ _).trans hT₀
  exact perturbationH2Norm_decay_of_coercive_energy (E := fun τ ↦ linWeightedFluidEnergy2 α K τ
    (v τ) (L τ)) (T₀ := T₀) hK₀ (by linarith [ht.1, hT₀_ge1]) (quarter_base_to_h2norm hK₀
      (linWeightedFluidEnergy2_coercive_bounds hα₀ hα₁ hK₀ hK₁ (hT₀.trans ht.1) hv_per hL_per
        hv_reg hL_reg hv_half).1)
    (correctedFluidEnergy2_decay_of_weighted_diff_ineq (E := fun τ ↦ linWeightedFluidEnergy2 α K τ
      (v τ) (L τ)) hα₁ hδ hT₀_ge1 hC hC₂ hboot_mean hdW hdW_le t ht)

end Papers.arxiv_2405_03431
