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
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2405_03431.FluidSystem
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Relativistic Cosmological Euler System, Periodic Norms, and Mean-Velocity Evolution

Formalizes Section II of `arXiv:2405.03431v1`, periodic spatial integrals, and Sobolev
perturbation norms on $\mathbb{S}^1 \cong \mathbb{R} / 2\pi\mathbb{Z}$ under standard Lean axioms.

## Source correspondence
`\label{Euler}`,
`\label{eq:nomrs}`.

## Source comparison notes
- `\label{eq:evol}` prints $t^{-\alpha}/(1 - Kv^2)$ in reaction terms whereas reducing
  `\label{Euler}` yields $t^{-1}/(1 - Kv^2)$; tilted dust fails `printedEulerVelRhs` at $t > 1$.
- `\label{meanvalue}`: `meanVelPoly` is inhomogeneous for $0 < \alpha < 1$, $0 < K < 1/3$, yet
  vanishes at $(0, 0)$ with cubic remainder bound.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_03431

/-- Normalized spatial mean $(2\pi)^{-1} \int_0^{2\pi} g(x)\,dx$ over $[0, 2\pi]$. -/
def periodicMean2Pi (g : ℝ → ℝ) : ℝ := (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), g x
theorem periodicMean2Pi_def :
    periodicMean2Pi = fun g ↦ (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), g x := by rfl
@[simp, grind =] theorem periodicMean2Pi_apply (g : ℝ → ℝ) :
    periodicMean2Pi g = (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), g x := by rfl

/-- Squared spatial $L^2$ norm $\int_0^{2\pi} g(x)^2\,dx$ over $[0, 2\pi]$. -/
def periodicL2Sq (g : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), g x ^ 2
theorem periodicL2Sq_def :
    periodicL2Sq = fun g ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), g x ^ 2 := by rfl
@[simp, grind =] theorem periodicL2Sq_apply (g : ℝ → ℝ) :
    periodicL2Sq g = ∫ x in (0 : ℝ)..(2 * Real.pi), g x ^ 2 := by rfl

/-- Spatial $L^2$ norm $(\int_0^{2\pi} g(x)^2\,dx)^{1/2}$ over $[0, 2\pi]$. -/
def periodicL2Norm (g : ℝ → ℝ) : ℝ := Real.sqrt (periodicL2Sq g)
theorem periodicL2Norm_def : periodicL2Norm = fun g ↦ Real.sqrt (periodicL2Sq g) := by rfl
@[simp, grind =] theorem periodicL2Norm_apply (g : ℝ → ℝ) :
    periodicL2Norm g = Real.sqrt (periodicL2Sq g) := by rfl

/-- Second-order Sobolev perturbation norm $\|(v, L)\|_{(2)}$ from a quiet fluid. -/
def perturbationH2Norm (v L : ℝ → ℝ) : ℝ := periodicL2Norm (deriv v) +
  periodicL2Norm (deriv (deriv v)) + periodicL2Norm (deriv L) + periodicL2Norm (deriv (deriv L))
theorem perturbationH2Norm_def : perturbationH2Norm = fun v L ↦ periodicL2Norm (deriv v) +
    periodicL2Norm (deriv (deriv v)) + periodicL2Norm (deriv L) +
    periodicL2Norm (deriv (deriv L)) := by rfl
@[simp, grind =] theorem perturbationH2Norm_apply (v L : ℝ → ℝ) : perturbationH2Norm v L =
    periodicL2Norm (deriv v) + periodicL2Norm (deriv (deriv v)) + periodicL2Norm (deriv L) +
      periodicL2Norm (deriv (deriv L)) := by rfl

/-- Weighted $k$-th order Sobolev diagnostic energy $\|(v, L)\|_k$. -/
def weightedSobolevEnergy (K : ℝ) (k : ℕ) (v L : ℝ → ℝ) : ℝ :=
  (1 + K) ^ 2 * periodicL2Sq (iteratedDeriv k v) + K * periodicL2Sq (iteratedDeriv k L)
theorem weightedSobolevEnergy_def : weightedSobolevEnergy = fun K k v L ↦
    (1 + K) ^ 2 * periodicL2Sq (iteratedDeriv k v) + K * periodicL2Sq (iteratedDeriv k L) := by
  rfl
@[simp, grind =] theorem weightedSobolevEnergy_apply (K : ℝ) (k : ℕ) (v L : ℝ → ℝ) :
    weightedSobolevEnergy K k v L = (1 + K) ^ 2 * periodicL2Sq (iteratedDeriv k v) +
      K * periodicL2Sq (iteratedDeriv k L) := by rfl

/-- The spatial mean `periodicMean2Pi` of a constant function equals that constant. -/
theorem periodicMean2Pi_const (c : ℝ) : periodicMean2Pi (fun _ ↦ c) = c := by
  rw [periodicMean2Pi_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    inv_mul_cancel_left₀ Real.two_pi_pos.ne']

/-- Additivity of `periodicMean2Pi` on interval-integrable functions over $[0, 2\pi]$. -/
theorem periodicMean2Pi_add {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 (2 * Real.pi))
    (hg : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi)) :
    periodicMean2Pi (fun x ↦ f x + g x) = periodicMean2Pi f + periodicMean2Pi g := by
  simp only [periodicMean2Pi_apply, intervalIntegral.integral_add hf hg, mul_add]

/-- Linearity of `periodicMean2Pi` under subtraction on $[0, 2\pi]$. -/
theorem periodicMean2Pi_sub {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 (2 * Real.pi))
    (hg : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi)) :
    periodicMean2Pi (fun x ↦ f x - g x) = periodicMean2Pi f - periodicMean2Pi g := by
  simp only [periodicMean2Pi_apply, intervalIntegral.integral_sub hf hg, mul_sub]

/-- Scalar homogeneity of `periodicMean2Pi`. -/
theorem periodicMean2Pi_smul (c : ℝ) (g : ℝ → ℝ) :
    periodicMean2Pi (fun x ↦ c * g x) = c * periodicMean2Pi g := by
  rw [periodicMean2Pi_apply, periodicMean2Pi_apply, intervalIntegral.integral_const_mul]; ring

/-- Subtracting `periodicMean2Pi g` produces a function of zero spatial mean on $[0, 2\pi]$. -/
theorem periodicMean2Pi_sub_periodicMean2Pi {g : ℝ → ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi)) :
    periodicMean2Pi (fun x ↦ g x - periodicMean2Pi g) = 0 := by
  rw [periodicMean2Pi_sub hg intervalIntegrable_const, periodicMean2Pi_const, sub_self]

private lemma integral_hasDerivAt_eq_zero_of_periodic {g g' : ℝ → ℝ}
    (hg_per : Function.Periodic g (2 * Real.pi))
    (hg_deriv : ∀ x ∈ Set.uIcc 0 (2 * Real.pi), HasDerivAt g (g' x) x)
    (hg'_int : IntervalIntegrable g' MeasureTheory.volume 0 (2 * Real.pi)) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), g' x = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg'_int]
  have := hg_per 0; rw [zero_add] at this; linarith

/-- The integral over $[0, 2\pi]$ of the derivative of a $C^1$ $2\pi$-periodic function is zero. -/
theorem integral_deriv_eq_zero_of_periodic {g : ℝ → ℝ}
    (hg_per : Function.Periodic g (2 * Real.pi)) (hg : ContDiff ℝ 1 g) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), deriv g x = 0 :=
  integral_hasDerivAt_eq_zero_of_periodic hg_per
    (fun x _ ↦ ((contDiff_one_iff_deriv.mp hg).1 x).hasDerivAt)
    (hg.continuous_deriv_one.intervalIntegrable _ _)

/-- The spatial mean of the derivative of a $C^1$ $2\pi$-periodic function vanishes. -/
theorem periodicMean2Pi_deriv_eq_zero {g : ℝ → ℝ}
    (hg_per : Function.Periodic g (2 * Real.pi)) (hg : ContDiff ℝ 1 g) :
    periodicMean2Pi (deriv g) = 0 := by
  rw [periodicMean2Pi_apply, integral_deriv_eq_zero_of_periodic hg_per hg, mul_zero]

/-- The spatial derivative of a $2\pi$-periodic function is $2\pi$-periodic. -/
theorem periodic_deriv_two_pi {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (deriv f) (2 * Real.pi) := fun x ↦ by
  simpa [deriv_comp_add_const] using congr_fun (congr_arg deriv (funext hf)) x

/-- Nonnegativity of the squared periodic $L^2$ norm. -/
theorem periodicL2Sq_nonneg (g : ℝ → ℝ) : 0 ≤ periodicL2Sq g :=
  intervalIntegral.integral_nonneg Real.two_pi_pos.le fun x _ ↦ sq_nonneg (g x)

/-- Nonnegativity of the periodic $L^2$ norm. -/
theorem periodicL2Norm_nonneg (g : ℝ → ℝ) : 0 ≤ periodicL2Norm g := Real.sqrt_nonneg _

/-- Squaring `periodicL2Norm` recovers `periodicL2Sq`. -/
theorem sq_periodicL2Norm (g : ℝ → ℝ) : periodicL2Norm g ^ 2 = periodicL2Sq g :=
  Real.sq_sqrt (periodicL2Sq_nonneg g)

/-- Nonnegativity of the second-order perturbation norm $\|(v, L)\|_{(2)}$. -/
theorem perturbationH2Norm_nonneg (v L : ℝ → ℝ) : 0 ≤ perturbationH2Norm v L := by
  rw [perturbationH2Norm_apply]
  exact add_nonneg (add_nonneg (add_nonneg (periodicL2Norm_nonneg _) (periodicL2Norm_nonneg _))
    (periodicL2Norm_nonneg _)) (periodicL2Norm_nonneg _)

/-- Nonnegativity of the weighted Sobolev diagnostic energy $\|(v, L)\|_k$ for $K \ge 0$. -/
theorem weightedSobolevEnergy_nonneg {K : ℝ} (hK : 0 ≤ K) (k : ℕ) (v L : ℝ → ℝ) :
    0 ≤ weightedSobolevEnergy K k v L := by
  rw [weightedSobolevEnergy_apply]
  exact add_nonneg (mul_nonneg (sq_nonneg _) (periodicL2Sq_nonneg _))
    (mul_nonneg hK (periodicL2Sq_nonneg _))

/-- Spatially homogeneous profiles $(c_1, c_2)$ have zero perturbation norm $\|(v, L)\|_{(2)}$. -/
theorem perturbationH2Norm_const (c₁ c₂ : ℝ) :
    perturbationH2Norm (fun _ ↦ c₁) (fun _ ↦ c₂) = 0 := by
  simp [perturbationH2Norm_apply, periodicL2Norm_apply, periodicL2Sq_apply]

/-- Periodic integration by parts on $[0, 2\pi]$ for $C^1$ $2\pi$-periodic functions. -/
theorem integral_mul_deriv_eq_neg_integral_deriv_mul_of_periodic {f g : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hg_per : Function.Periodic g (2 * Real.pi))
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), f x * deriv g x =
      -∫ x in (0 : ℝ)..(2 * Real.pi), deriv f x * g x := by
  have hdf := contDiff_one_iff_deriv.mp hf; have hdg := contDiff_one_iff_deriv.mp hg
  have hi1 := (hdf.2.fun_mul hg.continuous).intervalIntegrable (μ := MeasureTheory.volume)
    0 (2 * Real.pi)
  have hi2 := (hf.continuous.fun_mul hdg.2).intervalIntegrable (μ := MeasureTheory.volume)
    0 (2 * Real.pi)
  have hz := integral_hasDerivAt_eq_zero_of_periodic (hf_per.mul hg_per)
    (fun x _ ↦ (hdf.1 x).hasDerivAt.mul (hdg.1 x).hasDerivAt) (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2] at hz; linarith

/-- Periodic orthogonality $\int_0^{2\pi} g(x) g'(x)\,dx = 0$ for $C^1$ $2\pi$-periodic $g$. -/
theorem integral_deriv_mul_self_eq_zero_of_periodic {g : ℝ → ℝ}
    (hg_per : Function.Periodic g (2 * Real.pi)) (hg : ContDiff ℝ 1 g) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), g x * deriv g x = 0 := by
  have := integral_mul_deriv_eq_neg_integral_deriv_mul_of_periodic hg_per hg_per hg hg
  rw [show (∫ x in (0 : ℝ)..(2 * Real.pi), deriv g x * g x) =
    ∫ x in (0 : ℝ)..(2 * Real.pi), g x * deriv g x by congr 1; ext x; ring] at this; linarith

/-- Cauchy--Schwarz inequality $|\int_0^{2\pi} f(x) g(x)\,dx| \le \|f\|_{L^2} \|g\|_{L^2}$. -/
theorem abs_integral_mul_le_periodicL2Norm_mul {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    |∫ x in (0 : ℝ)..(2 * Real.pi), f x * g x| ≤ periodicL2Norm f * periodicL2Norm g := by
  set A := periodicL2Sq f; set B := ∫ x in (0 : ℝ)..(2 * Real.pi), f x * g x
  set C := periodicL2Sq g; have hC_nn : 0 ≤ C := periodicL2Sq_nonneg g
  have hquad : ∀ lam : ℝ, 0 ≤ A + 2 * lam * B + lam ^ 2 * C := fun lam ↦ by
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..(2 * Real.pi), (f x + lam * g x) ^ 2 :=
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
    have hi : ∀ {φ : ℝ → ℝ}, Continuous φ →
        IntervalIntegrable φ MeasureTheory.volume 0 (2 * Real.pi) := fun hφ ↦
      hφ.intervalIntegrable _ _
    have hf2 := hi (hf.fun_pow 2); have hfg := hi (hf.fun_mul hg); have hg2 := hi (hg.fun_pow 2)
    rw [show (fun x ↦ (f x + lam * g x) ^ 2) = fun x ↦ f x ^ 2 +
        (2 * lam * (f x * g x) + lam ^ 2 * g x ^ 2) by ext x; ring,
      intervalIntegral.integral_add hf2 ((hfg.const_mul _).add (hg2.const_mul _)),
      intervalIntegral.integral_add (hfg.const_mul _) (hg2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    dsimp [A, B, C, periodicL2Sq]; linarith
  have hB_sq : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hC_nn with hC0 | hC_pos
    · rw [← hC0, mul_zero]; by_contra hBp
      have hB_ne : B ≠ 0 := fun h0 ↦ hBp (by rw [h0]; norm_num)
      have hs := hquad (-(A + 1) / (2 * B))
      rw [← hC0, mul_zero, add_zero, show 2 * (-(A + 1) / (2 * B)) * B = -(A + 1) by
        field_simp] at hs; linarith
    · have hmul := mul_nonneg (hquad (-B / C)) hC_pos.le; have hC_ne := hC_pos.ne'
      rw [show (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) * C = A * C - B ^ 2 by
        field_simp; ring] at hmul; linarith
  have hnn := mul_nonneg (periodicL2Norm_nonneg f) (periodicL2Norm_nonneg g)
  nlinarith [sq_abs B, abs_nonneg B, show (periodicL2Norm f * periodicL2Norm g) ^ 2 = A * C by
    rw [mul_pow, sq_periodicL2Norm, sq_periodicL2Norm]]

/-- Expansion-normalized velocity right-hand side parameterized by reaction weight `wSrc`. -/
def eulerVelRhsWith (wSrc : ℝ → ℝ) (α K t v dv dL : ℝ) : ℝ :=
  -(α * (1 - 3 * K) / t) * v - t ^ (-α) * ((1 - K) / (1 - K * v ^ 2)) * v * dv -
    t ^ (-α) * (K / (1 + K)) * ((1 - v ^ 2) ^ 2 / (1 - K * v ^ 2)) * dL +
    α * (1 - K) * (1 - 3 * K) * (wSrc t / (1 - K * v ^ 2)) * v ^ 3
theorem eulerVelRhsWith_def : eulerVelRhsWith = fun wSrc α K t v dv dL ↦
    -(α * (1 - 3 * K) / t) * v - t ^ (-α) * ((1 - K) / (1 - K * v ^ 2)) * v * dv -
      t ^ (-α) * (K / (1 + K)) * ((1 - v ^ 2) ^ 2 / (1 - K * v ^ 2)) * dL +
      α * (1 - K) * (1 - 3 * K) * (wSrc t / (1 - K * v ^ 2)) * v ^ 3 := by rfl
@[simp, grind =] theorem eulerVelRhsWith_apply (wSrc : ℝ → ℝ) (α K t v dv dL : ℝ) :
    eulerVelRhsWith wSrc α K t v dv dL = -(α * (1 - 3 * K) / t) * v -
      t ^ (-α) * ((1 - K) / (1 - K * v ^ 2)) * v * dv -
      t ^ (-α) * (K / (1 + K)) * ((1 - v ^ 2) ^ 2 / (1 - K * v ^ 2)) * dL +
      α * (1 - K) * (1 - 3 * K) * (wSrc t / (1 - K * v ^ 2)) * v ^ 3 := by rfl

/-- Expansion-normalized logarithmic density right-hand side parameterized by `wSrc`. -/
def eulerLogRhoRhsWith (wSrc : ℝ → ℝ) (α K t v dv dL : ℝ) : ℝ :=
  -((1 + K) / (1 - K * v ^ 2)) * t ^ (-α) * dv - ((1 - K) / (1 - K * v ^ 2)) * t ^ (-α) * v * dL +
    α * (1 + K) * (1 - 3 * K) * (wSrc t / (1 - K * v ^ 2)) * v ^ 2
theorem eulerLogRhoRhsWith_def : eulerLogRhoRhsWith = fun wSrc α K t v dv dL ↦
    -((1 + K) / (1 - K * v ^ 2)) * t ^ (-α) * dv -
      ((1 - K) / (1 - K * v ^ 2)) * t ^ (-α) * v * dL +
      α * (1 + K) * (1 - 3 * K) * (wSrc t / (1 - K * v ^ 2)) * v ^ 2 := by rfl
@[simp, grind =] theorem eulerLogRhoRhsWith_apply (wSrc : ℝ → ℝ) (α K t v dv dL : ℝ) :
    eulerLogRhoRhsWith wSrc α K t v dv dL = -((1 + K) / (1 - K * v ^ 2)) * t ^ (-α) * dv -
      ((1 - K) / (1 - K * v ^ 2)) * t ^ (-α) * v * dL +
      α * (1 + K) * (1 - 3 * K) * (wSrc t / (1 - K * v ^ 2)) * v ^ 2 := by rfl

/-- Velocity evolution right-hand side with the printed reaction weight $w(t) = t^{-\alpha}$. -/
def printedEulerVelRhs (α K t v dv dL : ℝ) : ℝ :=
  eulerVelRhsWith (fun s ↦ s ^ (-α)) α K t v dv dL
theorem printedEulerVelRhs_def : printedEulerVelRhs =
    fun α K t v dv dL ↦ eulerVelRhsWith (fun s ↦ s ^ (-α)) α K t v dv dL := by rfl
@[simp, grind =] theorem printedEulerVelRhs_apply (α K t v dv dL : ℝ) :
    printedEulerVelRhs α K t v dv dL = eulerVelRhsWith (fun s ↦ s ^ (-α)) α K t v dv dL := by rfl

/-- Logarithmic density evolution right-hand side with the printed weight $w(t) = t^{-\alpha}$. -/
def printedEulerLogRhoRhs (α K t v dv dL : ℝ) : ℝ :=
  eulerLogRhoRhsWith (fun s ↦ s ^ (-α)) α K t v dv dL
theorem printedEulerLogRhoRhs_def : printedEulerLogRhoRhs =
    fun α K t v dv dL ↦ eulerLogRhoRhsWith (fun s ↦ s ^ (-α)) α K t v dv dL := by rfl
@[simp, grind =] theorem printedEulerLogRhoRhs_apply (α K t v dv dL : ℝ) :
    printedEulerLogRhoRhs α K t v dv dL =
      eulerLogRhoRhsWith (fun s ↦ s ^ (-α)) α K t v dv dL := by rfl

/-- Velocity evolution right-hand side with the exact covariant reaction weight $w(t) = t^{-1}$. -/
def exactEulerVelRhs (α K t v dv dL : ℝ) : ℝ := eulerVelRhsWith Inv.inv α K t v dv dL
theorem exactEulerVelRhs_def :
    exactEulerVelRhs = fun α K t v dv dL ↦ eulerVelRhsWith Inv.inv α K t v dv dL := by rfl
@[simp, grind =] theorem exactEulerVelRhs_apply (α K t v dv dL : ℝ) :
    exactEulerVelRhs α K t v dv dL = eulerVelRhsWith Inv.inv α K t v dv dL := by rfl

/-- Logarithmic density right-hand side with the exact covariant reaction weight $w(t) = t^{-1}$. -/
def exactEulerLogRhoRhs (α K t v dv dL : ℝ) : ℝ := eulerLogRhoRhsWith Inv.inv α K t v dv dL
theorem exactEulerLogRhoRhs_def :
    exactEulerLogRhoRhs = fun α K t v dv dL ↦ eulerLogRhoRhsWith Inv.inv α K t v dv dL := by rfl
@[simp, grind =] theorem exactEulerLogRhoRhs_apply (α K t v dv dL : ℝ) :
    exactEulerLogRhoRhs α K t v dv dL = eulerLogRhoRhsWith Inv.inv α K t v dv dL := by rfl

/-- Classical $2\pi$-periodic subluminal solution of the parameterized Euler system on $S$. -/
def IsParameterizedEulerSolutionOn (wSrc : ℝ → ℝ) (α K : ℝ) (S : Set ℝ) (v L : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ S, Function.Periodic (v t) (2 * Real.pi) ∧ Function.Periodic (L t) (2 * Real.pi)) ∧
    (∀ t ∈ S, ∀ x : ℝ, |v t x| < 1) ∧ (∀ t ∈ S, ∀ x : ℝ, HasDerivWithinAt (fun s ↦ v s x)
      (eulerVelRhsWith wSrc α K t (v t x) (deriv (v t) x) (deriv (L t) x)) S t ∧
      HasDerivWithinAt (fun s ↦ L s x)
        (eulerLogRhoRhsWith wSrc α K t (v t x) (deriv (v t) x) (deriv (L t) x)) S t)
theorem isParameterizedEulerSolutionOn_def : IsParameterizedEulerSolutionOn = fun wSrc α K S v L ↦
    (∀ t ∈ S, Function.Periodic (v t) (2 * Real.pi) ∧ Function.Periodic (L t) (2 * Real.pi)) ∧
    (∀ t ∈ S, ∀ x : ℝ, |v t x| < 1) ∧ (∀ t ∈ S, ∀ x : ℝ, HasDerivWithinAt (fun s ↦ v s x)
      (eulerVelRhsWith wSrc α K t (v t x) (deriv (v t) x) (deriv (L t) x)) S t ∧
      HasDerivWithinAt (fun s ↦ L s x)
        (eulerLogRhoRhsWith wSrc α K t (v t x) (deriv (v t) x) (deriv (L t) x)) S t) := by rfl
@[simp, grind =] theorem isParameterizedEulerSolutionOn_iff (wSrc : ℝ → ℝ) (α K : ℝ) (S : Set ℝ)
    (v L : ℝ → ℝ → ℝ) : IsParameterizedEulerSolutionOn wSrc α K S v L ↔
      (∀ t ∈ S, Function.Periodic (v t) (2 * Real.pi) ∧ Function.Periodic (L t) (2 * Real.pi)) ∧
      (∀ t ∈ S, ∀ x : ℝ, |v t x| < 1) ∧ (∀ t ∈ S, ∀ x : ℝ, HasDerivWithinAt (fun s ↦ v s x)
        (eulerVelRhsWith wSrc α K t (v t x) (deriv (v t) x) (deriv (L t) x)) S t ∧
        HasDerivWithinAt (fun s ↦ L s x)
          (eulerLogRhoRhsWith wSrc α K t (v t x) (deriv (v t) x) (deriv (L t) x)) S t) := by rfl

/-- Global classical $2\pi$-periodic subluminal solution of the parameterized Euler system on
$[1, \infty)$ (with right-hand time derivative within `[1, ∞)` at $t = 1$). -/
def IsParameterizedEulerSolution (wSrc : ℝ → ℝ) (α K : ℝ) (v L : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ≥ 1, Function.Periodic (v t) (2 * Real.pi) ∧ Function.Periodic (L t) (2 * Real.pi)) ∧
    (∀ t ≥ 1, ∀ x : ℝ, |v t x| < 1) ∧
    (∀ t ≥ 1, ∀ x : ℝ, HasDerivWithinAt (fun s ↦ v s x)
        (eulerVelRhsWith wSrc α K t (v t x) (deriv (v t) x) (deriv (L t) x)) (Set.Ici 1) t ∧
      HasDerivWithinAt (fun s ↦ L s x)
        (eulerLogRhoRhsWith wSrc α K t (v t x) (deriv (v t) x) (deriv (L t) x)) (Set.Ici 1) t)
theorem isParameterizedEulerSolution_def : IsParameterizedEulerSolution = fun wSrc α K v L ↦
    (∀ t ≥ 1, Function.Periodic (v t) (2 * Real.pi) ∧ Function.Periodic (L t) (2 * Real.pi)) ∧
    (∀ t ≥ 1, ∀ x : ℝ, |v t x| < 1) ∧
    (∀ t ≥ 1, ∀ x : ℝ, HasDerivWithinAt (fun s ↦ v s x)
        (eulerVelRhsWith wSrc α K t (v t x) (deriv (v t) x) (deriv (L t) x)) (Set.Ici 1) t ∧
      HasDerivWithinAt (fun s ↦ L s x)
        (eulerLogRhoRhsWith wSrc α K t (v t x) (deriv (v t) x) (deriv (L t) x)) (Set.Ici 1) t) :=
  by rfl
@[simp, grind =] theorem isParameterizedEulerSolution_iff (wSrc : ℝ → ℝ) (α K : ℝ)
    (v L : ℝ → ℝ → ℝ) : IsParameterizedEulerSolution wSrc α K v L ↔
      (∀ t ≥ 1, Function.Periodic (v t) (2 * Real.pi) ∧ Function.Periodic (L t) (2 * Real.pi)) ∧
      (∀ t ≥ 1, ∀ x : ℝ, |v t x| < 1) ∧
      (∀ t ≥ 1, ∀ x : ℝ, HasDerivWithinAt (fun s ↦ v s x)
          (eulerVelRhsWith wSrc α K t (v t x) (deriv (v t) x) (deriv (L t) x)) (Set.Ici 1) t ∧
        HasDerivWithinAt (fun s ↦ L s x)
          (eulerLogRhoRhsWith wSrc α K t (v t x) (deriv (v t) x) (deriv (L t) x)) (Set.Ici 1) t) :=
  by rfl

/-- Global classical solution of the printed Euler system ($w(t) = t^{-\alpha}$) for $t \ge 1$. -/
def IsPrintedEulerSolution (α K : ℝ) (v L : ℝ → ℝ → ℝ) : Prop :=
  IsParameterizedEulerSolution (fun s ↦ s ^ (-α)) α K v L
theorem isPrintedEulerSolution_def : IsPrintedEulerSolution =
    fun α K v L ↦ IsParameterizedEulerSolution (fun s ↦ s ^ (-α)) α K v L := by rfl
@[simp, grind =] theorem isPrintedEulerSolution_iff (α K : ℝ) (v L : ℝ → ℝ → ℝ) :
    IsPrintedEulerSolution α K v L ↔
      IsParameterizedEulerSolution (fun s ↦ s ^ (-α)) α K v L := by rfl

/-- Global classical solution of the exact covariant Euler system ($w(t) = t^{-1}$) for
$t \ge 1$. -/
def IsExactEulerSolution (α K : ℝ) (v L : ℝ → ℝ → ℝ) : Prop :=
  IsParameterizedEulerSolution Inv.inv α K v L
theorem isExactEulerSolution_def :
    IsExactEulerSolution = fun α K v L ↦ IsParameterizedEulerSolution Inv.inv α K v L := by rfl
@[simp, grind =] theorem isExactEulerSolution_iff (α K : ℝ) (v L : ℝ → ℝ → ℝ) :
    IsExactEulerSolution α K v L ↔ IsParameterizedEulerSolution Inv.inv α K v L := by rfl

/-- Every quiet fluid equilibrium $(v, L) = (0, L_0)$ solves `IsParameterizedEulerSolution`. -/
theorem isParameterizedEulerSolution_quiet (wSrc : ℝ → ℝ) (α K L₀ : ℝ) :
    IsParameterizedEulerSolution wSrc α K (fun _ _ ↦ 0) (fun _ _ ↦ L₀) := by
  refine ⟨fun _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ _ ↦ by norm_num, fun t _ x ↦ ?_⟩
  rw [deriv_const, deriv_const]
  exact ⟨(hasDerivWithinAt_const t (Set.Ici 1) 0).congr_deriv (by rw [eulerVelRhsWith_apply]; ring),
    (hasDerivWithinAt_const t (Set.Ici 1) L₀).congr_deriv (by rw [eulerLogRhoRhsWith_apply]; ring)⟩

/-- $\mathbb{T}^2$-symmetric covariant barotropic relativistic Euler equations on the flat
power-law FLRW metric $-dt^2 + t^{2\alpha} \delta_{ij} dx^i dx^j$ for $t \ge 1$ (with right-hand
time derivatives within `[1, ∞)` at $t = 1$). -/
def IsCovariantBarotropicEulerFLRW (α K : ℝ) (ρ u0 u1 : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ≥ 1, Function.Periodic (ρ t) (2 * Real.pi) ∧ Function.Periodic (u0 t) (2 * Real.pi) ∧
      Function.Periodic (u1 t) (2 * Real.pi)) ∧
    (∀ t ≥ 1, ∀ x : ℝ, 0 < ρ t x ∧ IsLorentzNormalizedVel α t (u0 t x) (u1 t x)) ∧
    (∀ t ≥ 1, ∀ x : ℝ, DifferentiableAt ℝ (ρ t) x ∧ DifferentiableAt ℝ (u0 t) x ∧
      DifferentiableAt ℝ (u1 t) x) ∧
    (∀ t ≥ 1, ∀ x : ℝ, ∃ ρ_t u0_t u1_t : ℝ,
      HasDerivWithinAt (fun s ↦ ρ s x) ρ_t (Set.Ici 1) t ∧
      HasDerivWithinAt (fun s ↦ u0 s x) u0_t (Set.Ici 1) t ∧
      HasDerivWithinAt (fun s ↦ u1 s x) u1_t (Set.Ici 1) t ∧
      u0 t x * ρ_t + u1 t x * deriv (ρ t) x +
        (1 + K) * ρ t x * (u0_t + deriv (u1 t) x + (3 * α / t) * u0 t x) = 0 ∧
      (1 + K) * ρ t x * (u0 t x * u1_t + u1 t x * deriv (u1 t) x +
        (2 * α / t) * u0 t x * u1 t x) + K * ((t ^ (-2 * α) + u1 t x ^ 2) * deriv (ρ t) x +
        u0 t x * u1 t x * ρ_t) = 0)
theorem isCovariantBarotropicEulerFLRW_def : IsCovariantBarotropicEulerFLRW = fun α K ρ u0 u1 ↦
    (∀ t ≥ 1, Function.Periodic (ρ t) (2 * Real.pi) ∧ Function.Periodic (u0 t) (2 * Real.pi) ∧
      Function.Periodic (u1 t) (2 * Real.pi)) ∧
    (∀ t ≥ 1, ∀ x : ℝ, 0 < ρ t x ∧ IsLorentzNormalizedVel α t (u0 t x) (u1 t x)) ∧
    (∀ t ≥ 1, ∀ x : ℝ, DifferentiableAt ℝ (ρ t) x ∧ DifferentiableAt ℝ (u0 t) x ∧
      DifferentiableAt ℝ (u1 t) x) ∧
    (∀ t ≥ 1, ∀ x : ℝ, ∃ ρ_t u0_t u1_t : ℝ,
      HasDerivWithinAt (fun s ↦ ρ s x) ρ_t (Set.Ici 1) t ∧
      HasDerivWithinAt (fun s ↦ u0 s x) u0_t (Set.Ici 1) t ∧
      HasDerivWithinAt (fun s ↦ u1 s x) u1_t (Set.Ici 1) t ∧
      u0 t x * ρ_t + u1 t x * deriv (ρ t) x +
        (1 + K) * ρ t x * (u0_t + deriv (u1 t) x + (3 * α / t) * u0 t x) = 0 ∧
      (1 + K) * ρ t x * (u0 t x * u1_t + u1 t x * deriv (u1 t) x +
        (2 * α / t) * u0 t x * u1 t x) + K * ((t ^ (-2 * α) + u1 t x ^ 2) * deriv (ρ t) x +
        u0 t x * u1 t x * ρ_t) = 0) := by rfl
@[simp, grind =] theorem isCovariantBarotropicEulerFLRW_iff (α K : ℝ) (ρ u0 u1 : ℝ → ℝ → ℝ) :
    IsCovariantBarotropicEulerFLRW α K ρ u0 u1 ↔
      (∀ t ≥ 1, Function.Periodic (ρ t) (2 * Real.pi) ∧ Function.Periodic (u0 t) (2 * Real.pi) ∧
        Function.Periodic (u1 t) (2 * Real.pi)) ∧
      (∀ t ≥ 1, ∀ x : ℝ, 0 < ρ t x ∧ IsLorentzNormalizedVel α t (u0 t x) (u1 t x)) ∧
      (∀ t ≥ 1, ∀ x : ℝ, DifferentiableAt ℝ (ρ t) x ∧ DifferentiableAt ℝ (u0 t) x ∧
        DifferentiableAt ℝ (u1 t) x) ∧
      (∀ t ≥ 1, ∀ x : ℝ, ∃ ρ_t u0_t u1_t : ℝ,
        HasDerivWithinAt (fun s ↦ ρ s x) ρ_t (Set.Ici 1) t ∧
        HasDerivWithinAt (fun s ↦ u0 s x) u0_t (Set.Ici 1) t ∧
        HasDerivWithinAt (fun s ↦ u1 s x) u1_t (Set.Ici 1) t ∧
        u0 t x * ρ_t + u1 t x * deriv (ρ t) x +
          (1 + K) * ρ t x * (u0_t + deriv (u1 t) x + (3 * α / t) * u0 t x) = 0 ∧
        (1 + K) * ρ t x * (u0 t x * u1_t + u1 t x * deriv (u1 t) x +
          (2 * α / t) * u0 t x * u1 t x) + K * ((t ^ (-2 * α) + u1 t x ^ 2) * deriv (ρ t) x +
          u0 t x * u1 t x * ρ_t) = 0) := by rfl

/-- Exact covariant-to-normalized reduction: any smooth solution $(\rho, u^0, u^1)$ of
`IsCovariantBarotropicEulerFLRW` with $0 \le K < 1$ maps to `IsExactEulerSolution`. -/
theorem exactEuler_of_isCovariantBarotropicEulerFLRW {α K : ℝ} (hK₀ : 0 ≤ K) (hK₁ : K < 1)
    {ρ u0 u1 : ℝ → ℝ → ℝ} (hcov : IsCovariantBarotropicEulerFLRW α K ρ u0 u1) :
    IsExactEulerSolution α K (fun t x ↦ expansionNormVel α t (u0 t x) (u1 t x))
      (fun t x ↦ expansionNormLogRho α K t (ρ t x)) := by
  rcases hcov with ⟨hper, hphys, hdiff, heq⟩
  set v : ℝ → ℝ → ℝ := fun t x ↦ expansionNormVel α t (u0 t x) (u1 t x)
  set L : ℝ → ℝ → ℝ := fun t x ↦ expansionNormLogRho α K t (ρ t x)
  refine ⟨fun t ht ↦ ⟨fun x ↦ by simp [v, (hper t ht).2.1 x, (hper t ht).2.2 x],
      fun x ↦ by simp [L, (hper t ht).1 x]⟩,
    fun t ht x ↦ abs_expansionNormVel_lt_one (by linarith) (hphys t ht x).2, fun t ht x ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  rcases hphys t ht x with ⟨hρ_pos, hlor⟩
  rcases (isLorentzNormalizedVel_iff α t (u0 t x) (u1 t x)).mp hlor with ⟨hu0_pos, hlor_eq⟩
  rcases hdiff t ht x with ⟨hd_ρx, hd_u0x, hd_u1x⟩
  rcases heq t ht x with ⟨ρ_t, u0_t, u1_t, hd_ρt, hd_u0t, hd_u1t, hcont_eq, hmom_eq⟩
  have hu0_ne := hu0_pos.ne'; have hρ_ne := hρ_pos.ne'; have ht_ne := ht_pos.ne'
  have hta_ne := (Real.rpow_pos_of_pos ht_pos α).ne'; have h1pK_ne : 1 + K ≠ 0 := by linarith
  have hrpow_2 : t ^ (2 * α) = (t ^ α) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; ring_nf
  have h1mv2 : 1 - v t x ^ 2 = 1 / u0 t x ^ 2 := one_sub_sq_expansionNormVel ht_pos hlor
  have h1mv2_ne : 1 - v t x ^ 2 ≠ 0 := by rw [h1mv2]; positivity
  have h1mKv2_ne : 1 - K * v t x ^ 2 ≠ 0 :=
    (one_sub_mul_sq_expansionNormVel_pos ht_pos hK₁.le hlor).ne'
  have hlor_alg : (t ^ α) ^ 2 * u1 t x ^ 2 = u0 t x ^ 2 - 1 := by rw [hrpow_2] at hlor_eq; linarith
  have hdu0x : deriv (u0 t) x = (t ^ α) ^ 2 * u1 t x * deriv (u1 t) x / u0 t x := by
    have hd_lor_x : HasDerivAt (fun y ↦ -(u0 t y ^ 2) + t ^ (2 * α) * u1 t y ^ 2) 0 x := by
      rw [show (fun y ↦ -(u0 t y ^ 2) + t ^ (2 * α) * u1 t y ^ 2) = fun _ ↦ (-1 : ℝ) from
        funext fun y ↦ ((isLorentzNormalizedVel_iff _ _ _ _).mp (hphys t ht y).2).2]
      exact hasDerivAt_const x (-1 : ℝ)
    have hrel := HasDerivAt.unique ((((hd_u0x.hasDerivAt.pow 2).neg).add
      ((hd_u1x.hasDerivAt.pow 2).const_mul (t ^ (2 * α)))).congr_deriv (by dsimp)) hd_lor_x
    rw [hrpow_2] at hrel; exact eq_div_of_mul_eq hu0_ne (by linarith)
  have huniq : UniqueDiffWithinAt ℝ (Set.Ici 1) t := uniqueDiffOn_Ici (1 : ℝ) t ht
  have hdu0t : u0_t = ((t ^ α) ^ 2 * (α / t) * u1 t x ^ 2 +
      (t ^ α) ^ 2 * u1 t x * u1_t) / u0 t x := by
    have hd_lor_t : HasDerivWithinAt
        (fun s ↦ -(u0 s x ^ 2) + s ^ (2 * α) * u1 s x ^ 2) 0 (Set.Ici 1) t := by
      refine (hasDerivWithinAt_const t (Set.Ici 1) (-1 : ℝ)).congr_of_eventuallyEq
        (eventuallyEq_nhdsWithin_of_eqOn fun s hs ↦
          ((isLorentzNormalizedVel_iff _ _ _ _).mp (hphys s hs x).2).2) ?_
      exact ((isLorentzNormalizedVel_iff _ _ _ _).mp hlor).2
    have hrel := congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (huniq.eq
      ((((hd_u0t.pow 2).neg).add
        ((Real.hasDerivAt_rpow_const (Or.inl ht_ne)).hasDerivWithinAt.mul
          (hd_u1t.pow 2))).congr_deriv (by dsimp))
      hd_lor_t)
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] at hrel
    rw [Real.rpow_sub ht_pos, Real.rpow_one, hrpow_2] at hrel
    exact eq_div_of_mul_eq hu0_ne (by linear_combination -(1 / 2) * hrel)
  set vt := α * t ^ (α - 1) * (u1 t x / u0 t x) + t ^ α *
    ((u1_t * u0 t x - u1 t x * u0_t) / u0 t x ^ 2)
  have hdv_t : HasDerivWithinAt (fun s ↦ v s x) vt (Set.Ici 1) t := by
    simp_rw [v, expansionNormVel_apply]
    exact ((Real.hasDerivAt_rpow_const (Or.inl ht_ne)).hasDerivWithinAt.mul
      (hd_u1t.div hd_u0t hu0_ne)).congr_deriv (by dsimp [vt])
  set Lt := (3 * α * (1 + K)) / t + ρ_t / ρ t x
  have hdL_t : HasDerivWithinAt (fun s ↦ L s x) Lt (Set.Ici 1) t := by
    simp_rw [L, expansionNormLogRho_apply]
    refine (((Real.hasDerivAt_rpow_const (Or.inl ht_ne)).hasDerivWithinAt.mul hd_ρt).log
      (mul_pos (Real.rpow_pos_of_pos ht_pos _) hρ_pos).ne').congr_deriv ?_
    dsimp [Lt]; rw [Real.rpow_sub ht_pos, Real.rpow_one]
    have := (Real.rpow_pos_of_pos ht_pos (3 * α * (1 + K))).ne'; field_simp
  have hu1x_alg : deriv (u1 t) x = u0 t x ^ 3 * (t ^ α)⁻¹ * deriv (v t) x := by
    have hdv_x : deriv (v t) x =
        t ^ α * ((deriv (u1 t) x * u0 t x - u1 t x * deriv (u0 t) x) / u0 t x ^ 2) := by
      simp_rw [v, expansionNormVel_apply]
      exact ((hd_u1x.hasDerivAt.div hd_u0x.hasDerivAt hu0_ne).const_mul (t ^ α)).deriv
    rw [hdv_x, hdu0x]; field_simp; linear_combination deriv (u1 t) x * hlor_alg
  have hu1t_alg : u1_t = u0 t x ^ 3 * (t ^ α)⁻¹ * vt - (α / t) * u1 t x := by
    dsimp [vt]; rw [Real.rpow_sub ht_pos, Real.rpow_one, hdu0t]; field_simp
    linear_combination (u1_t * t + α * u1 t x) * hlor_alg
  have hu1_v : u1 t x = (t ^ α)⁻¹ * u0 t x * v t x := by
    rw [show v t x = t ^ α * (u1 t x / u0 t x) from expansionNormVel_apply α t _ _]; field_simp
  have hu0t_alg : u0_t = u0 t x ^ 3 * v t x * vt := by
    rw [hdu0t, hu1t_alg, show v t x = t ^ α * (u1 t x / u0 t x) from expansionNormVel_apply α t _ _]
    field_simp; ring
  have hρx_alg : deriv (ρ t) x = ρ t x * deriv (L t) x := by
    have hdL_x : deriv (L t) x = deriv (ρ t) x / ρ t x := by
      simp_rw [L, expansionNormLogRho_apply]
      exact (((hd_ρx.hasDerivAt.const_mul _).log
        (mul_pos (Real.rpow_pos_of_pos ht_pos _) hρ_pos).ne').congr_deriv (by field_simp)).deriv
    rw [hdL_x]; field_simp
  have hρt_alg : ρ_t = ρ t x * (Lt - (3 * α * (1 + K)) / t) := by
    dsimp [Lt]; field_simp; ring
  have hmetric_u : t ^ (-2 * α) + u1 t x ^ 2 = ((t ^ α) ^ 2)⁻¹ * u0 t x ^ 2 := by
    rw [show -2 * α = -(2 * α) by ring, Real.rpow_neg ht_pos.le, hrpow_2]; field_simp
    linarith [hlor_alg]
  have hu02 : u0 t x ^ 2 = 1 / (1 - v t x ^ 2) := by rw [h1mv2, one_div_one_div]
  rw [hρt_alg, hρx_alg, hu0t_alg, hu1x_alg, hu1_v] at hcont_eq
  rw [hmetric_u, hρt_alg, hρx_alg, hu1t_alg, hu1x_alg, hu1_v] at hmom_eq
  generalize vt = vt_g at hdv_t hcont_eq hmom_eq; generalize Lt = Lt_g at hdL_t hcont_eq hmom_eq
  have hc' : (Lt_g * t ^ α + v t x * deriv (L t) x) * (1 - v t x ^ 2) +
      (1 + K) * (t ^ α * v t x * vt_g + deriv (v t) x) = 0 := by
    have h := congr_arg (· * (1 - v t x ^ 2) * t ^ α / (ρ t x * u0 t x)) hcont_eq
    simp only [zero_mul, zero_div] at h
    have h' : (Lt_g * t ^ α + v t x * deriv (L t) x) * (1 - v t x ^ 2) + (1 + K) *
        (t ^ α * v t x * vt_g + deriv (v t) x) * ((1 - v t x ^ 2) * u0 t x ^ 2) = 0 := by
      convert h using 1; field_simp; ring
    rwa [hu02, mul_one_div_cancel h1mv2_ne, mul_one] at h'
  have hm' : (1 + K) * ((t ^ α * vt_g + v t x * deriv (v t) x) * t +
      α * t ^ α * v t x * (1 - v t x ^ 2)) + K * (1 - v t x ^ 2) *
      (t * (deriv (L t) x + v t x * t ^ α * Lt_g) - 3 * α * (1 + K) * t ^ α * v t x) = 0 := by
    have h := congr_arg (· * (1 - v t x ^ 2) * (t ^ α) ^ 2 * t / (ρ t x * u0 t x ^ 2)) hmom_eq
    simp only [zero_mul, zero_div] at h
    have h' : (1 + K) * ((t ^ α * vt_g + v t x * deriv (v t) x) * t *
          ((1 - v t x ^ 2) * u0 t x ^ 2) + α * t ^ α * v t x * (1 - v t x ^ 2)) +
        K * (1 - v t x ^ 2) * (t * (deriv (L t) x + v t x * t ^ α * Lt_g) -
          3 * α * (1 + K) * t ^ α * v t x) = 0 := by convert h using 1; field_simp; ring
    rwa [hu02, mul_one_div_cancel h1mv2_ne, mul_one] at h'
  refine ⟨hdv_t.congr_deriv ?_, hdL_t.congr_deriv ?_⟩
  · rw [eulerVelRhsWith_apply, Real.rpow_neg ht_pos.le]; field_simp
    linear_combination hm' - K * t * v t x * hc'
  · rw [eulerLogRhoRhsWith_apply, Real.rpow_neg ht_pos.le]
    have hLt : (1 - v t x ^ 2) * ((1 - K * v t x ^ 2) * t * t ^ α * Lt_g -
        (-(1 + K) * t * deriv (v t) x - (1 - K) * t * v t x * deriv (L t) x +
          α * (1 + K) * (1 - 3 * K) * t ^ α * v t x ^ 2)) = 0 := by
      linear_combination t * hc' - v t x * hm'
    field_simp; linear_combination (mul_eq_zero.mp hLt).resolve_left h1mv2_ne

/-- Pointwise `HasDerivAt` and `deriv` extraction at any interior time $t > 1$ from
`IsCovariantBarotropicEulerFLRW`. -/
theorem covariant_euler_deriv_of_gt_one {α K : ℝ} {ρ u0 u1 : ℝ → ℝ → ℝ}
    (hcov : IsCovariantBarotropicEulerFLRW α K ρ u0 u1) {t : ℝ} (ht : 1 < t) (x : ℝ) :
    u0 t x * deriv (fun s ↦ ρ s x) t + u1 t x * deriv (ρ t) x +
      (1 + K) * ρ t x *
        (deriv (fun s ↦ u0 s x) t + deriv (u1 t) x + (3 * α / t) * u0 t x) = 0 ∧
    (1 + K) * ρ t x * (u0 t x * deriv (fun s ↦ u1 s x) t + u1 t x * deriv (u1 t) x +
      (2 * α / t) * u0 t x * u1 t x) + K * ((t ^ (-2 * α) + u1 t x ^ 2) * deriv (ρ t) x +
      u0 t x * u1 t x * deriv (fun s ↦ ρ s x) t) = 0 := by
  rcases hcov.2.2.2 t ht.le x with ⟨ρ_t, u0_t, u1_t, hd_ρ, hd_u0, hd_u1, h1, h2⟩
  rw [(hd_ρ.hasDerivAt (Ici_mem_nhds ht)).deriv, (hd_u0.hasDerivAt (Ici_mem_nhds ht)).deriv,
    (hd_u1.hasDerivAt (Ici_mem_nhds ht)).deriv]
  exact ⟨h1, h2⟩

/-- Inverse normalized-to-covariant reconstruction: any spatially $C^1$ solution $(v, L)$ of
`IsExactEulerSolution` with $0 \le K < 1$ reconstructs $(\rho, u^0, u^1)$ solving
`IsCovariantBarotropicEulerFLRW` and recovering `(v, L)` under `expansionNormVel` and
`expansionNormLogRho`. -/
theorem isCovariantBarotropicEulerFLRW_of_isExactEulerSolution {α K : ℝ}
    (hK₀ : 0 ≤ K) (hK₁ : K < 1) {v L : ℝ → ℝ → ℝ}
    (hex : IsExactEulerSolution α K v L)
    (hv_diff : ∀ t ≥ 1, Differentiable ℝ (v t))
    (hL_diff : ∀ t ≥ 1, Differentiable ℝ (L t)) :
    let ρ : ℝ → ℝ → ℝ := fun t x ↦ t ^ (-(3 * α * (1 + K))) * Real.exp (L t x)
    let u0 : ℝ → ℝ → ℝ := fun t x ↦ (1 - v t x ^ 2) ^ (-(1 / 2 : ℝ))
    let u1 : ℝ → ℝ → ℝ := fun t x ↦ t ^ (-α) * v t x * (1 - v t x ^ 2) ^ (-(1 / 2 : ℝ))
    IsCovariantBarotropicEulerFLRW α K ρ u0 u1 ∧
      (∀ t ≥ 1, ∀ x : ℝ, expansionNormVel α t (u0 t x) (u1 t x) = v t x ∧
        expansionNormLogRho α K t (ρ t x) = L t x) := by
  intro ρ u0 u1
  rcases (isExactEulerSolution_iff α K v L).mp hex with hparam
  rcases (isParameterizedEulerSolution_iff Inv.inv α K v L).mp hparam with ⟨hper, hsub, heq⟩
  have hrec : ∀ t ≥ 1, ∀ x : ℝ, IsLorentzNormalizedVel α t (u0 t x) (u1 t x) ∧
      expansionNormVel α t (u0 t x) (u1 t x) = v t x ∧
      expansionNormLogRho α K t (ρ t x) = L t x := fun t ht x ↦ by
    have ht_pos : 0 < t := by linarith
    obtain ⟨hlor, hv_eq⟩ := isLorentzNormalizedVel_of_abs_lt_one α ht_pos (hsub t ht x)
    refine ⟨hlor, hv_eq, ?_⟩
    dsimp [ρ]; rw [expansionNormLogRho_apply, ← mul_assoc, ← Real.rpow_add ht_pos,
      add_neg_cancel, Real.rpow_zero, one_mul, Real.log_exp]
  refine ⟨⟨fun t ht ↦ ⟨fun x ↦ by simp [ρ, (hper t ht).2 x],
      fun x ↦ by simp [u0, (hper t ht).1 x], fun x ↦ by simp [u1, (hper t ht).1 x]⟩,
    fun t ht x ↦ ⟨mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _),
      (hrec t ht x).1⟩,
    fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩, fun t ht x ↦ (hrec t ht x).2⟩
  · have ht_pos : 0 < t := by linarith
    have hv_lt := abs_lt.mp (hsub t ht x)
    have h1mv_pos : 0 < 1 - v t x ^ 2 := sub_pos.mpr (by nlinarith [hv_lt.1, hv_lt.2])
    have hu0_x : HasDerivAt (u0 t)
        (v t x * (1 - v t x ^ 2) ^ (-(3 / 2 : ℝ)) * deriv (v t) x) x :=
      ((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl h1mv_pos.ne')).comp_of_eq x
        (((hv_diff t ht x).hasDerivAt.pow 2).const_sub 1) rfl).congr_deriv (by
          rw [show (-(1 / 2 : ℝ) : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring)
    refine ⟨((hL_diff t ht x).hasDerivAt.exp.const_mul _).differentiableAt,
      hu0_x.differentiableAt, ?_⟩
    have hu1_eq : (fun y ↦ (t ^ (-α) * v t y) * u0 t y) = u1 t := funext fun y ↦ rfl
    have h1 := ((hv_diff t ht x).hasDerivAt.const_mul (t ^ (-α))).fun_mul hu0_x
    rw [hu1_eq] at h1
    exact h1.differentiableAt
  · have ht_pos : 0 < t := by linarith
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have hv_lt := abs_lt.mp (hsub t ht x)
    have h1mv_pos : 0 < 1 - v t x ^ 2 := sub_pos.mpr (by nlinarith [hv_lt.1, hv_lt.2])
    have h1mv_ne : 1 - v t x ^ 2 ≠ 0 := h1mv_pos.ne'
    have h1mKv_pos : 0 < 1 - K * v t x ^ 2 := by
      have : K * v t x ^ 2 ≤ 1 * v t x ^ 2 := mul_le_mul_of_nonneg_right hK₁.le (sq_nonneg _)
      linarith
    have h1mKv_ne : 1 - K * v t x ^ 2 ≠ 0 := h1mKv_pos.ne'
    have h1pK_ne : 1 + K ≠ 0 := by linarith
    rcases heq t ht x with ⟨hvt, hLt⟩
    set vt := eulerVelRhsWith Inv.inv α K t (v t x) (deriv (v t) x) (deriv (L t) x)
    set Lt := eulerLogRhoRhsWith Inv.inv α K t (v t x) (deriv (v t) x) (deriv (L t) x)
    have hu0_sq : u0 t x ^ 2 = (1 - v t x ^ 2)⁻¹ := by
      dsimp [u0]
      rw [← Real.rpow_natCast ((1 - v t x ^ 2) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul h1mv_pos.le]
      norm_num [Real.rpow_neg_one]
    have hp_m12 : (-(1 / 2 : ℝ) : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    have hu0_3 : (1 - v t x ^ 2) ^ (-(3 / 2 : ℝ)) = u0 t x ^ 3 := by
      have h3 : (-(1 / 2 : ℝ)) * (3 : ℕ) = -(3 / 2 : ℝ) := by norm_num
      dsimp [u0]
      rw [← Real.rpow_natCast ((1 - v t x ^ 2) ^ (-(1 / 2 : ℝ))) 3, ← Real.rpow_mul h1mv_pos.le, h3]
    have hu0_t : HasDerivWithinAt (fun s ↦ u0 s x) (u0 t x ^ 3 * v t x * vt) (Set.Ici 1) t := by
      have h1 := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ))
        (Or.inl h1mv_ne)).comp_hasDerivWithinAt_of_eq t ((hvt.pow 2).const_sub 1) rfl
      refine h1.congr_deriv ?_
      rw [hp_m12, hu0_3]; ring
    have hu1_t : HasDerivWithinAt (fun s ↦ u1 s x)
        (u0 t x ^ 3 * t ^ (-α) * vt - (α / t) * u1 t x) (Set.Ici 1) t := by
      have hta : HasDerivWithinAt (fun s ↦ s ^ (-α)) (-α * t ^ (-α - 1)) (Set.Ici 1) t :=
        Real.hasDerivAt_rpow_const (p := -α) (Or.inl ht_ne) |>.hasDerivWithinAt
      refine ((hta.fun_mul hvt).fun_mul hu0_t).congr_deriv ?_
      have htr : t ^ (-α - 1) = t ^ (-α) * t⁻¹ := by
        rw [Real.rpow_sub ht_pos, Real.rpow_one, div_eq_mul_inv]
      have hu03 : u0 t x ^ 3 = (1 - v t x ^ 2)⁻¹ * u0 t x := by
        rw [show u0 t x ^ 3 = u0 t x ^ 2 * u0 t x by ring, hu0_sq]
      dsimp only [u1]; rw [htr, hu03]; field_simp [h1mv_ne, ht_ne]; ring
    have hρ_t : HasDerivWithinAt (fun s ↦ ρ s x)
        (ρ t x * (Lt - 3 * α * (1 + K) / t)) (Set.Ici 1) t := by
      have hta : HasDerivWithinAt (fun s ↦ s ^ (-(3 * α * (1 + K))))
          (-(3 * α * (1 + K)) * t ^ (-(3 * α * (1 + K)) - 1)) (Set.Ici 1) t :=
        Real.hasDerivAt_rpow_const (p := -(3 * α * (1 + K))) (Or.inl ht_ne) |>.hasDerivWithinAt
      have hexpL : HasDerivWithinAt (fun s ↦ Real.exp (L s x))
          (Real.exp (L t x) * Lt) (Set.Ici 1) t := hLt.exp
      refine (hta.fun_mul hexpL).congr_deriv ?_
      dsimp [ρ]
      have htr : t ^ (-(3 * α * (1 + K)) - 1) = t ^ (-(3 * α * (1 + K))) * t⁻¹ := by
        rw [Real.rpow_sub ht_pos, Real.rpow_one, div_eq_mul_inv]
      rw [htr]; ring
    have hu0_x_d : HasDerivAt (u0 t) (u0 t x ^ 3 * v t x * deriv (v t) x) x :=
      (((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl h1mv_ne)).comp_of_eq x
        (((hv_diff t ht x).hasDerivAt.pow 2).const_sub 1) rfl).congr_deriv
        (by rw [hp_m12, hu0_3]; ring))
    have hu0_x : deriv (u0 t) x = u0 t x ^ 3 * v t x * deriv (v t) x := hu0_x_d.deriv
    have hu0_3_alg : u0 t x ^ 3 - u0 t x ^ 3 * v t x ^ 2 = u0 t x := by
      rw [show u0 t x ^ 3 - u0 t x ^ 3 * v t x ^ 2 = u0 t x ^ 2 * (1 - v t x ^ 2) * u0 t x by ring,
        hu0_sq, inv_mul_cancel₀ h1mv_ne, one_mul]
    have hu1_x : deriv (u1 t) x = u0 t x ^ 3 * t ^ (-α) * deriv (v t) x := by
      have hu1_eq : (fun y ↦ (t ^ (-α) * v t y) * u0 t y) = u1 t := funext fun y ↦ rfl
      have h1 := ((hv_diff t ht x).hasDerivAt.const_mul (t ^ (-α))).fun_mul hu0_x_d
      rw [hu1_eq] at h1
      rw [h1.deriv]
      linear_combination -t ^ (-α) * deriv (v t) x * hu0_3_alg
    have hρ_x : deriv (ρ t) x = ρ t x * deriv (L t) x := by
      have h1 : HasDerivAt (ρ t)
          (t ^ (-(3 * α * (1 + K))) * (Real.exp (L t x) * deriv (L t) x)) x :=
        ((hL_diff t ht x).hasDerivAt.exp.const_mul _)
      rw [h1.deriv]; dsimp [ρ]; ring
    have hta_sq : t ^ (-2 * α) = (t ^ (-α)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; ring_nf
    have hu1_val : u1 t x = t ^ (-α) * v t x * u0 t x := by rfl
    have hu03 : u0 t x ^ 3 = (1 - v t x ^ 2)⁻¹ * u0 t x := by
      rw [show u0 t x ^ 3 = u0 t x ^ 2 * u0 t x by ring, hu0_sq]
    refine ⟨_, _, _, hρ_t, hu0_t, hu1_t, ?_, ?_⟩
    · dsimp only [vt, Lt, eulerVelRhsWith, eulerLogRhoRhsWith]
      rw [hρ_x, hu1_x, hu1_val, hu03]
      field_simp [h1mv_ne, h1mKv_ne, h1pK_ne, ht_ne]
      ring
    · dsimp only [vt, Lt, eulerVelRhsWith, eulerLogRhoRhsWith]
      rw [hρ_x, hu1_x, hu1_val, hta_sq, hu03]
      ring_nf
      rw [hu0_sq]
      field_simp [h1mv_ne, h1mKv_ne, h1pK_ne, ht_ne]
      ring

/-- Spatially homogeneous tilted dust velocity $v(t) = c t^{-\alpha}/\sqrt{1 + c^2 t^{-2\alpha}}$.
-/
def tiltedDustVel (α c t : ℝ) : ℝ := c * t ^ (-α) / Real.sqrt (1 + c ^ 2 * t ^ (-2 * α))
theorem tiltedDustVel_def :
    tiltedDustVel = fun α c t ↦ c * t ^ (-α) / Real.sqrt (1 + c ^ 2 * t ^ (-2 * α)) := by rfl
@[simp, grind =] theorem tiltedDustVel_apply (α c t : ℝ) :
    tiltedDustVel α c t = c * t ^ (-α) / Real.sqrt (1 + c ^ 2 * t ^ (-2 * α)) := by rfl

/-- Spatially homogeneous tilted dust density $L(t) = -\frac{1}{2}\log(1 + c^2 t^{-2\alpha})$. -/
def tiltedDustLogRho (α c t : ℝ) : ℝ := -(1 / 2 : ℝ) * Real.log (1 + c ^ 2 * t ^ (-2 * α))
theorem tiltedDustLogRho_def :
    tiltedDustLogRho = fun α c t ↦ -(1 / 2 : ℝ) * Real.log (1 + c ^ 2 * t ^ (-2 * α)) := by rfl
@[simp, grind =] theorem tiltedDustLogRho_apply (α c t : ℝ) :
    tiltedDustLogRho α c t = -(1 / 2 : ℝ) * Real.log (1 + c ^ 2 * t ^ (-2 * α)) := by rfl

/-- Genuine-carrier counterexample: for $K = 0$, $0 < \alpha < 1$, and $c \ne 0$, tilted dust
solves `IsExactEulerSolution` while failing `printedEulerVelRhs` at every $t > 1$. -/
theorem tiltedDust_isExactEulerSolution_and_not_printed {α c : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hc : c ≠ 0) :
    IsExactEulerSolution α 0 (fun t _ ↦ tiltedDustVel α c t)
        (fun t _ ↦ tiltedDustLogRho α c t) ∧
      (∀ t > 1, ∀ x : ℝ, ¬ HasDerivAt (fun s ↦ tiltedDustVel α c s)
        (printedEulerVelRhs α 0 t (tiltedDustVel α c t)
          (deriv (fun _ : ℝ ↦ tiltedDustVel α c t) x)
          (deriv (fun _ : ℝ ↦ tiltedDustLogRho α c t) x)) t) ∧
      ¬ IsPrintedEulerSolution α 0 (fun t _ ↦ tiltedDustVel α c t)
        (fun t _ ↦ tiltedDustLogRho α c t) := by
  have hstep : ∀ t > (0 : ℝ), |tiltedDustVel α c t| < 1 ∧
      HasDerivAt (tiltedDustVel α c)
        (-(α / t) * tiltedDustVel α c t + α * t⁻¹ * tiltedDustVel α c t ^ 3) t ∧
      HasDerivAt (tiltedDustLogRho α c) (α * t⁻¹ * tiltedDustVel α c t ^ 2) t := fun t ht ↦ by
    set q := c * t ^ (-α)
    have hq_sq : q ^ 2 = c ^ 2 * t ^ (-2 * α) := by
      dsimp [q]; rw [mul_pow, ← Real.rpow_natCast (t ^ (-α)) 2, ← Real.rpow_mul ht.le]; ring_nf
    have hden_pos : 0 < 1 + c ^ 2 * t ^ (-2 * α) := by rw [← hq_sq]; linarith [sq_nonneg q]
    have hsqrt_ne := (Real.sqrt_pos.mpr hden_pos).ne'; have ht_ne := ht.ne'
    have hdq : HasDerivAt (fun s : ℝ ↦ c * s ^ (-α)) (-(α / t) * q) t :=
      ((Real.hasDerivAt_rpow_const (Or.inl ht_ne)).const_mul c).congr_deriv
        (by dsimp [q]; rw [Real.rpow_sub ht, Real.rpow_one]; ring)
    have hd_arg : HasDerivAt (fun s : ℝ ↦ 1 + c ^ 2 * s ^ (-2 * α)) (-(2 * α / t) * q ^ 2) t :=
      (((Real.hasDerivAt_rpow_const (Or.inl ht_ne)).const_mul (c ^ 2)).const_add 1).congr_deriv
        (by rw [hq_sq, Real.rpow_sub ht, Real.rpow_one]; ring)
    refine ⟨abs_lt.mpr (by
        have hsq : tiltedDustVel α c t ^ 2 < 1 := by
          rw [tiltedDustVel_apply, div_pow, Real.sq_sqrt hden_pos.le,
            show c * t ^ (-α) = q by rfl, hq_sq, div_lt_one hden_pos]; linarith
        constructor <;> nlinarith),
      (hdq.div (hd_arg.sqrt hden_pos.ne') hsqrt_ne).congr_deriv (by
        rw [tiltedDustVel_apply]; dsimp [q]; field_simp; ring),
      ((hd_arg.log hden_pos.ne').const_mul (-(1 / 2 : ℝ))).congr_deriv (by
        rw [tiltedDustVel_apply, div_pow, Real.sq_sqrt hden_pos.le]
        have := hden_pos.ne'; dsimp [q]; rw [hq_sq]; field_simp)⟩
  have hnot_pt : ∀ t > 1, ∀ x : ℝ, ¬ HasDerivAt (fun s ↦ tiltedDustVel α c s)
      (printedEulerVelRhs α 0 t (tiltedDustVel α c t) (deriv (fun _ : ℝ ↦ tiltedDustVel α c t) x)
        (deriv (fun _ : ℝ ↦ tiltedDustLogRho α c t) x)) t := fun t ht x hbad ↦ by
    have heq := (hstep t (by linarith)).2.1.unique hbad
    rw [deriv_const, deriv_const, printedEulerVelRhs_apply, eulerVelRhsWith_apply] at heq
    have hdiff : α * (t⁻¹ - t ^ (-α)) * tiltedDustVel α c t ^ 3 = 0 := by ring_nf at heq ⊢; linarith
    have hv_ne : tiltedDustVel α c t ≠ 0 := div_ne_zero (mul_ne_zero hc
      (Real.rpow_pos_of_pos (by linarith) _).ne') (Real.sqrt_pos.mpr (by positivity)).ne'
    have hlt : t⁻¹ < t ^ (-α) :=
      Real.rpow_neg_one t ▸ Real.rpow_lt_rpow_of_exponent_lt ht (by linarith)
    exact mul_ne_zero (mul_ne_zero hα₀.ne' (sub_ne_zero.mpr hlt.ne)) (pow_ne_zero 3 hv_ne) hdiff
  refine ⟨⟨fun _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun t ht _ ↦ (hstep t (by linarith)).1, fun t ht x ↦ ?_⟩,
    hnot_pt, fun hpr ↦ hnot_pt 2 (by norm_num) 0
      ((hpr.2.2 2 (by norm_num) 0).1.hasDerivAt (Ici_mem_nhds (by norm_num)))⟩
  rcases (hstep t (by linarith)).2 with ⟨hdv, hdL⟩; rw [deriv_const, deriv_const]
  exact ⟨(hdv.congr_deriv (by rw [eulerVelRhsWith_apply]; dsimp; ring)).hasDerivWithinAt,
    (hdL.congr_deriv (by rw [eulerLogRhoRhsWith_apply]; dsimp; ring)).hasDerivWithinAt⟩

/-- Parameterized polynomial factor $h_w(\partial_x L, v)$ for reaction weight ratio `wRatio`. -/
def meanVelPolyWith (wRatio α K dL v : ℝ) : ℝ :=
  -(K * (K - 2) / (1 + K)) * dL - (K / (1 + K)) * v ^ 2 * dL +
    α * (1 - K) * (1 - 3 * K) * wRatio * v
theorem meanVelPolyWith_def : meanVelPolyWith = fun wRatio α K dL v ↦
    -(K * (K - 2) / (1 + K)) * dL - (K / (1 + K)) * v ^ 2 * dL +
      α * (1 - K) * (1 - 3 * K) * wRatio * v := by rfl
@[simp, grind =] theorem meanVelPolyWith_apply (wRatio α K dL v : ℝ) :
    meanVelPolyWith wRatio α K dL v = -(K * (K - 2) / (1 + K)) * dL -
      (K / (1 + K)) * v ^ 2 * dL + α * (1 - K) * (1 - 3 * K) * wRatio * v := by rfl

/-- Polynomial factor $h(\partial_x L, v)$ in the mean-velocity evolution equation. -/
def meanVelPoly (α K dL v : ℝ) : ℝ :=
  -(K * (K - 2) / (1 + K)) * dL - (K / (1 + K)) * v ^ 2 * dL + α * (1 - K) * (1 - 3 * K) * v
theorem meanVelPoly_def : meanVelPoly = fun α K dL v ↦
    -(K * (K - 2) / (1 + K)) * dL - (K / (1 + K)) * v ^ 2 * dL +
      α * (1 - K) * (1 - 3 * K) * v := by rfl
@[simp, grind =] theorem meanVelPoly_apply (α K dL v : ℝ) :
    meanVelPoly α K dL v = -(K * (K - 2) / (1 + K)) * dL -
      (K / (1 + K)) * v ^ 2 * dL + α * (1 - K) * (1 - 3 * K) * v := by rfl

/-- At unit reaction ratio `wRatio = 1`, `meanVelPolyWith` coincides with `meanVelPoly`. -/
theorem meanVelPolyWith_one (α K dL v : ℝ) :
    meanVelPolyWith 1 α K dL v = meanVelPoly α K dL v := by
  simp [meanVelPolyWith_apply, meanVelPoly_apply]

private lemma integral_convective_eq_zero {K : ℝ} (hK₀ : 0 ≤ K) (hK₁ : K < 1) {v : ℝ → ℝ}
    (hv_per : Function.Periodic v (2 * Real.pi)) (hv_diff : ContDiff ℝ 1 v)
    (hv_sub : ∀ x : ℝ, |v x| < 1) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), ((1 - K) / (1 - K * v x ^ 2)) * v x * deriv v x = 0 := by
  have hpos : ∀ x : ℝ, 0 < 1 - K * v x ^ 2 := fun x ↦ by
    have := abs_lt.mp (hv_sub x); nlinarith [sq_nonneg (v x)]
  have hdv := (contDiff_one_iff_deriv.mp hv_diff).1
  have hcont : Continuous (fun x ↦ ((1 - K) / (1 - K * v x ^ 2)) * v x * deriv v x) :=
    ((continuous_const.div (continuous_const.sub (continuous_const.mul (hv_diff.continuous.pow 2)))
      fun x ↦ (hpos x).ne').mul hv_diff.continuous).mul hv_diff.continuous_deriv_one
  have hint := hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  rcases eq_or_lt_of_le hK₀ with rfl | hK_pos
  · exact integral_hasDerivAt_eq_zero_of_periodic (g := fun x ↦ (1 / 2 : ℝ) * v x ^ 2)
      (fun x ↦ by simp [hv_per x]) (fun x _ ↦ (((hdv x).hasDerivAt.pow 2).const_mul
        (1 / 2 : ℝ)).congr_deriv (by dsimp; ring)) hint
  · refine integral_hasDerivAt_eq_zero_of_periodic
      (g := fun x ↦ -((1 - K) / (2 * K)) * Real.log (1 - K * v x ^ 2))
      (fun x ↦ by simp [hv_per x]) (fun x _ ↦ ?_) hint
    have hd_in : HasDerivAt (fun y ↦ 1 - K * v y ^ 2) (-(2 * K * v x * deriv v x)) x :=
      ((((hdv x).hasDerivAt.pow 2).const_mul K).const_sub 1).congr_deriv (by dsimp; ring)
    refine ((hd_in.log (hpos x).ne').const_mul (-((1 - K) / (2 * K)))).congr_deriv ?_
    have := hK_pos.ne'; have := (hpos x).ne'; field_simp

/-- Spatial cancellation identity for `eulerVelRhsWith` over $[0, 2\pi]$. -/
theorem periodicMean2Pi_eulerVelRhsWith (wSrc : ℝ → ℝ) {α K t : ℝ} (ht : 0 < t)
    (hK₀ : 0 ≤ K) (hK₁ : K < 1) {v L : ℝ → ℝ}
    (hv_per : Function.Periodic v (2 * Real.pi)) (hL_per : Function.Periodic L (2 * Real.pi))
    (hv_diff : ContDiff ℝ 1 v) (hL_diff : ContDiff ℝ 1 L) (hv_sub : ∀ x : ℝ, |v x| < 1) :
    periodicMean2Pi (fun x ↦ eulerVelRhsWith wSrc α K t (v x) (deriv v x) (deriv L x)) =
      -(α * (1 - 3 * K) / t) * periodicMean2Pi v +
        periodicMean2Pi (fun x ↦ (v x ^ 2 * t ^ (-α) / (1 - K * v x ^ 2)) *
          meanVelPolyWith (wSrc t * t ^ α) α K (deriv L x) (v x)) := by
  have hpos : ∀ x : ℝ, 0 < 1 - K * v x ^ 2 := fun x ↦ by
    have := abs_lt.mp (hv_sub x); nlinarith [sq_nonneg (v x)]
  set wr := wSrc t * t ^ α
  have hw_eq : wSrc t = t ^ (-α) * wr := by
    dsimp [wr]; rw [mul_left_comm, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, mul_one]
  set rem := fun x ↦ (v x ^ 2 * t ^ (-α) / (1 - K * v x ^ 2)) *
    meanVelPolyWith wr α K (deriv L x) (v x)
  set conv := fun x ↦ ((1 - K) / (1 - K * v x ^ 2)) * v x * deriv v x
  have hpt : (fun x ↦ eulerVelRhsWith wSrc α K t (v x) (deriv v x) (deriv L x)) =
      fun x ↦ (-(α * (1 - 3 * K) / t) * v x + rem x) -
        (t ^ (-α) * conv x + t ^ (-α) * (K / (1 + K)) * deriv L x) := funext fun x ↦ by
    dsimp only [rem, conv]; rw [eulerVelRhsWith_apply, meanVelPolyWith_apply, hw_eq]
    have := (hpos x).ne'; have h1pK : 1 + K ≠ 0 := (by linarith); field_simp; ring
  have hcv := hv_diff.continuous; have hcdL := hL_diff.continuous_deriv_one
  have hcden : Continuous (fun x ↦ 1 - K * v x ^ 2) :=
    continuous_const.sub (continuous_const.mul (hcv.pow 2))
  have hcrem : Continuous rem :=
    (((hcv.pow 2).mul continuous_const).div hcden fun x ↦ (hpos x).ne').mul <| by
      simp only [meanVelPolyWith_apply]
      exact ((continuous_const.mul hcdL).sub ((continuous_const.mul (hcv.pow 2)).mul hcdL)).add
        (continuous_const.mul hcv)
  have hcconv : Continuous conv :=
    ((continuous_const.div hcden fun x ↦ (hpos x).ne').mul hcv).mul hv_diff.continuous_deriv_one
  have hi_v := (hcv.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)).const_mul
    (-(α * (1 - 3 * K) / t))
  have hi_rem := hcrem.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  have hi_conv := (hcconv.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)).const_mul
    (t ^ (-α))
  have hi_dL := (hcdL.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)).const_mul
    (t ^ (-α) * (K / (1 + K)))
  rw [hpt, periodicMean2Pi_apply, intervalIntegral.integral_sub (hi_v.add hi_rem)
    (hi_conv.add hi_dL), intervalIntegral.integral_add hi_v hi_rem,
    intervalIntegral.integral_add hi_conv hi_dL, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_convective_eq_zero hK₀ hK₁ hv_per hv_diff hv_sub,
    integral_deriv_eq_zero_of_periodic hL_per hL_diff, periodicMean2Pi_apply,
    periodicMean2Pi_apply]; ring

/-- Spatial cancellation identity for `printedEulerVelRhs` ($w(t) = t^{-\alpha}$). -/
theorem periodicMean2Pi_printedEulerVelRhs {α K t : ℝ} (ht : 0 < t)
    (hK₀ : 0 ≤ K) (hK₁ : K < 1) {v L : ℝ → ℝ}
    (hv_per : Function.Periodic v (2 * Real.pi)) (hL_per : Function.Periodic L (2 * Real.pi))
    (hv_diff : ContDiff ℝ 1 v) (hL_diff : ContDiff ℝ 1 L) (hv_sub : ∀ x : ℝ, |v x| < 1) :
    periodicMean2Pi (fun x ↦ printedEulerVelRhs α K t (v x) (deriv v x) (deriv L x)) =
      -(α * (1 - 3 * K) / t) * periodicMean2Pi v +
        periodicMean2Pi (fun x ↦
          (v x ^ 2 * t ^ (-α) / (1 - K * v x ^ 2)) * meanVelPoly α K (deriv L x) (v x)) := by
  have hratio : t ^ (-α) * t ^ α = 1 := by rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  simpa [printedEulerVelRhs_apply, hratio, meanVelPolyWith_one] using
    periodicMean2Pi_eulerVelRhsWith (α := α) (fun s ↦ s ^ (-α)) ht hK₀ hK₁ hv_per hL_per hv_diff
      hL_diff hv_sub

/-- Leibniz differentiation under $\int_0^{2\pi}$ within any convex time domain $S$. -/
theorem hasDerivWithinAt_integral_two_pi {S : Set ℝ} (hS : Convex ℝ S) {F F' : ℝ → ℝ → ℝ}
    {t : ℝ} (ht : t ∈ S)
    (hF_cont : ∀ s ∈ S, ContinuousOn (F s) (Set.Icc 0 (2 * Real.pi)))
    (hF_deriv : ∀ s ∈ S, ∀ x ∈ Set.Icc 0 (2 * Real.pi),
      HasDerivWithinAt (fun τ ↦ F τ x) (F' s x) S s)
    (hF'_cont : ContinuousOn F'.uncurry (S ×ˢ Set.Icc 0 (2 * Real.pi))) :
    HasDerivWithinAt (fun s ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), F s x)
      (∫ x in (0 : ℝ)..(2 * Real.pi), F' t x) S t := by
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  set η := (ε / 2) / (2 * Real.pi); have hη_pos : 0 < η := div_pos (half_pos hε) Real.two_pi_pos
  have hcover : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∃ r > 0, ∀ s' ∈ S, dist s' t < r →
      ∀ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi), dist y x < r → ‖F' s' y - F' t y‖ ≤ η := fun x hx ↦ by
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousOn_iff.mp hF'_cont (t, x) ⟨ht, hx⟩
      (η / 2) (half_pos hη_pos)
    refine ⟨r, hr_pos, fun s' hs' hds y hy hdy ↦ ?_⟩; rw [← dist_eq_norm]
    exact le_of_lt ((dist_triangle_right _ _ _).trans_lt ((add_lt_add
      (hr (s', y) ⟨hs', hy⟩ (Prod.dist_eq.trans_lt (max_lt hds hdy)))
      (hr (t, y) ⟨ht, hy⟩ (Prod.dist_eq.trans_lt (max_lt (by simp [hr_pos]) hdy)))).trans_eq
      (add_halves η)))
  choose r hr_pos hr_bound using hcover
  obtain ⟨t_fin, ht_sub⟩ := isCompact_Icc.elim_finite_subcover
    (fun x : Set.Icc (0 : ℝ) (2 * Real.pi) ↦ Metric.ball (x : ℝ) (r x x.2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos y hy)⟩)
  obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ > 0, ∀ a ∈ t_fin, δ ≤ r a a.2 :=
    t_fin.induction_on ⟨1, zero_lt_one, by simp⟩ fun a _ _ ⟨δ, hδp, hδl⟩ ↦
      ⟨min (r a a.2) δ, lt_min (hr_pos a a.2) hδp, fun b hb ↦ (Finset.mem_insert.mp hb).elim
        (fun h ↦ h ▸ min_le_left _ _) fun h ↦ (min_le_right _ _).trans (hδl b h)⟩
  refine ⟨δ, hδ_pos, fun s hs hds ↦ ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (norm_nonneg _))]
  by_cases hst : s = t
  · subst hst; simp [hε]
  · have hnorm_pos := norm_sub_pos_iff.mpr hst
    have hpt_bd : ∀ x ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
        ‖F s x - F t x - (s - t) * F' t x‖ ≤ η * ‖s - t‖ := fun x hx ↦ by
      have hx_cc : x ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨hx.1.le, hx.2⟩
      have hmvt := (hS.inter (convex_ball t δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun τ ↦ F τ x - τ * F' t x) (f' := fun τ ↦ F' τ x - F' t x)
        (fun τ (hτ : τ ∈ S ∩ Metric.ball t δ) ↦ (((hF_deriv τ hτ.1 x hx_cc).sub
          ((hasDerivWithinAt_id τ S).mul_const (F' t x))).congr_deriv (by ring)).mono
          Set.inter_subset_left)
        (fun τ (hτ : τ ∈ S ∩ Metric.ball t δ) ↦ by
          obtain ⟨a, ha_mem, hx_ball⟩ := Set.mem_iUnion₂.mp (ht_sub hx_cc)
          exact hr_bound a a.2 τ hτ.1 (lt_of_lt_of_le hτ.2 (hδ_le a ha_mem)) x hx_cc hx_ball)
        ⟨ht, Metric.mem_ball_self hδ_pos⟩ ⟨hs, hds⟩
      rwa [show (F s x - s * F' t x) - (F t x - t * F' t x) =
        F s x - F t x - (s - t) * F' t x by ring] at hmvt
    have hint_Fs := (hF_cont s hs).intervalIntegrable_of_Icc (μ := MeasureTheory.volume)
      Real.two_pi_pos.le
    have hint_Ft := (hF_cont t ht).intervalIntegrable_of_Icc (μ := MeasureTheory.volume)
      Real.two_pi_pos.le
    have hint_F't : IntervalIntegrable (F' t) MeasureTheory.volume 0 (2 * Real.pi) :=
      (hF'_cont.comp (Continuous.continuousOn (Continuous.prodMk_right t))
        fun y hy ↦ ⟨ht, hy⟩).intervalIntegrable_of_Icc Real.two_pi_pos.le
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hint_Fs hint_Ft,
      ← intervalIntegral.integral_sub (hint_Fs.sub hint_Ft) (hint_F't.const_mul (s - t))]
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦
      hpt_bd x (Set.uIoc_of_le Real.two_pi_pos.le ▸ hx)
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at hint_le
    have hbd : ‖s - t‖⁻¹ * ‖∫ x in (0 : ℝ)..(2 * Real.pi), (F s x - F t x - (s - t) * F' t x)‖ ≤
        ε / 2 := (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hnorm_pos.le)).trans_eq <| by
      dsimp [η]; have := Real.two_pi_pos.ne'; have := hnorm_pos.ne'; field_simp
    linarith

/-- Mean-velocity ODE within a convex time domain $S \subseteq (0, \infty)$ for any $C^1$-in-space
solution of `IsParameterizedEulerSolutionOn`. -/
theorem hasDerivWithinAt_periodicMean2Pi_of_parameterizedEulerOn {wSrc : ℝ → ℝ} {α K : ℝ}
    (hK₀ : 0 ≤ K) (hK₁ : K < 1) {S : Set ℝ} (hS_conv : Convex ℝ S)
    (hS_pos : ∀ s ∈ S, 0 < s) (hw_cont : ContinuousOn wSrc S) {v L : ℝ → ℝ → ℝ}
    (hsol : IsParameterizedEulerSolutionOn wSrc α K S v L)
    (hv_diff : ∀ s ∈ S, ContDiff ℝ 1 (v s)) (hL_diff : ∀ s ∈ S, ContDiff ℝ 1 (L s))
    (hv_joint : ContinuousOn v.uncurry (S ×ˢ Set.Icc 0 (2 * Real.pi)))
    (hdv_joint : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (v p.1) p.2) (S ×ˢ Set.Icc 0 (2 * Real.pi)))
    (hdL_joint : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (L p.1) p.2) (S ×ˢ Set.Icc 0 (2 * Real.pi)))
    {t : ℝ} (ht : t ∈ S) :
    HasDerivWithinAt (fun s ↦ periodicMean2Pi (v s))
      (-(α * (1 - 3 * K) / t) * periodicMean2Pi (v t) +
        periodicMean2Pi (fun x ↦ (v t x ^ 2 * t ^ (-α) / (1 - K * v t x ^ 2)) *
          meanVelPolyWith (wSrc t * t ^ α) α K (deriv (L t) x) (v t x))) S t := by
  set U : Set (ℝ × ℝ) := S ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have h1mKv2_ne : ∀ p ∈ U, 1 - K * v p.1 p.2 ^ 2 ≠ 0 := fun p hp ↦ by
    have := abs_lt.mp (hsol.2.1 p.1 hp.1 p.2); nlinarith [sq_nonneg (v p.1 p.2)]
  have ht_ne : ∀ p ∈ U, p.1 ≠ 0 := fun p hp ↦ (hS_pos p.1 hp.1).ne'
  have hrpow_c : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (-α)) U :=
    ContinuousOn.rpow_const continuousOn_fst fun p hp ↦ Or.inl (ht_ne p hp)
  have hden_c : ContinuousOn (fun p : ℝ × ℝ ↦ 1 - K * v p.1 p.2 ^ 2) U :=
    continuousOn_const.sub (continuousOn_const.mul (hv_joint.pow 2))
  have hw_c : ContinuousOn (fun p : ℝ × ℝ ↦ wSrc p.1) U :=
    hw_cont.comp continuousOn_fst fun (p : ℝ × ℝ) hp ↦ hp.1
  have hF'_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      eulerVelRhsWith wSrc α K p.1 (v p.1 p.2) (deriv (v p.1) p.2) (deriv (L p.1) p.2)) U := by
    simp only [eulerVelRhsWith_apply]
    exact ContinuousOn.add (ContinuousOn.sub (ContinuousOn.sub
      (((continuousOn_const.div continuousOn_fst ht_ne).neg).mul hv_joint)
      (((hrpow_c.mul (continuousOn_const.div hden_c h1mKv2_ne)).mul hv_joint).mul hdv_joint))
      (((hrpow_c.mul continuousOn_const).mul
        (((continuousOn_const.sub (hv_joint.pow 2)).pow 2).div hden_c h1mKv2_ne)).mul hdL_joint))
      ((continuousOn_const.mul (hw_c.div hden_c h1mKv2_ne)).mul (hv_joint.pow 3))
  have hint_d := hasDerivWithinAt_integral_two_pi hS_conv ht
    (fun s hs ↦ (hv_diff s hs).continuous.continuousOn) (fun s hs x _ ↦ (hsol.2.2 s hs x).1)
    hF'_cont
  refine (hint_d.const_mul (2 * Real.pi)⁻¹).congr_deriv ?_; rw [← periodicMean2Pi_apply]
  exact periodicMean2Pi_eulerVelRhsWith wSrc (hS_pos t ht) hK₀ hK₁
    (hsol.1 t ht).1 (hsol.1 t ht).2 (hv_diff t ht) (hL_diff t ht) (hsol.2.1 t ht)

/-- Pointwise `HasDerivAt` form of the mean-velocity ODE for `IsPrintedEulerSolution` at $t > 1$. -/
theorem hasDerivAt_periodicMean2Pi_of_printedEuler {α K : ℝ} (hK₀ : 0 ≤ K) (hK₁ : K < 1)
    {v L : ℝ → ℝ → ℝ} (hsol : IsPrintedEulerSolution α K v L)
    (hv_diff : ∀ s ≥ 1, ContDiff ℝ 1 (v s)) (hL_diff : ∀ s ≥ 1, ContDiff ℝ 1 (L s))
    (hv_joint : ContinuousOn v.uncurry (Set.Ici 1 ×ˢ Set.Icc 0 (2 * Real.pi)))
    (hdv_joint : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (v p.1) p.2)
      (Set.Ici 1 ×ˢ Set.Icc 0 (2 * Real.pi)))
    (hdL_joint : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (L p.1) p.2)
      (Set.Ici 1 ×ˢ Set.Icc 0 (2 * Real.pi))) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s ↦ periodicMean2Pi (v s))
      (-(α * (1 - 3 * K) / t) * periodicMean2Pi (v t) +
        periodicMean2Pi (fun x ↦ (v t x ^ 2 * t ^ (-α) / (1 - K * v t x ^ 2)) *
          meanVelPoly α K (deriv (L t) x) (v t x))) t := by
  have hsub := Set.prod_mono (Set.Ioi_subset_Ici_self : Set.Ioi (1 : ℝ) ⊆ Set.Ici 1)
    (Set.Subset.rfl : Set.Icc (0 : ℝ) (2 * Real.pi) ⊆ Set.Icc 0 (2 * Real.pi))
  have hw_cont : ContinuousOn (fun s : ℝ ↦ s ^ (-α)) (Set.Ioi 1) :=
    ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (by linarith [hs.out])
  have hwithin := hasDerivWithinAt_periodicMean2Pi_of_parameterizedEulerOn hK₀ hK₁ (convex_Ioi 1)
    (fun s hs ↦ by linarith [hs.out]) hw_cont
    ⟨fun s hs ↦ hsol.1 s hs.le, fun s hs ↦ hsol.2.1 s hs.le, fun s hs x ↦
      ⟨(hsol.2.2 s hs.le x).1.mono Set.Ioi_subset_Ici_self,
        (hsol.2.2 s hs.le x).2.mono Set.Ioi_subset_Ici_self⟩⟩
    (fun s hs ↦ hv_diff s hs.le) (fun s hs ↦ hL_diff s hs.le)
    (hv_joint.mono hsub) (hdv_joint.mono hsub) (hdL_joint.mono hsub) ht
  have hratio : t ^ (-α) * t ^ α = 1 := by
    rw [← Real.rpow_add (by linarith : 0 < t), neg_add_cancel, Real.rpow_zero]
  simpa [hratio, meanVelPolyWith_one] using hwithin.hasDerivAt (Ioi_mem_nhds ht)

/-- Uniform cubic remainder bound $|\frac{v^2}{1 - Kv^2} h_w(\partial_x L, v)| \le
2 (|v|^3 + |v|^2 |\partial_x L|)$ for $0 \le \alpha \le 1$, $0 \le K \le 1/3$, $|w| \le 1$,
$|v| \le 1/2$. -/
theorem abs_mul_meanVelPolyWith_le {wRatio α K dL v : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hK₀ : 0 ≤ K) (hK₁ : K ≤ 1 / 3)
    (hw : |wRatio| ≤ 1) (hv : |v| ≤ 1 / 2) :
    |(v ^ 2 / (1 - K * v ^ 2)) * meanVelPolyWith wRatio α K dL v| ≤
      2 * (|v| ^ 3 + |v| ^ 2 * |dL|) := by
  have hv_sq : v ^ 2 ≤ 1 / 4 := by have := abs_le.mp hv; nlinarith
  have hden_ge : 3 / 4 ≤ 1 - K * v ^ 2 := by nlinarith
  have hden_pos : 0 < 1 - K * v ^ 2 := by linarith
  have h1pK_pos : 0 < 1 + K := by linarith
  have hpref : |v ^ 2 / (1 - K * v ^ 2)| ≤ (4 / 3) * |v| ^ 2 := by
    rw [abs_div, abs_of_nonneg (sq_nonneg v), abs_of_pos hden_pos, sq_abs, div_le_iff₀ hden_pos]
    nlinarith [sq_nonneg v]
  have hc1 : |-(K * (K - 2) / (1 + K))| ≤ 2 / 3 := by
    rw [abs_neg, abs_div, abs_mul, abs_of_nonneg hK₀, abs_of_pos h1pK_pos,
      abs_of_nonpos (by linarith : K - 2 ≤ 0), div_le_iff₀ h1pK_pos]; nlinarith
  have hc2 : |K / (1 + K) * v ^ 2| ≤ 1 / 12 := by
    rw [abs_mul, abs_div, abs_of_nonneg hK₀, abs_of_pos h1pK_pos,
      abs_of_nonneg (sq_nonneg v), mul_comm, ← mul_div_assoc, div_le_iff₀ h1pK_pos]
    nlinarith [sq_nonneg v]
  have hc3 : |α * (1 - K) * (1 - 3 * K) * wRatio| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hα₀, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    have h12 : (1 - K) * (1 - 3 * K) ≤ 1 := by nlinarith
    have hprod1 : α * ((1 - K) * (1 - 3 * K)) ≤ 1 := by nlinarith
    nlinarith [abs_nonneg wRatio]
  have hpoly_le : |meanVelPolyWith wRatio α K dL v| ≤ (3 / 4) * |dL| + |v| := by
    rw [meanVelPolyWith_apply, show -(K * (K - 2) / (1 + K)) * dL - K / (1 + K) * v ^ 2 * dL +
        α * (1 - K) * (1 - 3 * K) * wRatio * v =
        (-(K * (K - 2) / (1 + K)) - K / (1 + K) * v ^ 2) * dL +
          (α * (1 - K) * (1 - 3 * K) * wRatio) * v by ring]
    have hc_le : |-(K * (K - 2) / (1 + K)) - K / (1 + K) * v ^ 2| ≤ 3 / 4 := by
      linarith [abs_sub (-(K * (K - 2) / (1 + K))) (K / (1 + K) * v ^ 2)]
    linarith [(abs_add_le _ _).trans (add_le_add
      ((abs_mul _ dL).trans_le (mul_le_mul_of_nonneg_right hc_le (abs_nonneg dL)))
      ((abs_mul _ v).trans_le (mul_le_mul_of_nonneg_right hc3 (abs_nonneg v))))]
  rw [abs_mul]
  exact (mul_le_mul hpref hpoly_le (abs_nonneg _) (by positivity)).trans (by
    linarith [show 0 ≤ |v| ^ 3 by positivity, show 0 ≤ |v| ^ 2 * |dL| by positivity])

/-- Genuine-carrier counterexample and cubic-order verification for `meanVelPoly`: for $0 < \alpha
< 1$ and $0 < K < 1/3$, `meanVelPoly α K` is not homogeneous of any degree $d \in \mathbb{N}$,
while vanishing at $(0, 0)$ with cubic remainder bound for $|v| \le 1/2$. -/
theorem not_homogeneous_meanVelPoly {α K : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) :
    (¬ ∃ d : ℕ, ∀ lam dL v : ℝ,
        meanVelPoly α K (lam * dL) (lam * v) = lam ^ d * meanVelPoly α K dL v) ∧
      meanVelPoly α K 0 0 = 0 ∧
      (∀ dL v : ℝ, |v| ≤ 1 / 2 → |(v ^ 2 / (1 - K * v ^ 2)) * meanVelPoly α K dL v| ≤
        2 * (|v| ^ 3 + |v| ^ 2 * |dL|)) := by
  refine ⟨fun ⟨d, hd⟩ ↦ ?_, by simp [meanVelPoly_apply], fun dL v hv ↦ by
    rw [← meanVelPolyWith_one]
    exact abs_mul_meanVelPolyWith_le hα₀.le hα₁.le hK₀.le hK₁.le (by norm_num) hv⟩
  have hA_pos : 0 < α * (1 - K) * (1 - 3 * K) :=
    mul_pos (mul_pos hα₀ (by linarith)) (by linarith)
  have h201 := hd 2 0 1
  simp only [meanVelPoly_apply, mul_zero, mul_one, sub_zero, zero_add] at h201
  have h2d : (2 : ℝ) ^ d = 2 := mul_right_cancel₀ hA_pos.ne' (by linarith)
  have h211 := hd 2 1 1; rw [h2d] at h211; simp only [meanVelPoly_apply, mul_one, one_pow] at h211
  have : 0 < 6 * (K / (1 + K)) := by positivity
  linarith

end Papers.arxiv_2405_03431
