module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Culp, Wilten Nicola, "Input Driven
   Synchronization of Chaotic Neural Networks with Analyticaly Determined Conditional Lyapunov
   Exponents", arXiv:2406.06491 (v1), https://arxiv.org/abs/2406.06491v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2406_06491.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2406_06491.MasterStability
import Papers.arxiv_2406_06491.NonRowBalanced
import Papers.arxiv_2406_06491.SynchronousSolution
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Numerical Benchmark Signals and the Exactly Solvable Hyperbolic-Tangent Case

This module formalizes Subsections 2.3 and 2.4 of `arXiv:2406.06491v1` (Jordan Culp and Wilten
Nicola, *Input Driven Synchronization of Chaotic Neural Networks with Analyticaly Determined
Conditional Lyapunov Exponents*), together with an explicit $N = 3$ non-symmetric row-balanced
complex-eigenvalue network witness:

- **Numerical benchmark signals (Subsection 2.3)**: Exact forcing recovery `syncSol c x₀ = x_s`
  for the sum-of-oscillators trajectory $x_s(t) = \cos(2\pi\nu_1 t) + \sin(2\pi\nu_2 t)$ and the
  time-rescaled Lorenz trajectory $x_s(t) = A X(t)$, together with rational reciprocal bounds for
  the reported thresholds $0.5870^{-1} \approx 1.7036$ and $0.6702^{-1} \approx 1.4921$.
- **Exact MSF reduction for $\phi = \tanh$ (Subsection 2.4)**: Identities for
  $\phi'(x) = 1 - \tanh^2(x)$ in both the real scalar MSF equation and the $2 \times 2$ complex
  MSF block matrix.
- **Exactly solvable trajectory $x_s(t) = \mathrm{artanh}(A\cos(2\pi f t))$**: For $|A| < 1$, the
  closed-form synchronizing input $c(t) = \dot{x}_s(t) + x_s(t)$ reproduces `exactSolvableTraj`,
  yields $\phi'(x_s(t)) = 1 - A^2\cos^2(2\pi f t)$, and for $f \neq 0$ produces the exact
  integrated exponent $-t + \mu t - \mu(\frac{A^2}{2}t + \frac{A^2}{8\pi f}\sin(4\pi f t))$, the
  frequency-independent time average $q = 1 - A^2/2$ (both asymptotically and via the single-period
  integral when $f > 0$), the frequency-independent stability threshold $\mu < (1 - A^2/2)^{-1}$,
  nonlinear local exponential stability, and the $A = 0.6$ threshold $50/41 \approx 1.2195$.
- **Intended-domain $N = 3$ witness**: A non-symmetric row-balanced $3 \times 3$ circulant coupling
  matrix with complex-conjugate eigenvalues whose real parts cross $50/41$ between $g = 4/5$
  (giving $\mu = 6/5 < 50/41$, locally exponentially stable despite instability at $c = 0$) and
  $g = 5/6$ (giving $\mu = 5/4 > 50/41$, amplitude diverging to $+\infty$).

## Main declarations

* `Papers.arxiv_2406_06491.oscSumTraj`, `Papers.arxiv_2406_06491.oscSumInput`,
  `Papers.arxiv_2406_06491.IsLorenzSolution`, `Papers.arxiv_2406_06491.lorenzForcingInput`:
  Subsection 2.3 benchmark signals and exact synchronizing forcing profiles.
* `Papers.arxiv_2406_06491.exactSolvableTraj`, `Papers.arxiv_2406_06491.exactSolvableInput`:
  Subsection 2.4 trajectory $x_s(t) = \mathrm{artanh}(A\cos(2\pi f t))$ and forcing $c(t)$.
* `Papers.arxiv_2406_06491.syncSol_exactSolvableInput_eq`,
  `Papers.arxiv_2406_06491.integral_deriv_tanh_exactSolvableTraj`,
  `Papers.arxiv_2406_06491.log_msfAmplitude_exactSolvable`: exact trajectory, integral, and
  MSF amplitude exponent.
* `Papers.arxiv_2406_06491.hasTimeAvgDeriv_exactSolvable`,
  `Papers.arxiv_2406_06491.condLyapunovExp_exactSolvable_neg_iff`,
  `Papers.arxiv_2406_06491.exists_localExpStability_exactSolvable`: frequency-independent
  spectrum, threshold, and nonlinear local exponential stability.
* `Papers.arxiv_2406_06491.circulantThree`,
  `Papers.arxiv_2406_06491.circulantThree_exactSolvable_witness`: joint intended-domain
  non-vacuity and transition witness at $N = 3$ and $A = 3/5$.

## Source correspondence

* `manuscript.tex` (`arXiv:2406.06491v1`):
  - Subsection 2.3 benchmark signals and thresholds (lines 212–224): `oscSumTraj`,
    `syncSol_oscSumInput_eq`, `IsLorenzSolution`, `syncSol_lorenzForcingInput_eq`,
    `numerical_threshold_bounds`.
  - Subsection 2.4 MSF blocks for $\phi = \tanh$ (lines 229–233): `deriv_tanh_eq_one_sub_sq`,
    `variationalMatrix_tanh_eq`, `msfBlockMatrix_tanh_apply`.
  - Subsection 2.4 synchronous pair `(x_s, c)` and substituted blocks (lines 235–247):
    `exactSolvableTraj`, `exactSolvableInput`, `syncSol_exactSolvableInput_eq`,
    `deriv_tanh_exactSolvableTraj`, `msfBlockMatrix_exactSolvable_apply` (making explicit the
    natural amplitude/frequency conditions $|A| < 1$ and $f \neq 0$, vs. $A < 1$ on line 236 and
    the Figure 3 caption typo on line 299).
  - Subsection 2.4 exact exponent integral and frequency-independent stability (lines 248–260):
    `integral_deriv_tanh_exactSolvableTraj`, `log_msfAmplitude_exactSolvable`,
    `hasTimeAvgDeriv_exactSolvable`, `condLyapunovExp_exactSolvable_neg_iff`,
    `exists_localExpStability_exactSolvable`, `exactSolvable_threshold_pointSix`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_06491

open Filter MeasureTheory
open scoped Matrix Topology

/-! ### Subsection 2.3: Sum-of-oscillators and Lorenz benchmark signals -/

/-- Sum-of-oscillators synchronous trajectory $x_s(t) = \cos(2\pi\nu_1 t) + \sin(2\pi\nu_2 t)$. -/
def oscSumTraj (ν₁ ν₂ t : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * ν₁ * t) + Real.sin (2 * Real.pi * ν₂ * t)

theorem oscSumTraj_def (ν₁ ν₂ t : ℝ) :
    oscSumTraj ν₁ ν₂ t = Real.cos (2 * Real.pi * ν₁ * t) + Real.sin (2 * Real.pi * ν₂ * t) := by
  rfl

@[simp]
theorem oscSumTraj_at_zero (ν₁ ν₂ : ℝ) : oscSumTraj ν₁ ν₂ 0 = 1 := by
  simp [oscSumTraj]

/-- Common forcing $c(t) = \dot{x}_s(t) + x_s(t)$ eliciting `oscSumTraj ν₁ ν₂`. -/
def oscSumInput (ν₁ ν₂ t : ℝ) : ℝ :=
  -2 * Real.pi * ν₁ * Real.sin (2 * Real.pi * ν₁ * t) +
    2 * Real.pi * ν₂ * Real.cos (2 * Real.pi * ν₂ * t) + oscSumTraj ν₁ ν₂ t

theorem oscSumInput_def (ν₁ ν₂ t : ℝ) :
    oscSumInput ν₁ ν₂ t = -2 * Real.pi * ν₁ * Real.sin (2 * Real.pi * ν₁ * t) +
      2 * Real.pi * ν₂ * Real.cos (2 * Real.pi * ν₂ * t) + oscSumTraj ν₁ ν₂ t := by
  rfl

theorem hasDerivAt_oscSumTraj (ν₁ ν₂ t : ℝ) :
    HasDerivAt (oscSumTraj ν₁ ν₂) (-oscSumTraj ν₁ ν₂ t + oscSumInput ν₁ ν₂ t) t := by
  have h1 : HasDerivAt (fun s ↦ 2 * Real.pi * ν₁ * s) (2 * Real.pi * ν₁) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * ν₁)
  have h2 : HasDerivAt (fun s ↦ 2 * Real.pi * ν₂ * s) (2 * Real.pi * ν₂) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * ν₂)
  refine (h1.cos.add h2.sin).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv
    ?_
  simp only [oscSumInput, oscSumTraj]
  ring

/-- Driving a common-input synchronous trajectory with `oscSumInput ν₁ ν₂` from $x_0 = 1$
reproduces `oscSumTraj ν₁ ν₂` everywhere on $\mathbb{R}$. -/
theorem syncSol_oscSumInput_eq (ν₁ ν₂ t : ℝ) :
    syncSol (oscSumInput ν₁ ν₂) 1 t = oscSumTraj ν₁ ν₂ t := by
  have hcont : Continuous (oscSumInput ν₁ ν₂) := by
    refine (((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
      |>.add (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))))).add
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).add
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  exact (eq_syncSol_of_hasDerivAt hcont (oscSumTraj_at_zero ν₁ ν₂)
    (hasDerivAt_oscSumTraj ν₁ ν₂) t).symm

/-- Predicate asserting that $(X, Y, Z)$ solves the time-rescaled Lorenz system
$\dot{X} = \tau\sigma(Y - X)$, $\dot{Y} = \tau(X(\rho - Z) - Y)$, $\dot{Z} = \tau(XY - \beta Z)$
everywhere on $\mathbb{R}$. -/
def IsLorenzSolution (τ σ ρ β : ℝ) (X Y Z : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt X (τ * σ * (Y t - X t)) t ∧
    HasDerivAt Y (τ * (X t * (ρ - Z t) - Y t)) t ∧
    HasDerivAt Z (τ * (X t * Y t - β * Z t)) t

theorem isLorenzSolution_def (τ σ ρ β : ℝ) (X Y Z : ℝ → ℝ) :
    IsLorenzSolution τ σ ρ β X Y Z = ∀ t : ℝ,
      HasDerivAt X (τ * σ * (Y t - X t)) t ∧
      HasDerivAt Y (τ * (X t * (ρ - Z t) - Y t)) t ∧
      HasDerivAt Z (τ * (X t * Y t - β * Z t)) t := by
  rfl

/-- Common forcing $c(t) = A\tau\sigma(Y(t) - X(t)) + A X(t)$ eliciting the rescaled Lorenz
signal $x_s(t) = A X(t)$. -/
def lorenzForcingInput (A τ σ : ℝ) (X Y : ℝ → ℝ) (t : ℝ) : ℝ :=
  A * (τ * σ * (Y t - X t)) + A * X t

theorem lorenzForcingInput_def (A τ σ : ℝ) (X Y : ℝ → ℝ) (t : ℝ) :
    lorenzForcingInput A τ σ X Y t = A * (τ * σ * (Y t - X t)) + A * X t := by
  rfl

/-- Any time-rescaled Lorenz trajectory $(X, Y, Z)$ driven by `lorenzForcingInput A τ σ X Y`
yields the synchronous trajectory `syncSol ... (A * X 0) t = A * X t` and solves any row-balanced
common-input RNN. -/
theorem syncSol_lorenzForcingInput_eq {A τ σ ρ β : ℝ} {X Y Z : ℝ → ℝ}
    (hlz : IsLorenzSolution τ σ ρ β X Y Z) (t : ℝ) :
    syncSol (lorenzForcingInput A τ σ X Y) (A * X 0) t = A * X t := by
  have hX_cont : Continuous X :=
    (show Differentiable ℝ X from fun s ↦ (hlz s).1.differentiableAt).continuous
  have hY_cont : Continuous Y :=
    (show Differentiable ℝ Y from fun s ↦ (hlz s).2.1.differentiableAt).continuous
  have hcont : Continuous (lorenzForcingInput A τ σ X Y) :=
    (continuous_const.mul (continuous_const.mul (hY_cont.sub hX_cont))).add
      (continuous_const.mul hX_cont)
  have hode : ∀ s : ℝ, HasDerivAt (fun u ↦ A * X u)
      (-(A * X s) + lorenzForcingInput A τ σ X Y s) s := by
    intro s
    refine ((hlz s).1.const_mul A).congr_deriv ?_
    simp only [lorenzForcingInput]; ring
  exact (eq_syncSol_of_hasDerivAt hcont rfl hode t).symm

/-- Numerical reciprocal verification for the two empirical $q$-thresholds reported in
Subsection 2.3: $(0.5870)^{-1} \approx 1.7036$ and $(0.6702)^{-1} \approx 1.4921$ to within
$10^{-4}$. -/
theorem numerical_threshold_bounds :
    |((5870 : ℝ) / 10000)⁻¹ - 17036 / 10000| < 1 / 10000 ∧
      |((6702 : ℝ) / 10000)⁻¹ - 14921 / 10000| < 1 / 10000 := by
  norm_num

/-! ### Subsection 2.4: Hyperbolic tangent MSF reduction and exact trajectory -/

/-- Derivative formula $\tanh'(x) = 1 - \tanh(x)^2$. -/
theorem deriv_tanh_eq_one_sub_sq (x : ℝ) : deriv Real.tanh x = 1 - (Real.tanh x) ^ 2 := by
  rw [Real.deriv_tanh, Real.one_sub_tanh_sq]

/-- Variational matrix specialized to $\phi = \tanh$:
$-I_N + (1 - \tanh(x_s(t))^2)\omega$. -/
theorem variationalMatrix_tanh_eq {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (x_s : ℝ → ℝ) (t : ℝ) :
    variationalMatrix ω Real.tanh x_s t = -1 + (1 - (Real.tanh (x_s t)) ^ 2) • ω := by
  rw [variationalMatrix_def, deriv_tanh_eq_one_sub_sq]

/-- Scalar MSF coefficient specialized to $\phi = \tanh$. -/
theorem scalarMsfCoeff_tanh (lam : ℂ) (x_s : ℝ → ℝ) (t : ℝ) :
    -1 + lam * Complex.ofReal (deriv Real.tanh (x_s t)) =
      -1 + lam - lam * Complex.ofReal ((Real.tanh (x_s t)) ^ 2) := by
  rw [deriv_tanh_eq_one_sub_sq]
  push_cast
  ring

/-- Entries of the $2 \times 2$ real MSF block matrix specialized to $\phi = \tanh$. -/
theorem msfBlockMatrix_tanh_apply (μ κ : ℝ) (x_s : ℝ → ℝ) (t : ℝ) :
    msfBlockMatrix μ κ Real.tanh x_s t 0 0 = -1 + μ - μ * (Real.tanh (x_s t)) ^ 2 ∧
      msfBlockMatrix μ κ Real.tanh x_s t 0 1 = -κ + κ * (Real.tanh (x_s t)) ^ 2 ∧
      msfBlockMatrix μ κ Real.tanh x_s t 1 0 = κ - κ * (Real.tanh (x_s t)) ^ 2 ∧
      msfBlockMatrix μ κ Real.tanh x_s t 1 1 = -1 + μ - μ * (Real.tanh (x_s t)) ^ 2 := by
  simp only [msfBlockMatrix_zero_zero, msfBlockMatrix_zero_one, msfBlockMatrix_one_zero,
    msfBlockMatrix_one_one, deriv_tanh_eq_one_sub_sq]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Exactly solvable synchronous trajectory $x_s(t) = \mathrm{artanh}(A\cos(2\pi f t))$. -/
def exactSolvableTraj (A f t : ℝ) : ℝ :=
  Real.artanh (A * Real.cos (2 * Real.pi * f * t))

theorem exactSolvableTraj_def (A f t : ℝ) :
    exactSolvableTraj A f t = Real.artanh (A * Real.cos (2 * Real.pi * f * t)) := by
  rfl

@[simp]
theorem exactSolvableTraj_at_zero (A f : ℝ) : exactSolvableTraj A f 0 = Real.artanh A := by
  simp [exactSolvableTraj]

/-- Closed-form common input
$c(t) = -\frac{2A\pi f\sin(2\pi f t)}{1 - A^2\cos^2(2\pi f t)} + \mathrm{artanh}(A\cos(2\pi f t))$
eliciting `exactSolvableTraj A f`. -/
def exactSolvableInput (A f t : ℝ) : ℝ :=
  -(2 * A * Real.pi * f * Real.sin (2 * Real.pi * f * t)) /
      (1 - A ^ 2 * (Real.cos (2 * Real.pi * f * t)) ^ 2) +
    Real.artanh (A * Real.cos (2 * Real.pi * f * t))

theorem exactSolvableInput_def (A f t : ℝ) :
    exactSolvableInput A f t =
      -(2 * A * Real.pi * f * Real.sin (2 * Real.pi * f * t)) /
          (1 - A ^ 2 * (Real.cos (2 * Real.pi * f * t)) ^ 2) +
        Real.artanh (A * Real.cos (2 * Real.pi * f * t)) := by
  rfl

private lemma mul_cos_mem_Ioo {A : ℝ} (hA : |A| < 1) (f t : ℝ) :
    A * Real.cos (2 * Real.pi * f * t) ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [Set.mem_Ioo, ← abs_lt, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg A) (Real.abs_cos_le_one _)).trans_lt hA

private lemma one_sub_sq_mul_cos_sq_pos {A : ℝ} (hA : |A| < 1) (f t : ℝ) :
    0 < 1 - A ^ 2 * (Real.cos (2 * Real.pi * f * t)) ^ 2 := by
  have habs : |A * Real.cos (2 * Real.pi * f * t)| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg A) (Real.abs_cos_le_one _)).trans_lt hA
  have hmem := abs_lt.mp habs
  have hsq : (A * Real.cos (2 * Real.pi * f * t)) ^ 2 < 1 := by nlinarith
  linarith [show (A * Real.cos (2 * Real.pi * f * t)) ^ 2 =
    A ^ 2 * (Real.cos (2 * Real.pi * f * t)) ^ 2 by ring]

/-- Whenever $|A| < 1$, $\tanh(\mathrm{exactSolvableTraj}\,A\,f\,t) = A\cos(2\pi f t)$. -/
theorem tanh_exactSolvableTraj {A : ℝ} (hA : |A| < 1) (f t : ℝ) :
    Real.tanh (exactSolvableTraj A f t) = A * Real.cos (2 * Real.pi * f * t) :=
  Real.tanh_artanh (mul_cos_mem_Ioo hA f t)

/-- Whenever $|A| < 1$, the transfer slope along `exactSolvableTraj A f` simplifies to
$\tanh'(x_s(t)) = 1 - A^2\cos^2(2\pi f t)$. -/
theorem deriv_tanh_exactSolvableTraj {A : ℝ} (hA : |A| < 1) (f t : ℝ) :
    deriv Real.tanh (exactSolvableTraj A f t) =
      1 - A ^ 2 * (Real.cos (2 * Real.pi * f * t)) ^ 2 := by
  rw [deriv_tanh_eq_one_sub_sq, tanh_exactSolvableTraj hA]
  ring

/-- For $|A| < 1$ and any $f \neq 0$, `exactSolvableTraj A f` is $f^{-1}$-periodic. -/
theorem periodic_exactSolvableTraj (A : ℝ) {f : ℝ} (hf : f ≠ 0) :
    Function.Periodic (exactSolvableTraj A f) f⁻¹ := by
  intro t
  simp only [exactSolvableTraj_def]
  rw [show 2 * Real.pi * f * (t + f⁻¹) = 2 * Real.pi * f * t + 2 * Real.pi by field_simp [hf],
    Real.cos_add_two_pi]

theorem continuous_exactSolvableTraj {A : ℝ} (hA : |A| < 1) (f : ℝ) :
    Continuous (exactSolvableTraj A f) :=
  Real.continuousOn_artanh.comp_continuous
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    (mul_cos_mem_Ioo hA f)

theorem continuous_exactSolvableInput {A : ℝ} (hA : |A| < 1) (f : ℝ) :
    Continuous (exactSolvableInput A f) := by
  have hcos : Continuous fun t : ℝ ↦ Real.cos (2 * Real.pi * f * t) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsin : Continuous fun t : ℝ ↦ Real.sin (2 * Real.pi * f * t) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hnum : Continuous fun t : ℝ ↦ -(2 * A * Real.pi * f * Real.sin (2 * Real.pi * f * t)) :=
    (continuous_const.mul hsin).neg
  have hden : Continuous fun t : ℝ ↦ 1 - A ^ 2 * (Real.cos (2 * Real.pi * f * t)) ^ 2 :=
    continuous_const.sub (continuous_const.mul (hcos.pow 2))
  exact (hnum.div hden fun t ↦ (one_sub_sq_mul_cos_sq_pos hA f t).ne').add
    (continuous_exactSolvableTraj hA f)

/-- For $|A| < 1$, `exactSolvableTraj A f` satisfies
$\dot{x}_s = -x_s + \mathrm{exactSolvableInput}$ everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_exactSolvableTraj {A : ℝ} (hA : |A| < 1) (f t : ℝ) :
    HasDerivAt (exactSolvableTraj A f)
      (-exactSolvableTraj A f t + exactSolvableInput A f t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * f * s) (2 * Real.pi * f) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * f)
  have harg : HasDerivAt (fun s : ℝ ↦ A * Real.cos (2 * Real.pi * f * s))
      (A * (-Real.sin (2 * Real.pi * f * t) * (2 * Real.pi * f))) t :=
    hlin.cos.const_mul A
  have hartanh := HasDerivAt.artanh harg (mul_cos_mem_Ioo hA f t)
  refine hartanh.congr_deriv ?_
  have hden : 1 - (A * Real.cos (2 * Real.pi * f * t)) ^ 2 ≠ 0 := by
    have hp := one_sub_sq_mul_cos_sq_pos hA f t
    linarith [show (A * Real.cos (2 * Real.pi * f * t)) ^ 2 =
      A ^ 2 * (Real.cos (2 * Real.pi * f * t)) ^ 2 by ring]
  simp only [exactSolvableTraj, exactSolvableInput]
  field_simp [hden]
  ring

/-- For $|A| < 1$, the variation-of-constants integral `syncSol (exactSolvableInput A f) (artanh A)`
recovers `exactSolvableTraj A f` identically on $\mathbb{R}$. -/
theorem syncSol_exactSolvableInput_eq {A : ℝ} (hA : |A| < 1) (f t : ℝ) :
    syncSol (exactSolvableInput A f) (Real.artanh A) t = exactSolvableTraj A f t :=
  (eq_syncSol_of_hasDerivAt (continuous_exactSolvableInput hA f)
    (exactSolvableTraj_at_zero A f) (hasDerivAt_exactSolvableTraj hA f) t).symm

/-- For any row-balanced network and $|A| < 1$, $t \mapsto \mathrm{syncVec}\,N\,
(\mathrm{exactSolvableTraj}\,A\,f\,t)$ solves the full nonlinear common-input RNN driven by
`exactSolvableInput A f`. -/
theorem hasDerivAt_rnnCommonField_exactSolvable {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    (hω : IsRowBalanced ω) {A : ℝ} (hA : |A| < 1) (f t : ℝ) :
    HasDerivAt (fun s ↦ syncVec N (exactSolvableTraj A f s))
      (rnnCommonField ω Real.tanh (exactSolvableInput A f) t
        (syncVec N (exactSolvableTraj A f t))) t := by
  rw [hω.rnnCommonField_syncVec, hasDerivAt_pi]
  exact fun _ ↦ by simpa only [syncVec_apply] using hasDerivAt_exactSolvableTraj hA f t

/-- Scalar and $2 \times 2$ complex MSF block coefficients evaluated along
`exactSolvableTraj A f` when $|A| < 1$. -/
theorem msfBlockMatrix_exactSolvable_apply {A : ℝ} (hA : |A| < 1) (f μ κ t : ℝ) :
    (-1 + μ * deriv Real.tanh (exactSolvableTraj A f t) =
        -1 + μ - μ * A ^ 2 * (Real.cos (2 * Real.pi * f * t)) ^ 2) ∧
      msfBlockMatrix μ κ Real.tanh (exactSolvableTraj A f) t 0 0 =
        -1 + μ - μ * A ^ 2 * (Real.cos (2 * Real.pi * f * t)) ^ 2 ∧
      msfBlockMatrix μ κ Real.tanh (exactSolvableTraj A f) t 0 1 =
        -κ + κ * A ^ 2 * (Real.cos (2 * Real.pi * f * t)) ^ 2 ∧
      msfBlockMatrix μ κ Real.tanh (exactSolvableTraj A f) t 1 0 =
        κ - κ * A ^ 2 * (Real.cos (2 * Real.pi * f * t)) ^ 2 ∧
      msfBlockMatrix μ κ Real.tanh (exactSolvableTraj A f) t 1 1 =
        -1 + μ - μ * A ^ 2 * (Real.cos (2 * Real.pi * f * t)) ^ 2 := by
  obtain ⟨h00, h01, h10, h11⟩ := msfBlockMatrix_tanh_apply μ κ (exactSolvableTraj A f) t
  rw [tanh_exactSolvableTraj hA] at h00 h01 h10 h11
  rw [deriv_tanh_exactSolvableTraj hA]
  refine ⟨by ring, ?_, ?_, ?_, ?_⟩
  · rw [h00]; ring
  · rw [h01]; ring
  · rw [h10]; ring
  · rw [h11]; ring

/-! ### Exact exponential integral, frequency-independent spectrum, and nonlinear stability -/

/-- Exact oscillatory integral $\int_0^t A^2\cos^2(2\pi f s)\,ds =
\frac{A^2}{2}t + \frac{A^2}{8\pi f}\sin(4\pi f t)$ for $f \neq 0$. -/
theorem integral_sq_mul_cos_sq (A : ℝ) {f : ℝ} (hf : f ≠ 0) (t : ℝ) :
    (∫ s in 0..t, A ^ 2 * (Real.cos (2 * Real.pi * f * s)) ^ 2) =
      A ^ 2 / 2 * t + A ^ 2 / (8 * Real.pi * f) * Real.sin (4 * Real.pi * f * t) := by
  let F : ℝ → ℝ := fun u ↦
    A ^ 2 / 2 * u + A ^ 2 / (8 * Real.pi * f) * Real.sin (4 * Real.pi * f * u)
  have hF0 : F 0 = 0 := by simp [F]
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (A ^ 2 * (Real.cos (2 * Real.pi * f * u)) ^ 2) u := by
    intro u
    have h1 : HasDerivAt (fun s : ℝ ↦ A ^ 2 / 2 * s) (A ^ 2 / 2) u := by
      simpa using (hasDerivAt_id u).const_mul (A ^ 2 / 2)
    have hlin : HasDerivAt (fun s : ℝ ↦ 4 * Real.pi * f * s) (4 * Real.pi * f) u := by
      simpa using (hasDerivAt_id u).const_mul (4 * Real.pi * f)
    have h2 : HasDerivAt (fun s : ℝ ↦ A ^ 2 / (8 * Real.pi * f) * Real.sin (4 * Real.pi * f * s))
        (A ^ 2 / (8 * Real.pi * f) * (Real.cos (4 * Real.pi * f * u) * (4 * Real.pi * f))) u :=
      hlin.sin.const_mul _
    refine (h1.add h2).congr_deriv ?_
    have hpi : 8 * Real.pi * f ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hf
    have hdouble : Real.cos (4 * Real.pi * f * u) =
        2 * (Real.cos (2 * Real.pi * f * u)) ^ 2 - 1 := by
      rw [show 4 * Real.pi * f * u = 2 * (2 * Real.pi * f * u) by ring, Real.cos_two_mul]
    rw [hdouble]
    field_simp [hpi]
    ring
  have hcont : Continuous fun s : ℝ ↦ A ^ 2 * (Real.cos (2 * Real.pi * f * s)) ^ 2 :=
    continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hF_deriv u)
    (hcont.intervalIntegrable 0 t), hF0, sub_zero]

/-- Exact finite-horizon slope integral for `exactSolvableTraj A f` ($|A| < 1$, $f \neq 0$). -/
theorem integral_deriv_tanh_exactSolvableTraj {A : ℝ} (hA : |A| < 1) {f : ℝ} (hf : f ≠ 0) (t : ℝ) :
    (∫ s in 0..t, deriv Real.tanh (exactSolvableTraj A f s)) =
      t - (A ^ 2 / 2 * t + A ^ 2 / (8 * Real.pi * f) * Real.sin (4 * Real.pi * f * t)) := by
  have hcongr : (∫ s in 0..t, deriv Real.tanh (exactSolvableTraj A f s)) =
      ∫ s in 0..t, (1 - A ^ 2 * (Real.cos (2 * Real.pi * f * s)) ^ 2) :=
    intervalIntegral.integral_congr fun s _ ↦ deriv_tanh_exactSolvableTraj hA f s
  have hint_cos : IntervalIntegrable (fun s : ℝ ↦ A ^ 2 * (Real.cos (2 * Real.pi * f * s)) ^ 2)
      volume 0 t :=
    (continuous_const.mul
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2)).intervalIntegrable
      0 t
  rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const hint_cos,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    integral_sq_mul_cos_sq A hf t]

/-- Exact log-amplitude exponent of the MSF perturbation mode for `exactSolvableTraj A f`:
$\log A_\mu(t) = -t + \mu t - \mu\bigl(\frac{A^2}{2}t + \frac{A^2}{8\pi f}\sin(4\pi f t)\bigr)$. -/
theorem log_msfAmplitude_exactSolvable {A : ℝ} (hA : |A| < 1) {f : ℝ} (hf : f ≠ 0) (μ t : ℝ) :
    Real.log (msfAmplitude μ Real.tanh (exactSolvableTraj A f) t) =
      -t + μ * t - μ * (A ^ 2 / 2 * t + A ^ 2 / (8 * Real.pi * f) * Real.sin (4 * Real.pi * f * t))
      := by
  rw [log_msfAmplitude, integral_deriv_tanh_exactSolvableTraj hA hf t]
  ring

/-- Single-period slope average identity: for $|A| < 1$ and $f > 0$,
$f \int_0^{f^{-1}} \tanh'(x_s(s))\,ds = 1 - A^2/2$. -/
theorem periodic_avg_exactSolvable {A : ℝ} (hA : |A| < 1) {f : ℝ} (hf : 0 < f) :
    f * (∫ s in 0..f⁻¹, deriv Real.tanh (exactSolvableTraj A f s)) = 1 - A ^ 2 / 2 := by
  rw [integral_deriv_tanh_exactSolvableTraj hA hf.ne' f⁻¹]
  have hsin : Real.sin (4 * Real.pi * f * f⁻¹) = 0 := by
    rw [show 4 * Real.pi * f * f⁻¹ = 2 * (2 * Real.pi) by field_simp [hf.ne']; ring,
      show (2 : ℝ) * (2 * Real.pi) = 0 + ((2 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  rw [hsin, mul_zero, add_zero]
  field_simp [hf.ne']

/-- **Frequency-independent asymptotic time average**: for $|A| < 1$ and every $f \neq 0$,
`HasTimeAvgDeriv Real.tanh (exactSolvableTraj A f) (1 - A ^ 2 / 2)`. -/
theorem hasTimeAvgDeriv_exactSolvable {A : ℝ} (hA : |A| < 1) {f : ℝ} (hf : f ≠ 0) :
    HasTimeAvgDeriv Real.tanh (exactSolvableTraj A f) (1 - A ^ 2 / 2) := by
  rw [hasTimeAvgDeriv_iff]
  let c : ℝ := A ^ 2 / (8 * Real.pi * f)
  have hbound : ∀ t : ℝ, 0 < t →
      |timeAvgDeriv Real.tanh (exactSolvableTraj A f) t - (1 - A ^ 2 / 2)| ≤ |c| * t⁻¹ := by
    intro t ht
    rw [timeAvgDeriv_def, integral_deriv_tanh_exactSolvableTraj hA hf t]
    have hdiff : t⁻¹ * (t - (A ^ 2 / 2 * t + c * Real.sin (4 * Real.pi * f * t))) -
        (1 - A ^ 2 / 2) = -((c * Real.sin (4 * Real.pi * f * t)) * t⁻¹) := by
      field_simp [ht.ne']; ring
    rw [hdiff, abs_neg, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr ht)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg c) (Real.abs_sin_le_one _)) (inv_pos.mpr ht).le
  have hzero : Tendsto (fun t : ℝ ↦ |c| * t⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := |c|)).mul
      (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hzero.neg.add_const (1 - A ^ 2 / 2))
    (by simpa using hzero.add_const (1 - A ^ 2 / 2))
    (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦ by linarith [(abs_le.mp (hbound t ht)).1])
    (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦ by linarith [(abs_le.mp (hbound t ht)).2])

/-- Whenever $|A| < 1$, the asymptotic average $q = 1 - A^2 / 2$ is strictly positive. -/
theorem one_sub_sq_div_two_pos {A : ℝ} (hA : |A| < 1) : 0 < 1 - A ^ 2 / 2 := by
  have hsq : A ^ 2 < 1 := by
    have hb := abs_lt.mp hA
    nlinarith
  linarith

/-- Explicit formula for the conditional Lyapunov exponent $l_i = -1 + \mu - \mu A^2 / 2$ in the
exactly solvable case. -/
theorem condLyapunovExp_exactSolvable (A μ : ℝ) :
    condLyapunovExp μ (1 - A ^ 2 / 2) = -1 + μ - μ * (A ^ 2 / 2) := by
  rw [condLyapunovExp_def]
  ring

/-- Frequency-independent stability threshold for $|A| < 1$: $l_i < 0$ if and only if
$\mu < (1 - A^2 / 2)^{-1}$. -/
theorem condLyapunovExp_exactSolvable_neg_iff {A : ℝ} (hA : |A| < 1) (μ : ℝ) :
    condLyapunovExp μ (1 - A ^ 2 / 2) < 0 ↔ μ < (1 - A ^ 2 / 2)⁻¹ :=
  condLyapunovExp_neg_iff_lt_inv (one_sub_sq_div_two_pos hA)

/-- Asymptotic conditional Lyapunov growth rate of `msfAmplitude` along `exactSolvableTraj A f`,
independent of the frequency $f \neq 0$. -/
theorem tendsto_inv_mul_log_msfAmplitude_exactSolvable {A : ℝ} (hA : |A| < 1) {f : ℝ} (hf : f ≠ 0)
    (μ : ℝ) :
    Tendsto (fun t ↦ t⁻¹ * Real.log (msfAmplitude μ Real.tanh (exactSolvableTraj A f) t))
      atTop (𝓝 (-1 + μ - μ * (A ^ 2 / 2))) := by
  rw [← condLyapunovExp_exactSolvable A μ]
  exact tendsto_inv_mul_log_msfAmplitude (hasTimeAvgDeriv_exactSolvable hA hf) μ

/-- Subcritical modal amplitude decay: when $|A| < 1$, $f \neq 0$, and $\mu < (1 - A^2/2)^{-1}$,
`msfAmplitude μ Real.tanh (exactSolvableTraj A f) t` decays to $0$ exponentially as
$t \to \infty$. -/
theorem tendsto_msfAmplitude_exactSolvable_zero_of_lt_inv {A : ℝ} (hA : |A| < 1) {f : ℝ}
    (hf : f ≠ 0) {μ : ℝ} (hμ : μ < (1 - A ^ 2 / 2)⁻¹) :
    Tendsto (msfAmplitude μ Real.tanh (exactSolvableTraj A f)) atTop (𝓝 0) := by
  have hl : condLyapunovExp μ (1 - A ^ 2 / 2) < 0 :=
    (condLyapunovExp_exactSolvable_neg_iff hA μ).mpr hμ
  set l : ℝ := -1 + μ * (1 - A ^ 2 / 2)
  have hrate : Tendsto (fun t : ℝ ↦ -1 + μ * timeAvgDeriv Real.tanh (exactSolvableTraj A f) t)
      atTop (𝓝 l) :=
    tendsto_const_nhds.add ((hasTimeAvgDeriv_iff.mp (hasTimeAvgDeriv_exactSolvable hA hf)).const_mul
      μ)
  have hev : ∀ᶠ t : ℝ in atTop, -1 + μ * timeAvgDeriv Real.tanh (exactSolvableTraj A f) t < l / 2 :=
    hrate.eventually (gt_mem_nhds (by dsimp [l]; rw [condLyapunovExp_def] at hl; linarith))
  have hl2_neg : l / 2 < 0 := by dsimp [l]; rw [condLyapunovExp_def] at hl; linarith
  have hexp_zero : Tendsto (fun t : ℝ ↦ Real.exp (l / 2 * t)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    simpa [Function.comp_def, neg_mul] using
      tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (neg_pos.mpr hl2_neg) tendsto_id)
  refine squeeze_zero' (Eventually.of_forall fun t ↦ (msfAmplitude_pos _ _ _ t).le) ?_ hexp_zero
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with t ht ht_pos
  rw [msfAmplitude_def]
  apply Real.exp_le_exp.mpr
  have hmul := mul_lt_mul_of_pos_left ht ht_pos
  rw [timeAvgDeriv_def] at hmul
  have hident : t * (-1 + μ * (t⁻¹ * ∫ s in 0..t, deriv Real.tanh (exactSolvableTraj A f s))) =
      -t + μ * ∫ s in 0..t, deriv Real.tanh (exactSolvableTraj A f s) := by
    calc
      t * (-1 + μ * (t⁻¹ * ∫ s in 0..t, deriv Real.tanh (exactSolvableTraj A f s)))
        = -t + μ * ((t * t⁻¹) * ∫ s in 0..t, deriv Real.tanh (exactSolvableTraj A f s)) := by ring
      _ = -t + μ * ∫ s in 0..t, deriv Real.tanh (exactSolvableTraj A f s) := by
          rw [mul_inv_cancel₀ ht_pos.ne', one_mul]
  linarith

/-- Supercritical modal amplitude blow-up: when $|A| < 1$, $f \neq 0$, and
$(1 - A^2/2)^{-1} < \mu$, `msfAmplitude μ Real.tanh (exactSolvableTraj A f) t` diverges to
$+\infty$ as $t \to \infty$. -/
theorem tendsto_msfAmplitude_exactSolvable_atTop_of_inv_lt {A : ℝ} (hA : |A| < 1) {f : ℝ}
    (hf : f ≠ 0) {μ : ℝ} (hμ : (1 - A ^ 2 / 2)⁻¹ < μ) :
    Tendsto (msfAmplitude μ Real.tanh (exactSolvableTraj A f)) atTop atTop :=
  tendsto_msfAmplitude_atTop_of_inv_lt (hasTimeAvgDeriv_exactSolvable hA hf)
    (one_sub_sq_div_two_pos hA) hμ

/-- **Nonlinear local exponential stability for the exactly solvable case**: For any row-balanced,
complex-diagonalizable network $\omega$, amplitude $|A| < 1$, positive frequency $f > 0$, and every
eigenvalue real part $\mu_i < (1 - A^2/2)^{-1}$ (independent of $f$), the synchronous solution
`syncVec N ∘ exactSolvableTraj A f` of the full nonlinear common-input RNN with $\phi = \tanh$ and
$c = \mathrm{exactSolvableInput}\,A\,f$ is locally exponentially asymptotically stable on
$[0, \infty)$. -/
theorem exists_localExpStability_exactSolvable {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    (hω_bal : IsRowBalanced ω) (hω_diag : IsComplexDiagonalizable ω) {A : ℝ} (hA : |A| < 1)
    {f : ℝ} (hf : 0 < f)
    (heig : ∀ μ : ℂ, Module.End.HasEigenvalue (ω.map Complex.ofReal).mulVecLin μ →
      μ.re < (1 - A ^ 2 / 2)⁻¹) :
    ∃ δ > 0, ∃ K > 0, ∃ γ > 0, ∀ x : ℝ → Fin N → ℝ,
      (∀ t ∈ Set.Ici 0, HasDerivWithinAt x
        (rnnCommonField ω Real.tanh (exactSolvableInput A f) t (x t)) (Set.Ici 0) t) →
      ‖x 0 - syncVec N (Real.artanh A)‖ < δ →
      (∀ t ∈ Set.Ici 0, ‖x t - syncVec N (exactSolvableTraj A f t)‖ ≤
          K * ‖x 0 - syncVec N (Real.artanh A)‖ * Real.exp (-γ * t)) ∧
        Tendsto (fun t ↦ x t - syncVec N (exactSolvableTraj A f t)) atTop (𝓝 0) := by
  have havg_eq : timeAvgDeriv Real.tanh (exactSolvableTraj A f) f⁻¹ = 1 - A ^ 2 / 2 := by
    rw [timeAvgDeriv_def, inv_inv]
    exact periodic_avg_exactSolvable hA hf
  have hstab := exists_localExpStability_rnnCommonField_of_periodic hω_bal hω_diag
    Real.contDiff_tanh (continuous_exactSolvableTraj hA f) (inv_pos.mpr hf)
    (periodic_exactSolvableTraj A hf.ne')
    (fun t _ ↦ (hasDerivAt_exactSolvableTraj hA f t).hasDerivWithinAt)
    (fun μ hμ ↦ by
      rw [havg_eq]
      exact (condLyapunovExp_exactSolvable_neg_iff hA μ.re).mpr (heig μ hμ))
  simpa only [exactSolvableTraj_at_zero] using hstab

/-- Exact arithmetic thresholds at $A = 0.6 = 3/5$: $q = 41/50$, reciprocal $50/41 \approx 1.2195$
within $10^{-4}$, stability at $\mu = 6/5 = 1.2$, and instability at $\mu = 5/4 = 1.25$. -/
theorem exactSolvable_threshold_pointSix :
    1 - (3 / 5 : ℝ) ^ 2 / 2 = 41 / 50 ∧
      (1 - (3 / 5 : ℝ) ^ 2 / 2)⁻¹ = 50 / 41 ∧
      |((1 - (3 / 5 : ℝ) ^ 2 / 2)⁻¹ : ℝ) - 12195 / 10000| < 1 / 10000 ∧
      (6 / 5 : ℝ) < (1 - (3 / 5 : ℝ) ^ 2 / 2)⁻¹ ∧
      (1 - (3 / 5 : ℝ) ^ 2 / 2)⁻¹ < (5 / 4 : ℝ) := by
  norm_num

/-! ### Intended-domain $N = 3$ circulant row-balanced complex-eigenvalue witness -/

/-- Non-symmetric row-balanced $3 \times 3$ circulant coupling matrix $\omega(g) = g(I_3 - S)$ with
eigenvalues $0$ and $g\bigl(\frac{3}{2} \mp i\frac{\sqrt{3}}{2}\bigr)$. -/
def circulantThree (g : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then g else if (i.val + 1) % 3 = j.val then -g else 0

theorem circulantThree_def (g : ℝ) :
    circulantThree g =
      Matrix.of fun i j ↦ if i = j then g else if (i.val + 1) % 3 = j.val then -g else 0 := by
  rfl

@[simp]
theorem circulantThree_apply (g : ℝ) (i j : Fin 3) :
    circulantThree g i j = if i = j then g else if (i.val + 1) % 3 = j.val then -g else 0 := by
  rfl

/-- For every coupling strength $g$, `circulantThree g` satisfies exact row-balance. -/
theorem isRowBalanced_circulantThree (g : ℝ) : IsRowBalanced (circulantThree g) := by
  rw [isRowBalanced_iff_sum_eq_zero]
  intro i
  fin_cases i <;> simp [Fin.sum_univ_three]

private lemma circulantThree_diag_of_root (g : ℝ) {ζ : ℂ} (hζ_cube : ζ ^ 3 = 1)
    (hζ_sum : 1 + ζ + ζ ^ 2 = 0) :
    IsComplexDiagonalizable (circulantThree g) ∧
      ∀ μ : ℂ, Module.End.HasEigenvalue ((circulantThree g).map Complex.ofReal).mulVecLin μ ↔
        μ = 0 ∨ μ = (g : ℂ) * (1 - ζ) ∨ μ = (g : ℂ) * (1 - ζ ^ 2) := by
  let eig : Fin 3 → ℂ := fun k ↦
    if k = 0 then 0 else if k = 1 then (g : ℂ) * (1 - ζ) else (g : ℂ) * (1 - ζ ^ 2)
  have hζ2 : ζ ^ 2 = -1 - ζ := by linear_combination hζ_sum
  have hζ4 : ζ ^ 4 = ζ := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, hζ_cube, one_mul, pow_one]
  have hζ5 : ζ ^ 5 = -1 - ζ := by
    rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, hζ_cube, one_mul, hζ2]
  have hζ6 : ζ ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hζ_cube, one_pow]
  let Pinv : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
    if i = 0 then 1 else if j = 0 then 1 else if i = j then ζ else ζ ^ 2
  let Pmat : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
    (3 : ℂ)⁻¹ * (if i = 0 then 1 else if j = 0 then 1 else if i = j then ζ ^ 2 else ζ)
  have hP_mul : Pmat * Pinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Pmat, Pinv, Matrix.mul_apply, Fin.sum_univ_three] <;>
      ring_nf <;> simp only [hζ4, hζ_cube, hζ2] <;> ring
  have hP_inv_mul : Pinv * Pmat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Pmat, Pinv, Matrix.mul_apply, Fin.sum_univ_three] <;>
      ring_nf <;> simp only [hζ4, hζ_cube, hζ2] <;> ring
  let P : (Matrix (Fin 3) (Fin 3) ℂ)ˣ := ⟨Pmat, Pinv, hP_mul, hP_inv_mul⟩
  have hdiag : (circulantThree g).map Complex.ofReal = P⁻¹.val * Matrix.diagonal eig * P.val := by
    change (circulantThree g).map Complex.ofReal = Pinv * Matrix.diagonal eig * Pmat
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [circulantThree, Pinv, Pmat, eig, Matrix.mul_apply, Matrix.diagonal,
        Fin.sum_univ_three] <;>
      ring_nf <;> simp only [hζ6, hζ5, hζ4, hζ_cube, hζ2] <;> ring
  refine ⟨isComplexDiagonalizable_iff.mpr ⟨P, eig, hdiag⟩, fun μ ↦ ?_⟩
  constructor
  · intro hμ
    obtain ⟨k, hk⟩ := exists_eq_eig_of_hasEigenvalue hdiag hμ
    fin_cases k <;> simp [eig, hk]
  · rintro (rfl | rfl | rfl)
    · exact hasEigenvalue_of_eq_inv_mul_diagonal_mul hdiag 0
    · exact hasEigenvalue_of_eq_inv_mul_diagonal_mul hdiag 1
    · exact hasEigenvalue_of_eq_inv_mul_diagonal_mul hdiag 2

private lemma circulantThree_scaled_diag (g : ℝ) :
    let ζ : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
    IsComplexDiagonalizable (circulantThree g) ∧
      ∀ μ : ℂ, Module.End.HasEigenvalue ((circulantThree g).map Complex.ofReal).mulVecLin μ ↔
        μ = 0 ∨ μ = (g : ℂ) * (1 - ζ) ∨ μ = (g : ℂ) * (1 - ζ ^ 2) := by
  intro ζ
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsq3_3 : (Real.sqrt 3 : ℂ) ^ 3 = 3 * Real.sqrt 3 := by
    rw [pow_succ, hsq3]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]
    ring
  have hζ_cube : ζ ^ 3 = 1 := by
    dsimp [ζ]
    ring_nf
    simp only [hI3, Complex.I_sq, hsq3_3, hsq3]
    ring
  have hζ_sum : 1 + ζ + ζ ^ 2 = 0 := by
    dsimp [ζ]
    ring_nf
    simp only [Complex.I_sq, hsq3]
    ring
  exact circulantThree_diag_of_root g hζ_cube hζ_sum

/-- **Intended-domain $N = 3$ row-balanced complex-eigenvalue witness**: For `circulantThree g`
(non-symmetric, row-balanced, complex-conjugate eigenvalues $g(\frac{3}{2} \mp i\frac{\sqrt{3}}
{2})$) and $A = 3/5$, at $g = 4/5$ ($\mathrm{Re}(\lambda) = 6/5 < 50/41$), every hypothesis of
`exists_localExpStability_exactSolvable` holds jointly (at every frequency $f > 0$, even though the
unforced $c = 0$ equilibrium at $0$ is unstable with $l = +1/5 > 0$), whereas at $g = 5/6$
($\mathrm{Re}(\lambda) = 5/4 > 50/41$), the complex-mode perturbation amplitude diverges to
$+\infty$. -/
theorem circulantThree_exactSolvable_witness :
    let ωStab : Matrix (Fin 3) (Fin 3) ℝ := circulantThree (4 / 5)
    let ωUnstab : Matrix (Fin 3) (Fin 3) ℝ := circulantThree (5 / 6)
    IsRowBalanced ωStab ∧
      IsComplexDiagonalizable ωStab ∧
      (∃ μ : ℂ, Module.End.HasEigenvalue (ωStab.map Complex.ofReal).mulVecLin μ ∧
        μ.im ≠ 0 ∧ 0 < condLyapunovExp μ.re 1) ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (ωStab.map Complex.ofReal).mulVecLin μ →
        μ.re < (1 - (3 / 5 : ℝ) ^ 2 / 2)⁻¹) ∧
      (∀ f : ℝ, 0 < f →
        ∃ δ > 0, ∃ K > 0, ∃ γ > 0, ∀ x : ℝ → Fin 3 → ℝ,
          (∀ t ∈ Set.Ici 0, HasDerivWithinAt x
            (rnnCommonField ωStab Real.tanh (exactSolvableInput (3 / 5) f) t (x t))
            (Set.Ici 0) t) →
          ‖x 0 - syncVec 3 (Real.artanh (3 / 5))‖ < δ →
          (∀ t ∈ Set.Ici 0, ‖x t - syncVec 3 (exactSolvableTraj (3 / 5) f t)‖ ≤
              K * ‖x 0 - syncVec 3 (Real.artanh (3 / 5))‖ * Real.exp (-γ * t)) ∧
            Tendsto (fun t ↦ x t - syncVec 3 (exactSolvableTraj (3 / 5) f t)) atTop (𝓝 0)) ∧
      (∃ μ : ℂ, Module.End.HasEigenvalue (ωUnstab.map Complex.ofReal).mulVecLin μ ∧
        (1 - (3 / 5 : ℝ) ^ 2 / 2)⁻¹ < μ.re ∧
        ∀ f : ℝ, f ≠ 0 →
          Tendsto (msfAmplitude μ.re Real.tanh (exactSolvableTraj (3 / 5) f)) atTop atTop) := by
  intro ωStab ωUnstab
  set ζ : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
  have hζ_re : ζ.re = -(1 / 2 : ℝ) := by
    simp [ζ]
    norm_num
  have hζ_im : ζ.im = Real.sqrt 3 / 2 := by
    simp [ζ]
  have hζ2_re : (ζ ^ 2).re = -(1 / 2 : ℝ) := by
    rw [sq, Complex.mul_re, hζ_re, hζ_im]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  obtain ⟨hdiag_stab, heig_stab⟩ := circulantThree_scaled_diag (4 / 5)
  obtain ⟨_, heig_unstab⟩ := circulantThree_scaled_diag (5 / 6)
  have hbal_stab : IsRowBalanced ωStab := isRowBalanced_circulantThree (4 / 5)
  have hμ_stab_mem : Module.End.HasEigenvalue (ωStab.map Complex.ofReal).mulVecLin
      (((4 / 5 : ℝ) : ℂ) * (1 - ζ)) := (heig_stab _).mpr (Or.inr (Or.inl rfl))
  have hμ_stab_im : (((4 / 5 : ℝ) : ℂ) * (1 - ζ)).im ≠ 0 := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, hζ_im, zero_mul, add_zero]
    intro h
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hμ_stab_re : (((4 / 5 : ℝ) : ℂ) * (1 - ζ)).re = 6 / 5 := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, hζ_re, zero_mul, sub_zero]
    norm_num
  have hμ_stab2_re : (((4 / 5 : ℝ) : ℂ) * (1 - ζ ^ 2)).re = 6 / 5 := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, hζ2_re, zero_mul, sub_zero]
    norm_num
  have hlt_inv : ∀ μ : ℂ, Module.End.HasEigenvalue (ωStab.map Complex.ofReal).mulVecLin μ →
      μ.re < (1 - (3 / 5 : ℝ) ^ 2 / 2)⁻¹ := by
    intro μ hμ
    rcases (heig_stab μ).mp hμ with rfl | rfl | rfl
    · simp; norm_num
    · rw [hμ_stab_re]; norm_num
    · rw [hμ_stab2_re]; norm_num
  have hA : |(3 / 5 : ℝ)| < 1 := by norm_num
  have hμ_unstab_mem : Module.End.HasEigenvalue (ωUnstab.map Complex.ofReal).mulVecLin
      (((5 / 6 : ℝ) : ℂ) * (1 - ζ)) := (heig_unstab _).mpr (Or.inr (Or.inl rfl))
  have hμ_unstab_re : (((5 / 6 : ℝ) : ℂ) * (1 - ζ)).re = 5 / 4 := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, hζ_re, zero_mul, sub_zero]
    norm_num
  refine ⟨hbal_stab, hdiag_stab, ⟨_, hμ_stab_mem, hμ_stab_im, ?_⟩, hlt_inv,
    fun f hf ↦ exists_localExpStability_exactSolvable hbal_stab hdiag_stab hA hf hlt_inv,
    ⟨_, hμ_unstab_mem, ?_, fun f hf ↦
      tendsto_msfAmplitude_exactSolvable_atTop_of_inv_lt hA hf (by rw [hμ_unstab_re]; norm_num)⟩⟩
  · rw [hμ_stab_re, condLyapunovExp_def]; norm_num
  · rw [hμ_unstab_re]; norm_num

end Papers.arxiv_2406_06491
