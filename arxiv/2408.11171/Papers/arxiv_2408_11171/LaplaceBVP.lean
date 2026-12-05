module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeksha Tomer, Bankim Chandra Mandal,
   "Dirichlet-Neumann and Neumann-Neumann Waveform Relaxation Methods for PDEs with Time Delay",
   arXiv:2408.11171 (v1), https://arxiv.org/abs/2408.11171v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.Analysis.Complex.SlitPlaneHyperbolic
public import PaperLib.Analysis.LaplaceTransform.BromwichDelay
public import PaperLib.Analysis.LaplaceTransform.BromwichParam
public import Mathlib.Analysis.Calculus.Deriv.Basic
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Laplace-Transformed Spatial Boundary Value Problems and Boundary-Derivative Toolkit

This module develops the Laplace-frequency spatial boundary value problem solutions, complex
dispersion relations, Lerch Laplace uniqueness bridge, and one-sided Mean Value Theorem
boundary-derivative toolkit for Dirichlet-Neumann and Neumann-Neumann waveform relaxation (DNWR
and NNWR) on parabolic, hyperbolic, and neutral partial differential equations with constant time
delay (`arXiv:2408.11171v1`), proved in Lean with standard axioms:

1. **Laplace-transformed 1D spatial BVPs**: half-line solutions on $(-\infty, L)$ and $(L, \infty)$,
   bounded-interval solutions on $(-a, 0)$ and $(0, b)$, unequal-subdomain amplification factors
   `intervalDNWRFactor` and `intervalNNWRFactor` (using `Complex.coth`), $\coth$-ratio equivalences,
   symmetric collapse to $1 - 2\theta$ and $1 - 4\theta$ when $a = b$, and complex dispersion
   relations `parabolicDispersion`, `hyperbolicDispersion`, and `neutralDispersion`.
2. **Lerch Laplace uniqueness bridge**: pointwise recovery $h_k(t) = \rho^k h_0(t)$ on $(0, \infty)$
   from Laplace-domain geometric scaling (`eq_pow_mul_of_laplace_eq`).
3. **Boundary-derivative toolkit**: one-sided Mean Value Theorem boundary-derivative lemmas on
   `[L, \infty)`, `(-\infty, L]`, and `[p, q]`.

## Main declarations

- `halfLineDirichletLeft`, `halfLineDirichletRight`, `halfLineDNWRNeumannRight`,
  `halfLineNNWRNeumannLeft`, `halfLineNNWRNeumannRight`, `laplace_parabolic_dnwr_step`,
  `laplace_parabolic_dnwr_iter`, `laplace_parabolic_nnwr_step`, `laplace_parabolic_nnwr_iter`
- `intervalDirichletLeft`, `intervalDirichletRight`, `intervalDNWRNeumannRight`, `intervalNNWRPsi`,
  `intervalNNWRNeumannLeft`, `intervalNNWRNeumannRight`, `intervalDNWRFactor`, `intervalNNWRFactor`,
  `intervalDNWRFactor_eq_coth_div`, `intervalDNWRFactor_self`, `laplace_interval_dnwr_step`,
  `laplace_interval_dnwr_iter`, `laplace_interval_dnwr_iter_symm`, `intervalNNWRFactor_eq_coth_div`,
  `intervalNNWRFactor_self`, `laplace_interval_nnwr_step`, `laplace_interval_nnwr_iter`,
  `laplace_interval_nnwr_iter_symm`
- `parabolicDispersion`, `parabolicDispersion_sq`, `re_parabolicDispersion_pos`,
  `differentiableAt_parabolicDispersion`, `parabolicDispersion_star`, `hyperbolicDispersion`,
  `hyperbolicDispersion_sq`, `differentiableAt_hyperbolicDispersion`, `hyperbolicDispersion_star`,
  `neutralDispersion`, `neutralDispersion_sq`, `re_neutralDispersion_pos`,
  `differentiableAt_neutralDispersion`, `neutralDispersion_star`
- `eq_pow_mul_of_laplace_eq`
- `hasDerivWithinAt_Ici_of_tendsto_deriv`, `derivWithin_Ici_of_tendsto_deriv`,
  `hasDerivWithinAt_Iic_of_tendsto_deriv`, `derivWithin_Iic_of_tendsto_deriv`,
  `hasDerivWithinAt_Icc_right_of_tendsto_deriv`, `derivWithin_Icc_right_of_tendsto_deriv`,
  `hasDerivWithinAt_Icc_left_of_tendsto_deriv`, `derivWithin_Icc_left_of_tendsto_deriv`

## Source correspondence

In `templateArxiv.tex` (`arXiv:2408.11171v1`):
- Section 2: `halfLineDirichletLeft`, `halfLineDirichletRight`, `halfLineDNWRNeumannRight`,
  `halfLineNNWRNeumannLeft`, `halfLineNNWRNeumannRight`, `parabolicDispersion`,
  `laplace_parabolic_dnwr_iter`, `laplace_parabolic_nnwr_iter`.
- Section 3: `intervalDirichletLeft`, `intervalDirichletRight`, `intervalDNWRNeumannRight`,
  `intervalNNWRPsi`, `intervalNNWRNeumannLeft`, `intervalNNWRNeumannRight`, `hyperbolicDispersion`,
  `intervalDNWRFactor`, `intervalNNWRFactor`, `laplace_interval_dnwr_iter`,
  `laplace_interval_nnwr_iter`.
- Section 4: `neutralDispersion`, `intervalDNWRFactor_eq_coth_div`,
  `intervalNNWRFactor_eq_coth_div`, `intervalDNWRFactor_self`, `intervalNNWRFactor_self`.

## Formalization notes

In `arXiv:2408.11171v1`, several intermediate displayed Laplace-domain expressions contain minor
typographical slips (such as the sign in the right-subdomain Neumann display of Section 2.2, a
missing minus sign in the right-subdomain DNWR display of Section 3.1, and $\sinh$ in place of
$\cosh$ in the Neumann denominators of Section 3.2), whereas the resulting interface amplification
factors and convergence rates stated in the paper agree with the exact boundary value solutions
formalized here; see `Papers/arxiv_2408_11171/README.md` (`## Formalization Notes`) for details.
-/

public section

namespace Papers.arxiv_2408_11171

open Complex Filter MeasureTheory Set Topology

/-! ### 1. Spatial derivative helpers -/

private lemma hasDerivAt_const_mul_cexp_sub (c α : ℂ) (L x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ c * Complex.exp (α * ((u : ℂ) - (L : ℂ))))
      (c * α * Complex.exp (α * ((x : ℂ) - (L : ℂ)))) x :=
  ((((hasDerivAt_id' (x : ℂ)).sub_const (L : ℂ)).const_mul α).cexp.const_mul c).comp_ofReal
    |>.congr_deriv (by ring)

private lemma deriv_deriv_const_mul_cexp_sub (c α : ℂ) (L x : ℝ) :
    deriv (deriv (fun u : ℝ ↦ c * Complex.exp (α * ((u : ℂ) - (L : ℂ))))) x =
      α ^ 2 * (c * Complex.exp (α * ((x : ℂ) - (L : ℂ)))) := by
  have h1 : deriv (fun u : ℝ ↦ c * Complex.exp (α * ((u : ℂ) - (L : ℂ)))) =
      fun u : ℝ ↦ (c * α) * Complex.exp (α * ((u : ℂ) - (L : ℂ))) :=
    funext fun u ↦ (hasDerivAt_const_mul_cexp_sub c α L u).deriv
  rw [h1, (hasDerivAt_const_mul_cexp_sub (c * α) α L x).deriv]; ring

private lemma hasDerivAt_csinh_add_div (A ω D : ℂ) (a x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ A * Complex.sinh (ω * ((u : ℂ) + (a : ℂ))) / D)
      (A * ω * Complex.cosh (ω * ((x : ℂ) + (a : ℂ))) / D) x :=
  (((((hasDerivAt_id' (x : ℂ)).add_const (a : ℂ)).const_mul ω).csinh.const_mul A).div_const D)
    |>.comp_ofReal.congr_deriv (by ring)

private lemma hasDerivAt_ccosh_add_div (A ω D : ℂ) (a x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ A * Complex.cosh (ω * ((u : ℂ) + (a : ℂ))) / D)
      (A * ω * Complex.sinh (ω * ((x : ℂ) + (a : ℂ))) / D) x :=
  (((((hasDerivAt_id' (x : ℂ)).add_const (a : ℂ)).const_mul ω).ccosh.const_mul A).div_const D)
    |>.comp_ofReal.congr_deriv (by ring)

private lemma deriv_deriv_csinh_add_div (A ω D : ℂ) (a x : ℝ) :
    deriv (deriv (fun u : ℝ ↦ A * Complex.sinh (ω * ((u : ℂ) + (a : ℂ))) / D)) x =
      ω ^ 2 * (A * Complex.sinh (ω * ((x : ℂ) + (a : ℂ))) / D) := by
  have h1 : deriv (fun u : ℝ ↦ A * Complex.sinh (ω * ((u : ℂ) + (a : ℂ))) / D) =
      fun u : ℝ ↦ (A * ω) * Complex.cosh (ω * ((u : ℂ) + (a : ℂ))) / D :=
    funext fun u ↦ (hasDerivAt_csinh_add_div A ω D a u).deriv
  rw [h1, (hasDerivAt_ccosh_add_div (A * ω) ω D a x).deriv]; ring

private lemma hasDerivAt_csinh_sub_div (A ω D : ℂ) (b x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ A * Complex.sinh (ω * ((b : ℂ) - (u : ℂ))) / D)
      (-A * ω * Complex.cosh (ω * ((b : ℂ) - (x : ℂ))) / D) x :=
  (((((hasDerivAt_id' (x : ℂ)).const_sub (b : ℂ)).const_mul ω).csinh.const_mul A).div_const D)
    |>.comp_ofReal.congr_deriv (by ring)

private lemma hasDerivAt_ccosh_sub_div (A ω D : ℂ) (b x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ A * Complex.cosh (ω * ((b : ℂ) - (u : ℂ))) / D)
      (-A * ω * Complex.sinh (ω * ((b : ℂ) - (x : ℂ))) / D) x :=
  (((((hasDerivAt_id' (x : ℂ)).const_sub (b : ℂ)).const_mul ω).ccosh.const_mul A).div_const D)
    |>.comp_ofReal.congr_deriv (by ring)

private lemma deriv_deriv_csinh_sub_div (A ω D : ℂ) (b x : ℝ) :
    deriv (deriv (fun u : ℝ ↦ A * Complex.sinh (ω * ((b : ℂ) - (u : ℂ))) / D)) x =
      ω ^ 2 * (A * Complex.sinh (ω * ((b : ℂ) - (x : ℂ))) / D) := by
  have h1 : deriv (fun u : ℝ ↦ A * Complex.sinh (ω * ((b : ℂ) - (u : ℂ))) / D) =
      fun u : ℝ ↦ (-A * ω) * Complex.cosh (ω * ((b : ℂ) - (u : ℂ))) / D :=
    funext fun u ↦ (hasDerivAt_csinh_sub_div A ω D b u).deriv
  rw [h1, (hasDerivAt_ccosh_sub_div (-A * ω) ω D b x).deriv]; ring

/-! ### 2. Half-line Laplace BVP solutions and recurrences -/

/-- Left half-line $(-\infty, L)$ Dirichlet Laplace BVP solution $\hat{h} e^{\omega (x - L)}$. -/
noncomputable def halfLineDirichletLeft (L : ℝ) (ω h_hat : ℂ) (x : ℝ) : ℂ :=
  h_hat * Complex.exp (ω * (x - L))
/-- Function-level unfolding of `halfLineDirichletLeft`. -/
lemma halfLineDirichletLeft_def (L : ℝ) (ω h_hat : ℂ) :
    halfLineDirichletLeft L ω h_hat = fun x : ℝ ↦ h_hat * Complex.exp (ω * (x - L)) := by rfl
/-- Evaluates `halfLineDirichletLeft` at $x$. -/
@[simp, grind =] lemma halfLineDirichletLeft_apply (L : ℝ) (ω h_hat : ℂ) (x : ℝ) :
    halfLineDirichletLeft L ω h_hat x = h_hat * Complex.exp (ω * (x - L)) := by rfl

/-- Right half-line $(L, \infty)$ Dirichlet Laplace BVP solution $\hat{h} e^{-\omega (x - L)}$. -/
noncomputable def halfLineDirichletRight (L : ℝ) (ω h_hat : ℂ) (x : ℝ) : ℂ :=
  h_hat * Complex.exp (-ω * (x - L))
/-- Function-level unfolding of `halfLineDirichletRight`. -/
lemma halfLineDirichletRight_def (L : ℝ) (ω h_hat : ℂ) :
    halfLineDirichletRight L ω h_hat = fun x : ℝ ↦ h_hat * Complex.exp (-ω * (x - L)) := by rfl
/-- Evaluates `halfLineDirichletRight` at $x$. -/
@[simp, grind =] lemma halfLineDirichletRight_apply (L : ℝ) (ω h_hat : ℂ) (x : ℝ) :
    halfLineDirichletRight L ω h_hat x = h_hat * Complex.exp (-ω * (x - L)) := by rfl

/-- Right half-line $(L, \infty)$ DNWR Neumann Laplace BVP solution $-\hat{h} e^{-\omega(x-L)}$. -/
noncomputable def halfLineDNWRNeumannRight (L : ℝ) (ω h_hat : ℂ) (x : ℝ) : ℂ :=
  -h_hat * Complex.exp (-ω * (x - L))
/-- Function-level unfolding of `halfLineDNWRNeumannRight`. -/
lemma halfLineDNWRNeumannRight_def (L : ℝ) (ω h_hat : ℂ) :
    halfLineDNWRNeumannRight L ω h_hat = fun x : ℝ ↦ -h_hat * Complex.exp (-ω * (x - L)) := by rfl
/-- Evaluates `halfLineDNWRNeumannRight` at $x$. -/
@[simp, grind =] lemma halfLineDNWRNeumannRight_apply (L : ℝ) (ω h_hat : ℂ) (x : ℝ) :
    halfLineDNWRNeumannRight L ω h_hat x = -h_hat * Complex.exp (-ω * (x - L)) := by rfl

/-- Left half-line $(-\infty, L)$ NNWR Neumann Laplace BVP solution $2\hat{g} e^{\omega(x-L)}$. -/
noncomputable def halfLineNNWRNeumannLeft (L : ℝ) (ω g_hat : ℂ) (x : ℝ) : ℂ :=
  2 * g_hat * Complex.exp (ω * (x - L))
/-- Function-level unfolding of `halfLineNNWRNeumannLeft`. -/
lemma halfLineNNWRNeumannLeft_def (L : ℝ) (ω g_hat : ℂ) :
    halfLineNNWRNeumannLeft L ω g_hat = fun x : ℝ ↦ 2 * g_hat * Complex.exp (ω * (x - L)) := by rfl
/-- Evaluates `halfLineNNWRNeumannLeft` at $x$. -/
@[simp, grind =] lemma halfLineNNWRNeumannLeft_apply (L : ℝ) (ω g_hat : ℂ) (x : ℝ) :
    halfLineNNWRNeumannLeft L ω g_hat x = 2 * g_hat * Complex.exp (ω * (x - L)) := by rfl

/-- Right half-line $(L, \infty)$ NNWR Neumann Laplace BVP solution $2\hat{g} e^{-\omega(x-L)}$. -/
noncomputable def halfLineNNWRNeumannRight (L : ℝ) (ω g_hat : ℂ) (x : ℝ) : ℂ :=
  2 * g_hat * Complex.exp (-ω * (x - L))
/-- Function-level unfolding of `halfLineNNWRNeumannRight`. -/
lemma halfLineNNWRNeumannRight_def (L : ℝ) (ω g_hat : ℂ) :
    halfLineNNWRNeumannRight L ω g_hat =
      fun x : ℝ ↦ 2 * g_hat * Complex.exp (-ω * (x - L)) := by rfl
/-- Evaluates `halfLineNNWRNeumannRight` at $x$. -/
@[simp, grind =] lemma halfLineNNWRNeumannRight_apply (L : ℝ) (ω g_hat : ℂ) (x : ℝ) :
    halfLineNNWRNeumannRight L ω g_hat x = 2 * g_hat * Complex.exp (-ω * (x - L)) := by rfl

/-- First spatial derivative of `halfLineDirichletLeft`. -/
lemma deriv_halfLineDirichletLeft (L : ℝ) (ω h_hat : ℂ) (x : ℝ) :
    deriv (halfLineDirichletLeft L ω h_hat) x = h_hat * ω * Complex.exp (ω * (x - L)) := by
  rw [halfLineDirichletLeft_def]; exact (hasDerivAt_const_mul_cexp_sub h_hat ω L x).deriv

/-- Second spatial derivative ODE for `halfLineDirichletLeft`. -/
lemma deriv_deriv_halfLineDirichletLeft (L : ℝ) (ω h_hat : ℂ) (x : ℝ) :
    deriv (deriv (halfLineDirichletLeft L ω h_hat)) x =
      ω ^ 2 * halfLineDirichletLeft L ω h_hat x := by
  rw [halfLineDirichletLeft_apply, halfLineDirichletLeft_def]
  exact deriv_deriv_const_mul_cexp_sub h_hat ω L x

/-- First spatial derivative of `halfLineDirichletRight`. -/
lemma deriv_halfLineDirichletRight (L : ℝ) (ω h_hat : ℂ) (x : ℝ) :
    deriv (halfLineDirichletRight L ω h_hat) x = -h_hat * ω * Complex.exp (-ω * (x - L)) := by
  rw [halfLineDirichletRight_def]
  exact ((hasDerivAt_const_mul_cexp_sub h_hat (-ω) L x).congr_deriv (by ring)).deriv

/-- Second spatial derivative ODE for `halfLineDirichletRight`. -/
lemma deriv_deriv_halfLineDirichletRight (L : ℝ) (ω h_hat : ℂ) (x : ℝ) :
    deriv (deriv (halfLineDirichletRight L ω h_hat)) x =
      ω ^ 2 * halfLineDirichletRight L ω h_hat x := by
  rw [halfLineDirichletRight_apply, halfLineDirichletRight_def]
  simpa only [neg_sq] using deriv_deriv_const_mul_cexp_sub h_hat (-ω) L x

/-- First spatial derivative of `halfLineDNWRNeumannRight`. -/
lemma deriv_halfLineDNWRNeumannRight (L : ℝ) (ω h_hat : ℂ) (x : ℝ) :
    deriv (halfLineDNWRNeumannRight L ω h_hat) x = h_hat * ω * Complex.exp (-ω * (x - L)) := by
  rw [halfLineDNWRNeumannRight_def]
  exact ((hasDerivAt_const_mul_cexp_sub (-h_hat) (-ω) L x).congr_deriv (by ring)).deriv

/-- Second spatial derivative ODE for `halfLineDNWRNeumannRight`. -/
lemma deriv_deriv_halfLineDNWRNeumannRight (L : ℝ) (ω h_hat : ℂ) (x : ℝ) :
    deriv (deriv (halfLineDNWRNeumannRight L ω h_hat)) x =
      ω ^ 2 * halfLineDNWRNeumannRight L ω h_hat x := by
  rw [halfLineDNWRNeumannRight_apply, halfLineDNWRNeumannRight_def]
  simpa only [neg_sq] using deriv_deriv_const_mul_cexp_sub (-h_hat) (-ω) L x

/-- First spatial derivative of `halfLineNNWRNeumannLeft`. -/
lemma deriv_halfLineNNWRNeumannLeft (L : ℝ) (ω g_hat : ℂ) (x : ℝ) :
    deriv (halfLineNNWRNeumannLeft L ω g_hat) x = 2 * g_hat * ω * Complex.exp (ω * (x - L)) := by
  rw [halfLineNNWRNeumannLeft_def]; exact (hasDerivAt_const_mul_cexp_sub (2 * g_hat) ω L x).deriv

/-- Second spatial derivative ODE for `halfLineNNWRNeumannLeft`. -/
lemma deriv_deriv_halfLineNNWRNeumannLeft (L : ℝ) (ω g_hat : ℂ) (x : ℝ) :
    deriv (deriv (halfLineNNWRNeumannLeft L ω g_hat)) x =
      ω ^ 2 * halfLineNNWRNeumannLeft L ω g_hat x := by
  rw [halfLineNNWRNeumannLeft_apply, halfLineNNWRNeumannLeft_def]
  exact deriv_deriv_const_mul_cexp_sub (2 * g_hat) ω L x

/-- First spatial derivative of `halfLineNNWRNeumannRight`. -/
lemma deriv_halfLineNNWRNeumannRight (L : ℝ) (ω g_hat : ℂ) (x : ℝ) :
    deriv (halfLineNNWRNeumannRight L ω g_hat) x = -2 * g_hat * ω * Complex.exp (-ω * (x - L)) := by
  rw [halfLineNNWRNeumannRight_def]
  exact ((hasDerivAt_const_mul_cexp_sub (2 * g_hat) (-ω) L x).congr_deriv (by ring)).deriv

/-- Second spatial derivative ODE for `halfLineNNWRNeumannRight`. -/
lemma deriv_deriv_halfLineNNWRNeumannRight (L : ℝ) (ω g_hat : ℂ) (x : ℝ) :
    deriv (deriv (halfLineNNWRNeumannRight L ω g_hat)) x =
      ω ^ 2 * halfLineNNWRNeumannRight L ω g_hat x := by
  rw [halfLineNNWRNeumannRight_apply, halfLineNNWRNeumannRight_def]
  simpa only [neg_sq] using deriv_deriv_const_mul_cexp_sub (2 * g_hat) (-ω) L x

/-- Interface Dirichlet value of `halfLineDirichletLeft` at $x = L$. -/
lemma halfLineDirichletLeft_eval_interface (L : ℝ) (ω h_hat : ℂ) :
    halfLineDirichletLeft L ω h_hat L = h_hat := by simp [halfLineDirichletLeft_apply]

/-- Interface Dirichlet value of `halfLineDirichletRight` at $x = L$. -/
lemma halfLineDirichletRight_eval_interface (L : ℝ) (ω h_hat : ℂ) :
    halfLineDirichletRight L ω h_hat L = h_hat := by simp [halfLineDirichletRight_apply]

/-- Interface trace of `halfLineDNWRNeumannRight` at $x = L$. -/
lemma halfLineDNWRNeumannRight_eval_interface (L : ℝ) (ω h_hat : ℂ) :
    halfLineDNWRNeumannRight L ω h_hat L = -h_hat := by simp [halfLineDNWRNeumannRight_apply]

/-- Interface trace of `halfLineNNWRNeumannLeft` at $x = L$. -/
lemma halfLineNNWRNeumannLeft_eval_interface (L : ℝ) (ω g_hat : ℂ) :
    halfLineNNWRNeumannLeft L ω g_hat L = 2 * g_hat := by simp [halfLineNNWRNeumannLeft_apply]

/-- Interface trace of `halfLineNNWRNeumannRight` at $x = L$. -/
lemma halfLineNNWRNeumannRight_eval_interface (L : ℝ) (ω g_hat : ℂ) :
    halfLineNNWRNeumannRight L ω g_hat L = 2 * g_hat := by simp [halfLineNNWRNeumannRight_apply]

/-- DNWR Neumann flux continuity at $x = L$ on the half-line decomposition. -/
lemma deriv_halfLineDNWRNeumannRight_eval_interface (L : ℝ) (ω h_hat : ℂ) :
    deriv (halfLineDNWRNeumannRight L ω h_hat) L = deriv (halfLineDirichletLeft L ω h_hat) L := by
  rw [deriv_halfLineDNWRNeumannRight, deriv_halfLineDirichletLeft]; simp

/-- Left NNWR Neumann flux condition at $x = L$. -/
lemma deriv_halfLineNNWRNeumannLeft_eval_interface (L : ℝ) (ω g_hat : ℂ) :
    deriv (halfLineNNWRNeumannLeft L ω g_hat) L =
      deriv (halfLineDirichletLeft L ω g_hat) L - deriv (halfLineDirichletRight L ω g_hat) L := by
  rw [deriv_halfLineNNWRNeumannLeft, deriv_halfLineDirichletLeft, deriv_halfLineDirichletRight]
  simp; ring

/-- Right NNWR Neumann outward-normal flux condition at $x = L$. -/
lemma neg_deriv_halfLineNNWRNeumannRight_eval_interface (L : ℝ) (ω g_hat : ℂ) :
    -deriv (halfLineNNWRNeumannRight L ω g_hat) L =
      deriv (halfLineDirichletLeft L ω g_hat) L - deriv (halfLineDirichletRight L ω g_hat) L := by
  rw [deriv_halfLineNNWRNeumannRight, deriv_halfLineDirichletLeft, deriv_halfLineDirichletRight]
  simp; ring

private lemma tendsto_const_mul_cexp_sub_atBot (c : ℂ) {ω : ℂ} (hω : 0 < ω.re) (L : ℝ) :
    Tendsto (fun x : ℝ ↦ c * Complex.exp (ω * ((x : ℂ) - (L : ℂ)))) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun x : ℝ ↦ ‖c * Complex.exp (ω * ((x : ℂ) - (L : ℂ)))‖) =
      fun x : ℝ ↦ ‖c‖ * Real.exp (ω.re * (x - L)) := by
    ext x; rw [norm_mul, Complex.norm_exp, ← Complex.ofReal_sub, Complex.re_mul_ofReal]
  rw [hnorm]
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (ω.re * (x - L))) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_id.atBot_add tendsto_const_nhds).const_mul_atBot hω)
  simpa only [mul_zero] using hexp.const_mul ‖c‖

private lemma tendsto_const_mul_cexp_neg_sub_atTop (c : ℂ) {ω : ℂ} (hω : 0 < ω.re) (L : ℝ) :
    Tendsto (fun x : ℝ ↦ c * Complex.exp (-ω * ((x : ℂ) - (L : ℂ)))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun x : ℝ ↦ ‖c * Complex.exp (-ω * ((x : ℂ) - (L : ℂ)))‖) =
      fun x : ℝ ↦ ‖c‖ * Real.exp (-(ω.re * (x - L))) := by
    ext x
    rw [norm_mul, Complex.norm_exp, ← Complex.ofReal_sub, Complex.re_mul_ofReal, Complex.neg_re,
      neg_mul]
  rw [hnorm]
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(ω.re * (x - L)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_atTop_add_const_right atTop (-L) tendsto_id).const_mul_atTop hω))
  simpa only [mul_zero] using hexp.const_mul ‖c‖

/-- Spatial decay of `halfLineDirichletLeft` as $x \to -\infty$ when $\mathrm{Re}(\omega) > 0$. -/
lemma tendsto_halfLineDirichletLeft_atBot {L : ℝ} {ω : ℂ} (hω : 0 < ω.re) (h_hat : ℂ) :
    Tendsto (fun x : ℝ ↦ halfLineDirichletLeft L ω h_hat x) atBot (𝓝 0) := by
  simp_rw [halfLineDirichletLeft_apply]; exact tendsto_const_mul_cexp_sub_atBot h_hat hω L

/-- Spatial decay of `halfLineDirichletRight` as $x \to +\infty$ when $\mathrm{Re}(\omega) > 0$. -/
lemma tendsto_halfLineDirichletRight_atTop {L : ℝ} {ω : ℂ} (hω : 0 < ω.re) (h_hat : ℂ) :
    Tendsto (fun x : ℝ ↦ halfLineDirichletRight L ω h_hat x) atTop (𝓝 0) := by
  simp_rw [halfLineDirichletRight_apply]; exact tendsto_const_mul_cexp_neg_sub_atTop h_hat hω L

/-- Spatial decay of `halfLineDNWRNeumannRight` as $x \to +\infty$ when
$\mathrm{Re}(\omega) > 0$. -/
lemma tendsto_halfLineDNWRNeumannRight_atTop {L : ℝ} {ω : ℂ} (hω : 0 < ω.re) (h_hat : ℂ) :
    Tendsto (fun x : ℝ ↦ halfLineDNWRNeumannRight L ω h_hat x) atTop (𝓝 0) := by
  simp_rw [halfLineDNWRNeumannRight_apply]
  exact tendsto_const_mul_cexp_neg_sub_atTop (-h_hat) hω L

/-- Spatial decay of `halfLineNNWRNeumannLeft` as $x \to -\infty$ when $\mathrm{Re}(\omega) > 0$. -/
lemma tendsto_halfLineNNWRNeumannLeft_atBot {L : ℝ} {ω : ℂ} (hω : 0 < ω.re) (g_hat : ℂ) :
    Tendsto (fun x : ℝ ↦ halfLineNNWRNeumannLeft L ω g_hat x) atBot (𝓝 0) := by
  simp_rw [halfLineNNWRNeumannLeft_apply]; exact tendsto_const_mul_cexp_sub_atBot (2 * g_hat) hω L

/-- Spatial decay of `halfLineNNWRNeumannRight` as $x \to +\infty$ when
$\mathrm{Re}(\omega) > 0$. -/
lemma tendsto_halfLineNNWRNeumannRight_atTop {L : ℝ} {ω : ℂ} (hω : 0 < ω.re) (g_hat : ℂ) :
    Tendsto (fun x : ℝ ↦ halfLineNNWRNeumannRight L ω g_hat x) atTop (𝓝 0) := by
  simp_rw [halfLineNNWRNeumannRight_apply]
  exact tendsto_const_mul_cexp_neg_sub_atTop (2 * g_hat) hω L

/-- Single-step Laplace-domain half-line DNWR interface update. -/
theorem laplace_parabolic_dnwr_step (L : ℝ) (ω θ h_prev : ℂ) :
    θ * halfLineDNWRNeumannRight L ω h_prev L + (1 - θ) * h_prev = (1 - 2 * θ) * h_prev := by
  rw [halfLineDNWRNeumannRight_eval_interface]; ring

/-- Iterated $k$-step Laplace-domain half-line DNWR interface formula
$\hat{h}_k = (1 - 2\theta)^k \hat{h}_0$. -/
theorem laplace_parabolic_dnwr_iter (L : ℝ) (ω θ : ℂ) (h : ℕ → ℂ)
    (hrec : ∀ k : ℕ, h (k + 1) = θ * halfLineDNWRNeumannRight L ω (h k) L + (1 - θ) * h k)
    (k : ℕ) : h k = (1 - 2 * θ) ^ k * h 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [hrec k, laplace_parabolic_dnwr_step, ih, pow_succ']; ring

/-- Single-step Laplace-domain half-line NNWR interface update. -/
theorem laplace_parabolic_nnwr_step (L : ℝ) (ω θ g_prev : ℂ) :
    g_prev - θ * (halfLineNNWRNeumannLeft L ω g_prev L + halfLineNNWRNeumannRight L ω g_prev L) =
      (1 - 4 * θ) * g_prev := by
  rw [halfLineNNWRNeumannLeft_eval_interface, halfLineNNWRNeumannRight_eval_interface]; ring

/-- Iterated $k$-step Laplace-domain half-line NNWR interface formula
$\hat{g}_k = (1 - 4\theta)^k \hat{g}_0$. -/
theorem laplace_parabolic_nnwr_iter (L : ℝ) (ω θ : ℂ) (g : ℕ → ℂ)
    (hrec : ∀ k : ℕ, g (k + 1) =
      g k - θ * (halfLineNNWRNeumannLeft L ω (g k) L + halfLineNNWRNeumannRight L ω (g k) L))
    (k : ℕ) : g k = (1 - 4 * θ) ^ k * g 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [hrec k, laplace_parabolic_nnwr_step, ih, pow_succ']; ring

/-! ### 3. Bounded-interval Laplace BVP solutions and amplification factors -/

/-- Left bounded-interval $(-a, 0)$ Dirichlet Laplace BVP solution
$\hat{h} \frac{\sinh(\omega (x + a))}{\sinh(\omega a)}$. -/
noncomputable def intervalDirichletLeft (a : ℝ) (ω h_hat : ℂ) (x : ℝ) : ℂ :=
  h_hat * Complex.sinh (ω * (x + a)) / Complex.sinh (ω * a)
/-- Function-level unfolding of `intervalDirichletLeft`. -/
lemma intervalDirichletLeft_def (a : ℝ) (ω h_hat : ℂ) :
    intervalDirichletLeft a ω h_hat =
      fun x : ℝ ↦ h_hat * Complex.sinh (ω * (x + a)) / Complex.sinh (ω * a) := by rfl
/-- Evaluates `intervalDirichletLeft` at $x$. -/
@[simp, grind =] lemma intervalDirichletLeft_apply (a : ℝ) (ω h_hat : ℂ) (x : ℝ) :
    intervalDirichletLeft a ω h_hat x =
      h_hat * Complex.sinh (ω * (x + a)) / Complex.sinh (ω * a) := by rfl

/-- Right bounded-interval $(0, b)$ Dirichlet Laplace BVP solution
$\hat{h} \frac{\sinh(\omega (b - x))}{\sinh(\omega b)}$. -/
noncomputable def intervalDirichletRight (b : ℝ) (ω h_hat : ℂ) (x : ℝ) : ℂ :=
  h_hat * Complex.sinh (ω * (b - x)) / Complex.sinh (ω * b)
/-- Function-level unfolding of `intervalDirichletRight`. -/
lemma intervalDirichletRight_def (b : ℝ) (ω h_hat : ℂ) :
    intervalDirichletRight b ω h_hat =
      fun x : ℝ ↦ h_hat * Complex.sinh (ω * (b - x)) / Complex.sinh (ω * b) := by rfl
/-- Evaluates `intervalDirichletRight` at $x$. -/
@[simp, grind =] lemma intervalDirichletRight_apply (b : ℝ) (ω h_hat : ℂ) (x : ℝ) :
    intervalDirichletRight b ω h_hat x =
      h_hat * Complex.sinh (ω * (b - x)) / Complex.sinh (ω * b) := by rfl

/-- Right bounded-interval $(0, b)$ DNWR Neumann Laplace BVP solution
$-\hat{h} \coth(\omega a) \frac{\sinh(\omega (b - x))}{\cosh(\omega b)}$. -/
noncomputable def intervalDNWRNeumannRight (a b : ℝ) (ω h_hat : ℂ) (x : ℝ) : ℂ :=
  -h_hat * Complex.coth (ω * a) * Complex.sinh (ω * (b - x)) / Complex.cosh (ω * b)
/-- Function-level unfolding of `intervalDNWRNeumannRight`. -/
lemma intervalDNWRNeumannRight_def (a b : ℝ) (ω h_hat : ℂ) :
    intervalDNWRNeumannRight a b ω h_hat = fun x : ℝ ↦
      -h_hat * Complex.coth (ω * a) * Complex.sinh (ω * (b - x)) /
        Complex.cosh (ω * b) := by rfl
/-- Evaluates `intervalDNWRNeumannRight` at $x$. -/
@[simp, grind =] lemma intervalDNWRNeumannRight_apply (a b : ℝ) (ω h_hat : ℂ) (x : ℝ) :
    intervalDNWRNeumannRight a b ω h_hat x =
      -h_hat * Complex.coth (ω * a) * Complex.sinh (ω * (b - x)) /
        Complex.cosh (ω * b) := by rfl

/-- Impedance sum $\Psi(\omega) = \coth(\omega a) + \coth(\omega b)$ for bounded-interval NNWR. -/
noncomputable def intervalNNWRPsi (a b : ℝ) (ω : ℂ) : ℂ :=
  Complex.coth (ω * a) + Complex.coth (ω * b)
/-- Function-level unfolding of `intervalNNWRPsi`. -/
lemma intervalNNWRPsi_def (a b : ℝ) :
    intervalNNWRPsi a b = fun ω : ℂ ↦ Complex.coth (ω * a) + Complex.coth (ω * b) := by rfl
/-- Evaluates `intervalNNWRPsi` at $\omega$. -/
@[simp, grind =] lemma intervalNNWRPsi_apply (a b : ℝ) (ω : ℂ) :
    intervalNNWRPsi a b ω = Complex.coth (ω * a) + Complex.coth (ω * b) := by rfl

/-- Left bounded-interval $(-a, 0)$ NNWR Neumann Laplace BVP solution
$\hat{g} \Psi(\omega) \frac{\sinh(\omega (x + a))}{\cosh(\omega a)}$. -/
noncomputable def intervalNNWRNeumannLeft (a b : ℝ) (ω g_hat : ℂ) (x : ℝ) : ℂ :=
  g_hat * intervalNNWRPsi a b ω * Complex.sinh (ω * (x + a)) / Complex.cosh (ω * a)
/-- Function-level unfolding of `intervalNNWRNeumannLeft`. -/
lemma intervalNNWRNeumannLeft_def (a b : ℝ) (ω g_hat : ℂ) :
    intervalNNWRNeumannLeft a b ω g_hat = fun x : ℝ ↦
      g_hat * intervalNNWRPsi a b ω * Complex.sinh (ω * (x + a)) / Complex.cosh (ω * a) := by rfl
/-- Evaluates `intervalNNWRNeumannLeft` at $x$. -/
@[simp, grind =] lemma intervalNNWRNeumannLeft_apply (a b : ℝ) (ω g_hat : ℂ) (x : ℝ) :
    intervalNNWRNeumannLeft a b ω g_hat x =
      g_hat * intervalNNWRPsi a b ω * Complex.sinh (ω * (x + a)) / Complex.cosh (ω * a) := by rfl

/-- Right bounded-interval $(0, b)$ NNWR Neumann Laplace BVP solution
$\hat{g} \Psi(\omega) \frac{\sinh(\omega (b - x))}{\cosh(\omega b)}$. -/
noncomputable def intervalNNWRNeumannRight (a b : ℝ) (ω g_hat : ℂ) (x : ℝ) : ℂ :=
  g_hat * intervalNNWRPsi a b ω * Complex.sinh (ω * (b - x)) / Complex.cosh (ω * b)
/-- Function-level unfolding of `intervalNNWRNeumannRight`. -/
lemma intervalNNWRNeumannRight_def (a b : ℝ) (ω g_hat : ℂ) :
    intervalNNWRNeumannRight a b ω g_hat = fun x : ℝ ↦
      g_hat * intervalNNWRPsi a b ω * Complex.sinh (ω * (b - x)) / Complex.cosh (ω * b) := by rfl
/-- Evaluates `intervalNNWRNeumannRight` at $x$. -/
@[simp, grind =] lemma intervalNNWRNeumannRight_apply (a b : ℝ) (ω g_hat : ℂ) (x : ℝ) :
    intervalNNWRNeumannRight a b ω g_hat x =
      g_hat * intervalNNWRPsi a b ω * Complex.sinh (ω * (b - x)) / Complex.cosh (ω * b) := by rfl

/-- Laplace-domain bounded-interval DNWR amplification factor
$1 - \theta - \theta \coth(\omega a) \tanh(\omega b)$. -/
noncomputable def intervalDNWRFactor (θ : ℂ) (a b : ℝ) (ω : ℂ) : ℂ :=
  1 - θ - θ * Complex.coth (ω * a) * Complex.tanh (ω * b)
/-- Function-level unfolding of `intervalDNWRFactor`. -/
lemma intervalDNWRFactor_def (θ : ℂ) (a b : ℝ) :
    intervalDNWRFactor θ a b =
      fun ω : ℂ ↦ 1 - θ - θ * Complex.coth (ω * a) * Complex.tanh (ω * b) := by rfl
/-- Evaluates `intervalDNWRFactor` at $\omega$. -/
@[simp, grind =] lemma intervalDNWRFactor_apply (θ : ℂ) (a b : ℝ) (ω : ℂ) :
    intervalDNWRFactor θ a b ω =
      1 - θ - θ * Complex.coth (ω * a) * Complex.tanh (ω * b) := by rfl

/-- Laplace-domain bounded-interval NNWR amplification factor
$1 - \theta \bigl(2 + \frac{\tanh(\omega a)}{\tanh(\omega b)} +
\frac{\tanh(\omega b)}{\tanh(\omega a)}\bigr)$. -/
noncomputable def intervalNNWRFactor (θ : ℂ) (a b : ℝ) (ω : ℂ) : ℂ :=
  1 - θ * (2 + Complex.tanh (ω * a) / Complex.tanh (ω * b) +
    Complex.tanh (ω * b) / Complex.tanh (ω * a))
/-- Function-level unfolding of `intervalNNWRFactor`. -/
lemma intervalNNWRFactor_def (θ : ℂ) (a b : ℝ) :
    intervalNNWRFactor θ a b = fun ω : ℂ ↦ 1 - θ *
      (2 + Complex.tanh (ω * a) / Complex.tanh (ω * b) +
        Complex.tanh (ω * b) / Complex.tanh (ω * a)) := by rfl
/-- Evaluates `intervalNNWRFactor` at $\omega$. -/
@[simp, grind =] lemma intervalNNWRFactor_apply (θ : ℂ) (a b : ℝ) (ω : ℂ) :
    intervalNNWRFactor θ a b ω = 1 - θ *
      (2 + Complex.tanh (ω * a) / Complex.tanh (ω * b) +
        Complex.tanh (ω * b) / Complex.tanh (ω * a)) := by rfl

/-- First spatial derivative of `intervalDirichletLeft`. -/
lemma deriv_intervalDirichletLeft (a : ℝ) (ω h_hat : ℂ) (x : ℝ) :
    deriv (intervalDirichletLeft a ω h_hat) x =
      h_hat * ω * Complex.cosh (ω * (x + a)) / Complex.sinh (ω * a) := by
  rw [intervalDirichletLeft_def]
  exact (hasDerivAt_csinh_add_div h_hat ω (Complex.sinh (ω * a)) a x).deriv

/-- Second spatial derivative ODE for `intervalDirichletLeft`. -/
lemma deriv_deriv_intervalDirichletLeft (a : ℝ) (ω h_hat : ℂ) (x : ℝ) :
    deriv (deriv (intervalDirichletLeft a ω h_hat)) x =
      ω ^ 2 * intervalDirichletLeft a ω h_hat x := by
  rw [intervalDirichletLeft_apply, intervalDirichletLeft_def]
  exact deriv_deriv_csinh_add_div h_hat ω (Complex.sinh (ω * a)) a x

/-- First spatial derivative of `intervalDirichletRight`. -/
lemma deriv_intervalDirichletRight (b : ℝ) (ω h_hat : ℂ) (x : ℝ) :
    deriv (intervalDirichletRight b ω h_hat) x =
      -h_hat * ω * Complex.cosh (ω * (b - x)) / Complex.sinh (ω * b) := by
  rw [intervalDirichletRight_def]
  exact (hasDerivAt_csinh_sub_div h_hat ω (Complex.sinh (ω * b)) b x).deriv

/-- Second spatial derivative ODE for `intervalDirichletRight`. -/
lemma deriv_deriv_intervalDirichletRight (b : ℝ) (ω h_hat : ℂ) (x : ℝ) :
    deriv (deriv (intervalDirichletRight b ω h_hat)) x =
      ω ^ 2 * intervalDirichletRight b ω h_hat x := by
  rw [intervalDirichletRight_apply, intervalDirichletRight_def]
  exact deriv_deriv_csinh_sub_div h_hat ω (Complex.sinh (ω * b)) b x

/-- First spatial derivative of `intervalDNWRNeumannRight`. -/
lemma deriv_intervalDNWRNeumannRight (a b : ℝ) (ω h_hat : ℂ) (x : ℝ) :
    deriv (intervalDNWRNeumannRight a b ω h_hat) x =
      h_hat * Complex.coth (ω * a) * ω * Complex.cosh (ω * (b - x)) /
        Complex.cosh (ω * b) := by
  rw [intervalDNWRNeumannRight_def]
  exact ((hasDerivAt_csinh_sub_div (-h_hat * Complex.coth (ω * a)) ω
    (Complex.cosh (ω * b)) b x) |>.congr_deriv (by ring)).deriv

/-- Second spatial derivative ODE for `intervalDNWRNeumannRight`. -/
lemma deriv_deriv_intervalDNWRNeumannRight (a b : ℝ) (ω h_hat : ℂ) (x : ℝ) :
    deriv (deriv (intervalDNWRNeumannRight a b ω h_hat)) x =
      ω ^ 2 * intervalDNWRNeumannRight a b ω h_hat x := by
  rw [intervalDNWRNeumannRight_apply, intervalDNWRNeumannRight_def]
  exact deriv_deriv_csinh_sub_div (-h_hat * Complex.coth (ω * a)) ω (Complex.cosh (ω * b)) b x

/-- First spatial derivative of `intervalNNWRNeumannLeft`. -/
lemma deriv_intervalNNWRNeumannLeft (a b : ℝ) (ω g_hat : ℂ) (x : ℝ) :
    deriv (intervalNNWRNeumannLeft a b ω g_hat) x =
      g_hat * intervalNNWRPsi a b ω * ω * Complex.cosh (ω * (x + a)) / Complex.cosh (ω * a) := by
  rw [intervalNNWRNeumannLeft_def]
  exact (hasDerivAt_csinh_add_div (g_hat * intervalNNWRPsi a b ω) ω
    (Complex.cosh (ω * a)) a x).deriv

/-- Second spatial derivative ODE for `intervalNNWRNeumannLeft`. -/
lemma deriv_deriv_intervalNNWRNeumannLeft (a b : ℝ) (ω g_hat : ℂ) (x : ℝ) :
    deriv (deriv (intervalNNWRNeumannLeft a b ω g_hat)) x =
      ω ^ 2 * intervalNNWRNeumannLeft a b ω g_hat x := by
  rw [intervalNNWRNeumannLeft_apply, intervalNNWRNeumannLeft_def]
  exact deriv_deriv_csinh_add_div (g_hat * intervalNNWRPsi a b ω) ω (Complex.cosh (ω * a)) a x

/-- First spatial derivative of `intervalNNWRNeumannRight`. -/
lemma deriv_intervalNNWRNeumannRight (a b : ℝ) (ω g_hat : ℂ) (x : ℝ) :
    deriv (intervalNNWRNeumannRight a b ω g_hat) x =
      -g_hat * intervalNNWRPsi a b ω * ω * Complex.cosh (ω * (b - x)) / Complex.cosh (ω * b) := by
  rw [intervalNNWRNeumannRight_def]
  exact ((hasDerivAt_csinh_sub_div (g_hat * intervalNNWRPsi a b ω) ω (Complex.cosh (ω * b)) b x)
    |>.congr_deriv (by ring)).deriv

/-- Second spatial derivative ODE for `intervalNNWRNeumannRight`. -/
lemma deriv_deriv_intervalNNWRNeumannRight (a b : ℝ) (ω g_hat : ℂ) (x : ℝ) :
    deriv (deriv (intervalNNWRNeumannRight a b ω g_hat)) x =
      ω ^ 2 * intervalNNWRNeumannRight a b ω g_hat x := by
  rw [intervalNNWRNeumannRight_apply, intervalNNWRNeumannRight_def]
  exact deriv_deriv_csinh_sub_div (g_hat * intervalNNWRPsi a b ω) ω (Complex.cosh (ω * b)) b x

/-- Outer Dirichlet boundary condition at $x = -a$ for `intervalDirichletLeft`. -/
lemma intervalDirichletLeft_eval_outer (a : ℝ) (ω h_hat : ℂ) :
    intervalDirichletLeft a ω h_hat (-a) = 0 := by simp [intervalDirichletLeft_apply]

/-- Interface Dirichlet boundary condition at $x = 0$ for `intervalDirichletLeft`. -/
lemma intervalDirichletLeft_eval_interface {a : ℝ} {ω : ℂ} (h_hat : ℂ)
    (hsa : Complex.sinh (ω * a) ≠ 0) :
    intervalDirichletLeft a ω h_hat 0 = h_hat := by simp [intervalDirichletLeft_apply, hsa]

/-- Outer Dirichlet boundary condition at $x = b$ for `intervalDirichletRight`. -/
lemma intervalDirichletRight_eval_outer (b : ℝ) (ω h_hat : ℂ) :
    intervalDirichletRight b ω h_hat b = 0 := by simp [intervalDirichletRight_apply]

/-- Interface Dirichlet boundary condition at $x = 0$ for `intervalDirichletRight`. -/
lemma intervalDirichletRight_eval_interface {b : ℝ} {ω : ℂ} (h_hat : ℂ)
    (hsb : Complex.sinh (ω * b) ≠ 0) :
    intervalDirichletRight b ω h_hat 0 = h_hat := by simp [intervalDirichletRight_apply, hsb]

/-- Outer Dirichlet boundary condition at $x = b$ for `intervalDNWRNeumannRight`. -/
lemma intervalDNWRNeumannRight_eval_outer (a b : ℝ) (ω h_hat : ℂ) :
    intervalDNWRNeumannRight a b ω h_hat b = 0 := by simp [intervalDNWRNeumannRight_apply]

/-- Interface evaluation of `intervalDNWRNeumannRight` at $x = 0$. -/
lemma intervalDNWRNeumannRight_eval_interface (a b : ℝ) (ω h_hat : ℂ) :
    intervalDNWRNeumannRight a b ω h_hat 0 =
      -h_hat * Complex.coth (ω * a) * Complex.tanh (ω * b) := by
  simp only [intervalDNWRNeumannRight_apply, Complex.ofReal_zero, sub_zero,
    Complex.tanh_eq_sinh_div_cosh]; ring

/-- Outer Dirichlet boundary condition at $x = -a$ for `intervalNNWRNeumannLeft`. -/
lemma intervalNNWRNeumannLeft_eval_outer (a b : ℝ) (ω g_hat : ℂ) :
    intervalNNWRNeumannLeft a b ω g_hat (-a) = 0 := by simp [intervalNNWRNeumannLeft_apply]

/-- Interface evaluation of `intervalNNWRNeumannLeft` at $x = 0$. -/
lemma intervalNNWRNeumannLeft_eval_interface (a b : ℝ) (ω g_hat : ℂ) :
    intervalNNWRNeumannLeft a b ω g_hat 0 =
      g_hat * intervalNNWRPsi a b ω * Complex.tanh (ω * a) := by
  simp only [intervalNNWRNeumannLeft_apply, Complex.ofReal_zero, zero_add,
    Complex.tanh_eq_sinh_div_cosh]; ring

/-- Outer Dirichlet boundary condition at $x = b$ for `intervalNNWRNeumannRight`. -/
lemma intervalNNWRNeumannRight_eval_outer (a b : ℝ) (ω g_hat : ℂ) :
    intervalNNWRNeumannRight a b ω g_hat b = 0 := by simp [intervalNNWRNeumannRight_apply]

/-- Interface evaluation of `intervalNNWRNeumannRight` at $x = 0$. -/
lemma intervalNNWRNeumannRight_eval_interface (a b : ℝ) (ω g_hat : ℂ) :
    intervalNNWRNeumannRight a b ω g_hat 0 =
      g_hat * intervalNNWRPsi a b ω * Complex.tanh (ω * b) := by
  simp only [intervalNNWRNeumannRight_apply, Complex.ofReal_zero, sub_zero,
    Complex.tanh_eq_sinh_div_cosh]; ring

/-- DNWR Neumann flux continuity at $x = 0$ on $(-a, 0) \cup (0, b)$. -/
lemma deriv_intervalDNWRNeumannRight_eval_zero (a : ℝ) {b : ℝ} {ω : ℂ} (h_hat : ℂ)
    (hcb : Complex.cosh (ω * b) ≠ 0) :
    deriv (intervalDNWRNeumannRight a b ω h_hat) 0 = deriv (intervalDirichletLeft a ω h_hat) 0 := by
  rw [deriv_intervalDNWRNeumannRight, deriv_intervalDirichletLeft]
  simp only [Complex.ofReal_zero, sub_zero, zero_add, Complex.coth_def]; field_simp [hcb]

/-- Left NNWR Neumann flux condition at $x = 0$. -/
lemma deriv_intervalNNWRNeumannLeft_eval_zero {a : ℝ} (b : ℝ) {ω : ℂ} (g_hat : ℂ)
    (hca : Complex.cosh (ω * a) ≠ 0) :
    deriv (intervalNNWRNeumannLeft a b ω g_hat) 0 =
      deriv (intervalDirichletLeft a ω g_hat) 0 - deriv (intervalDirichletRight b ω g_hat) 0 := by
  rw [deriv_intervalNNWRNeumannLeft, deriv_intervalDirichletLeft, deriv_intervalDirichletRight]
  simp only [Complex.ofReal_zero, zero_add, sub_zero, intervalNNWRPsi_apply, Complex.coth_def]
  rw [mul_div_cancel_right₀ _ hca]; ring

/-- Right NNWR Neumann outward-normal flux condition at $x = 0$. -/
lemma neg_deriv_intervalNNWRNeumannRight_eval_zero (a : ℝ) {b : ℝ} {ω : ℂ} (g_hat : ℂ)
    (hcb : Complex.cosh (ω * b) ≠ 0) :
    -deriv (intervalNNWRNeumannRight a b ω g_hat) 0 =
      deriv (intervalDirichletLeft a ω g_hat) 0 - deriv (intervalDirichletRight b ω g_hat) 0 := by
  rw [deriv_intervalNNWRNeumannRight, deriv_intervalDirichletLeft, deriv_intervalDirichletRight]
  simp only [Complex.ofReal_zero, zero_add, sub_zero, intervalNNWRPsi_apply, Complex.coth_def]
  rw [mul_div_cancel_right₀ _ hcb]; ring

/-- Equivalence of `intervalDNWRFactor` with the $\coth(\omega a) / \coth(\omega b)$ form. -/
lemma intervalDNWRFactor_eq_coth_div (θ : ℂ) (a : ℝ) {b : ℝ} {ω : ℂ}
    (_hsb : Complex.sinh (ω * b) ≠ 0) (hcb : Complex.cosh (ω * b) ≠ 0) :
    intervalDNWRFactor θ a b ω =
      1 - θ - θ * (Complex.coth (ω * a) / Complex.coth (ω * b)) := by
  rw [intervalDNWRFactor_apply, Complex.coth_def, Complex.coth_def,
    Complex.tanh_eq_sinh_div_cosh]
  field_simp [hcb]

/-- Symmetric-subdomain collapse of `intervalDNWRFactor` to $1 - 2\theta$ when $a = b$. -/
lemma intervalDNWRFactor_self (θ : ℂ) {a : ℝ} {ω : ℂ}
    (hsa : Complex.sinh (ω * a) ≠ 0) (hca : Complex.cosh (ω * a) ≠ 0) :
    intervalDNWRFactor θ a a ω = 1 - 2 * θ := by
  rw [intervalDNWRFactor_apply, Complex.coth_def, Complex.tanh_eq_sinh_div_cosh]
  field_simp [hsa, hca]
  ring

/-- Single-step Laplace-domain bounded-interval DNWR interface update. -/
theorem laplace_interval_dnwr_step (θ : ℂ) (a b : ℝ) (ω h_prev : ℂ) :
    θ * intervalDNWRNeumannRight a b ω h_prev 0 + (1 - θ) * h_prev =
      intervalDNWRFactor θ a b ω * h_prev := by
  rw [intervalDNWRNeumannRight_eval_interface, intervalDNWRFactor_apply]; ring

/-- Iterated $k$-step Laplace-domain bounded-interval DNWR formula for general $(a, b)$. -/
theorem laplace_interval_dnwr_iter (θ : ℂ) (a b : ℝ) (ω : ℂ) (h : ℕ → ℂ)
    (hrec : ∀ k : ℕ, h (k + 1) = θ * intervalDNWRNeumannRight a b ω (h k) 0 + (1 - θ) * h k)
    (k : ℕ) : h k = intervalDNWRFactor θ a b ω ^ k * h 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [hrec k, laplace_interval_dnwr_step, ih, pow_succ']; ring

/-- Symmetric-subdomain ($a = b$) $k$-step Laplace-domain bounded-interval DNWR formula. -/
theorem laplace_interval_dnwr_iter_symm (θ : ℂ) {a : ℝ} {ω : ℂ}
    (hsa : Complex.sinh (ω * a) ≠ 0) (hca : Complex.cosh (ω * a) ≠ 0) (h : ℕ → ℂ)
    (hrec : ∀ k : ℕ, h (k + 1) = θ * intervalDNWRNeumannRight a a ω (h k) 0 + (1 - θ) * h k)
    (k : ℕ) : h k = (1 - 2 * θ) ^ k * h 0 := by
  rw [laplace_interval_dnwr_iter θ a a ω h hrec k, intervalDNWRFactor_self θ hsa hca]

/-- Equivalence of `intervalNNWRFactor` with the $\coth$-ratio form. -/
lemma intervalNNWRFactor_eq_coth_div (θ : ℂ) {a b : ℝ} {ω : ℂ}
    (hsa : Complex.sinh (ω * a) ≠ 0) (hca : Complex.cosh (ω * a) ≠ 0)
    (hsb : Complex.sinh (ω * b) ≠ 0) (hcb : Complex.cosh (ω * b) ≠ 0) :
    intervalNNWRFactor θ a b ω =
      1 - θ * (2 + Complex.coth (ω * a) / Complex.coth (ω * b) +
        Complex.coth (ω * b) / Complex.coth (ω * a)) := by
  rw [intervalNNWRFactor_apply, Complex.coth_def, Complex.coth_def,
    Complex.tanh_eq_sinh_div_cosh, Complex.tanh_eq_sinh_div_cosh]
  field_simp [hsa, hca, hsb, hcb]
  ring

/-- Symmetric-subdomain collapse of `intervalNNWRFactor` to $1 - 4\theta$ when $a = b$. -/
lemma intervalNNWRFactor_self (θ : ℂ) {a : ℝ} {ω : ℂ}
    (hsa : Complex.sinh (ω * a) ≠ 0) (hca : Complex.cosh (ω * a) ≠ 0) :
    intervalNNWRFactor θ a a ω = 1 - 4 * θ := by
  have ht : Complex.tanh (ω * a) ≠ 0 := by
    rw [Complex.tanh_eq_sinh_div_cosh]; exact div_ne_zero hsa hca
  rw [intervalNNWRFactor_apply, div_self ht]; ring

/-- Single-step Laplace-domain bounded-interval NNWR interface update. -/
theorem laplace_interval_nnwr_step (θ : ℂ) {a b : ℝ} {ω : ℂ} (g_prev : ℂ)
    (hsa : Complex.sinh (ω * a) ≠ 0) (hca : Complex.cosh (ω * a) ≠ 0)
    (hsb : Complex.sinh (ω * b) ≠ 0) (hcb : Complex.cosh (ω * b) ≠ 0) :
    g_prev - θ * (intervalNNWRNeumannLeft a b ω g_prev 0 +
        intervalNNWRNeumannRight a b ω g_prev 0) =
      intervalNNWRFactor θ a b ω * g_prev := by
  rw [intervalNNWRNeumannLeft_eval_interface, intervalNNWRNeumannRight_eval_interface,
    intervalNNWRPsi_apply, intervalNNWRFactor_apply, Complex.coth_def, Complex.coth_def,
    Complex.tanh_eq_sinh_div_cosh, Complex.tanh_eq_sinh_div_cosh]
  field_simp [hsa, hca, hsb, hcb]; ring

/-- Iterated $k$-step Laplace-domain bounded-interval NNWR formula for general $(a, b)$. -/
theorem laplace_interval_nnwr_iter (θ : ℂ) {a b : ℝ} {ω : ℂ}
    (hsa : Complex.sinh (ω * a) ≠ 0) (hca : Complex.cosh (ω * a) ≠ 0)
    (hsb : Complex.sinh (ω * b) ≠ 0) (hcb : Complex.cosh (ω * b) ≠ 0) (g : ℕ → ℂ)
    (hrec : ∀ k : ℕ, g (k + 1) = g k - θ *
      (intervalNNWRNeumannLeft a b ω (g k) 0 + intervalNNWRNeumannRight a b ω (g k) 0))
    (k : ℕ) : g k = intervalNNWRFactor θ a b ω ^ k * g 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hrec k, laplace_interval_nnwr_step θ (g k) hsa hca hsb hcb, ih, pow_succ']; ring

/-- Symmetric-subdomain ($a = b$) $k$-step Laplace-domain bounded-interval NNWR formula. -/
theorem laplace_interval_nnwr_iter_symm (θ : ℂ) {a : ℝ} {ω : ℂ}
    (hsa : Complex.sinh (ω * a) ≠ 0) (hca : Complex.cosh (ω * a) ≠ 0) (g : ℕ → ℂ)
    (hrec : ∀ k : ℕ, g (k + 1) = g k - θ *
      (intervalNNWRNeumannLeft a a ω (g k) 0 + intervalNNWRNeumannRight a a ω (g k) 0))
    (k : ℕ) : g k = (1 - 4 * θ) ^ k * g 0 := by
  rw [laplace_interval_nnwr_iter θ hsa hca hsa hca g hrec k, intervalNNWRFactor_self θ hsa hca]

/-! ### 4. Complex dispersion relations -/

/-- Complex dispersion relation $\omega(z) = \frac{(z + a_1 + a_2 e^{-\tau z})^{1/2}}{\upsilon}$
for the parabolic reaction-diffusion PDE with time delay. -/
noncomputable def parabolicDispersion (υ a₁ a₂ τ : ℝ) (z : ℂ) : ℂ :=
  (z + (a₁ : ℂ) + (a₂ : ℂ) * Complex.exp (-(τ : ℂ) * z)) ^ ((1 : ℂ) / 2) / (υ : ℂ)
/-- Function-level unfolding of `parabolicDispersion`. -/
lemma parabolicDispersion_def (υ a₁ a₂ τ : ℝ) :
    parabolicDispersion υ a₁ a₂ τ = fun z : ℂ ↦
      (z + (a₁ : ℂ) + (a₂ : ℂ) * Complex.exp (-(τ : ℂ) * z)) ^ ((1 : ℂ) / 2) / (υ : ℂ) := by rfl
/-- Evaluates `parabolicDispersion` at $z$. -/
@[simp, grind =] lemma parabolicDispersion_apply (υ a₁ a₂ τ : ℝ) (z : ℂ) :
    parabolicDispersion υ a₁ a₂ τ z =
      (z + (a₁ : ℂ) + (a₂ : ℂ) * Complex.exp (-(τ : ℂ) * z)) ^ ((1 : ℂ) / 2) / (υ : ℂ) := by rfl

/-- Algebraic squaring identity $\upsilon^2 \omega(z)^2 = z + a_1 + a_2 e^{-\tau z}$. -/
theorem parabolicDispersion_sq {υ : ℝ} (hυ : υ ≠ 0) (a₁ a₂ τ : ℝ) (z : ℂ) :
    (υ : ℂ) ^ 2 * parabolicDispersion υ a₁ a₂ τ z ^ 2 =
      z + (a₁ : ℂ) + (a₂ : ℂ) * Complex.exp (-(τ : ℂ) * z) := by
  rw [parabolicDispersion_apply, div_pow, Complex.cpow_half_sq,
    mul_div_cancel₀ _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hυ))]

/-- Strict positivity of $\mathrm{Re}(\omega(z))$ for `parabolicDispersion` when $\upsilon > 0$. -/
lemma re_parabolicDispersion_pos {υ : ℝ} (hυ : 0 < υ) {a₁ a₂ τ : ℝ} {z : ℂ}
    (hslit : z + (a₁ : ℂ) + (a₂ : ℂ) * Complex.exp (-(τ : ℂ) * z) ∈ Complex.slitPlane) :
    0 < (parabolicDispersion υ a₁ a₂ τ z).re := by
  rw [parabolicDispersion_apply, Complex.div_ofReal_re]
  exact div_pos (Complex.re_cpow_half_pos hslit) hυ

/-- Complex differentiability of `parabolicDispersion` on its slit-plane domain. -/
lemma differentiableAt_parabolicDispersion (υ a₁ a₂ τ : ℝ) {z : ℂ}
    (hslit : z + (a₁ : ℂ) + (a₂ : ℂ) * Complex.exp (-(τ : ℂ) * z) ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (parabolicDispersion υ a₁ a₂ τ) z := by
  rw [parabolicDispersion_def]
  have hinner : DifferentiableAt ℂ
      (fun w : ℂ ↦ w + (a₁ : ℂ) + (a₂ : ℂ) * Complex.exp (-(τ : ℂ) * w)) z := by fun_prop
  exact (hinner.cpow_const hslit).div_const (υ : ℂ)

/-- Schwarz conjugate symmetry of `parabolicDispersion` on its slit-plane domain. -/
lemma parabolicDispersion_star (υ a₁ a₂ τ : ℝ) {z : ℂ}
    (hslit : z + (a₁ : ℂ) + (a₂ : ℂ) * Complex.exp (-(τ : ℂ) * z) ∈ Complex.slitPlane) :
    parabolicDispersion υ a₁ a₂ τ (star z) = star (parabolicDispersion υ a₁ a₂ τ z) := by
  rw [parabolicDispersion_apply, parabolicDispersion_apply]
  have harg : star z + (a₁ : ℂ) + (a₂ : ℂ) * Complex.exp (-(τ : ℂ) * star z) =
      star (z + (a₁ : ℂ) + (a₂ : ℂ) * Complex.exp (-(τ : ℂ) * z)) := by
    change starRingEnd ℂ z + ↑a₁ + ↑a₂ * Complex.exp (-↑τ * starRingEnd ℂ z) =
      starRingEnd ℂ (z + ↑a₁ + ↑a₂ * Complex.exp (-↑τ * z)); simp [← Complex.exp_conj]
  rw [harg, ← Complex.star_cpow_half hslit]
  change _ / (υ : ℂ) = starRingEnd ℂ (_ / (υ : ℂ)); simp

/-- Complex dispersion relation $\omega(z) = \frac{z}{c} \bigl(1 - \frac{\lambda e^{-\tau z}}{z^2}
\bigr)^{1/2}$ for the hyperbolic wave PDE with time delay. -/
noncomputable def hyperbolicDispersion (c lam τ : ℝ) (z : ℂ) : ℂ :=
  (z / (c : ℂ)) * (1 - (lam : ℂ) * Complex.exp (-(τ : ℂ) * z) / z ^ 2) ^ ((1 : ℂ) / 2)
/-- Function-level unfolding of `hyperbolicDispersion`. -/
lemma hyperbolicDispersion_def (c lam τ : ℝ) :
    hyperbolicDispersion c lam τ = fun z : ℂ ↦
      (z / (c : ℂ)) * (1 - (lam : ℂ) * Complex.exp (-(τ : ℂ) * z) / z ^ 2) ^ ((1 : ℂ) / 2) := by
  rfl
/-- Evaluates `hyperbolicDispersion` at $z$. -/
@[simp, grind =] lemma hyperbolicDispersion_apply (c lam τ : ℝ) (z : ℂ) :
    hyperbolicDispersion c lam τ z =
      (z / (c : ℂ)) * (1 - (lam : ℂ) * Complex.exp (-(τ : ℂ) * z) / z ^ 2) ^ ((1 : ℂ) / 2) := by
  rfl

/-- Algebraic squaring identity $c^2 \omega(z)^2 = z^2 - \lambda e^{-\tau z}$ for
`hyperbolicDispersion`. -/
theorem hyperbolicDispersion_sq {c : ℝ} (hc : c ≠ 0) (lam τ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    (c : ℂ) ^ 2 * hyperbolicDispersion c lam τ z ^ 2 =
      z ^ 2 - (lam : ℂ) * Complex.exp (-(τ : ℂ) * z) := by
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  rw [hyperbolicDispersion_apply, mul_pow, Complex.cpow_half_sq]; field_simp [hcc, hz2]

/-- Complex differentiability of `hyperbolicDispersion` at $z \ne 0$ on its slit-plane domain. -/
lemma differentiableAt_hyperbolicDispersion (c lam τ : ℝ) {z : ℂ} (hz : z ≠ 0)
    (hslit : 1 - (lam : ℂ) * Complex.exp (-(τ : ℂ) * z) / z ^ 2 ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (hyperbolicDispersion c lam τ) z := by
  rw [hyperbolicDispersion_def]
  have hnum : DifferentiableAt ℂ (fun w : ℂ ↦ (lam : ℂ) * Complex.exp (-(τ : ℂ) * w)) z := by
    fun_prop
  have h2 : DifferentiableAt ℂ
      (fun w : ℂ ↦ 1 - (lam : ℂ) * Complex.exp (-(τ : ℂ) * w) / w ^ 2) z :=
    (differentiableAt_const (1 : ℂ)).sub (hnum.div (differentiableAt_id.pow 2) (pow_ne_zero 2 hz))
  exact (differentiableAt_id.div_const (c : ℂ)).mul (h2.cpow_const hslit)

/-- Schwarz conjugate symmetry of `hyperbolicDispersion` on its slit-plane domain. -/
lemma hyperbolicDispersion_star (c lam τ : ℝ) {z : ℂ}
    (hslit : 1 - (lam : ℂ) * Complex.exp (-(τ : ℂ) * z) / z ^ 2 ∈ Complex.slitPlane) :
    hyperbolicDispersion c lam τ (star z) = star (hyperbolicDispersion c lam τ z) := by
  rw [hyperbolicDispersion_apply, hyperbolicDispersion_apply]
  have harg : 1 - (lam : ℂ) * Complex.exp (-(τ : ℂ) * star z) / (star z) ^ 2 =
      star (1 - (lam : ℂ) * Complex.exp (-(τ : ℂ) * z) / z ^ 2) := by
    change 1 - ↑lam * Complex.exp (-↑τ * starRingEnd ℂ z) / (starRingEnd ℂ z) ^ 2 =
      starRingEnd ℂ (1 - ↑lam * Complex.exp (-↑τ * z) / z ^ 2); simp [← Complex.exp_conj]
  rw [harg, ← Complex.star_cpow_half hslit]
  change (starRingEnd ℂ z / ↑c) * starRingEnd ℂ _ = starRingEnd ℂ ((z / ↑c) * _); simp

/-- Complex dispersion relation $\alpha(z) = \frac{1}{\mu} \bigl(\frac{z - r - d e^{-\tau z}}
{1 + c^2 e^{-\tau z}}\bigr)^{1/2}$ for the neutral PDE with time delay. -/
noncomputable def neutralDispersion (μ c r d τ : ℝ) (z : ℂ) : ℂ :=
  ((z - (r : ℂ) - (d : ℂ) * Complex.exp (-(τ : ℂ) * z)) /
    (1 + (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * z))) ^ ((1 : ℂ) / 2) / (μ : ℂ)
/-- Function-level unfolding of `neutralDispersion`. -/
lemma neutralDispersion_def (μ c r d τ : ℝ) :
    neutralDispersion μ c r d τ = fun z : ℂ ↦
      ((z - (r : ℂ) - (d : ℂ) * Complex.exp (-(τ : ℂ) * z)) /
        (1 + (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * z))) ^ ((1 : ℂ) / 2) / (μ : ℂ) := by rfl
/-- Evaluates `neutralDispersion` at $z$. -/
@[simp, grind =] lemma neutralDispersion_apply (μ c r d τ : ℝ) (z : ℂ) :
    neutralDispersion μ c r d τ z =
      ((z - (r : ℂ) - (d : ℂ) * Complex.exp (-(τ : ℂ) * z)) /
        (1 + (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * z))) ^ ((1 : ℂ) / 2) / (μ : ℂ) := by rfl

/-- Algebraic squaring identity $\mu^2 (1 + c^2 e^{-\tau z}) \alpha(z)^2 = z - r - d e^{-\tau z}$
for `neutralDispersion`. -/
theorem neutralDispersion_sq {μ : ℝ} (hμ : μ ≠ 0) (c r d τ : ℝ) {z : ℂ}
    (hden : 1 + (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * z) ≠ 0) :
    (μ : ℂ) ^ 2 * (1 + (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * z)) *
        neutralDispersion μ c r d τ z ^ 2 =
      z - (r : ℂ) - (d : ℂ) * Complex.exp (-(τ : ℂ) * z) := by
  have hμc : (μ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hμ)
  rw [neutralDispersion_apply, div_pow, Complex.cpow_half_sq, div_div, mul_comm _ ((μ : ℂ) ^ 2),
    mul_div_cancel₀ _ (mul_ne_zero hμc hden)]

/-- Strict positivity of $\mathrm{Re}(\alpha(z))$ for `neutralDispersion` when $\mu > 0$. -/
lemma re_neutralDispersion_pos {μ : ℝ} (hμ : 0 < μ) {c r d τ : ℝ} {z : ℂ}
    (hslit : (z - (r : ℂ) - (d : ℂ) * Complex.exp (-(τ : ℂ) * z)) /
      (1 + (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * z)) ∈ Complex.slitPlane) :
    0 < (neutralDispersion μ c r d τ z).re := by
  rw [neutralDispersion_apply, Complex.div_ofReal_re]
  exact div_pos (Complex.re_cpow_half_pos hslit) hμ

/-- Complex differentiability of `neutralDispersion` on its slit-plane domain. -/
lemma differentiableAt_neutralDispersion (μ c r d τ : ℝ) {z : ℂ}
    (hden : 1 + (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * z) ≠ 0)
    (hslit : (z - (r : ℂ) - (d : ℂ) * Complex.exp (-(τ : ℂ) * z)) /
      (1 + (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * z)) ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (neutralDispersion μ c r d τ) z := by
  rw [neutralDispersion_def]
  have hnum : DifferentiableAt ℂ
      (fun w : ℂ ↦ w - (r : ℂ) - (d : ℂ) * Complex.exp (-(τ : ℂ) * w)) z := by fun_prop
  have hden_diff : DifferentiableAt ℂ
      (fun w : ℂ ↦ 1 + (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * w)) z := by fun_prop
  exact ((hnum.div hden_diff hden).cpow_const hslit).div_const (μ : ℂ)

/-- Schwarz conjugate symmetry of `neutralDispersion` on its slit-plane domain. -/
lemma neutralDispersion_star (μ c r d τ : ℝ) {z : ℂ}
    (hslit : (z - (r : ℂ) - (d : ℂ) * Complex.exp (-(τ : ℂ) * z)) /
      (1 + (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * z)) ∈ Complex.slitPlane) :
    neutralDispersion μ c r d τ (star z) = star (neutralDispersion μ c r d τ z) := by
  rw [neutralDispersion_apply, neutralDispersion_apply]
  have harg : (star z - (r : ℂ) - (d : ℂ) * Complex.exp (-(τ : ℂ) * star z)) /
        (1 + (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * star z)) =
      star ((z - (r : ℂ) - (d : ℂ) * Complex.exp (-(τ : ℂ) * z)) /
        (1 + (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * z))) := by
    change (starRingEnd ℂ z - ↑r - ↑d * Complex.exp (-↑τ * starRingEnd ℂ z)) /
        (1 + ↑c ^ 2 * Complex.exp (-↑τ * starRingEnd ℂ z)) =
      starRingEnd ℂ ((z - ↑r - ↑d * Complex.exp (-↑τ * z)) /
        (1 + ↑c ^ 2 * Complex.exp (-↑τ * z))); simp [← Complex.exp_conj]
  rw [harg, ← Complex.star_cpow_half hslit]
  change _ / (μ : ℂ) = starRingEnd ℂ (_ / (μ : ℂ)); simp

/-! ### 5. Lerch Laplace uniqueness bridge -/

/-- Pointwise time-domain scaling recovery via Lerch Laplace uniqueness: if $h_k$ and $h_0$ are
continuous on $(0, \infty)$, $e^{-s_0 t} h_k(t)$ and $e^{-s_0 t} h_0(t)$ are integrable on
$(0, \infty)$, and $\int_0^\infty e^{-s t} h_k(t)\,dt = \rho^k \int_0^\infty e^{-s t} h_0(t)\,dt$
for every $s \ge s_0$, then $h_k(t) = \rho^k h_0(t)$ for all $t > 0$. -/
theorem eq_pow_mul_of_laplace_eq {h_k h_0 : ℝ → ℝ} {s₀ ρ : ℝ} {k : ℕ}
    (hk_cont : ContinuousOn h_k (Ioi 0)) (h0_cont : ContinuousOn h_0 (Ioi 0))
    (hk_int : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * h_k t) (Ioi 0))
    (h0_int : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * h_0 t) (Ioi 0))
    (hlap : ∀ s ≥ s₀,
      (∫ t in Ioi 0, Real.exp (-(s * t)) * h_k t) =
        ρ ^ k * (∫ t in Ioi 0, Real.exp (-(s * t)) * h_0 t)) :
    ∀ t ∈ Ioi (0 : ℝ), h_k t = ρ ^ k * h_0 t := by
  have hg_cont : ContinuousOn (fun t ↦ ρ ^ k * h_0 t) (Ioi 0) := continuousOn_const.mul h0_cont
  have hg_int : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * (ρ ^ k * h_0 t)) (Ioi 0) :=
    IntegrableOn.congr_fun (h0_int.const_mul (ρ ^ k)) (fun _ _ ↦ by ring) measurableSet_Ioi
  refine eq_of_laplace_eq_of_continuousOn hk_cont hg_cont hk_int hg_int (fun s hs ↦ ?_)
  have hcongr : (fun t : ℝ ↦ Real.exp (-(s * t)) * (ρ ^ k * h_0 t)) =
      fun t : ℝ ↦ ρ ^ k * (Real.exp (-(s * t)) * h_0 t) := by ext t; ring
  rw [hcongr, integral_const_mul, hlap s hs]

/-! ### 6. One-sided Mean Value Theorem boundary-derivative lemmas -/

/-- Right-hand boundary derivative via the Mean Value Theorem on $[L, \infty)$. -/
theorem hasDerivWithinAt_Ici_of_tendsto_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {L : ℝ} {d : E}
    (hcont : ContinuousWithinAt f (Ici L) L)
    (hdiff : ∀ᶠ x in 𝓝[>] L, DifferentiableAt ℝ f x)
    (htend : Tendsto (deriv f) (𝓝[>] L) (𝓝 d)) :
    HasDerivWithinAt f d (Ici L) L := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hev : ∀ᶠ u in 𝓝[>] L, DifferentiableAt ℝ f u ∧ ‖deriv f u - d‖ ≤ ε := by
    filter_upwards [hdiff, htend.eventually (Metric.closedBall_mem_nhds d hε)] with u hu₁ hu₂
    exact ⟨hu₁, mem_closedBall_iff_norm.mp hu₂⟩
  obtain ⟨U, hU_nhds, hU_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
  obtain ⟨δ, hδ_pos, hδU⟩ := Metric.mem_nhds_iff.mp hU_nhds
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds L hδ_pos), self_mem_nhdsWithin]
    with x hx_ball hx_ge
  rcases (mem_Ici.mp hx_ge).eq_or_lt with rfl | hLx
  · simp
  · have hx_lt : x < L + δ := by
      have hd : |x - L| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hx_ball
      linarith [le_abs_self (x - L)]
    let g : ℝ → E := fun u ↦ f u - (u - L) • d
    have hg_Ioo : ∀ y ∈ Ioo L x, ‖g x - g y‖ ≤ ε * ‖x - y‖ := by
      intro y hy
      have hsub_Ioo : ∀ u ∈ Icc y x, DifferentiableAt ℝ f u ∧ ‖deriv f u - d‖ ≤ ε := fun u hu ↦ by
        refine hU_sub ⟨hδU ?_, mem_Ioi.mpr (hy.1.trans_le hu.1)⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr (hy.1.trans_le hu.1))]
        linarith [hu.2]
      have hg_deriv : ∀ u ∈ Icc y x, HasDerivWithinAt g (deriv f u - d) (Icc y x) u := fun u hu ↦
        ((hsub_Ioo u hu).1.hasDerivAt.sub
          (by simpa using (((hasDerivAt_id u).sub_const L).smul_const d))).hasDerivWithinAt
      exact (convex_Icc y x).norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv
        (fun u hu ↦ (hsub_Ioo u hu).2) (left_mem_Icc.mpr hy.2.le) (right_mem_Icc.mpr hy.2.le)
    have hgt_neBot : (𝓝[>] L).NeBot := nhdsGT_neBot L
    have hg_tend : Tendsto (fun y : ℝ ↦ ‖g x - g y‖) (𝓝[>] L) (𝓝 ‖g x - g L‖) := by
      have hf_lim : Tendsto f (𝓝[>] L) (𝓝 (f L)) := hcont.mono Ioi_subset_Ici_self
      have hlin_lim : Tendsto (fun y : ℝ ↦ (y - L) • d) (𝓝[>] L) (𝓝 ((L - L) • d)) :=
        ((continuous_id.sub continuous_const).smul continuous_const).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      exact (tendsto_const_nhds.sub (hf_lim.sub hlin_lim)).norm
    have hrhs_tend : Tendsto (fun y : ℝ ↦ ε * ‖x - y‖) (𝓝[>] L) (𝓝 (ε * ‖x - L‖)) :=
      ((continuous_const.sub continuous_id).norm.const_mul ε).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hIoo_mem : Ioo L x ∈ 𝓝[>] L :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hLx))
    have hle := le_of_tendsto_of_tendsto hg_tend hrhs_tend
      (Eventually.mono hIoo_mem fun y hy ↦ hg_Ioo y ⟨hy.1, hy.2⟩)
    have hgxL : g x - g L = f x - f L - (x - L) • d := by
      simp [g, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    rwa [hgxL] at hle

/-- `derivWithin` version of `hasDerivWithinAt_Ici_of_tendsto_deriv`. -/
theorem derivWithin_Ici_of_tendsto_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {L : ℝ} {d : E}
    (hcont : ContinuousWithinAt f (Ici L) L)
    (hdiff : ∀ᶠ x in 𝓝[>] L, DifferentiableAt ℝ f x)
    (htend : Tendsto (deriv f) (𝓝[>] L) (𝓝 d)) :
    derivWithin f (Ici L) L = d :=
  (hasDerivWithinAt_Ici_of_tendsto_deriv hcont hdiff htend).derivWithin (uniqueDiffWithinAt_Ici L)

/-- Left-hand boundary derivative via the Mean Value Theorem on $(-\infty, L]$. -/
theorem hasDerivWithinAt_Iic_of_tendsto_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {L : ℝ} {d : E}
    (hcont : ContinuousWithinAt f (Iic L) L)
    (hdiff : ∀ᶠ x in 𝓝[<] L, DifferentiableAt ℝ f x)
    (htend : Tendsto (deriv f) (𝓝[<] L) (𝓝 d)) :
    HasDerivWithinAt f d (Iic L) L := by
  let φ : ℝ → E := f ∘ Neg.neg
  have hneg_tend : Tendsto (fun u : ℝ ↦ -u) (𝓝[>] (-L)) (𝓝[<] L) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun u : ℝ ↦ -u) (𝓝[>] (-L)) (𝓝 (- -L)) :=
        (continuous_neg.continuousAt (x := -L)).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [neg_neg] using h0
    · exact eventually_mem_nhdsWithin.mono fun u hu ↦ mem_Iio.mpr (by linarith [mem_Ioi.mp hu])
  have hφ_cont : ContinuousWithinAt φ (Ici (-L)) (-L) :=
    (show ContinuousWithinAt f (Iic L) (- -L) by simpa using hcont).comp
      (continuous_neg.continuousWithinAt (s := Ici (-L)) (x := -L))
      (fun u hu ↦ mem_Iic.mpr (by linarith [mem_Ici.mp hu]))
  have hφ_diff : ∀ᶠ u in 𝓝[>] (-L), DifferentiableAt ℝ φ u :=
    (hneg_tend.eventually hdiff).mono fun u hu ↦ hu.comp u differentiable_neg.differentiableAt
  have hφ_deriv_eq : deriv φ =ᶠ[𝓝[>] (-L)] fun u ↦ -deriv f (-u) := by
    refine (hneg_tend.eventually hdiff).mono fun u hu ↦ ?_
    simpa [φ] using (hu.hasDerivAt.scomp u ((hasDerivAt_id u).neg)).deriv
  have hφ_tend : Tendsto (deriv φ) (𝓝[>] (-L)) (𝓝 (-d)) :=
    ((htend.comp hneg_tend).neg).congr' hφ_deriv_eq.symm
  have hcomp := (hasDerivWithinAt_Ici_of_tendsto_deriv hφ_cont hφ_diff hφ_tend).scomp
    (x := L) (s := Iic L) (((hasDerivAt_id L).neg).hasDerivWithinAt)
    (fun x hx ↦ mem_Ici.mpr (neg_le_neg (mem_Iic.mp hx)))
  have hf_eq : (φ ∘ fun x : ℝ ↦ -x) = f := by ext x; simp [φ]
  simpa [hf_eq] using hcomp

/-- `derivWithin` version of `hasDerivWithinAt_Iic_of_tendsto_deriv`. -/
theorem derivWithin_Iic_of_tendsto_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {L : ℝ} {d : E}
    (hcont : ContinuousWithinAt f (Iic L) L)
    (hdiff : ∀ᶠ x in 𝓝[<] L, DifferentiableAt ℝ f x)
    (htend : Tendsto (deriv f) (𝓝[<] L) (𝓝 d)) :
    derivWithin f (Iic L) L = d :=
  (hasDerivWithinAt_Iic_of_tendsto_deriv hcont hdiff htend).derivWithin (uniqueDiffWithinAt_Iic L)

/-- Right-endpoint boundary derivative on `[p, q]` ($p < q$) from interior derivative limit. -/
theorem hasDerivWithinAt_Icc_right_of_tendsto_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {p q : ℝ} {d : E} (hpq : p < q)
    (hcont : ContinuousWithinAt f (Icc p q) q)
    (hdiff : ∀ᶠ x in 𝓝[<] q, DifferentiableAt ℝ f x)
    (htend : Tendsto (deriv f) (𝓝[<] q) (𝓝 d)) :
    HasDerivWithinAt f d (Icc p q) q := by
  have hIcc_mem : Icc p q ∈ 𝓝[Iic q] q := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hpq)] with x hx₁ hx₂
    exact ⟨(mem_Ioi.mp hx₂).le, mem_Iic.mp hx₁⟩
  exact (hasDerivWithinAt_Iic_of_tendsto_deriv (hcont.mono_of_mem_nhdsWithin hIcc_mem)
    hdiff htend).mono Icc_subset_Iic_self

/-- `derivWithin` version of `hasDerivWithinAt_Icc_right_of_tendsto_deriv`. -/
theorem derivWithin_Icc_right_of_tendsto_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {p q : ℝ} {d : E} (hpq : p < q)
    (hcont : ContinuousWithinAt f (Icc p q) q)
    (hdiff : ∀ᶠ x in 𝓝[<] q, DifferentiableAt ℝ f x)
    (htend : Tendsto (deriv f) (𝓝[<] q) (𝓝 d)) :
    derivWithin f (Icc p q) q = d :=
  (hasDerivWithinAt_Icc_right_of_tendsto_deriv hpq hcont hdiff htend).derivWithin
    (uniqueDiffOn_Icc hpq q (right_mem_Icc.mpr hpq.le))

/-- Left-endpoint boundary derivative on `[p, q]` ($p < q$) from interior derivative limit. -/
theorem hasDerivWithinAt_Icc_left_of_tendsto_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {p q : ℝ} {d : E} (hpq : p < q)
    (hcont : ContinuousWithinAt f (Icc p q) p)
    (hdiff : ∀ᶠ x in 𝓝[>] p, DifferentiableAt ℝ f x)
    (htend : Tendsto (deriv f) (𝓝[>] p) (𝓝 d)) :
    HasDerivWithinAt f d (Icc p q) p := by
  have hIcc_mem : Icc p q ∈ 𝓝[Ici p] p := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hpq)] with x hx₁ hx₂
    exact ⟨mem_Ici.mp hx₁, (mem_Iio.mp hx₂).le⟩
  exact (hasDerivWithinAt_Ici_of_tendsto_deriv (hcont.mono_of_mem_nhdsWithin hIcc_mem)
    hdiff htend).mono Icc_subset_Ici_self

/-- `derivWithin` version of `hasDerivWithinAt_Icc_left_of_tendsto_deriv`. -/
theorem derivWithin_Icc_left_of_tendsto_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {p q : ℝ} {d : E} (hpq : p < q)
    (hcont : ContinuousWithinAt f (Icc p q) p)
    (hdiff : ∀ᶠ x in 𝓝[>] p, DifferentiableAt ℝ f x)
    (htend : Tendsto (deriv f) (𝓝[>] p) (𝓝 d)) :
    derivWithin f (Icc p q) p = d :=
  (hasDerivWithinAt_Icc_left_of_tendsto_deriv hpq hcont hdiff htend).derivWithin
    (uniqueDiffOn_Icc hpq p (left_mem_Icc.mpr hpq.le))

end Papers.arxiv_2408_11171
