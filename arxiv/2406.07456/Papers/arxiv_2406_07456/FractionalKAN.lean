module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Afzal Aghaei, "fKAN: Fractional
   Kolmogorov-Arnold Networks with trainable Jacobi basis functions", arXiv:2406.07456 (v1),
   https://arxiv.org/abs/2406.07456v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07456.JacobiProperties
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Compactness.Compact

/-!
# Fractional Kolmogorov–Arnold Networks and Fractional Jacobi Neural Blocks (`arxiv-2406.07456`)

Formalizes the activation functions, the fractional Jacobi neural block (`fJNB`), and the
single-degree and multi-degree Fractional Kolmogorov–Arnold Network (`fKAN`) architectures from
Sections 2.1–2.2 and Section 3 (Equation (1) and Figures 2–3) of Alireza Afzal Aghaei, *fKAN:
Fractional Kolmogorov-Arnold Networks with trainable Jacobi basis functions* (`arXiv:2406.07456v1`),
proved on canonical `Mathlib` and `PaperLib` carriers under standard Lean axioms.

## Main declarations

* **Activation functions**:
  - `Papers.arxiv_2406_07456.elu`, `Papers.arxiv_2406_07456.elu_def`,
    `Papers.arxiv_2406_07456.elu_of_pos`, `Papers.arxiv_2406_07456.elu_of_nonpos`,
    `Papers.arxiv_2406_07456.elu_zero`: Exponential Linear Unit activation
    $\mathrm{ELU}(\zeta;\kappa)$.
  - `Papers.arxiv_2406_07456.elu_gt_neg_of_pos`, `Papers.arxiv_2406_07456.range_elu_of_pos`:
    strict lower bound $-\kappa < \mathrm{ELU}(\zeta;\kappa)$ and exact range $(-\kappa, \infty)$
    for $\kappa > 0$.
  - `Papers.arxiv_2406_07456.continuous_elu`, `Papers.arxiv_2406_07456.hasDerivAt_elu_one`,
    `Papers.arxiv_2406_07456.contDiff_elu_one`: global continuity of $\mathrm{ELU}(\cdot;\kappa)$
    and $C^1$-smoothness with explicit derivative at $\kappa = 1$.
  - `Papers.arxiv_2406_07456.sigmoid_mem_Ioo`: strict range confinement $0 < \sigma(x) < 1$.
* **Fractional Jacobi Neural Block (`fJNB`)**:
  - `Papers.arxiv_2406_07456.fJNB`, `Papers.arxiv_2406_07456.fJNB_def`,
    `Papers.arxiv_2406_07456.fJNB_zero`, `Papers.arxiv_2406_07456.fJNB_one`: adaptive
    fractional Jacobi activation
    $\mathcal{J}_n^{(\mathrm{ELU}(\alpha,1),\mathrm{ELU}(\beta,1))}
    (\varphi_{(0,1;\sigma(\gamma))}(\sigma(\zeta)))$.
  - `Papers.arxiv_2406_07456.fJNB_exponents_gt_neg_one`,
    `Papers.arxiv_2406_07456.fJNB_order_mem_Ioo`, `Papers.arxiv_2406_07456.fJNB_arg_mem_Ioo`:
    unconditional admissibility of learned exponents, fractional order, and mapped argument.
  - `Papers.arxiv_2406_07456.contDiff_fJNB`, `Papers.arxiv_2406_07456.hasDerivAt_fJNB`:
    $C^\infty$-smoothness on $\mathbb{R}$ and closed-form analytical backpropagation derivative.
  - `Papers.arxiv_2406_07456.fJNB_eq_zero_iff`,
    `Papers.arxiv_2406_07456.fJNB_zero_set_finite_and_card_le`,
    `Papers.arxiv_2406_07456.exists_pos_and_neg_fJNB_ne_zero`: finiteness of the zero locus (at
    most $n$ roots) and non-vanishing on both $(0, \infty)$ and $(-\infty, 0)$.
  - `Papers.arxiv_2406_07456.fJNB_bounded`, `Papers.arxiv_2406_07456.not_exists_poly_eq_fJNB`:
    uniform global boundedness on $\mathbb{R}$ and non-polynomiality for every degree $n \ge 1$.
* **Single-degree and multi-degree `fKAN` layers**:
  - `Papers.arxiv_2406_07456.fkanSingleDegreeSum`,
    `Papers.arxiv_2406_07456.fkanSingleDegreeSum_def`,
    `Papers.arxiv_2406_07456.contDiff_fkanSingleDegreeSum`,
    `Papers.arxiv_2406_07456.bounded_fkanSingleDegreeSum`: inner coordinate summation layer of
    fixed degree $q$.
  - `Papers.arxiv_2406_07456.multiDegreeFKAN`, `Papers.arxiv_2406_07456.multiDegreeFKAN_def`,
    `Papers.arxiv_2406_07456.contDiff_multiDegreeFKAN`,
    `Papers.arxiv_2406_07456.bounded_multiDegreeFKAN`: multi-degree fKAN architecture summing
    degrees $q = 0, \dots, Q$, its $C^\infty$-regularity, and global boundedness.
  - `Papers.arxiv_2406_07456.jacobi_basis_spans_degree_le`: completeness of Jacobi polynomials
    $\{\mathcal{J}_q^{(\alpha',\beta')}\}_{q=0}^Q$ for polynomials of degree at most $Q$.

## Source correspondence

* `main.tex`:
  - Section 3 Sigmoid and ELU parameter constraints (`lines 325, 339–345`): `elu` through
    `sigmoid_mem_Ioo`.
  - Section 3 Equation (1) (`\label{eq:JNB}`, `lines 348–354`) and Figure 2 (`\label{fig:fJNB}`,
    `lines 368–373`): `fJNB`, `fJNB_def`, `fJNB_zero`, `fJNB_one`, `fJNB_exponents_gt_neg_one`,
    `fJNB_order_mem_Ioo`, `fJNB_arg_mem_Ioo`.
  - Section 2.3 and Section 5 smoothness, derivative, root-sparsity, boundedness, and
    non-polynomial properties (`lines 63, 73, 133, 167, 316, 356, 705`): `contDiff_fJNB`,
    `hasDerivAt_fJNB`, `fJNB_eq_zero_iff`, `fJNB_zero_set_finite_and_card_le`,
    `exists_pos_and_neg_fJNB_ne_zero`, `fJNB_bounded`, `not_exists_poly_eq_fJNB`.
  - Sections 2.1–2.2 and Section 3 single-degree and multi-degree fKAN layers (`lines 156–201,
    327–389`) and Figure 3:
    `fkanSingleDegreeSum`, `multiDegreeFKAN`, `contDiff_multiDegreeFKAN`,
    `bounded_multiDegreeFKAN`, `jacobi_basis_spans_degree_le`.

## Formalization Notes

* None in Sections 2.1–2.2 or Section 3.
-/

public section

noncomputable section

open Finset Filter Polynomial
open scoped ContDiff Topology

namespace Papers.arxiv_2406_07456

/-! ### Activation Functions: ELU and Sigmoid -/

section Activations

/-- Exponential Linear Unit activation function
$\mathrm{ELU}(\zeta; \kappa) = \zeta$ if $\zeta > 0$, and $\kappa (e^\zeta - 1)$
if $\zeta \le 0$. -/
@[expose]
def elu (κ x : ℝ) : ℝ :=
  if 0 < x then x else κ * (Real.exp x - 1)

/-- Definitional expansion of `elu`. -/
theorem elu_def (κ x : ℝ) :
    elu κ x = if 0 < x then x else κ * (Real.exp x - 1) :=
  rfl

@[simp]
theorem elu_of_pos (κ : ℝ) {x : ℝ} (hx : 0 < x) : elu κ x = x := by
  rw [elu_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
theorem elu_of_nonpos (κ : ℝ) {x : ℝ} (hx : x ≤ 0) : elu κ x = κ * (Real.exp x - 1) := by
  rw [elu_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

theorem elu_zero (κ : ℝ) : elu κ 0 = 0 := by
  simp

/-- For $\kappa > 0$, every value of $\mathrm{ELU}(\cdot; \kappa)$ satisfies
$-\kappa < \mathrm{ELU}(x; \kappa)$. -/
theorem elu_gt_neg_of_pos {κ : ℝ} (hκ : 0 < κ) (x : ℝ) : -κ < elu κ x := by
  by_cases hx : 0 < x
  · rw [elu_of_pos κ hx]
    linarith
  · rw [elu_of_nonpos κ (not_lt.mp hx)]
    have hexp : 0 < κ * Real.exp x := mul_pos hκ (Real.exp_pos x)
    linarith

/-- For $\kappa > 0$, the exact range of $\mathrm{ELU}(\cdot; \kappa)$ on $\mathbb{R}$ is
$(-\kappa, \infty)$. -/
theorem range_elu_of_pos {κ : ℝ} (hκ : 0 < κ) : Set.range (elu κ) = Set.Ioi (-κ) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact elu_gt_neg_of_pos hκ x
  · intro y hy
    rw [Set.mem_Ioi] at hy
    rcases lt_or_ge 0 y with hy_pos | hy_nonpos
    · exact ⟨y, elu_of_pos κ hy_pos⟩
    · have hnum : 0 < y + κ := by linarith
      have hdiv_pos : 0 < (y + κ) / κ := div_pos hnum hκ
      have hdiv_le : (y + κ) / κ ≤ 1 := (div_le_one hκ).mpr (by linarith)
      refine ⟨Real.log ((y + κ) / κ), ?_⟩
      rw [elu_of_nonpos κ (Real.log_nonpos hdiv_pos.le hdiv_le), Real.exp_log hdiv_pos]
      field_simp [hκ.ne']
      ring

/-- For every $\kappa \in \mathbb{R}$, $\mathrm{ELU}(\cdot; \kappa)$ is continuous on
$\mathbb{R}$. -/
theorem continuous_elu (κ : ℝ) : Continuous (elu κ) := by
  have heq : elu κ = fun x : ℝ ↦ if x ∈ Set.Ioi (0 : ℝ) then x else κ * (Real.exp x - 1) :=
    _root_.funext fun x ↦ rfl
  rw [heq]
  refine Continuous.if (fun x hx ↦ ?_) continuous_id
    (continuous_const.mul (Real.continuous_exp.sub continuous_const))
  change x ∈ frontier (Set.Ioi (0 : ℝ)) at hx
  rw [frontier_Ioi, Set.mem_singleton_iff] at hx
  subst hx
  simp

/-- At $\kappa = 1$, $\mathrm{ELU}(\cdot; 1)$ is differentiable everywhere on $\mathbb{R}$
(including at the join point $x = 0$, where both one-sided derivatives equal $1$) with derivative
$1$ for $x > 0$ and $e^x$ for $x \le 0$. -/
theorem hasDerivAt_elu_one (x : ℝ) :
    HasDerivAt (elu 1) (if 0 < x then 1 else Real.exp x) x := by
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx_neg.le)]
    have hd : HasDerivAt (fun t : ℝ ↦ 1 * (Real.exp t - 1)) (Real.exp x) x := by
      simpa using ((Real.hasDerivAt_exp x).sub_const (1 : ℝ)).const_mul (1 : ℝ)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx_neg] with t ht
    exact elu_of_nonpos 1 (le_of_lt ht)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl (0 : ℝ)), Real.exp_zero]
    have hleft : HasDerivWithinAt (elu 1) 1 (Set.Iic (0 : ℝ)) 0 := by
      have hd : HasDerivWithinAt (fun t : ℝ ↦ 1 * (Real.exp t - 1)) 1 (Set.Iic (0 : ℝ)) 0 := by
        simpa using
          (((Real.hasDerivAt_exp (0 : ℝ)).sub_const (1 : ℝ)).const_mul (1 : ℝ)).hasDerivWithinAt
      exact hd.congr (fun t ht ↦ elu_of_nonpos 1 ht) (elu_of_nonpos 1 le_rfl)
    have hright : HasDerivWithinAt (elu 1) 1 (Set.Ici (0 : ℝ)) 0 := by
      have hd : HasDerivWithinAt (fun t : ℝ ↦ t) 1 (Set.Ici (0 : ℝ)) 0 :=
        (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt
      refine hd.congr (fun t ht ↦ ?_) (elu_zero 1)
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · exact elu_zero 1
      · exact elu_of_pos 1 ht_pos
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
    exact hleft.union hright
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx_pos h]
    refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx_pos] with t ht
    exact elu_of_pos 1 ht

/-- At $\kappa = 1$, $\mathrm{ELU}(\cdot; 1)$ is continuously differentiable ($C^1$) on
$\mathbb{R}$. -/
theorem contDiff_elu_one : ContDiff ℝ 1 (elu 1) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_elu_one x).differentiableAt, ?_⟩
  have hderiv : deriv (elu 1) =
      fun x : ℝ ↦ if x ∈ Set.Ioi (0 : ℝ) then (1 : ℝ) else Real.exp x :=
    _root_.funext fun x ↦ (hasDerivAt_elu_one x).deriv
  rw [hderiv]
  refine Continuous.if (fun x hx ↦ ?_) continuous_const Real.continuous_exp
  change x ∈ frontier (Set.Ioi (0 : ℝ)) at hx
  rw [frontier_Ioi, Set.mem_singleton_iff] at hx
  subst hx
  simp

/-- The logistic sigmoid function $\sigma(x) = (1 + e^{-x})^{-1}$ maps every $x \in \mathbb{R}$
strictly into $(0, 1)$. -/
theorem sigmoid_mem_Ioo (x : ℝ) : 0 < Real.sigmoid x ∧ Real.sigmoid x < 1 :=
  ⟨Real.sigmoid_pos x, Real.sigmoid_lt_one x⟩

end Activations

/-! ### Fractional Jacobi Neural Block (`fJNB`) -/

section FractionalJacobiNeuralBlock

/-- Fractional Jacobi Neural Block (`fJNB`, Equation (1)):
$\phi_n^{(\alpha,\beta,\gamma)}(\zeta) =
\mathcal{J}_n^{(\mathrm{ELU}(\alpha,1), \mathrm{ELU}(\beta,1))}
(\varphi_{(0,1;\sigma(\gamma))}(\sigma(\zeta)))$. -/
@[expose]
def fJNB (n : ℕ) (α β γ ζ : ℝ) : ℝ :=
  shiftedFractionalJacobi (elu 1 α) (elu 1 β) 0 1 (Real.sigmoid γ) n (Real.sigmoid ζ)

/-- Definitional expansion of `fJNB`. -/
theorem fJNB_def (n : ℕ) (α β γ ζ : ℝ) :
    fJNB n α β γ ζ =
      shiftedFractionalJacobi (elu 1 α) (elu 1 β) 0 1 (Real.sigmoid γ) n (Real.sigmoid ζ) :=
  rfl

@[simp]
theorem fJNB_zero (α β γ ζ : ℝ) : fJNB 0 α β γ ζ = 1 := by
  simp [fJNB_def]

/-- Degree-$1$ evaluation of `fJNB`. -/
theorem fJNB_one (α β γ ζ : ℝ) :
    fJNB 1 α β γ ζ =
      ((elu 1 α + elu 1 β + 2) / 2) *
        fractionalIntervalMap 0 1 (Real.sigmoid γ) (Real.sigmoid ζ) +
        (elu 1 α - elu 1 β) / 2 := by
  rw [fJNB_def, shiftedFractionalJacobi_def, Polynomial.jacobiPoly_one]
  simp only [eval_add, eval_mul, eval_C, eval_X]

/-- Unconditional admissibility of the learned Jacobi parameters $\mathrm{ELU}(\alpha, 1) > -1$
and $\mathrm{ELU}(\beta, 1) > -1$ for arbitrary real weights $\alpha, \beta \in \mathbb{R}$. -/
theorem fJNB_exponents_gt_neg_one (α β : ℝ) : -1 < elu 1 α ∧ -1 < elu 1 β :=
  ⟨by simpa using elu_gt_neg_of_pos zero_lt_one α,
   by simpa using elu_gt_neg_of_pos zero_lt_one β⟩

/-- Unconditional admissibility of the learned fractional order $\sigma(\gamma) \in (0, 1)$. -/
theorem fJNB_order_mem_Ioo (γ : ℝ) : 0 < Real.sigmoid γ ∧ Real.sigmoid γ < 1 :=
  sigmoid_mem_Ioo γ

/-- Domain confinement: for all $\gamma, \zeta \in \mathbb{R}$, the mapped coordinate
$\varphi_{(0,1;\sigma(\gamma))}(\sigma(\zeta))$ lies strictly inside $(-1, 1)$. -/
theorem fJNB_arg_mem_Ioo (γ ζ : ℝ) :
    fractionalIntervalMap 0 1 (Real.sigmoid γ) (Real.sigmoid ζ) ∈ Set.Ioo (-1 : ℝ) 1 :=
  (fractionalIntervalMap_unit_bijOn_Ioo (Real.sigmoid_pos γ)).mapsTo (sigmoid_mem_Ioo ζ)

private lemma contDiff_fJNB_arg (γ : ℝ) :
    ContDiff ℝ ω (fun ζ : ℝ ↦ fractionalIntervalMap 0 1 (Real.sigmoid γ) (Real.sigmoid ζ)) := by
  have heq : (fun ζ : ℝ ↦ fractionalIntervalMap 0 1 (Real.sigmoid γ) (Real.sigmoid ζ)) =
      fun ζ : ℝ ↦ 2 * (Real.sigmoid ζ) ^ (Real.sigmoid γ) - 1 := by
    refine _root_.funext fun ζ ↦ ?_
    rw [fractionalIntervalMap_def]
    ring
  rw [heq]
  have hrpow : ContDiff ℝ ω (fun ζ : ℝ ↦ (Real.sigmoid ζ) ^ (Real.sigmoid γ)) :=
    contDiff_sigmoid.rpow_const_of_ne fun ζ ↦ (Real.sigmoid_pos ζ).ne'
  exact (contDiff_const.mul hrpow).sub contDiff_const

/-- For every degree $n \in \mathbb{N}$ and parameters $\alpha, \beta, \gamma \in \mathbb{R}$,
$\zeta \mapsto \mathrm{fJNB}_n(\alpha, \beta, \gamma, \zeta)$ is $C^\infty$-smooth on all of
$\mathbb{R}$. -/
theorem contDiff_fJNB (n : ℕ) (α β γ : ℝ) : ContDiff ℝ ω (fJNB n α β γ) := by
  have heq : fJNB n α β γ =
      (fun u : ℝ ↦ (Polynomial.jacobiPoly ℝ (elu 1 α) (elu 1 β) n).aeval u) ∘
        (fun ζ : ℝ ↦ fractionalIntervalMap 0 1 (Real.sigmoid γ) (Real.sigmoid ζ)) :=
    _root_.funext fun _ ↦ rfl
  rw [heq]
  exact ((Polynomial.jacobiPoly ℝ (elu 1 α) (elu 1 β) n).contDiff_aeval ω).comp
    (contDiff_fJNB_arg γ)

/-- Closed-form analytical derivative of $\mathrm{fJNB}_{n+1}(\alpha, \beta, \gamma, \zeta)$ with
respect to $\zeta \in \mathbb{R}$ for backpropagation. -/
theorem hasDerivAt_fJNB (n : ℕ) (α β γ ζ : ℝ) :
    HasDerivAt (fJNB (n + 1) α β γ)
      (((((n : ℝ) + elu 1 α + elu 1 β + 2) / 2) *
          (2 * Real.sigmoid γ * (Real.sigmoid ζ) ^ (Real.sigmoid γ - 1) *
            (Real.sigmoid ζ * (1 - Real.sigmoid ζ)))) *
        (Polynomial.jacobiPoly ℝ (elu 1 α + 1) (elu 1 β + 1) n).eval
          (fractionalIntervalMap 0 1 (Real.sigmoid γ) (Real.sigmoid ζ))) ζ := by
  have hsig : HasDerivAt Real.sigmoid (Real.sigmoid ζ * (1 - Real.sigmoid ζ)) ζ :=
    Real.hasDerivAt_sigmoid ζ
  have hrpow : HasDerivAt (fun t : ℝ ↦ (Real.sigmoid t) ^ (Real.sigmoid γ))
      (Real.sigmoid γ * (Real.sigmoid ζ) ^ (Real.sigmoid γ - 1) *
        (Real.sigmoid ζ * (1 - Real.sigmoid ζ))) ζ :=
    (Real.hasDerivAt_rpow_const (p := Real.sigmoid γ) (Or.inl (Real.sigmoid_pos ζ).ne')).comp
      ζ hsig
  have harg_eq : (fun t : ℝ ↦ fractionalIntervalMap 0 1 (Real.sigmoid γ) (Real.sigmoid t)) =
      fun t : ℝ ↦ 2 * (Real.sigmoid t) ^ (Real.sigmoid γ) - 1 := by
    refine _root_.funext fun t ↦ ?_
    rw [fractionalIntervalMap_def]
    ring
  have harg : HasDerivAt
      (fun t : ℝ ↦ fractionalIntervalMap 0 1 (Real.sigmoid γ) (Real.sigmoid t))
      (2 * Real.sigmoid γ * (Real.sigmoid ζ) ^ (Real.sigmoid γ - 1) *
        (Real.sigmoid ζ * (1 - Real.sigmoid ζ))) ζ := by
    rw [harg_eq]
    exact ((hrpow.const_mul 2).sub_const 1).congr_deriv (by ring)
  set P := Polynomial.jacobiPoly ℝ (elu 1 α) (elu 1 β) (n + 1)
  have hpoly := P.hasDerivAt (fractionalIntervalMap 0 1 (Real.sigmoid γ) (Real.sigmoid ζ))
  have hcomp : HasDerivAt
      (fun t : ℝ ↦ P.eval (fractionalIntervalMap 0 1 (Real.sigmoid γ) (Real.sigmoid t)))
      (P.derivative.eval (fractionalIntervalMap 0 1 (Real.sigmoid γ) (Real.sigmoid ζ)) *
        (2 * Real.sigmoid γ * (Real.sigmoid ζ) ^ (Real.sigmoid γ - 1) *
          (Real.sigmoid ζ * (1 - Real.sigmoid ζ)))) ζ :=
    HasDerivAt.comp (h₂ := fun u : ℝ ↦ P.eval u) ζ hpoly harg
  have hfun : fJNB (n + 1) α β γ =
      fun t : ℝ ↦ P.eval (fractionalIntervalMap 0 1 (Real.sigmoid γ) (Real.sigmoid t)) :=
    _root_.funext fun _ ↦ rfl
  rw [hfun]
  refine hcomp.congr_deriv ?_
  dsimp only [P]
  rw [Polynomial.derivative_jacobiPoly_succ, eval_mul, eval_C]
  ring

/-- Zero-locus characterization of `fJNB`. -/
theorem fJNB_eq_zero_iff (n : ℕ) (α β γ ζ : ℝ) :
    fJNB n α β γ ζ = 0 ↔
      (Polynomial.jacobiPoly ℝ (elu 1 α) (elu 1 β) n).eval
        (fractionalIntervalMap 0 1 (Real.sigmoid γ) (Real.sigmoid ζ)) = 0 :=
  Iff.rfl

private lemma injective_fJNB_arg (γ : ℝ) :
    Function.Injective
      (fun ζ : ℝ ↦ fractionalIntervalMap 0 1 (Real.sigmoid γ) (Real.sigmoid ζ)) := by
  intro ζ₁ ζ₂ h
  have hinj := (fractionalIntervalMap_unit_bijOn_Ioo (Real.sigmoid_pos γ)).injOn
  exact Real.sigmoid_injective (hinj (sigmoid_mem_Ioo ζ₁) (sigmoid_mem_Ioo ζ₂) h)

/-- Absence of ReLU-style dead regions: for every degree $n \in \mathbb{N}$ and parameters
$\alpha, \beta, \gamma \in \mathbb{R}$, the zero set $\{\zeta \in \mathbb{R} \mid
\mathrm{fJNB}_n(\alpha, \beta, \gamma, \zeta) = 0\}$ is finite and has cardinality at most $n$. -/
theorem fJNB_zero_set_finite_and_card_le (n : ℕ) (α β γ : ℝ) :
    {ζ : ℝ | fJNB n α β γ ζ = 0}.Finite ∧ {ζ : ℝ | fJNB n α β γ ζ = 0}.ncard ≤ n := by
  have hα : -1 < elu 1 α := (fJNB_exponents_gt_neg_one α β).1
  have hβ : -1 < elu 1 β := (fJNB_exponents_gt_neg_one α β).2
  set P := Polynomial.jacobiPoly ℝ (elu 1 α) (elu 1 β) n
  set φ : ℝ → ℝ := fun ζ ↦ fractionalIntervalMap 0 1 (Real.sigmoid γ) (Real.sigmoid ζ)
  have hP_ne : P ≠ 0 := Polynomial.jacobiPoly_ne_zero_of_gt_neg_one hα (elu 1 β) n
  have hsub : {ζ : ℝ | fJNB n α β γ ζ = 0} ⊆ φ ⁻¹' (P.roots.toFinset : Set ℝ) := by
    intro ζ hζ
    rw [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    exact (fJNB_eq_zero_iff n α β γ ζ).mp hζ
  have hpre_fin : (φ ⁻¹' (P.roots.toFinset : Set ℝ)).Finite :=
    (Finset.finite_toSet _).preimage (Set.injOn_of_injective (injective_fJNB_arg γ))
  have hfin : {ζ : ℝ | fJNB n α β γ ζ = 0}.Finite := hpre_fin.subset hsub
  refine ⟨hfin, ?_⟩
  have himg_sub : φ '' {ζ : ℝ | fJNB n α β γ ζ = 0} ⊆ (P.roots.toFinset : Set ℝ) :=
    Set.image_subset_iff.mpr hsub
  calc {ζ : ℝ | fJNB n α β γ ζ = 0}.ncard
      = (φ '' {ζ : ℝ | fJNB n α β γ ζ = 0}).ncard :=
        (Set.ncard_image_of_injective _ (injective_fJNB_arg γ)).symm
    _ ≤ (P.roots.toFinset : Set ℝ).ncard :=
        Set.ncard_le_ncard himg_sub (Finset.finite_toSet _)
    _ = P.roots.toFinset.card := Set.ncard_coe_finset _
    _ = n := Polynomial.card_roots_toFinset_jacobiPoly hα hβ n

/-- Active response on both positive and negative inputs: for every $n \in \mathbb{N}$ and
$\alpha, \beta, \gamma \in \mathbb{R}$, there exist $\zeta_+ > 0$ and $\zeta_- < 0$ at which
$\mathrm{fJNB}_n(\alpha, \beta, \gamma, \cdot)$ is nonzero. -/
theorem exists_pos_and_neg_fJNB_ne_zero (n : ℕ) (α β γ : ℝ) :
    (∃ ζ > 0, fJNB n α β γ ζ ≠ 0) ∧ (∃ ζ < 0, fJNB n α β γ ζ ≠ 0) := by
  have hfin : {ζ : ℝ | fJNB n α β γ ζ = 0}.Finite :=
    (fJNB_zero_set_finite_and_card_le n α β γ).1
  refine ⟨?_, ?_⟩
  · rcases ((Set.Ioi_infinite (0 : ℝ)).sdiff hfin).nonempty with ⟨ζ, hζ⟩
    exact ⟨ζ, hζ.1, hζ.2⟩
  · rcases ((Set.Iio_infinite (0 : ℝ)).sdiff hfin).nonempty with ⟨ζ, hζ⟩
    exact ⟨ζ, hζ.1, hζ.2⟩

/-- Global boundedness of `fJNB`: for all $n \in \mathbb{N}$ and $\alpha, \beta, \gamma \in
\mathbb{R}$, there exists $M \ge 0$ such that $|\mathrm{fJNB}_n(\alpha, \beta, \gamma, \zeta)| \le
M$ for all $\zeta \in \mathbb{R}$. -/
theorem fJNB_bounded (n : ℕ) (α β γ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ζ : ℝ, |fJNB n α β γ ζ| ≤ M := by
  set P := Polynomial.jacobiPoly ℝ (elu 1 α) (elu 1 β) n
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  rcases isCompact_Icc.exists_isMaxOn hne P.continuous.abs.continuousOn with ⟨u₀, _, hu₀⟩
  refine ⟨max |P.eval u₀| 0, le_max_right _ _, fun ζ ↦ ?_⟩
  have hu : fractionalIntervalMap 0 1 (Real.sigmoid γ) (Real.sigmoid ζ) ∈ Set.Icc (-1 : ℝ) 1 :=
    Set.Ioo_subset_Icc_self (fJNB_arg_mem_Ioo γ ζ)
  exact (hu₀ hu).trans (le_max_left _ _)

/-- Non-polynomiality of `fJNB`: for every degree $n \ge 1$ and parameters $\alpha, \beta, \gamma
\in \mathbb{R}$, there is no polynomial $P \in \mathbb{R}[X]$ agreeing with
$\mathrm{fJNB}_n(\alpha, \beta, \gamma, \cdot)$ on $\mathbb{R}$. -/
theorem not_exists_poly_eq_fJNB {n : ℕ} (hn : 1 ≤ n) (α β γ : ℝ) :
    ¬ ∃ P : ℝ[X], ∀ ζ : ℝ, P.eval ζ = fJNB n α β γ ζ := by
  rintro ⟨P, hP⟩
  rcases fJNB_bounded n α β γ with ⟨M, _, hM⟩
  have hdeg_le : P.degree ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have hnorm : Tendsto (fun ζ : ℝ ↦ ‖ζ‖) atTop atTop := by
      simpa only [Real.norm_eq_abs] using tendsto_abs_atTop_atTop
    have htend : Tendsto (fun ζ : ℝ ↦ ‖P.eval ζ‖) atTop atTop :=
      P.tendsto_norm_atTop hgt hnorm
    rcases (Filter.tendsto_atTop.mp htend (M + 1)).exists with ⟨ζ, hζ⟩
    rw [Real.norm_eq_abs, hP ζ] at hζ
    linarith [hM ζ]
  have hP_const : P = Polynomial.C (P.coeff 0) :=
    Polynomial.eq_C_of_natDegree_le_zero (Polynomial.natDegree_le_of_degree_le hdeg_le)
  have hconst : ∀ ζ : ℝ, fJNB n α β γ ζ = P.coeff 0 := by
    intro ζ
    rw [← hP ζ, hP_const, eval_C, Polynomial.coeff_C_zero]
  have hα : -1 < elu 1 α := (fJNB_exponents_gt_neg_one α β).1
  have hβ : -1 < elu 1 β := (fJNB_exponents_gt_neg_one α β).2
  rcases exists_strictMono_roots_shiftedFractionalJacobi_unit hα hβ (Real.sigmoid_pos γ) n with
    ⟨z, _, hz⟩
  have hz₀ := hz ⟨0, hn⟩
  have hz₀_range : z ⟨0, hn⟩ ∈ Set.range Real.sigmoid := by
    rw [Real.range_sigmoid]
    exact hz₀.1
  rcases hz₀_range with ⟨ζ₀, hζ₀⟩
  have hzero : P.coeff 0 = 0 := by
    rw [← hconst ζ₀, fJNB_def, hζ₀]
    exact hz₀.2
  rcases (exists_pos_and_neg_fJNB_ne_zero n α β γ).1 with ⟨ζ₁, _, hζ₁⟩
  exact hζ₁ (by rw [hconst ζ₁, hzero])

end FractionalJacobiNeuralBlock

/-! ### Single-Degree and Multi-Degree `fKAN` Layers -/

section FractionalKANLayers

/-- Single-degree `fKAN` inner coordinate summation layer of fixed degree $q$:
$\sum_{p=1}^d \phi_{p,q}(\zeta_p)$. -/
@[expose]
def fkanSingleDegreeSum {d : ℕ} (q : ℕ) (α β γ ζ : Fin d → ℝ) : ℝ :=
  ∑ p : Fin d, fJNB q (α p) (β p) (γ p) (ζ p)

/-- Definitional expansion of `fkanSingleDegreeSum`. -/
theorem fkanSingleDegreeSum_def {d : ℕ} (q : ℕ) (α β γ ζ : Fin d → ℝ) :
    fkanSingleDegreeSum q α β γ ζ = ∑ p : Fin d, fJNB q (α p) (β p) (γ p) (ζ p) :=
  rfl

@[simp]
theorem fkanSingleDegreeSum_zero_dim (q : ℕ) (α β γ ζ : Fin 0 → ℝ) :
    fkanSingleDegreeSum q α β γ ζ = 0 := by
  simp [fkanSingleDegreeSum_def]

@[simp]
theorem fkanSingleDegreeSum_degree_zero {d : ℕ} (α β γ ζ : Fin d → ℝ) :
    fkanSingleDegreeSum 0 α β γ ζ = (d : ℝ) := by
  simp [fkanSingleDegreeSum_def]

/-- Smoothness ($C^\infty$) of the single-degree `fKAN` coordinate summation layer on
$\mathbb{R}^d$. -/
theorem contDiff_fkanSingleDegreeSum {d : ℕ} (q : ℕ) (α β γ : Fin d → ℝ) :
    ContDiff ℝ ω (fkanSingleDegreeSum q α β γ) := by
  have heq : fkanSingleDegreeSum q α β γ =
      fun ζ : Fin d → ℝ ↦ ∑ p : Fin d, fJNB q (α p) (β p) (γ p) (ζ p) :=
    _root_.funext fun _ ↦ rfl
  rw [heq]
  exact ContDiff.sum fun p _ ↦
    (contDiff_fJNB q (α p) (β p) (γ p)).comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) p)

/-- Global boundedness of the single-degree `fKAN` coordinate summation layer on $\mathbb{R}^d$. -/
theorem bounded_fkanSingleDegreeSum {d : ℕ} (q : ℕ) (α β γ : Fin d → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ζ : Fin d → ℝ, |fkanSingleDegreeSum q α β γ ζ| ≤ M := by
  choose B hB_nonneg hB using fun p : Fin d ↦ fJNB_bounded q (α p) (β p) (γ p)
  refine ⟨∑ p : Fin d, B p, Finset.sum_nonneg fun p _ ↦ hB_nonneg p, fun ζ ↦ ?_⟩
  rw [fkanSingleDegreeSum_def]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun p _ ↦ hB p (ζ p))

/-- Multi-degree `fKAN` layer summing degree-$q$ blocks for $q = 0, \dots, Q$:
$\hat{\chi}(\boldsymbol{\zeta}) =
\sum_{q=0}^Q \Phi_q\bigl(\sum_{p=1}^d \phi_{q,p}(\zeta_p)\bigr)$. -/
@[expose]
def multiDegreeFKAN {d : ℕ} (Q : ℕ) (Φ : Fin (Q + 1) → ℝ → ℝ)
    (α β γ : Fin (Q + 1) → Fin d → ℝ) (ζ : Fin d → ℝ) : ℝ :=
  ∑ q : Fin (Q + 1), Φ q (fkanSingleDegreeSum q.1 (α q) (β q) (γ q) ζ)

/-- Definitional expansion of `multiDegreeFKAN`. -/
theorem multiDegreeFKAN_def {d : ℕ} (Q : ℕ) (Φ : Fin (Q + 1) → ℝ → ℝ)
    (α β γ : Fin (Q + 1) → Fin d → ℝ) (ζ : Fin d → ℝ) :
    multiDegreeFKAN Q Φ α β γ ζ =
      ∑ q : Fin (Q + 1), Φ q (fkanSingleDegreeSum q.1 (α q) (β q) (γ q) ζ) :=
  rfl

/-- Smoothness ($C^\infty$) of a multi-degree `fKAN` layer when every outer activation $\Phi_q$ is
$C^\infty$-smooth. -/
theorem contDiff_multiDegreeFKAN {d : ℕ} (Q : ℕ) {Φ : Fin (Q + 1) → ℝ → ℝ}
    (hΦ : ∀ q : Fin (Q + 1), ContDiff ℝ ω (Φ q))
    (α β γ : Fin (Q + 1) → Fin d → ℝ) :
    ContDiff ℝ ω (multiDegreeFKAN Q Φ α β γ) := by
  have heq : multiDegreeFKAN Q Φ α β γ =
      fun ζ : Fin d → ℝ ↦
        ∑ q : Fin (Q + 1), Φ q (fkanSingleDegreeSum q.1 (α q) (β q) (γ q) ζ) :=
    _root_.funext fun _ ↦ rfl
  rw [heq]
  exact ContDiff.sum fun q _ ↦
    (hΦ q).comp (contDiff_fkanSingleDegreeSum q.1 (α q) (β q) (γ q))

/-- Global boundedness of a multi-degree `fKAN` layer on $\mathbb{R}^d$ whenever each outer
function $\Phi_q : \mathbb{R} \to \mathbb{R}$ is continuous. -/
theorem bounded_multiDegreeFKAN {d : ℕ} (Q : ℕ) {Φ : Fin (Q + 1) → ℝ → ℝ}
    (hΦ : ∀ q : Fin (Q + 1), Continuous (Φ q))
    (α β γ : Fin (Q + 1) → Fin d → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ζ : Fin d → ℝ, |multiDegreeFKAN Q Φ α β γ ζ| ≤ M := by
  have hbound : ∀ q : Fin (Q + 1),
      ∃ B : ℝ, 0 ≤ B ∧ ∀ ζ : Fin d → ℝ,
        |Φ q (fkanSingleDegreeSum q.1 (α q) (β q) (γ q) ζ)| ≤ B := by
    intro q
    rcases bounded_fkanSingleDegreeSum q.1 (α q) (β q) (γ q) with ⟨M_q, hM_q_nonneg, hM_q⟩
    have hne : (Set.Icc (-M_q) M_q).Nonempty := Set.nonempty_Icc.mpr (by linarith)
    rcases isCompact_Icc.exists_isMaxOn hne (hΦ q).abs.continuousOn with ⟨y₀, _, hy₀⟩
    refine ⟨max |Φ q y₀| 0, le_max_right _ _, fun ζ ↦ ?_⟩
    have hy : fkanSingleDegreeSum q.1 (α q) (β q) (γ q) ζ ∈ Set.Icc (-M_q) M_q :=
      abs_le.mp (hM_q ζ)
    exact (hy₀ hy).trans (le_max_left _ _)
  choose B hB_nonneg hB using hbound
  refine ⟨∑ q : Fin (Q + 1), B q, Finset.sum_nonneg fun q _ ↦ hB_nonneg q, fun ζ ↦ ?_⟩
  rw [multiDegreeFKAN_def]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun q _ ↦ hB q ζ)

/-- Degree-$Q$ polynomial spanning property: for $\alpha', \beta' > -1$, every real polynomial
$P \in \mathbb{R}[X]$ with $\deg(P) \le Q$ is a linear combination of the Jacobi polynomials
$\mathcal{J}_0^{(\alpha',\beta')}, \dots, \mathcal{J}_Q^{(\alpha',\beta')}$. -/
theorem jacobi_basis_spans_degree_le {α' β' : ℝ} (hα' : -1 < α') (hβ' : -1 < β') :
    ∀ {Q : ℕ} {P : ℝ[X]}, P.natDegree ≤ Q →
      ∃ c : ℕ → ℝ, P = ∑ q ∈ Finset.range (Q + 1), c q • Polynomial.jacobiPoly ℝ α' β' q
  | 0, P, hP => by
    refine ⟨fun _ ↦ P.coeff 0, ?_⟩
    rw [Finset.range_one, Finset.sum_singleton, Polynomial.jacobiPoly_zero,
      Algebra.smul_def, mul_one]
    exact Polynomial.eq_C_of_natDegree_le_zero hP
  | k + 1, P, hP => by
    set J := Polynomial.jacobiPoly ℝ α' β' (k + 1)
    have hJ_deg : J.natDegree = k + 1 :=
      Polynomial.natDegree_jacobiPoly_of_gt_neg_one hα' hβ' (k + 1)
    have hJ_coeff : J.coeff (k + 1) ≠ 0 :=
      Polynomial.coeff_jacobiPoly_self_ne_zero α' β' (k + 1) fun d _ ↦ by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) k]
    set a : ℝ := P.coeff (k + 1) / J.coeff (k + 1)
    set P' : ℝ[X] := P - a • J
    have hP'_deg : P'.natDegree ≤ k := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      dsimp only [P']
      rw [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hgt
      · dsimp only [a]
        rw [div_mul_cancel₀ _ hJ_coeff, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP.trans_lt hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hJ_deg.le.trans_lt hgt),
          mul_zero, sub_zero]
    rcases jacobi_basis_spans_degree_le hα' hβ' hP'_deg with ⟨c', hc'⟩
    refine ⟨fun q ↦ if q = k + 1 then a else c' q, ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hsum : (∑ q ∈ Finset.range (k + 1),
        (if q = k + 1 then a else c' q) • Polynomial.jacobiPoly ℝ α' β' q) =
        ∑ q ∈ Finset.range (k + 1), c' q • Polynomial.jacobiPoly ℝ α' β' q := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_range.mp hq).ne]
    rw [hsum, ← hc']
    dsimp only [P']
    abel

end FractionalKANLayers

end Papers.arxiv_2406_07456
