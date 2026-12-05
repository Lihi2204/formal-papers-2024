module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manoj Kumar Yadav, Chirala Satyanarayana, A. Sreedhar, "Comparative study on higher order compact
RBF-FD formulas with Gaussian and Multiquadric radial functions", arXiv:2412.10036 (v1),
https://arxiv.org/abs/2412.10036v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2412_10036.FirstDeriv
public import Papers.arxiv_2412_10036.SecondDeriv
public import Papers.arxiv_2412_10036.Laplacian2D
public import Papers.arxiv_2412_10036.Laplacian2DHighOrder

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6: Optimal Shape Parameter Selection via Leading-Order LTE Polynomials

This module formalizes Section 6 (`\label{Optimal_shape_parameter}`, Equations 20–23, lines
776–854) of Yadav, Satyanarayana, and Sreedhar (`arXiv:2412.10036v1`):

1. **Bayona–Satyanarayana optimal shape parameter predicate (`IsOptimalShapeParam`)**:
   $\varepsilon^* > 0$ such that $z_c = (\varepsilon^*)^2$ is either a positive root of the
   leading-order LTE polynomial $P_n(z)$ or a global minimizer of $P_n(z)$ (Eq. 20), together
   with root and quadratic-vertex existence theorems.
2. **Order-6 first-derivative RBF-HFD on $u_1(x) = \sin(x^2)$ at $x_0 = 2/5$**:
   exact derivatives up to order 7, `lteD1Ord6_testFunU1_isBigO`,
   `paper_sec6_d1_ord6_poly_scale_discrepancy` (`1/1260` vs printed `1/120` and omitted prefactor),
   and intermediate-value root bracketing `polySec6D1Ord6U1_roots_and_opt` ($\varepsilon^* \in
   (3/10, 1/2)$, around $0.4004$).
3. **Order-6 second-derivative RBF-HFD on $u_1(x) = \sin(x^2)$ at $x_0 = 2/5$**:
   exact derivatives up to order 8, `lteD2Ord6_testFunU1_isBigO`,
   `paper_sec6_d2_ord6_coeff_discrepancy` (printed `2560, 1260` multipliers vs exact
   `2520, 756`), and root bracketing `polySec6D2Ord6U1_roots_and_opt` ($\varepsilon^* \in
   (1/2, 2/3)$, around $0.5905$).
4. **Order-4 2D-Laplacian RBF-HFD on $u_4(x, y)$ at $(1/4, 1/4)$**:
   exact partial derivatives up to order 6, `lteLap4_testFunU4_isBigO`, exact quadratic
   coefficients matching Eq. 22, and root bracketing
   `polySec6Lap4U4_roots_and_opt` ($\varepsilon^* \in (7/4, 2)$, around $1.8273$).
5. **Order-4 2D-Laplacian RBF-HFD on $u_5(x, y)$ at $(0, 0)$**:
   exact partial derivatives up to order 6, `lteLap4_testFunU5_isBigO`,
   `paper_sec6_lap4_u5_coeff_swap_discrepancy` ($a_0$ and $a_2$ swapped in lines 827–829 while
   line 833 computes the exact vertex $z^* = 422828375/4406253744$), positivity
   `polySec6Lap4U5_pos` (complex roots), and global-minimum optimality
   `polySec6Lap4U5_global_min_opt` ($\varepsilon^* \approx 0.30978$).

## Main declarations

* `Papers.arxiv_2412_10036.IsOptimalShapeParam`,
  `Papers.arxiv_2412_10036.isOptimalShapeParam_of_root`,
  `Papers.arxiv_2412_10036.isOptimalShapeParam_of_quad_vertex`
* `Papers.arxiv_2412_10036.polySec6D1Ord6U1`,
  `Papers.arxiv_2412_10036.lteD1Ord6_testFunU1_isBigO`,
  `Papers.arxiv_2412_10036.paper_sec6_d1_ord6_poly_scale_discrepancy`,
  `Papers.arxiv_2412_10036.polySec6D1Ord6U1_roots_and_opt`
* `Papers.arxiv_2412_10036.polySec6D2Ord6U1`,
  `Papers.arxiv_2412_10036.lteD2Ord6_testFunU1_isBigO`,
  `Papers.arxiv_2412_10036.paper_sec6_d2_ord6_coeff_discrepancy`,
  `Papers.arxiv_2412_10036.polySec6D2Ord6U1_roots_and_opt`
* `Papers.arxiv_2412_10036.polySec6Lap4U4`,
  `Papers.arxiv_2412_10036.lteLap4_testFunU4_isBigO`,
  `Papers.arxiv_2412_10036.polySec6Lap4U4_roots_and_opt`
* `Papers.arxiv_2412_10036.polySec6Lap4U5`,
  `Papers.arxiv_2412_10036.lteLap4_testFunU5_isBigO`,
  `Papers.arxiv_2412_10036.paper_sec6_lap4_u5_coeff_swap_discrepancy`,
  `Papers.arxiv_2412_10036.polySec6Lap4U5_pos`,
  `Papers.arxiv_2412_10036.polySec6Lap4U5_global_min_opt`

## Source correspondence

* Section 6 (`\label{Optimal_shape_parameter}`, lines 776–854) of
  `main.tex` (`arXiv:2412.10036v1`).

## Formalization Notes

* Section 6, lines 790–791: prints $a_i = \frac{c_i}{120} u^{(7-2i)}(x_0)$ (denominator `120`
  instead of `1260`) and then omits the `1/1260` prefactor on $a_0, a_1, a_2, a_3$ for $u_1$.
* Section 6, line 797: for second-derivative order 6 on $u_1$ at $x_0 = 2/5$, prints
  $a_3 = 5120 k_1 - \frac{8192}{5} k_2 = 2560 u_1''(2/5)$ instead of
  $5040 k_1 - \frac{8064}{5} k_2 = 2520 u_1''(2/5)$.
* Section 6, lines 827–829: swaps $a_0$ and $a_2$ when printing the quadratic coefficients for
  $u_5$ at $(0, 0)$, whereas line 833 computes $z = -a_1/(2a_2) = 422828375/4406253744 \approx
  0.09596096811$ from the unswapped coefficients.
-/

@[expose] public section

open Filter Set Topology
open scoped Asymptotics Polynomial

namespace Papers.arxiv_2412_10036

/-! ### 1. Bayona–Satyanarayana Optimal Shape Parameter Criterion (Eq. 20) -/

/-- Optimal shape parameter criterion (Section 6, Eq. 20):
$\varepsilon^* > 0$ such that $z_c = (\varepsilon^*)^2$ either vanishes on the leading-order
LTE polynomial $P(z)$ or globally minimizes $P(z)$ on $\mathbb{R}$. -/
def IsOptimalShapeParam (P : Polynomial ℝ) (εStar : ℝ) : Prop :=
  0 < εStar ∧ (P.eval (εStar ^ 2) = 0 ∨ IsMinOn (fun z : ℝ ↦ P.eval z) Set.univ (εStar ^ 2))

theorem isOptimalShapeParam_of_root {P : Polynomial ℝ} {zc : ℝ} (hzc : 0 < zc)
    (hroot : P.eval zc = 0) :
    IsOptimalShapeParam P (Real.sqrt zc) :=
  ⟨Real.sqrt_pos.mpr hzc, Or.inl (by simpa [Real.sq_sqrt hzc.le] using hroot)⟩

theorem isOptimalShapeParam_of_quad_vertex {a₀ a₁ a₂ : ℝ} (ha₂ : 0 < a₂)
    (hzc : 0 < -a₁ / (2 * a₂)) :
    IsOptimalShapeParam (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X +
        Polynomial.C a₂ * Polynomial.X ^ 2)
      (Real.sqrt (-a₁ / (2 * a₂))) := by
  refine ⟨Real.sqrt_pos.mpr hzc, Or.inr fun z _ ↦ ?_⟩
  rw [Real.sq_sqrt hzc.le]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  have hsq : 0 ≤ a₂ * (z + a₁ / (2 * a₂)) ^ 2 := mul_nonneg ha₂.le (sq_nonneg _)
  have ha₂_ne : a₂ ≠ 0 := ha₂.ne'
  have hid :
      (a₀ + a₁ * z + a₂ * z ^ 2) -
        (a₀ + a₁ * (-a₁ / (2 * a₂)) + a₂ * (-a₁ / (2 * a₂)) ^ 2) =
      a₂ * (z + a₁ / (2 * a₂)) ^ 2 := by
    field_simp
    ring
  change a₀ + a₁ * (-a₁ / (2 * a₂)) + a₂ * (-a₁ / (2 * a₂)) ^ 2 ≤ a₀ + a₁ * z + a₂ * z ^ 2
  linarith

private lemma exists_root_Ioo_of_change_sign {P : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (ha : P.eval a < 0) (hb : 0 < P.eval b) :
    ∃ z : ℝ, a < z ∧ z < b ∧ P.eval z = 0 := by
  obtain ⟨z, hzIcc, hz0⟩ :=
    intermediate_value_Icc hab.le P.continuous.continuousOn ⟨ha.le, hb.le⟩
  refine ⟨z, lt_of_le_of_ne hzIcc.1 ?_, lt_of_le_of_ne hzIcc.2 ?_, hz0⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

private lemma exists_root_Ioo_of_change_sign' {P : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (ha : 0 < P.eval a) (hb : P.eval b < 0) :
    ∃ z : ℝ, a < z ∧ z < b ∧ P.eval z = 0 := by
  obtain ⟨z, hza, hzb, hz0⟩ := exists_root_Ioo_of_change_sign (P := -P) hab
    (by simp [ha]) (by simp [hb])
  exact ⟨z, hza, hzb, by simpa using hz0⟩

private lemma hasDerivAt_pow_fun {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (n : ℕ) :
    HasDerivAt (fun t ↦ f t ^ n) ((n : ℝ) * f x ^ (n - 1) * f') x :=
  hf.pow n

private lemma hasDerivAt_congr_deriv {f : ℝ → ℝ} {d₁ d₂ x : ℝ}
    (hf : HasDerivAt f d₁ x) (hd : d₁ = d₂) : HasDerivAt f d₂ x :=
  hd ▸ hf

/-! ### 2. Higher-Order Derivatives of `testFunU1 (x) = sin(x^2)` at `x₀ = 2/5` -/

private lemma deriv_poly_sin_cos_sq (P Q : ℝ → ℝ) (hP : Differentiable ℝ P)
    (hQ : Differentiable ℝ Q) (x : ℝ) :
    deriv (fun y : ℝ ↦ P y * Real.sin (y ^ 2) + Q y * Real.cos (y ^ 2)) x =
      (deriv P x - 2 * x * Q x) * Real.sin (x ^ 2) +
        (deriv Q x + 2 * x * P x) * Real.cos (x ^ 2) := by
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x :=
    hasDerivAt_congr_deriv (hasDerivAt_pow_fun (hasDerivAt_id x) 2)
      (by simp only [id_eq]; ring)
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (y ^ 2)) (Real.cos (x ^ 2) * (2 * x)) x :=
    hsq.sin
  have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (y ^ 2)) (-Real.sin (x ^ 2) * (2 * x)) x :=
    hsq.cos
  have htot := ((hP x).hasDerivAt.mul hsin).add ((hQ x).hasDerivAt.mul hcos)
  rw [show (fun y : ℝ ↦ P y * Real.sin (y ^ 2) + Q y * Real.cos (y ^ 2)) =
        (P * fun y ↦ Real.sin (y ^ 2)) + (Q * fun y ↦ Real.cos (y ^ 2)) from rfl,
      htot.deriv]
  ring

private lemma deriv_testFunU1_eq :
    deriv testFunU1 = fun x : ℝ ↦ 0 * Real.sin (x ^ 2) + (2 * x) * Real.cos (x ^ 2) := by
  ext x
  have heq : testFunU1 = fun y : ℝ ↦ 1 * Real.sin (y ^ 2) + 0 * Real.cos (y ^ 2) := by
    ext y; rw [testFunU1_def]; ring
  rw [heq, deriv_poly_sin_cos_sq _ _ (by fun_prop) (by fun_prop)]
  simp only [deriv_const']; ring

private lemma iteratedDeriv_testFunU1_two_eq :
    iteratedDeriv 2 testFunU1 =
      fun x : ℝ ↦ (-4 * x ^ 2) * Real.sin (x ^ 2) + 2 * Real.cos (x ^ 2) := by
  ext x
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_testFunU1_eq,
    deriv_poly_sin_cos_sq _ _ (by fun_prop) (by fun_prop)]
  have hd : deriv (fun y : ℝ ↦ 2 * y) x = 2 :=
    (hasDerivAt_congr_deriv ((hasDerivAt_id x).const_mul 2) (by ring)).deriv
  rw [deriv_const', hd]
  ring

private lemma iteratedDeriv_testFunU1_three_eq :
    iteratedDeriv 3 testFunU1 =
      fun x : ℝ ↦ (-12 * x) * Real.sin (x ^ 2) + (-8 * x ^ 3) * Real.cos (x ^ 2) := by
  ext x
  rw [iteratedDeriv_succ, iteratedDeriv_testFunU1_two_eq,
    deriv_poly_sin_cos_sq _ _ (by fun_prop) (by fun_prop)]
  have hd : deriv (fun y : ℝ ↦ -4 * y ^ 2) x = -8 * x :=
    (hasDerivAt_congr_deriv ((hasDerivAt_pow_fun (hasDerivAt_id x) 2).const_mul (-4))
      (by simp only [id_eq]; ring)).deriv
  rw [hd, deriv_const']
  ring

private lemma iteratedDeriv_testFunU1_four_eq :
    iteratedDeriv 4 testFunU1 =
      fun x : ℝ ↦ (16 * x ^ 4 - 12) * Real.sin (x ^ 2) + (-48 * x ^ 2) * Real.cos (x ^ 2) := by
  ext x
  rw [iteratedDeriv_succ, iteratedDeriv_testFunU1_three_eq,
    deriv_poly_sin_cos_sq _ _ (by fun_prop) (by fun_prop)]
  have hd1 : deriv (fun y : ℝ ↦ -12 * y) x = -12 :=
    (hasDerivAt_congr_deriv ((hasDerivAt_id x).const_mul (-12)) (by ring)).deriv
  have hd2 : deriv (fun y : ℝ ↦ -8 * y ^ 3) x = -24 * x ^ 2 :=
    (hasDerivAt_congr_deriv ((hasDerivAt_pow_fun (hasDerivAt_id x) 3).const_mul (-8))
      (by simp only [id_eq]; ring)).deriv
  rw [hd1, hd2]
  ring

private lemma iteratedDeriv_testFunU1_five_eq :
    iteratedDeriv 5 testFunU1 =
      fun x : ℝ ↦ (160 * x ^ 3) * Real.sin (x ^ 2) +
        (32 * x ^ 5 - 120 * x) * Real.cos (x ^ 2) := by
  ext x
  rw [iteratedDeriv_succ, iteratedDeriv_testFunU1_four_eq,
    deriv_poly_sin_cos_sq _ _ (by fun_prop) (by fun_prop)]
  have hd1 : deriv (fun y : ℝ ↦ 16 * y ^ 4 - 12) x = 64 * x ^ 3 :=
    (hasDerivAt_congr_deriv (((hasDerivAt_pow_fun (hasDerivAt_id x) 4).const_mul 16).sub_const 12)
      (by simp only [id_eq]; ring)).deriv
  have hd2 : deriv (fun y : ℝ ↦ -48 * y ^ 2) x = -96 * x :=
    (hasDerivAt_congr_deriv ((hasDerivAt_pow_fun (hasDerivAt_id x) 2).const_mul (-48))
      (by simp only [id_eq]; ring)).deriv
  rw [hd1, hd2]
  ring

private lemma iteratedDeriv_testFunU1_six_eq :
    iteratedDeriv 6 testFunU1 =
      fun x : ℝ ↦ (-64 * x ^ 6 + 720 * x ^ 2) * Real.sin (x ^ 2) +
        (480 * x ^ 4 - 120) * Real.cos (x ^ 2) := by
  ext x
  rw [iteratedDeriv_succ, iteratedDeriv_testFunU1_five_eq,
    deriv_poly_sin_cos_sq _ _ (by fun_prop) (by fun_prop)]
  have hd1 : deriv (fun y : ℝ ↦ 160 * y ^ 3) x = 480 * x ^ 2 :=
    (hasDerivAt_congr_deriv ((hasDerivAt_pow_fun (hasDerivAt_id x) 3).const_mul 160)
      (by simp only [id_eq]; ring)).deriv
  have hd2 : deriv (fun y : ℝ ↦ 32 * y ^ 5 - 120 * y) x = 160 * x ^ 4 - 120 :=
    (hasDerivAt_congr_deriv
      (((hasDerivAt_pow_fun (hasDerivAt_id x) 5).const_mul 32).sub
        ((hasDerivAt_id x).const_mul 120))
      (by simp only [id_eq]; ring)).deriv
  rw [hd1, hd2]
  ring

private lemma iteratedDeriv_testFunU1_seven_eq :
    iteratedDeriv 7 testFunU1 =
      fun x : ℝ ↦ (-1344 * x ^ 5 + 1680 * x) * Real.sin (x ^ 2) +
        (-128 * x ^ 7 + 3360 * x ^ 3) * Real.cos (x ^ 2) := by
  ext x
  rw [iteratedDeriv_succ, iteratedDeriv_testFunU1_six_eq,
    deriv_poly_sin_cos_sq _ _ (by fun_prop) (by fun_prop)]
  have hd1 : deriv (fun y : ℝ ↦ -64 * y ^ 6 + 720 * y ^ 2) x = -384 * x ^ 5 + 1440 * x :=
    (hasDerivAt_congr_deriv
      (((hasDerivAt_pow_fun (hasDerivAt_id x) 6).const_mul (-64)).add
        ((hasDerivAt_pow_fun (hasDerivAt_id x) 2).const_mul 720))
      (by simp only [id_eq]; ring)).deriv
  have hd2 : deriv (fun y : ℝ ↦ 480 * y ^ 4 - 120) x = 1920 * x ^ 3 :=
    (hasDerivAt_congr_deriv
      (((hasDerivAt_pow_fun (hasDerivAt_id x) 4).const_mul 480).sub_const 120)
      (by simp only [id_eq]; ring)).deriv
  rw [hd1, hd2]
  ring

private lemma iteratedDeriv_testFunU1_eight_eq :
    iteratedDeriv 8 testFunU1 =
      fun x : ℝ ↦ (256 * x ^ 8 - 13440 * x ^ 4 + 1680) * Real.sin (x ^ 2) +
        (-3584 * x ^ 6 + 13440 * x ^ 2) * Real.cos (x ^ 2) := by
  ext x
  rw [iteratedDeriv_succ, iteratedDeriv_testFunU1_seven_eq,
    deriv_poly_sin_cos_sq _ _ (by fun_prop) (by fun_prop)]
  have hd1 : deriv (fun y : ℝ ↦ -1344 * y ^ 5 + 1680 * y) x = -6720 * x ^ 4 + 1680 :=
    (hasDerivAt_congr_deriv
      (((hasDerivAt_pow_fun (hasDerivAt_id x) 5).const_mul (-1344)).add
        ((hasDerivAt_id x).const_mul 1680))
      (by simp only [id_eq]; ring)).deriv
  have hd2 : deriv (fun y : ℝ ↦ -128 * y ^ 7 + 3360 * y ^ 3) x =
      -896 * x ^ 6 + 10080 * x ^ 2 :=
    (hasDerivAt_congr_deriv
      (((hasDerivAt_pow_fun (hasDerivAt_id x) 7).const_mul (-128)).add
        ((hasDerivAt_pow_fun (hasDerivAt_id x) 3).const_mul 3360))
      (by simp only [id_eq]; ring)).deriv
  rw [hd1, hd2]
  ring

/-! ### 3. Case 1: Order-6 First Derivative on `u₁` at `x₀ = 2/5` (Lines 786–792) -/

/-- Leading-order LTE cubic polynomial $P_3(z)$ ($z = \varepsilon^2$) for the Order-6
first-derivative RBF-HFD formula on $u_1(x) = \sin(x^2)$ at $x_0 = 2/5$ (Section 6, line 791). -/
noncomputable def polySec6D1Ord6U1 : Polynomial ℝ :=
  Polynomial.C ((16783616 / 78125 : ℝ) * Real.cos (4 / 25) +
      (2056992 / 3125 : ℝ) * Real.sin (4 / 25)) +
    Polynomial.C (-(6256992 / 3125 : ℝ) * Real.cos (4 / 25) +
      (10752 / 25 : ℝ) * Real.sin (4 / 25)) * Polynomial.X +
    Polynomial.C (-(5376 / 25 : ℝ) * Real.cos (4 / 25) -
      2016 * Real.sin (4 / 25)) * Polynomial.X ^ 2 +
    Polynomial.C (672 * Real.cos (4 / 25)) * Polynomial.X ^ 3

/-- Exact specialization of the Order-6 first-derivative LTE to $u_1(x) = \sin(x^2)$ at
$x_0 = 2/5$: $\tau_0 = \frac{h^6}{1260} P_3(\varepsilon^2) + O(h^8)$. -/
theorem lteD1Ord6_testFunU1_isBigO (ε : ℝ) :
    (fun h : ℝ ↦ symFirstDerivLTE ![2, 1] ![1]
        (fun i ↦ weightsD1Ord6 (ε ^ 2 * h ^ 2) (Fin.castAdd 1 i))
        (fun k ↦ weightsD1Ord6 (ε ^ 2 * h ^ 2) (Fin.natAdd 2 k)) testFunU1 (2 / 5) h -
      (h ^ 6 / 1260) * polySec6D1Ord6U1.eval (ε ^ 2)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 8 := by
  refine (lteD1Ord6_isBigO (contDiff_testFunU1.of_le (by simp)) (2 / 5) ε).congr'
    (Filter.Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  dsimp only [polySec6D1Ord6U1]
  rw [deriv_testFunU1_eq, iteratedDeriv_testFunU1_three_eq, iteratedDeriv_testFunU1_five_eq,
    iteratedDeriv_testFunU1_seven_eq]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  rw [show (2 / 5 : ℝ) ^ 2 = 4 / 25 by norm_num]
  ring

/-- **Witness to the `1/1260` vs `1/120` scaling discrepancy in Section 6** (lines 790–791):
`lteD1Ord6_isBigO` yields $\tau_0 = \frac{h^6}{1260} P_3(\varepsilon^2) + O(h^8)$, whereas line 790
writes $a_i = \frac{c_i}{120} u^{(7-2i)}(x_0)$ and line 791 drops the prefactor altogether. -/
theorem paper_sec6_d1_ord6_poly_scale_discrepancy (ε : ℝ) :
    (fun h : ℝ ↦ symFirstDerivLTE ![2, 1] ![1]
        (fun i ↦ weightsD1Ord6 (ε ^ 2 * h ^ 2) (Fin.castAdd 1 i))
        (fun k ↦ weightsD1Ord6 (ε ^ 2 * h ^ 2) (Fin.natAdd 2 k)) testFunU1 (2 / 5) h -
      (h ^ 6 / 1260) * polySec6D1Ord6U1.eval (ε ^ 2)) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 8) ∧
    ((1 / 1260 : ℝ) ≠ 1 / 120) ∧ ((1 / 1260 : ℝ) ≠ 1) :=
  ⟨lteD1Ord6_testFunU1_isBigO ε, by norm_num, by norm_num⟩

/-- **Root structure and optimal shape parameter for D1 Order-6 on `u₁`** (line 791):
$P_3(z)$ has one negative root $z_3 \in (-3/2, -1)$ (near $-1.4340$) and two positive roots
$z_2 \in (1/10, 1/5)$ (near $0.1604$) and $z_1 \in (2, 5/2)$ (near $2.0778$), yielding an
optimal shape parameter $\varepsilon^* = \sqrt{z_2} \in (3/10, 1/2)$ (near $0.4004$). -/
theorem polySec6D1Ord6U1_roots_and_opt :
    (∃ z₃, -3 / 2 < z₃ ∧ z₃ < -1 ∧ polySec6D1Ord6U1.eval z₃ = 0) ∧
    (∃ z₂, 1 / 10 < z₂ ∧ z₂ < 1 / 5 ∧ polySec6D1Ord6U1.eval z₂ = 0) ∧
    (∃ z₁, 2 < z₁ ∧ z₁ < 5 / 2 ∧ polySec6D1Ord6U1.eval z₁ = 0) ∧
    (∃ εStar, IsOptimalShapeParam polySec6D1Ord6U1 εStar ∧ 3 / 10 < εStar ∧ εStar < 1 / 2) := by
  have hc_lo : (9872 / 10000 : ℝ) < Real.cos (4 / 25) := by
    have h := Real.one_sub_sq_div_two_lt_cos (x := (4 / 25 : ℝ)) (by norm_num)
    linarith
  have hc_hi : Real.cos (4 / 25) ≤ 1 := Real.cos_le_one _
  have hs_lo : (1593 / 10000 : ℝ) < Real.sin (4 / 25) := by
    have h := Real.sin_gt_sub_cube (x := (4 / 25 : ℝ)) (by norm_num)
    linarith
  have hs_hi : Real.sin (4 / 25) ≤ 4 / 25 := Real.sin_le (by norm_num)
  have heval : ∀ z : ℝ, polySec6D1Ord6U1.eval z =
      ((16783616 / 78125 : ℝ) * Real.cos (4 / 25) + (2056992 / 3125 : ℝ) * Real.sin (4 / 25)) +
      (-(6256992 / 3125 : ℝ) * Real.cos (4 / 25) + (10752 / 25 : ℝ) * Real.sin (4 / 25)) * z +
      (-(5376 / 25 : ℝ) * Real.cos (4 / 25) - 2016 * Real.sin (4 / 25)) * z ^ 2 +
      (672 * Real.cos (4 / 25)) * z ^ 3 := by
    intro z
    dsimp only [polySec6D1Ord6U1]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
  obtain ⟨z₃, hz₃a, hz₃b, hz₃⟩ := exists_root_Ioo_of_change_sign (by norm_num : (-3 / 2 : ℝ) < -1)
    (by rw [heval]; linarith) (by rw [heval]; linarith)
  obtain ⟨z₂, hz₂a, hz₂b, hz₂⟩ :=
    exists_root_Ioo_of_change_sign' (by norm_num : (1 / 10 : ℝ) < 1 / 5)
      (by rw [heval]; linarith) (by rw [heval]; linarith)
  obtain ⟨z₁, hz₁a, hz₁b, hz₁⟩ := exists_root_Ioo_of_change_sign (by norm_num : (2 : ℝ) < 5 / 2)
    (by rw [heval]; linarith) (by rw [heval]; linarith)
  refine ⟨⟨z₃, hz₃a, hz₃b, hz₃⟩, ⟨z₂, hz₂a, hz₂b, hz₂⟩, ⟨z₁, hz₁a, hz₁b, hz₁⟩,
    ⟨Real.sqrt z₂, isOptimalShapeParam_of_root (by linarith) hz₂, ?_, ?_⟩⟩
  · rw [show (3 / 10 : ℝ) = Real.sqrt (9 / 100) by
      rw [show (9 / 100 : ℝ) = (3 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  · rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)

/-! ### 4. Case 2: Order-6 Second Derivative on `u₁` at `x₀ = 2/5` (Lines 793–798) -/

/-- Exact leading-order LTE cubic polynomial $P_3(z)$ ($z = \varepsilon^2$) for the Order-6
second-derivative RBF-HFD formula on $u_1(x) = \sin(x^2)$ at $x_0 = 2/5$:
$2520 u_1''(2/5) z^3 + 756 u_1^{(4)}(2/5) z^2 + 54 u_1^{(6)}(2/5) z + u_1^{(8)}(2/5)$. -/
noncomputable def polySec6D2Ord6U1 : Polynomial ℝ :=
  Polynomial.C ((33370624 / 15625 : ℝ) * Real.cos (4 / 25) +
      (521915536 / 390625 : ℝ) * Real.sin (4 / 25)) +
    Polynomial.C (-(727056 / 125 : ℝ) * Real.cos (4 / 25) +
      (96978816 / 15625 : ℝ) * Real.sin (4 / 25)) * Polynomial.X +
    Polynomial.C (-(145152 / 25 : ℝ) * Real.cos (4 / 25) -
      (5476464 / 625 : ℝ) * Real.sin (4 / 25)) * Polynomial.X ^ 2 +
    Polynomial.C (5040 * Real.cos (4 / 25) -
      (8064 / 5 : ℝ) * Real.sin (4 / 25)) * Polynomial.X ^ 3

/-- Exact specialization of the Order-6 second-derivative LTE to $u_1(x) = \sin(x^2)$ at
$x_0 = 2/5$: $\tau_0 = \frac{23 h^6}{55440} P_3(\varepsilon^2) + O(h^8)$. -/
theorem lteD2Ord6_testFunU1_isBigO (ε : ℝ) :
    (fun h : ℝ ↦ symSecondDerivLTE ![2, 1] ![1]
        (fun i ↦ weightsD2Ord6 (ε ^ 2 * h ^ 2) (Fin.castAdd 1 i))
        (fun k ↦ weightsD2Ord6 (ε ^ 2 * h ^ 2) (Fin.natAdd 2 k)) testFunU1 (2 / 5) h -
      (23 * h ^ 6 / 55440) * polySec6D2Ord6U1.eval (ε ^ 2)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 8 := by
  refine (lteD2Ord6_isBigO (contDiff_testFunU1.of_le (by simp)) (2 / 5) ε).congr'
    (Filter.Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  dsimp only [polySec6D2Ord6U1]
  rw [iteratedDeriv_testFunU1_two_eq, iteratedDeriv_testFunU1_four_eq,
    iteratedDeriv_testFunU1_six_eq, iteratedDeriv_testFunU1_eight_eq]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  rw [show (2 / 5 : ℝ) ^ 2 = 4 / 25 by norm_num]
  ring

/-- **Witness to the leading-coefficient discrepancy in Section 6, line 797**:
in $\tau_0 = \frac{23 h^6}{55440}(2520 u_1'' z^3 + 756 u_1^{(4)} z^2 + 54 u_1^{(6)} z + u_1^{(8)})$,
line 797 prints $a_3 = 5120 k_1 - \frac{8192}{5} k_2 = 2560 u_1''(2/5)$ instead of
$5040 k_1 - \frac{8064}{5} k_2 = 2520 u_1''(2/5)$. -/
theorem paper_sec6_d2_ord6_coeff_discrepancy :
    polySec6D2Ord6U1.coeff 3 = 2520 * iteratedDeriv 2 testFunU1 (2 / 5) ∧
    polySec6D2Ord6U1.coeff 2 = 756 * iteratedDeriv 4 testFunU1 (2 / 5) ∧
    polySec6D2Ord6U1.coeff 3 ≠ 2560 * iteratedDeriv 2 testFunU1 (2 / 5) := by
  have hc_lo : (9872 / 10000 : ℝ) < Real.cos (4 / 25) := by
    have h := Real.one_sub_sq_div_two_lt_cos (x := (4 / 25 : ℝ)) (by norm_num)
    linarith
  have hs_hi : Real.sin (4 / 25) ≤ 4 / 25 := Real.sin_le (by norm_num)
  have hd2 : iteratedDeriv 2 testFunU1 (2 / 5) =
      2 * Real.cos (4 / 25) - (16 / 25 : ℝ) * Real.sin (4 / 25) := by
    rw [iteratedDeriv_testFunU1_two_eq]; norm_num; ring
  have hd4 : iteratedDeriv 4 testFunU1 (2 / 5) =
      -(192 / 25 : ℝ) * Real.cos (4 / 25) - (7244 / 625 : ℝ) * Real.sin (4 / 25) := by
    rw [iteratedDeriv_testFunU1_four_eq]; norm_num; ring
  have hc2 : polySec6D2Ord6U1.coeff 2 =
      -(145152 / 25 : ℝ) * Real.cos (4 / 25) - (5476464 / 625 : ℝ) * Real.sin (4 / 25) := by
    simp only [polySec6D2Ord6U1, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    norm_num
  have hc3 : polySec6D2Ord6U1.coeff 3 =
      5040 * Real.cos (4 / 25) - (8064 / 5 : ℝ) * Real.sin (4 / 25) := by
    simp only [polySec6D2Ord6U1, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hc3, hd2]; ring
  · rw [hc2, hd4]; ring
  · rw [hc3, hd2]; linarith

/-- **Root structure and optimal shape parameter for D2 Order-6 on `u₁`** (line 798):
$P_3(z)$ has one negative root $z_3 \in (-3/2, -1/2)$ (near $-0.7395$) and two positive roots
$z_2 \in (3/10, 2/5)$ (near $0.3487$) and $z_1 \in (3/2, 5/2)$ (near $1.8777$), yielding an
optimal shape parameter $\varepsilon^* = \sqrt{z_2} \in (1/2, 2/3)$ (near $0.5905$). -/
theorem polySec6D2Ord6U1_roots_and_opt :
    (∃ z₃, -3 / 2 < z₃ ∧ z₃ < -1 / 2 ∧ polySec6D2Ord6U1.eval z₃ = 0) ∧
    (∃ z₂, 3 / 10 < z₂ ∧ z₂ < 2 / 5 ∧ polySec6D2Ord6U1.eval z₂ = 0) ∧
    (∃ z₁, 3 / 2 < z₁ ∧ z₁ < 5 / 2 ∧ polySec6D2Ord6U1.eval z₁ = 0) ∧
    (∃ εStar, IsOptimalShapeParam polySec6D2Ord6U1 εStar ∧ 1 / 2 < εStar ∧ εStar < 2 / 3) := by
  have hc_lo : (9872 / 10000 : ℝ) < Real.cos (4 / 25) := by
    have h := Real.one_sub_sq_div_two_lt_cos (x := (4 / 25 : ℝ)) (by norm_num)
    linarith
  have hc_hi : Real.cos (4 / 25) ≤ 1 := Real.cos_le_one _
  have hs_lo : (1593 / 10000 : ℝ) < Real.sin (4 / 25) := by
    have h := Real.sin_gt_sub_cube (x := (4 / 25 : ℝ)) (by norm_num)
    linarith
  have hs_hi : Real.sin (4 / 25) ≤ 4 / 25 := Real.sin_le (by norm_num)
  have heval : ∀ z : ℝ, polySec6D2Ord6U1.eval z =
      ((33370624 / 15625 : ℝ) * Real.cos (4 / 25) +
        (521915536 / 390625 : ℝ) * Real.sin (4 / 25)) +
      (-(727056 / 125 : ℝ) * Real.cos (4 / 25) +
        (96978816 / 15625 : ℝ) * Real.sin (4 / 25)) * z +
      (-(145152 / 25 : ℝ) * Real.cos (4 / 25) -
        (5476464 / 625 : ℝ) * Real.sin (4 / 25)) * z ^ 2 +
      (5040 * Real.cos (4 / 25) - (8064 / 5 : ℝ) * Real.sin (4 / 25)) * z ^ 3 := by
    intro z
    dsimp only [polySec6D2Ord6U1]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
  obtain ⟨z₃, hz₃a, hz₃b, hz₃⟩ :=
    exists_root_Ioo_of_change_sign (by norm_num : (-3 / 2 : ℝ) < -1 / 2)
      (by rw [heval]; linarith) (by rw [heval]; linarith)
  obtain ⟨z₂, hz₂a, hz₂b, hz₂⟩ :=
    exists_root_Ioo_of_change_sign' (by norm_num : (3 / 10 : ℝ) < 2 / 5)
      (by rw [heval]; linarith) (by rw [heval]; linarith)
  obtain ⟨z₁, hz₁a, hz₁b, hz₁⟩ := exists_root_Ioo_of_change_sign (by norm_num : (3 / 2 : ℝ) < 5 / 2)
    (by rw [heval]; linarith) (by rw [heval]; linarith)
  refine ⟨⟨z₃, hz₃a, hz₃b, hz₃⟩, ⟨z₂, hz₂a, hz₂b, hz₂⟩, ⟨z₁, hz₁a, hz₁b, hz₁⟩,
    ⟨Real.sqrt z₂, isOptimalShapeParam_of_root (by linarith) hz₂, ?_, ?_⟩⟩
  · rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  · rw [show (2 / 3 : ℝ) = Real.sqrt (4 / 9) by
      rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)

/-! ### 5. Helper Lemmas for Separable 2D Partial Derivatives -/

private lemma partialDeriv2D_mul_sep (f g : ℝ → ℝ) (m n : ℕ) (x₀ y₀ : ℝ) :
    partialDeriv2D m n (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (x₀, y₀) =
      iteratedDeriv m f x₀ * iteratedDeriv n g y₀ := by
  rw [partialDeriv2D_def]
  have hy : (fun x : ℝ ↦ iteratedDeriv n (fun y : ℝ ↦ f x * g y) y₀) =
      fun x : ℝ ↦ f x * iteratedDeriv n g y₀ := by
    ext x
    rw [iteratedDeriv_const_mul_field]
  rw [hy]
  have hx : (fun x : ℝ ↦ f x * iteratedDeriv n g y₀) =
      fun x : ℝ ↦ iteratedDeriv n g y₀ * f x := by
    ext x; ring
  rw [hx, iteratedDeriv_const_mul_field]
  ring

private lemma deriv_exp_quad_trig (a ω : ℝ) {P Q : ℝ → ℝ} (hP : Differentiable ℝ P)
    (hQ : Differentiable ℝ Q) (x : ℝ) :
    deriv (fun t : ℝ ↦ Real.exp (-((t - a) ^ 2)) *
        (P t * Real.sin (ω * t) + Q t * Real.cos (ω * t))) x =
      Real.exp (-((x - a) ^ 2)) *
        ((deriv P x - 2 * (x - a) * P x - ω * Q x) * Real.sin (ω * x) +
         (deriv Q x - 2 * (x - a) * Q x + ω * P x) * Real.cos (ω * x)) := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t - a) 1 x :=
    hasDerivAt_congr_deriv ((hasDerivAt_id x).sub_const a) (by ring)
  have h1 : HasDerivAt (fun t : ℝ ↦ -((t - a) ^ 2)) (-(2 * (x - a))) x :=
    hasDerivAt_congr_deriv (hasDerivAt_pow_fun hlin 2).neg (by simp)
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-((t - a) ^ 2)))
      (Real.exp (-((x - a) ^ 2)) * (-(2 * (x - a)))) x :=
    (Real.hasDerivAt_exp _).comp x h1
  have hω : HasDerivAt (fun t : ℝ ↦ ω * t) ω x :=
    hasDerivAt_congr_deriv ((hasDerivAt_id x).const_mul ω) (by ring)
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (ω * t)) (Real.cos (ω * x) * ω) x :=
    (Real.hasDerivAt_sin (ω * x)).comp x hω
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (ω * t)) (-Real.sin (ω * x) * ω) x :=
    (Real.hasDerivAt_cos (ω * x)).comp x hω
  have htrig : HasDerivAt (fun t : ℝ ↦ P t * Real.sin (ω * t) + Q t * Real.cos (ω * t))
      (deriv P x * Real.sin (ω * x) + P x * (Real.cos (ω * x) * ω) +
        (deriv Q x * Real.cos (ω * x) + Q x * (-Real.sin (ω * x) * ω))) x :=
    ((hP x).hasDerivAt.mul hsin).add ((hQ x).hasDerivAt.mul hcos)
  have htot := hexp.mul htrig
  rw [show (fun t : ℝ ↦ Real.exp (-((t - a) ^ 2)) *
          (P t * Real.sin (ω * t) + Q t * Real.cos (ω * t))) =
        (fun t : ℝ ↦ Real.exp (-((t - a) ^ 2))) *
          (fun t : ℝ ↦ P t * Real.sin (ω * t) + Q t * Real.cos (ω * t)) from rfl,
      htot.deriv]
  ring

/-! ### 6. Case 3: Order-4 2D-Laplacian on `u₄` at `(1/4, 1/4)` (Lines 820–826) -/

/-- Leading-order LTE quadratic polynomial $P_2(z)$ ($z = \varepsilon^2$) for the Order-4
2D-Laplacian RBF-HFD formula on $u_4(x, y)$ at $(1/4, 1/4)$ (Section 6, Eq. 22):
$a_0 = \left(99\pi^5 + \frac{985}{2}\pi^3 + \frac{5129}{16}\pi\right) k$,
$a_1 = \left(-470\pi^3 - \frac{1205}{2}\pi\right) k$,
$a_2 = 240\pi k$ where $k = \sqrt{2} e^{-1/16}$. -/
noncomputable def polySec6Lap4U4 : Polynomial ℝ :=
  let k : ℝ := Real.sqrt 2 * Real.exp (-1 / 16)
  Polynomial.C ((99 * Real.pi ^ 5 + 985 * Real.pi ^ 3 / 2 + 5129 * Real.pi / 16) * k) +
    Polynomial.C ((-470 * Real.pi ^ 3 - 1205 * Real.pi / 2) * k) * Polynomial.X +
    Polynomial.C (240 * Real.pi * k) * Polynomial.X ^ 2

private noncomputable def u4FactorX (x : ℝ) : ℝ :=
  Real.exp (-((x - 1 / 4) ^ 2)) * (1 * Real.sin (Real.pi * x) + 0 * Real.cos (Real.pi * x))

private noncomputable def u4FactorY (y : ℝ) : ℝ :=
  Real.exp (-((y - 1 / 2) ^ 2)) * (0 * Real.sin (2 * Real.pi * y) + 1 * Real.cos (2 * Real.pi * y))

private lemma testFunU4_eq_sep :
    testFunU4 = fun p : ℝ × ℝ ↦ u4FactorX p.1 * u4FactorY p.2 := by
  ext ⟨x, y⟩
  rw [testFunU4_def]
  dsimp only [u4FactorX, u4FactorY]
  have hexp : Real.exp (-((x - 1 / 4) ^ 2) - (y - 1 / 2) ^ 2) =
      Real.exp (-((x - 1 / 4) ^ 2)) * Real.exp (-((y - 1 / 2) ^ 2)) := by
    rw [sub_eq_add_neg, Real.exp_add]
  rw [hexp]
  ring

private lemma u4FactorX_derivs :
    u4FactorX (1 / 4) = Real.sqrt 2 / 2 * Real.exp (-0) ∧
    iteratedDeriv 2 u4FactorX (1 / 4) =
      (Real.sqrt 2 / 2) * (-Real.pi ^ 2 - 2) ∧
    iteratedDeriv 4 u4FactorX (1 / 4) =
      (Real.sqrt 2 / 2) * (Real.pi ^ 4 + 12 * Real.pi ^ 2 + 12) ∧
    iteratedDeriv 6 u4FactorX (1 / 4) =
      (Real.sqrt 2 / 2) * (-Real.pi ^ 6 - 30 * Real.pi ^ 4 - 180 * Real.pi ^ 2 - 120) := by
  have hd1 : deriv u4FactorX = fun x : ℝ ↦ Real.exp (-((x - 1 / 4) ^ 2)) *
      ((-2 * (x - 1 / 4)) * Real.sin (Real.pi * x) + Real.pi * Real.cos (Real.pi * x)) := by
    ext x; unfold u4FactorX
    rw [deriv_exp_quad_trig (1 / 4) Real.pi (by fun_prop) (by fun_prop)]
    simp only [deriv_const']; ring
  have hd2 : iteratedDeriv 2 u4FactorX = fun x : ℝ ↦ Real.exp (-((x - 1 / 4) ^ 2)) *
      ((4 * (x - 1 / 4) ^ 2 - 2 - Real.pi ^ 2) * Real.sin (Real.pi * x) +
       (-4 * Real.pi * (x - 1 / 4)) * Real.cos (Real.pi * x)) := by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    rw [deriv_exp_quad_trig (1 / 4) Real.pi (by fun_prop) (by fun_prop)]
    have hlin : HasDerivAt (fun t : ℝ ↦ t - 1 / 4) 1 x :=
      hasDerivAt_congr_deriv ((hasDerivAt_id x).sub_const (1 / 4 : ℝ)) (by ring)
    have h1 : deriv (fun t : ℝ ↦ -2 * (t - 1 / 4)) x = -2 :=
      (hasDerivAt_congr_deriv (hlin.const_mul (-2)) (by ring)).deriv
    rw [h1, deriv_const']; ring
  have hd3 : iteratedDeriv 3 u4FactorX = fun x : ℝ ↦ Real.exp (-((x - 1 / 4) ^ 2)) *
      ((-8 * (x - 1 / 4) ^ 3 + (12 + 6 * Real.pi ^ 2) * (x - 1 / 4)) * Real.sin (Real.pi * x) +
       (12 * Real.pi * (x - 1 / 4) ^ 2 - 6 * Real.pi - Real.pi ^ 3) * Real.cos (Real.pi * x)) := by
    ext x; rw [iteratedDeriv_succ, hd2]
    rw [deriv_exp_quad_trig (1 / 4) Real.pi (by fun_prop) (by fun_prop)]
    have hlin : HasDerivAt (fun t : ℝ ↦ t - 1 / 4) 1 x :=
      hasDerivAt_congr_deriv ((hasDerivAt_id x).sub_const (1 / 4 : ℝ)) (by ring)
    have h1 : deriv (fun t : ℝ ↦ 4 * (t - 1 / 4) ^ 2 - 2 - Real.pi ^ 2) x = 8 * (x - 1 / 4) := by
      have h := (((hasDerivAt_pow_fun hlin 2).const_mul 4).sub_const (2 + Real.pi ^ 2))
      have hfg : (fun t : ℝ ↦ 4 * ((t - 1 / 4) ^ 2) - (2 + Real.pi ^ 2)) =
          (fun t : ℝ ↦ 4 * (t - 1 / 4) ^ 2 - 2 - Real.pi ^ 2) := by ext t; ring
      exact (hfg ▸ (hasDerivAt_congr_deriv h (by ring))).deriv
    have h2 : deriv (fun t : ℝ ↦ -4 * Real.pi * (t - 1 / 4)) x = -4 * Real.pi :=
      (hasDerivAt_congr_deriv (hlin.const_mul (-4 * Real.pi)) (by ring)).deriv
    rw [h1, h2]; ring
  have hd4 : iteratedDeriv 4 u4FactorX = fun x : ℝ ↦ Real.exp (-((x - 1 / 4) ^ 2)) *
      ((16 * (x - 1 / 4) ^ 4 - (48 + 24 * Real.pi ^ 2) * (x - 1 / 4) ^ 2 +
        12 + 12 * Real.pi ^ 2 + Real.pi ^ 4) * Real.sin (Real.pi * x) +
       (-32 * Real.pi * (x - 1 / 4) ^ 3 + (48 * Real.pi + 8 * Real.pi ^ 3) * (x - 1 / 4)) *
        Real.cos (Real.pi * x)) := by
    ext x; rw [iteratedDeriv_succ, hd3]
    rw [deriv_exp_quad_trig (1 / 4) Real.pi (by fun_prop) (by fun_prop)]
    have hlin : HasDerivAt (fun t : ℝ ↦ t - 1 / 4) 1 x :=
      hasDerivAt_congr_deriv ((hasDerivAt_id x).sub_const (1 / 4 : ℝ)) (by ring)
    have h1 : deriv (fun t : ℝ ↦
        -8 * (t - 1 / 4) ^ 3 + (12 + 6 * Real.pi ^ 2) * (t - 1 / 4)) x =
        -24 * (x - 1 / 4) ^ 2 + (12 + 6 * Real.pi ^ 2) :=
      (hasDerivAt_congr_deriv
        (((hasDerivAt_pow_fun hlin 3).const_mul (-8)).add
          (hlin.const_mul (12 + 6 * Real.pi ^ 2)))
        (by ring)).deriv
    have h2 : deriv (fun t : ℝ ↦
        12 * Real.pi * (t - 1 / 4) ^ 2 - 6 * Real.pi - Real.pi ^ 3) x =
        24 * Real.pi * (x - 1 / 4) := by
      have h := (((hasDerivAt_pow_fun hlin 2).const_mul (12 * Real.pi)).sub_const
        (6 * Real.pi + Real.pi ^ 3))
      have hfg : (fun t : ℝ ↦ 12 * Real.pi * ((t - 1 / 4) ^ 2) - (6 * Real.pi + Real.pi ^ 3)) =
          (fun t : ℝ ↦ 12 * Real.pi * (t - 1 / 4) ^ 2 - 6 * Real.pi - Real.pi ^ 3) := by
        ext t; ring
      exact (hfg ▸ (hasDerivAt_congr_deriv h (by ring))).deriv
    rw [h1, h2]; ring
  have hd5 : iteratedDeriv 5 u4FactorX = fun x : ℝ ↦ Real.exp (-((x - 1 / 4) ^ 2)) *
      ((-32 * (x - 1 / 4) ^ 5 + (160 + 80 * Real.pi ^ 2) * (x - 1 / 4) ^ 3 -
        (120 + 120 * Real.pi ^ 2 + 10 * Real.pi ^ 4) * (x - 1 / 4)) * Real.sin (Real.pi * x) +
       (80 * Real.pi * (x - 1 / 4) ^ 4 - (240 * Real.pi + 40 * Real.pi ^ 3) * (x - 1 / 4) ^ 2 +
        60 * Real.pi + 20 * Real.pi ^ 3 + Real.pi ^ 5) * Real.cos (Real.pi * x)) := by
    ext x; rw [iteratedDeriv_succ, hd4]
    rw [deriv_exp_quad_trig (1 / 4) Real.pi (by fun_prop) (by fun_prop)]
    have hlin : HasDerivAt (fun t : ℝ ↦ t - 1 / 4) 1 x :=
      hasDerivAt_congr_deriv ((hasDerivAt_id x).sub_const (1 / 4 : ℝ)) (by ring)
    have h1 : deriv (fun t : ℝ ↦ 16 * (t - 1 / 4) ^ 4 -
        (48 + 24 * Real.pi ^ 2) * (t - 1 / 4) ^ 2 + 12 + 12 * Real.pi ^ 2 + Real.pi ^ 4) x =
        64 * (x - 1 / 4) ^ 3 - 2 * (48 + 24 * Real.pi ^ 2) * (x - 1 / 4) := by
      have h := ((((hasDerivAt_pow_fun hlin 4).const_mul 16).sub
        ((hasDerivAt_pow_fun hlin 2).const_mul (48 + 24 * Real.pi ^ 2))).add_const
        (12 + 12 * Real.pi ^ 2 + Real.pi ^ 4))
      have hfg : (fun t : ℝ ↦ 16 * ((t - 1 / 4) ^ 4) -
          (48 + 24 * Real.pi ^ 2) * ((t - 1 / 4) ^ 2) +
          (12 + 12 * Real.pi ^ 2 + Real.pi ^ 4)) =
          (fun t : ℝ ↦ 16 * (t - 1 / 4) ^ 4 - (48 + 24 * Real.pi ^ 2) * (t - 1 / 4) ^ 2 +
            12 + 12 * Real.pi ^ 2 + Real.pi ^ 4) := by ext t; ring
      exact (hfg ▸ (hasDerivAt_congr_deriv h (by ring))).deriv
    have h2 : deriv (fun t : ℝ ↦ -32 * Real.pi * (t - 1 / 4) ^ 3 +
        (48 * Real.pi + 8 * Real.pi ^ 3) * (t - 1 / 4)) x =
        -96 * Real.pi * (x - 1 / 4) ^ 2 + (48 * Real.pi + 8 * Real.pi ^ 3) :=
      (hasDerivAt_congr_deriv
        (((hasDerivAt_pow_fun hlin 3).const_mul (-32 * Real.pi)).add
          (hlin.const_mul (48 * Real.pi + 8 * Real.pi ^ 3)))
        (by ring)).deriv
    rw [h1, h2]; ring
  have hd6_at : iteratedDeriv 6 u4FactorX (1 / 4) =
      (Real.sqrt 2 / 2) * (-Real.pi ^ 6 - 30 * Real.pi ^ 4 - 180 * Real.pi ^ 2 - 120) := by
    rw [iteratedDeriv_succ, hd5]
    rw [deriv_exp_quad_trig (1 / 4) Real.pi (by fun_prop) (by fun_prop)]
    have hlin : HasDerivAt (fun t : ℝ ↦ t - 1 / 4) 1 (1 / 4) :=
      hasDerivAt_congr_deriv ((hasDerivAt_id (1 / 4 : ℝ)).sub_const (1 / 4 : ℝ)) (by ring)
    have h1 : deriv (fun t : ℝ ↦ -32 * (t - 1 / 4) ^ 5 +
        (160 + 80 * Real.pi ^ 2) * (t - 1 / 4) ^ 3 -
        (120 + 120 * Real.pi ^ 2 + 10 * Real.pi ^ 4) * (t - 1 / 4)) (1 / 4) =
        -(120 + 120 * Real.pi ^ 2 + 10 * Real.pi ^ 4) := by
      have h := ((((hasDerivAt_pow_fun hlin 5).const_mul (-32)).add
        ((hasDerivAt_pow_fun hlin 3).const_mul (160 + 80 * Real.pi ^ 2))).sub
        (hlin.const_mul (120 + 120 * Real.pi ^ 2 + 10 * Real.pi ^ 4)))
      exact (hasDerivAt_congr_deriv h (by ring)).deriv
    have h2 : deriv (fun t : ℝ ↦ 80 * Real.pi * (t - 1 / 4) ^ 4 -
        (240 * Real.pi + 40 * Real.pi ^ 3) * (t - 1 / 4) ^ 2 +
        60 * Real.pi + 20 * Real.pi ^ 3 + Real.pi ^ 5) (1 / 4) = 0 := by
      have h := ((((hasDerivAt_pow_fun hlin 4).const_mul (80 * Real.pi)).sub
        ((hasDerivAt_pow_fun hlin 2).const_mul (240 * Real.pi + 40 * Real.pi ^ 3))).add_const
        (60 * Real.pi + 20 * Real.pi ^ 3 + Real.pi ^ 5))
      have hfg : (fun t : ℝ ↦ 80 * Real.pi * ((t - 1 / 4) ^ 4) -
          (240 * Real.pi + 40 * Real.pi ^ 3) * ((t - 1 / 4) ^ 2) +
          (60 * Real.pi + 20 * Real.pi ^ 3 + Real.pi ^ 5)) =
          (fun t : ℝ ↦ 80 * Real.pi * (t - 1 / 4) ^ 4 -
            (240 * Real.pi + 40 * Real.pi ^ 3) * (t - 1 / 4) ^ 2 +
            60 * Real.pi + 20 * Real.pi ^ 3 + Real.pi ^ 5) := by ext t; ring
      exact (hfg ▸ (hasDerivAt_congr_deriv h (by ring))).deriv
    rw [h1, h2]
    have hsin4 : Real.sin (Real.pi * (1 / 4)) = Real.sqrt 2 / 2 := by
      rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four]
    have hcos4 : Real.cos (Real.pi * (1 / 4)) = Real.sqrt 2 / 2 := by
      rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four]
    rw [hsin4, hcos4]
    norm_num
    ring
  have hsin4 : Real.sin (Real.pi * (1 / 4)) = Real.sqrt 2 / 2 := by
    rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four]
  have hcos4 : Real.cos (Real.pi * (1 / 4)) = Real.sqrt 2 / 2 := by
    rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four]
  refine ⟨?_, ?_, ?_, hd6_at⟩
  · dsimp only [u4FactorX]; rw [hsin4, hcos4]; norm_num
  · simp only [hd2, hsin4, hcos4]; norm_num; ring
  · simp only [hd4, hsin4, hcos4]; norm_num; ring

private lemma u4FactorY_derivs :
    u4FactorY (1 / 4) = 0 ∧
    iteratedDeriv 2 u4FactorY (1 / 4) = -2 * Real.pi * Real.exp (-1 / 16) ∧
    iteratedDeriv 4 u4FactorY (1 / 4) =
      (16 * Real.pi ^ 3 + 23 * Real.pi) * Real.exp (-1 / 16) ∧
    iteratedDeriv 6 u4FactorY (1 / 4) =
      (-96 * Real.pi ^ 5 - 460 * Real.pi ^ 3 - (2643 / 8 : ℝ) * Real.pi) * Real.exp (-1 / 16) := by
  have hd1 : deriv u4FactorY = fun y : ℝ ↦ Real.exp (-((y - 1 / 2) ^ 2)) *
      ((-2 * Real.pi) * Real.sin (2 * Real.pi * y) +
       (-2 * (y - 1 / 2)) * Real.cos (2 * Real.pi * y)) := by
    ext y; unfold u4FactorY
    rw [deriv_exp_quad_trig (1 / 2) (2 * Real.pi) (by fun_prop) (by fun_prop)]
    simp only [deriv_const']; ring
  have hd2 : iteratedDeriv 2 u4FactorY = fun y : ℝ ↦ Real.exp (-((y - 1 / 2) ^ 2)) *
      ((8 * Real.pi * (y - 1 / 2)) * Real.sin (2 * Real.pi * y) +
       (4 * (y - 1 / 2) ^ 2 - 2 - 4 * Real.pi ^ 2) * Real.cos (2 * Real.pi * y)) := by
    ext y; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    rw [deriv_exp_quad_trig (1 / 2) (2 * Real.pi) (by fun_prop) (by fun_prop)]
    have hlin : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 y :=
      hasDerivAt_congr_deriv ((hasDerivAt_id y).sub_const (1 / 2 : ℝ)) (by ring)
    have h2 : deriv (fun t : ℝ ↦ -2 * (t - 1 / 2)) y = -2 :=
      (hasDerivAt_congr_deriv (hlin.const_mul (-2)) (by ring)).deriv
    rw [deriv_const', h2]; ring
  have hd3 : iteratedDeriv 3 u4FactorY = fun y : ℝ ↦ Real.exp (-((y - 1 / 2) ^ 2)) *
      ((-24 * Real.pi * (y - 1 / 2) ^ 2 + 12 * Real.pi + 8 * Real.pi ^ 3) *
        Real.sin (2 * Real.pi * y) +
       (-8 * (y - 1 / 2) ^ 3 + (12 + 24 * Real.pi ^ 2) * (y - 1 / 2)) *
        Real.cos (2 * Real.pi * y)) := by
    ext y; rw [iteratedDeriv_succ, hd2]
    rw [deriv_exp_quad_trig (1 / 2) (2 * Real.pi) (by fun_prop) (by fun_prop)]
    have hlin : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 y :=
      hasDerivAt_congr_deriv ((hasDerivAt_id y).sub_const (1 / 2 : ℝ)) (by ring)
    have h1 : deriv (fun t : ℝ ↦ 8 * Real.pi * (t - 1 / 2)) y = 8 * Real.pi :=
      (hasDerivAt_congr_deriv (hlin.const_mul (8 * Real.pi)) (by ring)).deriv
    have h2 : deriv (fun t : ℝ ↦ 4 * (t - 1 / 2) ^ 2 - 2 - 4 * Real.pi ^ 2) y =
        8 * (y - 1 / 2) := by
      have h := (((hasDerivAt_pow_fun hlin 2).const_mul 4).sub_const (2 + 4 * Real.pi ^ 2))
      have hfg : (fun t : ℝ ↦ 4 * ((t - 1 / 2) ^ 2) - (2 + 4 * Real.pi ^ 2)) =
          (fun t : ℝ ↦ 4 * (t - 1 / 2) ^ 2 - 2 - 4 * Real.pi ^ 2) := by ext t; ring
      exact (hfg ▸ (hasDerivAt_congr_deriv h (by ring))).deriv
    rw [h1, h2]; ring
  have hd4 : iteratedDeriv 4 u4FactorY = fun y : ℝ ↦ Real.exp (-((y - 1 / 2) ^ 2)) *
      ((64 * Real.pi * (y - 1 / 2) ^ 3 - (96 * Real.pi + 64 * Real.pi ^ 3) * (y - 1 / 2)) *
        Real.sin (2 * Real.pi * y) +
       (16 * (y - 1 / 2) ^ 4 - (48 + 96 * Real.pi ^ 2) * (y - 1 / 2) ^ 2 +
        12 + 48 * Real.pi ^ 2 + 16 * Real.pi ^ 4) * Real.cos (2 * Real.pi * y)) := by
    ext y; rw [iteratedDeriv_succ, hd3]
    rw [deriv_exp_quad_trig (1 / 2) (2 * Real.pi) (by fun_prop) (by fun_prop)]
    have hlin : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 y :=
      hasDerivAt_congr_deriv ((hasDerivAt_id y).sub_const (1 / 2 : ℝ)) (by ring)
    have h1 : deriv (fun t : ℝ ↦
        -24 * Real.pi * (t - 1 / 2) ^ 2 + 12 * Real.pi + 8 * Real.pi ^ 3) y =
        -48 * Real.pi * (y - 1 / 2) := by
      have h := (((hasDerivAt_pow_fun hlin 2).const_mul (-24 * Real.pi)).add_const
        (12 * Real.pi + 8 * Real.pi ^ 3))
      have hfg : (fun t : ℝ ↦ -24 * Real.pi * ((t - 1 / 2) ^ 2) +
          (12 * Real.pi + 8 * Real.pi ^ 3)) =
          (fun t : ℝ ↦ -24 * Real.pi * (t - 1 / 2) ^ 2 + 12 * Real.pi + 8 * Real.pi ^ 3) := by
        ext t; ring
      exact (hfg ▸ (hasDerivAt_congr_deriv h (by ring))).deriv
    have h2 : deriv (fun t : ℝ ↦
        -8 * (t - 1 / 2) ^ 3 + (12 + 24 * Real.pi ^ 2) * (t - 1 / 2)) y =
        -24 * (y - 1 / 2) ^ 2 + (12 + 24 * Real.pi ^ 2) := by
      have h := (((hasDerivAt_pow_fun hlin 3).const_mul (-8)).add
        (hlin.const_mul (12 + 24 * Real.pi ^ 2)))
      exact (hasDerivAt_congr_deriv h (by simp; ring)).deriv
    rw [h1, h2]; ring
  have hd5 : iteratedDeriv 5 u4FactorY = fun y : ℝ ↦ Real.exp (-((y - 1 / 2) ^ 2)) *
      ((-160 * Real.pi * (y - 1 / 2) ^ 4 +
        (480 * Real.pi + 320 * Real.pi ^ 3) * (y - 1 / 2) ^ 2 -
        120 * Real.pi - 160 * Real.pi ^ 3 - 32 * Real.pi ^ 5) * Real.sin (2 * Real.pi * y) +
       (-32 * (y - 1 / 2) ^ 5 + (160 + 320 * Real.pi ^ 2) * (y - 1 / 2) ^ 3 -
        (120 + 480 * Real.pi ^ 2 + 160 * Real.pi ^ 4) * (y - 1 / 2)) *
        Real.cos (2 * Real.pi * y)) := by
    ext y; rw [iteratedDeriv_succ, hd4]
    rw [deriv_exp_quad_trig (1 / 2) (2 * Real.pi) (by fun_prop) (by fun_prop)]
    have hlin : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 y :=
      hasDerivAt_congr_deriv ((hasDerivAt_id y).sub_const (1 / 2 : ℝ)) (by ring)
    have h1 : deriv (fun t : ℝ ↦ 64 * Real.pi * (t - 1 / 2) ^ 3 -
        (96 * Real.pi + 64 * Real.pi ^ 3) * (t - 1 / 2)) y =
        192 * Real.pi * (y - 1 / 2) ^ 2 - (96 * Real.pi + 64 * Real.pi ^ 3) := by
      have h := (((hasDerivAt_pow_fun hlin 3).const_mul (64 * Real.pi)).sub
        (hlin.const_mul (96 * Real.pi + 64 * Real.pi ^ 3)))
      exact (hasDerivAt_congr_deriv h (by simp; ring)).deriv
    have h2 : deriv (fun t : ℝ ↦ 16 * (t - 1 / 2) ^ 4 -
        (48 + 96 * Real.pi ^ 2) * (t - 1 / 2) ^ 2 +
        12 + 48 * Real.pi ^ 2 + 16 * Real.pi ^ 4) y =
        64 * (y - 1 / 2) ^ 3 - 2 * (48 + 96 * Real.pi ^ 2) * (y - 1 / 2) := by
      have h := ((((hasDerivAt_pow_fun hlin 4).const_mul 16).sub
        ((hasDerivAt_pow_fun hlin 2).const_mul (48 + 96 * Real.pi ^ 2))).add_const
        (12 + 48 * Real.pi ^ 2 + 16 * Real.pi ^ 4))
      have hfg : (fun t : ℝ ↦ 16 * ((t - 1 / 2) ^ 4) -
          (48 + 96 * Real.pi ^ 2) * ((t - 1 / 2) ^ 2) +
          (12 + 48 * Real.pi ^ 2 + 16 * Real.pi ^ 4)) =
          (fun t : ℝ ↦ 16 * (t - 1 / 2) ^ 4 - (48 + 96 * Real.pi ^ 2) * (t - 1 / 2) ^ 2 +
            12 + 48 * Real.pi ^ 2 + 16 * Real.pi ^ 4) := by ext t; ring
      exact (hfg ▸ (hasDerivAt_congr_deriv h (by simp; ring))).deriv
    rw [h1, h2]; ring
  have hsin2 : Real.sin (2 * Real.pi * (1 / 4)) = 1 := by
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hcos2 : Real.cos (2 * Real.pi * (1 / 4)) = 0 := by
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hd6_at : iteratedDeriv 6 u4FactorY (1 / 4) =
      (-96 * Real.pi ^ 5 - 460 * Real.pi ^ 3 - (2643 / 8 : ℝ) * Real.pi) * Real.exp (-1 / 16) := by
    rw [iteratedDeriv_succ, hd5]
    rw [deriv_exp_quad_trig (1 / 2) (2 * Real.pi) (by fun_prop) (by fun_prop)]
    have hlin : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 (1 / 4) :=
      hasDerivAt_congr_deriv ((hasDerivAt_id (1 / 4 : ℝ)).sub_const (1 / 2 : ℝ)) (by ring)
    have h1 : deriv (fun t : ℝ ↦ -160 * Real.pi * (t - 1 / 2) ^ 4 +
        (480 * Real.pi + 320 * Real.pi ^ 3) * (t - 1 / 2) ^ 2 -
        120 * Real.pi - 160 * Real.pi ^ 3 - 32 * Real.pi ^ 5) (1 / 4) =
        -640 * Real.pi * (1 / 4 - 1 / 2 : ℝ) ^ 3 +
          2 * (480 * Real.pi + 320 * Real.pi ^ 3) * (1 / 4 - 1 / 2 : ℝ) := by
      have h := ((((hasDerivAt_pow_fun hlin 4).const_mul (-160 * Real.pi)).add
        ((hasDerivAt_pow_fun hlin 2).const_mul (480 * Real.pi + 320 * Real.pi ^ 3))).sub_const
        (120 * Real.pi + 160 * Real.pi ^ 3 + 32 * Real.pi ^ 5))
      have hfg : (fun t : ℝ ↦ -160 * Real.pi * ((t - 1 / 2) ^ 4) +
          (480 * Real.pi + 320 * Real.pi ^ 3) * ((t - 1 / 2) ^ 2) -
          (120 * Real.pi + 160 * Real.pi ^ 3 + 32 * Real.pi ^ 5)) =
          (fun t : ℝ ↦ -160 * Real.pi * (t - 1 / 2) ^ 4 +
            (480 * Real.pi + 320 * Real.pi ^ 3) * (t - 1 / 2) ^ 2 -
            120 * Real.pi - 160 * Real.pi ^ 3 - 32 * Real.pi ^ 5) := by ext t; ring
      exact (hfg ▸ (hasDerivAt_congr_deriv h (by simp; ring))).deriv
    have h2 : deriv (fun t : ℝ ↦ -32 * (t - 1 / 2) ^ 5 +
        (160 + 320 * Real.pi ^ 2) * (t - 1 / 2) ^ 3 -
        (120 + 480 * Real.pi ^ 2 + 160 * Real.pi ^ 4) * (t - 1 / 2)) (1 / 4) =
        -160 * (1 / 4 - 1 / 2 : ℝ) ^ 4 +
          3 * (160 + 320 * Real.pi ^ 2) * (1 / 4 - 1 / 2 : ℝ) ^ 2 -
          (120 + 480 * Real.pi ^ 2 + 160 * Real.pi ^ 4) := by
      have h := ((((hasDerivAt_pow_fun hlin 5).const_mul (-32)).add
        ((hasDerivAt_pow_fun hlin 3).const_mul (160 + 320 * Real.pi ^ 2))).sub
        (hlin.const_mul (120 + 480 * Real.pi ^ 2 + 160 * Real.pi ^ 4)))
      exact (hasDerivAt_congr_deriv h (by simp; ring)).deriv
    rw [h1, h2, hsin2, hcos2]
    norm_num
    ring
  refine ⟨?_, ?_, ?_, hd6_at⟩
  · dsimp only [u4FactorY]; rw [hsin2, hcos2]; ring
  · simp only [hd2, hsin2, hcos2]; norm_num; ring
  · simp only [hd4, hsin2, hcos2]; norm_num; ring

/-- Exact specialization of the Order-4 2D-Laplacian LTE to $u_4(x, y)$ at $(1/4, 1/4)$
(Section 6, Eq. 22): $\tau_0 = \frac{h^4}{480} P_2(\varepsilon^2) + O(h^6)$. -/
theorem lteLap4_testFunU4_isBigO (ε : ℝ) :
    (fun h : ℝ ↦ lap2DLTE ![orbAxis1, orbDiag1] ![orbAxis1]
        (fun i ↦ weightsLap4 (ε ^ 2 * h ^ 2) (Fin.castAdd 1 i))
        (fun k ↦ weightsLap4 (ε ^ 2 * h ^ 2) (Fin.natAdd 2 k)) testFunU4 (1 / 4, 1 / 4) h -
      (h ^ 4 / 480) * polySec6Lap4U4.eval (ε ^ 2)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 6 := by
  refine (lteLap4_isBigO (contDiff_testFunU4.of_le (by simp)) (1 / 4, 1 / 4) ε).congr'
    (Filter.Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  obtain ⟨hx0, hx2, hx4, hx6⟩ := u4FactorX_derivs
  obtain ⟨hy0, hy2, hy4, hy6⟩ := u4FactorY_derivs
  have hx0' : iteratedDeriv 0 u4FactorX (1 / 4) = Real.sqrt 2 / 2 := by
    rw [iteratedDeriv_zero, hx0]; norm_num
  have hy0' : iteratedDeriv 0 u4FactorY (1 / 4) = 0 := by
    rw [iteratedDeriv_zero, hy0]
  rw [testFunU4_eq_sep]
  simp only [partialDeriv2D_mul_sep, hx0', hx2, hx4, hx6, hy0', hy2, hy4, hy6]
  dsimp only [polySec6Lap4U4]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  ring

/-- **Root structure and optimal shape parameter for Lap Order-4 on `u₄`** (line 826):
$P_2(z)$ has two positive roots $z_2 \in (3, 4)$ (near $3.3390$) and $z_1 \in (18, 19)$
(near $18.4993$), yielding an optimal shape parameter $\varepsilon^* = \sqrt{z_2} \in (7/4, 2)$
(near $1.8273$). -/
theorem polySec6Lap4U4_roots_and_opt :
    (∃ z₂, 3 < z₂ ∧ z₂ < 4 ∧ polySec6Lap4U4.eval z₂ = 0) ∧
    (∃ z₁, 18 < z₁ ∧ z₁ < 19 ∧ polySec6Lap4U4.eval z₁ = 0) ∧
    (∃ εStar, IsOptimalShapeParam polySec6Lap4U4 εStar ∧ 7 / 4 < εStar ∧ εStar < 2) := by
  let Q : Polynomial ℝ :=
    Polynomial.C (99 * Real.pi ^ 5 + 985 * Real.pi ^ 3 / 2 + 5129 * Real.pi / 16) +
      Polynomial.C (-470 * Real.pi ^ 3 - 1205 * Real.pi / 2) * Polynomial.X +
      Polynomial.C (240 * Real.pi) * Polynomial.X ^ 2
  have hk_pos : 0 < Real.sqrt 2 * Real.exp (-1 / 16) :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.exp_pos _)
  have hPQ : ∀ z : ℝ, polySec6Lap4U4.eval z =
      (Real.sqrt 2 * Real.exp (-1 / 16)) * Q.eval z := by
    intro z
    dsimp only [polySec6Lap4U4, Q]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
    ring
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  have hpi_pos : 0 < Real.pi := by linarith
  have hpi2_lo : (98596 / 10000 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < 99225 / 10000 := by nlinarith
  have hQ_eq : ∀ z : ℝ, Q.eval z =
      Real.pi * (99 * (Real.pi ^ 2) ^ 2 + (985 / 2 - 470 * z) * Real.pi ^ 2 +
        (5129 / 16 - (1205 / 2) * z + 240 * z ^ 2)) := by
    intro z; dsimp only [Q]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
    ring
  obtain ⟨z₂, hz₂a, hz₂b, hz₂Q⟩ := exists_root_Ioo_of_change_sign' (by norm_num : (49 / 16 : ℝ) < 4)
    (by rw [hQ_eq]; refine mul_pos hpi_pos ?_; nlinarith)
    (by rw [hQ_eq]; refine mul_neg_of_pos_of_neg hpi_pos ?_; nlinarith)
  obtain ⟨z₁, hz₁a, hz₁b, hz₁Q⟩ := exists_root_Ioo_of_change_sign (by norm_num : (18 : ℝ) < 19)
    (by rw [hQ_eq]; refine mul_neg_of_pos_of_neg hpi_pos ?_; nlinarith)
    (by rw [hQ_eq]; refine mul_pos hpi_pos ?_; nlinarith)
  have hz₂ : polySec6Lap4U4.eval z₂ = 0 := by rw [hPQ, hz₂Q, mul_zero]
  have hz₁ : polySec6Lap4U4.eval z₁ = 0 := by rw [hPQ, hz₁Q, mul_zero]
  refine ⟨⟨z₂, by linarith, hz₂b, hz₂⟩, ⟨z₁, hz₁a, hz₁b, hz₁⟩,
    ⟨Real.sqrt z₂, isOptimalShapeParam_of_root (by linarith) hz₂, ?_, ?_⟩⟩
  · rw [show (7 / 4 : ℝ) = Real.sqrt (49 / 16) by
      rw [show (49 / 16 : ℝ) = (7 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) hz₂a
  · rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by linarith) hz₂b

/-! ### 7. Case 4: Order-4 2D-Laplacian on `u₅` at `(0, 0)` (Lines 826–833) -/

/-- Exact leading-order LTE quadratic polynomial $P_2(z)$ ($z = \varepsilon^2$) for the Order-4
2D-Laplacian RBF-HFD formula on $u_5(x, y)$ at $(0, 0)$:
$a_0 = \frac{282820141259765625}{294313621587817417}$,
$a_1 = -\frac{33033466796875}{3004150512793}$,
$a_2 = \frac{1756875000}{30664297}$. -/
noncomputable def polySec6Lap4U5 : Polynomial ℝ :=
  Polynomial.C (282820141259765625 / 294313621587817417 : ℝ) +
    Polynomial.C (-33033466796875 / 3004150512793 : ℝ) * Polynomial.X +
    Polynomial.C (1756875000 / 30664297 : ℝ) * Polynomial.X ^ 2

private lemma testFunU5_y_derivs (x : ℝ) :
    let c : ℝ := 25 + (x - 1 / 5) ^ 2
    testFunU5 (x, 0) = 25 / c ∧
    iteratedDeriv 2 (fun y : ℝ ↦ testFunU5 (x, y)) 0 = -100 / c ^ 2 ∧
    iteratedDeriv 4 (fun y : ℝ ↦ testFunU5 (x, y)) 0 = 2400 / c ^ 3 ∧
    iteratedDeriv 6 (fun y : ℝ ↦ testFunU5 (x, y)) 0 = -144000 / c ^ 4 := by
  intro c
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hD_pos : ∀ y : ℝ, c + 2 * y ^ 2 ≠ 0 := fun y ↦ by positivity
  have hD : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ c + 2 * t ^ 2) (4 * y) y := fun y ↦
    hasDerivAt_congr_deriv
      (((hasDerivAt_pow_fun (hasDerivAt_id y) 2).const_mul 2).const_add c)
      (by simp only [id_eq]; ring)
  have hd1 : deriv (fun y : ℝ ↦ testFunU5 (x, y)) =
      fun y : ℝ ↦ (-100 * y) / (c + 2 * y ^ 2) ^ 2 := by
    ext y
    have h := (hasDerivAt_const y (25 : ℝ)).div (hD y) (hD_pos y)
    have hfun : (fun t : ℝ ↦ testFunU5 (x, t)) =
        (fun _ : ℝ ↦ (25 : ℝ)) / (fun t : ℝ ↦ c + 2 * t ^ 2) := by
      ext t; rw [testFunU5_def]; dsimp [c]
    rw [hfun, h.deriv]
    field_simp [hD_pos y]; ring
  have hd2 : iteratedDeriv 2 (fun y : ℝ ↦ testFunU5 (x, y)) =
      fun y : ℝ ↦ (600 * y ^ 2 - 100 * c) / (c + 2 * y ^ 2) ^ 3 := by
    ext y; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have hnum : HasDerivAt (fun t : ℝ ↦ -100 * t) (-100) y :=
      hasDerivAt_congr_deriv ((hasDerivAt_id y).const_mul (-100 : ℝ)) (by ring)
    have hden : HasDerivAt (fun t : ℝ ↦ (c + 2 * t ^ 2) ^ 2)
        (2 * (c + 2 * y ^ 2) * (4 * y)) y :=
      hasDerivAt_congr_deriv (hasDerivAt_pow_fun (hD y) 2) (by simp)
    have h := hnum.div hden (pow_ne_zero 2 (hD_pos y))
    rw [show (fun t : ℝ ↦ (-100 * t) / (c + 2 * t ^ 2) ^ 2) =
        (fun t : ℝ ↦ -100 * t) / (fun t : ℝ ↦ (c + 2 * t ^ 2) ^ 2) from rfl, h.deriv]
    field_simp [hD_pos y]; ring
  have hd3 : iteratedDeriv 3 (fun y : ℝ ↦ testFunU5 (x, y)) =
      fun y : ℝ ↦ (-4800 * y ^ 3 + 2400 * c * y) / (c + 2 * y ^ 2) ^ 4 := by
    ext y; rw [iteratedDeriv_succ, hd2]
    have hnum : HasDerivAt (fun t : ℝ ↦ 600 * t ^ 2 - 100 * c) (1200 * y) y :=
      hasDerivAt_congr_deriv
        (((hasDerivAt_pow_fun (hasDerivAt_id y) 2).const_mul 600).sub_const (100 * c))
        (by simp only [id_eq]; ring)
    have hden : HasDerivAt (fun t : ℝ ↦ (c + 2 * t ^ 2) ^ 3)
        (3 * (c + 2 * y ^ 2) ^ 2 * (4 * y)) y :=
      hasDerivAt_congr_deriv (hasDerivAt_pow_fun (hD y) 3) (by simp)
    have h := hnum.div hden (pow_ne_zero 3 (hD_pos y))
    rw [show (fun t : ℝ ↦ (600 * t ^ 2 - 100 * c) / (c + 2 * t ^ 2) ^ 3) =
        (fun t : ℝ ↦ 600 * t ^ 2 - 100 * c) / (fun t : ℝ ↦ (c + 2 * t ^ 2) ^ 3) from rfl, h.deriv]
    field_simp [hD_pos y]; ring
  have hd4 : iteratedDeriv 4 (fun y : ℝ ↦ testFunU5 (x, y)) =
      fun y : ℝ ↦ (48000 * y ^ 4 - 48000 * c * y ^ 2 + 2400 * c ^ 2) /
        (c + 2 * y ^ 2) ^ 5 := by
    ext y; rw [iteratedDeriv_succ, hd3]
    have hnum : HasDerivAt (fun t : ℝ ↦ -4800 * t ^ 3 + 2400 * c * t)
        (-14400 * y ^ 2 + 2400 * c) y :=
      hasDerivAt_congr_deriv
        (((hasDerivAt_pow_fun (hasDerivAt_id y) 3).const_mul (-4800)).add
          ((hasDerivAt_id y).const_mul (2400 * c))) (by simp; ring)
    have hden : HasDerivAt (fun t : ℝ ↦ (c + 2 * t ^ 2) ^ 4)
        (4 * (c + 2 * y ^ 2) ^ 3 * (4 * y)) y :=
      hasDerivAt_congr_deriv (hasDerivAt_pow_fun (hD y) 4) (by simp)
    have h := hnum.div hden (pow_ne_zero 4 (hD_pos y))
    rw [show (fun t : ℝ ↦ (-4800 * t ^ 3 + 2400 * c * t) / (c + 2 * t ^ 2) ^ 4) =
        (fun t : ℝ ↦ -4800 * t ^ 3 + 2400 * c * t) / (fun t : ℝ ↦ (c + 2 * t ^ 2) ^ 4) from rfl,
      h.deriv]
    field_simp [hD_pos y]; ring
  have hd5 : iteratedDeriv 5 (fun y : ℝ ↦ testFunU5 (x, y)) =
      fun y : ℝ ↦ (-576000 * y ^ 5 + 960000 * c * y ^ 3 - 144000 * c ^ 2 * y) /
        (c + 2 * y ^ 2) ^ 6 := by
    ext y; rw [iteratedDeriv_succ, hd4]
    have hnum : HasDerivAt (fun t : ℝ ↦ 48000 * t ^ 4 - 48000 * c * t ^ 2 + 2400 * c ^ 2)
        (192000 * y ^ 3 - 96000 * c * y) y :=
      hasDerivAt_congr_deriv
        ((((hasDerivAt_pow_fun (hasDerivAt_id y) 4).const_mul 48000).sub
          ((hasDerivAt_pow_fun (hasDerivAt_id y) 2).const_mul (48000 * c))).add_const
            (2400 * c ^ 2)) (by simp; ring)
    have hden : HasDerivAt (fun t : ℝ ↦ (c + 2 * t ^ 2) ^ 5)
        (5 * (c + 2 * y ^ 2) ^ 4 * (4 * y)) y :=
      hasDerivAt_congr_deriv (hasDerivAt_pow_fun (hD y) 5) (by simp)
    have h := hnum.div hden (pow_ne_zero 5 (hD_pos y))
    rw [show (fun t : ℝ ↦ (48000 * t ^ 4 - 48000 * c * t ^ 2 + 2400 * c ^ 2) /
          (c + 2 * t ^ 2) ^ 5) =
        (fun t : ℝ ↦ 48000 * t ^ 4 - 48000 * c * t ^ 2 + 2400 * c ^ 2) /
        (fun t : ℝ ↦ (c + 2 * t ^ 2) ^ 5) from rfl, h.deriv]
    field_simp [hD_pos y]; ring
  have hd6_0 : iteratedDeriv 6 (fun y : ℝ ↦ testFunU5 (x, y)) 0 = -144000 / c ^ 4 := by
    rw [iteratedDeriv_succ, hd5]
    have hnum : HasDerivAt (fun t : ℝ ↦
        -576000 * t ^ 5 + 960000 * c * t ^ 3 - 144000 * c ^ 2 * t) (-144000 * c ^ 2) 0 :=
      hasDerivAt_congr_deriv
        ((((hasDerivAt_pow_fun (hasDerivAt_id (0 : ℝ)) 5).const_mul (-576000)).add
          ((hasDerivAt_pow_fun (hasDerivAt_id (0 : ℝ)) 3).const_mul (960000 * c))).sub
          ((hasDerivAt_id (0 : ℝ)).const_mul (144000 * c ^ 2))) (by simp)
    have hden : HasDerivAt (fun t : ℝ ↦ (c + 2 * t ^ 2) ^ 6) 0 0 :=
      hasDerivAt_congr_deriv (hasDerivAt_pow_fun (hD 0) 6) (by simp)
    have h := hnum.div hden (pow_ne_zero 6 (hD_pos 0))
    rw [show (fun y : ℝ ↦ (-576000 * y ^ 5 + 960000 * c * y ^ 3 - 144000 * c ^ 2 * y) /
          (c + 2 * y ^ 2) ^ 6) =
        (fun t : ℝ ↦ -576000 * t ^ 5 + 960000 * c * t ^ 3 - 144000 * c ^ 2 * t) /
        (fun t : ℝ ↦ (c + 2 * t ^ 2) ^ 6) from rfl, h.deriv]
    field_simp [hc_pos.ne']; ring
  refine ⟨by rw [testFunU5_def]; dsimp [c]; ring, ?_, ?_, hd6_0⟩
  · rw [hd2]; field_simp [hc_pos.ne']; ring
  · rw [hd4]; field_simp [hc_pos.ne']; ring

private lemma deriv_inv_pow_quad (A : ℝ) (k : ℕ) (x : ℝ) :
    deriv (fun t : ℝ ↦ A / (25 + (t - 1 / 5) ^ 2) ^ k) x =
      (-2 * (k : ℝ) * A * (x - 1 / 5)) / (25 + (x - 1 / 5) ^ 2) ^ (k + 1) := by
  cases k with
  | zero => simp
  | succ k =>
    have hc_pos : ∀ t : ℝ, 25 + (t - 1 / 5) ^ 2 ≠ 0 := fun t ↦ by positivity
    have hlin : HasDerivAt (fun s : ℝ ↦ s - 1 / 5) 1 x :=
      hasDerivAt_congr_deriv ((hasDerivAt_id x).sub_const (1 / 5 : ℝ)) (by ring)
    have hquad : HasDerivAt (fun s : ℝ ↦ 25 + (s - 1 / 5) ^ 2) (2 * (x - 1 / 5)) x :=
      hasDerivAt_congr_deriv ((hasDerivAt_pow_fun hlin 2).const_add (25 : ℝ)) (by ring)
    have hden : HasDerivAt (fun t : ℝ ↦ (25 + (t - 1 / 5) ^ 2) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (25 + (x - 1 / 5) ^ 2) ^ k * (2 * (x - 1 / 5))) x :=
      hasDerivAt_congr_deriv (hasDerivAt_pow_fun hquad (k + 1)) (by simp)
    have h := (hasDerivAt_const x A).div hden (pow_ne_zero (k + 1) (hc_pos x))
    rw [show (fun t : ℝ ↦ A / (25 + (t - 1 / 5) ^ 2) ^ (k + 1)) =
        (fun _ : ℝ ↦ A) / (fun t : ℝ ↦ (25 + (t - 1 / 5) ^ 2) ^ (k + 1)) from rfl, h.deriv]
    have hne : 25 + (x - 1 / 5) ^ 2 ≠ 0 := hc_pos x
    push_cast; field_simp [hne]; ring

private lemma deriv_lin_inv_pow_quad (A B : ℝ) (k : ℕ) (x : ℝ) :
    deriv (fun t : ℝ ↦ (A * (t - 1 / 5) + B) / (25 + (t - 1 / 5) ^ 2) ^ k) x =
      (A * (25 + (x - 1 / 5) ^ 2) - 2 * (k : ℝ) * (x - 1 / 5) * (A * (x - 1 / 5) + B)) /
        (25 + (x - 1 / 5) ^ 2) ^ (k + 1) := by
  cases k with
  | zero =>
    have hlin : HasDerivAt (fun s : ℝ ↦ s - 1 / 5) 1 x :=
      hasDerivAt_congr_deriv ((hasDerivAt_id x).sub_const (1 / 5 : ℝ)) (by ring)
    have hnum : HasDerivAt (fun t : ℝ ↦ A * (t - 1 / 5) + B) A x :=
      hasDerivAt_congr_deriv ((hlin.const_mul A).add_const B) (by ring)
    have hne : 25 + (x - 1 / 5) ^ 2 ≠ 0 := by positivity
    simp only [pow_zero, div_one, Nat.cast_zero, zero_add, pow_one]
    rw [hnum.deriv]
    field_simp [hne]; ring
  | succ k =>
    have hc_pos : ∀ t : ℝ, 25 + (t - 1 / 5) ^ 2 ≠ 0 := fun t ↦ by positivity
    have hlin : HasDerivAt (fun s : ℝ ↦ s - 1 / 5) 1 x :=
      hasDerivAt_congr_deriv ((hasDerivAt_id x).sub_const (1 / 5 : ℝ)) (by ring)
    have hnum : HasDerivAt (fun t : ℝ ↦ A * (t - 1 / 5) + B) A x :=
      hasDerivAt_congr_deriv ((hlin.const_mul A).add_const B) (by ring)
    have hquad : HasDerivAt (fun s : ℝ ↦ 25 + (s - 1 / 5) ^ 2) (2 * (x - 1 / 5)) x :=
      hasDerivAt_congr_deriv ((hasDerivAt_pow_fun hlin 2).const_add (25 : ℝ)) (by ring)
    have hden : HasDerivAt (fun t : ℝ ↦ (25 + (t - 1 / 5) ^ 2) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (25 + (x - 1 / 5) ^ 2) ^ k * (2 * (x - 1 / 5))) x :=
      hasDerivAt_congr_deriv (hasDerivAt_pow_fun hquad (k + 1)) (by simp)
    have h := hnum.div hden (pow_ne_zero (k + 1) (hc_pos x))
    rw [show (fun t : ℝ ↦ (A * (t - 1 / 5) + B) / (25 + (t - 1 / 5) ^ 2) ^ (k + 1)) =
        (fun t : ℝ ↦ A * (t - 1 / 5) + B) / (fun t : ℝ ↦ (25 + (t - 1 / 5) ^ 2) ^ (k + 1)) from rfl,
      h.deriv]
    have hne : 25 + (x - 1 / 5) ^ 2 ≠ 0 := hc_pos x
    push_cast; field_simp [hne]; ring

private lemma testFunU5_lte_coeffs_at_zero :
    -240 * (partialDeriv2D 2 0 testFunU5 (0, 0) + partialDeriv2D 0 2 testFunU5 (0, 0)) =
      1756875000 / 30664297 ∧
    -75 * (partialDeriv2D 4 0 testFunU5 (0, 0) + partialDeriv2D 0 4 testFunU5 (0, 0)) +
      130 * partialDeriv2D 2 2 testFunU5 (0, 0) =
      -33033466796875 / 3004150512793 ∧
    -3 * (partialDeriv2D 6 0 testFunU5 (0, 0) + partialDeriv2D 0 6 testFunU5 (0, 0)) +
      5 * (partialDeriv2D 2 4 testFunU5 (0, 0) + partialDeriv2D 4 2 testFunU5 (0, 0)) =
      282820141259765625 / 294313621587817417 := by
  have hy0 : (fun x : ℝ ↦ testFunU5 (x, 0)) = fun x : ℝ ↦ 25 / (25 + (x - 1 / 5) ^ 2) ^ 1 := by
    ext x; rw [testFunU5_def]; ring
  have hy2 : (fun x : ℝ ↦ iteratedDeriv 2 (fun y : ℝ ↦ testFunU5 (x, y)) 0) =
      fun x : ℝ ↦ -100 / (25 + (x - 1 / 5) ^ 2) ^ 2 := by
    ext x; exact (testFunU5_y_derivs x).2.1
  have hy4 : (fun x : ℝ ↦ iteratedDeriv 4 (fun y : ℝ ↦ testFunU5 (x, y)) 0) =
      fun x : ℝ ↦ 2400 / (25 + (x - 1 / 5) ^ 2) ^ 3 := by
    ext x; exact (testFunU5_y_derivs x).2.2.1
  have h_d2_inv : ∀ (A : ℝ) (k : ℕ) (x : ℝ),
      iteratedDeriv 2 (fun t : ℝ ↦ A / (25 + (t - 1 / 5) ^ 2) ^ k) x =
        (-2 * (k : ℝ) * A * (25 + (x - 1 / 5) ^ 2) +
          4 * (k : ℝ) * ((k : ℝ) + 1) * A * (x - 1 / 5) ^ 2) /
          (25 + (x - 1 / 5) ^ 2) ^ (k + 2) := by
    intro A k x
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun t : ℝ ↦ A / (25 + (t - 1 / 5) ^ 2) ^ k) =
        fun t : ℝ ↦ ((-2 * (k : ℝ) * A) * (t - 1 / 5) + 0) /
          (25 + (t - 1 / 5) ^ 2) ^ (k + 1) := by
      ext t; rw [deriv_inv_pow_quad]; ring
    rw [hd1, deriv_lin_inv_pow_quad]
    push_cast; ring
  have h_d4_inv : ∀ (A : ℝ) (k : ℕ) (x : ℝ),
      iteratedDeriv 4 (fun t : ℝ ↦ A / (25 + (t - 1 / 5) ^ 2) ^ k) x =
        (12 * (k : ℝ) * ((k : ℝ) + 1) * A * (25 + (x - 1 / 5) ^ 2) ^ 2 -
          48 * (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * A *
            (25 + (x - 1 / 5) ^ 2) * (x - 1 / 5) ^ 2 +
          16 * (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * A *
            (x - 1 / 5) ^ 4) /
          (25 + (x - 1 / 5) ^ 2) ^ (k + 4) := by
    intro A k x
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ A / (25 + (t - 1 / 5) ^ 2) ^ k) =
        fun t : ℝ ↦ (-2 * (k : ℝ) * A) / (25 + (t - 1 / 5) ^ 2) ^ (k + 1) +
          (4 * (k : ℝ) * ((k : ℝ) + 1) * A * (t - 1 / 5) ^ 2) /
            (25 + (t - 1 / 5) ^ 2) ^ (k + 2) := by
      ext t; rw [h_d2_inv]
      have hne : 25 + (t - 1 / 5) ^ 2 ≠ 0 := by positivity
      field_simp [hne]; ring
    have hd2_term2 : ∀ (C : ℝ) (m : ℕ) (t : ℝ),
        deriv (fun s : ℝ ↦ (C * (s - 1 / 5) ^ 2) / (25 + (s - 1 / 5) ^ 2) ^ (m + 1)) t =
          (2 * C * (t - 1 / 5) * (25 + (t - 1 / 5) ^ 2) -
            2 * ((m + 1 : ℕ) : ℝ) * C * (t - 1 / 5) ^ 3) /
            (25 + (t - 1 / 5) ^ 2) ^ (m + 2) := by
      intro C m t
      have hc_pos : 25 + (t - 1 / 5) ^ 2 ≠ 0 := by positivity
      have hlin : HasDerivAt (fun s : ℝ ↦ s - 1 / 5) 1 t :=
        hasDerivAt_congr_deriv ((hasDerivAt_id t).sub_const (1 / 5 : ℝ)) (by ring)
      have hnum : HasDerivAt (fun s : ℝ ↦ C * (s - 1 / 5) ^ 2) (2 * C * (t - 1 / 5)) t :=
        hasDerivAt_congr_deriv ((hasDerivAt_pow_fun hlin 2).const_mul C) (by simp; ring)
      have hquad : HasDerivAt (fun s : ℝ ↦ 25 + (s - 1 / 5) ^ 2) (2 * (t - 1 / 5)) t :=
        hasDerivAt_congr_deriv ((hasDerivAt_pow_fun hlin 2).const_add (25 : ℝ)) (by ring)
      have hden : HasDerivAt (fun s : ℝ ↦ (25 + (s - 1 / 5) ^ 2) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (25 + (t - 1 / 5) ^ 2) ^ m * (2 * (t - 1 / 5))) t :=
        hasDerivAt_congr_deriv (hasDerivAt_pow_fun hquad (m + 1)) (by simp)
      have h := hnum.div hden (pow_ne_zero (m + 1) hc_pos)
      rw [show (fun s : ℝ ↦ (C * (s - 1 / 5) ^ 2) / (25 + (s - 1 / 5) ^ 2) ^ (m + 1)) =
          (fun s : ℝ ↦ C * (s - 1 / 5) ^ 2) / (fun s : ℝ ↦ (25 + (s - 1 / 5) ^ 2) ^ (m + 1))
          from rfl, h.deriv]
      push_cast; field_simp [hc_pos]; ring
    have hd3 : deriv (iteratedDeriv 2 (fun t : ℝ ↦ A / (25 + (t - 1 / 5) ^ 2) ^ k)) =
        fun t : ℝ ↦
          ((12 * (k : ℝ) * ((k : ℝ) + 1) * A) * (t - 1 / 5) + 0) /
            (25 + (t - 1 / 5) ^ 2) ^ (k + 2) +
          (-8 * (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * A * (t - 1 / 5) ^ 3) /
            (25 + (t - 1 / 5) ^ 2) ^ (k + 3) := by
      ext t; rw [hd2]
      have hf1 : DifferentiableAt ℝ (fun s : ℝ ↦ (-2 * (k : ℝ) * A) /
          (25 + (s - 1 / 5) ^ 2) ^ (k + 1)) t := by fun_prop (disch := positivity)
      have hf2 : DifferentiableAt ℝ (fun s : ℝ ↦
          (4 * (k : ℝ) * ((k : ℝ) + 1) * A * (s - 1 / 5) ^ 2) /
            (25 + (s - 1 / 5) ^ 2) ^ (k + 2)) t := by fun_prop (disch := positivity)
      rw [show (fun s : ℝ ↦ (-2 * (k : ℝ) * A) / (25 + (s - 1 / 5) ^ 2) ^ (k + 1) +
          (4 * (k : ℝ) * ((k : ℝ) + 1) * A * (s - 1 / 5) ^ 2) /
            (25 + (s - 1 / 5) ^ 2) ^ (k + 2)) =
          (fun s : ℝ ↦ (-2 * (k : ℝ) * A) / (25 + (s - 1 / 5) ^ 2) ^ (k + 1)) +
          (fun s : ℝ ↦ (4 * (k : ℝ) * ((k : ℝ) + 1) * A * (s - 1 / 5) ^ 2) /
            (25 + (s - 1 / 5) ^ 2) ^ (k + 2)) from rfl,
        deriv_add hf1 hf2, deriv_inv_pow_quad, hd2_term2]
      have hne : 25 + (t - 1 / 5) ^ 2 ≠ 0 := by positivity
      push_cast; field_simp [hne]; ring
    rw [hd3]
    have hf1 : DifferentiableAt ℝ (fun s : ℝ ↦
        ((12 * (k : ℝ) * ((k : ℝ) + 1) * A) * (s - 1 / 5) + 0) /
          (25 + (s - 1 / 5) ^ 2) ^ (k + 2)) x := by fun_prop (disch := positivity)
    have hf2 : DifferentiableAt ℝ (fun s : ℝ ↦
        (-8 * (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * A * (s - 1 / 5) ^ 3) /
          (25 + (s - 1 / 5) ^ 2) ^ (k + 3)) x := by fun_prop (disch := positivity)
    have hd3_term3 :
        deriv (fun s : ℝ ↦ (-8 * (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * A *
          (s - 1 / 5) ^ 3) / (25 + (s - 1 / 5) ^ 2) ^ (k + 3)) x =
        (-24 * (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * A * (x - 1 / 5) ^ 2 *
          (25 + (x - 1 / 5) ^ 2) +
          16 * (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * A *
            (x - 1 / 5) ^ 4) / (25 + (x - 1 / 5) ^ 2) ^ (k + 4) := by
      have hc_pos : 25 + (x - 1 / 5) ^ 2 ≠ 0 := by positivity
      have hlin : HasDerivAt (fun s : ℝ ↦ s - 1 / 5) 1 x :=
        hasDerivAt_congr_deriv ((hasDerivAt_id x).sub_const (1 / 5 : ℝ)) (by ring)
      have hnum : HasDerivAt (fun s : ℝ ↦
          -8 * (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * A * (s - 1 / 5) ^ 3)
          (-24 * (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * A * (x - 1 / 5) ^ 2) x :=
        hasDerivAt_congr_deriv ((hasDerivAt_pow_fun hlin 3).const_mul
          (-8 * (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * A)) (by simp; ring)
      have hquad : HasDerivAt (fun s : ℝ ↦ 25 + (s - 1 / 5) ^ 2) (2 * (x - 1 / 5)) x :=
        hasDerivAt_congr_deriv ((hasDerivAt_pow_fun hlin 2).const_add (25 : ℝ)) (by ring)
      have hden : HasDerivAt (fun s : ℝ ↦ (25 + (s - 1 / 5) ^ 2) ^ (k + 3))
          (((k + 3 : ℕ) : ℝ) * (25 + (x - 1 / 5) ^ 2) ^ (k + 2) * (2 * (x - 1 / 5))) x :=
        hasDerivAt_congr_deriv (hasDerivAt_pow_fun hquad (k + 3)) (by simp)
      have h := hnum.div hden (pow_ne_zero (k + 3) hc_pos)
      rw [show (fun s : ℝ ↦ (-8 * (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * A *
          (s - 1 / 5) ^ 3) / (25 + (s - 1 / 5) ^ 2) ^ (k + 3)) =
          (fun s : ℝ ↦ -8 * (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * A * (s - 1 / 5) ^ 3) /
          (fun s : ℝ ↦ (25 + (s - 1 / 5) ^ 2) ^ (k + 3)) from rfl, h.deriv]
      push_cast; field_simp [hc_pos]; ring
    rw [show (fun t : ℝ ↦ ((12 * (k : ℝ) * ((k : ℝ) + 1) * A) * (t - 1 / 5) + 0) /
          (25 + (t - 1 / 5) ^ 2) ^ (k + 2) +
        (-8 * (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * A * (t - 1 / 5) ^ 3) /
          (25 + (t - 1 / 5) ^ 2) ^ (k + 3)) =
        (fun s : ℝ ↦ ((12 * (k : ℝ) * ((k : ℝ) + 1) * A) * (s - 1 / 5) + 0) /
          (25 + (s - 1 / 5) ^ 2) ^ (k + 2)) +
        (fun s : ℝ ↦ (-8 * (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * A * (s - 1 / 5) ^ 3) /
          (25 + (s - 1 / 5) ^ 2) ^ (k + 3)) from rfl,
      deriv_add hf1 hf2, deriv_lin_inv_pow_quad, hd3_term3]
    have hne : 25 + (x - 1 / 5) ^ 2 ≠ 0 := by positivity
    push_cast; field_simp [hne]; ring
  have hd60 : partialDeriv2D 6 0 testFunU5 (0, 0) =
      iteratedDeriv 4 (fun t : ℝ ↦ (150 : ℝ) / (25 + (t - 1 / 5) ^ 2) ^ 2) 0 +
      iteratedDeriv 4 (fun t : ℝ ↦ (-5000 : ℝ) / (25 + (t - 1 / 5) ^ 2) ^ 3) 0 := by
    simp only [partialDeriv2D_def, iteratedDeriv_zero]
    rw [hy0]
    have h6 : iteratedDeriv 6 (fun t : ℝ ↦ (25 : ℝ) / (25 + (t - 1 / 5) ^ 2) ^ 1) 0 =
        iteratedDeriv 4
          (iteratedDeriv 2 (fun t : ℝ ↦ (25 : ℝ) / (25 + (t - 1 / 5) ^ 2) ^ 1)) 0 := by
      rw [show (6 : ℕ) = 5 + 1 from rfl, iteratedDeriv_succ',
        show (5 : ℕ) = 4 + 1 from rfl, iteratedDeriv_succ']
      congr 1; ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h6]
    have hd2_eq : iteratedDeriv 2 (fun t : ℝ ↦ (25 : ℝ) / (25 + (t - 1 / 5) ^ 2) ^ 1) =
        (fun t : ℝ ↦ (150 : ℝ) / (25 + (t - 1 / 5) ^ 2) ^ 2 +
          (-5000 : ℝ) / (25 + (t - 1 / 5) ^ 2) ^ 3) := by
      ext t; rw [h_d2_inv]
      have hne : 25 + (t - 1 / 5) ^ 2 ≠ 0 := by positivity
      field_simp [hne]; ring
    have hf1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (150 : ℝ) / (25 + (t - 1 / 5) ^ 2) ^ 2) :=
      contDiff_const.div
        ((contDiff_const.add ((contDiff_id.sub contDiff_const).pow 2)).pow 2)
        (fun t ↦ by positivity)
    have hf2 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (-5000 : ℝ) / (25 + (t - 1 / 5) ^ 2) ^ 3) :=
      contDiff_const.div
        ((contDiff_const.add ((contDiff_id.sub contDiff_const).pow 2)).pow 3)
        (fun t ↦ by positivity)
    rw [hd2_eq,
      show (fun t : ℝ ↦ (150 : ℝ) / (25 + (t - 1 / 5) ^ 2) ^ 2 +
          (-5000 : ℝ) / (25 + (t - 1 / 5) ^ 2) ^ 3) =
        (fun t : ℝ ↦ (150 : ℝ) / (25 + (t - 1 / 5) ^ 2) ^ 2) +
        (fun t : ℝ ↦ (-5000 : ℝ) / (25 + (t - 1 / 5) ^ 2) ^ 3) from rfl,
      iteratedDeriv_add (hf1.contDiffAt.of_le (by simp)) (hf2.contDiffAt.of_le (by simp))]
  refine ⟨?_, ?_, ?_⟩
  · simp only [partialDeriv2D_def, iteratedDeriv_zero]
    rw [hy0, (testFunU5_y_derivs 0).2.1, h_d2_inv]; norm_num
  · simp only [partialDeriv2D_def, iteratedDeriv_zero]
    rw [hy0, (testFunU5_y_derivs 0).2.2.1, hy2, h_d4_inv, h_d2_inv]; norm_num
  · rw [hd60]
    simp only [partialDeriv2D_def, iteratedDeriv_zero]
    rw [(testFunU5_y_derivs 0).2.2.2, hy4, hy2, h_d4_inv, h_d4_inv, h_d4_inv, h_d2_inv]; norm_num

/-- Exact specialization of the Order-4 2D-Laplacian LTE to $u_5(x, y)$ at $(0, 0)$:
$\tau_0 = \frac{h^4}{480} P_2(\varepsilon^2) + O(h^6)$. -/
theorem lteLap4_testFunU5_isBigO (ε : ℝ) :
    (fun h : ℝ ↦ lap2DLTE ![orbAxis1, orbDiag1] ![orbAxis1]
        (fun i ↦ weightsLap4 (ε ^ 2 * h ^ 2) (Fin.castAdd 1 i))
        (fun k ↦ weightsLap4 (ε ^ 2 * h ^ 2) (Fin.natAdd 2 k)) testFunU5 (0, 0) h -
      (h ^ 4 / 480) * polySec6Lap4U5.eval (ε ^ 2)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 6 := by
  refine (lteLap4_isBigO (contDiff_testFunU5.of_le (by simp)) (0, 0) ε).congr'
    (Filter.Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  obtain ⟨hc2, hc1, hc0⟩ := testFunU5_lte_coeffs_at_zero
  dsimp only [polySec6Lap4U5]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  have hid :
      (h ^ 4 / 480) * (-240 * ε ^ 4 * (partialDeriv2D 2 0 testFunU5 (0, 0) +
          partialDeriv2D 0 2 testFunU5 (0, 0)) -
        75 * ε ^ 2 * (partialDeriv2D 4 0 testFunU5 (0, 0) +
          partialDeriv2D 0 4 testFunU5 (0, 0)) +
        130 * ε ^ 2 * partialDeriv2D 2 2 testFunU5 (0, 0) -
        3 * (partialDeriv2D 6 0 testFunU5 (0, 0) +
          partialDeriv2D 0 6 testFunU5 (0, 0)) +
        5 * (partialDeriv2D 2 4 testFunU5 (0, 0) +
          partialDeriv2D 4 2 testFunU5 (0, 0))) =
      (h ^ 4 / 480) *
        ((-3 * (partialDeriv2D 6 0 testFunU5 (0, 0) + partialDeriv2D 0 6 testFunU5 (0, 0)) +
            5 * (partialDeriv2D 2 4 testFunU5 (0, 0) + partialDeriv2D 4 2 testFunU5 (0, 0))) +
          (-75 * (partialDeriv2D 4 0 testFunU5 (0, 0) + partialDeriv2D 0 4 testFunU5 (0, 0)) +
            130 * partialDeriv2D 2 2 testFunU5 (0, 0)) * ε ^ 2 +
          (-240 * (partialDeriv2D 2 0 testFunU5 (0, 0) + partialDeriv2D 0 2 testFunU5 (0, 0))) *
            (ε ^ 2) ^ 2) := by
    ring
  rw [hid, hc0, hc1, hc2]

/-- **Witness to the $a_0 \leftrightarrow a_2$ coefficient swap in Section 6, lines 827–829**:
for $u_5(x, y)$ at $(0, 0)$, the true quadratic coefficients are
$a_0 = 282820141259765625 / 294313621587817417$ and $a_2 = 1756875000 / 30664297$ (swapped in
lines 827–829), and $-a_1 / (2 a_2) = 422828375 / 4406253744 \approx 0.09596096811$ matches
line 833 identically. -/
theorem paper_sec6_lap4_u5_coeff_swap_discrepancy :
    polySec6Lap4U5.coeff 0 = 282820141259765625 / 294313621587817417 ∧
    polySec6Lap4U5.coeff 2 = 1756875000 / 30664297 ∧
    polySec6Lap4U5.coeff 0 ≠ polySec6Lap4U5.coeff 2 ∧
    -polySec6Lap4U5.coeff 1 / (2 * polySec6Lap4U5.coeff 2) = 422828375 / 4406253744 := by
  simp only [polySec6Lap4U5, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
    Polynomial.coeff_X, Polynomial.coeff_X_pow]
  norm_num

/-- $P_2(z)$ for $u_5$ at $(0, 0)$ is strictly positive for all $z \in \mathbb{R}$ (negative
discriminant; confirming that $P_2(z) = 0$ has no real roots, line 829). -/
theorem polySec6Lap4U5_pos (z : ℝ) : 0 < polySec6Lap4U5.eval z := by
  dsimp only [polySec6Lap4U5]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  nlinarith [sq_nonneg (z - 422828375 / 4406253744 : ℝ)]

/-- **Global minimum and optimal shape parameter for Lap Order-4 on `u₅`** (line 833):
$z^* = -a_1/(2a_2) = 422828375/4406253744$ globally minimizes $P_2(z)$, yielding
$\varepsilon^* = \sqrt{z^*} \in (3/10, 31/100)$ (near $0.30978$). -/
theorem polySec6Lap4U5_global_min_opt :
    IsOptimalShapeParam polySec6Lap4U5 (Real.sqrt (422828375 / 4406253744)) ∧
    3 / 10 < Real.sqrt (422828375 / 4406253744) ∧
    Real.sqrt (422828375 / 4406253744) < 31 / 100 := by
  have hopt : IsOptimalShapeParam polySec6Lap4U5 (Real.sqrt (422828375 / 4406253744)) := by
    have hv : (422828375 / 4406253744 : ℝ) =
        -(-33033466796875 / 3004150512793) / (2 * (1756875000 / 30664297)) := by norm_num
    rw [hv]
    exact isOptimalShapeParam_of_quad_vertex (by norm_num) (by norm_num)
  refine ⟨hopt, ?_, ?_⟩
  · rw [show (3 / 10 : ℝ) = Real.sqrt (9 / 100) by
      rw [show (9 / 100 : ℝ) = (3 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (31 / 100 : ℝ) = Real.sqrt (961 / 10000) by
      rw [show (961 / 10000 : ℝ) = (31 / 100) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end Papers.arxiv_2412_10036
