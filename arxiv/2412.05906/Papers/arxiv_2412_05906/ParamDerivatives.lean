module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucky Li, "Reinforcement Learning for a
   Discrete-Time Linear-Quadratic Control Problem with an Application", arXiv:2412.05906 (v2),
   https://arxiv.org/abs/2412.05906v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2412_05906.AlgorithmDesign

/-!
# Entrywise Actor--Critic Value Derivatives and Counterexamples

This module formalizes the exact entrywise partial derivatives of `repairedParamValueMatrix` and
`paramValueConst` with respect to `\theta_1, \dots, \theta_5` in Section 4.2
(`LQMVL20250202.tex:558–575`, `arXiv:2412.05906v2`), together with concrete counterexamples
(`param_derivatives_paper_counterexample`) refuting the printed partial-derivative displays.

## Main declarations

* `Papers.arxiv_2412_05906.repairedParamP00Deriv1`,
  `Papers.arxiv_2412_05906.repairedParamP01Deriv2`,
  `Papers.arxiv_2412_05906.repairedParamP11Deriv1`,
  `Papers.arxiv_2412_05906.repairedParamP11Deriv2`,
  `Papers.arxiv_2412_05906.repairedParamP11Deriv3`,
  `Papers.arxiv_2412_05906.repairedParamP11Deriv4`,
  `Papers.arxiv_2412_05906.repairedParamP11Deriv5`: closed-form entrywise partial derivatives of
  `repairedParamValueMatrix`.
* `Papers.arxiv_2412_05906.hasDerivAt_paramP00`,
  `Papers.arxiv_2412_05906.hasDerivAt_paramP01`,
  `Papers.arxiv_2412_05906.hasDerivAt_paramP11_theta1`,
  `Papers.arxiv_2412_05906.hasDerivAt_paramP11_theta2`,
  `Papers.arxiv_2412_05906.hasDerivAt_paramP11_theta3`,
  `Papers.arxiv_2412_05906.hasDerivAt_paramP11_theta4`,
  `Papers.arxiv_2412_05906.hasDerivAt_paramP11_theta5`,
  `Papers.arxiv_2412_05906.hasDerivAt_paramValueConst_theta1`,
  `Papers.arxiv_2412_05906.hasDerivAt_paramValueConst_theta4`: exact `HasDerivAt` identities for
  all matrix entries and logarithmic offsets in `repairedParamValueFunction`.
* `Papers.arxiv_2412_05906.param_derivatives_paper_counterexample`: concrete counterexamples
  refuting the printed partial-derivative displays in Section 4.2.

## Source correspondence

* Section 4.2 (`\label{eq:j_theta}`, `\label{eq:dtheta1}`--`\label{eq:dtheta5}`, lines 558--575) of
  `LQMVL20250202.tex` (`arXiv:2412.05906v2`).

## Formalization Notes

* In `LQMVL20250202.tex:549–575` (`arXiv:2412.05906v2`): (i) `\partial P_{t,12} / \partial \theta_2`
  omits the minus sign from `-2\theta_2^{T-t} x_t l_t`; (ii) `\partial P_{t,22} / \partial \theta_4`
  writes `\theta_3` instead of `\theta_3^2`; (iii) `\label{eq:dtheta3}`--`\label{eq:dtheta5}` write
  `x_{t+1}^2, x_t^2` instead of `l_{t+1}^2, l_t^2`; and (iv) `\label{eq:dtheta1}` and
  `\label{eq:dtheta4}` omit the derivatives of the logarithmic constant terms in `J^\theta`. See
  `param_derivatives_paper_counterexample`.
-/

@[expose] public section

noncomputable section

open Real
open scoped RealInnerProductSpace

namespace Papers.arxiv_2412_05906

/-- Closed-form partial derivative
`\partial P_{t,00} / \partial \theta_1 = (T - t)\theta_1^{T-t-1}`. -/
def repairedParamP00Deriv1 (T t : ℕ) (θ1 : ℝ) : ℝ :=
  ((T - t : ℕ) : ℝ) * θ1 ^ (T - t - 1)

theorem repairedParamP00Deriv1_def (T t : ℕ) (θ1 : ℝ) :
    repairedParamP00Deriv1 T t θ1 = ((T - t : ℕ) : ℝ) * θ1 ^ (T - t - 1) := rfl

/-- Closed-form partial derivative
`\partial P_{t,01} / \partial \theta_2 = -(T - t)\theta_2^{T-t-1}`. -/
def repairedParamP01Deriv2 (T t : ℕ) (θ2 : ℝ) : ℝ :=
  -(((T - t : ℕ) : ℝ) * θ2 ^ (T - t - 1))

theorem repairedParamP01Deriv2_def (T t : ℕ) (θ2 : ℝ) :
    repairedParamP01Deriv2 T t θ2 = -(((T - t : ℕ) : ℝ) * θ2 ^ (T - t - 1)) := rfl

/-- Closed-form partial derivative `\partial P_{t,11} / \partial \theta_1` of
`repairedParamValueMatrix`. -/
def repairedParamP11Deriv1 (T t : ℕ) (θ1 θ2 θ3 θ4 θ5 : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico t T,
    ((T - j - 1 : ℕ) : ℝ) * θ1⁻¹ * (θ2 ^ 2 / θ1) ^ (T - j - 1) *
      θ3 ^ 2 * θ4 * θ5 ^ (j - t)

theorem repairedParamP11Deriv1_def (T t : ℕ) (θ1 θ2 θ3 θ4 θ5 : ℝ) :
    repairedParamP11Deriv1 T t θ1 θ2 θ3 θ4 θ5 =
      ∑ j ∈ Finset.Ico t T,
        ((T - j - 1 : ℕ) : ℝ) * θ1⁻¹ * (θ2 ^ 2 / θ1) ^ (T - j - 1) *
          θ3 ^ 2 * θ4 * θ5 ^ (j - t) := rfl

/-- Closed-form partial derivative `\partial P_{t,11} / \partial \theta_2` of
`repairedParamValueMatrix`. -/
def repairedParamP11Deriv2 (T t : ℕ) (θ1 θ2 θ3 θ4 θ5 : ℝ) : ℝ :=
  -(∑ j ∈ Finset.Ico t T,
    ((T - j - 1 : ℕ) : ℝ) * (2 * θ2⁻¹) * (θ2 ^ 2 / θ1) ^ (T - j - 1) *
      θ3 ^ 2 * θ4 * θ5 ^ (j - t))

theorem repairedParamP11Deriv2_def (T t : ℕ) (θ1 θ2 θ3 θ4 θ5 : ℝ) :
    repairedParamP11Deriv2 T t θ1 θ2 θ3 θ4 θ5 =
      -(∑ j ∈ Finset.Ico t T,
        ((T - j - 1 : ℕ) : ℝ) * (2 * θ2⁻¹) * (θ2 ^ 2 / θ1) ^ (T - j - 1) *
          θ3 ^ 2 * θ4 * θ5 ^ (j - t)) := rfl

/-- Closed-form partial derivative `\partial P_{t,11} / \partial \theta_3` of
`repairedParamValueMatrix`. -/
def repairedParamP11Deriv3 (T t : ℕ) (θ1 θ2 θ3 θ4 θ5 : ℝ) : ℝ :=
  -(∑ j ∈ Finset.Ico t T,
    (θ2 ^ 2 / θ1) ^ (T - j - 1) * (2 * θ3) * θ4 * θ5 ^ (j - t))

theorem repairedParamP11Deriv3_def (T t : ℕ) (θ1 θ2 θ3 θ4 θ5 : ℝ) :
    repairedParamP11Deriv3 T t θ1 θ2 θ3 θ4 θ5 =
      -(∑ j ∈ Finset.Ico t T,
        (θ2 ^ 2 / θ1) ^ (T - j - 1) * (2 * θ3) * θ4 * θ5 ^ (j - t)) := rfl

/-- Closed-form partial derivative `\partial P_{t,11} / \partial \theta_4` of
`repairedParamValueMatrix`. -/
def repairedParamP11Deriv4 (T t : ℕ) (θ1 θ2 θ3 θ5 : ℝ) : ℝ :=
  -(∑ j ∈ Finset.Ico t T,
    (θ2 ^ 2 / θ1) ^ (T - j - 1) * θ3 ^ 2 * θ5 ^ (j - t))

theorem repairedParamP11Deriv4_def (T t : ℕ) (θ1 θ2 θ3 θ5 : ℝ) :
    repairedParamP11Deriv4 T t θ1 θ2 θ3 θ5 =
      -(∑ j ∈ Finset.Ico t T,
        (θ2 ^ 2 / θ1) ^ (T - j - 1) * θ3 ^ 2 * θ5 ^ (j - t)) := rfl

/-- Closed-form partial derivative `\partial P_{t,11} / \partial \theta_5` of
`repairedParamValueMatrix`. -/
def repairedParamP11Deriv5 (T t : ℕ) (θ1 θ2 θ3 θ4 θ5 : ℝ) : ℝ :=
  -(∑ j ∈ Finset.Ico t T,
      ((j - t : ℕ) : ℝ) * (θ2 ^ 2 / θ1) ^ (T - j - 1) * θ3 ^ 2 * θ4 * θ5 ^ (j - t - 1)) +
    ((T - t : ℕ) : ℝ) * θ5 ^ (T - t - 1)

theorem repairedParamP11Deriv5_def (T t : ℕ) (θ1 θ2 θ3 θ4 θ5 : ℝ) :
    repairedParamP11Deriv5 T t θ1 θ2 θ3 θ4 θ5 =
      -(∑ j ∈ Finset.Ico t T,
          ((j - t : ℕ) : ℝ) * (θ2 ^ 2 / θ1) ^ (T - j - 1) * θ3 ^ 2 * θ4 * θ5 ^ (j - t - 1)) +
        ((T - t : ℕ) : ℝ) * θ5 ^ (T - t - 1) := rfl

/-- Exact partial derivative `∂P_{t,00} / ∂θ_1 = (T - t) θ_1^{T - t - 1}`. -/
theorem hasDerivAt_paramP00 (T t : ℕ) (θ1 : ℝ) :
    HasDerivAt (fun x ↦ x ^ (T - t)) (repairedParamP00Deriv1 T t θ1) θ1 :=
  hasDerivAt_pow (T - t) θ1

/-- Exact partial derivative `∂P_{t,01} / ∂θ_2 = -(T - t) θ_2^{T - t - 1}`
(restoring the minus sign omitted in the paper). -/
theorem hasDerivAt_paramP01 (T t : ℕ) (θ2 : ℝ) :
    HasDerivAt (fun x ↦ -(x ^ (T - t))) (repairedParamP01Deriv2 T t θ2) θ2 :=
  (hasDerivAt_pow (T - t) θ2).neg

/-- Exact partial derivative `∂P_{t,11} / ∂θ_1` of `repairedParamValueMatrix` with respect to
`θ_1 ≠ 0`. -/
theorem hasDerivAt_paramP11_theta1 (T t : ℕ) {θ1 : ℝ} (hθ1 : θ1 ≠ 0) (θ2 θ3 θ4 θ5 : ℝ) :
    HasDerivAt (fun x ↦ repairedParamValueMatrix T t x θ2 θ3 θ4 θ5 1 1)
      (repairedParamP11Deriv1 T t θ1 θ2 θ3 θ4 θ5) θ1 := by
  rw [repairedParamP11Deriv1_def]
  simp_rw [repairedParamValueMatrix_11]
  have hterm : ∀ j ∈ Finset.Ico t T,
      HasDerivAt (fun x : ℝ ↦ (θ2 ^ 2 / x) ^ (T - j - 1) * θ3 ^ 2 * θ4 * θ5 ^ (j - t))
        (-(((T - j - 1 : ℕ) : ℝ) * θ1⁻¹ * (θ2 ^ 2 / θ1) ^ (T - j - 1) *
          θ3 ^ 2 * θ4 * θ5 ^ (j - t))) θ1 := fun j _ ↦ by
    set k : ℕ := T - j - 1
    have hdiv : HasDerivAt (fun x : ℝ ↦ θ2 ^ 2 * x⁻¹) (θ2 ^ 2 * -(θ1 ^ 2)⁻¹) θ1 :=
      (hasDerivAt_inv hθ1).const_mul (θ2 ^ 2)
    have hpow : HasDerivAt (fun x : ℝ ↦ (θ2 ^ 2 / x) ^ k)
        (-((k : ℝ) * θ1⁻¹ * (θ2 ^ 2 / θ1) ^ k)) θ1 := by
      have hp := (hdiv.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ (div_eq_mul_inv (θ2 ^ 2) x).symm)).pow k
      refine hp.congr_deriv ?_
      cases k with
      | zero => simp
      | succ m =>
          simp only [Nat.add_sub_cancel, pow_succ]
          field_simp [hθ1]
    exact ((hpow.mul_const (θ3 ^ 2)).mul_const θ4).mul_const (θ5 ^ (j - t)) |>.congr_deriv
      (by ring)
  have hsum := (HasDerivAt.fun_sum hterm).neg.add_const (θ5 ^ (T - t))
  refine hsum.congr_deriv ?_
  rw [Finset.sum_neg_distrib, neg_neg]

/-- Exact partial derivative `∂P_{t,11} / ∂θ_2` of `repairedParamValueMatrix` with respect to
`θ_2 ≠ 0`. -/
theorem hasDerivAt_paramP11_theta2 (T t : ℕ) (θ1 : ℝ) {θ2 : ℝ} (hθ2 : θ2 ≠ 0) (θ3 θ4 θ5 : ℝ) :
    HasDerivAt (fun x ↦ repairedParamValueMatrix T t θ1 x θ3 θ4 θ5 1 1)
      (repairedParamP11Deriv2 T t θ1 θ2 θ3 θ4 θ5) θ2 := by
  rw [repairedParamP11Deriv2_def]
  simp_rw [repairedParamValueMatrix_11]
  refine (HasDerivAt.neg ?_).add_const (θ5 ^ (T - t))
  have hterm : ∀ j ∈ Finset.Ico t T,
      HasDerivAt (fun x : ℝ ↦ (x ^ 2 / θ1) ^ (T - j - 1) * θ3 ^ 2 * θ4 * θ5 ^ (j - t))
        (((T - j - 1 : ℕ) : ℝ) * (2 * θ2⁻¹) * (θ2 ^ 2 / θ1) ^ (T - j - 1) *
          θ3 ^ 2 * θ4 * θ5 ^ (j - t)) θ2 := fun j _ ↦ by
    set k : ℕ := T - j - 1
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / θ1) (2 * θ2 / θ1) θ2 := by
      simpa using (hasDerivAt_pow 2 θ2).div_const θ1
    have hpow : HasDerivAt (fun x : ℝ ↦ (x ^ 2 / θ1) ^ k)
        ((k : ℝ) * (2 * θ2⁻¹) * (θ2 ^ 2 / θ1) ^ k) θ2 := by
      refine (hsq.pow k).congr_deriv ?_
      cases k with
      | zero => simp
      | succ m =>
          simp only [Nat.add_sub_cancel, pow_succ]
          by_cases hθ1 : θ1 = 0
          · subst hθ1; simp
          · field_simp [hθ1, hθ2]
    exact ((hpow.mul_const (θ3 ^ 2)).mul_const θ4).mul_const (θ5 ^ (j - t)) |>.congr_deriv
      (by ring)
  convert HasDerivAt.fun_sum hterm using 1

/-- Exact partial derivative `∂P_{t,11} / ∂θ_3` of the repaired matrix `repairedParamValueMatrix`
with respect to `θ_3`. -/
theorem hasDerivAt_paramP11_theta3 (T t : ℕ) (θ1 θ2 θ3 θ4 θ5 : ℝ) :
    HasDerivAt (fun x ↦ repairedParamValueMatrix T t θ1 θ2 x θ4 θ5 1 1)
      (repairedParamP11Deriv3 T t θ1 θ2 θ3 θ4 θ5) θ3 := by
  rw [repairedParamP11Deriv3_def]
  simp_rw [repairedParamValueMatrix_11]
  refine (HasDerivAt.neg ?_).add_const (θ5 ^ (T - t))
  have hterm : ∀ j ∈ Finset.Ico t T,
      HasDerivAt (fun x : ℝ ↦ (θ2 ^ 2 / θ1) ^ (T - j - 1) * x ^ 2 * θ4 * θ5 ^ (j - t))
        ((θ2 ^ 2 / θ1) ^ (T - j - 1) * (2 * θ3) * θ4 * θ5 ^ (j - t)) θ3 := fun j _ ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * θ3) θ3 := by
      simpa using hasDerivAt_pow 2 θ3
    have h1 := hsq.const_mul ((θ2 ^ 2 / θ1) ^ (T - j - 1))
    have h2 := h1.mul_const θ4
    exact h2.mul_const (θ5 ^ (j - t))
  convert HasDerivAt.fun_sum hterm using 1

/-- Exact partial derivative `∂P_{t,11} / ∂θ_4` of the repaired matrix `repairedParamValueMatrix`
with respect to `θ_4`, carrying `θ_3^2` (correcting `θ_3` in the paper). -/
theorem hasDerivAt_paramP11_theta4 (T t : ℕ) (θ1 θ2 θ3 θ4 θ5 : ℝ) :
    HasDerivAt (fun x ↦ repairedParamValueMatrix T t θ1 θ2 θ3 x θ5 1 1)
      (repairedParamP11Deriv4 T t θ1 θ2 θ3 θ5) θ4 := by
  rw [repairedParamP11Deriv4_def]
  simp_rw [repairedParamValueMatrix_11]
  refine (HasDerivAt.neg ?_).add_const (θ5 ^ (T - t))
  have hterm : ∀ j ∈ Finset.Ico t T,
      HasDerivAt (fun x : ℝ ↦ (θ2 ^ 2 / θ1) ^ (T - j - 1) * θ3 ^ 2 * x * θ5 ^ (j - t))
        ((θ2 ^ 2 / θ1) ^ (T - j - 1) * θ3 ^ 2 * θ5 ^ (j - t)) θ4 := fun j _ ↦ by
    have h1 := (hasDerivAt_id θ4).const_mul ((θ2 ^ 2 / θ1) ^ (T - j - 1) * θ3 ^ 2)
    simpa [mul_assoc] using h1.mul_const (θ5 ^ (j - t))
  convert HasDerivAt.fun_sum hterm using 1

/-- Exact partial derivative `∂P_{t,11} / ∂θ_5` of the repaired matrix `repairedParamValueMatrix`
with respect to `θ_5`. -/
theorem hasDerivAt_paramP11_theta5 (T t : ℕ) (θ1 θ2 θ3 θ4 θ5 : ℝ) :
    HasDerivAt (fun x ↦ repairedParamValueMatrix T t θ1 θ2 θ3 θ4 x 1 1)
      (repairedParamP11Deriv5 T t θ1 θ2 θ3 θ4 θ5) θ5 := by
  rw [repairedParamP11Deriv5_def]
  simp_rw [repairedParamValueMatrix_11]
  refine (HasDerivAt.neg ?_).add (hasDerivAt_pow (T - t) θ5)
  have hterm : ∀ j ∈ Finset.Ico t T,
      HasDerivAt (fun x : ℝ ↦ (θ2 ^ 2 / θ1) ^ (T - j - 1) * θ3 ^ 2 * θ4 * x ^ (j - t))
        (((j - t : ℕ) : ℝ) * (θ2 ^ 2 / θ1) ^ (T - j - 1) * θ3 ^ 2 * θ4 * θ5 ^ (j - t - 1)) θ5 :=
    fun j _ ↦ by
      have hp := (hasDerivAt_pow (j - t) θ5).const_mul
        ((θ2 ^ 2 / θ1) ^ (T - j - 1) * θ3 ^ 2 * θ4)
      exact hp.congr_deriv (by ring)
  convert HasDerivAt.fun_sum hterm using 1

/-- Exact partial derivative of `paramValueConst` with respect to `θ_1 ≠ 0`. -/
theorem hasDerivAt_paramValueConst_theta1 (T t : ℕ) (lam : ℝ) {θ1 : ℝ} (hθ1 : θ1 ≠ 0) (θ4 : ℝ) :
    HasDerivAt (fun x ↦ paramValueConst T t lam x θ4)
      ((lam / 4) * θ1⁻¹ * ((T : ℝ) - t - 1) * ((T : ℝ) - t)) θ1 := by
  simp_rw [paramValueConst_def]
  have hlog := (((Real.hasDerivAt_log hθ1).const_mul (lam / 4)).mul_const
    ((T : ℝ) - t - 1)).mul_const ((T : ℝ) - t)
  exact (hlog.const_add (-(lam / 2) * Real.log θ4 * (T - t))).add_const
    ((lam / 2) * Real.log (1 / (Real.pi * lam)) * (T - t))

/-- Exact partial derivative of `paramValueConst` with respect to `θ_4 ≠ 0`. -/
theorem hasDerivAt_paramValueConst_theta4 (T t : ℕ) (lam θ1 : ℝ) {θ4 : ℝ} (hθ4 : θ4 ≠ 0) :
    HasDerivAt (fun x ↦ paramValueConst T t lam θ1 x)
      (-(lam / 2) * θ4⁻¹ * ((T : ℝ) - t)) θ4 := by
  simp_rw [paramValueConst_def]
  have hlog := ((Real.hasDerivAt_log hθ4).const_mul (-(lam / 2))).mul_const ((T : ℝ) - t)
  exact (hlog.add_const ((lam / 4) * Real.log θ1 * (T - t - 1) * (T - t))).add_const
    ((lam / 2) * Real.log (1 / (Real.pi * lam)) * (T - t))

/-- Counterexamples refuting the printed partial-derivative displays for `P_t^\theta` and
`J^\theta`:
(i) at `T = 2, t = 0, θ_2 = 1`, `∂P_{0,12}/∂θ_2 = -2 ≠ 2` (printed formula omits the minus sign);
(ii) at `T = 2, t = 0, θ = (1, 1, 2, 1, 1)`, the `j = 1` summand of `∂P_{0,22}/∂θ_4` has
coefficient `θ_3^2 = 4 ≠ 2 = θ_3` (printed formula omits the square on `θ_3`);
(iii) at `T = 1, t = 0, x = 1, l = 0`, `repairedParamValueFunction` is independent of `θ_5`
(`∂J^\theta_0 / ∂θ_5 = 0`), whereas `(∂P_{t,22}/∂θ_5) x_t^2 = 1 ≠ 0` when `x_t^2` replaces `l_t^2`;
(iv) at `T = 1, t = 0, lam = 2, θ_4 = 1, x = l = 0`, `∂(J^\theta_1 - J^\theta_0)/∂θ_4 = 1 ≠ 0`
due to the logarithmic constant term in `paramValueConst`. -/
theorem param_derivatives_paper_counterexample :
    deriv (fun θ2 : ℝ ↦ -(θ2 ^ 2)) 1 = -2 ∧
      deriv (fun θ2 : ℝ ↦ -(θ2 ^ 2)) 1 ≠ ((2 : ℕ) : ℝ) * (1 : ℝ) ^ (2 - 0 - 1) ∧
      deriv (fun θ4 : ℝ ↦ (1 ^ 2 / 1) ^ (2 - 1 - 1) * (2 : ℝ) ^ 2 * θ4 * 1 ^ (1 - 0)) 1 = 4 ∧
      deriv (fun θ4 : ℝ ↦ (1 ^ 2 / 1) ^ (2 - 1 - 1) * (2 : ℝ) ^ 2 * θ4 * 1 ^ (1 - 0)) 1 ≠
        (1 ^ 2 / 1) ^ (2 - 1 - 1) * (2 : ℝ) * 1 ^ (1 - 0) ∧
      deriv (fun θ5 : ℝ ↦ repairedParamValueFunction 1 0 1 1 1 1 1 θ5 1 0) 1 = 0 ∧
      deriv (fun θ5 : ℝ ↦ repairedParamValueMatrix 1 0 1 1 1 1 θ5 1 1) 1 * (1 : ℝ) ^ 2 = 1 ∧
      deriv (fun θ4 : ℝ ↦
        repairedParamValueFunction 1 1 2 1 1 1 θ4 1 0 0 -
          repairedParamValueFunction 1 0 2 1 1 1 θ4 1 0 0) 1 = 1 := by
  have h1 : deriv (fun θ2 : ℝ ↦ -(θ2 ^ 2)) 1 = -2 := by
    have hd := (hasDerivAt_paramP01 2 0 1).deriv
    exact hd.trans (by rw [repairedParamP01Deriv2_def]; norm_num)
  have h2 : deriv (fun θ4 : ℝ ↦ (1 ^ 2 / 1) ^ (2 - 1 - 1) * (2 : ℝ) ^ 2 * θ4 * 1 ^ (1 - 0)) 1 =
      4 := by
    have hpt : (fun θ4 : ℝ ↦ (1 ^ 2 / 1) ^ (2 - 1 - 1) * (2 : ℝ) ^ 2 * θ4 * 1 ^ (1 - 0)) =
        fun θ4 : ℝ ↦ 4 * θ4 := funext fun θ4 ↦ by norm_num
    rw [hpt, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
  have h3 : deriv (fun θ5 : ℝ ↦ repairedParamValueFunction 1 0 1 1 1 1 1 θ5 1 0) 1 = 0 := by
    have hpt : (fun θ5 : ℝ ↦ repairedParamValueFunction 1 0 1 1 1 1 1 θ5 1 0) =
        fun _ ↦ 1 + paramValueConst 1 0 1 1 1 := funext fun θ5 ↦ by
      rw [repairedParamValueFunction_def, inner_matrix_stateVec]
      simp
    rw [hpt, deriv_const]
  have h4 : deriv (fun θ5 : ℝ ↦ repairedParamValueMatrix 1 0 1 1 1 1 θ5 1 1) 1 * (1 : ℝ) ^ 2 =
      1 := by
    have hd := (hasDerivAt_paramP11_theta5 1 0 1 1 1 1 1).deriv
    rw [hd, repairedParamP11Deriv5_def]; simp
  have h5 : deriv (fun θ4 : ℝ ↦
      repairedParamValueFunction 1 1 2 1 1 1 θ4 1 0 0 -
        repairedParamValueFunction 1 0 2 1 1 1 θ4 1 0 0) 1 = 1 := by
    have hpt : (fun θ4 : ℝ ↦
        repairedParamValueFunction 1 1 2 1 1 1 θ4 1 0 0 -
          repairedParamValueFunction 1 0 2 1 1 1 θ4 1 0 0) =
        fun θ4 ↦ paramValueConst 1 1 2 1 θ4 - paramValueConst 1 0 2 1 θ4 := funext fun θ4 ↦ by
      simp [repairedParamValueFunction_def, inner_matrix_stateVec]
    rw [hpt]
    have hd := ((hasDerivAt_paramValueConst_theta4 1 1 2 1 (hθ4 := one_ne_zero)).sub
      (hasDerivAt_paramValueConst_theta4 1 0 2 1 (hθ4 := one_ne_zero))).deriv
    exact hd.trans (by norm_num)
  exact ⟨h1, by rw [h1]; norm_num, h2, by rw [h2]; norm_num, h3, h4, h5⟩

end Papers.arxiv_2412_05906
