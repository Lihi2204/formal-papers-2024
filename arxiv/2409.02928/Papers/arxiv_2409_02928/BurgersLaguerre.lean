module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Dattoli, Riccardo Droghei, Roberto
   Garra, "A note on exact results for Burgers-like equations involving Laguerre derivatives",
   arXiv:2409.02928 (v1), https://arxiv.org/abs/2409.02928. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_02928.TricomiLaguerre

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Burgers-Like and KdV-Like Equations Involving Laguerre and Linear Operators

Formalizes the exact separation-of-variables solution theorems of Sections 2 and 3 of
"A note on exact results for Burgers-like equations involving Laguerre derivatives"
(`arXiv:2409.02928v1`):
- Wazwaz's classical Burgers-like equation $u_t + (2 u_x / u) u_x - u_{xx} = 0$ with travelling-wave
  solution $u(x, t) = R e^{k x - r t}$ under $r = k^2$ (eqs. (2.2)--(2.3));
- the Laguerre Burgers-like equation $-{}_L\widehat{D}_t u + (2 u_x / u) u_x - u_{xx} = 0$ with
  exact Tricomi solution $u(x, t) = R e^{k x} C_0(r t)$ under $r = k^2$ (eqs. (2.4)--(2.5));
- Proposition 2.1 (eqs. (2.6)--(2.7)): the general operator Burgers-like equation
  $\widehat{O}_t u + (2 u_x / u) u_x - u_{xx} = 0$ with $u(x, t) = R e^{k x} f(-r t)$ when
  $\widehat{O}_t f(-r t) = -r f(-r t)$ and $r = k^2$;
- the third-order generalized Burgers-like equation
  $\widehat{O}_t u + (u - (u_x^2 + u_{xxx}) / u_{xx}) u_x + 2 u_{xx} = 0$ (eqs. (2.14)--(2.15));
- Remark 2.2 (eqs. (2.16)--(2.17)): the higher-power Burgers-like equation
  $-{}_L\widehat{D}_t u + (2 u_x / u)^n u_x - u_{xx} = 0$, proving exact Tricomi solutions under
  the repaired dispersion relation $r = 2^n k^{n + 1} - k^2$ and providing a counterexample to
  the source's printed relation $r = 2 k^{n + 1} - k^2$ at $n = 2, k = 1$;
- Korteweg--de Vries-like equations $-{}_L\widehat{D}_t u + (2 u_{xx} / u) u_x - u_{xxx} = 0$ and
  $\widehat{O}_t u + (2 u_{xx} / u) u_x - u_{xxx} = 0$ under $r = k^3$ (eqs. (2.18)--(2.20));
- Section 3 (eqs. (3.1)--(3.4) and Proposition 3.1):
  variable-coefficient Burgers equations $\widehat{O}_t u + k e^{-k x} u u_x - b(t) u_{xx} +
  r u = 0$ with $u(x, t) = e^{k x} f(-r t)$ and $b(t) = f(-r t)$, including $b(t) = C_0(r t)$.

## Main declarations

- `Papers.arxiv_2409_02928.operatorBurgersResidual`,
  `Papers.arxiv_2409_02928.operatorBurgers_sep_solution`: Proposition 2.1 (eqs. (2.6)--(2.7))
  for general scalar-homogeneous time operators.
- `Papers.arxiv_2409_02928.laguerreBurgersResidual`,
  `Papers.arxiv_2409_02928.laguerreBurgers_tricomi_solution`: Laguerre Burgers-like equation
  (eqs. (2.4)--(2.5)).
- `Papers.arxiv_2409_02928.thirdOrderBurgersResidual`,
  `Papers.arxiv_2409_02928.thirdOrderBurgers_sep_solution`: third-order generalized Burgers-like
  equation (eqs. (2.14)--(2.15)).
- `Papers.arxiv_2409_02928.powerBurgersResidual`,
  `Papers.arxiv_2409_02928.powerBurgers_tricomi_solution`,
  `Papers.arxiv_2409_02928.powerBurgers_printed_dispersion_counterexample`: Remark 2.2
  (eqs. (2.16)--(2.17)) repaired dispersion relation and counterexample.
- `Papers.arxiv_2409_02928.operatorKdvResidual`, `Papers.arxiv_2409_02928.laguerreKdvResidual`,
  `Papers.arxiv_2409_02928.operatorKdv_sep_solution`,
  `Papers.arxiv_2409_02928.laguerreKdv_tricomi_solution`: KdV-like equations under $r = k^3$
  (eqs. (2.18)--(2.20)).
- `Papers.arxiv_2409_02928.varCoeffOperatorBurgersResidual`,
  `Papers.arxiv_2409_02928.varCoeffOperatorBurgers_sep_solution`,
  `Papers.arxiv_2409_02928.varCoeffLaguerreBurgers_tricomi_solution`: Section 3
  variable-coefficient Burgers equations (eqs. (3.1)--(3.2) and Proposition 3.1).

## Source correspondence

* `main.tex` (Sections 2--3, lines 128--284):
  - Eq. (2.2)--(2.3): `wazwazBurgersResidual`, `wazwazBurgers_exp_solution`.
  - Eq. (2.4)--(2.5): `laguerreBurgersResidual`,
    `laguerreBurgersClearedResidual`, `laguerreBurgers_tricomi_solution`,
    `laguerreBurgersCleared_tricomi_solution`.
  - Proposition 2.1 (eqs. (2.6)--(2.7)): `operatorBurgersResidual`,
    `operatorBurgersClearedResidual`, `operatorBurgers_sep_solution`,
    `operatorBurgersCleared_sep_solution`.
  - Eq. (2.14)--(2.15): `thirdOrderBurgersResidual`,
    `thirdOrderBurgers_sep_solution`.
  - Remark 2.2 (eqs. (2.16)--(2.17)): `powerBurgersResidual`,
    `powerBurgers_tricomi_solution`, `powerBurgers_printed_dispersion_counterexample`.
  - Eq. (2.18)--(2.20): `laguerreKdvResidual`, `operatorKdvResidual`,
    `laguerreKdv_tricomi_solution`, `operatorKdv_sep_solution`.
  - Eq. (3.1)--(3.2) and Proposition 3.1 (eqs. (3.3)--(3.4)):
    `varCoeffOperatorBurgersResidual`, `varCoeffLaguerreBurgersResidual`,
    `varCoeffOperatorBurgers_sep_solution`, `varCoeffLaguerreBurgers_tricomi_solution`.
-/

public section

namespace Papers.arxiv_2409_02928

/-! ### Spatial Derivative Helpers for Separated Profiles $x \mapsto c e^{k x}$ -/

private lemma deriv_const_mul_exp_mul (c k x : ℝ) :
    deriv (fun y : ℝ ↦ c * Real.exp (k * y)) x = k * (c * Real.exp (k * x)) := by
  have hd : HasDerivAt (fun y : ℝ ↦ c * Real.exp (k * y)) (c * (Real.exp (k * x) * k)) x :=
    ((Real.hasDerivAt_exp (k * x)).comp x ((hasDerivAt_id' x).const_mul k)).const_mul c
      |>.congr_deriv (by ring)
  rw [hd.deriv]
  ring

private lemma deriv2_const_mul_exp_mul (c k x : ℝ) :
    deriv (deriv (fun y : ℝ ↦ c * Real.exp (k * y))) x = k ^ 2 * (c * Real.exp (k * x)) := by
  have h1 : deriv (fun y : ℝ ↦ c * Real.exp (k * y)) =
      fun y : ℝ ↦ (k * c) * Real.exp (k * y) := by
    ext y
    rw [deriv_const_mul_exp_mul]
    ring
  rw [h1, deriv_const_mul_exp_mul]
  ring

private lemma deriv3_const_mul_exp_mul (c k x : ℝ) :
    deriv (deriv (deriv (fun y : ℝ ↦ c * Real.exp (k * y)))) x =
      k ^ 3 * (c * Real.exp (k * x)) := by
  have h2 : deriv (deriv (fun y : ℝ ↦ c * Real.exp (k * y))) =
      fun y : ℝ ↦ (k ^ 2 * c) * Real.exp (k * y) := by
    ext y
    rw [deriv2_const_mul_exp_mul]
    ring
  rw [h2, deriv_const_mul_exp_mul]
  ring

/-! ### Classical and General-Operator Burgers-Like Equations (Section 2, eqs. (2.2)--(2.7)) -/

/-- PDE residual of Wazwaz's classical Burgers-like equation
$u_t + \left(\frac{2 u_x}{u}\right) u_x - u_{xx}$ (eq. (2.2)). -/
@[nolint defsWithUnderscore]
noncomputable def wazwazBurgersResidual (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t +
    (2 * deriv (fun y ↦ u y t) x / u x t) * deriv (fun y ↦ u y t) x -
    deriv (deriv (fun y ↦ u y t)) x

/-- Definitional unfolding of `wazwazBurgersResidual`. -/
lemma wazwazBurgersResidual_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    wazwazBurgersResidual u x t =
      deriv (fun s ↦ u x s) t +
        (2 * deriv (fun y ↦ u y t) x / u x t) * deriv (fun y ↦ u y t) x -
        deriv (deriv (fun y ↦ u y t)) x := by rfl

/-- Travelling-wave exact solution $u(x, t) = R e^{k x - r t}$ to Wazwaz's Burgers-like equation
under $r = k^2$ and $R \ne 0$ (eqs. (2.2)--(2.3)). -/
theorem wazwazBurgers_exp_solution {R k r : ℝ} (hR : R ≠ 0) (hr : r = k ^ 2) (x t : ℝ) :
    wazwazBurgersResidual (fun y s ↦ R * Real.exp (k * y - r * s)) x t = 0 := by
  have hsplit : (fun y s ↦ R * Real.exp (k * y - r * s)) =
      fun y s ↦ (R * Real.exp (-r * s)) * Real.exp (k * y) := by
    ext y s
    rw [sub_eq_add_neg, add_comm, Real.exp_add]
    ring
  have htsplit : (fun s ↦ R * Real.exp (k * x - r * s)) =
      fun s ↦ (R * Real.exp (k * x)) * Real.exp (-r * s) := by
    ext s
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  rw [wazwazBurgersResidual_def]
  have hdt : deriv (fun s ↦ R * Real.exp (k * x - r * s)) t =
      -r * (R * Real.exp (k * x - r * t)) := by
    rw [htsplit, deriv_const_mul_exp_mul, sub_eq_add_neg, Real.exp_add]
    ring
  have hdx : deriv (fun y ↦ R * Real.exp (k * y - r * t)) x =
      k * (R * Real.exp (k * x - r * t)) := by
    have h := deriv_const_mul_exp_mul (R * Real.exp (-r * t)) k x
    have hfun : (fun y ↦ (R * Real.exp (-r * t)) * Real.exp (k * y)) =
        fun y ↦ R * Real.exp (k * y - r * t) := funext fun y ↦ (congrFun (congrFun hsplit y) t).symm
    rw [hfun] at h
    rw [h, sub_eq_add_neg, add_comm (k * x), Real.exp_add]
    ring
  have hdxx : deriv (deriv (fun y ↦ R * Real.exp (k * y - r * t))) x =
      k ^ 2 * (R * Real.exp (k * x - r * t)) := by
    have h := deriv2_const_mul_exp_mul (R * Real.exp (-r * t)) k x
    have hfun : (fun y ↦ (R * Real.exp (-r * t)) * Real.exp (k * y)) =
        fun y ↦ R * Real.exp (k * y - r * t) := funext fun y ↦ (congrFun (congrFun hsplit y) t).symm
    rw [hfun] at h
    rw [h, sub_eq_add_neg, add_comm (k * x), Real.exp_add]
    ring
  have hu_ne : R * Real.exp (k * x - r * t) ≠ 0 := mul_ne_zero hR (Real.exp_ne_zero _)
  rw [hdt, hdx, hdxx, hr]
  field_simp [hu_ne]
  ring

/-- PDE residual of the Burgers-like equation involving a general time operator $\widehat{O}_t$,
$\widehat{O}_t u + \left(\frac{2 u_x}{u}\right) u_x - u_{xx}$ (Proposition 2.1, eq. (2.6)). -/
@[nolint defsWithUnderscore]
noncomputable def operatorBurgersResidual (O : (ℝ → ℝ) → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  O (fun s ↦ u x s) t +
    (2 * deriv (fun y ↦ u y t) x / u x t) * deriv (fun y ↦ u y t) x -
    deriv (deriv (fun y ↦ u y t)) x

/-- Definitional unfolding of `operatorBurgersResidual`. -/
lemma operatorBurgersResidual_def (O : (ℝ → ℝ) → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    operatorBurgersResidual O u x t =
      O (fun s ↦ u x s) t +
        (2 * deriv (fun y ↦ u y t) x / u x t) * deriv (fun y ↦ u y t) x -
        deriv (deriv (fun y ↦ u y t)) x := by rfl

/-- Cleared-denominator polynomial residual
$u (\widehat{O}_t u - u_{xx}) + 2 u_x^2$ corresponding to `operatorBurgersResidual`. -/
@[nolint defsWithUnderscore]
noncomputable def operatorBurgersClearedResidual
    (O : (ℝ → ℝ) → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u x t * (O (fun s ↦ u x s) t - deriv (deriv (fun y ↦ u y t)) x) +
    2 * (deriv (fun y ↦ u y t) x) ^ 2

/-- Definitional unfolding of `operatorBurgersClearedResidual`. -/
lemma operatorBurgersClearedResidual_def (O : (ℝ → ℝ) → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    operatorBurgersClearedResidual O u x t =
      u x t * (O (fun s ↦ u x s) t - deriv (deriv (fun y ↦ u y t)) x) +
        2 * (deriv (fun y ↦ u y t) x) ^ 2 := by rfl

private lemma sep_operator_apply {O : (ℝ → ℝ) → ℝ → ℝ}
    (hO : ∀ (c : ℝ) (g : ℝ → ℝ) (s : ℝ), O (fun τ ↦ c * g τ) s = c * O g s)
    {f : ℝ → ℝ} {R k r t : ℝ} (hf : O (fun s ↦ f (-r * s)) t = -r * f (-r * t)) (x : ℝ) :
    O (fun s ↦ R * Real.exp (k * x) * f (-r * s)) t =
      (R * Real.exp (k * x)) * (-r * f (-r * t)) := by
  rw [hO (R * Real.exp (k * x)) (fun s ↦ f (-r * s)) t, hf]

private lemma deriv_sep_exp (R k c x : ℝ) :
    deriv (fun y ↦ R * Real.exp (k * y) * c) x = k * ((R * c) * Real.exp (k * x)) := by
  have h : (fun y ↦ R * Real.exp (k * y) * c) = fun y ↦ (R * c) * Real.exp (k * y) := by
    ext y; ring
  rw [h, deriv_const_mul_exp_mul]

private lemma deriv2_sep_exp (R k c x : ℝ) :
    deriv (deriv (fun y ↦ R * Real.exp (k * y) * c)) x =
      k ^ 2 * ((R * c) * Real.exp (k * x)) := by
  have h : (fun y ↦ R * Real.exp (k * y) * c) = fun y ↦ (R * c) * Real.exp (k * y) := by
    ext y; ring
  rw [h, deriv2_const_mul_exp_mul]

private lemma deriv3_sep_exp (R k c x : ℝ) :
    deriv (deriv (deriv (fun y ↦ R * Real.exp (k * y) * c))) x =
      k ^ 3 * ((R * c) * Real.exp (k * x)) := by
  have h : (fun y ↦ R * Real.exp (k * y) * c) = fun y ↦ (R * c) * Real.exp (k * y) := by
    ext y; ring
  rw [h, deriv3_const_mul_exp_mul]

/-- Cleared-denominator separation-of-variables solution $u(x, t) = R e^{k x} f(-r t)$ for
Proposition 2.1 (eq. (2.6)), valid without nonvanishing guards when $r = k^2$. -/
theorem operatorBurgersCleared_sep_solution {O : (ℝ → ℝ) → ℝ → ℝ}
    (hO : ∀ (c : ℝ) (g : ℝ → ℝ) (s : ℝ), O (fun τ ↦ c * g τ) s = c * O g s)
    {f : ℝ → ℝ} {R k r t : ℝ} (hf : O (fun s ↦ f (-r * s)) t = -r * f (-r * t))
    (hr : r = k ^ 2) (x : ℝ) :
    operatorBurgersClearedResidual O (fun y s ↦ R * Real.exp (k * y) * f (-r * s)) x t = 0 := by
  rw [operatorBurgersClearedResidual_def, sep_operator_apply hO hf x,
    deriv2_sep_exp, deriv_sep_exp, hr]
  ring

/-- **Proposition 2.1 (eqs. (2.6)--(2.7))**: for any scalar-homogeneous operator $\widehat{O}_t$,
$u(x, t) = R e^{k x} f(-r t)$ solves $\widehat{O}_t u + (2 u_x / u) u_x - u_{xx} = 0$ whenever
$\widehat{O}_t f(-r t) = -r f(-r t)$, $r = k^2$, $R \ne 0$, and $f(-r t) \ne 0$. -/
theorem operatorBurgers_sep_solution {O : (ℝ → ℝ) → ℝ → ℝ}
    (hO : ∀ (c : ℝ) (g : ℝ → ℝ) (s : ℝ), O (fun τ ↦ c * g τ) s = c * O g s)
    {f : ℝ → ℝ} {R k r t : ℝ} (hR : R ≠ 0) (hf_ne : f (-r * t) ≠ 0)
    (hf : O (fun s ↦ f (-r * s)) t = -r * f (-r * t)) (hr : r = k ^ 2) (x : ℝ) :
    operatorBurgersResidual O (fun y s ↦ R * Real.exp (k * y) * f (-r * s)) x t = 0 := by
  have hcl := operatorBurgersCleared_sep_solution (R := R) hO hf hr x
  rw [operatorBurgersClearedResidual_def] at hcl
  rw [operatorBurgersResidual_def]
  have hu_ne : R * Real.exp (k * x) * f (-r * t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hR (Real.exp_ne_zero _)) hf_ne
  apply mul_left_cancel₀ hu_ne
  rw [mul_zero]
  have heq : (R * Real.exp (k * x) * f (-r * t)) *
      (O (fun s ↦ R * Real.exp (k * x) * f (-r * s)) t +
        2 * deriv (fun y ↦ R * Real.exp (k * y) * f (-r * t)) x /
          (R * Real.exp (k * x) * f (-r * t)) *
          deriv (fun y ↦ R * Real.exp (k * y) * f (-r * t)) x -
        deriv (deriv (fun y ↦ R * Real.exp (k * y) * f (-r * t))) x) =
      (R * Real.exp (k * x) * f (-r * t)) *
        (O (fun s ↦ R * Real.exp (k * x) * f (-r * s)) t -
          deriv (deriv (fun y ↦ R * Real.exp (k * y) * f (-r * t))) x) +
        2 * (deriv (fun y ↦ R * Real.exp (k * y) * f (-r * t)) x) ^ 2 := by
    have hdiv : (R * Real.exp (k * x) * f (-r * t)) *
        (2 * deriv (fun y ↦ R * Real.exp (k * y) * f (-r * t)) x /
          (R * Real.exp (k * x) * f (-r * t)) *
          deriv (fun y ↦ R * Real.exp (k * y) * f (-r * t)) x) =
        2 * (deriv (fun y ↦ R * Real.exp (k * y) * f (-r * t)) x) ^ 2 := by
      rw [← mul_assoc, mul_div_cancel₀ _ hu_ne]
      ring
    linarith
  rw [heq, hcl]

/-! ### Laguerre Burgers-Like Equation (Section 2, eqs. (2.4)--(2.5)) -/

/-- PDE residual of the Laguerre Burgers-like equation
$-{}_L\widehat{D}_t u + \left(\frac{2 u_x}{u}\right) u_x - u_{xx}$ (eq. (2.4)). -/
@[nolint defsWithUnderscore]
noncomputable def laguerreBurgersResidual (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  operatorBurgersResidual (fun g s ↦ -laguerreDeriv g s) u x t

/-- Definitional unfolding of `laguerreBurgersResidual`. -/
lemma laguerreBurgersResidual_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    laguerreBurgersResidual u x t =
      -laguerreDeriv (fun s ↦ u x s) t +
        (2 * deriv (fun y ↦ u y t) x / u x t) * deriv (fun y ↦ u y t) x -
        deriv (deriv (fun y ↦ u y t)) x := by rfl

/-- Cleared-denominator polynomial residual
$u (-{}_L\widehat{D}_t u - u_{xx}) + 2 u_x^2$ for the Laguerre Burgers-like equation. -/
@[nolint defsWithUnderscore]
noncomputable def laguerreBurgersClearedResidual (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  operatorBurgersClearedResidual (fun g s ↦ -laguerreDeriv g s) u x t

/-- Definitional unfolding of `laguerreBurgersClearedResidual`. -/
lemma laguerreBurgersClearedResidual_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    laguerreBurgersClearedResidual u x t =
      u x t * (-laguerreDeriv (fun s ↦ u x s) t - deriv (deriv (fun y ↦ u y t)) x) +
        2 * (deriv (fun y ↦ u y t) x) ^ 2 := by rfl

private lemma neg_laguerreDeriv_const_mul (c : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    -laguerreDeriv (fun τ ↦ c * g τ) s = c * (-laguerreDeriv g s) := by
  rw [laguerreDeriv_const_mul]
  ring

private lemma neg_laguerreDeriv_tricomiC0_neg_mul (r t : ℝ) :
    -laguerreDeriv (fun s ↦ tricomiC0 (-(-r * s))) t = -r * tricomiC0 (-(-r * t)) := by
  simp only [neg_mul, neg_neg, laguerreDeriv_tricomiC0_mul]

/-- Cleared-denominator exact Tricomi solution $u(x, t) = R e^{k x} C_0(r t)$ to the Laguerre
Burgers-like equation under $r = k^2$ (eqs. (2.4)--(2.5)). -/
theorem laguerreBurgersCleared_tricomi_solution {R k r : ℝ} (hr : r = k ^ 2) (x t : ℝ) :
    laguerreBurgersClearedResidual
      (fun y s ↦ R * Real.exp (k * y) * tricomiC0 (r * s)) x t = 0 := by
  have h := operatorBurgersCleared_sep_solution
    (O := fun g s ↦ -laguerreDeriv g s) (f := fun τ ↦ tricomiC0 (-τ))
    (R := R) neg_laguerreDeriv_const_mul (neg_laguerreDeriv_tricomiC0_neg_mul r t) hr x
  simpa only [laguerreBurgersClearedResidual, neg_mul, neg_neg] using h

/-- Exact Tricomi solution $u(x, t) = R e^{k x} C_0(r t)$ to the Laguerre Burgers-like equation
$-{}_L\widehat{D}_t u + (2 u_x / u) u_x - u_{xx} = 0$ under $r = k^2$ (eqs. (2.4)--(2.5)). -/
theorem laguerreBurgers_tricomi_solution {R k r t : ℝ}
    (hR : R ≠ 0) (hC : tricomiC0 (r * t) ≠ 0) (hr : r = k ^ 2) (x : ℝ) :
    laguerreBurgersResidual (fun y s ↦ R * Real.exp (k * y) * tricomiC0 (r * s)) x t = 0 := by
  have hC' : tricomiC0 (-(-r * t)) ≠ 0 := by
    simpa only [neg_mul, neg_neg] using hC
  have h := operatorBurgers_sep_solution
    (O := fun g s ↦ -laguerreDeriv g s) (f := fun τ ↦ tricomiC0 (-τ))
    (R := R) neg_laguerreDeriv_const_mul hR hC' (neg_laguerreDeriv_tricomiC0_neg_mul r t) hr x
  simpa only [laguerreBurgersResidual, neg_mul, neg_neg] using h

/-! ### Third-Order Generalized Burgers-Like Equation (Section 2, eqs. (2.14)--(2.15)) -/

/-- PDE residual of the third-order generalized Burgers-like equation
$\widehat{O}_t u + \left(u - \frac{u_x^2 + u_{xxx}}{u_{xx}}\right) u_x + 2 u_{xx}$
(eq. (2.14)). -/
@[nolint defsWithUnderscore]
noncomputable def thirdOrderBurgersResidual
    (O : (ℝ → ℝ) → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  O (fun s ↦ u x s) t +
    (u x t -
      ((deriv (fun y ↦ u y t) x) ^ 2 + deriv (deriv (deriv (fun y ↦ u y t))) x) /
        deriv (deriv (fun y ↦ u y t)) x) *
      deriv (fun y ↦ u y t) x +
    2 * deriv (deriv (fun y ↦ u y t)) x

/-- Definitional unfolding of `thirdOrderBurgersResidual`. -/
lemma thirdOrderBurgersResidual_def (O : (ℝ → ℝ) → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    thirdOrderBurgersResidual O u x t =
      O (fun s ↦ u x s) t +
        (u x t -
          ((deriv (fun y ↦ u y t) x) ^ 2 + deriv (deriv (deriv (fun y ↦ u y t))) x) /
            deriv (deriv (fun y ↦ u y t)) x) *
          deriv (fun y ↦ u y t) x +
        2 * deriv (deriv (fun y ↦ u y t)) x := by rfl

/-- Exact separation-of-variables solution $u(x, t) = R e^{k x} f(-r t)$ to the third-order
generalized Burgers-like equation (eqs. (2.14)--(2.15)) under $r = k^2$ ($k \ne 0$, $R \ne 0$,
$f(-r t) \ne 0$). -/
theorem thirdOrderBurgers_sep_solution {O : (ℝ → ℝ) → ℝ → ℝ}
    (hO : ∀ (c : ℝ) (g : ℝ → ℝ) (s : ℝ), O (fun τ ↦ c * g τ) s = c * O g s)
    {f : ℝ → ℝ} {R k r t : ℝ} (hR : R ≠ 0) (hk : k ≠ 0) (hf_ne : f (-r * t) ≠ 0)
    (hf : O (fun s ↦ f (-r * s)) t = -r * f (-r * t)) (hr : r = k ^ 2) (x : ℝ) :
    thirdOrderBurgersResidual O (fun y s ↦ R * Real.exp (k * y) * f (-r * s)) x t = 0 := by
  have hdxx_ne : k ^ 2 * ((R * f (-r * t)) * Real.exp (k * x)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hk) (mul_ne_zero (mul_ne_zero hR hf_ne) (Real.exp_ne_zero _))
  rw [thirdOrderBurgersResidual_def, sep_operator_apply hO hf x,
    deriv_sep_exp, deriv2_sep_exp, deriv3_sep_exp, hr]
  field_simp [hdxx_ne]
  ring

/-! ### Higher-Power Burgers-Like Equation and Remark 2.2 (eqs. (2.16)--(2.17)) -/

/-- PDE residual of the higher-power Laguerre Burgers-like equation
$-{}_L\widehat{D}_t u + \left(\frac{2 u_x}{u}\right)^n u_x - u_{xx}$
(Remark 2.2, eq. (2.16)). -/
@[nolint defsWithUnderscore]
noncomputable def powerBurgersResidual (n : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -laguerreDeriv (fun s ↦ u x s) t +
    (2 * deriv (fun y ↦ u y t) x / u x t) ^ n * deriv (fun y ↦ u y t) x -
    deriv (deriv (fun y ↦ u y t)) x

/-- Definitional unfolding of `powerBurgersResidual`. -/
lemma powerBurgersResidual_def (n : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    powerBurgersResidual n u x t =
      -laguerreDeriv (fun s ↦ u x s) t +
        (2 * deriv (fun y ↦ u y t) x / u x t) ^ n * deriv (fun y ↦ u y t) x -
        deriv (deriv (fun y ↦ u y t)) x := by rfl

/-- Repaired exact Tricomi solution $u(x, t) = R e^{k x} C_0(r t)$ to Remark 2.2
(eq. (2.16)) under the true algebraic condition $r = 2^n k^{n + 1} - k^2$
(for all $n \in \mathbb{N}$, and in particular $n \ge 2$). -/
theorem powerBurgers_tricomi_solution (n : ℕ) {R k r t : ℝ}
    (hR : R ≠ 0) (hC : tricomiC0 (r * t) ≠ 0)
    (hr : r = (2 : ℝ) ^ n * k ^ (n + 1) - k ^ 2) (x : ℝ) :
    powerBurgersResidual n (fun y s ↦ R * Real.exp (k * y) * tricomiC0 (r * s)) x t = 0 := by
  rw [powerBurgersResidual_def]
  have hLt : laguerreDeriv (fun s ↦ R * Real.exp (k * x) * tricomiC0 (r * s)) t =
      (R * Real.exp (k * x)) * (r * tricomiC0 (r * t)) := by
    rw [laguerreDeriv_const_mul, laguerreDeriv_tricomiC0_mul]
  have hfun_x : (fun y ↦ R * Real.exp (k * y) * tricomiC0 (r * t)) =
      fun y ↦ (R * tricomiC0 (r * t)) * Real.exp (k * y) := by
    ext y
    ring
  have hdx : deriv (fun y ↦ R * Real.exp (k * y) * tricomiC0 (r * t)) x =
      k * ((R * tricomiC0 (r * t)) * Real.exp (k * x)) := by
    rw [hfun_x, deriv_const_mul_exp_mul]
  have hdxx : deriv (deriv (fun y ↦ R * Real.exp (k * y) * tricomiC0 (r * t))) x =
      k ^ 2 * ((R * tricomiC0 (r * t)) * Real.exp (k * x)) := by
    rw [hfun_x, deriv2_const_mul_exp_mul]
  have hu_ne : R * Real.exp (k * x) * tricomiC0 (r * t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hR (Real.exp_ne_zero _)) hC
  rw [hLt, hdx, hdxx]
  have hquot : 2 * (k * ((R * tricomiC0 (r * t)) * Real.exp (k * x))) /
      (R * Real.exp (k * x) * tricomiC0 (r * t)) = 2 * k := by
    field_simp [hu_ne]
  rw [hquot, mul_pow, pow_succ, hr]
  ring

/-- Counterexample disproving the printed dispersion relation $r = 2 k^{n + 1} - k^2$ of
Remark 2.2 (eq. (2.17)): at $n = 2, k = 1, R = 1, x = 0, t = 0$, the printed
formula gives $r = 1$ and $u(x, t) = e^x C_0(t)$, which leaves a nonzero PDE residual equal to
$2 \ne 0$. -/
theorem powerBurgers_printed_dispersion_counterexample :
    let n : ℕ := 2
    let k : ℝ := 1
    let r : ℝ := 2 * k ^ (n + 1) - k ^ 2
    let u : ℝ → ℝ → ℝ := fun x t ↦ 1 * Real.exp (k * x) * tricomiC0 (r * t)
    r = 1 ∧ u 0 0 = 1 ∧ powerBurgersResidual n u 0 0 = 2 ∧
      powerBurgersResidual n u 0 0 ≠ 0 := by
  dsimp only
  have hr : (2 : ℝ) * (1 : ℝ) ^ (2 + 1) - (1 : ℝ) ^ 2 = 1 := by norm_num
  have hu0 : (1 : ℝ) * Real.exp (1 * 0) * tricomiC0 (1 * 0) = 1 := by simp
  have hLt : laguerreDeriv (fun s ↦ (1 : ℝ) * Real.exp (1 * 0) * tricomiC0 (1 * s)) 0 = 1 := by
    rw [laguerreDeriv_const_mul, laguerreDeriv_tricomiC0_mul]
    simp
  have hfun_x : (fun y ↦ (1 : ℝ) * Real.exp (1 * y) * tricomiC0 (1 * 0)) =
      fun y ↦ (1 : ℝ) * Real.exp (1 * y) := by
    ext y
    simp
  have hdx : deriv (fun y ↦ (1 : ℝ) * Real.exp (1 * y) * tricomiC0 (1 * 0)) 0 = 1 := by
    rw [hfun_x, deriv_const_mul_exp_mul]
    simp
  have hdxx : deriv (deriv (fun y ↦ (1 : ℝ) * Real.exp (1 * y) * tricomiC0 (1 * 0))) 0 = 1 := by
    rw [hfun_x, deriv2_const_mul_exp_mul]
    simp
  have hres : powerBurgersResidual 2
      (fun x t ↦ 1 * Real.exp (1 * x) * tricomiC0 (1 * t)) 0 0 = 2 := by
    rw [powerBurgersResidual_def, hLt, hdx, hdxx, hu0]
    norm_num
  refine ⟨hr, ?_, ?_, ?_⟩
  · rw [hr, hu0]
  · rw [hr, hres]
  · rw [hr, hres]
    norm_num

/-! ### Korteweg--de Vries-Like Equations (Section 2, eqs. (2.18)--(2.20)) -/

/-- PDE residual of the general-operator Korteweg--de Vries-like equation
$\widehat{O}_t u + \left(\frac{2 u_{xx}}{u}\right) u_x - u_{xxx}$ (eq. (2.20)). -/
@[nolint defsWithUnderscore]
noncomputable def operatorKdvResidual (O : (ℝ → ℝ) → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  O (fun s ↦ u x s) t +
    (2 * deriv (deriv (fun y ↦ u y t)) x / u x t) * deriv (fun y ↦ u y t) x -
    deriv (deriv (deriv (fun y ↦ u y t))) x

/-- Definitional unfolding of `operatorKdvResidual`. -/
lemma operatorKdvResidual_def (O : (ℝ → ℝ) → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    operatorKdvResidual O u x t =
      O (fun s ↦ u x s) t +
        (2 * deriv (deriv (fun y ↦ u y t)) x / u x t) * deriv (fun y ↦ u y t) x -
        deriv (deriv (deriv (fun y ↦ u y t))) x := by rfl

/-- PDE residual of the Laguerre Korteweg--de Vries-like equation
$-{}_L\widehat{D}_t u + \left(\frac{2 u_{xx}}{u}\right) u_x - u_{xxx}$ (eq. (2.18)). -/
@[nolint defsWithUnderscore]
noncomputable def laguerreKdvResidual (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  operatorKdvResidual (fun g s ↦ -laguerreDeriv g s) u x t

/-- Definitional unfolding of `laguerreKdvResidual`. -/
lemma laguerreKdvResidual_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    laguerreKdvResidual u x t =
      -laguerreDeriv (fun s ↦ u x s) t +
        (2 * deriv (deriv (fun y ↦ u y t)) x / u x t) * deriv (fun y ↦ u y t) x -
        deriv (deriv (deriv (fun y ↦ u y t))) x := by rfl

/-- Exact separation-of-variables solution $u(x, t) = R e^{k x} f(-r t)$ to the general-operator
KdV-like equation $\widehat{O}_t u + (2 u_{xx} / u) u_x - u_{xxx} = 0$ under $r = k^3$
(eq. (2.20)). -/
theorem operatorKdv_sep_solution {O : (ℝ → ℝ) → ℝ → ℝ}
    (hO : ∀ (c : ℝ) (g : ℝ → ℝ) (s : ℝ), O (fun τ ↦ c * g τ) s = c * O g s)
    {f : ℝ → ℝ} {R k r t : ℝ} (hR : R ≠ 0) (hf_ne : f (-r * t) ≠ 0)
    (hf : O (fun s ↦ f (-r * s)) t = -r * f (-r * t)) (hr : r = k ^ 3) (x : ℝ) :
    operatorKdvResidual O (fun y s ↦ R * Real.exp (k * y) * f (-r * s)) x t = 0 := by
  have hu_ne : R * Real.exp (k * x) * f (-r * t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hR (Real.exp_ne_zero _)) hf_ne
  rw [operatorKdvResidual_def, sep_operator_apply hO hf x,
    deriv_sep_exp, deriv2_sep_exp, deriv3_sep_exp, hr]
  field_simp [hu_ne]
  ring

/-- Exact Tricomi solution $u(x, t) = R e^{k x} C_0(r t)$ to the Laguerre KdV-like equation
$-{}_L\widehat{D}_t u + (2 u_{xx} / u) u_x - u_{xxx} = 0$ under $r = k^3$
(eqs. (2.18)--(2.19)). -/
theorem laguerreKdv_tricomi_solution {R k r t : ℝ}
    (hR : R ≠ 0) (hC : tricomiC0 (r * t) ≠ 0) (hr : r = k ^ 3) (x : ℝ) :
    laguerreKdvResidual (fun y s ↦ R * Real.exp (k * y) * tricomiC0 (r * s)) x t = 0 := by
  have hC' : tricomiC0 (-(-r * t)) ≠ 0 := by
    simpa only [neg_mul, neg_neg] using hC
  have h := operatorKdv_sep_solution
    (O := fun g s ↦ -laguerreDeriv g s) (f := fun τ ↦ tricomiC0 (-τ))
    (R := R) neg_laguerreDeriv_const_mul hR hC' (neg_laguerreDeriv_tricomiC0_neg_mul r t) hr x
  simpa only [laguerreKdvResidual, neg_mul, neg_neg] using h

/-! ### Variable-Coefficient Burgers Equations (Section 3, eqs. (3.1)--(3.4)) -/

/-- PDE residual of the variable-coefficient Burgers-type equation
$\widehat{O}_t u + a(x) u u_x - b(t) u_{xx} + r u$ (Proposition 3.1, eq. (3.3)). -/
@[nolint defsWithUnderscore]
noncomputable def varCoeffOperatorBurgersResidual
    (O : (ℝ → ℝ) → ℝ → ℝ) (a b : ℝ → ℝ) (r : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  O (fun s ↦ u x s) t + a x * u x t * deriv (fun y ↦ u y t) x -
    b t * deriv (deriv (fun y ↦ u y t)) x + r * u x t

/-- Definitional unfolding of `varCoeffOperatorBurgersResidual`. -/
lemma varCoeffOperatorBurgersResidual_def
    (O : (ℝ → ℝ) → ℝ → ℝ) (a b : ℝ → ℝ) (r : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    varCoeffOperatorBurgersResidual O a b r u x t =
      O (fun s ↦ u x s) t + a x * u x t * deriv (fun y ↦ u y t) x -
        b t * deriv (deriv (fun y ↦ u y t)) x + r * u x t := by rfl

/-- PDE residual of the variable-coefficient Laguerre Burgers equation
$-{}_L\widehat{D}_t u + a(x) u u_x - b(t) u_{xx} + r u$ (eq. (3.1)). -/
@[nolint defsWithUnderscore]
noncomputable def varCoeffLaguerreBurgersResidual
    (a b : ℝ → ℝ) (r : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  varCoeffOperatorBurgersResidual (fun g s ↦ -laguerreDeriv g s) a b r u x t

/-- Definitional unfolding of `varCoeffLaguerreBurgersResidual`. -/
lemma varCoeffLaguerreBurgersResidual_def
    (a b : ℝ → ℝ) (r : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    varCoeffLaguerreBurgersResidual a b r u x t =
      -laguerreDeriv (fun s ↦ u x s) t + a x * u x t * deriv (fun y ↦ u y t) x -
        b t * deriv (deriv (fun y ↦ u y t)) x + r * u x t := by rfl

/-- **Proposition 3.1 (eqs. (3.3)--(3.4))**: for any scalar-homogeneous operator $\widehat{O}_t$,
$a(x) = k e^{-k x}$, and $b(t) = f(-r t)$ with $\widehat{O}_t f(-r t) = -r f(-r t)$, the
variable-coefficient Burgers-type equation $\widehat{O}_t u + k e^{-k x} u u_x - b(t) u_{xx} +
r u = 0$ admits the exact solution $u(x, t) = e^{k x} f(-r t)$
for all $k, r, x, t \in \mathbb{R}$. -/
theorem varCoeffOperatorBurgers_sep_solution {O : (ℝ → ℝ) → ℝ → ℝ}
    (hO : ∀ (c : ℝ) (g : ℝ → ℝ) (s : ℝ), O (fun τ ↦ c * g τ) s = c * O g s)
    {f : ℝ → ℝ} {k r t : ℝ} (hf : O (fun s ↦ f (-r * s)) t = -r * f (-r * t)) (x : ℝ) :
    varCoeffOperatorBurgersResidual O
      (fun y ↦ k * Real.exp (-k * y)) (fun s ↦ f (-r * s)) r
      (fun y s ↦ Real.exp (k * y) * f (-r * s)) x t = 0 := by
  rw [varCoeffOperatorBurgersResidual_def]
  have hOt : O (fun s ↦ Real.exp (k * x) * f (-r * s)) t =
      Real.exp (k * x) * (-r * f (-r * t)) := by
    rw [hO (Real.exp (k * x)) (fun s ↦ f (-r * s)) t, hf]
  have hfun_x : (fun y ↦ Real.exp (k * y) * f (-r * t)) =
      fun y ↦ f (-r * t) * Real.exp (k * y) := by
    ext y
    ring
  have hdx : deriv (fun y ↦ Real.exp (k * y) * f (-r * t)) x =
      k * (f (-r * t) * Real.exp (k * x)) := by
    rw [hfun_x, deriv_const_mul_exp_mul]
  have hdxx : deriv (deriv (fun y ↦ Real.exp (k * y) * f (-r * t))) x =
      k ^ 2 * (f (-r * t) * Real.exp (k * x)) := by
    rw [hfun_x, deriv2_const_mul_exp_mul]
  have hexp_cancel : Real.exp (-k * x) * Real.exp (k * x) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [hOt, hdx, hdxx]
  calc Real.exp (k * x) * (-r * f (-r * t)) +
        k * Real.exp (-k * x) * (Real.exp (k * x) * f (-r * t)) *
          (k * (f (-r * t) * Real.exp (k * x))) -
        f (-r * t) * (k ^ 2 * (f (-r * t) * Real.exp (k * x))) +
        r * (Real.exp (k * x) * f (-r * t))
      = k ^ 2 * (Real.exp (-k * x) * Real.exp (k * x)) *
          (Real.exp (k * x) * f (-r * t) ^ 2) -
        k ^ 2 * (Real.exp (k * x) * f (-r * t) ^ 2) := by ring
    _ = 0 := by
        rw [hexp_cancel]
        ring

/-- Exact Tricomi solution $u(x, t) = e^{k x} C_0(r t)$ to the variable-coefficient Laguerre
Burgers equation $-{}_L\widehat{D}_t u + k e^{-k x} u u_x - C_0(r t) u_{xx} + r u = 0$
(eqs. (3.1)--(3.2)). -/
theorem varCoeffLaguerreBurgers_tricomi_solution (k r x t : ℝ) :
    varCoeffLaguerreBurgersResidual
      (fun y ↦ k * Real.exp (-k * y)) (fun s ↦ tricomiC0 (r * s)) r
      (fun y s ↦ Real.exp (k * y) * tricomiC0 (r * s)) x t = 0 := by
  have h := varCoeffOperatorBurgers_sep_solution
    (O := fun g s ↦ -laguerreDeriv g s) (f := fun τ ↦ tricomiC0 (-τ))
    neg_laguerreDeriv_const_mul (neg_laguerreDeriv_tricomiC0_neg_mul r t) (k := k) x
  simpa only [varCoeffLaguerreBurgersResidual, neg_mul, neg_neg] using h

end Papers.arxiv_2409_02928
