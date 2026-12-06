module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Juan Luis González-Santander, Giorgio Spada,
Francesco Mainardi, and Alexander Apelblat, "Calculation of the Relaxation Modulus in the Andrade
Model by Using the Laplace Transform", arXiv:2408.06369 (v1, 2024),
https://arxiv.org/abs/2408.06369 (DOI: 10.3390/fractalfract8080439; Fractal and Fractional 8.8
(2024): 439). Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_06369.CreepAndVolterra

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Cubic Partial Fractions, Cardano Roots, and $R(t)$ for $\alpha = 1/3$

Formalizes Section 2.1 of González-Santander, Spada, Mainardi, and Apelblat (`arXiv:2408.06369v1`),
setting up the rationalized Laplace-domain decomposition of $\tilde{G}_{1/3}(s)$, Cardano's roots
$s_1, s_2, s_3$ of $p(s) = (b + s)^3 + c^3 s^2$, partial-fraction coefficients $\alpha_k$,
and the rational inverse-Laplace component $R(t)$ together with its derivatives and initial values.

## Main declarations

- `paramB`, `paramC`, `millerLaplaceModulus`, `millerLaplaceModulusOneThird`,
  `millerLaplaceModulus_paramB_paramC_eq`, `millerLaplaceModulusOneThird_paramB_paramC_eq`:
  reparametrization $b = 1/\tau$, $c = \Gamma(\alpha + 1)/\tau^\alpha$, Laplace-domain moduli
  $\tilde{G}_\alpha(s)$ and $\tilde{G}_{1/3}(s)$, and bridges to `CreepAndVolterra`.
- `cubic_sum_factorization`, `cubicPolyP`, `cubicPolyP_eq_add_cubes`, `laplaceR`, `laplaceQ`,
  `laplaceU`, `millerLaplaceModulusOneThird_decomposition`:
  sum-of-cubes rationalization of $\tilde{G}_{1/3}(s)$ over $p(s) = (b + s)^3 + c^3 s^2$.
- `cardanoM`, `cardanoL3`, `cardanoL`, `cardanoN`, `cubicRoot`, `cubicPolyP_eq_prod`,
  `cubicRoot_injective`, `cubicRoot_ne_zero`, `cubicRoot_zero_im`, `cubicRoot_two_eq_star_one`:
  Cardano's cubic roots $s_1, s_2, s_3$ of $p(s) = 0$, distinctness, non-vanishing, and conjugation.
- `alphaCoeff`, `sum_alphaCoeff_eq_zero`, `sum_alphaCoeff_mul_eq_zero`,
  `sum_alphaCoeff_mul_sq_eq_one`, `inv_prod_sub_eq_sum_alphaCoeff`, `laplaceR_eq_sum_alphaCoeff`,
  `alphaCoeff_zero_conj`, `alphaCoeff_two_eq_star_one`:
  partial-fraction expansion of $\tilde{R}(s) = 1 / p(s)$ and moment identities.
- `timeR`, `timeRDeriv1`, `timeRDeriv2`, `hasDerivAt_timeR`, `hasDerivAt_timeRDeriv1`,
  `timeR_zero`, `timeRDeriv1_zero`, `timeRDeriv2_zero`:
  exponential sum $R(t) = \sum_{k=0}^2 \alpha_k \mathrm{e}^{r_k t}$, derivatives, and $R(0) =
  R'(0) = 0$, $R''(0) = 1$.

## Source correspondence

* `ANDRADE_ARXIV.tex` (`\label{Section: Miller-Ross}`, lines
  195–388):
  - `\label{parameters_b_c}`, `\label{G_a_Miller}`, `\label{G_1/3_Miller}` (Eqs. 9–11):
    `paramB`, `paramC`, `paramB_pos`, `paramC_pos`, `millerLaplaceModulus`,
    `millerLaplaceModulus_paramB_paramC`, `millerLaplaceModulus_paramB_paramC_eq`,
    `millerLaplaceModulusOneThird`, `ofReal_millerLaplaceModulus_one_third`,
    `millerLaplaceModulusOneThird_paramB_paramC_eq`.
  - `\label{Cubic_identity}`, `\label{G_1/3_decomposition}`, `\label{p(s)_def}` (Eqs. 12–14):
    `cubic_sum_factorization`, `cubicPolyP`, `cubicPolyP_eq_add_cubes`,
    `millerLaplaceModulusOneThird_decomposition`,
    `millerLaplaceModulusOneThird_decomposition_of_pos_real`, `cubicPolyP_eq_prod`,
    `cubicPolyP_cubicRoot`.
  - `\label{s_i}`, `\label{MLN_def}`, `\label{R(s)_def}`, `\label{Sum_alfa=0}` (Eqs. 15–18):
    `cardanoM`, `cardanoL3`, `cardano_radicand_sq_sub_sq`, `cardanoL3_neg`, `cardanoL`,
    `cardanoL_neg`, `cardanoL_pow_three`, `cardanoN`, `cardanoL_mul_cardanoN`,
    `cardanoL_pow_three_add_cardanoN_pow_three`, `cardanoL_ne_cardanoN`, `cubicRoot`,
    `exp_I_mul_pi_div_three`, `exp_neg_I_mul_pi_div_three`, `cubicRoot_injective`,
    `cubicRoot_ne_zero`, `laplaceR`, `alphaCoeff`, `sum_alphaCoeff_eq_zero`,
    `sum_alphaCoeff_mul_eq_zero`, `sum_alphaCoeff_mul_sq_eq_one`,
    `inv_prod_sub_eq_sum_alphaCoeff`, `laplaceR_eq_sum_alphaCoeff`.
  - `\label{r(t)_def}`, `\label{Q(t)_def}`, `\label{r(t)_resultado}`, `\label{r''(t)_resultado}`,
    `\label{r(0)=0}` (Eqs. 19–20, 25–27): `laplaceQ`, `laplaceU`, `timeR`, `timeRDeriv1`,
    `timeRDeriv2`, `hasDerivAt_timeR`, `hasDerivAt_timeRDeriv1`, `timeR_zero`,
    `timeRDeriv1_zero`, `timeRDeriv2_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2408_06369

open Filter MeasureTheory Set
open scoped Real Topology

/-! ### Parameters $b, c$ and Rationalized Decomposition of $\tilde{G}_{1/3}(s)$ -/

/-- Inverse relaxation-time parameter $b = 1 / \tau$. -/
noncomputable def paramB (τ : ℝ) : ℝ := 1 / τ

/-- Definitional unfolding of `paramB`. -/
lemma paramB_def (τ : ℝ) : paramB τ = 1 / τ := rfl

/-- Strict positivity of `paramB` for $\tau > 0$. -/
theorem paramB_pos {τ : ℝ} (hτ : 0 < τ) : 0 < paramB τ := one_div_pos.mpr hτ

/-- Fractional relaxation parameter $c = \Gamma(\alpha + 1) / \tau^\alpha$. -/
noncomputable def paramC (τ α : ℝ) : ℝ := Real.Gamma (α + 1) / τ ^ α

/-- Definitional unfolding of `paramC`. -/
lemma paramC_def (τ α : ℝ) : paramC τ α = Real.Gamma (α + 1) / τ ^ α := rfl

/-- Strict positivity of `paramC` for $\tau > 0$ and $\alpha > -1$. -/
theorem paramC_pos {τ α : ℝ} (hτ : 0 < τ) (hα : -1 < α) : 0 < paramC τ α :=
  div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos hτ α)

/-- Reparametrized Laplace-domain relaxation modulus
$\tilde{G}_\alpha(s) = \mu / (b + s + c s^{1 - \alpha})$. -/
noncomputable def millerLaplaceModulus (μ b c α s : ℝ) : ℝ := μ / (b + s + c * s ^ (1 - α))

/-- Definitional unfolding of `millerLaplaceModulus`. -/
lemma millerLaplaceModulus_def (μ b c α s : ℝ) :
    millerLaplaceModulus μ b c α s = μ / (b + s + c * s ^ (1 - α)) := rfl

/-- Under $b = 1/\tau$ and $c = \Gamma(\alpha + 1)/\tau^\alpha$ with $\tau, s > 0$,
`millerLaplaceModulus` coincides with
$\mu \tau / (s \tau + \Gamma(\alpha + 1) (s \tau)^{1 - \alpha} + 1)$. -/
theorem millerLaplaceModulus_paramB_paramC (μ : ℝ) {τ α s : ℝ} (hτ : 0 < τ) (hs : 0 < s) :
    millerLaplaceModulus μ (paramB τ) (paramC τ α) α s =
      (μ * τ) / (s * τ + Real.Gamma (α + 1) * (s * τ) ^ (1 - α) + 1) := by
  rw [millerLaplaceModulus_def, paramB_def, paramC_def]
  have hτ_ne : τ ≠ 0 := hτ.ne'
  have hτa_ne : τ ^ α ≠ 0 := (Real.rpow_pos_of_pos hτ α).ne'
  have hpow : (s * τ) ^ (1 - α) = s ^ (1 - α) * (τ / τ ^ α) := by
    rw [Real.mul_rpow hs.le hτ.le, Real.rpow_sub hτ, Real.rpow_one]
  have hden : (1 / τ + s + Real.Gamma (α + 1) / τ ^ α * s ^ (1 - α)) * τ =
      s * τ + Real.Gamma (α + 1) * (s * τ) ^ (1 - α) + 1 := by
    rw [hpow]; field_simp [hτ_ne, hτa_ne]; ring
  rw [← hden, mul_div_mul_right _ _ hτ_ne]

/-- Bridge identifying `millerLaplaceModulus` under `paramB` and `paramC` with
`andradeRelaxationLaplace` from `CreepAndVolterra` for $\tau, s > 0$. -/
theorem millerLaplaceModulus_paramB_paramC_eq (μ : ℝ) {τ α s : ℝ} (hτ : 0 < τ) (hs : 0 < s) :
    millerLaplaceModulus μ (paramB τ) (paramC τ α) α s =
      andradeRelaxationLaplace μ τ α s := by
  rw [millerLaplaceModulus_paramB_paramC μ hτ hs, andradeRelaxationLaplace_def]

/-- Complex Laplace-domain relaxation modulus for $\alpha = 1/3$:
$\tilde{G}_{1/3}(s) = \mu / (b + s + c s^{2/3})$. -/
noncomputable def millerLaplaceModulusOneThird (μ b c : ℝ) (s : ℂ) : ℂ :=
  (μ : ℂ) / ((b : ℂ) + s + (c : ℂ) * s ^ ((2 : ℂ) / 3))

/-- Definitional unfolding of `millerLaplaceModulusOneThird`. -/
lemma millerLaplaceModulusOneThird_def (μ b c : ℝ) (s : ℂ) :
    millerLaplaceModulusOneThird μ b c s =
      (μ : ℂ) / ((b : ℂ) + s + (c : ℂ) * s ^ ((2 : ℂ) / 3)) := rfl

/-- Real-to-complex coercion bridge for `millerLaplaceModulus` at $\alpha = 1/3$ and $s \ge 0$. -/
theorem ofReal_millerLaplaceModulus_one_third (μ b c : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (millerLaplaceModulus μ b c (1 / 3) s : ℂ) = millerLaplaceModulusOneThird μ b c (s : ℂ) := by
  rw [millerLaplaceModulus_def, millerLaplaceModulusOneThird_def,
    show (1 : ℝ) - 1 / 3 = 2 / 3 by ring]
  push_cast; rw [Complex.ofReal_cpow hs]; push_cast; rfl

/-- Bridge identifying `millerLaplaceModulusOneThird μ (paramB τ) (paramC τ (1 / 3)) s` with
`complexAndradeRelaxationLaplace μ τ (1 / 3) s` for every $\tau > 0$ and $s \in \mathbb{C}$. -/
theorem millerLaplaceModulusOneThird_paramB_paramC_eq (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) (s : ℂ) :
    millerLaplaceModulusOneThird μ (paramB τ) (paramC τ (1 / 3)) s =
      complexAndradeRelaxationLaplace μ τ (1 / 3) s := by
  rw [millerLaplaceModulusOneThird_def, paramB_def, paramC_def,
    complexAndradeRelaxationLaplace_def]
  have hτ_ne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hpow : (s * (τ : ℂ)) ^ (1 - ((1 / 3 : ℝ) : ℂ)) =
      s ^ ((2 : ℂ) / 3) * ((τ ^ ((2 : ℝ) / 3) : ℝ) : ℂ) := by
    have hexp : (1 : ℂ) - ((1 / 3 : ℝ) : ℂ) = (2 : ℂ) / 3 := by push_cast; ring
    rw [hexp]
    by_cases hs : s = 0
    · simp [hs]
    · have harg : s.arg + (τ : ℂ).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg hτ.le, add_zero]; exact Complex.arg_mem_Ioc s
      have hτpow : ((τ ^ ((2 : ℝ) / 3) : ℝ) : ℂ) = (τ : ℂ) ^ ((2 : ℂ) / 3) := by
        rw [show ((2 : ℂ) / 3) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cpow hτ.le]
      rw [hτpow, Complex.cpow_def_of_ne_zero (mul_ne_zero hs hτ_ne),
        Complex.cpow_def_of_ne_zero hs, Complex.cpow_def_of_ne_zero hτ_ne,
        Complex.log_mul hs hτ_ne harg, add_mul, Complex.exp_add]
  have hτ_div : τ / τ ^ (1 / 3 : ℝ) = τ ^ (2 / 3 : ℝ) := by
    nth_rw 1 [← Real.rpow_one τ]; rw [← Real.rpow_sub hτ]; norm_num
  have hden : (((1 / τ : ℝ) : ℂ) + s +
      ((Real.Gamma (1 / 3 + 1) / τ ^ (1 / 3 : ℝ) : ℝ) : ℂ) * s ^ ((2 : ℂ) / 3)) * (τ : ℂ) =
      s * (τ : ℂ) + (Real.Gamma (1 / 3 + 1) : ℂ) * (s * (τ : ℂ)) ^ (1 - ((1 / 3 : ℝ) : ℂ)) + 1 := by
    rw [hpow, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one]
    have hτ13_ne : ((τ ^ (1 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hτ _).ne'
    calc ((1 / (τ : ℂ) + s +
          (Real.Gamma (1 / 3 + 1) : ℂ) / ((τ ^ (1 / 3 : ℝ) : ℝ) : ℂ) * s ^ ((2 : ℂ) / 3)) *
          (τ : ℂ))
        = s * (τ : ℂ) + (Real.Gamma (1 / 3 + 1) : ℂ) * s ^ ((2 : ℂ) / 3) *
            ((τ : ℂ) / ((τ ^ (1 / 3 : ℝ) : ℝ) : ℂ)) + 1 := by field_simp [hτ_ne, hτ13_ne]; ring
      _ = s * (τ : ℂ) + (Real.Gamma (1 / 3 + 1) : ℂ) *
            (s ^ ((2 : ℂ) / 3) * ((τ ^ ((2 : ℝ) / 3) : ℝ) : ℂ)) + 1 := by
          rw [← Complex.ofReal_div, hτ_div]; ring
  rw [← hden, Complex.ofReal_mul, ← mul_div_mul_right _ _ hτ_ne]

/-- Sum-of-cubes factorization $(x + y)(x^2 - x y + y^2) = x^3 + y^3$ in any commutative ring. -/
theorem cubic_sum_factorization {R : Type*} [CommRing R] (x y : R) :
    (x + y) * (x ^ 2 - x * y + y ^ 2) = x ^ 3 + y ^ 3 := by ring

/-- Rationalized cubic denominator polynomial $p(s) = s^3 + (3 b + c^3) s^2 + 3 b^2 s + b^3$. -/
def cubicPolyP (b c : ℝ) (s : ℂ) : ℂ :=
  s ^ 3 + ((3 * b + c ^ 3 : ℝ) : ℂ) * s ^ 2 + ((3 * b ^ 2 : ℝ) : ℂ) * s + ((b ^ 3 : ℝ) : ℂ)

/-- Definitional unfolding of `cubicPolyP`. -/
lemma cubicPolyP_def (b c : ℝ) (s : ℂ) :
    cubicPolyP b c s = s ^ 3 + ((3 * b + c ^ 3 : ℝ) : ℂ) * s ^ 2 +
      ((3 * b ^ 2 : ℝ) : ℂ) * s + ((b ^ 3 : ℝ) : ℂ) := rfl

/-- Sum-of-cubes representation $p(s) = (b + s)^3 + c^3 s^2$. -/
theorem cubicPolyP_eq_add_cubes (b c : ℝ) (s : ℂ) :
    cubicPolyP b c s = ((b : ℂ) + s) ^ 3 + (c : ℂ) ^ 3 * s ^ 2 := by
  rw [cubicPolyP_def]; push_cast; ring

/-- Rational Laplace component $\tilde{R}(s) = 1 / p(s)$. -/
noncomputable def laplaceR (b c : ℝ) (s : ℂ) : ℂ := 1 / cubicPolyP b c s

/-- Definitional unfolding of `laplaceR`. -/
lemma laplaceR_def (b c : ℝ) (s : ℂ) : laplaceR b c s = 1 / cubicPolyP b c s := rfl

/-- Rational Laplace component $\tilde{Q}(s) = s \tilde{R}(s) = s / p(s)$. -/
noncomputable def laplaceQ (b c : ℝ) (s : ℂ) : ℂ := s * laplaceR b c s

/-- Definitional unfolding of `laplaceQ`. -/
lemma laplaceQ_def (b c : ℝ) (s : ℂ) : laplaceQ b c s = s * laplaceR b c s := rfl

/-- Fractional Laplace component $\tilde{U}_\nu(s) = s^\nu / p(s)$. -/
noncomputable def laplaceU (b c : ℝ) (ν s : ℂ) : ℂ := s ^ ν / cubicPolyP b c s

/-- Definitional unfolding of `laplaceU`. -/
lemma laplaceU_def (b c : ℝ) (ν s : ℂ) : laplaceU b c ν s = s ^ ν / cubicPolyP b c s := rfl

/-- Rationalized decomposition of $\frac{1}{\mu}\tilde{G}_{1/3}(s)$ into $\tilde{R}(s)$,
$\tilde{Q}(s)$, $\tilde{U}_{2/3}(s)$, and $\tilde{U}_{4/3}(s)$ via $x = b + s$, $y = c s^{2/3}$. -/
theorem millerLaplaceModulusOneThird_decomposition {μ : ℝ} (hμ : μ ≠ 0) (b c : ℝ) {s : ℂ}
    (hs2 : (s ^ ((2 : ℂ) / 3)) ^ 2 = s ^ ((4 : ℂ) / 3)) (hs3 : (s ^ ((2 : ℂ) / 3)) ^ 3 = s ^ 2)
    (hden : (b : ℂ) + s + (c : ℂ) * s ^ ((2 : ℂ) / 3) ≠ 0)
    (hfac : ((b : ℂ) + s) ^ 2 - ((b : ℂ) + s) * ((c : ℂ) * s ^ ((2 : ℂ) / 3)) +
      ((c : ℂ) * s ^ ((2 : ℂ) / 3)) ^ 2 ≠ 0) :
    (1 / (μ : ℂ)) * millerLaplaceModulusOneThird μ b c s =
      (b : ℂ) ^ 2 * laplaceR b c s + 2 * (b : ℂ) * laplaceQ b c s + s * laplaceQ b c s -
        (b : ℂ) * (c : ℂ) * laplaceU b c (2 / 3) s - (c : ℂ) * (s * laplaceU b c (2 / 3) s) +
        (c : ℂ) ^ 2 * laplaceU b c (4 / 3) s := by
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  have hcube : ((b : ℂ) + s + (c : ℂ) * s ^ ((2 : ℂ) / 3)) *
      (((b : ℂ) + s) ^ 2 - ((b : ℂ) + s) * ((c : ℂ) * s ^ ((2 : ℂ) / 3)) +
        ((c : ℂ) * s ^ ((2 : ℂ) / 3)) ^ 2) = cubicPolyP b c s := by
    rw [cubic_sum_factorization, cubicPolyP_eq_add_cubes, mul_pow, hs3]
  have hp_ne : cubicPolyP b c s ≠ 0 := hcube ▸ mul_ne_zero hden hfac
  rw [millerLaplaceModulusOneThird_def, laplaceQ_def, laplaceR_def, laplaceU_def, laplaceU_def]
  have h1 : (1 / (μ : ℂ)) * ((μ : ℂ) / ((b : ℂ) + s + (c : ℂ) * s ^ ((2 : ℂ) / 3))) =
      (((b : ℂ) + s) ^ 2 - ((b : ℂ) + s) * ((c : ℂ) * s ^ ((2 : ℂ) / 3)) +
        ((c : ℂ) * s ^ ((2 : ℂ) / 3)) ^ 2) / cubicPolyP b c s := by
    rw [eq_div_iff hp_ne, ← hcube]; field_simp [hμc, hden]
  rw [h1, mul_pow, hs2]; ring

/-- Positive-real specialization of `millerLaplaceModulusOneThird_decomposition` for
$\mu \ne 0$ and $b, c, s > 0$. -/
theorem millerLaplaceModulusOneThird_decomposition_of_pos_real {μ b c s : ℝ}
    (hμ : μ ≠ 0) (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) :
    (1 / (μ : ℂ)) * millerLaplaceModulusOneThird μ b c (s : ℂ) =
      (b : ℂ) ^ 2 * laplaceR b c (s : ℂ) + 2 * (b : ℂ) * laplaceQ b c (s : ℂ) +
        (s : ℂ) * laplaceQ b c (s : ℂ) - (b : ℂ) * (c : ℂ) * laplaceU b c (2 / 3) (s : ℂ) -
        (c : ℂ) * ((s : ℂ) * laplaceU b c (2 / 3) (s : ℂ)) +
        (c : ℂ) ^ 2 * laplaceU b c (4 / 3) (s : ℂ) := by
  have hcpow : (s : ℂ) ^ ((2 : ℂ) / 3) = ((s ^ ((2 : ℝ) / 3) : ℝ) : ℂ) := by
    have h := (Complex.ofReal_cpow hs.le (2 / 3)).symm; push_cast at h; exact h
  have hs2 : ((s : ℂ) ^ ((2 : ℂ) / 3)) ^ 2 = (s : ℂ) ^ ((4 : ℂ) / 3) := by
    rw [hcpow, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le,
      show (2 : ℝ) / 3 * (2 : ℕ) = 4 / 3 by norm_num, Complex.ofReal_cpow hs.le]; push_cast; rfl
  have hs3 : ((s : ℂ) ^ ((2 : ℂ) / 3)) ^ 3 = (s : ℂ) ^ 2 := by
    rw [hcpow, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le,
      show (2 : ℝ) / 3 * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast, Complex.ofReal_pow]
  have hy_pos : 0 < c * s ^ ((2 : ℝ) / 3) := mul_pos hc (Real.rpow_pos_of_pos hs _)
  have hden : (b : ℂ) + (s : ℂ) + (c : ℂ) * (s : ℂ) ^ ((2 : ℂ) / 3) ≠ 0 := by
    rw [hcpow]; exact_mod_cast (add_pos (add_pos hb hs) hy_pos).ne'
  have hfac : ((b : ℂ) + (s : ℂ)) ^ 2 -
      ((b : ℂ) + (s : ℂ)) * ((c : ℂ) * (s : ℂ) ^ ((2 : ℂ) / 3)) +
      ((c : ℂ) * (s : ℂ) ^ ((2 : ℂ) / 3)) ^ 2 ≠ 0 := by
    rw [hcpow]
    have hq : 0 < (b + s) ^ 2 - (b + s) * (c * s ^ ((2 : ℝ) / 3)) +
        (c * s ^ ((2 : ℝ) / 3)) ^ 2 := by
      nlinarith [sq_nonneg ((b + s) - c * s ^ ((2 : ℝ) / 3))]
    exact_mod_cast hq.ne'
  exact millerLaplaceModulusOneThird_decomposition hμ b c hs2 hs3 hden hfac

/-! ### Cardano's Roots $s_1, s_2, s_3$ and Partial Fractions -/

/-- Cardano auxiliary parameter $M = 3 b + c^3$. -/
def cardanoM (b c : ℝ) : ℝ := 3 * b + c ^ 3

/-- Definitional unfolding of `cardanoM`. -/
lemma cardanoM_def (b c : ℝ) : cardanoM b c = 3 * b + c ^ 3 := rfl

/-- Radicand $L^3 = \frac{3}{2}\sqrt{3 b^3 c^6 (27 b + 4 c^3)} - \frac{27}{2} b^2 c^3 -
9 b c^6 - c^9$ of Cardano's parameter $L$. -/
noncomputable def cardanoL3 (b c : ℝ) : ℝ :=
  (3 / 2) * Real.sqrt (3 * b ^ 3 * c ^ 6 * (27 * b + 4 * c ^ 3)) -
    (27 / 2) * b ^ 2 * c ^ 3 - 9 * b * c ^ 6 - c ^ 9

/-- Definitional unfolding of `cardanoL3`. -/
lemma cardanoL3_def (b c : ℝ) :
    cardanoL3 b c = (3 / 2) * Real.sqrt (3 * b ^ 3 * c ^ 6 * (27 * b + 4 * c ^ 3)) -
      (27 / 2) * b ^ 2 * c ^ 3 - 9 * b * c ^ 6 - c ^ 9 := rfl

/-- Conjugate difference-of-squares identity for the Cardano radicand:
$\bigl(\frac{27}{2} b^2 c^3 + 9 b c^6 + c^9\bigr)^2 -
\bigl(\frac{3}{2}\sqrt{3 b^3 c^6 (27 b + 4 c^3)}\bigr)^2 = ((6 b + c^3) c^3)^3$ for $b, c \ge 0$. -/
theorem cardano_radicand_sq_sub_sq {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ((27 / 2) * b ^ 2 * c ^ 3 + 9 * b * c ^ 6 + c ^ 9) ^ 2 -
      ((3 / 2) * Real.sqrt (3 * b ^ 3 * c ^ 6 * (27 * b + 4 * c ^ 3))) ^ 2 =
      ((6 * b + c ^ 3) * c ^ 3) ^ 3 := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

/-- For $b, c > 0$, the Cardano radicand `cardanoL3 b c` is strictly negative. -/
theorem cardanoL3_neg {b c : ℝ} (hb : 0 < b) (hc : 0 < c) : cardanoL3 b c < 0 := by
  have hsq := cardano_radicand_sq_sub_sq hb.le hc.le
  have hpos : 0 < ((6 * b + c ^ 3) * c ^ 3) ^ 3 := by positivity
  have hsum_pos : 0 < ((27 / 2) * b ^ 2 * c ^ 3 + 9 * b * c ^ 6 + c ^ 9) +
      (3 / 2) * Real.sqrt (3 * b ^ 3 * c ^ 6 * (27 * b + 4 * c ^ 3)) := by positivity
  have hprod : (((27 / 2) * b ^ 2 * c ^ 3 + 9 * b * c ^ 6 + c ^ 9) -
      (3 / 2) * Real.sqrt (3 * b ^ 3 * c ^ 6 * (27 * b + 4 * c ^ 3))) *
      (((27 / 2) * b ^ 2 * c ^ 3 + 9 * b * c ^ 6 + c ^ 9) +
      (3 / 2) * Real.sqrt (3 * b ^ 3 * c ^ 6 * (27 * b + 4 * c ^ 3))) =
      ((6 * b + c ^ 3) * c ^ 3) ^ 3 := by linear_combination hsq
  have hdiff_pos : 0 < ((27 / 2) * b ^ 2 * c ^ 3 + 9 * b * c ^ 6 + c ^ 9) -
      (3 / 2) * Real.sqrt (3 * b ^ 3 * c ^ 6 * (27 * b + 4 * c ^ 3)) :=
    pos_of_mul_pos_left (hprod.symm ▸ hpos) hsum_pos.le
  rw [cardanoL3_def]; linarith

/-- Real cube-root parameter $L = -(-L_3)^{1/3}$ in Cardano's formula. -/
noncomputable def cardanoL (b c : ℝ) : ℝ := -((-cardanoL3 b c) ^ ((1 : ℝ) / 3))

/-- Definitional unfolding of `cardanoL`. -/
lemma cardanoL_def (b c : ℝ) : cardanoL b c = -((-cardanoL3 b c) ^ ((1 : ℝ) / 3)) := rfl

/-- For $b, c > 0$, `cardanoL b c` is strictly negative. -/
theorem cardanoL_neg {b c : ℝ} (hb : 0 < b) (hc : 0 < c) : cardanoL b c < 0 := by
  rw [cardanoL_def, neg_lt_zero]
  exact Real.rpow_pos_of_pos (neg_pos.mpr (cardanoL3_neg hb hc)) _

/-- For $b, c > 0$, `cardanoL b c` is nonzero. -/
theorem cardanoL_ne_zero {b c : ℝ} (hb : 0 < b) (hc : 0 < c) : cardanoL b c ≠ 0 :=
  (cardanoL_neg hb hc).ne

/-- For $b, c > 0$, $(L(b, c))^3 = L_3(b, c)$. -/
theorem cardanoL_pow_three {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (cardanoL b c) ^ 3 = cardanoL3 b c := by
  have hpos : 0 < -cardanoL3 b c := neg_pos.mpr (cardanoL3_neg hb hc)
  rw [cardanoL_def, Odd.neg_pow (by decide : Odd 3), ← Real.rpow_natCast,
    ← Real.rpow_mul hpos.le, show (1 : ℝ) / 3 * (3 : ℕ) = 1 by norm_num, Real.rpow_one, neg_neg]

/-- Cardano auxiliary parameter $N = (6 b + c^3) c^3 / L$. -/
noncomputable def cardanoN (b c : ℝ) : ℝ := (6 * b + c ^ 3) * c ^ 3 / cardanoL b c

/-- Definitional unfolding of `cardanoN`. -/
lemma cardanoN_def (b c : ℝ) : cardanoN b c = (6 * b + c ^ 3) * c ^ 3 / cardanoL b c := rfl

/-- Product identity $L \cdot N = (6 b + c^3) c^3$ for $b, c > 0$. -/
theorem cardanoL_mul_cardanoN {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    cardanoL b c * cardanoN b c = (6 * b + c ^ 3) * c ^ 3 :=
  mul_div_cancel₀ _ (cardanoL_ne_zero hb hc)

/-- Sum-of-cubes identity $L^3 + N^3 = -(27 b^2 c^3 + 18 b c^6 + 2 c^9)$ for $b, c > 0$. -/
theorem cardanoL_pow_three_add_cardanoN_pow_three {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (cardanoL b c) ^ 3 + (cardanoN b c) ^ 3 =
      -(27 * b ^ 2 * c ^ 3 + 18 * b * c ^ 6 + 2 * c ^ 9) := by
  have hL3 : (cardanoL b c) ^ 3 = cardanoL3 b c := cardanoL_pow_three hb hc
  have hL3_ne : (cardanoL b c) ^ 3 ≠ 0 := pow_ne_zero 3 (cardanoL_ne_zero hb hc)
  have hsq := cardano_radicand_sq_sub_sq hb.le hc.le
  have hprod : (cardanoL b c) ^ 3 * (cardanoN b c) ^ 3 =
      (cardanoL b c) ^ 3 * (-((27 / 2) * b ^ 2 * c ^ 3 + 9 * b * c ^ 6 + c ^ 9) -
        (3 / 2) * Real.sqrt (3 * b ^ 3 * c ^ 6 * (27 * b + 4 * c ^ 3))) := by
    rw [← mul_pow, cardanoL_mul_cardanoN hb hc, ← hsq, hL3, cardanoL3_def]; ring
  rw [hL3, mul_left_cancel₀ hL3_ne hprod, cardanoL3_def]; ring

/-- For $b, c > 0$, Cardano's parameters $L$ and $N$ are distinct ($L \ne N$). -/
theorem cardanoL_ne_cardanoN {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    cardanoL b c ≠ cardanoN b c := by
  intro h
  have hsum := cardanoL_pow_three_add_cardanoN_pow_three hb hc
  rw [← h, ← two_mul, cardanoL_pow_three hb hc, cardanoL3_def] at hsum
  have hsqrt_pos : 0 < Real.sqrt (3 * b ^ 3 * c ^ 6 * (27 * b + 4 * c ^ 3)) :=
    Real.sqrt_pos.mpr (by positivity)
  linarith

/-- The three Cardano roots $s_1, s_2, s_3$ (indexed by `Fin 3`) of the cubic polynomial $p(s)$. -/
noncomputable def cubicRoot (b c : ℝ) : Fin 3 → ℂ
  | 0 => -(1 / 3 : ℂ) * ((cardanoM b c : ℂ) - (cardanoN b c : ℂ) - (cardanoL b c : ℂ))
  | 1 => -(1 / 3 : ℂ) * ((cardanoM b c : ℂ) +
      Complex.exp (Complex.I * Real.pi / 3) * (cardanoN b c : ℂ) +
      Complex.exp (-Complex.I * Real.pi / 3) * (cardanoL b c : ℂ))
  | 2 => -(1 / 3 : ℂ) * ((cardanoM b c : ℂ) +
      Complex.exp (-Complex.I * Real.pi / 3) * (cardanoN b c : ℂ) +
      Complex.exp (Complex.I * Real.pi / 3) * (cardanoL b c : ℂ))

/-- Formula for `cubicRoot b c 0`. -/
lemma cubicRoot_zero (b c : ℝ) :
    cubicRoot b c 0 =
      -(1 / 3 : ℂ) * ((cardanoM b c : ℂ) - (cardanoN b c : ℂ) - (cardanoL b c : ℂ)) := rfl

/-- Formula for `cubicRoot b c 1`. -/
lemma cubicRoot_one (b c : ℝ) :
    cubicRoot b c 1 = -(1 / 3 : ℂ) * ((cardanoM b c : ℂ) +
      Complex.exp (Complex.I * Real.pi / 3) * (cardanoN b c : ℂ) +
      Complex.exp (-Complex.I * Real.pi / 3) * (cardanoL b c : ℂ)) := rfl

/-- Formula for `cubicRoot b c 2`. -/
lemma cubicRoot_two (b c : ℝ) :
    cubicRoot b c 2 = -(1 / 3 : ℂ) * ((cardanoM b c : ℂ) +
      Complex.exp (-Complex.I * Real.pi / 3) * (cardanoN b c : ℂ) +
      Complex.exp (Complex.I * Real.pi / 3) * (cardanoL b c : ℂ)) := rfl

/-- Explicit rectangular evaluation $\mathrm{e}^{\mathrm{i}\pi/3} = \frac{1}{2} +
\mathrm{i}\frac{\sqrt{3}}{2}$. -/
theorem exp_I_mul_pi_div_three :
    Complex.exp (Complex.I * Real.pi / 3) = 1 / 2 + Complex.I * (Real.sqrt 3 / 2) := by
  have harg : Complex.I * (Real.pi : ℂ) / 3 = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

/-- Explicit rectangular evaluation $\mathrm{e}^{-\mathrm{i}\pi/3} = \frac{1}{2} -
\mathrm{i}\frac{\sqrt{3}}{2}$. -/
theorem exp_neg_I_mul_pi_div_three :
    Complex.exp (-Complex.I * Real.pi / 3) = 1 / 2 - Complex.I * (Real.sqrt 3 / 2) := by
  have harg : -Complex.I * (Real.pi : ℂ) / 3 = ((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

/-- The first Cardano root `cubicRoot b c 0` has vanishing imaginary part. -/
theorem cubicRoot_zero_im (b c : ℝ) : (cubicRoot b c 0).im = 0 := by
  have h0 : cubicRoot b c 0 =
      ((-(1 / 3) * (cardanoM b c - cardanoN b c - cardanoL b c) : ℝ) : ℂ) := by
    rw [cubicRoot_zero]; push_cast; ring
  rw [h0, Complex.ofReal_im]

/-- Complex conjugation fixes `cubicRoot b c 0`. -/
theorem cubicRoot_zero_conj (b c : ℝ) : starRingEnd ℂ (cubicRoot b c 0) = cubicRoot b c 0 :=
  Complex.conj_eq_iff_im.mpr (cubicRoot_zero_im b c)

/-- The third Cardano root `cubicRoot b c 2` is the complex conjugate of `cubicRoot b c 1`. -/
theorem cubicRoot_two_eq_star_one (b c : ℝ) :
    cubicRoot b c 2 = starRingEnd ℂ (cubicRoot b c 1) := by
  rw [cubicRoot_one, cubicRoot_two, exp_I_mul_pi_div_three, exp_neg_I_mul_pi_div_three]
  simp only [map_mul, map_neg, map_div₀, map_ofNat, map_one, map_add, map_sub,
    Complex.conj_ofReal, Complex.conj_I]
  ring

/-- For $b, c > 0$, the cubic polynomial $p(s)$ factors over its three Cardano roots:
$p(s) = \prod_{k=0}^2 (s - s_k)$. -/
theorem cubicPolyP_eq_prod {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (s : ℂ) :
    cubicPolyP b c s = ∏ k : Fin 3, (s - cubicRoot b c k) := by
  rw [Fin.prod_univ_three, cubicRoot_zero, cubicRoot_one, cubicRoot_two,
    exp_I_mul_pi_div_three, exp_neg_I_mul_pi_div_three, cubicPolyP_def, cardanoM_def]
  set ω₁ : ℂ := 1 / 2 + Complex.I * (Real.sqrt 3 / 2)
  set ω₂ : ℂ := 1 / 2 - Complex.I * (Real.sqrt 3 / 2)
  have hsqrt3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hω_add : ω₁ + ω₂ = 1 := by dsimp only [ω₁, ω₂]; ring
  have hω_mul : ω₁ * ω₂ = 1 := by
    dsimp only [ω₁, ω₂]
    linear_combination -(1 / 4 : ℂ) * (Real.sqrt 3 : ℂ) ^ 2 * hI + (1 / 4 : ℂ) * hsqrt3
  have hω_sq : ω₁ ^ 2 + ω₂ ^ 2 = -1 := by
    linear_combination (ω₁ + ω₂ + 1) * hω_add - 2 * hω_mul
  have hLN : (cardanoL b c : ℂ) * (cardanoN b c : ℂ) =
      (6 * (b : ℂ) + (c : ℂ) ^ 3) * (c : ℂ) ^ 3 := by
    exact_mod_cast cardanoL_mul_cardanoN hb hc
  have hL3N3 : (cardanoL b c : ℂ) ^ 3 + (cardanoN b c : ℂ) ^ 3 =
      -(27 * (b : ℂ) ^ 2 * (c : ℂ) ^ 3 + 18 * (b : ℂ) * (c : ℂ) ^ 6 + 2 * (c : ℂ) ^ 9) := by
    exact_mod_cast cardanoL_pow_three_add_cardanoN_pow_three hb hc
  set L : ℂ := (cardanoL b c : ℂ)
  set N : ℂ := (cardanoN b c : ℂ)
  set M : ℂ := ((3 * b + c ^ 3 : ℝ) : ℂ)
  have hprod12 :
      (s - -(1 / 3) * (M + ω₁ * N + ω₂ * L)) * (s - -(1 / 3) * (M + ω₂ * N + ω₁ * L)) =
        (s + M / 3) ^ 2 + (s + M / 3) * ((N + L) / 3) + (N ^ 2 - L * N + L ^ 2) / 9 := by
    linear_combination ((1 / 3 : ℂ) * (s + M / 3) * (N + L)) * hω_add +
      ((1 / 9 : ℂ) * (N ^ 2 + L ^ 2)) * hω_mul + ((1 / 9 : ℂ) * L * N) * hω_sq
  have hprod012 :
      (s - -(1 / 3) * (M - N - L)) *
        ((s - -(1 / 3) * (M + ω₁ * N + ω₂ * L)) * (s - -(1 / 3) * (M + ω₂ * N + ω₁ * L))) =
        (s + M / 3) ^ 3 - (L * N / 3) * (s + M / 3) - (L ^ 3 + N ^ 3) / 27 := by
    rw [hprod12]; ring
  rw [mul_assoc, hprod012, hLN, hL3N3]; dsimp only [M]; push_cast; ring

/-- Each Cardano root $s_k$ is a root of $p(s) = 0$ for $b, c > 0$. -/
theorem cubicPolyP_cubicRoot {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (k : Fin 3) :
    cubicPolyP b c (cubicRoot b c k) = 0 := by
  rw [cubicPolyP_eq_prod hb hc]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)

/-- For $b, c > 0$, the three Cardano roots $s_0, s_1, s_2$ are pairwise distinct. -/
theorem cubicRoot_injective {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Function.Injective (cubicRoot b c) := by
  have him0 : (cubicRoot b c 0).im = 0 := cubicRoot_zero_im b c
  have him1 : (cubicRoot b c 1).im = -(Real.sqrt 3 / 6) * (cardanoN b c - cardanoL b c) := by
    have h1 : cubicRoot b c 1 =
        ((-(1 / 3) * (cardanoM b c + (1 / 2) * cardanoN b c + (1 / 2) * cardanoL b c) : ℝ) : ℂ) +
          ((-(Real.sqrt 3 / 6) * (cardanoN b c - cardanoL b c) : ℝ) : ℂ) * Complex.I := by
      rw [cubicRoot_one, exp_I_mul_pi_div_three, exp_neg_I_mul_pi_div_three]; push_cast; ring
    rw [h1, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_I_im, Complex.ofReal_re]
  have him2 : (cubicRoot b c 2).im = (Real.sqrt 3 / 6) * (cardanoN b c - cardanoL b c) := by
    rw [cubicRoot_two_eq_star_one, Complex.conj_im, him1]; ring
  have him_ne : (Real.sqrt 3 / 6) * (cardanoN b c - cardanoL b c) ≠ 0 :=
    mul_ne_zero (by positivity) (sub_ne_zero.mpr (cardanoL_ne_cardanoN hb hc).symm)
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso; have h : (cubicRoot b c 0).im = (cubicRoot b c 1).im := congrArg Complex.im hij
    rw [him0, him1] at h; exact him_ne (by linarith)
  · exfalso; have h : (cubicRoot b c 0).im = (cubicRoot b c 2).im := congrArg Complex.im hij
    rw [him0, him2] at h; exact him_ne (by linarith)
  · exfalso; have h : (cubicRoot b c 1).im = (cubicRoot b c 0).im := congrArg Complex.im hij
    rw [him1, him0] at h; exact him_ne (by linarith)
  · rfl
  · exfalso; have h : (cubicRoot b c 1).im = (cubicRoot b c 2).im := congrArg Complex.im hij
    rw [him1, him2] at h; exact him_ne (by linarith)
  · exfalso; have h : (cubicRoot b c 2).im = (cubicRoot b c 0).im := congrArg Complex.im hij
    rw [him2, him0] at h; exact him_ne (by linarith)
  · exfalso; have h : (cubicRoot b c 2).im = (cubicRoot b c 1).im := congrArg Complex.im hij
    rw [him2, him1] at h; exact him_ne (by linarith)
  · rfl

/-- For $b, c > 0$, every Cardano root $s_k$ is nonzero ($s_k \ne 0$). -/
theorem cubicRoot_ne_zero {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (k : Fin 3) :
    cubicRoot b c k ≠ 0 := by
  intro hk
  have hroot := cubicPolyP_cubicRoot hb hc k
  rw [hk, cubicPolyP_def] at hroot
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    zero_add, Complex.ofReal_eq_zero] at hroot
  exact (pow_pos hb 3).ne' hroot

/-- Partial-fraction coefficient $\alpha_k = \prod_{j \ne k} \frac{1}{r_k - r_j}$ associated with a
triple of roots $r : \mathrm{Fin}\,3 \to \mathbb{C}$. -/
noncomputable def alphaCoeff (r : Fin 3 → ℂ) (k : Fin 3) : ℂ :=
  ∏ j ∈ Finset.univ.erase k, (1 / (r k - r j))

/-- Definitional unfolding of `alphaCoeff`. -/
lemma alphaCoeff_def (r : Fin 3 → ℂ) (k : Fin 3) :
    alphaCoeff r k = ∏ j ∈ Finset.univ.erase k, (1 / (r k - r j)) := rfl

/-- Product formula for `alphaCoeff r 0`. -/
lemma alphaCoeff_zero (r : Fin 3 → ℂ) :
    alphaCoeff r 0 = (1 / (r 0 - r 1)) * (1 / (r 0 - r 2)) := by
  rw [alphaCoeff_def, show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide,
    Finset.prod_pair (by decide)]

/-- Product formula for `alphaCoeff r 1`. -/
lemma alphaCoeff_one (r : Fin 3 → ℂ) :
    alphaCoeff r 1 = (1 / (r 1 - r 0)) * (1 / (r 1 - r 2)) := by
  rw [alphaCoeff_def, show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide,
    Finset.prod_pair (by decide)]

/-- Product formula for `alphaCoeff r 2`. -/
lemma alphaCoeff_two (r : Fin 3 → ℂ) :
    alphaCoeff r 2 = (1 / (r 2 - r 0)) * (1 / (r 2 - r 1)) := by
  rw [alphaCoeff_def, show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide,
    Finset.prod_pair (by decide)]

/-- Complex conjugation fixes `alphaCoeff (cubicRoot b c) 0`. -/
theorem alphaCoeff_zero_conj (b c : ℝ) :
    starRingEnd ℂ (alphaCoeff (cubicRoot b c) 0) = alphaCoeff (cubicRoot b c) 0 := by
  rw [alphaCoeff_zero]
  simp only [map_mul, map_div₀, map_one, map_sub, cubicRoot_zero_conj, ← cubicRoot_two_eq_star_one]
  rw [show starRingEnd ℂ (cubicRoot b c 2) = cubicRoot b c 1 by
    rw [cubicRoot_two_eq_star_one, Complex.conj_conj], mul_comm]

/-- The coefficient `alphaCoeff (cubicRoot b c) 2` is the complex conjugate of
`alphaCoeff (cubicRoot b c) 1`. -/
theorem alphaCoeff_two_eq_star_one (b c : ℝ) :
    alphaCoeff (cubicRoot b c) 2 = starRingEnd ℂ (alphaCoeff (cubicRoot b c) 1) := by
  rw [alphaCoeff_one, alphaCoeff_two]
  simp only [map_mul, map_div₀, map_one, map_sub, cubicRoot_zero_conj, ← cubicRoot_two_eq_star_one]
  rw [show starRingEnd ℂ (cubicRoot b c 2) = cubicRoot b c 1 by
    rw [cubicRoot_two_eq_star_one, Complex.conj_conj]]

private lemma sum_alphaCoeff_mul_eq {r : Fin 3 → ℂ} (hr : Function.Injective r) (w : Fin 3 → ℂ) :
    ∑ k : Fin 3, alphaCoeff r k * w k =
      (w 0 * (r 1 - r 2) - w 1 * (r 0 - r 2) + w 2 * (r 0 - r 1)) /
        ((r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2)) := by
  have h01 : r 0 - r 1 ≠ 0 := sub_ne_zero.mpr (hr.ne (by decide))
  have h02 : r 0 - r 2 ≠ 0 := sub_ne_zero.mpr (hr.ne (by decide))
  have h10 : r 1 - r 0 ≠ 0 := sub_ne_zero.mpr (hr.ne (by decide))
  have h12 : r 1 - r 2 ≠ 0 := sub_ne_zero.mpr (hr.ne (by decide))
  have h20 : r 2 - r 0 ≠ 0 := sub_ne_zero.mpr (hr.ne (by decide))
  have h21 : r 2 - r 1 ≠ 0 := sub_ne_zero.mpr (hr.ne (by decide))
  rw [Fin.sum_univ_three, alphaCoeff_zero, alphaCoeff_one, alphaCoeff_two]
  field_simp [h01, h02, h10, h12, h20, h21]; ring

/-- First partial-fraction moment identity $\sum_{k=0}^2 \alpha_k = 0$ for pairwise distinct $r$. -/
theorem sum_alphaCoeff_eq_zero {r : Fin 3 → ℂ} (hr : Function.Injective r) :
    ∑ k : Fin 3, alphaCoeff r k = 0 := by
  simpa using (sum_alphaCoeff_mul_eq hr fun _ ↦ 1).trans (by ring)

/-- Second partial-fraction moment identity $\sum_{k=0}^2 \alpha_k r_k = 0$ for pairwise distinct
$r$. -/
theorem sum_alphaCoeff_mul_eq_zero {r : Fin 3 → ℂ} (hr : Function.Injective r) :
    ∑ k : Fin 3, alphaCoeff r k * r k = 0 :=
  (sum_alphaCoeff_mul_eq hr r).trans (by ring)

/-- Third partial-fraction moment identity $\sum_{k=0}^2 \alpha_k r_k^2 = 1$ for pairwise distinct
$r$. -/
theorem sum_alphaCoeff_mul_sq_eq_one {r : Fin 3 → ℂ} (hr : Function.Injective r) :
    ∑ k : Fin 3, alphaCoeff r k * r k ^ 2 = 1 := by
  rw [sum_alphaCoeff_mul_eq hr fun k ↦ r k ^ 2,
    show r 0 ^ 2 * (r 1 - r 2) - r 1 ^ 2 * (r 0 - r 2) + r 2 ^ 2 * (r 0 - r 1) =
      (r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2) by ring]
  exact div_self (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hr.ne (by decide)))
    (sub_ne_zero.mpr (hr.ne (by decide)))) (sub_ne_zero.mpr (hr.ne (by decide))))

/-- Partial-fraction decomposition $\frac{1}{\prod_{k=0}^2 (s - r_k)} =
\sum_{k=0}^2 \frac{\alpha_k}{s - r_k}$ for pairwise distinct $r$ and $s \ne r_k$. -/
theorem inv_prod_sub_eq_sum_alphaCoeff {r : Fin 3 → ℂ} (hr : Function.Injective r) {s : ℂ}
    (hs : ∀ k, s ≠ r k) :
    (1 / ∏ k : Fin 3, (s - r k)) = ∑ k : Fin 3, alphaCoeff r k / (s - r k) := by
  simp_rw [div_eq_mul_inv (alphaCoeff r _), sum_alphaCoeff_mul_eq hr fun k ↦ (s - r k)⁻¹]
  have hd : (r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hr.ne (by decide)))
      (sub_ne_zero.mpr (hr.ne (by decide)))) (sub_ne_zero.mpr (hr.ne (by decide)))
  have hs0 : s - r 0 ≠ 0 := sub_ne_zero.mpr (hs 0)
  have hs1 : s - r 1 ≠ 0 := sub_ne_zero.mpr (hs 1)
  have hs2 : s - r 2 ≠ 0 := sub_ne_zero.mpr (hs 2)
  rw [Fin.prod_univ_three, eq_div_iff hd]; field_simp [hs0, hs1, hs2]; ring

/-- Partial-fraction expansion of $\tilde{R}(s) = 1 / p(s) = \sum_{k=0}^2 \frac{\alpha_k}{s - s_k}$
for $b, c > 0$ and $s \ne s_k$. -/
theorem laplaceR_eq_sum_alphaCoeff {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {s : ℂ}
    (hs : ∀ k, s ≠ cubicRoot b c k) :
    laplaceR b c s = ∑ k : Fin 3, alphaCoeff (cubicRoot b c) k / (s - cubicRoot b c k) := by
  rw [laplaceR_def, cubicPolyP_eq_prod hb hc,
    inv_prod_sub_eq_sum_alphaCoeff (cubicRoot_injective hb hc) hs]

/-! ### Section 2.1: $R(t)$, Derivatives, and Initial Conditions -/

/-- Time-domain rational component $R(t) = \sum_{k=0}^2 \alpha_k \mathrm{e}^{r_k t}$. -/
noncomputable def timeR (r : Fin 3 → ℂ) (t : ℝ) : ℂ :=
  ∑ k : Fin 3, alphaCoeff r k * Complex.exp (r k * (t : ℂ))

/-- Definitional unfolding of `timeR`. -/
lemma timeR_def (r : Fin 3 → ℂ) (t : ℝ) :
    timeR r t = ∑ k : Fin 3, alphaCoeff r k * Complex.exp (r k * (t : ℂ)) := rfl

/-- First derivative $R'(t) = \sum_{k=0}^2 \alpha_k r_k \mathrm{e}^{r_k t}$. -/
noncomputable def timeRDeriv1 (r : Fin 3 → ℂ) (t : ℝ) : ℂ :=
  ∑ k : Fin 3, alphaCoeff r k * r k * Complex.exp (r k * (t : ℂ))

/-- Definitional unfolding of `timeRDeriv1`. -/
lemma timeRDeriv1_def (r : Fin 3 → ℂ) (t : ℝ) :
    timeRDeriv1 r t = ∑ k : Fin 3, alphaCoeff r k * r k * Complex.exp (r k * (t : ℂ)) := rfl

/-- Second derivative $R''(t) = \sum_{k=0}^2 \alpha_k r_k^2 \mathrm{e}^{r_k t}$. -/
noncomputable def timeRDeriv2 (r : Fin 3 → ℂ) (t : ℝ) : ℂ :=
  ∑ k : Fin 3, alphaCoeff r k * r k ^ 2 * Complex.exp (r k * (t : ℂ))

/-- Definitional unfolding of `timeRDeriv2`. -/
lemma timeRDeriv2_def (r : Fin 3 → ℂ) (t : ℝ) :
    timeRDeriv2 r t = ∑ k : Fin 3, alphaCoeff r k * r k ^ 2 * Complex.exp (r k * (t : ℂ)) := rfl

/-- The time derivative of `timeR r` at $t \in \mathbb{R}$ is `timeRDeriv1 r t`. -/
theorem hasDerivAt_timeR (r : Fin 3 → ℂ) (t : ℝ) :
    HasDerivAt (timeR r) (timeRDeriv1 r t) t := by
  rw [timeRDeriv1_def]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hd : HasDerivAt (fun s : ℝ ↦ r k * (s : ℂ)) (r k) t := by
    simpa using ((hasDerivAt_id (t : ℂ)).comp_ofReal).const_mul (r k)
  exact (hd.cexp.const_mul (alphaCoeff r k)).congr_deriv (by ring)

/-- The time derivative of `timeRDeriv1 r` at $t \in \mathbb{R}$ is `timeRDeriv2 r t`. -/
theorem hasDerivAt_timeRDeriv1 (r : Fin 3 → ℂ) (t : ℝ) :
    HasDerivAt (timeRDeriv1 r) (timeRDeriv2 r t) t := by
  rw [timeRDeriv2_def]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hd : HasDerivAt (fun s : ℝ ↦ r k * (s : ℂ)) (r k) t := by
    simpa using ((hasDerivAt_id (t : ℂ)).comp_ofReal).const_mul (r k)
  exact (hd.cexp.const_mul (alphaCoeff r k * r k)).congr_deriv (by ring)

/-- Initial value $R(0) = \sum_{k=0}^2 \alpha_k = 0$ for pairwise distinct roots $r$. -/
theorem timeR_zero {r : Fin 3 → ℂ} (hr : Function.Injective r) : timeR r 0 = 0 := by
  simpa [timeR_def] using sum_alphaCoeff_eq_zero hr

/-- Initial derivative value $R'(0) = \sum_{k=0}^2 \alpha_k r_k = 0$ for pairwise distinct $r$. -/
theorem timeRDeriv1_zero {r : Fin 3 → ℂ} (hr : Function.Injective r) : timeRDeriv1 r 0 = 0 := by
  simpa [timeRDeriv1_def] using sum_alphaCoeff_mul_eq_zero hr

/-- Second derivative initial value $R''(0) = \sum_{k=0}^2 \alpha_k r_k^2 = 1$ for pairwise
distinct $r$. -/
theorem timeRDeriv2_zero {r : Fin 3 → ℂ} (hr : Function.Injective r) : timeRDeriv2 r 0 = 1 := by
  simpa [timeRDeriv2_def] using sum_alphaCoeff_mul_sq_eq_one hr

end Papers.arxiv_2408_06369
