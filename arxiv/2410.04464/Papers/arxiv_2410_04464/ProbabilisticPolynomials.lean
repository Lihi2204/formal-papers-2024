module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyu Wang, Yuankui Ma, Taekyun Kim, Dae
   San Kim, "Probabilistic degenerate Bernstein polynomials", arXiv:2410.04464,
   https://arxiv.org/abs/2410.04464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04464.ProbabilisticMGF

/-!
# Probabilistic Degenerate Stirling, Bell, Bernoulli, Euler, and Bernstein Polynomials

This module formalizes the probabilistic degenerate special numbers and polynomials associated
with a random variable $Y$ from Sections 1 and 2 of Wang, Ma, Kim, and Kim,
*Probabilistic degenerate Bernstein polynomials* (`arXiv:2410.04464`):

- Real powers $(1 + U)^a$ of formal power series with zero constant term and
  $(E[e_\lambda^Y(X)])^a$.
- Probabilistic degenerate Stirling numbers of the second kind
  $\genfrac{\{}{\}}{0pt}{}{n}{k}_{Y,\lambda}$.
- Probabilistic degenerate Bell polynomials $\phi_{n,\lambda}^Y(x)$.
- Probabilistic degenerate Bernoulli polynomials $\beta_{n,\lambda}^{(r,Y)}(x)$ of order $r$.
- Probabilistic degenerate Euler polynomials $\mathcal{E}_{n,\lambda}^Y(x)$.
- Probabilistic degenerate Bernstein polynomials $B_{k,n}^Y(x \mid \lambda)$, together with their
  deterministic specialization at $Y = 1$ and classical limit $\lambda \to 0$.

## Main declarations

- `Papers.arxiv_2410_04464.powSeriesOneAdd`: formal real power $(1 + U)^a$ for
  $\mathrm{constantCoeff}(U) = 0$.
- `Papers.arxiv_2410_04464.degMgfPowSeries`: formal series $(E[e_\lambda^Y(X)])^a$.
- `Papers.arxiv_2410_04464.probDegStirlingSecond`: probabilistic degenerate Stirling numbers of
  the second kind $\genfrac{\{}{\}}{0pt}{}{n}{k}_{Y,\lambda}$.
- `Papers.arxiv_2410_04464.probDegBellPoly`: probabilistic degenerate Bell polynomials
  $\phi_{n,\lambda}^Y(x)$.
- `Papers.arxiv_2410_04464.probDegBernoulliPolyOrder`: probabilistic degenerate Bernoulli
  polynomials of order $r$, $\beta_{n,\lambda}^{(r,Y)}(x)$.
- `Papers.arxiv_2410_04464.probDegEulerPoly`: probabilistic degenerate Euler polynomials
  $\mathcal{E}_{n,\lambda}^Y(x)$.
- `Papers.arxiv_2410_04464.probDegBernsteinPoly`: probabilistic degenerate Bernstein
  polynomials $B_{k,n}^Y(x \mid \lambda)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.04464`, Sections 1–2):

- Equation `\eqref{11}`: `probDegStirlingSecond`, `probDegStirlingSecondSeries_eq`,
  `probDegStirlingSecond_dirac_one`.
- Equation `\eqref{12}`: `probDegBellPoly`, `probDegBellPoly_eq_sum`.
- Equations `\eqref{13}` and `\eqref{20}`: `probDegBernoulliPolyOrder`,
  `probDegBernoulliOrderSeries_mul_pow_eq`.
- Equation `\eqref{14}`: `probDegEulerPoly`, `probDegEulerSeries_mul_eq`.
- Equation `\eqref{18}` and Section 2 intro: `probDegBernsteinPoly`,
  `probDegBernsteinSeries_eq`, `probDegBernsteinPoly_dirac_one`,
  `tendsto_probDegBernsteinPoly_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory
open scoped MeasureTheory ProbabilityTheory Topology PowerSeries

namespace Papers.arxiv_2410_04464

/-! ### Formal real powers $(1 + U)^a$ -/

section RealPowerSeries

/-- Formal real power $(1 + U)^a = \sum_{j=0}^{\infty} \binom{a}{j} U^j$ for a power series $U$
with zero constant term. -/
noncomputable def powSeriesOneAdd (U : PowerSeries ℝ) (a : ℝ) : PowerSeries ℝ :=
  (PowerSeries.binomialSeries ℝ a).subst U

/-- Definitional unfolding of `powSeriesOneAdd`. -/
theorem powSeriesOneAdd_def (U : PowerSeries ℝ) (a : ℝ) :
    powSeriesOneAdd U a = (PowerSeries.binomialSeries ℝ a).subst U := rfl

/-- Constant term of `powSeriesOneAdd U a` is $1$ when `constantCoeff U = 0`. -/
@[simp]
theorem constantCoeff_powSeriesOneAdd {U : PowerSeries ℝ} (hU : PowerSeries.constantCoeff U = 0)
    (a : ℝ) :
    PowerSeries.constantCoeff (powSeriesOneAdd U a) = 1 := by
  have hsub := hasSubst_of_constantCoeff_zero hU
  rw [powSeriesOneAdd_def, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_subst' hsub]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range 1)]
  · simp [PowerSeries.binomialSeries_coeff]
  · intro j hj
    simp only [Function.mem_support, ne_eq] at hj
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_one_iff]
    by_contra hj0
    apply hj
    have h0 : 0 < j := Nat.pos_of_ne_zero hj0
    rw [coeff_pow_eq_zero_of_constantCoeff_zero hU h0, smul_zero]

/-- Zero exponent $(1 + U)^0 = 1$. -/
@[simp]
theorem powSeriesOneAdd_zero {U : PowerSeries ℝ} (hU : PowerSeries.constantCoeff U = 0) :
    powSeriesOneAdd U 0 = 1 := by
  rw [powSeriesOneAdd_def, PowerSeries.binomialSeries_zero,
    ← PowerSeries.coe_substAlgHom (hasSubst_of_constantCoeff_zero hU), map_one]

/-- Unit exponent $(1 + U)^1 = 1 + U$. -/
@[simp]
theorem powSeriesOneAdd_one {U : PowerSeries ℝ} (hU : PowerSeries.constantCoeff U = 0) :
    powSeriesOneAdd U 1 = 1 + U := by
  have hsub := hasSubst_of_constantCoeff_zero hU
  have hbin1 : PowerSeries.binomialSeries ℝ (1 : ℝ) = 1 + PowerSeries.X := by
    ext n
    rcases n with _ | _ | n
    · simp [PowerSeries.binomialSeries_coeff]
    · simp [PowerSeries.binomialSeries_coeff]
    · have hc : Ring.choose (1 : ℝ) (n + 1 + 1) = 0 := by
        rw [← Nat.cast_one, Ring.choose_natCast]
        simp [Nat.choose_eq_zero_of_lt (by omega : 1 < n + 1 + 1)]
      rw [PowerSeries.binomialSeries_coeff, hc]
      simp [PowerSeries.coeff_X]
  rw [powSeriesOneAdd_def, hbin1, ← PowerSeries.coe_substAlgHom hsub, map_add, map_one,
    PowerSeries.coe_substAlgHom hsub, PowerSeries.subst_X hsub]

/-- Exponent addition law $(1 + U)^{a + b} = (1 + U)^a (1 + U)^b$. -/
theorem powSeriesOneAdd_add {U : PowerSeries ℝ} (hU : PowerSeries.constantCoeff U = 0) (a b : ℝ) :
    powSeriesOneAdd U (a + b) = powSeriesOneAdd U a * powSeriesOneAdd U b := by
  have hsub := hasSubst_of_constantCoeff_zero hU
  rw [powSeriesOneAdd_def, PowerSeries.binomialSeries_add, PowerSeries.subst_mul hsub,
    powSeriesOneAdd_def, powSeriesOneAdd_def]

/-- Natural power specialization $(1 + U)^m = (1 + U)^m$ for $m \in \mathbb{N}$. -/
@[simp]
theorem powSeriesOneAdd_natCast {U : PowerSeries ℝ} (hU : PowerSeries.constantCoeff U = 0)
    (m : ℕ) :
    powSeriesOneAdd U (m : ℝ) = (1 + U) ^ m := by
  induction m with
  | zero => simp [powSeriesOneAdd_zero hU]
  | succ m ih =>
    rw [Nat.cast_succ, powSeriesOneAdd_add hU, ih, powSeriesOneAdd_one hU, pow_succ]

/-- Exponential-logarithmic formula $(1 + U)^a = \exp(a \log(1 + U))$. -/
theorem powSeriesOneAdd_eq_subst_exp_log {U : PowerSeries ℝ}
    (hU : PowerSeries.constantCoeff U = 0) (a : ℝ) :
    powSeriesOneAdd U a =
      (PowerSeries.exp ℝ).subst (PowerSeries.C a * (PowerSeries.log ℝ).subst U) := by
  have hsubU := hasSubst_of_constantCoeff_zero hU
  have hsubLog : PowerSeries.HasSubst (PowerSeries.C a * PowerSeries.log ℝ) :=
    PowerSeries.HasSubst.log.mul_right
  rw [powSeriesOneAdd_def, ← PowerSeries.subst_exp_C_mul_log a,
    PowerSeries.subst_comp_subst_apply hsubLog hsubU, PowerSeries.subst_mul hsubU,
    PowerSeries.subst_C]
  rfl

private theorem constantCoeff_subst_log {U : PowerSeries ℝ} (hU : PowerSeries.constantCoeff U = 0) :
    PowerSeries.constantCoeff ((PowerSeries.log ℝ).subst U) = 0 := by
  have hsubU := hasSubst_of_constantCoeff_zero hU
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_subst' hsubU,
    finsum_eq_sum_of_support_subset _ (s := Finset.range 1)]
  · simp
  · intro j hj
    simp only [Function.mem_support, ne_eq] at hj
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_one_iff]
    by_contra hj0
    apply hj
    rw [coeff_pow_eq_zero_of_constantCoeff_zero hU (Nat.pos_of_ne_zero hj0), smul_zero]

/-- Exponent multiplication law $((1 + U)^a)^b = (1 + U)^{a b}$. -/
theorem powSeriesOneAdd_mul {U : PowerSeries ℝ} (hU : PowerSeries.constantCoeff U = 0) (a b : ℝ) :
    powSeriesOneAdd (powSeriesOneAdd U a - 1) b = powSeriesOneAdd U (a * b) := by
  have hU1 : PowerSeries.constantCoeff (powSeriesOneAdd U a - 1) = 0 := by
    simp [constantCoeff_powSeriesOneAdd hU]
  have hsubU1 := hasSubst_of_constantCoeff_zero hU1
  have hlog :
      (PowerSeries.log ℝ).subst (powSeriesOneAdd U a - 1) =
        PowerSeries.C a * (PowerSeries.log ℝ).subst U := by
    have hsubArg :
        PowerSeries.HasSubst (PowerSeries.C a * (PowerSeries.log ℝ).subst U) :=
      hasSubst_of_constantCoeff_zero (by simp [constantCoeff_subst_log hU])
    have hexp :
        powSeriesOneAdd U a - 1 =
          (PowerSeries.exp ℝ - 1).subst (PowerSeries.C a * (PowerSeries.log ℝ).subst U) := by
      rw [powSeriesOneAdd_eq_subst_exp_log hU, PowerSeries.subst_sub hsubArg,
        ← PowerSeries.coe_substAlgHom hsubArg, map_one]
    rw [hexp,
      ← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.exp_sub_one (A := ℝ)) hsubArg,
      PowerSeries.subst_log_exp_sub_one ℝ, PowerSeries.subst_X hsubArg]
  rw [powSeriesOneAdd_eq_subst_exp_log hU1, hlog, powSeriesOneAdd_eq_subst_exp_log hU,
    ← mul_assoc, ← map_mul, mul_comm b a]

/-- Finite binomial series expansion of `[X^n] (1 + U)^a`. -/
theorem coeff_powSeriesOneAdd {U : PowerSeries ℝ} (hU : PowerSeries.constantCoeff U = 0)
    (a : ℝ) (n : ℕ) :
    PowerSeries.coeff n (powSeriesOneAdd U a) =
      ∑ j ∈ Finset.range (n + 1), Ring.choose a j * PowerSeries.coeff n (U ^ j) := by
  have hsub := hasSubst_of_constantCoeff_zero hU
  rw [powSeriesOneAdd_def, PowerSeries.coeff_subst' hsub]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [PowerSeries.binomialSeries_coeff]
  · intro j hk
    simp only [Function.mem_support, ne_eq] at hk
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    by_contra hlt
    push Not at hlt
    apply hk
    rw [coeff_pow_eq_zero_of_constantCoeff_zero hU hlt, smul_zero]

end RealPowerSeries

/-! ### Probabilistic degenerate special polynomials -/

section ProbabilisticSpecialPolynomials

variable {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (P : Measure Ω)

/-- Formal real power $(E[e_\lambda^Y(X)])^a \in \mathbb{R}\llbracket X \rrbracket$. -/
noncomputable def degMgfPowSeries (lam a : ℝ) : PowerSeries ℝ :=
  powSeriesOneAdd (degMgfSeries Y P lam - 1) a

/-- Definitional unfolding of `degMgfPowSeries`. -/
theorem degMgfPowSeries_def (lam a : ℝ) :
    degMgfPowSeries Y P lam a = powSeriesOneAdd (degMgfSeries Y P lam - 1) a := rfl

/-- Probabilistic degenerate Stirling numbers of the second kind
$\genfrac{\{}{\}}{0pt}{}{n}{k}_{Y,\lambda}$ defined via
$\frac{1}{k!}(E[e_\lambda^Y(X)] - 1)^k =
\sum_{n=k}^{\infty} \genfrac{\{}{\}}{0pt}{}{n}{k}_{Y,\lambda} \frac{X^n}{n!}$. -/
noncomputable def probDegStirlingSecond (lam : ℝ) (n k : ℕ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n ((1 / (k.factorial : ℝ)) • (degMgfSeries Y P lam - 1) ^ k)

/-- Definitional unfolding of `probDegStirlingSecond`. -/
theorem probDegStirlingSecond_def (lam : ℝ) (n k : ℕ) :
    probDegStirlingSecond Y P lam n k =
      (n.factorial : ℝ) *
        PowerSeries.coeff n ((1 / (k.factorial : ℝ)) • (degMgfSeries Y P lam - 1) ^ k) := rfl

/-- Exponential generating series of `probDegStirlingSecond Y P lam · k`. -/
theorem probDegStirlingSecondSeries_eq (lam : ℝ) (k : ℕ) :
    (PowerSeries.mk fun n ↦ (1 / (n.factorial : ℝ)) * probDegStirlingSecond Y P lam n k) =
      (1 / (k.factorial : ℝ)) • (degMgfSeries Y P lam - 1) ^ k := by
  ext n
  rw [PowerSeries.coeff_mk, probDegStirlingSecond_def, ← mul_assoc,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

/-- Vanishing below the diagonal: $\genfrac{\{}{\}}{0pt}{}{n}{k}_{Y,\lambda} = 0$ for $n < k$. -/
theorem probDegStirlingSecond_eq_zero_of_lt [IsProbabilityMeasure P] (lam : ℝ) {n k : ℕ}
    (h : n < k) :
    probDegStirlingSecond Y P lam n k = 0 := by
  have h0 : PowerSeries.constantCoeff (degMgfSeries Y P lam - 1) = 0 := by simp
  rw [probDegStirlingSecond_def, PowerSeries.coeff_smul,
    coeff_pow_eq_zero_of_constantCoeff_zero h0 h]
  simp

/-- Deterministic specialization at $Y = 1$:
$\genfrac{\{}{\}}{0pt}{}{n}{k}_{1,\lambda} = \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda$. -/
@[simp]
theorem probDegStirlingSecond_dirac_one (lam : ℝ) (n k : ℕ) :
    probDegStirlingSecond (id : ℝ → ℝ) (Measure.dirac 1) lam n k =
      degStirlingSecond n k lam := by
  have h1 : (1 / (k.factorial : ℝ)) = algebraMap ℚ ℝ (1 / (k.factorial : ℚ)) := by simp
  rw [probDegStirlingSecond_def, degMgfSeries_dirac_one, h1,
    ← degStirlingSecondSeries_eq_inv_factorial_smul_pow, coeff_degStirlingSecondSeries]
  simp only [one_div, map_inv₀, map_natCast]
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_inv_cancel_left₀ hn0 _

/-- Probabilistic degenerate Bell polynomials $\phi_{n,\lambda}^Y(x)$ defined via
$\sum_{n=0}^{\infty} \phi_{n,\lambda}^Y(x) \frac{X^n}{n!} =
\exp(x (E[e_\lambda^Y(X)] - 1))$. -/
noncomputable def probDegBellPoly (lam : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (n.factorial : ℝ) *
    PowerSeries.coeff n ((PowerSeries.exp ℝ).subst (PowerSeries.C x * (degMgfSeries Y P lam - 1)))

/-- Expansion of $\phi_{n,\lambda}^Y(x)$ in terms of $\genfrac{\{}{\}}{0pt}{}{n}{k}_{Y,\lambda}$. -/
theorem probDegBellPoly_eq_sum [IsProbabilityMeasure P] (lam : ℝ) (n : ℕ) (x : ℝ) :
    probDegBellPoly Y P lam n x =
      ∑ k ∈ Finset.range (n + 1), probDegStirlingSecond Y P lam n k * x ^ k := by
  have h0 : PowerSeries.constantCoeff (PowerSeries.C x * (degMgfSeries Y P lam - 1)) = 0 := by
    simp
  have hsub := hasSubst_of_constantCoeff_zero h0
  rw [probDegBellPoly, PowerSeries.coeff_subst' hsub,
    finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1)), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_exp, mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
      probDegStirlingSecond_def, PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul]
    simp [div_eq_inv_mul, mul_comm, mul_left_comm]
  · intro k hk
    simp only [Function.mem_support, ne_eq] at hk
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    by_contra hlt
    push Not at hlt
    apply hk
    rw [coeff_pow_eq_zero_of_constantCoeff_zero h0 hlt, smul_zero]

/-- Shifted quotient series $Q_{Y,\lambda}(X)$ satisfying
$E[e_\lambda^Y(X)] - 1 = X \cdot Q_{Y,\lambda}(X)$ on a probability space. -/
noncomputable def degMgfQuotSeries (lam : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (degMgfSeries Y P lam)

/-- Constant term of `degMgfQuotSeries Y P lam` is $E[Y]$. -/
@[simp]
theorem constantCoeff_degMgfQuotSeries (lam : ℝ) :
    PowerSeries.constantCoeff (degMgfQuotSeries Y P lam) = ∫ ω, Y ω ∂P := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, degMgfQuotSeries, PowerSeries.coeff_mk]
  simp

/-- Factorization $X \cdot Q_{Y,\lambda}(X) = E[e_\lambda^Y(X)] - 1$. -/
theorem X_mul_degMgfQuotSeries [IsProbabilityMeasure P] (lam : ℝ) :
    PowerSeries.X * degMgfQuotSeries Y P lam = degMgfSeries Y P lam - 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [degMgfQuotSeries]

/-- Probabilistic degenerate Bernoulli polynomials of order $r$,
$\beta_{n,\lambda}^{(r,Y)}(x)$, defined via
$\left(\frac{X}{E[e_\lambda^Y(X)] - 1}\right)^r (E[e_\lambda^Y(X)])^x =
\sum_{n=0}^{\infty} \beta_{n,\lambda}^{(r,Y)}(x) \frac{X^n}{n!}$. -/
noncomputable def probDegBernoulliPolyOrder (lam : ℝ) (r n : ℕ) (x : ℝ) : ℝ :=
  (n.factorial : ℝ) *
    PowerSeries.coeff n
      ((Ring.inverse (degMgfQuotSeries Y P lam)) ^ r * degMgfPowSeries Y P lam x)

/-- Exponential generating series of $\beta_{n,\lambda}^{(r,Y)}(x)$. -/
noncomputable def probDegBernoulliOrderSeries (lam : ℝ) (r : ℕ) (x : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ (1 / (n.factorial : ℝ)) * probDegBernoulliPolyOrder Y P lam r n x

/-- Coefficient of $X^n$ in `probDegBernoulliOrderSeries Y P lam r x`. -/
@[simp, grind =]
theorem coeff_probDegBernoulliOrderSeries (lam : ℝ) (r : ℕ) (x : ℝ) (n : ℕ) :
    PowerSeries.coeff n (probDegBernoulliOrderSeries Y P lam r x) =
      (1 / (n.factorial : ℝ)) * probDegBernoulliPolyOrder Y P lam r n x :=
  PowerSeries.coeff_mk _ _

/-- Generating function identity
$(E[e_\lambda^Y(X)] - 1)^r \sum_{n=0}^{\infty} \beta_{n,\lambda}^{(r,Y)}(x) \frac{X^n}{n!} =
X^r (E[e_\lambda^Y(X)])^x$ when $r = 0$ or $E[Y] \ne 0$. -/
theorem degMgfSubOne_pow_mul_probDegBernoulliOrderSeries [IsProbabilityMeasure P] (lam : ℝ)
    (r : ℕ) (x : ℝ) (hr : r = 0 ∨ ∫ ω, Y ω ∂P ≠ 0) :
    (degMgfSeries Y P lam - 1) ^ r * probDegBernoulliOrderSeries Y P lam r x =
      PowerSeries.X ^ r * degMgfPowSeries Y P lam x := by
  have hser :
      probDegBernoulliOrderSeries Y P lam r x =
        (Ring.inverse (degMgfQuotSeries Y P lam)) ^ r * degMgfPowSeries Y P lam x := by
    ext n
    rw [coeff_probDegBernoulliOrderSeries, probDegBernoulliPolyOrder,
      ← mul_assoc, one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]
  rw [hser]
  rcases hr with rfl | hmean
  · simp
  · have hu : IsUnit (degMgfQuotSeries Y P lam) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_degMgfQuotSeries]
      exact isUnit_iff_ne_zero.mpr hmean
    rw [← X_mul_degMgfQuotSeries, mul_pow, mul_assoc, ← mul_assoc ((degMgfQuotSeries Y P lam) ^ r),
      ← mul_pow, Ring.mul_inverse_cancel _ hu, one_pow, one_mul]

/-- Probabilistic degenerate Euler polynomials $\mathcal{E}_{n,\lambda}^Y(x)$ defined via
$\frac{2}{E[e_\lambda^Y(X)] + 1} (E[e_\lambda^Y(X)])^x =
\sum_{n=0}^{\infty} \mathcal{E}_{n,\lambda}^Y(x) \frac{X^n}{n!}$. -/
noncomputable def probDegEulerPoly (lam : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (n.factorial : ℝ) *
    PowerSeries.coeff n
      ((2 : ℝ) • Ring.inverse (degMgfSeries Y P lam + 1) * degMgfPowSeries Y P lam x)

/-- Probabilistic degenerate Euler numbers
$\mathcal{E}_{n,\lambda}^Y = \mathcal{E}_{n,\lambda}^Y(0)$. -/
noncomputable def probDegEulerNum (lam : ℝ) (n : ℕ) : ℝ :=
  probDegEulerPoly Y P lam n 0

/-- Definitional unfolding of `probDegEulerNum`. -/
theorem probDegEulerNum_def (lam : ℝ) (n : ℕ) :
    probDegEulerNum Y P lam n = probDegEulerPoly Y P lam n 0 := rfl

/-- Exponential generating series of $\mathcal{E}_{n,\lambda}^Y(x)$. -/
noncomputable def probDegEulerSeries (lam : ℝ) (x : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ (1 / (n.factorial : ℝ)) * probDegEulerPoly Y P lam n x

/-- Coefficient of $X^n$ in `probDegEulerSeries Y P lam x`. -/
@[simp, grind =]
theorem coeff_probDegEulerSeries (lam : ℝ) (x : ℝ) (n : ℕ) :
    PowerSeries.coeff n (probDegEulerSeries Y P lam x) =
      (1 / (n.factorial : ℝ)) * probDegEulerPoly Y P lam n x :=
  PowerSeries.coeff_mk _ _

/-- Generating function identity
$(E[e_\lambda^Y(X)] + 1) \sum_{n=0}^{\infty} \mathcal{E}_{n,\lambda}^Y(x) \frac{X^n}{n!} =
2 (E[e_\lambda^Y(X)])^x$. -/
theorem degMgfAddOne_mul_probDegEulerSeries [IsProbabilityMeasure P] (lam : ℝ) (x : ℝ) :
    (degMgfSeries Y P lam + 1) * probDegEulerSeries Y P lam x =
      (2 : ℝ) • degMgfPowSeries Y P lam x := by
  have hser :
      probDegEulerSeries Y P lam x =
        (2 : ℝ) • Ring.inverse (degMgfSeries Y P lam + 1) * degMgfPowSeries Y P lam x := by
    ext n
    rw [coeff_probDegEulerSeries, probDegEulerPoly, ← mul_assoc,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]
  have hu : IsUnit (degMgfSeries Y P lam + 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, constantCoeff_degMgfSeries, map_one]
    norm_num
  rw [hser, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
  calc
    (degMgfSeries Y P lam + 1) *
        (PowerSeries.C 2 * Ring.inverse (degMgfSeries Y P lam + 1) *
          degMgfPowSeries Y P lam x)
      = PowerSeries.C 2 *
          (((degMgfSeries Y P lam + 1) * Ring.inverse (degMgfSeries Y P lam + 1)) *
            degMgfPowSeries Y P lam x) := by ring
    _ = PowerSeries.C 2 * degMgfPowSeries Y P lam x := by
          rw [Ring.mul_inverse_cancel _ hu, one_mul]

/-- Probabilistic degenerate Bernstein polynomials $B_{k,n}^Y(x \mid \lambda)$ defined for
$n \ge k \ge 0$ (and $0$ for $n < k$) via the generating function
$\frac{1}{k!} (x)_{k,\lambda} X^k (E[e_\lambda^Y(X)])^{1-x} =
\sum_{n=k}^{\infty} B_{k,n}^Y(x \mid \lambda) \frac{X^n}{n!}$. -/
noncomputable def probDegBernsteinPoly (lam : ℝ) (k n : ℕ) (x : ℝ) : ℝ :=
  if k ≤ n then
    (n.factorial : ℝ) *
      PowerSeries.coeff n
        ((1 / (k.factorial : ℝ)) •
          (degFallingFactorial x lam k • (PowerSeries.X ^ k * degMgfPowSeries Y P lam (1 - x))))
  else 0

/-- Definitional unfolding of `probDegBernsteinPoly`. -/
theorem probDegBernsteinPoly_def (lam : ℝ) (k n : ℕ) (x : ℝ) :
    probDegBernsteinPoly Y P lam k n x =
      if k ≤ n then
        (n.factorial : ℝ) *
          PowerSeries.coeff n
            ((1 / (k.factorial : ℝ)) •
              (degFallingFactorial x lam k •
                (PowerSeries.X ^ k * degMgfPowSeries Y P lam (1 - x))))
      else 0 := rfl

/-- Vanishing of `probDegBernsteinPoly` when `¬ k ≤ n`. -/
@[simp]
theorem probDegBernsteinPoly_eq_zero_of_not_le (lam : ℝ) {k n : ℕ} (hkn : ¬ k ≤ n) (x : ℝ) :
    probDegBernsteinPoly Y P lam k n x = 0 := by
  simp [probDegBernsteinPoly_def, hkn]

/-- Generating function of probabilistic degenerate Bernstein polynomials:
$\sum_{n=k}^{\infty} B_{k,n}^Y(x \mid \lambda) \frac{X^n}{n!} =
\frac{1}{k!} (x)_{k,\lambda} X^k (E[e_\lambda^Y(X)])^{1-x}$. -/
theorem probDegBernsteinSeries_eq (lam : ℝ) (k : ℕ) (x : ℝ) :
    (PowerSeries.mk fun n ↦
      (1 / (n.factorial : ℝ)) * probDegBernsteinPoly Y P lam k n x) =
      (1 / (k.factorial : ℝ)) •
        (degFallingFactorial x lam k • (PowerSeries.X ^ k * degMgfPowSeries Y P lam (1 - x))) := by
  ext n
  rw [PowerSeries.coeff_mk, probDegBernsteinPoly_def]
  split_ifs with hkn
  · rw [← mul_assoc, one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]
  · push Not at hkn
    simp [PowerSeries.coeff_X_pow_mul', Nat.not_le.mpr hkn]

/-- Deterministic specialization at $Y = 1$:
$B_{k,n}^1(x \mid \lambda) = B_{k,n}(x \mid \lambda)$ for $n \ge k \ge 0$. -/
@[simp]
theorem probDegBernsteinPoly_dirac_one (lam : ℝ) {k n : ℕ} (hkn : k ≤ n) (x : ℝ) :
    probDegBernsteinPoly (id : ℝ → ℝ) (Measure.dirac 1) lam k n x =
      degBernsteinPoly k n x lam := by
  have hpow :
      degMgfPowSeries (id : ℝ → ℝ) (Measure.dirac 1) lam (1 - x) = degExpSeries (1 - x) lam := by
    rw [degMgfPowSeries, degMgfSeries_dirac_one, powSeriesOneAdd_eq_subst_exp_log (by simp)]
    have hlog :
        (PowerSeries.log ℝ).subst (degExpSeries 1 lam - 1) = degLogSeries lam := by
      have hsub2 := hasSubst_degLogSeries lam
      have hexp1 : (PowerSeries.exp ℝ).subst (degLogSeries lam) = degExpSeries 1 lam := by
        simpa using
          subst_rescale_exp_degLogSeries (1 : ℝ) lam fun a hlam ↦ ⟨lam⁻¹ * a, by field_simp⟩
      have hone : (1 : PowerSeries ℝ).subst (degLogSeries lam) = 1 := by
        rw [← PowerSeries.coe_substAlgHom hsub2, map_one]
      rw [← hexp1, ← hone, ← PowerSeries.subst_sub hsub2,
        ← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.exp_sub_one (A := ℝ)) hsub2,
        PowerSeries.subst_log_exp_sub_one ℝ, PowerSeries.subst_X hsub2]
    have hsub_xc : PowerSeries.HasSubst ((1 - x) • (PowerSeries.X : PowerSeries ℝ)) :=
      hasSubst_of_constantCoeff_zero (by simp)
    have hsub2 := hasSubst_degLogSeries lam
    have hc : (PowerSeries.C (1 - x)).subst (degLogSeries lam) = PowerSeries.C (1 - x) := by
      simpa [PowerSeries.coe_substAlgHom] using
        AlgHom.commutes (PowerSeries.substAlgHom hsub2) (1 - x)
    have hsmul : (1 - x : ℝ) • degLogSeries lam = PowerSeries.C (1 - x) * degLogSeries lam := by
      simp [PowerSeries.smul_eq_C_mul]
    have hresc :
        PowerSeries.rescale (1 - x) (PowerSeries.exp ℝ) =
          (PowerSeries.exp ℝ).subst ((1 - x) • (PowerSeries.X : PowerSeries ℝ)) :=
      PowerSeries.rescale_eq_subst (1 - x) (PowerSeries.exp ℝ)
    have hsmulX :
        (1 - x : ℝ) • (PowerSeries.X : PowerSeries ℝ) = PowerSeries.C (1 - x) * PowerSeries.X := by
      simp [PowerSeries.smul_eq_C_mul]
    have harg :
        ((1 - x) • (PowerSeries.X : PowerSeries ℝ)).subst (degLogSeries lam) =
          (1 - x : ℝ) • degLogSeries lam := by
      rw [hsmulX, PowerSeries.subst_mul hsub2, hc, PowerSeries.subst_X hsub2, ← hsmul]
    rw [hlog, ← hsmul, ← harg, ← PowerSeries.subst_comp_subst_apply hsub_xc hsub2, ← hresc]
    exact subst_rescale_exp_degLogSeries (1 - x) lam fun a hlam ↦ ⟨lam⁻¹ * a, by field_simp⟩
  have h1 : (1 / (k.factorial : ℝ)) = algebraMap ℚ ℝ (1 / (k.factorial : ℚ)) := by simp
  have hser :=
    congrArg (PowerSeries.coeff n)
      (probDegBernsteinSeries_eq (id : ℝ → ℝ) (Measure.dirac 1) lam k x)
  rw [hpow, h1, ← degBernsteinSeries_eq] at hser
  simp only [PowerSeries.coeff_mk, hkn, ↓reduceIte, one_div, map_inv₀, map_natCast] at hser
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_left_cancel₀ (inv_ne_zero hn0) hser

end ProbabilisticSpecialPolynomials

end Papers.arxiv_2410_04464
