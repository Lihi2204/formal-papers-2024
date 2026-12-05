module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Berggren, "Bounds and
   Approximations for the Distribution of a Sum of Lognormal Random Variables", arXiv:2405.09283
   (v1), https://arxiv.org/abs/2405.09283. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09283.TangentialMean
public import Papers.arxiv_2405_09283.TangentialMeanAsymptotics
public import Papers.arxiv_2405_09283.ShiftedLogNormal
public import Papers.arxiv_2405_09283.ShiftedLogNormalProduct
public import Papers.arxiv_2405_09283.CdfBound
public import Papers.arxiv_2405_09283.MellinConvolution
public import Papers.arxiv_2405_09283.RescaledDensityLimit
public import Papers.arxiv_2405_09283.RecursiveApproximation
public import Papers.arxiv_2405_09283.LargeSampleApproximation

/-!
# Bounds and Approximations for the Distribution of a Sum of Lognormal Random Variables

Lean 4 formalization of Fredrik Berggren, *Bounds and Approximations for the Distribution of a Sum
of Lognormal Random Variables*, `arXiv:2405.09283v1` (May 2024), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module overview

* `Papers.«arxiv-2405.09283».TangentialMean`: weighted and unweighted arithmetic, geometric, and
  tangential means, the $\mathrm{GM} \le \mathrm{TM} \le \mathrm{AM}$ inequality chain and exact
  equality characterizations, Sándor's monotonicity in the shift $\delta$, and entrywise spread
  bounds (Section II.A, Section II.C).
* `Papers.«arxiv-2405.09283».TangentialMeanAsymptotics`: algebraic factoring, second-order Taylor
  expansion, large-$\delta$ asymptotics, $\lim_{\delta \to \infty} \mathrm{TM}(\mathbf{y}, \delta) =
  \mathrm{AM}(\mathbf{y})$, and the $\mathcal{O}(\delta^{-2})$ remainder characterization and
  counterexample (Section II.A, Appendix).
* `Papers.«arxiv-2405.09283».ShiftedLogNormal`: univariate shifted lognormal law $Y_i = \delta +
  e^{X_i}$, Lebesgue density, `ProbabilityTheory.gaussianQ` CDF representation, mean, variance, dB
  scaling $\lambda = \ln(10) / 10$, and the line-145 $Q$-function normalization counterexample
  (Section II.B).
* `Papers.«arxiv-2405.09283».ShiftedLogNormalProduct`: shifted lognormal product $Z_N =
  \prod_{i=1}^N Y_i$, support bound $Z_N > \delta^N$, and closed-form CDF of the unshifted
  lognormal product $W_N = \prod_{i=1}^N e^{X_i}$ for independent and correlated Gaussian families
  (Section II.B, Section II.C).
* `Papers.«arxiv-2405.09283».CdfBound`: lognormal sum $S_N = \sum_{i=1}^N e^{X_i}$, SIR outage
  probability, main CDF upper bound $F_{S_N}(\gamma) \le F_{Z_N}((\gamma/N + \delta)^N, \delta)$
  without independence assumptions, monotonicity in $\delta$ and comparison with the geometric-mean
  bound, unconditional convergence as $\delta \to \infty$, rescaled density change of variables,
  and left-tail $\gamma \to 0^+$ asymptotics with rescaled parameters $(\hat{\mu}, \hat{\sigma}^2)$
  (Section II.A, Section II.B, Section II.C).
* `Papers.«arxiv-2405.09283».MellinConvolution`: recursive multiplicative (Mellin) convolution PDF
  of $Z_N$, measure-density bridge, Mellin transform $\phi_Y(s)$ on the full complex plane
  $(-\infty, \infty)$, endpoint decay bounds and counterexamples for Eqs. (31)–(33), vertical
  integrability, and pointwise Mellin inversion (Section II.D).
* `Papers.«arxiv-2405.09283».RescaledDensityLimit`: concrete additive-convolution density
  $f_{S_N}(x)$, CDF integral and derivative representations for $S_N$ and $Z_N$, and the
  unconditional compact-uniform and pointwise convergence of
  $(x/N + \delta)^{N-1} f_{Z_N}((x/N + \delta)^N, \delta)$ to $f_{S_N}(x)$ as $\delta \to \infty$
  (Section II.A, Section II.C, Eqs. (16)–(18)).
* `Papers.«arxiv-2405.09283».RecursiveApproximation`: exact $N = 2$ and $S_{n+1}$ convolution
  identities, truncated Gaussian normalization $C_2(\gamma)$ and mean $\mu_2(\gamma) < \ln \gamma$,
  closed-form $N = 2$ and recursive $N \ge 3$ approximations, derivatives and unique inflection
  point $x_0 < \ln \gamma$ of $g(x)$, concavity and conditional Jensen bound, monotonicity of
  $\epsilon = \ln \gamma - x_0$, and strict dominance over Farley's CCDF lower bound
  (Section III.A, Section III.B, Section IV.C).
* `Papers.«arxiv-2405.09283».LargeSampleApproximation`: geometric-mean shifted lognormal variable
  $\tilde{Z}_N = Z_N^{1/N}$, Lindeberg–Lévy CLT for $\ln \tilde{Z}_N$, CLT-scale consistency and
  fixed-$\gamma, N \to \infty$ behavior, fixed-$N, \delta \to \infty$ asymptotics and
  non-lower-bound / non-convergence witnesses, Gauss–Hermite quadrature exactness up to degree
  $2M - 1$, and Farley's CCDF lower bound (Section III.C, Section IV.B, Section IV.C).

## Formalization notes

See `README.md#formalization-notes` for details and counterexample witnesses:
1. Section II.B, line 145: extraneous $\sigma^{-1}$ factor in the inline definition of $Q(x)$.
2. Section II.C, line 210 (Eq. (26), `\label{eq:gmas2}`): left-hand side written
   $F_{Z_N}(\gamma, \delta)$ in place of $F_{Z_N}((\gamma/N + \delta)^N, \delta)$.
3. Section II.D, lines 229–239 (Eqs. (31)–(33)): omitted $(2\sigma^2)^{-1}$ factor in the
   quadratic-logarithmic exponent of $f_Y(y, \delta)$.
4. Appendix, line 494 (Eq. (67)): $\mathcal{O}(\delta^{-2})$ written in place of
   $\mathcal{O}(\delta^{-1})$ after multiplying by $\delta$.
-/

public section

open ProbabilityTheory Real TauCeti.Probability
open scoped NNReal

namespace Papers.arxiv_2405_09283

/-- Farley's complementary CDF lower bound stated directly on `sumLogNormalMeasure` for independent
Gaussian parameters `(m i, v i)` with `v i ≠ 0` and `0 < γ`. -/
theorem farley_ccdf_lower_bound_sumLogNormalMeasure {n : ℕ} {m : Fin n → ℝ} {v : Fin n → ℝ≥0}
    (hv : ∀ i, v i ≠ 0) {γ : ℝ} (hγ : 0 < γ) :
    1 - ∏ i : Fin n, (1 - gaussianQ ((Real.log γ - m i) / √(v i : ℝ))) ≤
      1 - cdf (sumLogNormalMeasure n m v) γ := by
  rw [sumLogNormalMeasure_def]
  exact farley_ccdf_lower_bound_measure hv hγ

/-- In the i.i.d. setting (`0 < σ`, `0 < γ`, `2 ≤ n`), the recursive CDF approximation
`recursiveApproxCdf n μ σ γ` and the true complementary CDF `1 - cdf (sumLogNormalMeasure ...) γ`
both lie strictly/weakly above Farley's lower bound `1 - (1 - Q((ln γ - μ)/σ))^n`. -/
theorem farley_ccdf_bounds_summary {n : ℕ} (hn : 2 ≤ n) {μ σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    1 - (1 - gaussianQ ((Real.log γ - μ) / σ)) ^ n ≤
        1 - cdf (sumLogNormalMeasure n (fun _ ↦ μ)
          (fun _ ↦ NNReal.mk (σ ^ 2) (sq_nonneg σ))) γ ∧
      1 - (1 - gaussianQ ((Real.log γ - μ) / σ)) ^ n <
        1 - recursiveApproxCdf n μ σ γ := by
  have hv : ∀ _ : Fin n, NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 := fun _ h0 ↦
    hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h0))
  refine ⟨?_, one_sub_farley_lt_one_sub_recursiveApproxCdf (μ := μ) hn hσ hγ⟩
  simpa only [NNReal.coe_mk, Real.sqrt_sq hσ.le, Finset.prod_const, Finset.card_fin] using
    farley_ccdf_lower_bound_sumLogNormalMeasure (m := fun _ ↦ μ) hv hγ

end Papers.arxiv_2405_09283
