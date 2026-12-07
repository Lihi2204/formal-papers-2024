# A Partial Converse to the Riemann--Lebesgue Lemma for Bessel--Fourier Series of Order Zero

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical inaccuracies identified in the compiled LaTeX source of Ryan L. Acosta Babb, *A partial converse to the Riemann--Lebesgue lemma for Bessel--Fourier series of order zero* (`arXiv:2410.17681v1`), together with the corresponding Lean 4 counterexamples and repaired or unconditional theorems in `namespace Papers.arxiv_2410_17681`.

### 1. Small-`r` Divergence of the `1 / t` Laplace Tail in Lemma 2.1, Eq. (2.2) (`bg.tex`, lines 11–14)

- **Compiled statement**: In Lemma 2.1, writing `J_0(r) = \sqrt{2/\pi}\cos(r - \pi/4)/\sqrt{r} + R(r)` for `r > 0` (correcting the minor printed variable typo `x` for `r` in Eq. (2.1)), Eq. (2.2) asserts that
  $$|R(r)| \lesssim \int_0^2 e^{-rt}\sqrt{t}\,dt + \int_2^\infty \frac{e^{-rt}}{t}\,dt \qquad (r > 0).$$
- **Note**: As `r → 0+`, `J_0(r) → 1` while `\sqrt{2/\pi}\cos(r - \pi/4)/\sqrt{r} ~ (\pi r)^{-1/2}`, so `|R(r)|` blows up at rate `r^{-1/2}`. By contrast, `\int_2^\infty (e^{-rt}/t)\,dt` grows only logarithmically (`O(\log(1/r))`) as `r → 0+`, so no constant `C` can make the inequality hold uniformly for all `r > 0`.
- **Lean counterexample**: `Papers.arxiv_2410_17681.not_exists_abs_besselJRemainder0_le_integral_div` in [`BesselRemainder.lean`](Papers/arxiv_2410_17681/BesselRemainder.lean).
- **Formalization**: Replacing `1 / t` on `[2, ∞)` by `1 / \sqrt{t}` matches the `r^{-1/2}` asymptotic near `r = 0` while preserving `O(r^{-3/2})` decay as `r → ∞`, yielding the globally valid bound
  $$|R(r)| \le C\left(\int_0^2 e^{-rt}\sqrt{t}\,dt + \int_2^\infty \frac{e^{-rt}}{\sqrt{t}}\,dt\right) \qquad (r > 0),$$
  proved in `Papers.arxiv_2410_17681.exists_abs_besselJRemainder0_le_integral` ([`BesselRemainder.lean`](Papers/arxiv_2410_17681/BesselRemainder.lean)).

### 2. Missing Complex Conjugation in the 2D Bessel--Fourier Coefficient Formula, Eq. (1.2) (`intro.tex`, lines 47–50)

- **Compiled statement**: For `f : \mathbb{D} \to \mathbb{C}` expanded in the basis `J_{|n|}(j_{|n|,m} r) e^{2\pi i n \theta}`, Eq. (1.2) and the accompanying coefficient display define the Bessel--Fourier coefficients using the unconjugated factor `e^{2\pi i n \theta}` inside the integral:
  $$f_{n,m} := \frac{2}{J_{|n|+1}(j_{|n|,m})^2}\int_0^1\int_0^1 f(r,\theta) J_{|n|}(j_{|n|,m}r) e^{2\pi i n\theta}\,r\,dr\,d\theta.$$
- **Note**: For `n \neq 0`, integrating the basis mode `f(r,\theta) = J_{|n|}(j_{|n|,m}r) e^{2\pi i n\theta}` against `e^{2\pi i n\theta}` produces `\int_0^1 e^{4\pi i n\theta}\,d\theta = 0` instead of `1`. Orthogonal projection onto `J_{|n|}(j_{|n|,m}r) e^{2\pi i n\theta}` requires the conjugated kernel `e^{-2\pi i n\theta}`.
- **Lean counterexample**: `Papers.arxiv_2410_17681.besselFourierCoeff2DUnconjugated_mode_one_eq_zero` in [`DiscExpansions.lean`](Papers/arxiv_2410_17681/DiscExpansions.lean) proves that the literal unconjugated formula evaluates to `0` on the `(1, 1)` mode `unitDiskBesselMode 1 1`, whereas the conjugated definition `besselFourierCoeff2D` evaluates to `1` (`besselFourierCoeff2D_mode_one_eq_one`).

### 3. Outer Index `j_m^\alpha` vs. Inner Index `j_k^\alpha` in `S_m^\alpha(x)` (`wdthm.tex`, line 19)

- **Compiled statement**: Line 19 defines `S_m^\alpha(x) = \sum_{k=1}^m j_m^\alpha J_0(j_k x)` and immediately equates its Cesàro mean `(M + 1)^{-1} \sum_{m=1}^M S_m^\alpha(x)` on lines 22–23 to `K_M^\alpha(x) = \sum_{m=1}^M (1 - m/(M + 1)) j_m^\alpha J_0(j_m x)`.
- **Note**: Summation by parts of `(M + 1)^{-1} \sum_{m=1}^M \sum_{k=1}^m c_k J_0(j_k x)` produces `\sum_{k=1}^M (1 - k/(M + 1)) c_k J_0(j_k x)` only when the summand weight is `c_k = j_k^\alpha` rather than `j_m^\alpha`.
- **Lean counterexample**: `Papers.arxiv_2410_17681.not_besselFejerKernel_eq_avg_besselDirichletSumTypo` in [`ModifiedFejerDefs.lean`](Papers/arxiv_2410_17681/ModifiedFejerDefs.lean) refutes the Cesàro-mean identity for the literal `j_m^\alpha` definition at `\alpha = 1/2`, `M = 2`, `x = 0`, while `besselFejerKernel_eq_avg_besselDirichletSum` proves the identity for `besselDirichletSum α m x = ∑_{k=1}^m j_k^α J_0(j_k x)`.

### 4. Uniform Pointwise Lower Bound `x^{\alpha+1} K_M^{\alpha,e}(x) \ge -C` (`wdthm.tex`, line 115; `KMbounds.tex`, lines 203–229)

- **Compiled statement**: In the parity refinement of Theorem 1.4 / Theorem 3.4 (`wdthm.tex`, line 115) and at the end of Section 5 (`KMbounds.tex`, lines 203–229), the source asserts that the even-frequency modified Bessel--Fejér kernel
  $$K_M^{\alpha,e}(x) := \sum_{m=1}^M \left(1 - \frac{m}{M+1}\right) j_m^\alpha J_0(j_{2m} x)$$
  satisfies `x^{\alpha+1} K_M^{\alpha,e}(x) \ge -C` uniformly in `M \in \mathbb{N}` and `x \in [0, 1]` for `0 \le \alpha < 1/2`.
- **Note**: Evaluating at `x_M = 1 - 1/(4M)` near `x = 1`, the argument `j_{2m} x_M \approx 2m\pi - \pi/4 - m\pi/(2M)` shifts the asymptotic phase of `J_0(j_{2m} x_M)` by `-m\pi/(2M)`. On the block `M/4 \le m \le M/2`, `-\sin(m\pi/(2M)) \le -\sin(\pi/8) < 0` with no cancellation, so `x_M^{\alpha+1} K_M^{\alpha,e}(x_M)` diverges to `-\infty` at rate `-M^{\alpha + 1/2}` as `M \to \infty`.
- **Lean counterexample**: `Papers.arxiv_2410_17681.not_exists_le_rpow_mul_besselFejerKernelEven` in [`KernelCounterexamples.lean`](Papers/arxiv_2410_17681/KernelCounterexamples.lean).
- **Formalization**: The proof of Theorem 1.4 / Theorem 3.4 requires only the uniform `L^1([0, 1])` bound `\int_0^1 |x^{\alpha+1} K_M^{\alpha,e}(x)|\,dx \le C`, which holds unconditionally via Abel summation by parts (`exists_integral_abs_sqrt_mul_besselFejerKernelEven_le` and `exists_integral_abs_rpow_mul_besselFejerKernelEven_le` in [`KernelL1Bounds.lean`](Papers/arxiv_2410_17681/KernelL1Bounds.lean)), yielding `exists_integrableOn_rpow_mul_besselFourierCoeff_odd_zero` in [`DecayTheorems.lean`](Papers/arxiv_2410_17681/DecayTheorems.lean).

### 5. Kernel Nonnegativity `K_M^\alpha(x) \ge 0` (Conjecture 1, `sdthm.tex`, lines 34–36)

- **Compiled statement**: Conjecture 1 states that `K_M^\alpha(x) \ge 0` for all `0 \le \alpha \le 1/2`, `M \in \mathbb{N}`, and `x \in [0, 1]`.
- **Note**: Since `J_0(j_m) = 0`, `K_M^\alpha(1) = 0` for every `M \ge 1`. Differentiating with respect to `x` at `x = 1` via `J_0'(y) = -J_1(y)` gives
  $$(K_M^\alpha)'(1) = -\sum_{m=1}^M \left(1 - \frac{m}{M+1}\right) j_m^{\alpha+1} J_1(j_m).$$
  At `\alpha = 1/2` and `M = 2`, `(2/3) j_1^{3/2} |J_1(j_1)| < (1/3) j_2^{3/2} |J_1(j_2)|` with `J_1(j_1) > 0` and `J_1(j_2) < 0`, so `(K_2^{1/2})'(1) > 0` and therefore `K_2^{1/2}(x) < 0` for `x < 1` sufficiently close to `1`.
- **Lean counterexample**: `Papers.arxiv_2410_17681.not_besselFejerNonneg` in [`KernelCounterexamples.lean`](Papers/arxiv_2410_17681/KernelCounterexamples.lean).
- **Formalized unconditional resolution**: While Conjecture 1 (`BesselFejerNonneg`) is false, the uniform `L^1([0, 1])` bounds `\int_0^1 |\sqrt{x} K_M^\alpha(x)|\,dx \le C` (`0 \le \alpha < 1/2`) and `\int_0^1 |x K_M^{1/2}(x)|\,dx \le C` hold unconditionally (`exists_integral_abs_sqrt_mul_besselFejerKernel_le` and `exists_integral_abs_mul_besselFejerKernel_one_half_le` in [`KernelL1Bounds.lean`](Papers/arxiv_2410_17681/KernelL1Bounds.lean)), establishing both Theorem 4.1 (`exists_integrableOn_sqrt_mul_besselFourierCoeff_full`) and Conjecture 2 (`besselDecayEndpointConjecture`) unconditionally in [`DecayTheorems.lean`](Papers/arxiv_2410_17681/DecayTheorems.lean).

## Source & Attribution

- **Title**: *A partial converse to the Riemann--Lebesgue lemma for Bessel--Fourier series of order zero*
- **Author(s)**: Ryan L. Acosta Babb
- **Copyright**: Copyright © 2024 Ryan L. Acosta Babb (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.17681 (`arXiv:2410.17681v1`); arXiv `math.CA` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of every compiled definition, example, lemma, proposition, theorem, and conjecture in Ryan L. Acosta Babb's preprint `arXiv:2410.17681v1`, exported through [`Papers/arxiv_2410_17681.lean`](Papers/arxiv_2410_17681/) inside `namespace Papers.arxiv_2410_17681`.

All proofs are verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms. Where the source preprint contains mathematical inaccuracies in intermediate statements or conjectures, this formalization both proves explicit counterexamples and establishes repaired or unconditional versions of the main results; see `## Formalization Notes` for full details. (Numerical Mathematica plots in Figures 1–2 are non-theorem illustrations and are superseded by rigorous analytic proofs and counterexamples.)

## Module Map

- [`Papers/arxiv_2410_17681/FourierConverse.lean`](Papers/arxiv_2410_17681/FourierConverse.lean): Classical Fejér kernel identity (`fejerKernel_unitInterval_eq`, Eq. (1.1)) and Grafakos's classical converse to the Riemann--Lebesgue lemma on `[0, 1]` (`exists_integrableOn_unitInterval_le_fourierCoeff`, Theorem 1.1).
- [`Papers/arxiv_2410_17681/BesselCoefficients.lean`](Papers/arxiv_2410_17681/BesselCoefficients.lean): Order-zero Bessel--Fourier coefficients (`besselFourierCoeff`), `deriv_besselJ_zero_eq` (Eq. (2.6)), `integral_mul_besselJ_zero_eq` (Eq. (2.7)), and Lommel orthogonality/normalization.
- [`Papers/arxiv_2410_17681/BesselRemainder.lean`](Papers/arxiv_2410_17681/BesselRemainder.lean): Hankel asymptotic decomposition `besselJ_zero_eq_cos_add_remainder` (Lemma 2.1, Eq. (2.1)), `O(r^{-3/2})` tail bound `exists_abs_besselJRemainder0_le_rpow` (Eq. (2.3)), counterexample `not_exists_abs_besselJRemainder0_le_integral_div` to the `1 / t` Laplace tail (Eq. (2.2)), and repaired global bound `exists_abs_besselJRemainder0_le_integral`.
- [`Papers/arxiv_2410_17681/BesselZeros.lean`](Papers/arxiv_2410_17681/BesselZeros.lean): Hethcote lower bound `pi_mul_sub_pi_div_four_lt_besselJZero`, `natCast_lt_besselJZero` (Lemma 2.2, Eq. (2.4)), McMahon zero asymptotics, and `J_1(j_m)` two-sided bounds, sign alternation, and strict modulus decrease (Eq. (2.5)).
- [`Papers/arxiv_2410_17681/BesselRiemannLebesgue.lean`](Papers/arxiv_2410_17681/BesselRiemannLebesgue.lean): Bessel--Riemann--Lebesgue lemma `tendsto_besselFourierCoeff_div_rpow_zero` (Theorem 1.2) for `0 ≤ s ≤ 1 / 2` and endpoints `s = 0`, `s = 1 / 2`.
- [`Papers/arxiv_2410_17681/PowerLawExample.lean`](Papers/arxiv_2410_17681/PowerLawExample.lean): Power-law family `f^{(α)}(x) = x^{-α}` (Example 1.3), integrability threshold `α < 2`, and `O(j_m^{1 - ε})` coefficient decay.
- [`Papers/arxiv_2410_17681/ConvexSequences.lean`](Papers/arxiv_2410_17681/ConvexSequences.lean): Convex null majorant construction `exists_convex_antitone_tendsto_zero` (Lemma 3.1), second-difference telescoping `hasSum_nat_add_one_mul_secondDiff` and `tsum_ite_cesaro_secondDiff` (Lemma 3.2), and power-exponential maximization `rpow_mul_exp_neg_le` (Lemma 5.1).
- [`Papers/arxiv_2410_17681/ModifiedFejerDefs.lean`](Papers/arxiv_2410_17681/ModifiedFejerDefs.lean): Modified Bessel--Dirichlet sums (`besselDirichletSum`), modified Bessel--Fejér kernels (`besselFejerKernel`, `besselFejerKernelEven`, `besselFejerKernelOdd`), exact Bessel--Fourier coefficient formulas, `j_m^α` index-typo counterexample `not_besselFejerKernel_eq_avg_besselDirichletSumTypo`, and Conjecture 1 (`BesselFejerNonneg`).
- [`Papers/arxiv_2410_17681/KernelDirichletBounds.lean`](Papers/arxiv_2410_17681/KernelDirichletBounds.lean) & [`Papers/arxiv_2410_17681/KernelPointwiseBounds.lean`](Papers/arxiv_2410_17681/KernelPointwiseBounds.lean): Asymptotic identity `rpow_mul_besselDirichletSum_eq` (Eq. (5.1)), oscillatory cosine-power integral bound `exists_le_cosRpowInt` (Eq. (5.4)), uniform pointwise lower bound `exists_le_rpow_mul_besselFejerKernel` (Lemma 3.3), and `L^1` consequence.
- [`Papers/arxiv_2410_17681/KernelL1Bounds.lean`](Papers/arxiv_2410_17681/KernelL1Bounds.lean): Unconditional uniform `L^1([0, 1])` bounds on `√x K_M^α(x)`, `√x K_M^{α,e}(x)`, `√x K_M^{α,o}(x)`, `x^{α+1} K_M^{α,e}(x)` for `0 ≤ α < 1 / 2`, and `x K_M^{1/2}(x)` at the critical endpoint `α = 1 / 2`.
- [`Papers/arxiv_2410_17681/KernelCounterexamples.lean`](Papers/arxiv_2410_17681/KernelCounterexamples.lean): Disproof `not_besselFejerNonneg` of Conjecture 1 at `α = 1 / 2`, `M = 2` and disproof `not_exists_le_rpow_mul_besselFejerKernelEven` of the uniform lower bound on `x^{α+1} K_M^{α,e}(x)`.
- [`Papers/arxiv_2410_17681/DiscExpansions.lean`](Papers/arxiv_2410_17681/DiscExpansions.lean) & [`Papers/arxiv_2410_17681/DiscDivergence.lean`](Papers/arxiv_2410_17681/DiscDivergence.lean): Two-dimensional Bessel--Fourier expansions on the Euclidean unit disk (`besselFourierCoeff2D`, `besselFourierPartialSum2D`, Eq. (1.2)), conjugation sign counterexample `besselFourierCoeff2DUnconjugated_mode_one_eq_zero`, Conjectures 2 and 3 (`BesselDecayEndpointConjecture`; `BesselDecayParityConjecture`), conditional `L^1(𝔻)` divergence `exists_integrableOn_ball_besselFourierPartialSum2D_diverges` (Proposition 6.1), and alternating Cesàro bounds (`sum_cesaro_besselJ_one_div_sqrt_mem_Icc`).
- [`Papers/arxiv_2410_17681/DecayTheorems.lean`](Papers/arxiv_2410_17681/DecayTheorems.lean): Weak decay theorem `exists_integrableOn_rpow_mul_besselFourierCoeff_full` (Theorem 1.4 / Theorem 3.4), conditional and unconditional strong decay theorems `exists_integrableOn_sqrt_mul_besselFourierCoeff_of_besselFejerNonneg` and `exists_integrableOn_sqrt_mul_besselFourierCoeff_full` (Theorem 4.1), and unconditional resolution `besselDecayEndpointConjecture` of Conjecture 2 at `α = 1 / 2`.
