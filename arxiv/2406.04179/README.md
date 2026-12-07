# On the Zeros of Partition Functions with Multi-Spin Interactions (`arXiv:2406.04179`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander Barvinok's paper *"On the zeros of partition functions with
multi-spin interactions"* (`arXiv:2406.04179`, staged manuscript dated June 27, 2024; published in
*Annales de l'Institut Henri Poincaré D*, DOI `10.4171/aihpd/228`).

## Formalization Notes

Source checked: `main.tex` (Alexander Barvinok, *"On the zeros of
partition functions with multi-spin interactions"*, `arXiv:2406.04179`, staged manuscript dated
June 27, 2024; compiled lines 1–812 up to `\enddocument`).

### Note

None. Every compiled theorem, lemma, and quantitative inequality in `main.tex`
(Theorem `(1.1)` with `(1.1.1)`–`(1.1.2)`, Theorem `(1.2)` with `(1.2.1)`–`(1.2.2)`, Lemma `(2.1)`,
Lemma `(2.2)` (1)–(3), Lemma `(5.2)`, Lemma `(5.4)`, the Section `4` optimality bounds, the
Section `5` approximation guarantees, and the Section `1` applications) holds as stated and is
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without
modifying any theorem statement.

## Source & Attribution

- **Title**: *On the zeros of partition functions with multi-spin interactions*
- **Author(s)**: Alexander Barvinok
- **Copyright**: Copyright © 2026 Alexander Barvinok (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.04179 (`arXiv:2406.04179v3`, manuscript dated June 27, 2024); DOI: https://doi.org/10.4171/aihpd/228; *Annales de l'Institut Henri Poincaré D*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every compiled mathematical definition, lemma, theorem, quantitative inequality, optimality
construction, application, and approximation bound in `main.tex`
(lines 1–812 up to `\enddocument`) is formalized inside `namespace Papers.arxiv_2406_04179` and
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external
megatheorem axioms and zero open-conjecture hypotheses.

### Main Formalized Results

1. **Discrete Multi-Spin Partition Function Zero-Free Disc — Theorem `(1.1)` (`DiscreteZeroFree.lean`)**:
   - Let $X = X_1 \times \dots \times X_n$ be a finite product of probability spaces (`Measure.pi μ`)
     and $\phi_1, \dots, \phi_m : X \to \mathbb{C}$ measurable functions that are $1$-Lipschitz in
     the Hamming metric (`IsHammingOneLipschitz`, bridged to `LipschitzWith 1` on `Hamming X`),
     where each $\phi_i$ depends on at most $r \geq 2$ coordinates and each coordinate affects at
     most $c \geq 1$ functions $\phi_i$. For $f = \sum_{i=1}^m \phi_i$ and
     $\lvert z \rvert \leq (3 c \sqrt{r - 1})^{-1}$, the partition function satisfies
     $\mathbf{E}\, e^{z f} \neq 0$ (`integral_exp_sum_ne_zero_of_isHammingOneLipschitz`,
     `integral_exp_sum_ne_zero_fin`), proved via the inductive conditional-expectation rotation
     statement `(2.3.2)` (`condExpFinset_exp_sum_ne_zero_and_angle_le`) and Lemma `(2.1)` / Lemma
     `(2.2)`.
   - Under $\lvert \phi_i(x) \rvert \leq L$ (`(1.1.1)`), the two-sided modulus bounds `(1.1.2)`
     $$e^{-\lvert z \rvert m L} \left(\cos \frac{\pi}{4 \sqrt{r - 1}}\right)^n \leq
       \left\lvert \mathbf{E}\, e^{z f} \right\rvert \leq e^{\lvert z \rvert m L}$$
     hold (`norm_integral_exp_sum_bounds_of_isHammingOneLipschitz`,
     `norm_integral_exp_sum_bounds_fin`).

2. **Gaussian Multi-Spin Partition Function Zero-Free Disc — Theorem `(1.2)` (`GaussianZeroFree.lean`, `GaussianApplications.lean`)**:
   - For $\ell^1$ $1$-Lipschitz functions $\phi_1, \dots, \phi_m : \mathbb{R}^n \to \mathbb{C}$
     (`IsOneLipschitzL1`, bridged to `PiLp 1`, and `IsEuclideanOneLipschitzL1` on
     `EuclideanSpace ℝ (Fin n)`) under the standard Gaussian measure (`stdGaussianPi` and
     `ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))`), with arity $r \geq 2$,
     coordinate multiplicity $c \geq 1$, and $\lvert z \rvert < (6 c \sqrt{r - 1})^{-1}$ (as well as
     on the closed disc $\lvert z \rvert \leq (6 c \sqrt{r - 1})^{-1}$), the partition function
     satisfies $\mathbf{E}\, e^{z f} \neq 0$ (`integral_exp_sum_ne_zero_stdGaussian`,
     `integral_exp_sum_ne_zero_stdGaussianPi`) together with the quantitative bounds `(1.2.2)` under
     $\lvert \phi_i(x) \rvert \leq L$ (`norm_integral_exp_sum_bounds_stdGaussian`,
     `norm_integral_exp_sum_bounds_stdGaussianPi`).
   - Section `(3.1)`'s Rademacher block-cloning construction `(3.1.1)`, multivariate Rademacher
     Central Limit Theorem, trigonometric scaling limit `(cos (\pi / (4 \sqrt{r N - 1})))^{n N} \to e^{-\pi^2 n / 32 r}`,
     and radial truncation locally uniform convergence `(3.1.2)` are proved in
     `TrigGaussianBounds.lean`, `GaussianZeroFree.lean`, and `GaussianApplications.lean`. Note that
     applying `(1.1.2)` directly to $r_N = r N$ yields the scaling-limit bound on
     $\lvert z \rvert \leq (6 c \sqrt{r})^{-1}$ (`norm_integral_exp_sum_bounds_stdGaussianPi_of_scaling_limit`),
     while the continuous Gaussian Stein/log-Lipschitz marginal induction in
     `GaussianLogLipschitz.lean` and `GaussianZeroFree.lean` establishes Theorem `(1.2)` and
     `(1.2.2)` across the full $\lvert z \rvert \leq (6 c \sqrt{r - 1})^{-1}$ disc.

3. **Optimality in $r$ and $c$ — Section `4` (`HalfLineZero.lean`, `RademacherCLT.lean`, `Optimality.lean`)**:
   - Proves the existence of complex slopes $(u, v)$ for which the piecewise-linear Gaussian
     integral `(4.1.1)` vanishes (via an intermediate-value sign change on the half-line Gaussian
     Laplace transform, avoiding any external complex-analytic axiom for Picard's theorem),
     transfers the zero to bounded radial truncations `(4.1.4)` via Hurwitz's theorem
     (`TauCeti.Analysis.Complex.Conformal.Hurwitz`), and transfers it to uniform `{-1, 1}^r` spin
     products via the Rademacher Central Limit Theorem `(4.1.6)`.
   - Establishes optimality in $r$ (`exists_hamming_oneLipschitz_partition_zero`,
     `exists_hamming_oneLipschitz_partition_zero_sub_one`) and joint optimality in $(r, c)$ via
     potential cloning `(4.2.1)` (`exists_multiSpin_partition_zero_optimal_rc`,
     `exists_multiSpin_partition_zero_optimal_rc_sub_one`).

4. **Polynomial-Interpolation Approximation Algorithms — Sections `1` & `5` (`ApproxRelErr.lean`, `PolyLogTaylor.lean`, `Approximation.lean`)**:
   - Formalizes Lemma `(5.2)` (`norm_polyLog_sub_taylorPolySum_le`), the $O(k^2)$ Leibniz
     derivative recurrence (`logBranchDerivRec`, `logBranchDerivRec_eq_iteratedDeriv`,
     `logBranchDerivRec_cost_eq`), Lemma `(5.4)` (`norm_exp_sub_taylorSum_le`), and the end-to-end
     relative-error approximation theorems (`discrete_partition_approx`,
     `gaussianPi_partition_approx`, `stdGaussian_partition_approx`) on the $(1 - \delta)$-shrunk
     zero-free discs `(5.1.1)`, including $q^{r k}$ finite-alphabet marginalization and
     $\leq k r$-dimensional Gaussian moment reduction.

5. **Applications in Statistical Physics, Combinatorics & Numerical Integration — Sections `(1.3)`–`(1.6)` (`DiscreteApplications.lean`, `GaussianApplications.lean`)**:
   - Graph (`SimpleGraph`) and hypergraph (`MultiHypergraph`, `Hypergraph`) multi-spin partition
     functions (`(1.3)`).
   - Pairwise repulsive Gaussian particle systems on `Fin N → EuclideanSpace ℝ (Fin d)` with
     $\Omega(1 / (N \sqrt{d}))$ zero-free radius (`(1.4)`).
   - Edge-coloring models / tensor network contractions `(1.5.1)`, exact and exponentially tilted
     hypergraph perfect matchings, and $r$-regular / fractional-perfect-matching Bernoulli edge
     distributions (`(1.5)`).
   - Deterministic integration over the unit cube `[0, 1]^n` and Gaussian integration of the
     non-log-concave, non-log-convex double-well potential $\phi_i(x) = \bigl\lvert \lvert x_i \rvert - 1 \bigr\rvert$
     certified via `TauCeti.LogConcave` (`(1.6)`).

## Module Layout

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2406_04179.lean` | Top-level export module |
| `Papers/arxiv_2406_04179/AngleInequalities.lean` | Lemma `(2.1)`, `2π / 3` sharpness, Lemma `(2.2)(3)`, acute-angle bound |
| `Papers/arxiv_2406_04179/TrigGaussianBounds.lean` | Lemma `(2.2)(1)–(2)`, Gaussian contraction inequality, scaling limit |
| `Papers/arxiv_2406_04179/ApproxRelErr.lean` | `ApproxRelErr` algebra and Lemma `(5.4)` |
| `Papers/arxiv_2406_04179/RadialTrunc.lean` | Radial ball projection `radialProjBall` |
| `Papers/arxiv_2406_04179/PolyLogTaylor.lean` | Lemma `(5.2)`, logarithmic degree threshold, `O(k^2)` Leibniz recurrence |
| `Papers/arxiv_2406_04179/CoordLipschitz.lean` | `DependsOnCoords`, `IsHammingOneLipschitz`, `IsOneLipschitzL1`, oscillation bounds |
| `Papers/arxiv_2406_04179/CondMarginal.lean` | Coordinate marginalization `condExpFinset` and Fubini peeling |
| `Papers/arxiv_2406_04179/DiscreteZeroFree.lean` | Section `(2.3)` induction and Theorem `(1.1)` |
| `Papers/arxiv_2406_04179/DiscreteApplications.lean` | Sections `(1.3)`, `(1.5)`, and discrete `(1.6)` |
| `Papers/arxiv_2406_04179/GaussianIntegrability.lean` | `stdGaussianPi`, Lebesgue density, `EuclideanSpace` bridges, moment bounds |
| `Papers/arxiv_2406_04179/GaussianLogLipschitz.lean` | 1D Stein variance bound, log-Lipschitz bound, local exponential-step lift |
| `Papers/arxiv_2406_04179/GaussianZeroFree.lean` | Continuous Gaussian induction, Theorem `(1.2)`, radial truncation convergence |
| `Papers/arxiv_2406_04179/GaussianApplications.lean` | Section `(3.1)` scaling limit, Section `(1.4)` particles, continuous `(1.6)` |
| `Papers/arxiv_2406_04179/HalfLineZero.lean` | Equations `(4.1.1)`–`(4.1.4)` half-line Gaussian zero and truncation |
| `Papers/arxiv_2406_04179/RademacherCLT.lean` | Equation `(4.1.6)` Rademacher Central Limit Theorem and Hurwitz zero |
| `Papers/arxiv_2406_04179/Optimality.lean` | Sections `(4.1)` and `(4.2)` optimality in `r` and `(r, c)` |
| `Papers/arxiv_2406_04179/Approximation.lean` | Sections `1` and `5` quasi-polynomial interpolation algorithms |
