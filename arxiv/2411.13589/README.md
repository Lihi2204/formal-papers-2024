# Bicomplex Mittag-Leffler Distribution (`arXiv:2411.13589`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical domain clarifications required to formalize the compiled results of Dharmendra Kumar Singh and Chinmay Sharma, *Bicomplex Mittag-Leffler Distribution* (`Sintu_1980_23123_12.tex`, `arXiv:2411.13589v1`, compiled lines 1–484) in Lean 4 under standard Lean axioms. All counterexamples below are proved as compiling Lean theorems in `Papers/arxiv_2411_13589/Errata.lean`.

### 1. Null-Cone Singularity at $1 + a \in \mathbb{NC}$ and Degeneracy at $a = -1$

- **Source location**: `Sintu_1980_23123_12.tex`, Section 1 (Eq. 1.7, lines 173–181) and Section 2 (lines 197–224, 268–457).
- **Note**: The source states the parameter condition $|\mathrm{Im}_j(\alpha)| < \mathrm{Re}(\alpha)$ without excluding $1 + a$ from the null cone $\mathbb{NC} = \{z_1 + i_2 z_2 \mid z_1^2 + z_2^2 = 0\}$ of zero divisors in $\mathbb{T}$. Whenever $1 + a \in \mathbb{NC}$, the multiplicative inverse $(a + 1)^{-1}$ appearing in Eqs. (2.2)–(2.5) and Section 2.7 does not exist in $\mathbb{T}$, and at $a = -1$ the density $F(x) = (1 + a)\mathrm{e}^{-x}\mathbb{E}_\alpha(-a x^\alpha)$ vanishes identically.
- **Formalization repair & compiling counterexamples**: We require `IsValidMLParams a α`, which implies `IsUnit (1 + a)` (`IsValidMLParams.isUnit_one_add` in `Defs.lean`). In `Errata.lean`:
  - `erratum_nullCone_one_add_not_isUnit` exhibits $\alpha = 1$, $a = j$, where $|\mathrm{Im}_j(\alpha)| = 0 < 1 = \mathrm{Re}(\alpha)$ holds, yet $a + 1 = j + 1 \in \mathbb{NC}$ and `¬ IsUnit (j + 1)`.
  - `erratum_neg_one_density_integral_zero` exhibits $\alpha = 1$, $a = -1$, where $|\mathrm{Im}_j(\alpha)| < \mathrm{Re}(\alpha)$ holds, yet $\int_0^\infty F(x)\,dx = 0 \ne 1$.

### 2. Convergence Radius for Half-Line Integrability and Geometric Summation

- **Source location**: `Sintu_1980_23123_12.tex`, Section 2.1 (lines 197–222), Section 2.2 (line 255, where $\lvert a / (1 - t)^\alpha \rvert < 1$ is stated without specifying which bicomplex modulus is meant), and Sections 2.3–2.7 (lines 268–457).
- **Note**: Even when $|\mathrm{Im}_j(\alpha)| < \mathrm{Re}(\alpha)$ and $1 + a \notin \mathbb{NC}$, the geometric series $\sum_{k=0}^\infty (-a)^k$ and the half-line improper integrals $\int_0^\infty x^r F(x)\,dx$ diverge if $\mathrm{Re}(1 + a_k) \le 0$ in either idempotent component $k \in \{0, 1\}$. Furthermore, when $\mathrm{Im}(\alpha_k) \ne 0$, the asymptotic growth $\lvert \Gamma(\alpha_k k + 1)^{-1} \rvert \sim C k^{-1/2} \mathrm{laplaceRadius}(\alpha_k)^k$ with
  $$\mathrm{laplaceRadius}(\alpha_k) = \left(\frac{\mathrm{Re}(\alpha_k)}{\lvert \alpha_k \rvert}\right)^{\mathrm{Re}(\alpha_k)} \exp\bigl(\mathrm{Im}(\alpha_k)\arg \alpha_k\bigr) > 1$$
  requires the sharper Stirling bound $\lvert a_k \rvert\,\mathrm{laplaceRadius}(\alpha_k) < \mathrm{Re}(1 - t_k)^{\mathrm{Re}(\alpha_k)}$ (reducing to $\lvert a_k \rvert < 1$ at $t = 0$ when $\alpha \in \mathbb{D}_2$ is hyperbolic, since $\mathrm{Im}(\alpha_k) = 0$ implies $\mathrm{laplaceRadius}(\alpha_k) = 1$).
- **Formalization repair & compiling counterexamples**: We formalize Section 2 under `IsValidMLParams a α` and `IsValidMGFParams a α t`, and prove the exact specializations `integral_bcMLDensityReal_of_mem_multiperplex` and `bcMGFReal_of_mem_multiperplex` for hyperbolic $\alpha \in \mathbb{D}_2$. In `Errata.lean`:
  - `erratum_divergent_outside_convergence_radius` exhibits $\alpha = 1$, $a = -2$, where $|\mathrm{Im}_j(\alpha)| < \mathrm{Re}(\alpha)$ and $1 + a = -1 \notin \mathbb{NC}$ hold, yet $F(x) = -\mathrm{e}^x$ fails to be Bochner integrable on $(0, \infty)$.
  - `erratum_complex_alpha_stirling_radius_gt_one` exhibits $\alpha = 1 + 4 i_1$, $a = -\frac{3}{4}$, where $|\mathrm{Im}_j(\alpha)| < \mathrm{Re}(\alpha)$ and $\|a\| = \frac{3}{4} < 1$, yet $\mathrm{laplaceRadius}(\alpha_0) > \frac{8}{5}$ so $\|a_0\|\,\mathrm{laplaceRadius}(\alpha_0) > \frac{6}{5} > 1$.

### 3. Integration Domain $(0, \infty)$ vs. $\int_{-\infty}^\infty$ Notation in Eqs. (1.8)–(1.10)

- **Source location**: `Sintu_1980_23123_12.tex`, Section 1 (Eqs. 1.8–1.10, lines 188, 193) vs. Section 2 (lines 200, 231, 273, 313, 353, 395).
- **Clarification**: Eqs. (1.8)–(1.10) write $\int_{-\infty}^\infty e^{\xi t} F(\xi)\,d\xi$ and $\int_{-\infty}^\infty \xi^r F(\xi)\,d\xi$, whereas every derivation in Section 2 integrates with respect to a positive real variable over $(0, \infty)$ (splitting the bicomplex output along the orthogonal idempotents $e_1, e_2$, as formalized via `Multicomplex.integral_eq_sum_canonIdem` on `Set.Ioi (0 : ℝ)`).

## Source & Attribution

- **Title**: *Bicomplex Mittag-Leffler Distribution*
- **Author(s)**: Dharmendra Kumar Singh, Chinmay Sharma
- **Copyright**: Copyright © 2024 Dharmendra Kumar Singh, Chinmay Sharma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.13589 (`arXiv:2411.13589v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a complete Lean 4 formalization of the compiled mathematical content of Dharmendra Kumar Singh and Chinmay Sharma, *Bicomplex Mittag-Leffler Distribution* (`Sintu_1980_23123_12.tex`, compiled lines 1–484 through `\end{document}`), proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All definitions and theorems are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers—specifically the real bicomplex Banach algebra `Multicomplex ℝ 2` (`PaperLib.Algebra.Multicomplex.{Defs,Idempotent,Perplex,Normed}`), its hyperbolic (multiperplex) subalgebra `Multicomplex.multiperplex ℝ 2`, and the complex one-parameter Mittag-Leffler function `Complex.mittagLefflerOne` (`PaperLib.Analysis.SpecialFunctions.MittagLeffler`).

To make the half-line improper Bochner integrals on $(0, \infty)$ and bicomplex inverses unconditionally valid, Section 2 results are formalized under the explicit Stirling Laplace convergence conditions `IsValidMLParams a α` (for the density normalization and raw moments) and `IsValidMGFParams a α t` (for the moment-generating function), together with specializations to hyperbolic orders $\alpha \in \mathbb{D}_2$ where $\|a\| < 1$. See `## Formalization Notes` for details and compiling counterexamples outside this domain.

## Module Structure

| Module | Description |
|:--- |:--- |
| `Papers/arxiv_2411_13589.lean` | Root export module re-exporting all submodules below. |
| `Papers/arxiv_2411_13589/ComplexLaplace.lean` | Stirling exponential-growth constant `laplaceRadius`, half-line Bochner integrability, Fubini–Tonelli term-by-term integration, closed-form rational Laplace transform, and complex raw moments $r = 0, 1, 2, 3, 4$ for $t^r \mathrm{e}^{-st} E_\alpha(-a t^\alpha)$. |
| `Papers/arxiv_2411_13589/Defs.lean` | Bicomplex algebra `Bicomplex := Multicomplex ℝ 2`, units $i_1, i_2, j$, complex/real decompositions, null cone $\mathbb{NC}$, idempotents $e_1, e_2$ (Eqs. 1.1–1.2), bicomplex $\exp$, $\Gamma$, powers, $\mathbb{E}_\alpha$ (Eqs. 1.3–1.6), and density, MGF, raw moments, mean, and variance (Eqs. 1.7–1.10). |
| `Papers/arxiv_2411_13589/Distribution.lean` | Section 2 results: density normalization $\int_0^\infty F(x)\,dx = 1$, moment-generating function $M_\xi(t)$ (Eq. 2.1), raw moments $\mu_1', \mu_2', \mu_3', \mu_4'$ (Eqs. 2.2–2.5), mean, variance, and hyperbolic specializations. |
| `Papers/arxiv_2411_13589/Errata.lean` | Joint non-vacuity witnesses on four-component bicomplex and hyperbolic parameters, plus compiling counterexamples for unguarded parameter regimes. |

## Source-to-Lean Correspondence

- **Section 1 (Bicomplex Algebra, Null Cone, Idempotents, Eqs. 1.1–1.2)**: `Bicomplex`, `i₁`, `i₂`, `j`, `z1Part`, `z2Part`, `rePart`, `imI1`, `imI2`, `imJ`, `nullCone`, `mem_nullCone_iff_projℂ_eq_zero`, `mem_nullCone_iff_isZeroDivisor`, `e₁`, `e₂`, `e₁_mul_e₂`, `e₁_add_e₂`, `e₁_sq`, `e₂_sq`, `idem_repr`, `abs_imJ_lt_rePart_iff`.
- **Section 1 (Bicomplex Mittag-Leffler Function & Distribution Definitions, Eqs. 1.3–1.10)**: `bcGamma`, `bcExp`, `bcCpow`, `bcRpow`, `bcMittagLefflerOne`, `bcMittagLefflerOne_eq_idem`, `hasSum_bcMittagLefflerOne`, `bcMLDensity`, `bcMLDensityReal`, `bcMGF`, `bcMGFReal`, `bcRawMoment`, `bcMean`, `bcVariance`.
- **Section 2.1 (Probability Density Normalization)**: `integrableOn_bcMLDensityReal`, `hasSum_integral_bcMLDensityReal`, `integral_bcMLDensityReal`, `integral_bcMLDensityReal_of_mem_multiperplex`.
- **Section 2.2 (Moment Generating Function, Eq. 2.1)**: `IsValidMGFParams`, `bcMGF_eq`, `bcMGFReal_eq`, `bcMGFReal_of_mem_multiperplex`.
- **Sections 2.3–2.6 (First Four Raw Moments, Eqs. 2.2–2.5)**: `bcRawMoment_one_eq`, `bcRawMoment_two_eq`, `bcRawMoment_three_eq`, `bcRawMoment_four_eq`.
- **Section 2.7 (Mean and Variance)**: `bcMean_eq`, `bcVariance_eq`, `bcMean_eq_of_mem_multiperplex`, `bcVariance_eq_of_mem_multiperplex`.
