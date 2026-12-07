# Formalization of `arXiv:2408.03821v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source `main-file2.tex` (`arXiv:2408.03821v1`), *The Biot stress -- right stretch relation for the compressible Neo-Hooke-Ciarlet-Geymonat model and Rivlin's cube problem* by Ionel-Dumitrel Ghiba, Franz Gmeineder, Sebastian Holthausen, Robert J. Martin, and Patrizio Neff.

Each entry below cites the exact compiled location, states the exact repair formalized under standard Lean axioms, and points to a compiling witness or theorem inside `namespace Papers.arxiv_2408_03821`.

---

### 1. Stress-free reference configuration condition ($\frac{3}{2}$ vs. $1$)

- **Location**: `main-file2.tex` Section 1 (footnote on Eq. (1.1), line 1077) and Section 5 (text following Eq. (5.4), line 1697).
- **Compiled text**: States $\frac{3}{2}\mu + h'(1) = 0$ (respectively $\frac{3}{2} + \frac{1}{\mu} h'(1) = 0$) as the condition for a stress-free reference configuration $T_{\mathrm{Biot}}^{\mathrm{NH}}(\mathbf{1}) = 0$.
- **Note**: For $W_{\mathrm{NH}}(F) = \frac{\mu}{2}\|F\|^2 + h(\det F)$ (and normalized $W_{\mathrm{NH}}^M(F) = \frac{1}{2}\|F\|^2 + \frac{1}{\mu} h(\det F)$), evaluation at $U = \mathbf{1}$ gives $T_{\mathrm{Biot}}^{\mathrm{NH}}(\mathbf{1}) = \left(1 + \frac{1}{\mu} h'(1)\right)\mathbf{1}$ (where $\|F\|^2 = 3$ gives factor $\frac{3}{2}$ in the energy $W_{\mathrm{NH}}(\mathbf{1}) = \frac{3}{2}\mu + h(1)$, not in its derivative). Hence $T_{\mathrm{Biot}}^{\mathrm{NH}}(\mathbf{1}) = 0 \iff 1 + \frac{1}{\mu} h'(1) = 0$, i.e. $h'(1) = -\mu$ (matching the Ciarlet–Geymonat energy $h_{\mathrm{CG}}'(1) = -\mu$, Eq. (1.3)).
- **Formalized repair & counterexample**: `Papers.arxiv_2408_03821.neoHookeBiotStress_one_eq_zero_iff` and `Papers.arxiv_2408_03821.counterexample_stressFree_three_halves` in [`GeneralNeoHooke.lean`](Papers/arxiv_2408_03821/GeneralNeoHooke.lean).

### 2. Sign index $\epsilon_{ij}$ in Chen's stability criterion (Eq. (3.13) and Table 1)

- **Location**: `main-file2.tex` Section 3.3 (Eq. (3.14) following Eq. (3.13), lines 1446–1449) and Section 6.1 (Table 1, lines 1900–1901).
- **Compiled text**: Defines
  $$\epsilon_{ij} = \begin{cases} 1 & \text{if } \{i,j\}=\{1,2\} \text{ or } \{2,3\} \text{ or } \{3,1\},\\ -1 & \text{otherwise.}\end{cases}$$
- **Note**: Every distinct pair $i \neq j$ in $\{1,2,3\}$ satisfies $\{i,j\} \in \{\{1,2\},\{2,3\},\{3,1\}\}$, so the definition sets $\epsilon_{ij} = 1$ identically for all $i \neq j$, omitting the $\epsilon_{ij} = -1$ (sum) conditions $\frac{T_i + T_j}{\lambda_i + \lambda_j} \ge 0$ required by Chen (1987) for $SO(3)$ shear perturbations.
- **Formalized repair & counterexample**: `Papers.arxiv_2408_03821.chen_energeticStability_iff` uses both signs (`(T_i - T_j)/(v_i - v_j) ≥ 0` and `(T_i + T_j)/(v_i + v_j) ≥ 0`), and `Papers.arxiv_2408_03821.counterexample_chen_paperEpsilon` in [`ChenStability.lean`](Papers/arxiv_2408_03821/ChenStability.lean) gives an explicit point $v = (\frac{1}{2}, \frac{2}{3}, \frac{3}{4})$ at $M = 1$ where $D\widehat{T}(v) \in \mathrm{Sym}^{++}(3)$ and all literal $\epsilon_{ij}$-quotients are strictly positive, yet the second variation along $e_1 \otimes e_2 - e_2 \otimes e_1$ is strictly negative.

### 3. Sign reversal in the proof of Proposition 4.2

- **Location**: `main-file2.tex` Section 4 (proof of Proposition 4.2, line 1616).
- **Compiled text**: Asserts $(2 - 3M)\lambda_1^6 + 6\lambda_1^2 + 4 + 3M < 0$ for $\lambda_1 < \lambda^*$ and $> 0$ for $\lambda_1 > \lambda^*$.
- **Note**: Since $M > \frac{2}{3}$, the coefficient $2 - 3M$ is negative; at $\lambda_1 = 1$, the polynomial evaluates to $12 > 0$, while $1 < \lambda^*$. Hence the polynomial is strictly positive for $0 < \lambda_1 < \lambda^*$ and strictly negative for $\lambda_1 > \lambda^*$ (as correctly reflected in the sign table at lines 1620–1629 immediately following).
- **Formalization**: `Papers.arxiv_2408_03821.critPoly_sq_pos_iff` and `Papers.arxiv_2408_03821.critPoly_sq_neg_iff` in [`CiarletGeymonat.lean`](Papers/arxiv_2408_03821/CiarletGeymonat.lean).

### 4. Intermediate algebraic formula in Section 6.1 (Eq. (6.4) and following limits in Eq. (6.5))

- **Location**: `main-file2.tex` Section 6.1 (lines 1784 and 1788).
- **Compiled text**: Writes condition (5.9) for $h_{\mathrm{CG}}^M$ as $\frac{(3M-2)(5x^2+7)}{216 x \sqrt[3]{x}} + \frac{1}{3\sqrt[3]{x^2}} > 0$ and the limits of $\frac{(3M-2)\sqrt[3]{x^2}(x^2-7)}{72 x} + \sqrt[3]{x}$.
- **Note**: Substituting $(h_{\mathrm{CG}}^M)'(x) = \left(\frac{M}{2} - \frac{1}{3}\right)\left(x - \frac{1}{x}\right) - \frac{1}{x} = \frac{(3M-2)x^2 - (3M+4)}{6x}$ into $\sqrt[3]{x} + (h_{\mathrm{CG}}^M)'(x)\sqrt[3]{x^2}$ yields $\frac{(3M-2)\sqrt[3]{x^2} x^2 - (3M+4)\sqrt[3]{x^2}}{6x} + \sqrt[3]{x}$ with derivative $\frac{5(3M-2)x^2 + (3M+4)}{18 x \sqrt[3]{x}} + \frac{1}{3\sqrt[3]{x^2}} > 0$. For $M = 1, x = 1$, the exact radial stress vanishes whereas the compiled formula evaluates to $\frac{11}{12}$. Both positivity of the derivative and the $-\infty / +\infty$ boundary limits hold for all $M > \frac{2}{3}$.
- **Formalized repair & counterexample**: `Papers.arxiv_2408_03821.radialBiotFun_hCGNormalized`, `Papers.arxiv_2408_03821.hasDerivAt_radialBiotFun_hCGNormalized`, and `Papers.arxiv_2408_03821.radialBiotFun_hCGNormalized_discrepancy_at_one` in [`RivlinRadial.lean`](Papers/arxiv_2408_03821/RivlinRadial.lean).

### 5. Sign and bound typos in Section 6.2 minor reduction

- **Location**: `main-file2.tex` Section 6.2 (lines 2137 and 2139).
- **Compiled text**: Line 2137 writes a leading minus sign before $\frac{6\left(-\sqrt{(9M^2+6M-8)\lambda_1^2+9} + (3M-2)\lambda_1^4 - 3\right)}{(3M-2)\lambda_1^2} > 0$, line 2139 writes $4 - 3M - 6\lambda_1^2 + (3M-2)\lambda_1^6 > 0$, and the next sentence writes $\lambda_1^4 \ge \frac{3}{3M-2}$ in proving that the polynomial condition implies $\lambda_1^4 > \frac{3}{3M-2}$.
- **Note**: Along $\lambda_2(\lambda_1)$, $(2-3M)\lambda_1^4\lambda_2^2 + 3M + 6\lambda_1^2 + 4 = \frac{6\left((3M-2)\lambda_1^4 - 3 - \sqrt{(9M^2+6M-8)\lambda_1^2+9}\right)}{(3M-2)\lambda_1^2}$ with positive sign; the constant term in the sixth-degree polynomial is $-4 - 3M$ (not $+4 - 3M$); and the contradiction bound is $\lambda_1^4 \le \frac{3}{3M-2}$ (if $\lambda_1^4 \le \frac{3}{3M-2}$, then $(3M-2)\lambda_1^6 \le 3\lambda_1^2$, so $-4 - 3M - 6\lambda_1^2 + (3M-2)\lambda_1^6 \le -4 - 3M - 3\lambda_1^2 < 0$).
- **Formalization**: `Papers.arxiv_2408_03821.nonRadialCurve_m2_factor_eq`, `Papers.arxiv_2408_03821.nonRadialCurve_m2_factor_pos_iff`, and `Papers.arxiv_2408_03821.lt_pow_four_of_neg_critPoly` in [`NonRadialStability.lean`](Papers/arxiv_2408_03821/NonRadialStability.lean).

### 6. Section 6.2 summary: Eq. (3.15) along the curve, tensor monotonicity, and radial bound direction

- **Location**: `main-file2.tex` Section 6.2 (lines 2176 and 2180).
- **Compiled text**: Line 2176 states that the first two inequalities of Eq. (3.15) are both equivalent to positivity of $m_2^{\mathrm{Biot}}(\lambda_1,\lambda_1,\lambda_2)$ (implying $\lambda_1 \ge \lambda^*$). Line 2180 states that energetic stability of the non-radial solutions is equivalent to monotonicity of the tensor map $U \mapsto T_{\mathrm{Biot}}(U)$ at those points, and states that radial solutions are stable if and only if $1 \ge \lambda_1 \ge \lambda^*$.
- **Note**:
  1. Along the non-radial equilibrium curve, $T_1 = T_3 = \ell(\lambda_1)$ identically, so $\frac{T_1 - T_3}{\lambda_1 - \lambda_2} = 0$ for all $\lambda_1 \neq \lambda^*$, regardless of the sign of $m_2^{\mathrm{Biot}}$ (moreover, the general numerator of $\frac{T_1 - T_3}{\lambda_1 - \lambda_2}$ has $6\lambda_1\lambda_2$ instead of the $6\lambda_1^2$ appearing in $m_2^{\mathrm{Biot}}$). Thus only the first inequality ($J_{11} - J_{12} \ge 0$) forces $\lambda_1 \ge \lambda^*$.
  2. Tensor-level local strong Hilbert monotonicity (`IsLocallyStronglyMonotoneAt (cgBiotStress M)`) fails at every non-radial solution $U$ ($\lambda_1 \neq \lambda_2$), because isotropy keeps $T_{\mathrm{Biot}}(R^T U R) = \alpha \mathbf{1}$ constant on the non-trivial $SO(3)$ orbit of $U$. What holds on the upper (green) branch $\lambda_1 > \lambda^\flat$ (and semidefinitely at $\lambda_1 = \lambda^\flat$) is strong vector monotonicity of $\widehat{T}$ (`IsLocallyStronglyVecMonotoneAt (cgPrincipalBiot M)`).
  3. Since $\lambda^* > 1$, the radial energetic stability interval (correctly derived in Section 6.1, line 1951) is $1 \le \lambda_1 \le \lambda^*$, not $1 \ge \lambda_1 \ge \lambda^*$.
- **Formalized repairs**: `Papers.arxiv_2408_03821.cgPrincipalBiot_nonRadialCurve_snr_eqs`, `Papers.arxiv_2408_03821.energeticStability_nonRadialCurve_iff`, `Papers.arxiv_2408_03821.not_isLocallyStronglyMonotoneAt_cgBiotStress_of_nonRadial` in [`NonRadialEnergetic.lean`](Papers/arxiv_2408_03821/NonRadialEnergetic.lean), `Papers.arxiv_2408_03821.isLocallyStronglyVecMonotoneAt_cgPrincipalBiot_nonRadialCurve_iff` in [`NonRadialStability.lean`](Papers/arxiv_2408_03821/NonRadialStability.lean), and `Papers.arxiv_2408_03821.energeticStability_cgEnergy_radial_iff` in [`Stability.lean`](Papers/arxiv_2408_03821/Stability.lean).

## Source & Attribution

- **Title**: *The Biot stress -- right stretch relation for the compressible Neo-Hooke-Ciarlet-Geymonat model and Rivlin's cube problem*
- **Author(s)**: Ionel-Dumitrel Ghiba, Franz Gmeineder, Sebastian Holthausen, Robert J. Martin, Patrizio Neff
- **Copyright**: Copyright © 2024 Ionel-Dumitrel Ghiba, Franz Gmeineder, Sebastian Holthausen, Robert J. Martin, Patrizio Neff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.03821 (`arXiv:2408.03821v1`); `main-file2.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, analytical theorems, propositions, corollaries, and proofs of Ghiba, Gmeineder, Holthausen, Martin, and Neff (`arXiv:2408.03821v1`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), built on canonical carriers in `Mathlib`, `TauCeti`, and `PaperLib.Analysis.Elasticity`.

All declarations live inside `namespace Papers.arxiv_2408_03821` and are re-exported by [`Papers/arxiv_2408_03821.lean`](Papers/arxiv_2408_03821/).

## Module Map

| Module | Paper Coverage | Main Content |
|---|---|---|
| [`GeneralNeoHooke.lean`](Papers/arxiv_2408_03821/GeneralNeoHooke.lean) | Sections 2, 5 (Proposition 5.1) | General compressible Neo-Hooke energy $W_{\mathrm{NH}}$, normalized energy $W_{\mathrm{NH}}^M$, Piola–Kirchhoff and Biot stress tensors, local uniqueness from strict Hilbert monotonicity, stress-free reference condition, radial Rivlin solvability criterion (both necessity and sufficiency), and concrete Ciarlet–Geymonat witness |
| [`CiarletGeymonat.lean`](Papers/arxiv_2408_03821/CiarletGeymonat.lean) | Section 4 (Propositions 4.1, 4.2) | Compressible Neo-Hooke–Ciarlet–Geymonat energy $W_{\mathrm{CG}}^M$, principal Biot stresses $\widehat{T}$, Jacobian $D\widehat{T}$, critical radial stretch $\lambda^*(M)$, failure of global diffeomorphic invertibility, principal minors $m_1, m_2, m_3$, sign table, and failure of global Hilbert/vector monotonicity |
| [`RivlinRadial.lean`](Papers/arxiv_2408_03821/RivlinRadial.lean) | Sections 2, 5, 6.1 | Spectral representation $\Sigma_{\widehat{T}}$, coordinate-face dead-load equivalence, radial stress map $f_{\mathrm{Biot}}$, unique strictly increasing continuous radial branch $\beta^+(\alpha)$, and critical bifurcation load $\alpha^*(M)$ |
| [`PolarDivergence.lean`](Papers/arxiv_2408_03821/PolarDivergence.lean) | Section 2, Appendix A | Polar decomposition $F = R U = V R$ on $\mathrm{GL}^+(3)$, $SO(3) \times SO(3)$ singular-value factorization, Biot–Piola relation $T_{\mathrm{Biot}} = R^T S_1$, and unit-cube $[0,1]^3$ divergence theorem for the dead-load energy |
| [`SectionThree.lean`](Papers/arxiv_2408_03821/SectionThree.lean) | Sections 3.1–3.2 | 3D specializations of isotropic invertibility (Theorem 3.1, Proposition 3.2, Corollaries 3.3–3.4), monotonicity equivalences (Theorem 3.9), $C^2$ regularity of $W_{\mathrm{CG}}^M$ and $g$, and Jacobian bridge $D\widehat{T}$ |
| [`Stability.lean`](Papers/arxiv_2408_03821/Stability.lean) | Sections 3.3, 5, 6.1 | Local strong Hilbert/vector monotonicity characterization ($\beta < \lambda^*$), radial 9D second-variation orthogonal decomposition (skew/deviatoric/volumetric), and radial energetic stability equivalence $1 \le \beta \le \lambda^*$ |
| [`SecondVarDecomposition.lean`](Papers/arxiv_2408_03821/SecondVarDecomposition.lean) | Section 3.3 | Planar $SO(3)$ rotations, $SO(3) \times SO(3)$ invariance of the second variation, and Chen's (1987) nine-dimensional orthogonal decomposition of $D^2 W(\mathrm{diag}\,v)[H,H]$ |
| [`ChenStability.lean`](Papers/arxiv_2408_03821/ChenStability.lean) | Section 3.3 | Full if-and-only-if energetic stability criteria (distinct and two-equal-stretch specializations), Hessian semidefiniteness implication, and counterexample witnessing the literal $\epsilon_{ij}$ sign typo |
| [`NonRadialCurve.lean`](Papers/arxiv_2408_03821/NonRadialCurve.lean) | Section 6.2 | Two-equal-stretch curve reduction $\lambda_2(\lambda_1)$ and load map $\ell(\lambda_1)$, strict convexity and boundary limits, minimum $(\lambda^\flat, \alpha^\flat)$, solution-count trichotomy, non-bifurcation in compression, monotone branches $\lambda_1^\pm(\alpha)$, and global non-injectivity |
| [`NonRadialStability.lean`](Papers/arxiv_2408_03821/NonRadialStability.lean) | Section 6.2 | Minors $m_1, m_2, m_3$ along $(\lambda_1, \lambda_1, \lambda_2(\lambda_1))$, Schur-complement derivative formula for $m_3$, exact characterization of $D\widehat{T} \in \mathrm{Sym}^{++}(3)$ and $\mathrm{Sym}^+(3)$, and proof (without numerical plots) of local strong vector monotonicity on the entire upper branch ($\lambda_1 > \lambda^\flat$) and failure on the lower branch ($\lambda_1 \le \lambda^\flat$) |
| [`NonRadialEnergetic.lean`](Papers/arxiv_2408_03821/NonRadialEnergetic.lean) | Sections 6.2–6.3 | Exact Eq. (3.15) formulas, energetic stability characterization along the non-radial curve, failure of tensor-level local strong Hilbert monotonicity at every non-radial solution, impossibility of three pairwise distinct stretches solving $T_{\mathrm{Biot}}(U) = \alpha \mathbf{1}$, and complete $\mathrm{Sym}^{++}(3)$ classification of Rivlin cube equilibria |

## Verification & Scope

- **Axioms**: Every theorem in `Papers.arxiv_2408_03821` and in the supporting `PaperLib.Analysis.Elasticity.*` modules uses only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Scope**: All analytical mathematical definitions, constructions, propositions, theorems, corollaries, and proofs of `arXiv:2408.03821v1` are formalized inside `Papers/arxiv_2408_03821/`. The analytical sections that the preprint investigated only via numerical simulations (strong monotonicity vs. energetic stability along the non-radial branches in Section 6.2, and exclusion of three distinct stretches in Section 6.3's bifurcation diagram) are proved purely analytically. Empirical/numerical figure-generation plots (`nou-def`, `3dinv`, `xm`, `proofM1`, `3dm`, `f1-biot`, `diag`, `mvs`, `rm`, `sm`, `2e`, `bifn`, `f1b`–`f6b`, `zoombif`, `msd.png`, `mnr.png`, `snr.png`, `3dbif`) and introductory historical prose fall outside the formal deductive scope.
- **Discrepancies**: Several typographical and mathematical discrepancies in the compiled source `arXiv:2408.03821v1` are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.
