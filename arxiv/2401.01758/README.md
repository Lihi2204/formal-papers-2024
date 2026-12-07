# Formalization of *Notes on the SWIFT method based on Shannon Wavelets for Option Pricing -- Revisited* (`arXiv:2401.01758v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of the mathematical definitions, quadrature identities,
parameter-selection convergence bounds, and discrete Fourier transform representations in Fabien
Le Floc'h, *"Notes on the SWIFT method based on Shannon Wavelets for Option Pricing -- Revisited"*
(`arXiv:2401.01758v3`).

## Formalization Notes

The items below document statement discrepancies in the compiled LaTeX source of
Fabien Le Floc'h, *"Notes on the SWIFT method based on Shannon Wavelets for Option Pricing -- Revisited"*,
`arXiv:2401.01758v3` (`swift_notes_revisited.tex`), together with
the exact Lean 4 counterexamples and amended statements proved under standard Lean axioms.

### 1. Section 2, Equation (6) (line 96): Integration Domain $[0, c]$ vs. $[-c, 0]$ for the Vanilla Put Payoff

- **Source location**: `swift_notes_revisited.tex`, Section 2, lines 83 and 96 (`arXiv:2401.01758v3`).
- **Note**: Line 83 defines the terminal payoff of a vanilla put option in log-moneyness
  $y = \ln(F(T, T) / K)$ as $v(y, T) = K |1 - e^y|^+ = K \max(1 - e^y, 0)$, which is strictly
  positive on $(-\infty, 0)$ and identically zero on $[0, \infty)$. On the truncated interval
  $I_m = [-c, c]$ ($c = \kappa / 2^m > 0$), the support of $v(\cdot, T)$ is $[-c, 0]$, as in
  Ortiz-Gracia and Oosterlee (2016, *SIAM J. Sci. Comput.* 38(1), p. B125). However, line 96 writes
  \[
    V_{m,k} = K \frac{2^{m/2}}{J} \sum_{j=1}^J \mathrm{Re}\!\left\{
      e^{-i\omega_j k} \int_0^c (1 - e^y) e^{i\omega_j 2^m y}\,\mathrm{d}y
    \right\},
  \]
  integrating $1 - e^y \le 0$ over $[0, c]$ instead of $[-c, 0]$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2401_01758.vietaPayoffCoeffPrinted_neg_counterexample` (`Defs.lean`) proves on
    valid SWIFT parameters ($K = 1$, $m = 0$, $\kappa = 1$, $c = 1$, $J = 1$, $k = 0$) that both the
    exact wavelet put coefficient `swiftPayoffCoeff (vanillaPutPayoff 1) 1 0 0` and the $[-c, 0]$
    Vieta coefficient `vietaPayoffCoeff 1 1 0 1 0` are strictly positive, whereas the printed $[0, c]$
    expression `vietaPayoffCoeffPrinted 1 1 0 1 0` is strictly negative.
  - `Papers.arxiv_2401_01758.vietaPayoffCoeff_eq_integral_trigMidpointSum` (`Defs.lean`) proves
    that integrating over $[-c, 0]$ agrees identically with substituting the Vieta cosine sum for
    $\mathrm{sinc}$ in $\int_{-c}^c v(y, T)\,\phi_{m,k}(y)\,\mathrm{d}y$.

### 2. Section 3, Equation (13) and Proof of `sinc` Error Bound (lines 174–180): Missing $|x|$ in Odd-Power Upper Bound for Negative Arguments

- **Source location**: `swift_notes_revisited.tex`, Section 3, Equation (13) and lines 174, 178, and 180 (`arXiv:2401.01758v3`).
- **Note**: In deriving the upper bound on $|\mathrm{sinc}(x) - \frac{1}{J}\sum_{j=1}^J \cos(\omega_j x)|$
  from Belov's Euler–Maclaurin series (used for wavelet arguments $2^m y - k$ of both signs as
  $k$ ranges over $\{1 - \kappa, \dots, \kappa\}$), lines 174, 178, and 180 omit absolute value bars
  around the odd powers $x^{2k-1}$ and write the closed-form bound as
  $\frac{b_1 \pi x}{J^2} \frac{1}{1 - 0.08\pi^2 x^2 / J^2}$ while writing $|x|$ in the convergence
  condition $J > \pi\sqrt{0.08}\,|x|$. For $x < 0$ satisfying $J > \pi\sqrt{0.08}\,|x|$, the
  un-barred expression is strictly negative and cannot upper-bound the nonnegative quantity
  $|\mathrm{sinc}(x) - \frac{1}{J}\sum_{j=1}^J \cos(\omega_j x)|$. In addition, at $x = 0$ the
  integer choice $J = \lceil |x| \rceil$ evaluates to $J = 0$, which leaves $\frac{1}{J}$ undefined
  unless $J \ge 1$ ($x \neq 0$ or $J = \max(\lceil |x| \rceil, 1)$).
- **Counterexample and formalization**:
  - `Papers.arxiv_2401_01758.sinc_upperbound_unbarred_neg_counterexample` (`ParameterSelection.lean`)
    proves at $x = -1/2$ and $J = 1$ (satisfying $\pi\sqrt{0.08}\,|-1/2| < 1$) that the un-barred
    bound is strictly negative while $|\mathrm{sinc}(-1/2) - \mathrm{trigMidpointSum}(-1/2, 1)| \ge 0$.
  - `Papers.arxiv_2401_01758.abs_sinc_sub_vieta_le_belov_series` and
    `Papers.arxiv_2401_01758.abs_sinc_sub_vieta_le_closed_form` (`ParameterSelection.lean`) prove
    the sharp bound with $|x|$ for all $x \in \mathbb{R}$ and $J \ge 1$ with
    $\pi\sqrt{0.08}\,|x| < J$ (reducing verbatim to the printed formula when $x \ge 0$).

### 3. Section 4.1, Closed-Form Payoff Antiderivative $g_0(z)$ (lines 205–208): Missing $e^{-x}$ Factor for Nonzero Log-Moneyness

- **Source location**: `swift_notes_revisited.tex`, Section 4.1, Equation (15) (lines 198–200) and Equation (16) (lines 205–208) (`arXiv:2401.01758v3`).
- **Note**: In rewriting Equation (15) in closed form for FFT
  evaluation, line 208 defines the $j \ge 1$ antiderivative of $(e^{-x} - e^z)e^{i p_j z}$ as
  $g_j(z) = \frac{e^{-x + i p_j z}}{i p_j} - \frac{e^{z + i p_j z}}{i p_j + 1}$, which retains the
  $e^{-x}$ factor, but writes the $j = 0$ antiderivative of $e^{-x} - e^z$ as $g_0(z) = z - e^z$
  instead of $g_0(z) = e^{-x} z - e^z$. These coincide at-the-money ($x = 0$, $F = K$), where
  $e^{-x} = 1$, but differ whenever $x \neq 0$ ($c \neq x$), such as the out-of-the-money put option
  ($K = 1.064$, $x \neq 0$) considered immediately below on line 211.
- **Counterexample and formalization**:
  - `Papers.arxiv_2401_01758.centeredPayoffFirstEM_ne_printed_closedForm` (`PayoffQuadrature.lean`)
    proves at $F = 1$, $x = -1$ ($K = e > 1$), $c = 2$, $m = 0$, $J = 1$, and $k = 0$ that the
    closed-form expression using $g_0^{\mathrm{printed}}(z) = z - e^z$ strictly disagrees with the
    defining integral `centeredPayoffFirstEM` (Equation (15)).
  - `Papers.arxiv_2401_01758.centeredPayoffFirstEM_eq_closedForm` (`PayoffQuadrature.lean`) proves
    exact equality for all $F, x, c \in \mathbb{R}$, $m \in \mathbb{N}$, $J \ge 1$, and $k \in \mathbb{Z}$
    using $g_0(z) = e^{-x} z - e^z$ (`payoffAntideriv`), and shows agreement with the printed
    formula at $x = 0$.

## Source & Attribution

- **Title**: *Notes on the SWIFT method based on Shannon Wavelets for Option Pricing -- Revisited*
- **Author(s)**: Fabien Le Floc'h
- **Copyright**: Copyright © 2023 Fabien Le Floc'h (`\copyrightyear{2023}` in compiled LaTeX source)
- **Source**: https://arxiv.org/abs/2401.01758 (`arXiv:2401.01758v3`); arXiv q-fin.CP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axioms**: Every theorem in `Papers.arxiv_2401_01758` and its supporting `PaperLib` module
  is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
  additional axioms.
- **Scope**: All mathematical equations, identities, convergence proofs, quadrature comparisons,
  FFT index-coverage and node-reuse properties, and parameter-scaling bounds across Sections 2–6
  of `arXiv:2401.01758v3` are formalized. The empirical Heston pricing tables and figures
  (Tables 1–3 and Figures 1–3) are numerical illustrations rather than mathematical theorems;
  the analytical scaling and quadrature properties demonstrated on those cases are proved in
  `ParameterSelection.lean`, `PayoffQuadrature.lean`, and `DensityQuadrature.lean`.
- **Supporting library module**: General trigonometric Euler–Maclaurin expansions for
  $\mathrm{sinc}(x) = \frac{\sin(\pi x)}{\pi x}$, Belov's coefficient decay bounds ($b_k < 0.08 b_{k-1}$
  and $a_k < 0.08 a_{k-1}$), and the composite Simpson–midpoint–trapezoidal combination live in
  `PaperLib/NumericalAnalysis/Quadrature/TrigEulerMaclaurin.lean`.

## Module Map

| Module | Source Section | Summary of Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv-2401.01758.lean` | Root export | Imports and re-exports all four paper modules. |
| `Papers/arxiv-2401.01758/Defs.lean` | Section 2 | Vanilla and forward-centered put payoffs, Shannon wavelet density and payoff projections ($c_{m,k}$, $V_{m,k}$), symmetric $2\kappa$-term SWIFT price, characteristic-function Fourier bridge and Lévy shift factorization, Vieta approximations (plus `## Formalization Notes` Item 1), forward-centered second Euler–Maclaurin payoff formula, and cosine integral / midpoint equivalence for $\mathrm{sinc}$. |
| `Papers/arxiv-2401.01758/ParameterSelection.lean` | Sections 3 & 5 | Maree et al. scale criterion $\epsilon_m$ (Heston $\nu = 1$ specialization and exponential decay limit), cumulant truncation range, density normalization criterion $\epsilon_f$, Leitao et al. maturity-independent scale criterion, dyadic FFT grid sizing $\log_2 J = \lceil \log_2 \kappa \rceil$ with injective index embedding on $\mathbb{Z}/2J\mathbb{Z}$, Belov's geometric $\mathrm{sinc}$ error bounds (plus `## Formalization Notes` Item 2), $\pi\sqrt{0.08} \le 0.89$ and $J \ge \lceil |x| \rceil$ sufficiency, uniform bound $|2^m y - k| \le 2\kappa \le J$ at $\lceil \log_2 \kappa \rceil + 1$, and corner-case grid growth $2^m c \le J$. |
| `Papers/arxiv-2401.01758/PayoffQuadrature.lean` | Section 4.1 | Forward-centered truncated payoff integral on $[-c, -x]$, direct vs. $\mathrm{sinc}$-based midpoint/trapezoidal/Simpson rules, first Euler–Maclaurin payoff formula, exact cancellation of the first-derivative Euler–Maclaurin correction in Simpson's rule, closed-form antiderivative evaluation (plus `## Formalization Notes` Item 3), and length-$2J$ discrete Fourier transform (`ZMod.dft`) formulation. |
| `Papers/arxiv-2401.01758/DensityQuadrature.lean` | Section 4.2 & 6 | Parseval integral representation of $c_{m,k}$ on $[0, 1/2]$, exact equivalence of the composite midpoint rule with the Vieta expansion, composite trapezoidal rule with right-endpoint weight $1/2$, $j = 0$ simplification, length-$2J$ `ZMod.dft` representation, boundary discrepancy without the $1/2$ weight, dyadic node reuse when doubling $J \mapsto 2J$ versus midpoint node disjointness, and the first Euler–Maclaurin derivative correction with $O(J^{-2})$ and $O(J^{-4})$ bounds. |
| `## Formalization Notes` | Sections 2, 3, 4.1 | Statement discrepancies in `arXiv:2401.01758v3` with Lean 4 counterexamples and amended theorems. |
