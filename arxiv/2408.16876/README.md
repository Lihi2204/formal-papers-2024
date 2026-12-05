# Scaling of the Bulk Polarization in Extended and Localized Phases of a Quasiperiodic Model

Lean 4 formalization of Balázs Hetényi's paper *Scaling of the bulk polarization in extended and
localized phases of a quasiperiodic model* (`arXiv:2408.16876v1`).

## Formalization Notes

Statement discrepancies identified while formalizing Balázs Hetényi, *Scaling of the bulk
polarization in extended and localized phases of a quasiperiodic model* (`arXiv:2408.16876v1`,
`artcl1_rxv.tex`), together with compiling counterexamples and
repaired declarations in
[`ErrataExamples.lean`](Papers/arxiv_2408_16876/ErrataExamples.lean).

### 1. Moment-Cumulant Identity for $C_3$ (`artcl1_rxv.tex` Section II.B, line 105)

- **Source location**: `artcl1_rxv.tex`, Section II.B (`Cumulants in statistics`),
  Eq., line 105.
- **Note**: The third cumulant in terms of raw moments $M_1, M_2, M_3$ is printed as
  $$C_3 = M_3 - 3 M_2 M_1^2 + 2 M_1^3,$$
  where the first power $M_1$ in the cross term $-3 M_2 M_1$ is inadvertently squared.
- **Counterexample (`erratum_thirdCumulant_counterexample`)**: For the shifted Rademacher variable
  $X(\omega) = \omega + 2$ uniform on $\{1, 3\}$ (`TauCeti.Probability.rademacherMeasure`), the raw
  moments are $M_1 = 2$, $M_2 = 5$, and $M_3 = 14$, and the true third cumulant vanishes
  ($\kappa_3 = 0$). Substituting into the printed expression `paperPrintedThirdCumulant 2 5 14`
  gives $-30 \neq 0$.
- **Amended statement (`cumulantThree`, `cumulantFromCharFun_eq_polynomials`,
  `erratum_thirdCumulant_repair`)**: $C_3 = M_3 - 3 M_2 M_1 + 2 M_1^3$, verified both by
  differentiating $\log f(k)$ at $k = 0$ and by bridging to `ProbabilityTheory.cumulant_three_eq_moment`.

### 2. Two-Fold Degenerate Geometric Binder Cumulant (`artcl1_rxv.tex` Section II.E & Section V)

- **Compiled source locations**: `artcl1_rxv.tex`, Section II.E (`Approximating the logarithm`),
  line 197; Section V (`Ground state degeneracy`), lines 264 and 299.
- **Note**: Substituting the two-fold degenerate extended-phase values $Z_0 = 1$,
  $|Z_1| = \tfrac{1}{2}$, and $Z_q = 0$ ($q \ge 2$) into Eqs.–
  is stated in the text to yield $U_4 = \tfrac{1}{3}$. In fact,
  $$C_2 = \frac{L^2}{2\pi^2}(1 - |Z_1|) = \frac{L^2}{4\pi^2}, \qquad
  C_4 = \frac{L^4}{8\pi^4}(-|Z_2| + 4|Z_1| - 3) = -\frac{L^4}{8\pi^4},$$
  so the defining formula $U_4 = -\frac{1}{3} \frac{C_4}{C_2^2}$ evaluates to
  $$U_4 = \frac{|Z_2| - 4|Z_1| + 3}{6(1 - |Z_1|)^2} = \frac{1}{6(1/2)^2} = \frac{2}{3} \neq \frac{1}{3}.$$
  This aligns with the plotted initial value $U_4(n = 1) \approx 0.333\ldots$ in Fig. 1 (`U4_raisedcos.eps`)
  and Fig. 4(b) (`U4.eps`), which reflect a difference in overall convention or arithmetic factor
  between the printed equation and the numerical plots.
- **Counterexamples (`erratum_degenerate_gbc_counterexample`,
  `twoComponentLatticeState_geometricBinderCumulant`)**: Verified both for the raised cosine
  density `raisedCosineDensity 6` and for the explicit equal-weight two-plane-wave state
  `twoComponentLatticeState` on `EuclideanSpace ℂ (Fin 6)`, where $Z_0 = 1$, $Z_1 = \tfrac{1}{2}$,
  $Z_2 = 0$, and `geometricBinderCumulant 6 (Z 1) (Z 2) = 2 / 3 ≠ 1 / 3`.
- **Amended statement (`geometricBinderCumulant_degenerate`,
  `twoFoldDegenerateState_twist_and_gbc`, `raisedCosine_geometricBinderCumulant`)**: Under the
  published definitions in Eqs.–, the two-fold degenerate
  extended regime has $U_4 = \tfrac{2}{3}$, while the nondegenerate extended regime ($Z_1 = Z_2 = 0$)
  and the two-grid-point variant $\tilde{U}_4 = U_4(Z_2, Z_4)$ both give $U_4 = \tfrac{1}{2}$.

## Source & Attribution

- **Title**: *Scaling of the bulk polarization in extended and localized phases of a quasiperiodic model*
- **Author(s)**: Balázs Hetényi
- **Copyright**: Copyright © 2024 Balázs Hetényi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.16876 (`arXiv:2408.16876v1`); DOI: https://doi.org/10.1103/PhysRevB.110.125124; Phys. Rev B 110 125124 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean 4 theorems in this formalization are proved unconditionally **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

The formalization covers all analytical and algebraic constructions, theorems, identities, and
exact model calculations in `arXiv:2408.16876v1` (Sections II–VI and Fig. 1 caption). The
numerical finite-difference sweep curves and exact-diagonalization plots for interacting/finite-$W$
Aubry–André chains (`L = 610, 2584, 10946`) in Figs. 1–5 (fitted scaling exponents $\gamma \approx 2$
for $W/t < 2$, $\gamma \approx 1$ for $W/t > 2$, critical estimates $\gamma = 1.44(7)$ and
$1.71(3)$ at $W/t = 2$, and eigenstate-resolved scatter plots) are empirical numerical calculations
from the paper and are not restated as numerical theorems; the exact analytical foundations
underlying every curve (the raised cosine exact Binder cumulant $U_4 \in (0.1979, 0.1980)$,
free-fermion $W = 0$ eigenstates, Widom scaling relation $\alpha\delta = \beta(\delta + 2)$, and
degenerate/nondegenerate/two-grid-point GBC values) are formally proved.

## Module Map

| Module | Source Coverage | Key Results |
|:--- |:--- |:--- |
| [`Papers/arxiv_2408_16876.lean`](Papers/arxiv_2408_16876/) | Root export | Re-exports all modules for `arXiv:2408.16876v1` |
| [`Cumulants.lean`](Papers/arxiv_2408_16876/Cumulants.lean) | Sections II.B–C (Eqs. 5–14) | Characteristic functions, moments & cumulants, exact $C_1$–$C_4$ moment relations (bridged to `MeasureTheory.charFun` & `ProbabilityTheory.cumulant`), excess kurtosis & Binder cumulant $U_4 = -\frac{1}{3} K_E$, Gaussian vanishing, periodized densities, $Z_{-q} = \overline{Z_q}$, Resta–Sorella variance |
| [`GeometricBinder.lean`](Papers/arxiv_2408_16876/GeometricBinder.lean) | Sections II.D–E, Fig. 1, Section V | Centered finite-difference stencils ($\mathcal{O}(h^2)$ & $\mathcal{O}(h^4)$ Taylor remainder bounds), Resta–Sorella $C_2, C_4$ stencils, logarithm linearization bound, geometric Binder cumulant $U_4$, exact moments & GBC for the flat ($U_4 = \frac{2}{5}, U_4^{\mathrm{GBC}} = \frac{1}{2}$) and raised cosine ($U_4 \in (0.1979, 0.1980), U_4^{\mathrm{GBC}} = \frac{2}{3}$) distributions |
| [`AubryAndre.lean`](Papers/arxiv_2408_16876/AubryAndre.lean) | Sections II.A, III, VI (Eqs. 1–2, 21–24, line 308) | Unitary lattice shift, Hermitian Aubry–André Hamiltonian with Peierls phase, Fibonacci rational approximants, unitary $L$-periodic one-body twist $\hat{u}^q$, many-body Slater determinant overlap theorem $Z_q = \det[\langle \Phi_\lambda \mid \hat{u}^q \mid \Phi_{\lambda'}\rangle]$, free-fermion ($W=0$) plane-wave eigenstates ($U_4 = \frac{1}{2}$) |
| [`ScalingAndDegeneracy.lean`](Papers/arxiv_2408_16876/ScalingAndDegeneracy.lean) | Sections IV–V (Eqs. 25–30, line 282) | Widom homogeneity scaling of $\chi^{(n)}(w, K)$, exponent relation $\alpha\delta = \beta(\delta + 2)$ and $\alpha = 2\beta$ at $\delta = 2$, Weyl shift-twist commutation, nondegenerate ($U_4 = \frac{1}{2}$) and two-fold degenerate ($U_4 = \frac{2}{3}$) ground states, degeneracy-insensitive two-grid-point GBC ($\tilde{U}_4 = \frac{1}{2}$) |
| [`ErrataExamples.lean`](Papers/arxiv_2408_16876/ErrataExamples.lean) | Formalization notes verification | Compiling counterexamples and repairs for the Section II.B $C_3$ exponent typo and the Section II.E / V $U_4 = \frac{1}{3}$ vs $\frac{2}{3}$ discrepancy |

## Verification

Verified under Lean `v4.36.0` (`warningAsError = true`):
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2408_16876'`
- `lake exe axioms --module 'Papers.arxiv_2408_16876'`
