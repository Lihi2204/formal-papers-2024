# Formalization of `arXiv:2409.15593v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rehana Naz and Willy Hereman, *"Lie symmetries, closed-form solutions, and conservation laws of a constitutive equation modeling stress in elastic materials"*, `arXiv:2409.15593v3`.

## Formalization Notes

**Paper**: Rehana Naz and Willy Hereman, *"Lie symmetries, closed-form solutions, and conservation laws of a constitutive equation modeling stress in elastic materials"*, `arXiv:2409.15593v3` (https://arxiv.org/abs/2409.15593; compiled TeX source `Naz-Hereman-paper-honor-mason-Dec14-2024-on-arXiv-v3-wh.tex`).

Below we document five mathematical discrepancies in printed formulas of `arXiv:2409.15593v3`, together with their machine-checked counterexamples on smooth global solutions in `Papers/arxiv_2409_15593/Errata.lean` and the corresponding amended statements proved in `Papers/arxiv_2409_15593/InvariantSolutions.lean`, `Papers/arxiv_2409_15593/ConservationLaw6.lean`, `Papers/arxiv_2409_15593/ConservationLaw7.lean`, and `Papers/arxiv_2409_15593/ConservationLaw7Homotopy.lean`.

---

### 1. Real Branch of the Inverse Hyperbolic Tangent in Table 3 (`Y_2`, `n = 1, \lambda = 0`)

- **Compiled location**: Section 4, Table 3, `Y_2` row, lines 999–1008 of `Naz-Hereman-paper-honor-mason-Dec14-2024-on-arXiv-v3-wh.tex` (`arXiv:2409.15593v3`).
- **Printed formula**: For `n = 1` and `\lambda = 0`, the displacement branch associated with `\sigma(y, t) = \pm \frac{\sqrt{t^2 - y^2}}{\sqrt{3}\, y}` is written with `\tanh^{-1}\!\left(\frac{t}{\sqrt{t^2 - y^2}}\right)`.
- **Mathematical note**: On the real existence cone `y \neq 0` and `t^2 - y^2 > 0`, one has `0 < t^2 - y^2 < t^2`, so `\left|\frac{t}{\sqrt{t^2 - y^2}}\right| > 1` lies strictly outside `\mathrm{range}(\tanh) = (-1, 1)` (over `\mathbb{C}`, `\mathrm{artanh}(1/z)` and `\mathrm{artanh}(z)` differ by the constant `\pm i \pi / 2`, which vanishes upon differentiation). Over `\mathbb{R}`, the reciprocal argument `\frac{\sqrt{t^2 - y^2}}{t}` satisfies `\left|\frac{\sqrt{t^2 - y^2}}{t}\right| < 1` and differentiates to the required real integrand.
- **Formalization**:
  - Domain check and range exclusion: `Papers.arxiv_2409_15593.printed_Y2_artanh_arg_not_mem_range_tanh` (`Errata.lean`).
  - Repaired real solution and PDE/invariance proof: `Papers.arxiv_2409_15593.solY2N1U` and `Papers.arxiv_2409_15593.solY2N1_isConstitutiveSolOn_and_invariant` (`InvariantSolutions.lean`).

---

### 2. Quadratic Velocity Coefficient `\delta^2 \sigma u_t^2` in Conservation Law 6 (Rank `2n + 3`)

- **Compiled location**: Section 6.5, Equations `\label{Tyn1rank5}` (line 1940), `\label{Tyn1rank7}` (line 1955), `\label{Tyn1rank9-newlaw}` (line 1972), and `\label{formTyn-rank2nplus3}` (line 1999) of `Naz-Hereman-paper-honor-mason-Dec14-2024-on-arXiv-v3-wh.tex` (`arXiv:2409.15593v3`).
- **Printed formula**: The quadratic velocity term in the conserved density `T^y` is printed as `+ \delta \sigma u_t^2`.
- **Mathematical note**: Differentiating `T^y` with respect to `y` on solutions of `\sigma_y = \delta u_{tt}` and `u_y = \frac{1}{\delta} \sigma (\beta + \sigma^2)^n` requires cancelling `-\delta^3 u_t^2 u_{tt}` from `\mathrm{D}_t\!\left(-\tfrac{1}{3} \delta^3 u_t^3\right)` in `\mathrm{D}_t T^t`, which requires `+ \delta^2 \sigma u_t^2` (so `\mathrm{D}_y(\delta^2 \sigma u_t^2) = \delta^3 u_{tt} u_t^2 + 2 \delta^2 \sigma u_t u_{yt}`). At `\delta = 1` the two coefficients coincide, whereas for `\delta \neq 1` (e.g. `\delta = 2, \beta = 1`) `\mathrm{D}_y T^y + \mathrm{D}_t T^t = (\delta^2 - \delta^3) u_t^2 u_{tt} \neq 0` on smooth global solutions.
- **Formalization**:
  - Counterexamples on smooth global solutions (`\delta = 2, \beta = 1`, `n = 1` and `n = 2`): `Papers.arxiv_2409_15593.not_isConservationLawOn_printedConsLaw6N1` and `Papers.arxiv_2409_15593.not_isConservationLawOn_printedConsLaw6N2` (`Errata.lean`).
  - Repaired ansatz divergence-to-ODE reduction and general-`n` / polynomial conservation laws: `Papers.arxiv_2409_15593.consLaw6DensityAnsatz`, `Papers.arxiv_2409_15593.consLaw6_ansatz_divergence`, `Papers.arxiv_2409_15593.consLaw6Density`, `Papers.arxiv_2409_15593.consLaw6_isConservationLawOn`, `Papers.arxiv_2409_15593.consLaw6Density_n1_eq`, `Papers.arxiv_2409_15593.consLaw6Density_n2_eq`, and `Papers.arxiv_2409_15593.consLaw6Density_n3_eq` (`ConservationLaw6.lean`).

---

### 3. Expanded `n = 3` Flux Coefficient `\tfrac{9}{2} \beta^2 \sigma^2` in `\label{Ttn1rank12}`

- **Compiled location**: Section 6.5, Equation `\label{Ttn1rank12}`, line 1976 vs. line 1981 of `Naz-Hereman-paper-honor-mason-Dec14-2024-on-arXiv-v3-wh.tex` (`arXiv:2409.15593v3`).
- **Printed formula**: Line 1976 writes `T^t = -\delta \sigma^2 (\beta^3 + \tfrac{9}{10} \beta^2 \sigma^2 + 5 \beta \sigma^4 + \tfrac{7}{4} \sigma^6) u_t - \tfrac{1}{3} \delta^3 u_t^3`, followed on line 1981 by `= \tfrac{1}{4} \delta \left((\beta - 7 \sigma^2)(\beta + \sigma^2)^3 - \beta^4\right) u_t - \tfrac{1}{3} \delta^3 u_t^3`.
- **Mathematical note**: Expanding the factored expression on line 1981 (which agrees with the general formula `\label{Ttn-rank3nplus3}` at `n = 3`) gives `-\delta \sigma^2 (\beta^3 + \tfrac{9}{2} \beta^2 \sigma^2 + 5 \beta \sigma^4 + \tfrac{7}{4} \sigma^6) u_t - \tfrac{1}{3} \delta^3 u_t^3`, with coefficient `\tfrac{9}{2}` rather than `\tfrac{9}{10}` (which appears in `T^y` on line 1970). Even at `\delta = 1, \beta = 1`, the `\tfrac{9}{10}` expression does not satisfy `\mathrm{D}_y T^y + \mathrm{D}_t T^t = 0`.
- **Formalization**:
  - Disagreement between the two lines and conservation-law counterexample at `\delta = 1, \beta = 1, n = 3`: `Papers.arxiv_2409_15593.printedConsLaw6FluxN3Line1_ne_line2` and `Papers.arxiv_2409_15593.not_isConservationLawOn_printedConsLaw6N3Line1` (`Errata.lean`).
  - Repaired `n = 3` expansion and conservation law: `Papers.arxiv_2409_15593.consLaw6Flux_n3_eq` and `Papers.arxiv_2409_15593.consLaw6_poly_n3_isConservationLawOn` (`ConservationLaw6.lean`).

---

### 4. Substitution of `F(\sigma)` into `T^y` in `\label{Tyn-rank2nplus3-final}`

- **Compiled location**: Section 6.5, Equation `\label{Tyn-rank2nplus3-final}`, lines 2029–2035 of `Naz-Hereman-paper-honor-mason-Dec14-2024-on-arXiv-v3-wh.tex` (`arXiv:2409.15593v3`).
- **Printed formula**: Substituting `F(\sigma)` from `\label{solFsigma}` (`c = 0`) into `T^y` is written as
  `T^y = \tfrac{\beta^{n+1}}{n+1} \sigma - \tfrac{\beta^{n+1}}{3(n+1)} \sigma \, {}_2F_1(\tfrac{1}{2}, -n; \tfrac{3}{2}; -\tfrac{\sigma^2}{\beta}) + \tfrac{2n+1}{3(n+1)} \beta^n \sigma^3 \, {}_2F_1(\tfrac{3}{2}, -n; \tfrac{5}{2}; -\tfrac{\sigma^2}{\beta})`.
- **Mathematical note**: The ODE solution `F(\sigma)` in `\label{solFsigma}` (lines 2016–2023) is exact as printed; multiplying `\sigma^3 F(\sigma)` (`c = 0`) gives prefactor `-\tfrac{\beta^{n+1}}{n+1} \sigma` (without the extra factor `\tfrac{1}{3}`, which cancels `\sigma = 0` at `\sigma \to 0`) on the first `{}_2F_1` term, and substituting into `T^y = \sigma^3 F(\sigma) + \delta^2 \sigma u_t^2` retains the velocity term `+ \delta^2 \sigma u_t^2`. With those two restorations, `T^y` reduces at `n = 1, 2, 3` to the polynomial densities of rank `5, 7, 9`.
- **Formalization**:
  - Counterexample at `\delta = 1, \beta = 1, n = 1` on smooth global solutions: `Papers.arxiv_2409_15593.printedConsLaw6DensityFinal_n1_eq` and `Papers.arxiv_2409_15593.not_isConservationLawOn_printedConsLaw6Final` (`Errata.lean`).
  - Exact ODE verification for `\label{solFsigma}`, repaired substitution, and conservation law: `Papers.arxiv_2409_15593.consLaw6SolF_ode`, `Papers.arxiv_2409_15593.consLaw6Density_eq_solF`, and `Papers.arxiv_2409_15593.consLaw6_isConservationLawOn` (`ConservationLaw6.lean`).

---

### 5. Quartic Term `u_t^4` and `n = 3` Monomial `\tfrac{21}{8} \sigma^6` in Conservation Law 7 (Rank `3n + 4`)

- **Compiled location**: Section 6.5, Equations `\label{Ttn1r8-newest}` (line 2062), `\label{Ttn2r12-newest}` (line 2083), `\label{Ttn3r16-newest}` (lines 2107 and 2109), and `\label{Ttn-rank3nplus4-final}` (line 2179) of `Naz-Hereman-paper-honor-mason-Dec14-2024-on-arXiv-v3-wh.tex` (`arXiv:2409.15593v3`).
- **Printed formula**:
  1. Each flux writes `+ \tfrac{1}{4} \delta^3 u_x^4` (whereas the independent variables throughout the paper are `(y, t)`).
  2. In `\label{Ttn3r16-newest}` (line 2107), the bracket multiplying `\delta \sigma^2 (u_t^2 - 2 u u_{tt})` writes `\tfrac{3}{2} \beta^3 + \tfrac{27}{4} \beta^2 \sigma^2 + \tfrac{15}{2} \beta \sigma^4 + \tfrac{21}{8} \sigma^8`.
- **Mathematical note**:
  1. Applying the 1D `t`-homotopy operator `-\mathcal{H}_{u(t)}` to `P = \mathrm{D}_y T^y` (`T^y = \sigma^2 u F(\sigma) \sigma_t - \delta^2 \sigma u_t^3`, where `\mathrm{D}_y(-\delta^2 \sigma u_t^3)` produces `-\delta^3 u_t^3 u_{tt}`) yields `+ \tfrac{1}{4} \delta^3 u_t^4` (matching rank `4n + 4`, whereas `u_y^4` would have rank `4n + 8` and fails `\mathrm{D}_y T^y + \mathrm{D}_t T^t = 0`).
  2. Evaluating the general flux `\label{Ttn-rank3nplus4-final}` at `n = 3` yields `\tfrac{3}{8} \delta \left(\beta^4 - (\beta - 7 \sigma^2)(\beta + \sigma^2)^3\right)(u_t^2 - 2 u u_{tt}) = \delta \sigma^2 \left(\tfrac{3}{2} \beta^3 + \tfrac{27}{4} \beta^2 \sigma^2 + \tfrac{15}{2} \beta \sigma^4 + \tfrac{21}{8} \sigma^6\right)(u_t^2 - 2 u u_{tt})`, with `\tfrac{21}{8} \sigma^6` inside `\sigma^2(\dots)` rather than `\tfrac{21}{8} \sigma^8`.
- **Formalization**:
  - Counterexamples on smooth global `Y_4`-invariant PDE solutions: `Papers.arxiv_2409_15593.not_isConservationLawOn_printedConsLaw7N3Sigma8` and `Papers.arxiv_2409_15593.not_isConservationLawOn_printedConsLaw7N1Uy4` (`Errata.lean`).
  - Repaired general-`n` conservation law, `n = 1, 2, 3` reductions, and general-`n` / `n = 1` homotopy-operator derivations: `Papers.arxiv_2409_15593.consLaw7_isConservationLawOn`, `Papers.arxiv_2409_15593.consLaw7Flux_n1_eq`, `Papers.arxiv_2409_15593.consLaw7Flux_n2_eq`, and `Papers.arxiv_2409_15593.consLaw7Flux_n3_eq` (`ConservationLaw7.lean`), together with `Papers.arxiv_2409_15593.neg_homotopyOp_consLaw7OnShellP_eq_consLaw7Flux` and `Papers.arxiv_2409_15593.neg_homotopyOp_consLaw7OnShellPn1_eq_consLaw7Flux` (`ConservationLaw7Homotopy.lean`).

## Source & Attribution

- **Title**: *Lie symmetries, closed-form solutions, and conservation laws of a constitutive equation modeling stress in elastic materials*
- **Author(s)**: Rehana Naz, Willy Hereman
- **Copyright**: Copyright © 2024 Rehana Naz, Willy Hereman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.15593 (`arXiv:2409.15593v3`); arXiv nlin.SI (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, symmetry reduction, Lie-algebraic classification, closed-form solution family, variational/homotopy identity, and conservation law in Sections 1–6 of `arXiv:2409.15593v3` is formalized inside `namespace Papers.arxiv_2409_15593` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved hypotheses.

- **Constitutive PDE system, discrete reflections & scaling symmetries (Sections 1, 3, and 6.1)**: The coupled first-order PDE system $\sigma_y - \delta u_{tt} = 0$, $u_y - \frac{1}{\delta}\sigma(\beta + \sigma^2)^n = 0$ ($\delta \neq 0$, $\beta > 0$) and its eliminated second-order scalar equation $\sigma_{yy} = (\sigma(\beta + \sigma^2)^n)_{tt}$ (Section 1), the four discrete reflection symmetries (Section 3), and the two-parameter dilation group normalizing $\beta > 0$ to $\beta = 1$ together with the rank/weight linear system (Section 6.1).
- **Second jet prolongation, determining PDEs & 5D symmetry Lie algebra (Section 2)**: Full 14-coordinate second jet space, total derivatives $\mathrm{D}_y, \mathrm{D}_t$, prolongation formulas $\zeta_1, \zeta_2$, equivalence of `IsSecondProlongationSymmetry` with the 12-equation determining system, general 5-function ansatz for the first 10 equations, separation for all real $n > 0$, complete classification of the 5-dimensional point-symmetry Lie algebra spanned by $X_1, \dots, X_5$, and one-parameter transformation groups.
- **Commutator/adjoint tables & 1D optimal system (Section 3)**: Linear independence and commutator table (`VectorField.lieBracket ℝ`) of $X_1, \dots, X_5$, operator-exponential adjoint representation $\mathrm{Ad}(\exp(\varepsilon X_i)) Y = \exp(-\varepsilon\,\mathrm{ad}\,X_i) Y$ (`NormedSpace.exp`), adjoint action table, and 1D optimal system $\{Y_1, \dots, Y_8\}$ up to inner and discrete automorphisms.
- **Group-invariant ODE reductions & closed-form solutions (Sections 4–5 & Table 3)**: Similarity variables, reduced ODEs, non-existence of group-invariant surfaces for $Y_5 = X_4$, and closed-form solutions for $Y_1, Y_2, Y_3, Y_4, Y_6, Y_7, Y_8$ (arbitrary $n$ and $n = 1$, including characteristic constancy of smooth global traveling waves for $n > 0$ and speed-locked $n = 1$ waves for $0 < \mu^2 \le 1$).
- **Conservation laws, Euler/homotopy calculus & Gauss hypergeometric continuations (Section 6)**: Local conservation laws $\mathrm{D}_y T^y + \mathrm{D}_t T^t = 0$, off-shell multiplier identities, scaling weight/rank uniformity, 1D $t$-jet variational Euler operators $\mathcal{E}_{\sigma(t)}, \mathcal{E}_{u(t)}$ and scaling-homotopy operator $\mathcal{H}_{u(t)}$, Conservation Laws 1–4, Conservation Law 5 via the Pfaff analytic continuation `Real.ordinaryHypergeometricPfaff` of ${}_2F_1$ on $(-\infty, 1/2)$ with three flux derivations and closed-form specializations at $n = 1, 2, 3, \tfrac{1}{2}, \tfrac{1}{4}, \tfrac{1}{3}$, and higher-rank Conservation Laws 6 (rank $2n + 3$, ansatz divergence-to-ODE reduction and hypergeometric solution) and 7 (rank $3n + 4$, Euler-operator ODE characterization and general-$n$ 1D homotopy flux derivation) with $n = 1, 2, 3$ polynomial reductions.
- **Non-theorem prose boundaries**: Introductory physical motivation in Section 1, concluding remarks in Section 7, and descriptions of external Mathematica/Maple software packages (`LiePDE`, `InvariantsSymmetries.m`, `ConservationLawsMD.m`) are represented through the mathematical equations, prolongations, Euler/homotopy operators, and verified identities they compute.
- **Statement discrepancies**: Five minor typographical/branch discrepancies in Table 3 and Section 6.5 are documented in `## Formalization Notes`, accompanied by smooth global counterexamples in `Errata.lean` and amended theorems in `InvariantSolutions.lean`, `ConservationLaw6.lean`, `ConservationLaw7.lean`, and `ConservationLaw7Homotopy.lean`.

## Module Map

- [`Papers/arxiv_2409_15593.lean`](Papers/arxiv_2409_15593/) — Umbrella module re-exporting all submodules.
- [`Papers/arxiv_2409_15593/Basic.lean`](Papers/arxiv_2409_15593/Basic.lean) — Constitutive PDE system, eliminated scalar PDE, discrete and scaling symmetries ($\beta > 0 \leftrightarrow \beta = 1$), dilation weights, and global smooth solutions (Sections 1, 3, and 6.1).
- [`Papers/arxiv_2409_15593/JetProlongation.lean`](Papers/arxiv_2409_15593/JetProlongation.lean) — Second-order jet space `Jet2Coords`, total derivatives, prolongation coefficients, and `IsSecondProlongationSymmetry` (Section 2).
- [`Papers/arxiv_2409_15593/LieSymmetries.lean`](Papers/arxiv_2409_15593/LieSymmetries.lean) — Determining PDEs, five-function integration, separation for $n > 0$, 5D symmetry classification, and point transformation flows (Section 2).
- [`Papers/arxiv_2409_15593/OptimalSystem.lean`](Papers/arxiv_2409_15593/OptimalSystem.lean) — Commutator table, `SymmAlgebra`, operator-exponential adjoint action, and 1D optimal system $\{Y_1, \dots, Y_8\}$ (Section 3).
- [`Papers/arxiv_2409_15593/InvariantSolutions.lean`](Papers/arxiv_2409_15593/InvariantSolutions.lean) — Group-invariant reductions and closed-form solutions for $Y_1, Y_2, Y_3, Y_4, Y_5, Y_7, Y_8$ (Section 4 and Table 3).
- [`Papers/arxiv_2409_15593/TravelingWaves.lean`](Papers/arxiv_2409_15593/TravelingWaves.lean) — Traveling-wave reductions and solutions for $Y_6$ at arbitrary $n$ and $n = 1$ (Section 5 and Table 3).
- [`Papers/arxiv_2409_15593/ConservationLawsBase.lean`](Papers/arxiv_2409_15593/ConservationLawsBase.lean) — Conservation Laws 1–4, multipliers, rank uniformity, and Section 6.3 Euler and homotopy operators (Sections 6.2 and 6.3).
- [`Papers/arxiv_2409_15593/HypergeometricConservation.lean`](Papers/arxiv_2409_15593/HypergeometricConservation.lean) — Hypergeometric ODE identities, Conservation Law 5, three flux derivations, and integer/fractional-$n$ specializations (Sections 6.2 and 6.4).
- [`Papers/arxiv_2409_15593/ConservationLaw6.lean`](Papers/arxiv_2409_15593/ConservationLaw6.lean) — Higher-rank Conservation Law 6 (rank $2n + 3$), density ansatz divergence-to-ODE reduction, hypergeometric solution, and polynomial reductions for $n = 1, 2, 3$ (Section 6.5).
- [`Papers/arxiv_2409_15593/ConservationLaw7.lean`](Papers/arxiv_2409_15593/ConservationLaw7.lean) — Higher-rank Conservation Law 7 (rank $3n + 4$), Euler-operator ODE characterization, ODE solution, general-$n$ conservation law, and polynomial reductions for $n = 1, 2, 3$ (Section 6.5).
- [`Papers/arxiv_2409_15593/ConservationLaw7Homotopy.lean`](Papers/arxiv_2409_15593/ConservationLaw7Homotopy.lean) — 1D scaling-homotopy integral derivations of `consLaw7Flux` for arbitrary $n$ and at $n = 1$ (Section 6.5).
- [`Papers/arxiv_2409_15593/Errata.lean`](Papers/arxiv_2409_15593/Errata.lean) — Counterexamples on smooth global PDE solutions accompanying `## Formalization Notes`.
