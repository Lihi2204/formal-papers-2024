# Method of Lie Symmetry for Analytical Solutions, Periodicity and Attractivity of a Family of Tenth-Order Difference Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Mensah Folly-Gbetoula and Kwassi Anani**, *"Method of Lie Symmetry for analytical solutions, periodicity and attractivity of a family of tenth-order difference equations"*, `arXiv:2409.19244v1` (https://arxiv.org/abs/2409.19244).

## Formalization Notes

The items below record compiled-source statement discrepancies encountered while formalizing `Article__Folly_Anani_3.tex` (`arXiv:2409.19244v1`), together with their Lean 4 counterexamples and amended statements inside `namespace Papers.arxiv_2409_19244`.

### 1. Constant Term $+\beta_n$ in the General Solution of ODE (12) (Section 2)

- **Compiled source (`arXiv:2409.19244v1`, Section 2, Eqs. (11)–(13))**: After differentiating the reduced symmetry relation to obtain the second-order ordinary differential equation
  $$\frac{d}{dx_n}\left(-Q'(n, x_n) + \frac{2}{x_n} Q(n, x_n)\right) = 0 \qquad (12),$$
  Eq. (13) writes the general solution as $Q(n, x_n) = \gamma_n x_n^2 + \alpha_n x_n + \beta_n$ (and Eq. (11) also prints $\alpha_n$ on every term prior to introducing $\alpha_n$).
- **Note**: Integrating the second-order linear ODE (12) on $(0, \infty)$ or $(-\infty, 0)$ introduces only two constants of integration ($Q(n, x) = \gamma_n x^2 + \alpha_n x$). Adding a nonzero constant term $\beta_n \neq 0$ gives $-Q'(x) + \frac{2}{x} Q(x) = \alpha_n + \frac{2\beta_n}{x}$, whose derivative at any $x \neq 0$ is $-\frac{2\beta_n}{x^2} \neq 0$. (Substituting the three-parameter quadratic ansatz directly into the linearized symmetry condition (7) nonetheless forces $\gamma_n = \beta_n = 0$.)
- **Lean counterexample**: `Papers.arxiv_2409_19244.ode_f1_const_term_ne_zero` (`Papers/arxiv_2409_19244/LieSymmetry.lean`).
- **Amended statements**: `Papers.arxiv_2409_19244.ode_f1_solution_on` and `Papers.arxiv_2409_19244.annihilatorOp_symmetry_ode_f1` (proving $Q(n, x) = \gamma_n x^2 + \alpha_n x$ on $(0, \infty)$ and $(-\infty, 0)$), together with `Papers.arxiv_2409_19244.quadAnsatz_lsc_iff` (confirming $\gamma_n = \beta_n = 0$ on the full three-parameter quadratic ansatz) and `annihilatorOp_symmetry_eq_zero` / `annihilatorOp_symmetry_eq_zero_scaled` for Eq. (11).

### 2. Canonical-Coordinate Sum $\tilde{F}_n$ and Sign of $e^{-\tilde{F}_n}$ (Section 2)

- **Compiled source (`arXiv:2409.19244v1`, Section 2, between Eqs. (19) and (20))**: The text defines
  $$\tilde{F}_n = S_n \alpha_n + S_{n+2}\alpha_{n+4} + S_{n+6}\alpha_{n+6} + S_{n+8}\alpha_{n+8}$$
  and $F_n = e^{-\tilde{F}_n}$, and deduces $\tilde{F}_n = \ln(x_n x_{n+2} x_{n+4} x_{n+6} x_{n+8})$ and $F_n = (x_n x_{n+2} x_{n+4} x_{n+6} x_{n+8})^{-1}$.
- **Note**: The displayed expression for $\tilde{F}_n$ contains only four terms and pairs $S_{n+2}$ with $\alpha_{n+4}$, omitting $S_{n+2}\alpha_{n+2} + S_{n+4}\alpha_{n+4}$; for a positive global trajectory with $x_4 = e$ and $x_0 = x_2 = x_6 = x_8 = 1$, the displayed four-term sum vanishes whereas $\ln(x_0 x_2 x_4 x_6 x_8) = 1$. In addition, since $S_m \alpha_m = \ln|x_m|$ (Eq. (19)), the five-term sum $\sum_{j=0}^4 S_{n+2j}\alpha_{n+2j}$ equals $\ln|x_n x_{n+2} x_{n+4} x_{n+6} x_{n+8}|$, so $e^{-\mathrm{Re}\,\tilde{F}_n} = |F_n|$, which equals $F_n$ when the five-factor lag product is positive and $-F_n$ when it is negative (while the algebraic invariant $F_n = (x_n x_{n+2} x_{n+4} x_{n+6} x_{n+8})^{-1}$ in Eq. (20) and its step-2 recurrence in Eq. (21) hold for all nonzero real sequences).
- **Lean counterexamples**: `Papers.arxiv_2409_19244.printed_tildeF_ne_log_fiveLagProd` and `Papers.arxiv_2409_19244.exp_neg_re_canonicalCoordSum_ne_invFiveProd_of_neg` (`Papers/arxiv_2409_19244/SymmetryBasis.lean`).
- **Amended statements**: `Papers.arxiv_2409_19244.canonicalCoordSum`, `Papers.arxiv_2409_19244.canonicalCoordSum_eq_log`, `Papers.arxiv_2409_19244.exp_neg_re_canonicalCoordSum_eq_invFiveProd` (positive lag product), and `Papers.arxiv_2409_19244.exp_neg_re_canonicalCoordSum_eq_abs_invFiveProd` (general nonzero factors).

### 3. Uniqueness of the Equilibrium Point $\bar{x} = 0$ in Theorem 5 (Section 4)

- **Compiled source (`arXiv:2409.19244v1`, Section 4, Theorem 5)**: For
  $$x_{n+10} = \frac{x_n}{1 + B x_n x_{n+2} x_{n+4} x_{n+6} x_{n+8}},$$
  Theorem 5 states that "the only equilibrium point $\bar{x} = 0$ is non-hyperbolic," without repeating the condition $B \neq 0$ stated in Theorems 1–4.
- **Note**: Non-hyperbolicity of $\bar{x} = 0$ holds for every $B \in \mathbb{R}$ (with characteristic polynomial $\lambda^{10} - 1$), whereas uniqueness of the equilibrium point fails when $B = 0$: at $B = 0$ the recurrence reduces to $x_{n+10} = x_n$, so every constant state $(c, \dots, c) \in \mathbb{R}^{10}$ (in particular $(1, \dots, 1) \neq 0$) is a fixed point.
- **Lean counterexample**: `Papers.arxiv_2409_19244.constTenthOp_one_zero_exists_nonzero_fixedPt` (`Papers/arxiv_2409_19244/PeriodicityStability.lean`).
- **Amended statements**: `Papers.arxiv_2409_19244.constTenthOp_one_zero_isNonHyperbolicFixedPt` (non-hyperbolicity of $0$ for all $B \in \mathbb{R}$) and `Papers.arxiv_2409_19244.constTenthOp_one_fixedPt_iff_eq_zero` / `constTenthOp_one_const_fixedPt_iff` (uniqueness of $\bar{x} = 0$ under $hB : B \neq 0$).

## Source & Attribution

- **Title**: *Method of Lie Symmetry for analytical solutions, periodicity and attractivity of a family of tenth-order difference equations*
- **Author(s)**: Mensah Folly-Gbetoula, Kwassi Anani
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2409.19244 (`arXiv:2409.19244` / `arXiv:2409.19244v1`); arXiv math.DS (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, Lie symmetry reduction step, closed-form analytical solution formula, literature specialization, periodicity theorem, concrete numerical orbit from Figures 1–5, and local stability / non-hyperbolicity theorem in `arXiv:2409.19244v1` is formalized inside `namespace Papers.arxiv_2409_19244`.

Autonomous delay trajectories, periodic orbits, minimal periods, Frobenius companion linearizations, and discrete-time local asymptotic stability are stated directly on canonical shared carriers from `PaperLib.Dynamics.DifferenceEquation.{MonotoneDelay,Stability,Linearization}` (`Dynamics.IsDelaySolution`, `Dynamics.delayOrbit`, `Dynamics.delayStep`, and `Dynamics.IsDiscreteLocallyAsymptoticallyStable`), while spectral hyperbolicity and non-hyperbolicity predicates (`IsHyperbolicFixedPt`, `IsNonHyperbolicFixedPt`) are formalized in `Papers/arxiv_2409_19244/Hyperbolicity.lean`. Both the shifted and unshifted tenth-order recurrences carry canonical recursive solution constructors (`genTenthOrbit`, `unshiftedTenthSeq`) with existence-and-uniqueness theorems (`existsUnique_isShiftedTenthSol`, `existsUnique_isUnshiftedTenthSol`), and constant-coefficient non-vanishing denominator conditions are characterized directly in terms of initial five-factor products via `constAffineFactor` (`constTenthSol_denom_forall_iff`, `unshiftedConstSol_denom_forall_iff`); statement discrepancies in the compiled preprint are documented with counterexamples in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`Article__Folly_Anani_3.tex`) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 1 (Eqs. (1)–(2)), Subsection 1.1 (Definition 1.1), Section 2 (Eq. (8)) | `Papers/arxiv_2409_19244/Basic.lean` | Forward shift `forwardShift`, five-factor lag products `fiveLagProd` / `fiveLagProdInt`, autonomous step map `constTenthOp`, non-autonomous recurrences `IsShiftedTenthSol` and `IsUnshiftedTenthSol`, canonical constructors `genTenthOrbit` and `unshiftedTenthSeq`, existence-and-uniqueness theorems `existsUnique_isShiftedTenthSol` and `existsUnique_isUnshiftedTenthSol`, and shift equivalences |
| Subsection 1.1 (Eqs. (3), (6), (7)), Section 2 (Eqs. (9)–(15)) | `Papers/arxiv_2409_19244/LieSymmetry.lean` | Rational step function `ratTenthRhs` and slot derivatives, symmetry generator `tenthSymmetryAction`, `LinearizedSymmetryCondition`, annihilator `annihilatorOp` and reduced identity `annihilatorOp_symmetry_eq_zero`, ODE solution `ode_f1_solution_on`, and quadratic-ansatz characterization `quadAnsatz_lsc_iff` |
| Section 2 (Eqs. (16)–(17), canonical coordinate $S_n$, Eq. (20)) | `Papers/arxiv_2409_19244/SymmetryBasis.lean` | Tenth-root-of-unity symmetry coefficients `rootSymCoeff`, `rootSym_satisfies_LSC`, 8-dimensional solution subspace `symCoeffSubspace` and basis `rootSymCoeffBasis`, canonical coordinate `canonicalCoord`, `canonicalCoordSum`, and bridges to `invFiveProd` |
| Section 2 (Eqs. (20)–(25)) | `Papers/arxiv_2409_19244/InvariantReduction.lean` | Reciprocal invariant `invFiveProd`, step-2 linear recurrence `invFiveProd_add_two`, even/odd closed form `invFiveProd_even_odd_formula`, telescoping product `shiftedTenthSol_eq_prod_invFiveProd`, and general non-autonomous closed forms `shiftedTenthSol_closedForm` and `shiftedTenthSol_closedForm_div` |
| Section 3 (Eqs. (26)–(28)), Subsections 3.1 (Eq. (30)) & 3.2 (Eqs. (31)–(35), 3.2.1–3.2.4) | `Papers/arxiv_2409_19244/ConstantCoefficients.lean` | Affine denominator factor `constAffineFactor` and initial-value non-vanishing characterizations (`constTenthSol_denom_*`, `unshiftedConstSol_denom_*`), constant-coefficient closed forms `constTenthSol_closedForm_sum`, `constTenthSol_eq_prod_one` / `_ne_one`, explicit $A = -1$ parity cases `constTenthSol_neg_one_cases` and `constTenthSol_neg_one_k01`–`k89`, initial-value-only reversed-shift formulas `unshiftedConstSol_*`, direct `unshiftedTenthSeq_const_eq_prod_*` formulas, and Sanbo–Elsayed cases `sanboElsayed_*` with concrete witnesses |
| Section 4 (Theorems 5–6 background) | `Papers/arxiv_2409_19244/Hyperbolicity.lean` | Spectral hyperbolicity predicates `IsHyperbolicFixedPt` and `IsNonHyperbolicFixedPt`, characteristic-polynomial characterizations, and `Dynamics.delayStep` hyperbolicity/non-hyperbolicity criteria |
| Section 4 (Theorems 1–6, Figures 1–5) | `Papers/arxiv_2409_19244/PeriodicityStability.lean` | Period-20, 10, 5, and 1 theorems and minimal-period criteria (`constTenthSol_*`), verified initial-value examples (`fig1*`–`fig5*`), non-hyperbolicity and repaired uniqueness of $\bar{x} = 0$ for $A = 1$ (`constTenthOp_one_*`), local asymptotic stability of $\bar{x} = 0$ for $\lvert A\rvert > 1$ (`constTenthOp_zero_isDiscreteLocallyAsymptoticallyStable`), and non-hyperbolicity of nonzero equilibria (`constTenthOp_nonzero_*`) |
