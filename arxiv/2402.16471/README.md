# `arxiv-2402.16471`: Strong Coupling Yields Abrupt Synchronization Transitions in Coupled Oscillators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical phase-oscillator theory in:

> Jorge L. Ocampo-Espindola, István Z. Kiss, Christian Bick, Kyle C. A. Wedgwood,
> *"Strong coupling yields abrupt synchronization transitions in coupled oscillators"*,
> [`arXiv:2402.16471`](https://arxiv.org/abs/2402.16471),
> *Physical Review Research* 6:033328 (2024),
> DOI: [10.1103/PhysRevResearch.6.033328](https://doi.org/10.1103/PhysRevResearch.6.033328).

## Formalization Notes

All findings below refer to the compiled LaTeX source
`GoingStrong_FINAL.tex` (`arXiv:2402.16471`, published in
*Physical Review Research* 6:033328 (2024), DOI
[10.1103/PhysRevResearch.6.033328](https://doi.org/10.1103/PhysRevResearch.6.033328)). Each item
was identified while formalizing the statements and proofs in Lean 4 under standard Lean axioms and
is paired with a compiling counterexample and a repaired formalization.

---

### 1. Missing overall minus sign in phase-difference reduction `\eqref{eq:PhaseDiff}` (Eq. (4b))

- **Source location**: `GoingStrong_FINAL.tex`, Section 2.1, `\eqref{eq:PhaseDiff}`,
  lines 273–278 (specifically line 276).
- **Note**: Using $g(\phi) = \frac{1}{2}\sum_{m=1}^n a_m \sin(m\phi + \gamma_m)$ from line
  252, the trigonometric difference identity $\sin(A - B) - \sin(A + B) = -2\cos A \sin B$ gives
  $$g(-\psi + \alpha) - g(\psi + \alpha) = -\sum_{m=1}^n a_m \cos(m\alpha + \gamma_m)\sin(m\psi),$$
  so line 276 omits an overall minus sign relative to line 275 and the phase equations
  `\eqref{eq:PhaseOsc}` (lines 244–249) with $\psi := \theta_2 - \theta_1$.
- **Compiling counterexamples**:
  `Papers.arxiv_2402_16471.erratum_eq4_sign_disproof` and
  `Papers.arxiv_2402_16471.exists_erratum_eq4_sign_disproof` in [`PhaseModel.lean`](Papers/arxiv_2402_16471/PhaseModel.lean)
  evaluate both sides at $n = 1$, $a_1 = 1$, $\gamma_1 = 0$, $\alpha = 0$, $\psi = \pi/2$, where
  `phaseDiffField` equals $-1$ and `phaseDiffLitSum` equals $+1$.
- **Formalization**: `Papers.arxiv_2402_16471.phaseDiffField`,
  `Papers.arxiv_2402_16471.phaseDiffField_eq_neg_sum`, and
  `Papers.arxiv_2402_16471.hasDerivAt_phaseDiff_of_isPhaseOscillatorSol` in
  [`PhaseModel.lean`](Papers/arxiv_2402_16471/PhaseModel.lean).

---

### 2. Sign reversal in Taylor criticality coefficients `\eqref{eq:SyncBif}` / `\eqref{eq:SplayBif}` (Eqs. (5)–(6)) and Figure 1(d)

- **Source location**: `GoingStrong_FINAL.tex`, Section 2.2, lines 316–341
  (`\eqref{eq:SyncBif}` / `\eqref{eq:BifZero}` / `\eqref{eq:CritZero}` at lines 321–327 and
  `\eqref{eq:SplayBif}` / `\eqref{eq:CritPi}` at lines 334–340) and Figure 1(d) caption/text
  (lines 346–358, 405–413).
- **Note**: Carrying the omitted minus sign from `\eqref{eq:PhaseDiff}` (line 276) into the
  Taylor expansion at line 317 reverses the signs of the linear and cubic coefficients `litD1Zero`,
  `litD3Zero`, `litD1Pi`, and `litD3Pi` relative to the exact Taylor expansion of
  $\dot{\psi} = g(-\psi + \alpha) - g(\psi + \alpha)$. At the Figure 1(d) parameters ($r = 0.12$,
  $s = -0.12$, $\gamma_2 = 0.2$, $\gamma_3 = 0.5$), the dynamics described in lines 354–357 and
  411–412 (continuous/supercritical transition at $\psi = 0$, discontinuous/subcritical transition at
  $\psi = \pi$) hold for the **exact** coefficients (`critD3Zero < 0` and `critD3Pi > 0`), whereas
  evaluating the literal printed formulas (`\eqref{eq:CritZero}` and `\eqref{eq:CritPi}`) yields
  the opposite signs (`0 < litD3Zero` and `litD3Pi < 0`).
- **Compiling counterexamples**:
  `Papers.arxiv_2402_16471.erratum_fig1d_lit_sign_of_mem` and
  `Papers.arxiv_2402_16471.erratum_fig1d_lit_sign_disproof` in
  [`PerturbationAndErrata.lean`](Papers/arxiv_2402_16471/PerturbationAndErrata.lean) (together with `litD1Zero_eq_neg`,
  `litD3Zero_eq_neg`, `litD1Pi_eq_neg`, and `litD3Pi_eq_neg` in [`PhaseModel.lean`](Papers/arxiv_2402_16471/PhaseModel.lean)).
- **Formalization**: Exact Taylor coefficients `critD1Zero`, `critD3Zero`, `critD1Pi`, and
  `critD3Pi` verified via `deriv_phaseDiffField_zero`, `iteratedDeriv_three_phaseDiffField_zero`,
  `deriv_phaseDiffFieldPi_zero`, `iteratedDeriv_three_phaseDiffFieldPi_zero`,
  `phaseDiffField_taylor_zero`, and `phaseDiffFieldPi_taylor_zero` in
  [`SymmetryAndTaylor.lean`](Papers/arxiv_2402_16471/SymmetryAndTaylor.lean), recovering Figure 1(d) in
  `fig1d_distinct_criticality` ([`PerturbationAndErrata.lean`](Papers/arxiv_2402_16471/PerturbationAndErrata.lean)).

---

### 3. Omitted harmonic multipliers $m = 2, 3$ in first-order bifurcation-point shifts (Eqs. (7), (9), and $r = 0$ formula)

- **Source location**: `GoingStrong_FINAL.tex`, Section 2.2, lines 375, 387, and 397.
- **Note**: With $\alpha = \pi/2 - \beta$, $a_1 = 1$, $a_2 = r$, $a_3 = s$, $\gamma_1 = 0$,
  and $\gamma_3 = g_3$, expanding $\sum_{m=1}^3 (-1)^{m \cdot \mathbb{1}_{\psi=\pi}} m a_m
  \cos(m\alpha + \gamma_m)$ to first order in $(\beta, r, s, \gamma_3)$ uses
  $2r\cos(2\alpha + \gamma_2) \approx -2r$ and $3s\cos(3\alpha + \gamma_3) \approx 3s(\gamma_3 -
  3\beta)$, giving the first-order bifurcation shifts
  $$\beta_{\mathrm{corr}}^{(0)} = \frac{2r - 3s\gamma_3}{1 - 9s}, \qquad
    \beta_{\mathrm{corr}}^{(\pi)} = \frac{2r + 3s\gamma_3}{9s - 1}.$$
  Lines 375 and 387 omit the harmonic factors $m = 2, 3$ on $r, s$, printing
  $\tilde{\beta}^{(0)} = (r - s\gamma_3)/(1 - 3s)$ and $\tilde{\beta}^{(\pi)} = (r + s\gamma_3)/(3s - 1)$
  (and line 375 also reverses the sign on $a_1\gamma_1$, which vanishes under $\gamma_1 = 0$).
  Line 397 substitutes $\tilde{\beta}$ at $r = 0$ and inherits the omitted factor $3$ in the
  denominator ($3s - 1$ instead of $9s - 1$), simplifying to $26 \gamma_3 s / (3s - 1)$ instead of
  the repaired first-order formula $24 \gamma_3 s / (9s - 1)$. Consequently, evaluating the
  bifurcation condition at $\pi/2 - \tilde{\beta}$ leaves an $O(|r|)$ residual bounded below by
  $|r|/2$ for $|r| \le 1/3$.
- **Compiling counterexamples**:
  `Papers.arxiv_2402_16471.erratum_eq7_eq9_linear_residual_bound` and
  `Papers.arxiv_2402_16471.erratum_eq7_eq9_linearization_disproof` in
  [`PerturbationAndErrata.lean`](Papers/arxiv_2402_16471/PerturbationAndErrata.lean).
- **Formalization**: `corrApproxBetaZero`, `corrApproxBetaPi`, and `corrApproxCritZeroR0`,
  with quadratic remainder estimates `critD1Zero_corrApproxBetaZero_remainder` and
  `critD1Pi_corrApproxBetaPi_remainder` and exact $r = 0$ root identity
  `critD3Zero_eq_of_r_zero_root` in [`PerturbationAndErrata.lean`](Papers/arxiv_2402_16471/PerturbationAndErrata.lean).

---

### 4. First-order criticality coefficient `9r` vs. `8r` (Eqs. (8) and (10))

- **Source location**: `GoingStrong_FINAL.tex`, Section 2.2, lines 380–381 and 391.
- **Note**: In the cubic coefficient $6 D_{3,\mathrm{lit}}(0;\alpha) = -\cos\alpha -
  8r\cos(2\alpha + \gamma_2) - 27s\cos(3\alpha + \gamma_3)$, the second-harmonic amplitude
  factor is $2^3 r = 8r$ (not $3^2 r = 9r$ printed at lines 380–381 and 391, and line 380 likewise
  reverses the sign of $a_1\gamma_1$ before setting $\gamma_1 = 0$). Along $s = \gamma_2 = \gamma_3 = 0$
  at the first-order root $\beta = 2r$, $6 D_{3,\mathrm{lit}}(0; \pi/2 - 2r) = -\sin(2r) + 8r\cos(4r)$
  has $r$-derivative $6$ at $r = 0$, whereas the printed formulas give slope $8$ (differing from both
  the exact evaluation and the repaired linear approximation $6r$ by at least $|r|$ for $|r| \le 1/10$).
- **Compiling counterexamples**:
  `Papers.arxiv_2402_16471.erratum_eq8_cubic_vs_linear_mismatch` and
  `Papers.arxiv_2402_16471.erratum_eq8_eq10_crit_disproof` in
  [`PerturbationAndErrata.lean`](Papers/arxiv_2402_16471/PerturbationAndErrata.lean).
- **Formalization**: `corrApproxCritZero` and `corrApproxCritPi`, together with quadratic
  remainder bounds `litD3Zero_corrApproxCritZero_remainder` and
  `litD3Pi_corrApproxCritPi_remainder` in [`PerturbationAndErrata.lean`](Papers/arxiv_2402_16471/PerturbationAndErrata.lean).

---

### 5. Sign reversal in complex exponential representation `\eqref{eq:HMM}` (Eq. (11b))

- **Source location**: `GoingStrong_FINAL.tex`, Section 4, `\eqref{eq:HMM}`, lines
  670–678 (specifically lines 674–675).
- **Note**: Line 672–673 defines the 2-harmonic Hansel--Mato--Meunier (HMM) coupling
  function $g(\theta) = \sin(\theta - \tau) - r\sin(2(\theta - \tau))$. Evaluating lines 674–675,
  $$-\frac{i}{2}e^{i\tau}e^{-i\theta} + \frac{ir}{2}e^{2i\tau}e^{-2i\theta} + \mathrm{cc.}
  = 2\operatorname{Re}\!\left(-\frac{i}{2}e^{-i(\theta-\tau)} + \frac{ir}{2}e^{-2i(\theta-\tau)}\right)
  = -\sin(\theta - \tau) + r\sin(2(\theta - \tau)),$$
  yields $-g(\theta)$ rather than $+g(\theta)$ (matching $+g(\theta)$ requires opposite signs on
  those two terms, or $e^{i(\theta - \tau)}$ in place of $e^{i(\tau - \theta)}$).
- **Compiling counterexamples**:
  `Papers.arxiv_2402_16471.erratum_eq11_complex_identity_disproof` and
  `Papers.arxiv_2402_16471.erratum_eq11_complex_identity_disproof_half` (at the paper's
  Section 4 parameter $r = 1/2$, line 681) in [`PhaseModel.lean`](Papers/arxiv_2402_16471/PhaseModel.lean).
- **Formalized relation**: `hmmLitComplexRHS_eq_neg_hmmCoupling` in
  [`PhaseModel.lean`](Papers/arxiv_2402_16471/PhaseModel.lean), with Section 4 symmetry deductions (`hmmAmps`,
  `hmm_identical_criticality`, `hmm_identical_criticality_of_abs_le_half` in
  [`SymmetryAndTaylor.lean`](Papers/arxiv_2402_16471/SymmetryAndTaylor.lean)) and phase-difference realization
  (`hmm_arbitrary_phase_diff_realized` in [`HMMAnalysis.lean`](Papers/arxiv_2402_16471/HMMAnalysis.lean)) established
  directly on the intended trigonometric coupling `hmmCoupling`.

---

### 6. Omitted parameter hypotheses in two-harmonic connecting branch (`GoingStrong_FINAL.tex:287`)

- **Source location**: `GoingStrong_FINAL.tex`, Section 2.1, line 287.
- **Note**: Line 287 states unconditionally that whenever the second harmonic is nonzero,
  there is a nondegenerate branch of equilibria around $\alpha = \pi/2$ connecting $\psi = 0$ and
  $\psi = \pi$ whose endpoint bifurcations are either both supercritical or both subcritical. This
  relies on the implicit zero-phase-shift convention $\gamma_2 = 0$ of the cited source
  (`[Rusin2010]`) or small second-harmonic amplitude with $\cos\gamma_2 \neq 0$:
  1. At $(r, \gamma_2) = (1, \pi/2)$, $\alpha = \pi/2$ is a degenerate vertical equilibrium branch
     for all $\psi \in \mathbb{R}$ with `critD3Zero = critD3Pi = 0`.
  2. Even when $\cos\gamma_2 \neq 0$, at $(r, \gamma_2) = (1, \pi/2 - 1/10)$ there exist
     bifurcation points $\alpha_0, \alpha_\pi \in (\pi/2, \pi/2 + 1/10)$ satisfying
     `HasSubcriticalInPhase` and `HasSupercriticalAntiPhase` (opposite criticalities).
- **Compiling counterexamples**:
  `Papers.arxiv_2402_16471.erratum_twoHarmonic_vertical_at_pi_div_two` and
  `Papers.arxiv_2402_16471.erratum_twoHarmonic_opposite_criticality` in
  [`TwoHarmonicGeneralBranch.lean`](Papers/arxiv_2402_16471/TwoHarmonicGeneralBranch.lean).
- **Formalized repairs**: Under $\gamma_2 = 0$ and arbitrary $r \neq 0$, `twoHarmonicBranch` and
  `twoHarmonic_connecting_branch_gamma_zero` in [`TwoHarmonicBranch.lean`](Papers/arxiv_2402_16471/TwoHarmonicBranch.lean)
  construct the explicit $C^\infty$ strictly monotone nondegenerate branch connecting $\psi = 0$ to
  $\psi = \pi$ with shared criticality; for arbitrary $\cos\gamma_2 \neq 0$ and $0 < |r| \le
  |\cos\gamma_2|/16$, `twoHarmonic_connecting_branch_small` in
  [`TwoHarmonicGeneralBranch.lean`](Papers/arxiv_2402_16471/TwoHarmonicGeneralBranch.lean) establishes existence of a
  continuous nondegenerate connecting branch with shared endpoint criticality.

---

### 7. Subcritical pitchforks and bistability in the $r = 1/2$ HMM system (`GoingStrong_FINAL.tex:695-697`)

- **Source location**: `GoingStrong_FINAL.tex`, Section 4, lines 695–697 (under Eq.
  (11a) at lines 672–673, $r = 0.5$ at line 681, and Eq. (4) at lines 684–686).
- **Note**: Lines 695–697 assert that the pitchfork bifurcations of the in-phase and
  anti-phase synchronized solutions for `\eqref{eq:HMM}` at $r = 0.5$ are both supercritical and
  hence the system exhibits no bistability. Evaluating the exact phase-difference ODE `\eqref{eq:PhaseDiff}`
  (`phaseDiffField`) for `hmmCoupling (1/2) τ` (`a₁ = 2, a₂ = -1, γ = 0` via
  `hmmCoupling_eq_couplingFn_hmmAmps` and `isPhaseOscillatorSol_hmm_iff`) yields the opposite
  criticality and bistability between $\psi = 0$ and $\psi = \pi$:
  - the unique in-phase bifurcation in $(0, \pi)$ is at $\alpha_0 = 2\pi/3$ with
    `critD3Zero = +1/2 > 0` (`HasSubcriticalInPhase`, and no supercritical in-phase pitchfork
    exists in $(0, \pi)$);
  - the unique anti-phase bifurcation in $(0, \pi)$ is at $\alpha_\pi = \pi/3$ with
    `critD3Pi = +1/2 > 0` (`HasSubcriticalAntiPhase`, and no supercritical anti-phase pitchfork
    exists in $(0, \pi)$);
  - for all $\alpha \in (\pi/3, 2\pi/3)$ (and delayed parameter $\tau = -\alpha$), both
    `critD1Zero < 0` and `critD1Pi < 0` (at $\pi/2$, both eigenvalues equal $-2$ and $\psi = \pi/2$
    is an unstable intermediate equilibrium), so $\psi = 0$ and $\psi = \pi$ are simultaneously
    linearly stable.
  Supercriticality and absence of bistability hold instead either for $r \in [-1/2, 0)$ (e.g.,
  $r = -1/2$, opposite sign of the second harmonic in Eq. (11a)) or under the sign-reversed coupling
  `-hmmCoupling (1/2)` matching `hmmLitComplexRHS` in Eq. (11b) (Note 5) and literal Eq. (4b)
  (Note 1).
- **Compiling counterexample**:
  `Papers.arxiv_2402_16471.erratum_hmm_half_subcritical_and_bistable` in
  [`HMMAnalysis.lean`](Papers/arxiv_2402_16471/HMMAnalysis.lean).
- **Formalized repairs**: `hmm_neg_half_to_zero_supercritical_and_no_bistability` ($r \in [-1/2, 0)$),
  `hmm_neg_half_supercritical_and_no_bistability` ($r = -1/2$ at $\pi/3, 2\pi/3$), and
  `hmm_lit_neg_coupling_supercritical_and_no_bistability` (`-hmmCoupling (1/2)`) in
  [`HMMAnalysis.lean`](Papers/arxiv_2402_16471/HMMAnalysis.lean).

## Source & Attribution

- **Title**: *Strong coupling yields abrupt synchronization transitions in coupled oscillators*
- **Author(s)**: Jorge L. Ocampo-Espindola, István Z. Kiss, Christian Bick, Kyle C. A. Wedgwood
- **Copyright**: Copyright © 2024 Jorge L. Ocampo-Espindola, István Z. Kiss, Christian Bick, Kyle C. A. Wedgwood (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.16471 (`arXiv:2402.16471v1`); DOI: https://doi.org/10.1103/PhysRevResearch.6.033328; Physical Review Research 6:033328, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical definitions, identities, symmetries, Taylor expansions, bifurcation and stability
theorems, and open-set distinct-criticality existence results in Section 2
(`GoingStrong_FINAL.tex:223-415`) together with the 2-harmonic Hansel--Mato--Meunier (HMM)
phase-reduction link in Section 4 (`GoingStrong_FINAL.tex:668-697`) are formalized inside
`namespace Papers.arxiv_2402_16471` and proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero
open-conjecture assumptions.

Seven sign, coefficient, and omitted-hypothesis discrepancies in the printed source
statements—together with their repaired expressions and explicit compiling counterexamples—are
documented in `## Formalization Notes`. In addition, `GoingStrong_FINAL.tex:252` prints the dummy
summation index as $a_j$ instead of $a_m$ in the definition of $g(\phi)$ (`couplingFn`). Section 3
(coupled nickel electrochemistry experiments, `\eqref{eq:exp_feedback}`) and Section 4.1 /
Appendix A (`DDE-BIFTOOL` numerical continuation of the coupled Brusselator delay system
`\eqref{eq:bruss}`) report experimental and numerical observations without analytical proofs.

*(Note on equation numbering: `GoingStrong_FINAL.tex` includes an intermediate displayed Taylor
expansion at line 316 and experimental/Brusselator equations in Sections 3–4 before `\eqref{eq:HMM}`
at line 670; in the Lean docstrings and `## Formalization Notes`, references to Eqs. (4)–(10) and
Eq. (11) match the Section 2 displays (`\eqref{eq:PhaseDiff}`, `\eqref{eq:SyncBif}`,
`\eqref{eq:SplayBif}`, lines 375–391) and `\eqref{eq:HMM}`, always paired with exact `.tex` line
numbers.)*

## Shared Mathematical Carriers

Definitions and theorems are built on canonical upstream carriers:

- Finite-dimensional Euclidean state spaces: `EuclideanSpace ℝ (Fin N)` (`Mathlib.Analysis.InnerProductSpace.PiL2`) for the delay-coupled pair (`IsDelayCoupledPairSol`)
- Phase circle and periodic lifts: `AddCircle (2 * Real.pi)` (`Mathlib.Topology.Instances.AddCircle.Defs`) and `Function.Periodic.lift` (`Mathlib.Algebra.Ring.Periodic`) for $\mathbb{T} = \mathbb{R}/2\pi\mathbb{Z}$, `inPhaseManifold`, `antiPhaseManifold`, `couplingFnCircle`, and `phaseDiffFieldCircle`
- Coupled-oscillator synchronization: `Dynamics.IsSynchronized` (`PaperLib.Dynamics.CoupledOscillator.PhaseConfig`) bridged via `mem_inPhaseManifold_iff_isSynchronized`
- Pitchfork bifurcation normal form: `Bifurcation.IsBifurcationPoint`, `Bifurcation.IsBifurcationPointAlong`, `Bifurcation.exists_pitchfork_supercritical`, `Bifurcation.exists_pitchfork_subcritical`, `Bifurcation.exists_secondary_branch_of_dividedSlope`, and `Bifurcation.deriv_deriv_secondary_branch_of_pitchfork` (`PaperLib.Analysis.Bifurcation.Basic`, `PaperLib.Analysis.Bifurcation.ScalarNormalForm`)
- Standard calculus and trigonometry: `HasDerivAt`, `ContDiff`, `iteratedDeriv`, `Real.sin`, `Real.cos`, `Real.arcsin`, `Complex.exp`

## Module Map

All declarations live in `namespace Papers.arxiv_2402_16471` and are re-exported by
[`Papers/arxiv_2402_16471.lean`](Papers/arxiv_2402_16471/):

| Module | Source Coverage | Key Formalized Contents |
|:--- |:--- |:--- |
| [`PhaseModel.lean`](Papers/arxiv_2402_16471/PhaseModel.lean) | Sec. 2 (`\eqref{eq:NonlinOsc}`–`\eqref{eq:SplayBif}`), Sec. 4 (`\eqref{eq:HMM}`) | `IsDelayCoupledPairSol`, `couplingFn`, `couplingFnCircle`, `IsPhaseOscillatorSol` (swap & shift symmetries, `inPhaseManifold`, `antiPhaseManifold`), `phaseDiffField`, `phaseDiffField_eq_neg_sum`, `critD1Zero`/`critD3Zero`/`critD1Pi`/`critD3Pi`, `hmmCoupling`, `erratum_eq4_sign_disproof`, `erratum_eq11_complex_identity_disproof` |
| [`SymmetryAndTaylor.lean`](Papers/arxiv_2402_16471/SymmetryAndTaylor.lean) | Sec. 2 (L283–286, L299–341), Sec. 4 (L684–690) | `phaseDiffField_single_harmonic_vertical`, `phaseDiffField_pi_sub`, `identical_criticality_of_gamma_zero`, `hmm_identical_criticality_of_abs_le_half`, `phaseDiffField_contDiff`, `deriv_phaseDiffField_zero`, `iteratedDeriv_three_phaseDiffField_zero`, `phaseDiffField_taylor_zero`, `phaseDiffFieldPi_taylor_zero`, `pitchfork_at_zero_of_transverse`, `pitchfork_at_pi_of_transverse` |
| [`PerturbationAndErrata.lean`](Papers/arxiv_2402_16471/PerturbationAndErrata.lean) | Sec. 2 (L344–399, L405–413) | `threeHarmonicAmps`, `threeHarmonicShifts`, `corrApproxBetaZero`/`corrApproxCritZero`/`corrApproxBetaPi`/`corrApproxCritPi`/`corrApproxCritZeroR0` with quadratic remainder bounds, `critD3Zero_eq_of_r_zero_root`, `fig1d_distinct_criticality`, `erratum_eq7_eq9_linearization_disproof`, `erratum_eq8_eq10_crit_disproof`, `erratum_fig1d_lit_sign_disproof` |
| [`DistinctCriticality.lean`](Papers/arxiv_2402_16471/DistinctCriticality.lean) | Sec. 2 (L271–280, L329–341, L394–403) | `HasSupercriticalInPhase`, `HasSubcriticalInPhase`, `HasSupercriticalAntiPhase`, `HasSubcriticalAntiPhase` (+ pitchfork bridges), `exists_distinct_criticality_r_zero`, `exists_open_ball_criticality_persistence`, `fig1d_open_distinct_criticality`, `exists_open_distinct_criticality_three`, `exists_open_distinct_criticality`, `isPhaseOscillatorSol_of_phaseDiffField_eq_zero`, `pitchfork_outOfPhase_solutions_zero` |
| [`TwoHarmonicBranch.lean`](Papers/arxiv_2402_16471/TwoHarmonicBranch.lean) | Sec. 2 (L271–280, L287, L333–341) | `pitchfork_outOfPhase_solutions_pi`, `twoHarmonicBranch`, `twoHarmonicBranch_contDiff`, `twoHarmonicBranch_strictMonoOn`, `twoHarmonicBranch_strictAntiOn`, `deriv_alpha_phaseDiffField_twoHarmonicBranch`, `deriv_psi_phaseDiffField_twoHarmonicBranch`, `twoHarmonic_connecting_branch_gamma_zero` |
| [`TwoHarmonicGeneralBranch.lean`](Papers/arxiv_2402_16471/TwoHarmonicGeneralBranch.lean) | Sec. 2 (L287) | `twoHarmonic_connecting_branch_small`, `erratum_twoHarmonic_vertical_at_pi_div_two`, `erratum_twoHarmonic_opposite_criticality` |
| [`HMMAnalysis.lean`](Papers/arxiv_2402_16471/HMMAnalysis.lean) | Sec. 4 (L693–697) | `isPhaseOscillatorSol_hmm_iff`, `hmm_arbitrary_phase_diff_realized`, `erratum_hmm_half_subcritical_and_bistable`, `hmm_neg_half_to_zero_supercritical_and_no_bistability`, `hmm_neg_half_supercritical_and_no_bistability`, `hmm_lit_neg_coupling_supercritical_and_no_bistability` |

## Build & Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2402_16471'
```
