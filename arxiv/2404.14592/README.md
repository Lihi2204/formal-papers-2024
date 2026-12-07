# High-order Accurate Implicit-Explicit Time-Stepping Schemes for Wave Equations on Overset Grids

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, spatial and temporal discretizations,
first-step derivations, and von Neumann, GKS normal-mode, and companion-matrix stability theory in
`arXiv:2404.14592v1`.

## Source & Attribution

- **Title**: *High-order Accurate Implicit-Explicit Time-Stepping Schemes for Wave Equations on Overset Grids*
- **Author(s)**: Allison M. Carson, Jeffrey W. Banks, William D. Henshaw, Donald W. Schwendeman
- **Copyright**: Copyright © 2024 Allison M. Carson, Jeffrey W. Banks, William D. Henshaw, Donald W. Schwendeman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.14592 (`arXiv:2404.14592v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, lemmas, theorems, and algebraic/asymptotic derivations in
Sections 2–7.1 and Appendix A of `arXiv:2404.14592v1` are formalized inside
`namespace Papers.arxiv_2404_14592` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no custom axioms, no external megatheorems, and no
conditional conjecture hypotheses:

- **Section 2 (`modifiedEquationSchemes.tex`)**: Three-level modified equation (ME) time-stepping
  schemes for the second-order wave equation, second- and fourth-order accuracy parameter
  characterizations (`SatisfiesME2Accuracy`, `SatisfiesME4Accuracy`), time-reversal symmetry, and
  Taylor truncation error asymptotics.
- **Section 3 & Appendix A.1–A.2 (`modifiedEquationSchemes.tex`, `stabilityProofs.tex`)**:
  Compact $p$-th order spatial wave operators (`compactWaveOp`, `periodicWaveOp`) on arbitrary
  spatial dimension $n_d$ periodic Cartesian grids $[0, 2\pi]^{n_d}$, discrete Fourier mode
  diagonalization, Definition 1 (`IsPeriodicWaveStable`), Theorem 1 (`ime2_unconditionally_stable`,
  plus converse necessity of $\alpha_2 \ge 1/4$), Theorem 2 (`ime4_unconditionally_stable`), and
  explicit CFL-one stability of `EME2` and `EME4`.
- **Section 4 & Appendix A.3–A.4 (`modifiedEquationSchemes.tex`, `stabilityProofs.tex`)**:
  Upwind dissipation operators (`upwindDissOp`, `periodicUpwindOp`), monolithic implicit upwind
  schemes (`SatisfiesIMEUW`) and Theorem 3 (`ime2_uw_unconditionally_stable`,
  `ime4_uw_unconditionally_stable`, `ime_uw_unconditionally_stable`), multi-stage
  implicit-predictor explicit-corrector upwind schemes (`SatisfiesIMEUWPC`), closed-form stage
  compression via $\mathbf{R}_p^{n_u}$, and Theorem 4 (`ime_uw_pc_stable`) for both explicit and
  implicit predictors of orders $p = 2, 4$ and arbitrary stage counts $n_u$.
- **Section 5 & Appendix A.5 (`implicitExplicitPartitionedSchemes.tex`, `oversetGrid1dCartoon.tex`,
  `stabilityProofs.tex`)**: Three-stage spatially partitioned implicit-explicit (`SPIE`)
  formulation across explicit and implicit component grids, the one-dimensional infinite-domain
  overlapping grid model (`SatisfiesOversetSPIE2`), Lemma 5.1 (`gks_lemma_ime2`), and Theorem 5
  (`gks_spie_no_unstable_modes`) establishing the absence of unstable GKS normal modes with
  $|a| > 1$ for $0 < c \Delta t / h < 1$ and $\alpha_2 \ge 0$.
- **Sections 6 & 7.1 (`oversetGrids.tex`, `implicitFirstStep.tex`, `matrixStability.tex`)**:
  Curvilinear parameter-space upwind dissipation (`curvilinearUpwindDissOp`) and its reduction to
  Cartesian grids; implicit operators $A_2$ and $A_4$, their bijectivity and unique solvability on
  periodic grids, and second- and fourth-order ghost-step elimination for the implicit first
  time-step; and multi-stage matrix predictor-corrector compression together with the $2 \times 2$
  block-companion linearization of the quadratic eigenvalue problem.

Empirical grid-sampling stability sweeps (Section 7.2) and two-/three-dimensional numerical
benchmark simulations and convergence tables (Section 8) are computational experiments rather than
mathematical theorems and are outside the formalization scope.

## Formalization Notes

- **Sign convention in the partitioned SPIE upwind dissipation stage (`spieUpwindStep`)**: In
  Section 5.1, Eq. (28c) prints $+ \nu_p \Delta t^2 \mathbf{Q}_p [\dots]$ in the explicit upwind
  dissipation stage, whereas the corresponding upwind predictor-corrector dissipation stages in
  Eqs. (21b) and (24b) carry a minus sign ($- \nu_p \Delta t^2 \mathbf{Q}_p [\dots]$) so that the
  operator damps high-frequency modes. The formalization defines `spieUpwindStep` with the
  dissipative minus sign, matching Eqs. (21b) and (24b) and the stage-compression identities
  (`iterate_spieUpwindStep_eq`, `satisfiesPartitionedSPIE_compressed_iff`).
- **Clarified domain conventions**:
  - In Lemma 5.1 (`gks_lemma_ime2`), the nonnegativity condition `0 <= lam` (implicit from the
    Courant number $\lambda = c \Delta t / h > 0$ in the paper) is stated explicitly in case (i);
    the formalization also includes sharpened variants `gks_lemma_ime2_of_abs_le_one` (for
    $|\lambda| \le 1$) and `gks_lemma_ime2_of_quarter_le` (for arbitrary real $\lambda$ when
    $\alpha_2 \ge 1/4$).
  - In Theorem 4 (`ime_uw_pc_stable`), the physical spatial-dimension hypothesis `0 < nd` is
    recorded explicitly, and the proof also covers the boundary cases $\nu_p = 0$, $n_u = 0$, and
    $\hat{r} = 0$ (complete Nyquist damping for even $n_u$).
  - In Definition 1 (`IsPeriodicWaveStable`), the stability predicate explicitly states the
    existence of Fourier-mode trajectories for arbitrary initial amplitudes $(u_0, u_1)$, uniform
    temporal boundedness for all nonzero wavevectors $k \ne 0$, and admission of affine-in-time
    modes $c_0 + c_1 (n \Delta t)$ for $k = 0$.

## Module Structure

| Module | Paper Sections | Highlights |
|:--- |:--- |:--- |
| `Papers/arxiv_2404_14592/Defs.lean` | §2, §3.1, §3.2 (Def. 1), §4 | ME2/ME4 accuracy constraints, Taylor expansions, Cartesian/periodic operators $\mathcal{L}_{p,h}$ and $\mathbf{Q}_p$, Fourier diagonalization, `IsPeriodicWaveStable`, scheme predicates |
| `Papers/arxiv_2404_14592/IMEStability.lean` | §3.2, App. A.1–A.2 | Theorem 1 (`ime2_unconditionally_stable` + $\alpha_2 \ge 1/4$ sharpness), Theorem 2 (`ime4_unconditionally_stable`), CFL-1 explicit `EME2`/`EME4` stability |
| `Papers/arxiv_2404_14592/UpwindStability.lean` | §4.1, §4.2, App. A.3–A.4 | Theorem 3 (`ime_uw_unconditionally_stable`), $\mathbf{R}_p^{n_u}$ stage compression, Theorem 4 (`ime_uw_pc_stable`), safety-factor step choice |
| `Papers/arxiv_2404_14592/SPIEStability.lean` | §5.1, §5.2, App. A.5 | Partitioned 3-stage `SPIE` update, 1D overset grid model, Lemma 5.1 (`gks_lemma_ime2`), Theorem 5 (`gks_spie_no_unstable_modes`) |
| `Papers/arxiv_2404_14592/FirstStepAndMatrix.lean` | §6.1–§6.3, §7.1 | Curvilinear upwind operator, $A_2$/$A_4$ bijectivity and 2nd/4th-order implicit first time-steps, matrix compression and block-companion eigenproblem |
| `Papers/arxiv_2404_14592.lean` | Umbrella | Re-exports all paper modules |

Reusable polynomial stability foundations (Schur and von Neumann quadratic root criteria,
two-step scalar recurrence boundedness equivalences, and reciprocal spatial root splitting) are
provided in `PaperLib.NumericalAnalysis.TimeIntegration.Multistep.SchurVonNeumann`, alongside
upstream finite-difference and periodic-Laplacian infrastructure in
`PaperLib.NumericalAnalysis.FiniteDifference`.
