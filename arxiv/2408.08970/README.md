# Scalable Computation of $\mathcal{H}_\infty$ Energy Functions for Polynomial Control-Affine Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Nicholas A. Corbin and Boris Kramer**, *"Scalable Computation of
$\mathcal{H}_\infty$ Energy Functions for Polynomial Control-Affine Systems"*,
[`arXiv:2408.08970v1`](https://arxiv.org/abs/2408.08970) (`math.OC`, 2024-08-16).

## Formalization Scope

All declarations live in `namespace Papers.arxiv_2408_08970` and depend exclusively on
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external
`megatheorem` axioms and zero unproved conjecture or preprint hypotheses.

- **Analytical scope covered**: Every mathematical definition, Kronecker identity (Eq. 1, Table I
  IDs 1–8, Definition 1, Proposition 1), $k$-way Lyapunov operator (Eq. 2), $\mathcal{H}_\infty$
  energy variational functional and limit relation (Eq. 3, Definition 2, Eqs. 4–5, Remark 1),
  Hamilton–Jacobi–Bellman PDE verification theorem and quadratic algebraic Riccati
  characterization (Eqs. 6–7, 10, 12), polynomial control-affine HJB expansion and homogeneous
  identity theorems (Eqs. 8–9, 11, 13–31, Corollaries 1–2, Lemmas 1–3, Theorems 1–3, Remarks 2–3,
  Algorithm 1), matrix-reshaped Kronecker contraction and flop-count asymptotics (Proposition 2,
  Eqs. 32–35), analytical 1D ground-truth energy integrals, critical gain $\gamma_0 = 2/\sqrt{5}$,
  Taylor remainder $o(\|\mathbf{x}\|^d)$ convergence, 2D Kawano–Scherpen system properties
  (Section IV), and cable-actuated von Kármán Euler–Bernoulli beam variational expressions and
  fourth-order Taylor input expansions (Section V, Eqs. 36–39).
- **Empirical / numerical boundary**: Empirical finite-element discretization tables, mesh-refinement
  plots, and wall-clock CPU runtime benchmarks in Sections IV–V (Figures 1–6 and Table II) are
  numerical experiments rather than mathematical theorems; all underlying analytical equations,
  asymptotic complexity bounds, and closed-form example properties are formalized.
- **Formalization notes**: One sign discrepancy in a prose step of the proof of Theorem 3 (`main.tex:974–976`,
  which does not affect the truth of Theorem 3 itself) is documented with a compiling counterexample
  and sharp proof in `## Formalization Notes`.

## Module Map

| Module | Paper Sections | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2408_08970/KroneckerIdentities.lean` | Sec. II.A (Eq. 1, Def. 1, Table I, Prop. 1) | `kronMat`, `kronVec`, `kronPow`, `vecFlat`, `perfectShuffle`, `vecFlat_transpose`, Table I IDs 1–8 (`kronMat_mul_kronMat`, `kronMat_eq_perfectShuffle_mul`, `kronMat_one_colMat_mul`, `vecFlat_mul_mul`, `vecFlat_mul`, `dotProduct_mulVec_eq_vecFlat_kronVec`, `vecFlat_kronMat_rowMat_one`, `vecFlat_kronMat`), `IsSymmetricCoeff`, `symmetrizeCoeff`, `IsSymmetricCoeff.perfectShuffle_mulVec_eq` |
| `Papers/arxiv_2408_08970/KWayLyapunov.lean` | Sec. II.A (Eq. 2), Sec. III.A (Eqs. 15, 17, 19) | `kWayLyapunov`, `coeffMat`, `quadCoeffMat`, `hasFDerivAt_half_dotProduct_kronPow`, Kronecker-sum recursion and contraction identities |
| `Papers/arxiv_2408_08970/HInftyBalancing.lean` | Sec. II.B (Eq. 3, Def. 2, Eqs. 4–7, Remark 1) | `ControlAffineSystem`, `etaOfGamma`, `pastEnergy`, `futureEnergy`, `tendsto_etaOfGamma_atTop`, `tendsto_etaOfGamma_one`, `pastHJBOp`, `futureHJBOp`, `pastEnergy_eq_of_pastHJBOp_eq_zero`, `futureEnergy_eq_of_one_lt`, `futureEnergy_eq_of_lt_one`, quadratic HJB–ARE equivalence |
| `Papers/arxiv_2408_08970/LinearizedHInfty.lean` | Sec. II.B & III.A (Eqs. 10, 12) | `pastAREResidual`, `futureAREResidual`, `IsStabilizingPastARE`, `IsStabilizingFutureARE`, `existsUnique_isStabilizingPastARE_of_one_lt`, `existsUnique_isStabilizingFutureARE_of_one_lt`, `existsUnique_isStabilizingPastARE_zero`, `existsUnique_isStabilizingFutureARE_zero`, `closedLoopFreqResponse`, `hInftyAdmissibleGainSet_nonempty_iff`, `gammaZero`, `gammaZero_le_of_isStabilizingFutureARE`, `gammaZero_le_one_of_isControllable_of_isObservable`, `fin2Witness_linear_hinfinity` |
| `Papers/arxiv_2408_08970/PolynomialRHS.lean` | Sec. III.A (Eqs. 8–9, 11, 13, 15, 17, 19, 28–30, Cor. 1–2, Rem. 3) | `PolyControlAffineSystem`, `polyEnergy`, `polyEnergyGrad`, `hasFDerivAt_polyEnergy_of_isSymmetricCoeff`, Corollaries 1–2, Remark 3, `pastLinearSysLHS`, `pastLinearSysRHS`, `futureLinearSysLHS`, `futureLinearSysRHS` |
| `Papers/arxiv_2408_08970/PolynomialHJBExpansion.lean` | Sec. III.A (Lemmas 1–3, Eqs. 14a–d, 16, 18a–d, 19–30) | Kronecker-power factorization lemmas (Lemmas 1–3) and exact homogeneous degree-`2..d` + higher-order tail decomposition of `pastHJBOp` and `futureHJBOp` |
| `Papers/arxiv_2408_08970/PolynomialHJBEquivalence.lean` | Sec. III.A (Eq. 31, Theorems 1–2 equivalence) | Multivariable homogeneous polynomial vanishing from `=o[𝓝 0] (‖x‖ ^ d)` and `pastLinearSys_iff_pastHJBOp_isLittleO`, `futureLinearSys_iff_futureHJBOp_isLittleO` |
| `Papers/arxiv_2408_08970/PolynomialEnergy.lean` | Sec. III.A (Theorems 1–3, Remark 2, Alg. 1) | `kWayLyapunov_isUnit_of_isHurwitzStable`, `pastLinearSysLHS_isUnit`, `futureLinearSysLHS_isUnit`, `symmetrizeCoeff_solves_dotProduct_kronPow`, `eq_of_isSymmetricCoeff_of_kWayLyapunov_contraction`, `pastEnergyCoeffs`, `futureEnergyCoeffs`, `pastEnergy_poly_coeffs_thm1`, `futureEnergy_poly_coeffs_thm2`, `gammaZero_le_of_futureEnergy_poly_coeffs`, `exists_past_and_future_polyEnergy_of_isStabilizingARE`, `exists_past_and_future_polyEnergy_zero`, `exists_past_and_future_polyEnergy_of_one_lt` |
| `Papers/arxiv_2408_08970/ComplexityAndBeam.lean` | Sec. III.B (Prop. 2, Eqs. 32–35) & Sec. V (Eqs. 36–39) | `kWayLyapunovRect`, `kWayLyapunovRectTerm_transpose_mulVec_symmetric` (Prop. 2), `totalEnergyApproxFlops_isBigO`, `tendsto_energyFlops_div_naiveFlops`, `vonKarmanAxialForce`, `eulerBernoulliMoment`, `cableBoundaryForce_sub_cubic_isBigO`, `cableInputPoly_mulVec_eq_cableBoundaryForceCubic` |
| `Papers/arxiv_2408_08970/Examples.lean` | Sec. IV.A & Sec. IV.B | `oneDimPolySystem`, `oneDimPastEnergyTrue`, `oneDimFutureEnergyTrue`, `pastHJBOp_oneDimPastEnergyTrue_eq_zero`, `futureHJBOp_oneDimFutureEnergyTrue_eq_zero`, `oneDimPastRemainder_isLittleO`, `oneDimFutureRemainder_isLittleO`, `example1_gammaZero_eq`, `example1_thm3_past_closedLoop_not_hurwitz`, `example1_nonquadratic_and_kramer_discrepancy`, `kawanoScherpenSys_openLoop_balancing`, `kawanoScherpenSys_remark2_nonunique_unsymmetrized` |

## Formalization Notes

- **Paper**: Nicholas A. Corbin and Boris Kramer, *"Scalable Computation of $\mathcal{H}_\infty$
  Energy Functions for Polynomial Control-Affine Systems"*, `arXiv:2408.08970v1` (`math.OC`,
  2024-08-16).

### 1. Sign of the Stabilized Past Closed-Loop Matrix in the Proof of Theorem 3

- **Compiled location**: Section III.A, unlabelled `\begin{theorem}` (Theorem 3, `main.tex` lines
  969–978, specifically lines 974–975 in `arXiv:2408.08970v1`).
- **Statement in source**: In establishing invertibility of the past linear-system coefficient
  matrix $\mathcal{L}_k(\mathbf{A} + \mathbf{B}\mathbf{B}^\top \mathbf{V}_2)^\top$ in Eq. (11), lines 974–976 write:
  > *"Under the assumptions of `\cref{thm:viPoly,thm:wiPoly}`, which are the assumptions of
  > `\cite[Thm. 5.2]{Scherpen1996}`, $\left(\mathbf{A} + \mathbf{B}\mathbf{B}^\top \mathbf{V}_2\right)$
  > and $\left(\mathbf{A} - \eta \mathbf{B}\mathbf{B}^\top \mathbf{W}_2\right)$ are asymptotically
  > stable, and hence nonsingular."*
- **Mathematical note**: As correctly stated earlier in Section II.B immediately after Eq. (6)
  (, `main.tex` lines 567–569, citing Scherpen [1996, Theorem 5.2]),
  the stabilizing symmetric positive-semidefinite solution $\mathbf{V}_2$ of the past
  $\mathcal{H}_\infty$ algebraic Riccati equation Eq. (10)
  $$\mathbf{A}^\top \mathbf{V}_2 + \mathbf{V}_2 \mathbf{A} - \eta \mathbf{C}^\top \mathbf{C} + \mathbf{V}_2 \mathbf{B}\mathbf{B}^\top \mathbf{V}_2 = \mathbf{0}$$
  is characterized by asymptotic (Hurwitz) stability of $-(\mathbf{A} + \mathbf{B}\mathbf{B}^\top \mathbf{V}_2)$
  (stabilizing the reverse-time closed-loop dynamics), rather than $\mathbf{A} + \mathbf{B}\mathbf{B}^\top \mathbf{V}_2$.
  Consequently, $\mathbf{A} + \mathbf{B}\mathbf{B}^\top \mathbf{V}_2$ is anti-Hurwitz (all of its
  eigenvalues have strictly positive real part when $n \ge 1$).
- **Counterexample on an intended-domain system**:
  `Papers.arxiv_2408_08970.example1_thm3_past_closedLoop_not_hurwitz` in
  `Papers/arxiv_2408_08970/Examples.lean` instantiates Section IV.A's 1D polynomial example
  `example1Sys` ($a = -2$, $n_d = 1$, $b = 2$, $g_1 = -1/5$, $g_2 = 1/5$, $c = 2$) at
  $\gamma = \sqrt{2} > 1$ ($\eta = 1/2$), where $(A, B, C)$ is Hurwitz stable, controllable, and
  observable. The unique stabilizing past ARE matrix is
  $\mathbf{V}_2 = [(1 + \sqrt{3}) / 2]$, for which
  $-(\mathbf{A} + \mathbf{B}\mathbf{B}^\top \mathbf{V}_2) = [-2\sqrt{3}]$ is Hurwitz stable while
  $\mathbf{A} + \mathbf{B}\mathbf{B}^\top \mathbf{V}_2 = [2\sqrt{3}]$ has strictly positive
  eigenvalue $2\sqrt{3} > 0$ and is therefore not Hurwitz stable.
- **Adjusted formulation and preservation of Theorem 3**: Because the $k$-way Lyapunov operator is linear
  in its matrix argument ($\mathcal{L}_k(\mathbf{M}) = -\mathcal{L}_k(-\mathbf{M})$), Hurwitz
  stability of $-(\mathbf{A} + \mathbf{B}\mathbf{B}^\top \mathbf{V}_2)$ implies that every
  eigenvalue of $\mathcal{L}_k(\mathbf{A} + \mathbf{B}\mathbf{B}^\top \mathbf{V}_2)^\top$ has
  strictly positive real part and is hence nonzero. Theorem 3's conclusion — invertibility of
  $\mathcal{L}_k(\mathbf{A} + \mathbf{B}\mathbf{B}^\top \mathbf{V}_2)^\top$ for every $k \ge 1$ —
  therefore holds without modification, and is proved in full generality as
  `Papers.arxiv_2408_08970.pastLinearSysLHS_isUnit` in
  `Papers/arxiv_2408_08970/PolynomialEnergy.lean`.

## Source & Attribution

- **Title**: *Scalable Computation of $\mathcal{H}_\infty$ Energy Functions for Polynomial Control-Affine Systems*
- **Author(s)**: Nicholas A. Corbin, Boris Kramer
- **Copyright**: Copyright © 2024 Nicholas A. Corbin, Boris Kramer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.08970 (`arXiv:2408.08970v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
