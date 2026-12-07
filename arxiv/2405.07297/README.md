# Beyond Diagonal Reconfigurable Intelligent Surfaces in Wideband OFDM Communications (`arXiv:2405.07297v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, circuit models, frequency-domain channel
diagonalization, two-stage continuous and discrete optimization frameworks, and architectural
benchmark comparisons from Hongyu Li, Matteo Nerini, Shanpu Shen, and Bruno Clerckx, *Beyond
Diagonal Reconfigurable Intelligent Surfaces in Wideband OFDM Communications: Circuit-Based
Modeling and Optimization* (`arXiv:2405.07297v2`).

## Formalization Notes

The notes below record one minor mathematical discrepancy identified while formalizing Hongyu Li, Matteo Nerini, Shanpu Shen, and Bruno Clerckx, *Beyond Diagonal Reconfigurable Intelligent Surfaces in Wideband OFDM Communications: Circuit-Based Modeling and Optimization* (`arXiv:2405.07297v2`; `FINAL_VERSION.tex`).

### 1. Open-Interval Image of the Sigmoidal Reparameterization $F_4$ (`\label{eq:mapping}`, `FINAL_VERSION.tex:549-603`)

- **Compiled source statement**: In Section IV-C (`FINAL_VERSION.tex:549-566` for group-connected BD-RIS and `FINAL_VERSION.tex:597-602` for forest-connected BD-RIS), the paper states that the box constraint $[\mathbf{b}_{\mathrm{c},g}]_l \in [B_{\min}, B_{\max}]$ (respectively $[\breve{\mathbf{b}}_{\mathrm{c},g}]_l \in [B_{\min}, B_{\max}]$) *"can be further removed by one-to-one mapping variables with arbitrary real values into the range $[B_{\min}, B_{\max}]$"* via
  $$F_4(x) = \frac{x}{\sqrt{x^2 B_-^{-2} + 1}} + B_+, \qquad B_- = \frac{B_{\max} - B_{\min}}{2}, \quad B_+ = \frac{B_{\max} + B_{\min}}{2},$$
  and writes the transformed problems (\ref{eq:sub_prob3}) and (\ref{eq:sub_prob5}) as $\arg\max$ over unconstrained $\mathbf{x}_g \in \mathbb{R}^{|\mathcal{L}| \times 1}$ (respectively $\breve{\mathbf{x}}_g \in \mathbb{R}^{(2\bar{M}-1) \times 1}$).
- **Note**: For $B_{\min} < B_{\max}$, $F_4$ is a smooth strictly increasing bijection from $\mathbb{R}$ onto the **open** interval $(B_{\min}, B_{\max})$, with $\lim_{x \to -\infty} F_4(x) = B_{\min}$ and $\lim_{x \to +\infty} F_4(x) = B_{\max}$, so the boundary values $B_{\min}$ and $B_{\max}$ are never attained at any finite $x \in \mathbb{R}$. Consequently, whenever the constrained global maximum of $F(\mathbf{b}_{\mathrm{c}})$ or $\breve{F}(\breve{\mathbf{b}}_{\mathrm{c}})$ over the compact box $[B_{\min}, B_{\max}]^d$ occurs only on the boundary (for instance, when a varactor susceptance saturates at $B_{\min}$ or $B_{\max}$), the unconstrained transformed objective $F(F_4(\mathbf{x}))$ has the **same supremum** over $\mathbb{R}^d$ as the constrained maximum over $[B_{\min}, B_{\max}]^d$, but **no finite maximizer** $\mathbf{x}^\star \in \mathbb{R}^d$ exists.
- **Counterexample & Lean formalization**:
  - **Counterexamples** (`exists_groupContinuousObj_no_unconstrained_maximizer` and `exists_forestContinuousObj_no_unconstrained_maximizer` in [`Papers/arxiv_2405_07297/ContinuousOptimization.lean`](Papers/arxiv_2405_07297/ContinuousOptimization.lean)): Take a single-subcarrier, single-group, single-element BD-RIS ($N = G = \bar{M} = 1$) with characteristic admittance $Y_0 = 1/50\,\mathrm{S}$, narrowband response $F_1(\omega) = 1$, $F_2(\omega) = 0$, susceptance bounds $[B_{\min}, B_{\max}] = [1, 2]$, and admittance-parameter channels $y_{RT,1} = 0$, $y_{RI,1} = 1$, $y_{IT,1} = 1$. The objective evaluates to $F(b) = ((1/50)^2 + b^2)^{-1}$, which attains its unique constrained maximum on $[1, 2]$ at the boundary point $b^\star = 1 = B_{\min}$, whereas for every $x \in \mathbb{R}$ we have $1 < F_4(x) < 2$ and $F(F_4(x)) < F(F_4(x - 1))$, so no unconstrained maximizer $x^\star \in \mathbb{R}$ exists.
  - **Supremum equivalence & interior-attainment theorems** (`range_squashMap`, `iSup_squashMap_groupContinuousObj`, `iSup_squashMap_forestContinuousObj`, and `isMaxOn_squashMap_of_interior` in [`Papers/arxiv_2405_07297/ContinuousOptimization.lean`](Papers/arxiv_2405_07297/ContinuousOptimization.lean)): Proves that $\mathrm{range}(F_4) = (B_{\min}, B_{\max})$, that $\sup_{\mathbf{x}} F(F_4(\mathbf{x})) = \max_{\mathbf{b}_{\mathrm{c}} \in [B_{\min}, B_{\max}]^d} F(\mathbf{b}_{\mathrm{c}})$ (and likewise for $\breve{F}$) by continuity of the admittance-channel objective and density of $(B_{\min}, B_{\max})^d$ in $[B_{\min}, B_{\max}]^d$, and that any constrained maximizer in the interior $(B_{\min}, B_{\max})^d$ pulls back to an exact finite unconstrained maximizer $\mathbf{x}^\star$.

## Source & Attribution

- **Title**: *Beyond Diagonal Reconfigurable Intelligent Surfaces in Wideband OFDM Communications: Circuit-Based Modeling and Optimization*
- **Author(s)**: Hongyu Li, Matteo Nerini, Shanpu Shen, Bruno Clerckx
- **Copyright**: Copyright © 2024 Hongyu Li, Matteo Nerini, Shanpu Shen, Bruno Clerckx (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.07297 (`arXiv:2405.07297v2`); arXiv eess.SP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, algebraic derivations, optimization reformulations, convergence
guarantees, and benchmark dominance relations in Sections I–V and the Appendix of
`FINAL_VERSION.tex` (`arXiv:2405.07297v2`) are formalized in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **SISO-OFDM Signal & Channel Model (Sections I–II & Appendix, eqs. (1)–(8), (39)–(46))**:
  Block-circulant time-domain channels, stride permutation identities, unitary DFT circulant
  diagonalization, Proposition 1 (diagonalization of the wideband BD-RIS SISO-OFDM channel into
  parallel narrowband subcarriers), AWGN covariance invariance, multi-tap frequency selectivity,
  and unitarity and complex symmetry of lossless reciprocal Cayley scattering matrices.
- **Circuit-Based Wideband BD-RIS Modeling (Section III, Remarks 3–5, eqs. (9)–(19))**:
  Nodal susceptance mapping (`groupLaplacian`), group-connected and forest-connected lossless
  reciprocal admittance matrices, special-case reductions ($\bar{M} = 1$, $G = 1$, $\bar{M} = 2$)
  and circuit-complexity inequalities, lumped $L_1$-$L_2$-$C$ varactor admittance and
  center-frequency capacitance inversion, two-point affine frequency fitting, narrowband
  specialization ($F_1(\omega) = 1$, $F_2(\omega) = 0$), and $b$-bit discrete susceptance codebooks.
- **Two-Stage Continuous & Discrete Optimization (Section IV, eqs. (20)–(36))**:
  Scattering-to-admittance channel equivalence, Stage-1 Jensen's inequality upper bound and
  block-diagonal sum channel gain decomposition, Stage-2 water-filling power allocation existence,
  optimality, and uniqueness, duplication-matrix and tridiagonal reparameterizations for group-
  and forest-connected architectures, sigmoidal reparameterization $F_4$ (`squashMap`) with
  supremum equivalence and boundary non-attainment counterexamples, discrete sub-vector codebook
  cardinality $|\bar{\mathcal{B}}| = 2^{b\bar{U}}$, and block-coordinate greedy search monotonicity,
  fixed-point optimality, and finite-step convergence.
- **Benchmark Formulations (Section V, eqs. (37)–(38))**:
  Mathematical relationships between wideband BD-RIS, frequency-independent narrowband-designed
  BD-RIS, conventional diagonal RIS ($\bar{M} = 1$), and $1$-bit discrete codebooks, together with a
  joint non-vacuity witness on a multi-tap, multi-group wideband system. Empirical Monte Carlo
  simulation curves in Section V (Figs. 5–6) are numerical experiments rather than mathematical
  theorems and are outside the scope of formal proof.

## Module Map

- [`Papers/arxiv_2405_07297.lean`](Papers/arxiv_2405_07297/) — Umbrella module exporting the full
  formalization.
- [`Papers/arxiv_2405_07297/Defs.lean`](Papers/arxiv_2405_07297/Defs.lean) — Core definitions and `@[simp]`/`_def` API
  for OFDM channels, admittance networks, lumped circuits, linearized susceptances, and
  optimization objectives.
- [`Papers/arxiv_2405_07297/SystemModel.lean`](Papers/arxiv_2405_07297/SystemModel.lean) — Stride permutation algebra,
  DFT circulant diagonalization, Proposition 1 and its Appendix proof, frequency selectivity, and
  lossless reciprocal scattering matrix properties.
- [`Papers/arxiv_2405_07297/CircuitModeling.lean`](Papers/arxiv_2405_07297/CircuitModeling.lean) — Nodal mapping linear
  equivalence, group- and forest-connected admittance structures, complexity comparisons, lumped
  LC-varactor circuit identities, narrowband reductions, and discrete codebooks.
- [`Papers/arxiv_2405_07297/ContinuousOptimization.lean`](Papers/arxiv_2405_07297/ContinuousOptimization.lean) —
  Admittance-parameter channel equivalence, Jensen bound, block-diagonal inverse decomposition,
  Stage-2 water-filling optimality, duplication/tridiagonal reparameterizations, sigmoidal
  mapping analysis, and boundary non-attainment counterexamples.
- [`Papers/arxiv_2405_07297/DiscreteAndBenchmarks.lean`](Papers/arxiv_2405_07297/DiscreteAndBenchmarks.lean) — Discrete
  global optima, sub-vector codebook cardinality, block-coordinate greedy convergence,
  architectural/narrowband benchmark comparisons, and joint non-vacuity witness.
- `## Formalization Notes` — Mathematical discrepancy note and compiling
  counterexamples for the open-interval image $(B_{\min}, B_{\max})$ of the sigmoidal mapping
  $F_4$.
