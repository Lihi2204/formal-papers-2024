# Formalization of *Towards verifications of Krylov complexity* (`arXiv:2403.06391v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Towards verifications of Krylov complexity*
- **Author(s)**: Ryu Sasaki
- **Copyright**: Copyright © 2024 Ryu Sasaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.06391 (`arXiv:2403.06391v2`); DOI: https://doi.org/10.1093/ptep/ptae073; Progress of Theoretical and Experimental Physics, Volume 2024,   Issue 6, June 2024, 063A01,
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Standing Regularity Conditions

This directory formalizes the mathematical definitions, constructions, lemmas, propositions,
theorems, and remarks of Ryu Sasaki, *Towards verifications of Krylov complexity*
(`arXiv:2403.06391v2`, `main.tex` through `\end{document}` at line
2014) in Lean 4 inside `namespace Papers.arxiv_2403_06391`.

All declarations are proved **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms and zero external theorem axioms.

The formalization covers all finite-dimensional Lanczos/Krylov foundations (Section 2), discrete
birth-death spectral theory and double-commutator Heisenberg closure (Sections 3–4), Theorem 5.2,
Remark 5.1, Proposition 5.3, all ten compact discrete Askey-scheme systems in Sections 5.1–5.5
(Krawtchouk, dual Hahn, affine `q`-Krawtchouk, dual `q`-Hahn, quantum `q`-Krawtchouk,
`q`-Krawtchouk, Hahn, Racah, `q`-Hahn, `q`-Racah), the finite-temperature Wightman operator inner
product and Theorem 6.1 on Hilbert–Schmidt / trace-class damped operators (Section 6), both
non-compact discrete systems (Charlier and Meixner on `ℓ²(ℕ, ℂ)`, Section 6.1), and all four
continuous 1D Schrödinger systems (Hermite on `L²(ℝ)` and Laguerre on `L²((0, ∞))`, Section 6.2;
Gegenbauer on `L²((0, π))` and Jacobi on `L²((0, π / 2))`, Section 6.3).

Standing non-degeneracy conditions implicit in the paper's rational formulas (positive lattice
size `1 ≤ N` and nonzero observable `ηMat ≠ 0` or `∃ n, B n ≠ 0 ∨ off n ≠ 0` so `‖η‖² > 0`, and
non-vanishing polynomial denominators: `a + b ≠ 1` for dual Hahn and Hahn; `a * b ≠ q` for dual
`q`-Hahn and `q`-Hahn; `a + b ≠ N + d + 1` for Racah; `a * b ≠ d * q ^ (N + 1)` for `q`-Racah)
are stated explicitly as theorem hypotheses. Sections 1 and 7 are informal introduction and outlook
prose; mathematical discrepancies between the compiled source and verified proofs are documented with
counterexamples in [Formalization Notes](#formalization-notes).

## Module Map & Key Declarations

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| `KrylovLanczos.lean` | §2 | `OpMat`, `liouville`, `krylovSubspace`, `lanczosO`, `lanczosB`, `lanczosO_orthonormal`, `exists_lanczosO_poly_expansion`, `lanczos_zero_of_stop`, `lanczos_length_lt_sq` |
| `KrylovComplexity.lean` | §2 (`\label{rema:herm}`–`\label{def:kcomp}`) | `krylovMoment`, `lanczosB_one_sq`, `lanczosB_two_sq`, `lanczosB_three_sq`, `momentHankel`, `parker_hankel_scaling_obstruction`, `exists_not_parker_hankel_two`, `lanczosJacobi`, `krylovMoment_even_eq_jacobiPow`, `heisenbergOp`, `krylovPhi`, `tsum_krylovPhi_sq_eq_one`, `krylovComplexity` |
| `BirthDeathSpectral.lean` | §3 | `IsBirthDeathRates`, `weightOfBD`, `birthDeathHam`, `birthDeathLadder`, `birthDeathHam_eq_conjTranspose_mul_ladder`, `birthDeathHam_eigenvalue_nonneg`, `orthonormal_eigenbasis_of_diffOp` |
| `HeisenbergClosure.lean` | §4 | `commPolyTriple`, `commPolyA`, `commPolyB`, `commPolyC`, `liouvillePow_eq_commPoly`, `spectralOp`, `heisenberg_exp_solution`, `diag_eta_eq_neg_Rneg1_div_R0` |
| `DiscreteMomentsGeneral.lean` | §5 (`\label{sec:mu2m}`, Theorem 5.2, Remark 5.1, Prop. 5.3) | `three_term_matrix_elements`, `twocom_of_three_term`, `krylovMoment_discrete_exact`, `discrete_system_moments_of_data`, `three_term_prod_gauge_indep`, `prop_scale_constant_sharp`, `prop_scale_geometric_sharp`, `exists_const_moments_stops_at_one` |
| `DiscreteKrawtchoukDualHahn.lean` | §5.1 | `krylovMoment_krawtchouk`, `krawtchouk_erratum_five_fifteen`, `dualHahnMu2_pos_and_lt_one`, `krylovMoment_dualHahn`, `dualHahn_erratum_five_sixteen` |
| `DiscreteAffineDualQ.lean` | §5.2 | `normSq_qInv_sub_one`, `normSq_qInv_sub_one_erratum`, `affineQKrawtchouk_moments`, `affineQKrawtchouk_krylovMoment_even`, `dualQHahn_moments`, `dualQHahn_krylovMoment_even` |
| `DiscreteQuantumQKrawtchouk.lean` | §5.3–§5.4 | `quantumQKrawtchouk_moments`, `krylovMoment_quantumQKrawtchouk`, `krylovMoment_quantumQKrawtchouk_closedDenom`, `qKrawtchouk_moments`, `krylovMoment_qKrawtchouk`, `krylovMoment_qKrawtchouk_closedDenom` |
| `DiscreteHahnRacah.lean` | §5.4 | `hahn_system_moments`, `krylovMoment_hahn`, `racah_system_moments`, `krylovMoment_racah` |
| `DiscreteQHahnRacah.lean` | §5.5 | `qHahn_system_moments`, `krylovMoment_qHahn`, `qRacah_system_moments`, `krylovMoment_qRacah` |
| `WightmanMoments.lean` | §6 (`\label{sec:mumother}`, Theorem 6.1) | `boltzmannDiagOp`, `boltzmannZ`, `wightmanInner`, `wightmanInner_liouville_flip`, `exists_nonsymmetric_inner_flip_and_hermitian_nonzero`, `boltzmannMatrixHS`, `core_twocom_of_tridiag`, `krylovMoment_wightman_exact`, `wightman_geometric_stopping` |
| `InfiniteDiscreteSystems.lean` | §6.1 | `charlierHilbertBasis`, `charlierP_threeTerm`, `charlierP_diffEq`, `krylovMoment_charlier`, `meixnerHilbertBasis`, `meixnerP_threeTerm`, `meixnerP_diffEq`, `krylovMoment_meixner` |
| `ContinuousHermiteLaguerre.lean` | §6.2 | `hermiteFunction_schrodinger_ode`, `krylovMoment_hermite`, `hermite_erratum_stops_at_one`, `laguerreHilbertBasis`, `laguerreWave_schrodinger_ode`, `krylovMoment_laguerre` |
| `ContinuousGegenbauerJacobi.lean` | §6.3 | `gegenbauerWaveHilbertBasis`, `gegenbauerWave_schrodinger_ode`, `krylovMoment_gegenbauer`, `jacobiWaveHilbertBasis`, `jacobiWave_schrodinger_ode`, `krylovMoment_jacobi` |

## Formalization Notes

This document records mathematical statement discrepancies identified between the compiled LaTeX
source (`main.tex`, `arXiv:2403.06391v2`, Ryu Sasaki, *Towards
verifications of Krylov complexity*) and the Lean 4 formalization in
`Papers/arxiv_2403_06391/`. Each item gives a compiling counterexample inside the source's
standing assumptions and a verified repaired theorem under standard Lean axioms.

### 1. Proposition `\label{prop:scale}` (`main.tex:922-933`): Stopping Rank for Constant or Geometric Moments

- **Compiled source statement**: Proposition `\label{prop:scale}` states without upper bound on
  $\mu_2$ that whenever $\mu_{2m} = \mu_2$ ($m \in \mathbb{N}$) or
  $\mu_{2m} = \lambda^{2(m-1)} \mu_2$ ($\lambda > 0$), the Lanczos orthogonalisation stops at
  $\mathcal{O}_2$.
- **Discrepancy and repair**: Since $b_1^2 = \mu_2$ and $b_2^2 = \mu_4 / \mu_2 - \mu_2 =
  \lambda^2 - \mu_2$, the condition $0 < \mu_2 < \lambda^2$ is required for stopping at
  $\mathcal{O}_2$ ($b_1 \neq 0$, $b_2 \neq 0$, $b_3 = 0$). At the boundary $\mu_2 = \lambda^2$,
  one obtains $b_2 = 0$ and $\mathcal{O}_2 = 0$, so Lanczos orthogonalisation already stops at
  $\mathcal{O}_1$.
- **Counterexample (`DiscreteMomentsGeneral.lean`)**: `exists_const_moments_stops_at_one`
  constructs an explicit $2 \times 2$ birth-death Hermitian Hamiltonian `H` and nonzero diagonal
  observable `η` satisfying $\mu_{2m} = 1$ for all $m \ge 1$ ($\lambda = 1$, $\mu_2 = 1$), and
  proves `lanczosB H η 1 = 1`, `lanczosB H η 2 = 0`, and `lanczosO H η 2 = 0`.
- **Repaired theorems**: `prop_scale_constant_sharp` and `prop_scale_geometric_sharp`
  (`DiscreteMomentsGeneral.lean`), and `wightman_geometric_stopping` (`WightmanMoments.lean`).

### 2. Section 5.1, Equation `\eqref{Kmu2}` (`main.tex:939`): Krawtchouk Moment Formula

- **Compiled source statement**: Equation `\eqref{Kmu2}` states $\mu_2 = 2p(1 - p) < 1$ for the
  Krawtchouk system on $\{0, \dots, N\}$ ($0 < p < 1$).
- **Discrepancy and repair**: Because $\sum_{n=0}^{N-1} A_n C_{n+1} = p(1 - p) N(N + 1)(N + 2) / 6$
  and $\|\eta\|^2 = \sum_{x=0}^N x^2 = N(N + 1)(2N + 1) / 6$, Theorem `\eqref{mainth}` gives
  $\mu_{2m} = 2p(1 - p) \frac{N + 2}{2N + 1}$, omitting the factor $(N + 2) / (2N + 1)$ in
  `\eqref{Kmu2}`. The two expressions coincide only at $N = 1$ and differ strictly for every
  $N \ge 2$ and $0 < p < 1$.
- **Counterexample (`DiscreteKrawtchoukDualHahn.lean`)**: `krawtchouk_erratum_five_fifteen` proves
  `krylovMoment H ηMat (2 * m) ≠ 2 * p * (1 - p)` for all $N \ge 2$, $0 < p < 1$, $m \ge 1$, and
  verifies the concrete case $N = 2, p = 1/2$ where $\mu_2 = 2 / 5 \neq 1 / 2$.
- **Repaired theorem**: `krylovMoment_krawtchouk` (`DiscreteKrawtchoukDualHahn.lean`).

### 3. Section 5.1, Equation `\eqref{dH1}` (`main.tex:954`): Dual Hahn Moment Formula

- **Compiled source statement**: Equation `\eqref{dH1}` prints
  $\mu_2 = \frac{N + 2}{10} \cdot \frac{4 - 5(a + b) + 10ab - 6N + 5(a + b)N + 2N^2}{2N + 3(a + b) - 2}$
  for $a, b > 0$.
- **Discrepancy and repair**: The printed denominator replaces $\|\eta\|^2 = \sum_{x=0}^N x^2
  (x + a + b - 1)^2$ by $2 \sum_{x=0}^N \eta(x)$. The true moment is
  $\mu_{2m} = \mathrm{dualHahnMu2}\,N\,a\,b$, which satisfies $0 < \mu_2 < 1$ for all $N \ge 1$ and
  $a, b > 0$ (`dualHahnMu2_pos_and_lt_one`).
- **Counterexamples (`DiscreteKrawtchoukDualHahn.lean`)**: `dualHahn_erratum_five_sixteen` proves
  that at $N = 1, a = 1, b = 2$, the true moment is $4 / 9 \neq 2 / 3$, and at $N = 2, a = 1, b = 1$,
  the true moment is $2 / 5 < 1$ (with $b_2 \neq 0$, stopping at $\mathcal{O}_2$), whereas
  `\eqref{dH1}` evaluates to $1$.
- **Repaired theorem**: `krylovMoment_dualHahn` (`DiscreteKrawtchoukDualHahn.lean`).

### 4. Section 5.2, Equation `\eqref{aqK2}` (`main.tex:990`, repeated at `1048` and `1091`): Norm Squared of $\eta(x) = q^{-x} - 1$

- **Compiled source statement**: Equation `\eqref{aqK2}` (and the identical display lines in
  Sections 5.3 and 5.4 at `main.tex:1048, 1091`) prints
  $\|\eta\|^2 = N + \frac{q^{-2N}(1 - q^N)(1 - q^N(1 - 2q))}{1 - q^2}$.
- **Discrepancy and repair**: The factor $(1 - q^N(1 - 2q))$ has a sign error and should read
  $(1 - q^N(1 + 2q))$. For every $N \ge 1$ and $0 < q < 1$, the true squared norm
  $\sum_{x=0}^N (q^{-x} - 1)^2$ is strictly less than the printed expression. (Since
  `\eqref{aqK1}`, `\eqref{qqKr}`, and `\eqref{qKr}` leave $\norm{\eta}^2$ symbolic, those moment
  equations hold verbatim with the corrected denominator.)
- **Counterexamples (`DiscreteAffineDualQ.lean`)**: `normSq_qInv_sub_one_lt_paper` and
  `normSq_qInv_sub_one_erratum` establish strict inequality for every $N \ge 1$ and $0 < q < 1$,
  with concrete witnesses `normSq_qInv_sub_one_erratum_witness_one` ($N = 1, q = 1/2$:
  $1 \neq 11 / 3$) and `normSq_qInv_sub_one_erratum_witness_four` ($N = 4, q = 1/2$:
  $284 \neq 324$).
- **Repaired theorems**: `normSq_qInv_sub_one` (`DiscreteAffineDualQ.lean`),
  `krylovMoment_quantumQKrawtchouk_closedDenom`, and `krylovMoment_qKrawtchouk_closedDenom`
  (`DiscreteQuantumQKrawtchouk.lean`).

### 5. Section 6.2 (`main.tex:1686`): Hermite Lanczos Stopping Rank

- **Compiled source statement**: Remark at `main.tex:1686` asserts that the Krylov
  orthogonalisation for the Hermite oscillator stops at $\mathcal{O}_2$, analogous to
  Section 5.1.
- **Discrepancy and repair**: By `\eqref{Hmum}` (`main.tex:1699`), the Hermite moments satisfy
  $\mu_{2m} = 2^{2m} = 2^{2(m-1)} \cdot 4$ ($\lambda = 2$, $\mu_2 = 4 = \lambda^2$) for all
  $\beta > 0$ and $m \ge 1$. Therefore $b_1^2 = 4$ ($b_1 = 2$) and $b_2^2 = \lambda^2 - \mu_2 = 0$,
  giving $W_1 = 0$ and $\mathcal{O}_2 = 0$; Lanczos orthogonalisation for Hermite stops at
  $\mathcal{O}_1$, not $\mathcal{O}_2$. (Laguerre in Section 6.2 genuinely has $0 < \mu_2 < 16$
  and stops at $\mathcal{O}_2$.)
- **Formalization (`ContinuousHermiteLaguerre.lean`)**: `hermite_erratum_stops_at_one` proves for
  every $\beta > 0$ that `b 1 = 2`, `b 2 = 0`, `W 1 = 0`, `O 2 = 0`, and `O n = 0` for all `n ≥ 2`.
- **Repaired companion statements**: `krylovMoment_hermite`, `hermite_erratum_stops_at_one`, and
  `krylovMoment_laguerre` (`ContinuousHermiteLaguerre.lean`).
