# Generalized Multivariate Polynomial Codes for Distributed Matrix-Matrix Multiplication

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical model, polynomial coding constructions, Cartesian-product interpolation decoders, overhead identities, and shifted-exponential subtask latency distribution from `arXiv:2411.14980v1`.

## Formalization Notes

During formalization of Jesús Gómez-Vilardebó, Burak Hasırcıoğlu, and Deniz Gündüz, *Generalized Multivariate Polynomial Codes for Distributed Matrix-Matrix Multiplication* (`arXiv:2411.14980v1`), the following typographical discrepancies in the compiled source were identified and reconciled with the surrounding derivations and Table I:

1. **Missing subscript on left block factor in Eq. (1) expansion (Section II, line 220)**:
   - **Source text**: Following Eq. (`eq:matrix result`), the block sum is printed as $M^{n_0, n_2} = \sum_{n_1 = 0}^{p_1 - 1} M^{n_0, n_1} M_1^{n_1, n_2}$, omitting the subscript $0$ on the first factor (cf. line 225, $M_0^{n_0, n_1} M_1^{n_1, n_2}$, and line 472).
   - **Counterexample**: Verified on concrete $4 \times 4$ rational matrices with $(p_0, p_1, p_2) = (2, 2, 2)$ and $(m_0, m_1, m_2) = (2, 2, 2)$ in `erratum_eq1_missing_subscript` (`Papers/arxiv_2411_14980/BlockPartition.lean`).
   - **Formalization**: `blockOfProdMatrix_mul` in `Papers/arxiv_2411_14980/BlockPartition.lean` uses `blockOfMatrix₀ M₀ n₀ n₁ * blockOfMatrix₁ M₁ n₁ n₂`.

2. **Repeated denominator $p_1$ in per-subtask multiplication count (Section II, lines 349 and 351)**:
   - **Source text**: The per-subtask element-wise multiplication count is printed as $\frac{r_0}{p_0}\frac{r_1}{p_1}\frac{r_2}{p_1}$ (and $C^{\text{CC}} = R_{\text{th}}\frac{r_0}{p_0}\frac{r_1}{p_1}\frac{r_2}{p_1}$), repeating $p_1$ in the third denominator instead of $\frac{r_0}{p_0}\frac{r_1}{p_1}\frac{r_2}{p_2}$, although Eq. (2) (`eq:overhead_complexity`) immediately simplifies $C^{\text{CC}} / C^{\text{SS}} - 1$ using $K = p_0 p_1 p_2$ to $\frac{R_{\text{th}}}{K} - 1$.
   - **Counterexample**: At $(p_0, p_1, p_2) = (2, 2, 3)$, $(r_0, r_1, r_2) = (4, 4, 6)$, and $R_{\text{th}} = 13$, the repeated-denominator expression gives $\frac{5}{8} \ne \frac{1}{12} = \delta$, verified in `erratum_eq2_repeated_denominator` (`Papers/arxiv_2411_14980/BlockPartition.lean`).
   - **Formalization**: `codedMulCost` in `Papers/arxiv_2411_14980/BlockPartition.lean` uses $R_{\text{th}} m_0 m_1 m_2$ with $r_2 = p_2 m_2$, satisfying `complexityOverhead_eq`.

3. **Upload count symbol $R_0$ instead of $R_1$ in Eq. (5) (Section II, `eq:up1oh2`, line 430)**:
   - **Source text**: Eq. (5) is printed as $\delta_{u,1} = \frac{R_1}{p_1 p_2} - 1 = p_0 \frac{R_0}{R_{\text{th}}}(\delta + 1) - 1$, writing $R_0$ in place of $R_1$ in the second expression (cf. lines 485–487, 564, 573, 637, 645).
   - **Counterexample**: At $(p_0, p_1, p_2) = (2, 2, 2)$ with $R_{\text{th}} = 10$, $R_0 = 10$, and $R_1 = 5$ (`Bi0`), $\delta_{u,1} = \frac{1}{4} \ne \frac{3}{2}$, verified in `erratum_eq5_R0_instead_of_R1` (`Papers/arxiv_2411_14980/BlockPartition.lean`).
   - **Formalization**: `uploadOverhead₁_eq` in `Papers/arxiv_2411_14980/BlockPartition.lean` proves $\delta_{u,1} = p_0 \frac{R_1}{R_{\text{th}}}(\delta + 1) - 1$.

4. **Upload count $R_0^{\text{Bi0}}$ equated to $R_{\text{th}}^{\text{Tri}}$ instead of $R_{\text{th}}^{\text{Bi0}}$ (Section IV-A, lines 563–564)**:
   - **Source text**: Lines 563–564 state $R_0^{\text{Bi0}} = (p_2 p_1 + p_1 - 1) p_0 = R_{\text{th}}^{\text{Tri}}$ and $R_1^{\text{Bi0}} = p_2 p_1 + p_1 - 1 = \frac{R_{\text{th}}^{\text{Tri}}}{p_0}$. For $p_1 > 1$ and $p_2 > 1$, $(p_2 p_1 + p_1 - 1) p_0 = R_{\text{th}}^{\text{Bi0}}$ differs from $R_{\text{th}}^{\text{Tri}} = p_0 p_2 (2 p_1 - 1)$.
   - **Counterexample**: At $(p_0, p_1, p_2) = (2, 2, 2)$, $R_0^{\text{Bi0}} = R_{\text{th}}^{\text{Bi0}} = 10 \ne 12 = R_{\text{th}}^{\text{Tri}}$, verified in `erratum_bi0UploadCount₀_ne_triRecoveryThreshold` (`Papers/arxiv_2411_14980/BivariateCodes.lean`).
   - **Formalization**: `bi0UploadCount₀_eq_recoveryThreshold` and `bi0RecoveryThreshold_eq_p₀_mul_uploadCount₁` relate $R_0^{\text{Bi0}}$ and $R_1^{\text{Bi0}}$ to $R_{\text{th}}^{\text{Bi0}}$.

5. **Swapped $(\delta, \delta_{u,0}, \delta_{u,1})$ entries between `Bi0` and `Bi2` in Table I (lines 274 and 276)**:
   - **Source text**: Table I Row 2 (`Bi0`, line 274) lists $\delta = \frac{p_1 - 1}{p_0 p_1}$, $\delta_{u,0} = \delta$, and $\delta_{u,1} = p_0 - 1 + p_0 \delta$, while Row 3 (`Bi2`, line 276) lists $\delta = \frac{p_1 - 1}{p_1 p_2}$, $\delta_{u,0} = p_2 - 1 + p_2 \delta$, and $\delta_{u,1} = \delta$. From $R_{\text{th}}^{\text{Bi0}} = p_0 (p_2 p_1 + p_1 - 1)$ and $K = p_0 p_1 p_2$, Eq. (2) gives $\delta^{\text{Bi0}} = \frac{p_1 - 1}{p_1 p_2}$, $\delta_{u,0}^{\text{Bi0}} = p_2 - 1 + p_2 \delta^{\text{Bi0}}$, and $\delta_{u,1}^{\text{Bi0}} = \delta^{\text{Bi0}}$ (matching lines 572–575 of Section IV-A), while `Bi2` has the dual expressions with $p_0$ and $p_2$ interchanged (matching lines 587–590).
   - **Counterexample**: At $(p_0, p_1, p_2) = (2, 2, 3)$, $\delta^{\text{Bi0}} = \frac{1}{6} \ne \frac{1}{4}$, $\delta_{u,0}^{\text{Bi0}} = \frac{5}{2} \ne \frac{1}{6}$, and $\delta_{u,1}^{\text{Bi0}} = \frac{1}{6} \ne \frac{4}{3}$, verified in `erratum_tableI_bi0_swap` and `erratum_tableI_bi2_swap` (`Papers/arxiv_2411_14980/BivariateCodes.lean`).

## Source & Attribution

- **Title**: *Generalized Multivariate Polynomial Codes for Distributed Matrix-Matrix Multiplication*
- **Author(s)**: Jesús Gómez-Vilardebó, Burak Hasırcıoğlu, Deniz Gündüz
- **Copyright**: Copyright © 2024 Jesús Gómez-Vilardebó, Burak Hasırcıoğlu, Deniz Gündüz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.14980 (`arXiv:2411.14980v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, algebraic identities, decodability theorems, trade-off inequalities, and probability distribution formulas are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Included**:
  - Block-partitioned matrix multiplication decomposition into $K = p_0 p_1 p_2$ block products (Section II, Eq. (1)) and single-server vs. coded complexity, download, and upload overhead identities (Section II, Eqs. (2)–(5)).
  - Univariate entangled polynomial codes (`epc`, Section III, Table I Row 1): mixed-radix coefficient recovery, degree bound, univariate Lagrange interpolation decoder from $R_{\mathrm{th}}^{\mathrm{epc}} = p_1 p_2 p_0 + p_1 - 1$ evaluation points (including $1, \dots, R_{\mathrm{th}}^{\mathrm{epc}}$ in characteristic zero), and closed-form overhead formulas.
  - Bivariate polynomial codes (`Bi0` and dual `Bi2`, Section IV-A, Table I Rows 2–3): bivariate/univariate encodings, transpose duality between `Bi0` and `Bi2`, bidegree bounds, tensor-product Lagrange decoding on Cartesian grids $\mathcal{X} \times \mathcal{Y}$, and exact overhead formulas.
  - Trivariate polynomial codes (`Tri`, Section IV-B, Table I Row 4): trivariate encodings, tridegree bounds, 3D tensor-product Lagrange decoding on $\mathcal{X} \times \mathcal{Y} \times \mathcal{Z}$, 1D monomial curve specialization $(x, y, z) = (y^{p_1 p_2}, y, y^{p_1})$ recovering `epc`, and exact overhead formulas.
  - Cross-scheme overhead trade-off inequalities (Sections II–IV), the shifted-exponential subtask completion cumulative distribution function $F_i(t) = 1 - \exp(-\lambda K (t - T_0 / K))$ for $t \ge T_0 / K$, overhead-constrained feasibility in Problem (6) (Section V), and concrete non-degenerate $4 \times 4$ rational matrix decoding witnesses.
- **Not formalized**:
  - The empirical Monte Carlo simulation plot in Figure 2 (`fig:Average-completion-time`, Section V) comparing simulated average completion times for $N = 300$ workers.

## Module Map

- `Papers.arxiv_2411_14980` (`Papers/arxiv_2411_14980.lean`): top-level umbrella importing all modules below.
- `Papers.arxiv_2411_14980.BlockPartition` (`Papers/arxiv_2411_14980/BlockPartition.lean`): block matrix extraction/assembly, Eq. (1) block product theorem, and Eqs. (2)–(5) cost and overhead identities.
- `Papers.arxiv_2411_14980.UnivariateEPC` (`Papers/arxiv_2411_14980/UnivariateEPC.lean`): univariate entangled polynomial codes (`epc`), Lagrange interpolation decoder, and Table I Row 1 overheads.
- `Papers.arxiv_2411_14980.BivariateCodes` (`Papers/arxiv_2411_14980/BivariateCodes.lean`): bivariate polynomial codes (`Bi0` and dual `Bi2`), Cartesian-product Lagrange decoders, transpose duality, and Table I Rows 2–3 overheads.
- `Papers.arxiv_2411_14980.TrivariateCodes` (`Papers/arxiv_2411_14980/TrivariateCodes.lean`): trivariate polynomial codes (`Tri`), 3D Cartesian-product Lagrange decoder, 1D curve reduction to `epc`, and Table I Row 4 overheads.
- `Papers.arxiv_2411_14980.TradeoffAndLatency` (`Papers/arxiv_2411_14980/TradeoffAndLatency.lean`): cross-scheme curve specialization, overhead dominance inequalities, shifted-exponential subtask CDF, and non-degenerate $4 \times 4$ rational matrix witnesses.
- `## Formalization Notes`: source typographical discrepancies identified during formalization, with verified Lean counterexamples.
