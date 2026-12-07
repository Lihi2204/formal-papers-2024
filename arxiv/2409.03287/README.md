# On the $\mathcal{ABS}$ Spectrum and Energy of Graphs (`arXiv:2409.03287`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following four statement discrepancies in `abse.tex` (`arXiv:2409.03287`, dated 2024-09-05) were identified during formalization, verified via compiling counterexamples on genuine `SimpleGraph` instances in [`Errata.lean`](Papers/arxiv_2409_03287/Errata.lean), and repaired in the corresponding formal statements.

### 1. Vertex-Count Identity in Theorem 2.1

- **Source location**: `abse.tex`, Section 2, Theorem 2.1 (lines 81 and 84).
- **Note**: The theorem states that all $\mathcal{ABS}$ eigenvalues of an $n$-vertex graph $G$ are equal if and only if $G \cong p K_2 \cup q K_1$ with $p + q = n$. Because $p$ copies of $K_2$ and $q$ copies of $K_1$ together have $2p + q$ vertices, $p + q = n$ fails whenever $p \ge 1$. For instance, $G = K_2$ (`⊤ : SimpleGraph (Fin 2)`) has $n = 2$ and $\eta_1 = \eta_2 = 0$, whereas $p + q = 2$ and $2p + q = 2$ would force $p = 0, q = 2$ ($2 K_1 \not\cong K_2$).
- **Counterexample and formalization**:
  - Counterexample: `erratum_one_eig_counterexample_K2` in [`Errata.lean`](Papers/arxiv_2409_03287/Errata.lean).
  - Amended statement: `all_absEigenvalues_eq_iff` in [`EigenvalueCharacterization.lean`](Papers/arxiv_2409_03287/EigenvalueCharacterization.lean) replaces $p + q = n$ with $2p + q = |V|$.

### 2. Isolated-Vertex Boundary Case in Lemma 3.1, Theorem 3.1, and Theorem 3.3

- **Source location**: `abse.tex`, Section 3, Lemma 3.1 (line 163), Theorem 3.1 (line 173), and Theorem 3.3 (line 200).
- **Note**: Each result characterizes equality (constant row sums of $\mathcal{AS}(G)$, $\eta_1(G) = \frac{2\mathcal{ABS}(G)}{n}$, and $\sqrt{\delta(\delta - 1)} = \eta_1(G) = \sqrt{\Delta(\Delta - 1)}$) by "$G$ is a regular graph", without excluding graphs with isolated vertices ($\delta(G) = 0$). For $G = K_2 \cup K_1$ (`pK2UnionqK1 1 1` on $3$ vertices, $\delta = 0, \Delta = 1$), $\mathcal{AS}(G) = 0$, so all row sums equal $0$, $\eta_1(G) = 0 = \frac{2\mathcal{ABS}(G)}{3}$, and $\sqrt{\delta(\delta - 1)} = 0 = \eta_1(G) = \sqrt{\Delta(\Delta - 1)}$, even though $K_2 \cup K_1$ is non-regular.
- **Counterexample and formalization**:
  - Counterexample: `erratum_isolated_vertex_counterexample_K2_union_K1` in [`Errata.lean`](Papers/arxiv_2409_03287/Errata.lean).
  - Amended statements: `rowSums_absMatrix_const_iff_of_one_le_minDegree`, `rowSums_absMatrix_const_iff`, `two_mul_absIndex_div_card_eq_absSpectralRadius_iff_of_one_le_minDegree`, `two_mul_absIndex_div_card_eq_absSpectralRadius_iff`, `absSpectralRadius_eq_minDegree_and_maxDegree_bounds_iff_of_one_le_minDegree`, and `absSpectralRadius_eq_minDegree_and_maxDegree_bounds_iff` in [`SpectralRadiusBounds.lean`](Papers/arxiv_2409_03287/SpectralRadiusBounds.lean) assume $1 \le \delta(G)$ for the regular characterization and include $p K_2 \cup q K_1$ ($2p + q = |V|$) in the unconditional characterization.

### 3. Complete-Graph Equality Case in Theorem 3.2

- **Source location**: `abse.tex`, Section 3, Theorem 3.2 (lines 186 and 197).
- **Note**: Theorem 3.2 states that equality holds in
  $$\sqrt{\frac{2(m - H(G))}{n}} \le \eta_1(G) \le \sqrt{\frac{2(n - 1)}{n}(m - H(G))}$$
  if and only if $n$ is even and $G \cong \frac{n}{2} K_2$, asserting on line 197 that right equality forces $\eta_1^2 = \eta_2^2 = \dots = \eta_n^2$ and excludes $G \cong K_n$. In fact, right equality only requires $\eta_2 = \dots = \eta_n = -\frac{\eta_1}{n - 1}$, which holds for every complete graph $K_n$ ($n \ge 2$). For $G = K_3$ ($n = 3$ odd, $\delta = 2 \ge 1$), $\eta_1(K_3) = \sqrt{2} = \sqrt{\frac{2(3 - 1)}{3}(3 - \frac{3}{2})}$.
- **Counterexample and formalization**:
  - Counterexample: `erratum_lbe1_right_equality_K3` in [`Errata.lean`](Papers/arxiv_2409_03287/Errata.lean).
  - Amended statements: `absSpectralRadius_eq_left_bound_iff` and `absSpectralRadius_eq_right_bound_iff` in [`EnergyBounds.lean`](Papers/arxiv_2409_03287/EnergyBounds.lean) separate the lower equality ($n$ even and $G \cong \frac{n}{2} K_2$) from the upper equality ($n$ even and $G \cong \frac{n}{2} K_2$, or $G \cong K_{|V|}$).

### 4. Parameter Condition $\lambda = \mu$ in Theorem 4.2

- **Source location**: `abse.tex`, Section 4, Theorem 4.2 (lines 278 and 293).
- **Note**: Theorem 4.2 asserts that under $m = H(G)$ or $2(m - H(G)) \ge n$, equality in
  $$\mathcal{E}_{\mathcal{ABS}}(G) \le \frac{2\mathcal{ABS}(G)}{n} + \sqrt{(n - 1)\left(2m - 2H(G) - \frac{4\mathcal{ABS}(G)^2}{n^2}\right)}$$
  holds if and only if $G \cong p K_2 \cup q K_1$ ($2p + q = n$), $G \cong K_n$, or $G$ is a non-complete strongly regular graph, claiming on line 293 that every non-complete strongly $k$-regular graph satisfies $|\eta_j| = \sqrt{\frac{(n - k)(k - 1)}{n - 1}}$ for $j = 2, \dots, n$. In a connected non-complete strongly regular graph $\mathrm{SRG}(n, k, \lambda, \mu)$, the two restricted adjacency eigenvalues $r > 0 > s$ satisfy $|r| = |s|$ if and only if $r + s = \lambda - \mu = 0$, i.e., $\lambda = \mu$ (and connectedness requires $\mu > 0$). For the 5-cycle $C_5 = \mathrm{SRG}(5, 2, 0, 1)$, $\lambda = 0 \ne 1 = \mu$ and equality fails, whereas for the Hamming graph $K_4 \square K_4 = \mathrm{SRG}(16, 6, 2, 2)$, $\lambda = \mu = 2 > 0$ and equality holds.
- **Counterexample and formalization**:
  - Counterexample and positive witness: `erratum_srg_bound_equality_fails_C5` and `squareGridGraph_fin_four_attains_srg_energy_bound` in [`Errata.lean`](Papers/arxiv_2409_03287/Errata.lean).
  - Amended statement: `absEnergy_eq_srg_bound_iff` in [`StronglyRegularEnergyBounds.lean`](Papers/arxiv_2409_03287/StronglyRegularEnergyBounds.lean) restricts the strongly regular equality disjunct to connected non-complete strongly regular graphs with equal parameters $\lambda = \mu$ ($0 < \mu$ and $k + 1 < |V|$).

## Source & Attribution

- **Title**: *On the $\mathcal{ABS}$ spectrum and energy of graphs*
- **Author(s)**: Swathi Shetty, B. R. Rakshith, Sayinath Udupa N. V.
- **Copyright**: Copyright © 2024 Swathi Shetty, B. R. Rakshith, Sayinath Udupa N. V. (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.03287v1 (`arXiv:2409.03287v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, spectral moment identities, eigenvalue characterizations, spectral radius bounds, and energy bounds in Sections 1–4 of `arXiv:2409.03287` (`abse.tex`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2409_03287`. Section 5 of the preprint presents empirical linear regressions of experimental boiling points and $\pi$-electron energies against $\mathcal{E}_{\mathcal{ABS}}$ on 21 benzenoid hydrocarbons without mathematical theorems or proofs and is outside the scope of this formalization.

Four minor statement discrepancies in Sections 2–4 (concerning vertex-count arithmetic, isolated-vertex boundary cases, complete-graph equality in the upper harmonic spectral radius bound, and the parameter condition $\lambda = \mu$ for strongly regular equality in the energy upper bound) are amended in the main theorems and accompanied by compiling counterexamples in `Papers/arxiv-2409.03287/Errata.lean`; see `## Formalization Notes`.

## Module Map

| Preprint Section / Results | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: weights, indices, matrices, spectrum, energy; Section 2, Prop. 2.1 | [`Defs.lean`](Papers/arxiv_2409_03287/Defs.lean) | `absWeight`, `harmonicWeight`, `sumConnectivityWeight`, `absIndex`, `harmonicIndex`, `sumConnectivityIndex`, `SimpleGraph.abcIndex`, `absMatrix`, `absEigenvalues`, `absSpectralRadius`, `absEnergy`, `pK2UnionqK1`, `pStarUnionqK2UnionrK1`, `pBipartiteUnionqK2UnionrK1`, `sum_absEigenvalues_eq_zero`, `sum_absEigenvalues_sq_eq`, `sum_lt_absEigenvalues_mul_eq` |
| Matrix prerequisites: Lemmas 2.1, 2.2, 2.3, 3.2, 4.1, 4.2 | [`SpectralMatrixTools.lean`](Papers/arxiv_2409_03287/SpectralMatrixTools.lean) | `cauchy_interlacing_submatrix`, `realSpectralRadius_mono_of_nonneg`, `realSpectralRadius_lt_of_isIrreducible`, `blockDilation_eigenvalues_symm`, `blockDilation_eigenvalues_eq_singularValues`, `eigenvalue_le_of_mulVec_le_of_isIrreducible`, `connected_regular_isSRG_iff_hasThreeEigenvalues`, `spread_ge_two_mul_sqrt_row_sq_sum` |
| Section 2: Theorems 2.1–2.5, Corollaries 2.1–2.2 | [`EigenvalueCharacterization.lean`](Papers/arxiv_2409_03287/EigenvalueCharacterization.lean) | `all_absEigenvalues_eq_iff`, `neg_one_lt_min_absEigenvalue_iff`, `min_absEigenvalue_eq_complete_iff`, `card_absEigenvalueFinset_eq_two_iff`, `isBipartite_iff_eigenvalues₀_symm_of_pos`, `isBipartite_iff_absEigenvalues_symm`, `connected_isBipartite_card_absEigenvalueFinset_eq_three_iff` |
| Section 3: Lemma 3.1, Theorems 3.1, 3.3–3.4 | [`SpectralRadiusBounds.lean`](Papers/arxiv_2409_03287/SpectralRadiusBounds.lean) | `rowSums_absMatrix_const_iff`, `two_mul_absIndex_div_card_le_absSpectralRadius`, `two_mul_absIndex_div_card_eq_absSpectralRadius_iff`, `sqrt_minDegree_le_absSpectralRadius`, `absSpectralRadius_le_sqrt_maxDegree`, `absSpectralRadius_eq_minDegree_and_maxDegree_bounds_iff`, `sumConnectivitySpectralRadius_mul_inf_le_absSpectralRadius`, `absSpectralRadius_le_sumConnectivitySpectralRadius_mul_sup` |
| Section 3: Theorems 3.5–3.6 & Zhou–Trinajstić Cor. 1 | [`IndexAndUnicyclicBounds.lean`](Papers/arxiv_2409_03287/IndexAndUnicyclicBounds.lean) | `two_mul_sumConnectivityIndex_div_card_le_sumConnectivitySpectralRadius`, `sumConnectivitySpectralRadius_le_sqrt_randicIndex`, `sumConnectivityIndex_bound_le_absSpectralRadius`, `absSpectralRadius_le_randicIndex_bound`, `absSpectralRadius_le_of_isUnicyclic_of_five_le_egirth` |
| Section 3, Theorem 3.2 | [`EnergyBounds.lean`](Papers/arxiv_2409_03287/EnergyBounds.lean) | `absSpectralRadius_bounds_of_one_le_minDegree`, `absSpectralRadius_eq_left_bound_iff`, `absSpectralRadius_eq_right_bound_iff` |
| Section 4, Theorem 4.1(i)–(ii) | [`HarmonicEnergyBounds.lean`](Papers/arxiv_2409_03287/HarmonicEnergyBounds.lean) | `two_mul_sqrt_sub_harmonicIndex_le_absEnergy`, `absEnergy_eq_two_mul_sqrt_sub_harmonicIndex_iff`, `absEnergy_le_sqrt_two_mul_card_mul_sub_harmonicIndex`, `absEnergy_eq_sqrt_two_mul_card_mul_sub_harmonicIndex_iff` |
| Section 4: Theorem 4.2 | [`StronglyRegularEnergyBounds.lean`](Papers/arxiv_2409_03287/StronglyRegularEnergyBounds.lean) | `absEnergy_le_srg_bound`, `absEnergy_eq_srg_bound_iff` |
| Section 4: Lemma 4.3, Theorem 4.3 | [`SpreadAndComparison.lean`](Papers/arxiv_2409_03287/SpreadAndComparison.lean) | `spread_absEigenvalues_bounds`, `absEnergy_le_star_bound`, `absEnergy_eq_star_bound_iff` |
| Section 4: Theorem 4.4 | [`AbcEnergyComparison.lean`](Papers/arxiv_2409_03287/AbcEnergyComparison.lean) | `absEnergy_ge_sqrt_two_div_card_mul_abcEnergy` |
| Source discrepancy counterexamples & non-vacuity witnesses | [`Errata.lean`](Papers/arxiv_2409_03287/Errata.lean) | `erratum_one_eig_counterexample_K2`, `erratum_isolated_vertex_counterexample_K2_union_K1`, `erratum_lbe1_right_equality_K3`, `erratum_srg_bound_equality_fails_C5`, `squareGridGraph_fin_four_attains_srg_energy_bound` |
