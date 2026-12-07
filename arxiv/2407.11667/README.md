# Limit Theorems for Walks and Triangles on Erdős–Rényi Random Graphs with Large Interaction Radius

> This formalization is of v7 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2407.11667` (`LTWT-06-26.tex`,
2026-06-04 revision) in `namespace Papers.arxiv_2407_11667` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Limit theorems for walks and triangles on Erdős–Rényi random graphs with large interaction radius*
- **Author(s)**: O. Khorunzhiy
- **Copyright**: Copyright © 2026 O. Khorunzhiy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.11667 (`arXiv:2407.11667v7`, `LTWT-06-26.tex` revision of 2026-06-04); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, combinatorial bijections, continuum integral identities, asymptotic cumulant
limits, distributional limit theorems, almost-sure finite-degree theorems, quadrangle separation
results, and exponential random graph free-energy results in Sections 1–8 of `LTWT-06-26.tex` are
formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Several printed formulas in `LTWT-06-26.tex` contain repairable typographical or normalization
discrepancies, and Theorem 6.3(b) states existence and exponential integrability of a
one-dimensional jump law `P_ζ` as a conditional (`If ...`) hypothesis whose moments grow
super-factorially on unbounded polynomial profiles such as
`ψ(x) = √(x² + 1)`. In each such instance, this formalization proves both a formal discrepancy or
obstruction theorem on the canonical graph/profile carriers and the sharp repaired mathematical
statement; see [Formalization Notes](#formalization-notes) for the full catalog with `LTWT-06-26.tex` line citations.
In Section 8.2, the heuristic double-limit bound `(8.16)`—explicitly designated as a conjecture in
`LTWT-06-26.tex:4161–4170` via the unpublished preprint `arXiv:2007.00379`—is accompanied by an
unconditional non-asymptotic Chernoff/MGF summability theorem
(`Papers.arxiv_2407_11667.summable_normalizedDenseOneFreeEnergy_of_expIntegrable`) proved under
standard Lean axioms whenever the jump law `walkJumpMeasure ψ` admits an exponential moment.

## Module Architecture

| Module | Contents | Source Sections |
| :--- | :--- | :--- |
| `Papers/arxiv-2407.11667.lean` | Umbrella export of all 21 submodules | Sections 1–8 |
| `Papers/arxiv-2407.11667/Defs.lean` | `Vertex n`, `IsInteractionProfile`, `benchmarkProfile`, `erdosRenyiRadiusMeasure`, `weightedAdjMatrix`, `openWalkCount`, `closedWalkCount`, `weightedTriangleCount`, `avgVertexDegree`, `quadrangleCount` | Sections 1–3, 5–6 |
| `Papers/arxiv-2407.11667/Regimes.lean` | `IsLargeRadiusLimit` and all dense, dilute, sparse, Poisson, Gaussian-sparse, and finite-degree scaling regimes with polynomial existence witnesses | Sections 2, 6 |
| `Papers/arxiv-2407.11667/KernelFourier.lean` | Continuum convolution, Fourier transforms, Plancherel identities for `triangleFourierIntegral`, `doubleTriangleFourierIntegral`, and `quadrangleFourierIntegral` | Sections 2.2, 5.2, 6.4 |
| `Papers/arxiv-2407.11667/DiscreteKernels.lean` | Lattice kernel bounds and discrete Fourier helpers | Sections 4, 5 |
| `Papers/arxiv-2407.11667/GraphRiemannSums.lean` | Connected-graph lattice Riemann-sum convergence `tendsto_connectedGraph_embedding_sum_div` and specializations to edges, triangles, double-triangles, and quadrangles | Sections 4.1, 5.2, 6.4 |
| `Papers/arxiv-2407.11667/MixedCumulants.lean` | Partition Möbius cumulants, Carleman moment determinacy, method-of-cumulants Gaussian/Poisson/compound-Poisson convergence, and `(2p)`-th central-moment tail bounds | Sections 1, 3.1, 3.3, 6 |
| `Papers/arxiv-2407.11667/PruferEnumeration.lean` | Colored Prüfer sequence bijections, `maxTreeDiagramCount`, `denseWalkCumulantLimitZero`, `denseWalkCumulantLimitOne`, `homogTriangleTreePoly`, `criticalCoupling`, and Bernoulli moment identity | Sections 2, 7, 8 |
| `Papers/arxiv-2407.11667/WalkDiagrams.lean` | Normalized walk diagrams `WalkDiagram k q` and exact cumulant-to-e-connected-diagram expansion `(3.9)` | Sections 3.1–3.3 |
| `Papers/arxiv-2407.11667/WalkTrees.lean` | Heterogeneous walk diagrams, incidence graph `incGraph`, `(E, V)` plane bounds, tree characterizations, and `2^{k - 1}` minimal walk-tree enumeration | Section 4.1 |
| `Papers/arxiv-2407.11667/WalkTreeBijection.lean` | Exact bijection `heteroMaxWalkTreeRootedEquiv` between rooted maximal walk-tree diagrams and decorated rooted forests | Sections 7.1–7.2 |
| `Papers/arxiv-2407.11667/WalkTreeEnumeration.lean` | Proof of `(7.6)`, `(2.11)/(7.2)/(7.5)`, multiplicity sum `(2.18)`, and small-order dilute polynomials `(2.20)` | Sections 2.1, 7.1–7.2 |
| `Papers/arxiv-2407.11667/TriangleDiagrams.lean` | Normalized triangle diagrams `TriDiagram k` and exact cumulant-to-e-connected-diagram expansion `(5.2)` | Section 5.1 |
| `Papers/arxiv-2407.11667/TriangleTrees.lean` | Cluster/dual-graph block structure, minimal `K_3` diagrams (`6^{k - 1}`), and `(E, V)` bound `2 V ≤ E + 3` for triangle diagrams | Section 5.1 |
| `Papers/arxiv-2407.11667/TriangleTreeBijection.lean` | Exact bijection `maxTriTreeRootedEquiv` between rooted maximal triangle-tree diagrams and decorated rooted forests | Section 7.3 |
| `Papers/arxiv-2407.11667/TriangleTreeEnumeration.lean` | Proof of `(7.13)` (`card_maxTriTreeDiagrams`), general `(k, u)` collapse fiber identity `sum_superTriangleTrees_pow`, and `k = 1, 2` spatial-integral evaluations | Sections 2.2, 5.2, 7.3 |
| `Papers/arxiv-2407.11667/WalkCumulants.lean` | Lemma 4.1, Lemma 4.2, Theorems 2.1 and 2.2, Section 2.1 Remarks 1–3, and discrepancy witnesses for `(2.12)–(2.13)` and `(2.20)` | Sections 2.1, 4 |
| `Papers/arxiv-2407.11667/TriangleCumulants.lean` | Lemma 5.1, Lemma 5.2, and Theorem 2.3 (`(2.21)–(2.24)`) for `closedWalkCount` and `weightedTriangleCount` across dense, dilute, and sparse regimes | Sections 2.2, 5.1–5.2 |
| `Papers/arxiv-2407.11667/TriangleRemarks.lean` | Section 2.2 Remarks 1–3 (constant-concentration sparse limit, Fourier formulas `(2.25)–(2.26)`, classical `ψ = 0, R = N` limits `(2.27)–(2.28)`), and discrepancy witnesses for `(2.25)–(2.26)` | Section 2.2 |
| `Papers/arxiv-2407.11667/LimitTheorems.lean` | Theorem 6.1 (walk CLTs), Theorem 6.2 (triangle CLTs and `(6.9)` scale witness), Theorem 6.3(a) (Poisson limit), and Theorem 6.3(b) (`triangleJumpMeasure` moment convergence, conditional compound Poisson limit, and exponential-moment obstruction on `benchmarkProfile`) | Sections 6.1–6.3 |
| `Papers/arxiv-2407.11667/FiniteDegree.lean` | Theorem 6.4 (`Measure.infinitePi` almost-sure convergence of `avgVertexDegree` and divergence of `weightedTriangleCount`), logarithmic regime convergence in probability, and quadrangle asymptotics `(6.25)–(6.27)` | Section 6.4 |
| `Papers/arxiv-2407.11667/FreeEnergy.lean` | Exponential random graph partition functions `(8.1)–(8.5)`, critical coupling `summable_denseFreeEnergyTerm_iff`, dilute divergence, sparse closed-form sum, `(8.11)–(8.14)` Bernoulli/jump bounds and compound Poisson limit, and `(8.17)` subcritical summability | Section 8 |

## Headline Formalized Results

- **Theorems 2.1 & 2.2 (Walk Cumulant Asymptotics)**:
  `Papers.arxiv_2407_11667.tendsto_cumulant_openWalkCount_zero_dense`,
  `Papers.arxiv_2407_11667.tendsto_cumulant_openWalkCount_zero_dilute`,
  `Papers.arxiv_2407_11667.tendsto_cumulant_openWalkCount_zero_sparse`,
  `Papers.arxiv_2407_11667.tendsto_cumulant_openWalkCount_one_dense`,
  `Papers.arxiv_2407_11667.tendsto_cumulant_openWalkCount_one_dilute`,
  `Papers.arxiv_2407_11667.tendsto_cumulant_openWalkCount_one_sparse`.
- **Theorem 2.3 & Remarks 1–3 (Triangle Cumulant Asymptotics)**:
  `Papers.arxiv_2407_11667.tendsto_cumulant_closedWalkCount_three_dense`,
  `Papers.arxiv_2407_11667.tendsto_cumulant_closedWalkCount_three_dilute`,
  `Papers.arxiv_2407_11667.tendsto_cumulant_closedWalkCount_three_sparse`,
  `Papers.arxiv_2407_11667.tendsto_cumulant_weightedTriangleCount_dense`,
  `Papers.arxiv_2407_11667.tendsto_cumulant_weightedTriangleCount_dilute`,
  `Papers.arxiv_2407_11667.tendsto_cumulant_weightedTriangleCount_sparse`,
  `Papers.arxiv_2407_11667.tendsto_cumulant_closedWalkCount_three_constantConcSparse`,
  `Papers.arxiv_2407_11667.tendsto_cumulant_closedWalkCount_three_zeroProfile_dense`,
  `Papers.arxiv_2407_11667.tendsto_cumulant_closedWalkCount_three_zeroProfile_dilute`,
  `Papers.arxiv_2407_11667.tendsto_cumulant_closedWalkCount_three_zeroProfile_sparse`.
- **Section 7 Tree-Diagram Enumeration Formulas**:
  `Papers.arxiv_2407_11667.card_heteroMaxTreeDiagrams`,
  `Papers.arxiv_2407_11667.card_maxWalkTreeDiagrams`,
  `Papers.arxiv_2407_11667.sum_maxWalkTreeDiagrams_prod_mult`,
  `Papers.arxiv_2407_11667.card_maxTriTreeDiagrams`,
  `Papers.arxiv_2407_11667.sum_superTriangleTrees_pow`.
- **Theorems 6.1–6.4 (Gaussian, Poisson, Compound Poisson, and Almost-Sure Finite-Degree Limits)**:
  `Papers.arxiv_2407_11667.tendsto_map_openWalkCount_dense_gaussian`,
  `Papers.arxiv_2407_11667.tendsto_map_openWalkCount_dilute_gaussian`,
  `Papers.arxiv_2407_11667.tendsto_map_openWalkCount_sparse_gaussian`,
  `Papers.arxiv_2407_11667.tendsto_map_closedWalkCount_three_dense_gaussian`,
  `Papers.arxiv_2407_11667.tendsto_map_closedWalkCount_three_dilute_gaussian`,
  `Papers.arxiv_2407_11667.tendsto_map_closedWalkCount_three_sparse_gaussian`,
  `Papers.arxiv_2407_11667.tendsto_map_weightedTriangleCount_sparse_gaussian`,
  `Papers.arxiv_2407_11667.tendsto_map_weightedTriangleCount_zero_poisson`,
  `Papers.arxiv_2407_11667.tendsto_cumulant_and_moment_weightedTriangleCount_one_poisson`,
  `Papers.arxiv_2407_11667.tendsto_map_weightedTriangleCount_compoundPoisson_of_jumpLaw`,
  `Papers.arxiv_2407_11667.ae_tendsto_avgVertexDegree_and_triangleCount_pow`,
  `Papers.arxiv_2407_11667.exists_triangle_quadrangle_separation_regime`.
- **Section 8 (Free Energy, Critical Coupling, and Compound Poisson Upper Bounds)**:
  `Papers.arxiv_2407_11667.cgf_openWalkCount_logisticEdgeMeasure`,
  `Papers.arxiv_2407_11667.cgf_openWalkCount_erdosRenyiRadiusMeasure`,
  `Papers.arxiv_2407_11667.tendsto_gibbsFreeEnergy_zero_div`,
  `Papers.arxiv_2407_11667.summable_denseFreeEnergyTerm_iff`,
  `Papers.arxiv_2407_11667.not_summable_diluteFreeEnergyTerm_of_lt`,
  `Papers.arxiv_2407_11667.hasSum_sparseFreeEnergyTerm_zero`,
  `Papers.arxiv_2407_11667.denseWalkCumulantLimitOne_le_walkJumpSumMoment`,
  `Papers.arxiv_2407_11667.tendsto_walkJumpSumMeasure_compoundPoisson`,
  `Papers.arxiv_2407_11667.summable_normalizedDenseOneFreeEnergy_of_expIntegrable`.

## Formalization Notes

This document records statement discrepancies identified in
`LTWT-06-26.tex` (`arXiv:2407.11667`, 2026-06-04 revision),
together with the corresponding discrepancy/obstruction theorems and repaired statements proved
under standard Lean axioms in `namespace Papers.arxiv_2407_11667`.

### 1. Homogeneous Dilute Walk Polynomial `(2.12)–(2.13)` (`LTWT-06-26.tex:824–835`)

- **Printed statement**: Equations `(2.12)–(2.13)` write
  `\Phi_k^{(q, 2)}(s) = \sum_{l = 1}^{k (q - 1) + 1} s^l \phi_k^{(q, l)}` with
  `\phi_k^{(q, l)} = 2^{k - 1} V_0^{l - k + 1} (l - k + 1)^{k - 2} \sum_{r_1 + \dots + r_k = l} \prod_{i = 1}^k r_i T^{(q)}(r_i)`.
- **Analysis**: Each single-walk tree contraction of `r_i` edges has `r_i + 1` vertices, so
  gluing `k` contracted walks at single shared vertices produces a tree with `E = l - k + 1` edges
  (hence dilution power `s^{E - 1} = s^{l - k}`, with `l` ranging up to `k q` rather than
  `k (q - 1) + 1`). At `(k, q) = (1, 2)`, `(2.12)–(2.13)` evaluates to `s^2 V_0^2 + s V_0` rather
  than `s V_0^2 + V_0`. Moreover, for `k ≥ 2` and `q ≥ 2`, two non-minimal contracted walks can
  share more than one edge while keeping the quotient graph a tree (at `(k, q) = (2, 2)`, the `2`
  full-overlap `E = 2, V = 3` path diagrams contribute an additional `2 s V_0^2` term beyond
  single-vertex gluings).
- **Lean discrepancy witnesses**:
  `Papers.arxiv_2407_11667.printedDiluteWalkPolyZero_one_two_ne`,
  `Papers.arxiv_2407_11667.printedDiluteWalkPolyZero_two_two_ne`.
- **Repaired Lean formulation**: `Papers.arxiv_2407_11667.diluteWalkCumulantLimitZero` sums
  `s^{E(D) - 1} V_0^{E(D)}` over all tree-type walk diagrams `D : WalkDiagram k q` (`D.IsTreeDiagram`),
  proved as the exact dilute cumulant limit in
  `Papers.arxiv_2407_11667.tendsto_cumulant_openWalkCount_zero_dilute`.

### 2. Small-Order Inhomogeneous Dilute Walk Polynomials `(2.20)` (`LTWT-06-26.tex:963–967`)

- **Printed statement**: Equation `(2.20)` lists `\Xi_1^{(2, 2)}(s) = s V_1 + V_2` and
  `\Xi_2^{(2, 2)}(s) = 8 s^2 V_1^2 V_2 + 8 s V_1 V_3 + 2 V_4`.
- **Analysis**: A loopless 2-step open walk with distinct endpoints has `E = 2` edges of
  multiplicity `1`, contributing `s V_1^2` rather than `s V_1` at `k = 1`. At `k = 2`, the `2`
  tree-type diagrams with `V = 3, E = 2` and both edges of multiplicity `2` contribute an
  additional `2 s V_2^2` term, giving `8 s^2 V_1^2 V_2 + s (8 V_1 V_3 + 2 V_2^2) + 2 V_4`.
- **Lean discrepancy witnesses**:
  `Papers.arxiv_2407_11667.diluteWalkCumulantLimit_one_two_ne_printed`,
  `Papers.arxiv_2407_11667.diluteWalkCumulantLimit_two_two_ne_printed`.
- **Repaired Lean evaluations**:
  `Papers.arxiv_2407_11667.diluteWalkCumulantLimit_one_two`,
  `Papers.arxiv_2407_11667.diluteWalkCumulantLimit_two_two`.

### 3. Section 2.2 Remark 2 Fourier Specializations `(2.25)–(2.26)` (`LTWT-06-26.tex:1149–1176`)

- **Printed statements**:
  1. Equation `(2.25)` prints `\Theta_1^{(\alpha, \mathrm{i})} = \frac{1}{2 \pi} \int (\tilde h_2^{(\alpha)}(p))^3 dp`
     (with multiplicity index `2` instead of `1`) and prints prefactor `9 / \pi` in
     `\Theta_2^{(\alpha, \mathrm{i})}` instead of `9 / (2 \pi^2)`.
  2. Equation `(2.26)` prints `+ 3 s \Theta_1^{(\alpha, \mathrm{i})}` in
     `\Theta_2^{(\alpha, \mathrm{ii})}(s)` instead of `+ 6 s \tilde H_2^{(\alpha, 3)}` (there are
     `6^{2 - 1} = 6` minimal two-triangle `K_3` diagrams, each with all three edges of multiplicity `2`).
- **Lean discrepancy witnesses**:
  `Papers.arxiv_2407_11667.denseTriCumulantLimit_one_ne_printed`,
  `Papers.arxiv_2407_11667.denseTriCumulantLimit_two_ne_printed`,
  `Papers.arxiv_2407_11667.diluteTriCumulantLimit_two_ne_printed`.
- **Repaired Lean theorems**:
  `Papers.arxiv_2407_11667.denseTriCumulantLimit_one_eq_fourier`,
  `Papers.arxiv_2407_11667.denseTriCumulantLimit_two_eq_fourier`,
  `Papers.arxiv_2407_11667.diluteTriCumulantLimit_one_eq`,
  `Papers.arxiv_2407_11667.diluteTriCumulantLimit_two_eq`.

### 4. Homogeneous Triangle-Tree Polynomial `(2.28)` Prefactor (`LTWT-06-26.tex:1196–1204`)

- **Printed statement**: Equation `(2.28)` writes prefactor
  `\frac{k!}{3} \sum_{u = 1}^k s^u 6^{u - 1} (2 u + 1)^{u - 2} \dots` for the classical homogeneous
  Erdős–Rényi (`\psi = 0, R = N`) dilute triangle cumulant polynomial.
- **Analysis**: Collapsing `k` oriented triangles onto `u` distinct triangles fixes the cyclic
  orientations of the `k - u` collapsed copies (`6^{k - u}` choices) while the `u`-triangle maximal
  tree count `t_u^{(3)} = 2^{u - 1} 3^u (2 u + 1)^{u - 2}` supplies `2^{u - 1} 3^u = \frac{1}{2} 6^u`,
  yielding the `u`-independent overall prefactor `\frac{1}{2} 6^k k!`. At `(k, s) = (1, 1)` and
  `(2, 1)`, the printed prefactor evaluates to `1 / 3 ≠ 1` and `4 ≠ 42`.
- **Lean discrepancy witness**:
  `Papers.arxiv_2407_11667.printedTrianglePrefactor_ne_homogTriangleTreePoly`.
- **Repaired Lean formulation**:
  `Papers.arxiv_2407_11667.homogTriangleTreePoly` (`homogTriangleTreePoly_eq_factored`),
  proved equal to the exact super-triangle-tree generating sum in
  `Papers.arxiv_2407_11667.sum_superTriangleTrees_pow` and verified as the dilute cumulant limit
  in `Papers.arxiv_2407_11667.tendsto_cumulant_closedWalkCount_three_zeroProfile_dilute`.

### 5. Section 6 Variance Scale `(6.9)` and Compound Poisson Jump Law `(6.13)–(6.14)` (`LTWT-06-26.tex:3090–3255`)

- **Variance scale `(6.9)`**: Equation `(6.9)` prints `d_{N,c,R}^{(3)} = c^{3/2} R / N` (already
  square-rooted) while dividing by `\sqrt{d_{N,c,R}^{(i)}}`; line 3114 explicitly uses the intended
  variance scale `d_{N,c,R}^{(3)} = c^3 R^2 / N^2`. Proved in
  `Papers.arxiv_2407_11667.tendsto_map_weightedTriangleCount_sparse_gaussian` with discrepancy
  witness `Papers.arxiv_2407_11667.eventually_printed_d3_ne_true_d3`.
- **Theorem 6.3(b) (`(6.13)–(6.14)`)**: Lines 3229–3252 write compound Poisson rate `\Lambda / 6`
  with `\tilde H_k^{(1, 3)} = \int s^k dP_\zeta(s)` under a conditional (`If ...`) hypothesis
  assuming that such a random variable `\zeta` with distribution `P_\zeta` exists and has finite
  exponential moments near `0`. First, any probability measure has zeroth moment `1`, whereas
  `\tilde H_0^{(1, 3)} = \tilde H^{(0, 3)}` need not equal `1`: normalizing by `\tilde H^{(0, 3)}`
  yields the canonical 2D jump probability measure `Papers.arxiv_2407_11667.triangleJumpMeasure`
  with compound Poisson rate `\Lambda \tilde H^{(0, 3)} / 6` and moments
  `\tilde H_k^{(1, 3)} / \tilde H^{(0, 3)}` (`Papers.arxiv_2407_11667.integrable_and_integral_pow_triangleJumpMeasure`).
  Second, on the polynomial benchmark profile `benchmarkProfile` (`\psi(x) = \sqrt{x^2 + 1}`),
  `\tilde H_{2 m}^{(1, 3)}` grows at least as `(2 m)^{4 m} e^{-(8 m + 20)}`, exceeding `(2 m)! / t^{2 m}`
  for every `t > 0`; thus no probability measure `ν` on `ℝ` with `0 ∈ interior (integrableExpSet id ν)`
  can satisfy `\tilde H_k^{(1, 3)} = C \int s^k d\nu` (`C > 0`).
- **Lean obstruction & repaired theorems**:
  `Papers.arxiv_2407_11667.not_exists_expIntegrable_jumpMeasure_benchmarkProfile`,
  `Papers.arxiv_2407_11667.tendsto_cumulant_and_moment_weightedTriangleCount_one_poisson`
  (unconditional cumulant and all-order polynomial moment convergence to `compoundPoissonMeasure`),
  and `Papers.arxiv_2407_11667.tendsto_map_weightedTriangleCount_compoundPoisson_of_jumpLaw`
  (weak convergence whenever an exponentially integrable jump law exists, e.g. for bounded `ψ`).

### 6. Quadrangle Count `(6.25)` and Separation Region `(6.27)` (`LTWT-06-26.tex:3439–3493`)

- **Printed statements**: Equation `(6.25)` restricts the 4-walk sum by `i_1 ≠ i_4, i_2 ≠ i_3`
  (adjacent vertices, already enforced by looplessness) rather than diagonal non-backtracking
  `i_1 ≠ i_3, i_2 ≠ i_4`, and `(6.27)` writes `3 \alpha + 2 \beta \ge 3, 4 \alpha + 3 \beta < 1`
  for `\alpha, \beta > 0` (an empty region, since `4 \alpha + 3 \beta > 3 \alpha + 2 \beta \ge 3`).
- **Lean discrepancy witnesses**:
  `Papers.arxiv_2407_11667.printedQuadrangleCount_completeGraph_one_ne` (`9 / 4 ≠ 0` on `K_3`),
  `Papers.arxiv_2407_11667.not_exists_pos_printed_quadrangle_separation`.
- **Repaired Lean theorems**:
  `Papers.arxiv_2407_11667.tendsto_integral_quadrangleCount_div` (`(6.26)`),
  `Papers.arxiv_2407_11667.exists_triangle_quadrangle_separation_regime`
  (`3 \alpha + 2 \beta \ge 2 \land 4 \alpha + 3 \beta < 3`, witnessed by `\alpha = 1/2, \beta = 1/4`).

### 7. Section 8 Free-Energy Normalization `(8.5)`, Dilute Bound, and `2^{k - 1}` Factor in `(8.13)` (`LTWT-06-26.tex:3856–4119`)

- **Background free energy `(8.5)` (`LTWT-06-26.tex:3886–3890`)**: The sum in `(8.4)` runs over
  unordered pairs `-n \le i < j \le n`, so at `g = 0` the specific free energy satisfies
  `\CF_{N,c,R}(0) = \frac{c R}{2 N} V_0 (1 + o(1))` rather than `\frac{c R}{N} V_0 (1 + o(1))`
  (and `(8.3)`/`(8.5)` omit `\exp`/`\log` in `\log \bE_{N,c,R}(\exp(g Y))`). Proved in
  `Papers.arxiv_2407_11667.tendsto_gibbsFreeEnergy_zero_div` and
  `Papers.arxiv_2407_11667.not_tendsto_gibbsFreeEnergy_zero_div_printed`.
- **Dilute lower bound (`LTWT-06-26.tex:3955–3958`)**: Line 3956 prints
  `\Phi_k^{(q, 2)}(s) \ge s^{k (q - 1) + 1} \Phi_k^{(q, 2)}` instead of
  `\Phi_k^{(q, 2)}(s) \ge s^{k (q - 1)} \Phi_k^{(q, 1)}`, and line 3958 states divergence for
  `g > g_0` and any `s \in \mathbb{R}`. Proved in
  `Papers.arxiv_2407_11667.denseWalkCumulantLimitZero_mul_le_dilute`,
  `Papers.arxiv_2407_11667.not_summable_diluteFreeEnergyTerm_of_lt` (`g s^{q - 1} > g_0`),
  `Papers.arxiv_2407_11667.diluteWalkCumulantLimitZero_lt_printed_bound` (counterexample at
  `(k, q, V_0, s) = (1, 2, 1, 3)`), and
  `Papers.arxiv_2407_11667.summable_diluteFreeEnergyTerm_zero_right` (summability at `s = 0` for
  all `g \in \mathbb{R}`).
- **Missing `2^{k - 1}` factor in Section 8.2 (`LTWT-06-26.tex:4037–4118`)**: Rewriting `(2.18)`
  in lines 4037, 4047, 4062, 4088, and `(8.13)` dropped the walk-orientation factor `2^{k - 1}`.
  At `(k, q) = (2, 3)`, `\Xi_2^{(3, 1)} = 18 V_1^4 V_2` strictly exceeds the printed right-hand
  side `(27 / 2) V_1^4 V_2` of `(8.13)` for every `IsInteractionProfile ψ` with
  `HasAllProfileMoments ψ` (`Papers.arxiv_2407_11667.printed_walkJumpSumBound_lt_denseWalkCumulantLimitOne`),
  while restoring `2^{k - 1}` yields the valid upper bounds
  `Papers.arxiv_2407_11667.denseWalkCumulantLimitZero_le_bernoulliMoment` and
  `Papers.arxiv_2407_11667.denseWalkCumulantLimitOne_le_walkJumpSumMoment`.

### 8. Additional Indexing and Graph-Condition Notes

- **Binomial index in `(2.18)` (`LTWT-06-26.tex:920–924`)**: Equation `(2.18)` prints the bottom
  binomial index as `\kappa` instead of `u`; `Papers.arxiv_2407_11667.denseWalkCumulantLimitOne`
  uses `\binom{k (q - 1) + 1}{u}`.
- **Unbound `k` in `(6.6)` (`LTWT-06-26.tex:3025–3030`)**: Equation `(6.6)` prints the sparse
  Gaussian variance `\phi_2^{(\alpha, 3)}` as `2^{k - 1} V_0` (for `\alpha = 0`) and
  `2^{k - 1} V_{k q}` (for `\alpha = 1`, mislabeled `\Xi_2^{(q, 1)}`) with an unbound index `k`;
  the `k = 2` specialization gives `2 V_0` and `2 V_{2 q}`.
- **Dual-tree vs. super-triangle tree separation at `k = 4` (Section 5.1)**: The main-diagonal
  super-triangle tree condition `2 V = E + 3` (`IsSuperTriangleTree`, equivalently
  `clusterEdgeGraph.IsTree`) is strictly stronger than `dualGraph.IsTree` alone, as exhibited by
  the `k = 4` counterexample
  `Papers.arxiv_2407_11667.exists_triDiagram_four_dualTree_not_superTriangleTree`.
