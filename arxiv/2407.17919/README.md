# Bounds and Phase Transitions for Phonons in Complex Network Structures

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Riccardo Bonetto**, *Bounds and Phase Transitions for Phonons in Complex Network Structures* (`arXiv:2407.17919v1`).

## Formalization Notes

The notes below record three mathematical discrepancies encountered while formalizing Riccardo Bonetto, *Bounds and Phase Transitions for Phonons in Complex Network Structures* (`arXiv:2407.17919v1`), together with their formal counterexamples and amended statements in `namespace Papers.arxiv_2407_17919`.

---

### 1. Laplacian Sign Convention in Appendix A, Definition A.3

- **Source location**: `appendix/graph_theory.tex`, lines 21–29 (Definition A.3 and Proposition A.1).
- **Source statement**: Definition A.3 writes $L := -\Delta + A$, and Proposition A.1 immediately states that for a connected graph $\mathcal{G}$, $L$ is symmetric and positive semidefinite with a single zero eigenvalue associated with $\mathbf{1}$.
- **Note**: The matrix $-\Delta + A$ is negative semidefinite rather than positive semidefinite on every graph with at least one edge. Throughout the rest of `arXiv:2407.17919v1` — including the quadratic-form identity $H = \frac{1}{2}(p * p + q * (L q))$ from $\frac{1}{2}\sum_{\{i,j\}\in\mathcal{E}} (q_i - q_j)^2$ (`sections/definitions.tex`, lines 7 and 138), the equilibrium-measure equation $L \mathbf{v}_i = \mathbf{1} - n \mathbf{e}_i$ yielding positive Wiener capacities (`sections/statistics.tex`, lines 44–48), and the explicit first row $(2l, -1, \dots, -1, 0, \dots, 0, -1, \dots, -1)$ for $Ci(n, l)$ (`appendix/circulant.tex`, line 62) — the positive semidefinite combinatorial Laplacian $L = \Delta - A$ is used.
- **Formal counterexample**: `Papers.arxiv_2407_17919.negDegAddAdj_not_posSemidef_fin2` (`LaplacianGraph.lean`) proves that on the connected complete graph $K_2$ (`⊤ : SimpleGraph (Fin 2)`), $-\Delta + A$ is not positive semidefinite (taking value $-4 < 0$ on $(1, -1)^\intercal$).
- **Formalized resolution**: `laplacianMatrix` is defined as the canonical combinatorial Laplacian `G.lapMatrix ℝ` ($= \Delta - A$, `laplacianMatrix_eq_deg_sub_adj`), for which Proposition A.1 holds in full (`laplacianMatrix_isSymm`, `laplacianMatrix_posSemidef`, `laplacianMatrix_mulVec_one`, `laplacianMatrix_mulVec_eq_zero_iff_const`, `finrank_ker_laplacianMatrix`).

---

### 2. First-Column vs. First-Row Indexing in Appendix C, Corollary C.1

- **Source location**: `appendix/circulant.tex`, lines 15–39 (Definition C.2 and Corollary C.1).
- **Source statement**: Definition C.2 defines a real circulant matrix $C$ by placing $(c_0, c_1, \dots, c_{n-1})^\intercal$ in its first column ($C_{r,s} = c_{(r - s) \bmod n}$), while Corollary C.1 (citing R. M. Gray, *Toeplitz and Circulant Matrices: A Review*, which uses first-row circulants) writes that $w_j = n^{-1/2}(1, f^j, f^{2j}, \dots, f^{(n-1)j})^\intercal$ with $f = \exp(2\pi\mathrm{i}/n)$ is an eigenvector of $C$ with eigenvalue $\mu_j = \sum_{r=0}^{n-1} c_r f^{r j}$.
- **Note**: For a first-column circulant $C_{r,s} = c_{(r - s) \bmod n}$, the right eigenvector $w_j$ has eigenvalue $\sum_{r=0}^{n-1} c_{(-r) \bmod n} f^{r j}$. This coincides with $\sum_{r=0}^{n-1} c_r f^{r j}$ when $C$ is symmetric ($c_{(-r) \bmod n} = c_r$, which holds for every circulant-graph adjacency and Laplacian matrix used in the paper), but differs for general non-symmetric real circulant matrices.
- **Formal counterexample**: `Papers.arxiv_2407_17919.circulantMatrix_mulVec_fourierEigenvector_not_eq_fin3` (`CirculantNetworks.lean`) exhibits the $3 \times 3$ real circulant matrix with $c = (0, 1, 0)^\intercal$ and mode $j = 1$, where $C w_1 = f^2 w_1 \ne f w_1 = (\sum_{r=0}^2 c_r f^r) w_1$.
- **Formalized resolution**: `CirculantNetworks.lean` proves both the exact general first-column eigenvalue identity `circulantMatrix_mulVec_fourierEigenvector_general` (with eigenvalue $\sum_r c_{-r} f^{r j}$) and the literal formula `circulantMatrix_mulVec_fourierEigenvector` under symmetry `(circulantMatrix c).IsSymm`, which directly applies to all circulant graph Laplacians in Proposition C.1 (`laplacianMatrix_nearestNeighborCirculant_mulVec_fourierEigenvector`).

---

### 3. Alternating Series Sign Reversal in Section 3.2, Proposition 3.2

- **Source location**: `sections/statistics.tex`, lines 141–191 (Proposition 3.2 and proof step at line 179), and downstream use in Proposition 3.3 (lines 195–209).
- **Source statement**: For a connected graph $\mathcal{G}$ on $n$ vertices and $\beta^2 > \overline{\mathrm{cap}}(\mathcal{G}) / n$, Proposition 3.2 claims the strict upper bound
  $$c(\beta) < \alpha_{\mathrm{E}} \frac{u}{1 + u}, \qquad u := \frac{\overline{\mathrm{cap}}(\mathcal{G})}{\beta^2 n}.$$
- **Note**: In line 179 of `sections/statistics.tex`, the inequality $\mathrm{tr}((L^+)^{k+1}) \le (\mathrm{tr}(L^+))^{k+1}$ (`trace_laplacianPseudoInverse_pow_le`) is substituted term-by-term inside the alternating series
  $$\sum_{i=1}^{n-1} \frac{1}{\lambda_i + \varepsilon} = \sum_{k=0}^\infty (-1)^k \varepsilon^k \mathrm{tr}\!\left((L^+)^{k+1}\right), \qquad \varepsilon := \beta^{-2}.$$
  Because odd indices $k$ carry negative coefficients $(-1)^k = -1$, enlarging $\mathrm{tr}((L^+)^{k+1})$ to $(\mathrm{tr}(L^+))^{k+1}$ decreases the odd terms. Equivalently, $t \mapsto t / (1 + \varepsilon t)$ is strictly concave and strictly subadditive on $(0, \infty)$, so for every connected graph on $n \ge 3$ vertices and every $\varepsilon > 0$,
  $$\frac{\mathrm{tr}(L^+)}{1 + \varepsilon\,\mathrm{tr}(L^+)} < \sum_{i=1}^{n-1} \frac{1}{\lambda_i + \varepsilon}$$
  (`sum_inv_laplacianEigenvalues_add_gt_alternating_sum`), reversing line 179. Moreover, on the complete graph $K_n$, all $n - 1$ nonzero Laplacian eigenvalues equal $n$, while $\overline{\mathrm{cap}}(K_n)/n = (n - 1)/n < 1$. Setting $\beta = x_* / \sqrt{n}$ (where $x_* > 3$ is the maximizer realizing $f_{\mathrm{E}}(x_*) = \alpha_{\mathrm{E}} / (x_*^2 + 1)$) satisfies $\beta^2 = x_*^2 / n > 9 / n > (n - 1) / n = \overline{\mathrm{cap}}(K_n) / n$, while
  $$c_{K_n}(\beta) = \frac{(n - 1)\alpha_{\mathrm{E}}}{x_*^2 + 1}, \qquad \alpha_{\mathrm{E}} \frac{u}{1 + u} = \frac{(n - 1)\alpha_{\mathrm{E}}}{x_*^2 + n - 1}.$$
  Hence for $n = 2$ exact equality holds (counterexample to strict inequality $<$), and for every $n \ge 3$ the left-hand side strictly exceeds the claimed right-hand side (counterexample to $\le$ as well).
- **Formal counterexamples** (`PhaseTransitions.lean`):
  1. `Papers.arxiv_2407_17919.specificHeat_completeGraph_two_eq_claimed_bound`: on $K_2$ at $\beta = x_* / \sqrt{2}$, both $\beta > 0$ and $\overline{\mathrm{cap}}(K_2)/2 < \beta^2$ hold, while $c(\beta) = \alpha_{\mathrm{E}} \frac{u}{1 + u}$.
  2. `Papers.arxiv_2407_17919.specificHeat_completeGraph_three_gt_claimed_bound`: on $K_3$ at $\beta = x_* / \sqrt{3}$, both $\beta > 0$ and $\overline{\mathrm{cap}}(K_3)/3 < \beta^2$ hold, while $\alpha_{\mathrm{E}} \frac{u}{1 + u} < c(\beta)$.
- **Formalized amended bounds** (`PhaseTransitions.lean`):
  1. **Sharp concave/Jensen bound** (`specificHeat_le_jensen_bound`): for every connected graph on $n \ge 2$ vertices and all $\beta > 0$,
     $$c(\beta) \le \alpha_{\mathrm{E}} \frac{u}{1 + u / (n - 1)}, \qquad u = \frac{\overline{\mathrm{cap}}(\mathcal{G})}{\beta^2 n},$$
     with exact equality attained on $K_n$ at $\beta = x_* / \sqrt{n}$ (`specificHeat_completeGraph_eq_jensen_bound`).
  2. **Linear and unsigned geometric Wiener-capacity bounds** (`specificHeat_le_wiener_bound`, `specificHeat_lt_wiener_bound`, `specificHeat_lt_geometric_bound`): $c(\beta) < \alpha_{\mathrm{E}} u$ for all $n \ge 2$ and $\beta > 0$, and $c(\beta) < \alpha_{\mathrm{E}} \frac{u}{1 - u}$ whenever $\beta^2 > \overline{\mathrm{cap}}(\mathcal{G})/n$ (which directly yields the uniform boundedness conclusion of Proposition 3.3 in `phase_transition_boundedness_criteria` without altering its hypotheses or conclusion).
  3. **Asymptotic large-$\beta$ validity** (`exists_beta_specificHeat_lt_claimed_bound`): for any fixed connected graph on $n \ge 2$ vertices, since $c(\beta)$ decays exponentially as $\beta \to \infty$ whereas $\alpha_{\mathrm{E}} \frac{u}{1 + u} \sim \alpha_{\mathrm{E}} u \propto \beta^{-2}$, there exists $\beta_0 > 0$ such that for all $\beta \ge \beta_0$, both $\beta^2 > \overline{\mathrm{cap}}(\mathcal{G})/n$ and the literal strict inequality $c(\beta) < \alpha_{\mathrm{E}} \frac{u}{1 + u}$ hold.

## Source & Attribution

- **Title**: *Bounds and Phase Transitions for Phonons in Complex Network Structures*
- **Author(s)**: Riccardo Bonetto
- **Copyright**: Copyright © 2024 Riccardo Bonetto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.17919 (`arXiv:2407.17919v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Version formalized**: `arXiv:2407.17919v1` (latest version).
- **Namespace**: Every declaration in `Papers/arxiv_2407_17919/` is scoped inside `namespace Papers.arxiv_2407_17919` and exported via `Papers/arxiv_2407_17919.lean`.
- **Coverage & numerical plots**: Every mathematical definition, lemma, proposition, corollary, analytical remark, and worked example across Section 2, Section 3, Section 4 (including the closed-form nearest-neighbor circulant spectrum and thermodynamic sums), and Appendices A–D is formalized. Three statement discrepancies in `arXiv:2407.17919v1` are formalized together with genuine-carrier counterexamples and sharp amended bounds (see `## Formalization Notes`). The empirical numerical plots in Section 4 (`Figures 1–4`) are non-theorem numerical illustrations of the formalized `Ci(n, l)` spectral formulas; Figure 5 (`Appendix D`) illustrates the unimodality of $(x^2 + 1) x^2 e^x / (e^x - 1)^2$, which is proved analytically in `ThermodynamicBounds.lean`.

## Module Map

| Module | Source Coverage | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2407_17919/LaplacianGraph.lean` | Appendix A (Definitions A.1–A.3, Proposition A.1, Lemma A.1, Corollary A.1), Appendix B (Definition B.1, Corollary B.1) | Combinatorial Laplacian $L = \Delta - A$ (`SimpleGraph.lapMatrix`), symmetry, positive semidefiniteness, 1D kernel on connected graphs, Gram–Schmidt eigenvector orthonormalization (`InnerProductSpace.gramSchmidtNormed`), orthogonal diagonalization $S^\intercal L S = \mathrm{diag}(0, \lambda_1, \dots, \lambda_{n-1})$, Moore–Penrose pseudoinverse $L^+ = S \Lambda^+ S^\intercal$ (`Matrix.IsMoorePenroseInverse`, `Matrix.pinv`) |
| `Papers/arxiv_2407_17919/ThermodynamicBounds.lean` | Appendix D (Propositions D.1–D.2) | Bose–Einstein occupation bound $(e^x - 1)^{-1} \le \alpha_{\mathrm{N}}(k)/x^k$ for $k \ge 2$ via `Real.lambertW`, enclosures for $\alpha_{\mathrm{N}}(2), \dots, \alpha_{\mathrm{N}}(5)$, four-derivative uniqueness cascade for $x_* \in (3, 4)$, sharp Einstein specific-heat bound $x^2 e^x / (e^x - 1)^2 \le \alpha_{\mathrm{E}} / (x^2 + 1)$, and enclosure $5.22 < \alpha_{\mathrm{E}} < 5.24$ |
| `Papers/arxiv_2407_17919/CirculantNetworks.lean` | Appendix C (Definitions C.1–C.2, Corollary C.1, Proposition C.1), Section 4 | Circulant graphs $Ci(n, \mathcal{N})$ (`SimpleGraph.circulantGraph`), specializations $K_n$ and $C_n$ (`SimpleGraph.cycleGraph`), Fourier eigen-decomposition of real circulant matrices (`Matrix.circulant`), closed-form Laplacian eigenvalues $\lambda_j = 2l + 1 - \sin(j\pi(2l+1)/n)/\sin(j\pi/n)$ and characteristic polynomial factorization for $Ci(n, l)$ ($2l < n$) |
| `Papers/arxiv_2407_17919/QuantumPhonons.lean` | Section 2 (Propositions 2.1–2.2, Corollary 2.1), Appendix B (Corollary B.2) | Canonical commutation relations (`IsCanonicalCCR`) with nontrivial realizations in `WeylAlgebra ℂ (Fin n)` and $\mathbb{C} \otimes_{\mathbb{R}} \mathrm{WeylAlgebra}\,\mathbb{R}\,(\mathrm{Fin}\,n)$, harmonic phonon Hamiltonian $H$ (`G.edgeFinset` and Laplacian forms), orthogonal canonical decoupling, bosonic ladder operators $a_i, a_i^\dagger$ (`star_annihilationOp`) and CCRs, center-of-momentum reduction, commuting Hermitian mode observables $H_i$ |
| `Papers/arxiv_2407_17919/WienerCapacity.lean` | Section 3.1 (Definition 3.1, Proposition 3.1) | Existence, uniqueness, and $L^+$ formula for equilibrium measures $L \mathbf{v}_i = \mathbf{1} - n \mathbf{e}_i$ with $(\mathbf{v}_i)_i = 0$, vertex and average Wiener capacity $\overline{\mathrm{cap}}(\mathcal{G}) = n\,\mathrm{tr}(L^+)$, equality with the Kirchhoff index $R(\mathcal{G})$ and half the sum of `SimpleGraph.effectiveResistance`, exact evaluations $\overline{\mathrm{cap}}(K_n) = n - 1$ and $\overline{\mathrm{cap}}(P_n) = (n - 1)n(n + 1)/6$ |
| `Papers/arxiv_2407_17919/PhaseTransitions.lean` | Section 3 (Propositions 3.1–3.3), Section 4 | Thermal occupation $\langle N \rangle$, average energy $\langle H \rangle$, specific heat $c(\beta) = -\beta^2 \partial_\beta \langle H \rangle$, Wiener-capacity phonon bound (`avgTotalPhonons_bound`), $K_n$ and $P_n$ scaling regimes, specific-heat alternating series, $K_2$/$K_3$ counterexamples and sharp Jensen / linear / geometric / asymptotic large-$\beta$ specific-heat bounds, graph-sequence boundedness criteria, and closed-form trigonometric evaluations on $Ci(n, l)$ |
