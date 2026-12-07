# A Binomial Random Multigraph (`arXiv:2401.00543v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christos Pelekis, *A binomial random multigraph* (`arXiv:2401.00543v1`, `main.tex`). All definitions, theorems, lemmas, and counterexamples live inside `namespace Papers.arxiv_2401_00543` and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *A binomial random multigraph*
- **Author(s)**: Christos Pelekis
- **Copyright**: Copyright © 2023 Christos Pelekis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.00543 (`arXiv:2401.00543v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Notes

- **Open conjecture**: Conjecture 1 is formalized as a named `Prop` predicate `Papers.arxiv_2401_00543.BollobasThomasonMultigraphConjecture` (not assumed as an axiom). Theorem 1.1 provides the explicit gapped-threshold result (`gapped_threshold_completeUniform`, `gapped_threshold_completeUniform_of_simpleGraph`, with non-vacuity witness `gapped_threshold_completeUniform_witness`) for properties admitting a threshold in $G(n, p)$.
- **Source repairs & proof alternatives**: Two compiled statements in `arXiv:2401.00543v1` (Proposition 3.4 and Theorem 1.7) required mathematical repairs to hold in general, and two proof arguments (the $\varepsilon = 1, c \ge 1$ Kaas–Buhrman step in Lemma 6.1 and the $\varepsilon$-gap claim in Theorem 1.4) required alternative proofs. Every case is documented under `## Formalization Notes` below alongside an explicitly verified Lean counterexample theorem under standard Lean axioms.

## Formalization Notes

All discrepancies below refer to compiled claims in `main.tex` (`arXiv:2401.00543v1`) under all standing and local hypotheses, and every counterexample and repaired theorem is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Proposition 3.4 (`main.tex:554–569`, Section 3)

- **Statement & proof note**: Proposition 3.4 (`main.tex:557`) states that for $G \in \mathbb{G}(n, p; \mathbb{H}_{n,m;k})$ ($k \ge 2$), $\deg_G(v) \sim \mathrm{Bin}(W, p)$ with $W \sim \mathrm{Hyp}\!\left(\binom{n}{k}, \binom{n-1}{k-1}, m\right)$, omitting the factor $2/k$. Conditional on $W = w$, Corollary 3.1 gives $\deg_G(v) \sim \mathrm{Bin}(w, 2p/k)$, so the exact distribution is the hypergeometric–binomial mixture with parameter $2p/k$. In addition, the conditional sum display at `main.tex:566` writes $\Pr\!\left(\mathrm{Bin}\!\left(\ell, \frac{2p}{k}\right) = j\right)$ instead of $\Pr\!\left(\mathrm{Bin}\!\left(j, \frac{2p}{k}\right) = \ell\right)$ (swapping $j$ and $\ell$).
- **Repaired formalization (`Degree.lean`)**: `Papers.arxiv_2401_00543.degree_uniformRandomHypergraphMultigraph` proves the exact mixture law `(hypergeometricMeasure (n.choose k) ((n - 1).choose (k - 1)) m).bind (fun w ↦ binomial w (twoDivProb p k))`, and `Papers.arxiv_2401_00543.uniformRandomHypergraphMultigraph_real_degree_eq` proves the exact singleton sum $\sum_{j=\ell}^{m} \Pr(\mathrm{Bin}(j, 2p/k) = \ell)\Pr(W = j)$.
- **Verified counterexample (`Papers.arxiv_2401_00543.prop_3_4_counterexample`)**: At $n = 3, k = 3, m = 1, p = 1, v = 0$ ($W = 1$ almost surely), $\Pr(\deg_G(0) = 1) = 2/3 \ne 1 = \Pr(\mathrm{Bin}(1, 1) = 1)$ (refuting `main.tex:557`) and $\Pr(\deg_G(0) = 0) = 1/3 \ne 0 = \sum_{j=0}^{1} \Pr(\mathrm{Bin}(0, 2/3) = j)\Pr(W = j)$ (refuting `main.tex:566`).

### 2. Lemma 6.1 (`main.tex:731–758`, Section 6.1)

- **Proof note**: In the case $\varepsilon = 1, c \ge 1$, the proof at `main.tex:751` asserts $\Pr(\mathrm{Bin}(n^{k-2}, n^{-(k-2)}) \ge 2) \ge 1/2$, citing Kaas & Buhrman (1980) for the median of $\mathrm{Bin}(N, 1/N)$ equaling its mean $1$. Having median $1$ implies $\Pr(X \le 1) \ge 1/2$ and $\Pr(X \ge 1) \ge 1/2$, not $\Pr(X \ge 2) \ge 1/2$ (in fact $\Pr(\mathrm{Bin}(N, 1/N) \ge 2) \to 1 - 2e^{-1} \approx 0.264 < 1/2$).
- **Alternative proof (`SimplicityThreshold.lean`)**: `Papers.arxiv_2401_00543.binomial_real_Ici_two_ge_of_le` and `Papers.arxiv_2401_00543.binomial_real_Ici_two_ge` prove the stated lower bound uniformly for all $\varepsilon \in (0, 1]$ and $c > 0$ (for any integer trial sequence $m_n \ge c \cdot n^{k-2}$) by passing to a clamped trial count $m_0 \le m_n$ with $m_0 q \le 1/2$ and bounding $\Pr(\mathrm{Bin}(m_0, q) = 2)$ from below.
- **Verified counterexample (`Papers.arxiv_2401_00543.bin_ineq_kaas_buhrman_counterexample`)**: At $n = 3, k = 3$ ($N = 3, q = 1/3$), $\Pr(\mathrm{Bin}(3, 1/3) \ge 2) = 7/27 < 1/2$.

### 3. Theorem 1.4 (`main.tex:829`, Section 6.1)

- **Proof note**: In part 2 ($p_n \gg n^{-(k-1)}$), for the subcase $p_n < n^{-(k-2)}$, `main.tex:829` asserts that there exists $\varepsilon \in (0, 1)$ with $p_n \ge n^{-(k-1-\varepsilon)}$ for all sufficiently large $n$. This does not hold for sequences exceeding $n^{-(k-1)}$ subpolynomially.
- **Alternative proof (`SimplicityThreshold.lean`)**: `Papers.arxiv_2401_00543.tendsto_binomialMultigraph_completeUniform_isSimple_zero` proves part 2 directly for arbitrary $p_n \gg n^{-(k-1)}$ by clamping $q_n = \min(p_n, n^{-(k-2)})$, applying monotonicity of simplicity in $p$, and combining `binomial_real_Ici_two_ge_of_mul_le` with the second-moment inequality on each $2$-uniform shadow $\mathcal{D}$.
- **Verified counterexample (`Papers.arxiv_2401_00543.simpleThreshold_proof_eps_counterexample`)**: For any $k \ge 3$, $p_n = \min\!\left(1, \frac{\log(n+2)}{(n+2)^{k-1}}\right)$ satisfies $0 < p_n \le 1$, $p_n \gg n^{-(k-1)}$, and eventually $p_n < n^{-(k-2)}$, yet eventually $p_n < n^{-(k-1-\varepsilon)}$ for every $\varepsilon \in (0, 1)$.

### 4. Theorem 1.7 (`main.tex:371–377, 1028–1054`, Sections 1.3 & 7.2)

- **Statement & proof note**: Four issues affect the compiled statement and proof of Theorem 1.7:
  1. *Omitted $1/3$ factor (`main.tex:374, 1045, 1051`)*: Each $3$-hyperedge containing a doubleton $D_i \in \binom{T}{2}$ selects $D_i$ with probability $1/3$ and adds it with probability $p$, yielding edge probability $p/3$ rather than $p$.
  2. *Unaveraged random trial count (`main.tex:374, 1045, 1051`)*: Writing $\Pr(\mathrm{Bin}(W, p) \ge 1)$ inside a product leaves $W$ unaveraged.
  3. *Hypergeometric parameters (`main.tex:376, 1040, 1047, 1053`)*: `main.tex:376` states $W \sim \mathrm{Hyp}(\binom{n}{3}, n - 3, m)$, whereas `main.tex:1040, 1047, 1053` write $W \sim \mathrm{Hyp}(\binom{n-3}{3}, n - 3, m)$ (for $n \in \{4, 5, 6\}$, $\binom{n-3}{3} < n - 3$). The hyperedges outside $T$ actually have population $\binom{n}{3} - 1$ (and sample size $m - 1$ when conditioned on $T \in \mathbb{H}_{n,m;3}$).
  4. *Pair-extension dependence (`main.tex:1040–1041`)*: Under sampling without replacement $\mathbb{H}_{n,m;3}$, the counts $W_1, W_2, W_3$ of hyperedges in $\mathbb{H}_{n,m;3} \setminus \{T\}$ extending the three pairs $D_1, D_2, D_3$ are correlated and cannot be factored as products of marginal expectations.
- **Repaired formalization (`TrianglesRandom.lean`)**: `Papers.arxiv_2401_00543.HypergraphM.binomialMultigraph_real_hasTriangleAt_uniformHypergraph_three`, `Papers.arxiv_2401_00543.HypergraphM.uniformRandomHypergraphMultigraph_real_hasTriangleAt_three`, and `Papers.arxiv_2401_00543.expected_triangleCount_uniformRandomHypergraph_three` establish the exact inclusion–exclusion expectation as an alternating sum over $r \in \{0, 1, 2, 3\}$ of univariate hypergeometric expectations $\mathbb{E}[(1 - p/3)^{W^{(r)}}]$ with $W^{(r)} \sim \mathrm{Hyp}\!\left(\binom{n}{3} - 1, r(n-3), m\right)$ (and sample size $m - 1$ when $T \in \mathbb{H}_{n,m;3}$).
- **Verified counterexample (`Papers.arxiv_2401_00543.triangle_rand2_counterexample`)**: At $n = 4, m = 1, p = 1$, the true expected number of triangles is $0$ (a single $3$-hyperedge produces at most one edge), whereas both the literal $\mathrm{Bin}(W, p)$ formula ($7/64$) and the $p/3$-scaled independence variant ($5/576$) are strictly positive, $\binom{4-3}{3} = 0 < 4 - 3 = 1$ yields the zero hypergeometric measure, and for $T = \{0, 1, 2\}$ the pair-extension counts fail independence: $\Pr(w_0 = 1 \land w_1 = 1) = 0 \ne 1/16 = \Pr(w_0 = 1)\Pr(w_1 = 1)$.

## Module & Theorem Inventory

| Module | Paper Sections | Key Declarations |
| :--- | :--- | :--- |
| [`Model.lean`](Papers/arxiv_2401_00543/Model.lean) | Sections 1.1–1.2 | `EdgePair`, `Multigraph`, `HypergraphM`, `HypergraphM.binomialMultigraph`, `HypergraphM.completeUniform`, `HypergraphM.repeatMul` |
| [`Shadow.lean`](Papers/arxiv_2401_00543/Shadow.lean) | Section 2 (Definition 3, Theorem 2.1) | `HypergraphM.shadow`, `HypergraphM.shadowMeasure`, `HypergraphM.binomialMultigraph_eq_shadow_mixture`, `HypergraphM.binomialMultigraph_real_apply_shadow_mixture`, `HypergraphM.binomialMultigraph_eq_bind_shadowMeasure` |
| [`RandomHypergraph.lean`](Papers/arxiv_2401_00543/RandomHypergraph.lean) | Sections 1.1–1.3 | `UniformHypergraph.uniformLaw`, `HypergraphM.binomialRandomHypergraphMultigraph` (on `TauCeti.UniformHypergraph.binomialRandomMeasure`), `HypergraphM.binomialMultigraph_completeUniform_two_eq_map_ofSimpleGraph`, `HypergraphM.map_toSimpleGraph_uniformRandomHypergraphMultigraph_one_two`, `HasThreshold`, `HasRandomHypergraphThreshold`, `BollobasThomasonMultigraphConjecture` |
| [`Monotonicity.lean`](Papers/arxiv_2401_00543/Monotonicity.lean) | Sections 1.3, 4, 5 | `HypergraphM.binomialMultigraph_real_mono_prob`, `HypergraphM.binomialMultigraph_real_mono_hypergraph`, `hasThreshold_hasEdge`, `tendsto_binomialMultigraph_one_isComplete`, `tendsto_shadowMeasure_completeUniform_isCompleteTwoUniform`, `gapped_threshold_completeUniform`, `gapped_threshold_completeUniform_of_simpleGraph`, `gapped_threshold_completeUniform_witness` |
| [`Degree.lean`](Papers/arxiv_2401_00543/Degree.lean) | Section 3 (Propositions 3.1–3.4, Corollaries 3.1–3.2) | `degree_binomialMultigraph`, `degree_binomialMultigraph_of_isUniform`, `edgeCount_binomialMultigraph`, `pairCount_binomialMultigraph_of_isUniform`, `HypergraphM.binomialRandomHypergraphMultigraph_eq_binomialMultigraph_mul`, `degree_binomialRandomHypergraphMultigraph`, `degree_uniformRandomHypergraphMultigraph`, `uniformRandomHypergraphMultigraph_real_degree_eq`, `prop_3_4_counterexample` |
| [`SimplicityThreshold.lean`](Papers/arxiv_2401_00543/SimplicityThreshold.lean) | Sections 1.3 & 6.1 | `binomial_real_Ici_two_ge_of_mul_le`, `binomial_real_Ici_two_ge_of_le`, `binomial_real_Ici_two_ge`, `bin_ineq_kaas_buhrman_counterexample`, `card_heavyPairs_ge`, `tendsto_binomialMultigraph_completeUniform_isSimple_one`, `tendsto_binomialMultigraph_completeUniform_isSimple_zero`, `simpleThreshold_proof_eps_counterexample` |
| [`ConnectivityThreshold.lean`](Papers/arxiv_2401_00543/ConnectivityThreshold.lean) | Sections 1.3 & 6.2 | `binomialMultigraph_real_isIsolated_completeUniform_three`, `binomialMultigraph_real_isIsolated_pair_completeUniform_three`, `hasThreshold_hasNoIsolated_completeUniform_three`, `hasThreshold_isConnected_completeUniform_three` |
| [`TrianglesRandom.lean`](Papers/arxiv_2401_00543/TrianglesRandom.lean) | Sections 1.3, 7.1, 7.2 | `HypergraphM.binomialRandomHypergraphMultigraph_real_hasTriangleAt_three`, `cond_mem_binomialRandomHypergraphMultigraph_real_hasTriangleAt_three`, `cond_notMem_binomialRandomHypergraphMultigraph_real_hasTriangleAt_three`, `expected_triangleCount_binomialRandomHypergraph_three`, `expected_triangleCount_completeUniform_three`, `tendsto_expected_triangleCount_binomialRandomHypergraph_three_zero`, `tendsto_binomialRandomHypergraph_three_hasTriangle_zero`, `expected_triangleCount_uniformRandomHypergraph_three`, `triangle_rand2_counterexample` |
| [`TrianglesFour.lean`](Papers/arxiv_2401_00543/TrianglesFour.lean) | Sections 1.3 & 7.3 | `pDivSix`, `triangleFourMatrix`, `triangleFourStochastic`, `triangleFourChain`, `HypergraphM.binomialMultigraph_real_hasTriangleAt`, `expected_triangleCount_completeUniform_four`, `expected_triangleCount_completeUniform_four_eq_chain` |

## Verification

Verified on the frozen repository commit via:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2401_00543
```
