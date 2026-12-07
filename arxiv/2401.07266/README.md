# Formalization of `arXiv:2401.07266`: *A general theorem in spectral extremal graph theory*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A general theorem in spectral extremal graph theory*
- **Author(s)**: John Byrne, Dheer Noal Desai, Michael Tait
- **Copyright**: Copyright © 2025 John Byrne, Dheer Noal Desai, Michael Tait (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.07266 (`arXiv:2401.07266v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This package formalizes all main theorems, propositions, corollaries, and numbered lemmas from John Byrne, Dheer Noal Desai, and Michael Tait, *A general theorem in spectral extremal graph theory* (`arXiv:2401.07266v2`, `main2.tex`), including:

- **Theorem 1.1 (`Papers.arxiv_2401_07266.thm_big_ex_spex`)**: Unified six-branch characterization `(a)–(f)` relating $\mathrm{EX}^{K_{k, n-k}}(n, \mathcal{F})$ and $\mathrm{SPEX}(n, \mathcal{F})$ under linear Turán growth $\mathrm{ex}(n, \mathcal{F}) = O(n)$ and non-freeness of $K_{k+1, \infty}$, together with concrete non-vacuity and sharpness witnesses (`Papers.arxiv_2401_07266.case_f_c4_witness` and `Papers.arxiv_2401_07266.not_spex_subset_ex_zero_join_p3`).
- **Proposition 1.2 (`Papers.arxiv_2401_07266.counterexample_disjoint_spex_ex`)**: Explicit finite family `counterexampleFamily` with $\mathrm{EX}(n, \mathcal{F}) = \{K_2 + (P_8 \cup \frac{n-10}{4} P_4)\}$ and $\mathrm{SPEX}(n, \mathcal{F}) \cap \mathrm{EX}(n, \mathcal{F}) = \emptyset$ for all sufficiently large $n \equiv 2 \pmod 4$.
- **Corollary 1.3 (`Papers.arxiv_2401_07266.spexFamily_subset_exFamily_corollary`, `Papers.arxiv_2401_07266.spexFamily_subset_exConnected_corollary`)**: Edge-extremal and connected-edge-extremal specializations of Theorem 1.1, plus the matching application `Papers.arxiv_2401_07266.spexFamily_matchingGraph_eventually`.
- **Proposition 1.4 (`Papers.arxiv_2401_07266.tendsto_proportion_trees_spex_completeBipartite`)**: Almost all labeled $m$-vertex trees $T$ satisfy $\mathrm{SPEX}(n, T) = \{K_{k, n-k}\}$ for some $k$ and all sufficiently large $n$ as $m \to \infty$, proved via tree-edge completion counts and second-moment Chebyshev concentration.
- **Theorem 1.5 (`Papers.arxiv_2401_07266.spexAlphaFamily_eq_of_spex_eventually`)**: Transfer from $\mathrm{SPEX}(n, \mathcal{F}) = \{H\}$ in cases (a)–(b) to $\mathrm{SPEX}_\alpha(n, \mathcal{F}) = \{H\}$ for all $\alpha \in (0, 1)$, together with an intended-domain witness (`Papers.arxiv_2401_07266.matchingFamily_satisfies_alpha_hyp`) and $k = 0$ sharpness (`Papers.arxiv_2401_07266.not_spexAlpha_unique_zero_joinTopEdgeBot_p3`).
- **Section 2 & Section 3 numbered lemmas**: Proposition 2.1, Proposition 2.2, Lemmas 2.3–2.18, and Lemmas 3.1–3.12, including the counterexample and `2(1 - α)` repair for Lemma 3.4 documented under `## Formalization Notes` below.

All proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

1. **Lemma 3.4 unordered-edge Rayleigh quotient factor of 2** (`main2.tex:642`, `arXiv:2401.07266v2`, Section 3, Lemma 3.4):
   The third displayed equation of Lemma 3.4 states
   $$\lambda_\alpha(G) = \frac{1}{y^T y}\left(\alpha \sum_{v \in V(G)} d(v) y_v^2 + (1 - \alpha) \sum_{uv \in E(G)} y_u y_v\right).$$
   Under Section 1.1 (`main2.tex:102`), $E(U)$ denotes the set of unordered edges (`e(U) = e(U, U)/2`, `G.edgeFinset` in Lean), whereas in $y^T A_\alpha y$ each edge $\{u, v\}$ contributes twice via the ordered adjacent pairs $(u, v)$ and $(v, u)$. Consequently, the unordered-edge sum requires coefficient $2(1 - \alpha)$ (equivalently, $(1 - \alpha) \sum_{(u, v) : u \sim v} y_u y_v$ over ordered adjacent pairs).
   - **Counterexample (`Papers.arxiv_2401_07266.lemma_3_4_unordered_missing_two_counterexample`, `AlphaSpectral.lean`)**: On the connected graph $G = K_2$ (`⊤ : SimpleGraph (Fin 2)`) with $\alpha = 1/2$ and positive Perron eigenvector $y = (1, 1)$, we have $\lambda_{1/2}(K_2) = 1$, whereas the unordered-edge formula with coefficient $(1 - \alpha)$ evaluates to $3/4 \ne 1$.
   - **Repair (`Papers.arxiv_2401_07266.alphaSpectralRadius_eigenvector_equations`, `AlphaSpectral.lean`)**: Both the ordered-pair Rayleigh identity with $(1 - \alpha)$ and the unordered-`edgeFinset` Rayleigh identity with $2(1 - \alpha)$ are proved, and all downstream Section 3 lemmas and Theorem 1.5 hold with this corrected factor.

2. **Explicit $k \ge 1$ condition in Theorem 1.1 and Corollary 1.3** (`main2.tex:110–125`, `main2.tex:133–135`, `arXiv:2401.07266v2`, Section 1.2, Theorem 1.1 and Corollary 1.3):
   The proofs in Section 2 divide by $k$ (e.g., $\beta < \frac{k}{2C}$, $\sigma < \frac{\varepsilon^2}{30k}$, $1 - \frac{2}{5k^3}$), and the statements do not hold at $k = 0$: for $\mathcal{F} = \{P_3\}$, $\mathrm{ex}(n, \mathcal{F}) = \lfloor n/2 \rfloor = O(n)$, $K_{1,\infty}$ is not $\mathcal{F}$-free, and $K_0 + M_n \in \mathrm{EX}^{K_{0,n}}(n, \mathcal{F})$ ($Q = 1/2$), yet $K_0 + (K_2 \cup \overline{K_{n-2}}) \in \mathrm{SPEX}(n, \mathcal{F}) \setminus \mathrm{EX}(n, \mathcal{F})$ for all $n \ge 4$.
   - **Counterexample (`Papers.arxiv_2401_07266.not_spex_subset_ex_zero_join_p3`, `MainTheorem.lean`)**: Proves the failure of $\mathrm{SPEX}(n, \{P_3\}) \subseteq \mathrm{EX}(n, \{P_3\})$ and $\mathrm{SPEX}(n, \{P_3\}) \subseteq \mathrm{EX}^{K_0 + \overline{K_n}}(n, \{P_3\})$ at $k = 0$ for all $n \ge 4$.
   - **Repair (`Papers.arxiv_2401_07266.thm_big_ex_spex`, `MainTheorem.lean`; `spexFamily_subset_exFamily_corollary`, `spexFamily_subset_exConnected_corollary`, `MainCorollary.lean`)**: Formalized with the sharp hypothesis `1 ≤ k`, under which all cases `(a)–(f)` and Corollary 1.3 hold.

3. **Explicit $k \ge 1$ condition in Theorem 1.5** (`main2.tex:177–183`, `arXiv:2401.07266v2`, Section 1.2, Theorem 1.5):
   For $k = 0$ and $\mathcal{F} = \{P_3\}$ (a bipartite graph with $P_3 - v$ acyclic), $K_0 + (K_2 \cup \overline{K_{n-2}}) \in \mathrm{SPEX}(n, \mathcal{F})$ for all $n \ge 2$, yet for every $\alpha \in (0, 1)$ and $n \ge 4$, the maximum matching $M_n$ also lies in $\mathrm{SPEX}_\alpha(n, \mathcal{F})$ and is not isomorphic to $K_0 + (K_2 \cup \overline{K_{n-2}})$.
   - **Counterexample (`Papers.arxiv_2401_07266.not_spexAlpha_unique_zero_joinTopEdgeBot_p3`, `AlphaMainTheorem.lean`)**: Proves non-uniqueness in $\mathrm{SPEX}_\alpha(n, \{P_3\})$ at $k = 0$ for all $n \ge 4$ and $\alpha \in (0, 1)$.
   - **Repair (`Papers.arxiv_2401_07266.spexAlphaFamily_eq_of_spex_eventually`, `AlphaMainTheorem.lean`)**: Formalized with the sharp hypothesis `1 ≤ k`, under which both cases `(a)` and `(b)` hold.

4. **Modulus restriction $n \equiv 2 \pmod 4$ and $C$-interval orientation in Proposition 1.2** (`main2.tex:129–130`, `main2.tex:513–553`, `arXiv:2401.07266v2`, Section 1.2 Proposition 1.2 and Section 2.5 Lemma 2.17):
   - **Modulus condition ($n \equiv 2 \pmod 4$)**: Lemma 2.17 characterizes $\mathrm{EX}(n, \mathcal{F}) = \{K_2 + (P_8 \cup \frac{n-10}{4} P_4)\}$ specifically for sufficiently large $n \equiv 2 \pmod 4$ (where $4 \mid (n - 10)$); outside this congruence class, uniqueness of $K_2 + X$ in $\mathrm{EX}(n, \mathcal{F})$ does not hold as stated in Proposition 1.2. Accordingly, `Papers.arxiv_2401_07266.counterexample_disjoint_spex_ex` (`CounterexampleSpectral.lean`) restricts the $\mathrm{EX}(n, \mathcal{F}) = \{K_2 + X\}$ uniqueness clause to sufficiently large $n \equiv 2 \pmod 4$ (`n % 4 = 2`), while establishing $\mathrm{SPEX}(n, \mathcal{F}) \cap \mathrm{EX}(n, \mathcal{F}) = \emptyset$ for all sufficiently large $n \equiv 2 \pmod 4$ (and hence for infinitely many $n$).
   - **Reversed inequality for $C$ (`main2.tex:553`)**: In the asymptotic expansion at $x = \sqrt{2(n - 2)} + 5/4 + C n^{-1/2}$, obtaining $p_G(x) < 0 < p_H(x)$ requires $4C < \frac{13}{8\sqrt{2}}$ and $16C > \frac{5}{2\sqrt{2}}$, i.e., $\frac{5}{32\sqrt{2}} < C < \frac{13}{32\sqrt{2}}$, whereas `main2.tex:553` prints the reversed inequality $\frac{13}{32\sqrt{2}} < C < \frac{5}{32\sqrt{2}}$. The formalization evaluates at the midpoint $C = \frac{9}{32\sqrt{2}} \in \left(\frac{5}{32\sqrt{2}}, \frac{13}{32\sqrt{2}}\right)$.

## Module Structure

### Shared `PaperLib` Foundations

- `PaperLib.Combinatorics.ExtremalGraphTheory.FamilyExtremal`: forbidden-family extremal and spectral extremal functions (`exFamily`, `EXFamily`, `exConnected`, `EXConnected`, `exContains`, `EXContains`, `spexFamily`, `SPEXFamily`, `spexAlphaFamily`, `SPEXAlphaFamily`).
- `PaperLib.Combinatorics.ExtremalGraphTheory.ForestMatching`: forest Turán bounds, bounded-degree tree-component peeling, and Erdős–Gallai matching extremal theorems.
- `PaperLib.Combinatorics.LabeledTree.EdgeCompletion`: exact labeled-tree single-edge ($2n^{n-3}$), incident-pair ($3n^{n-4}$), and disjoint-pair ($4n^{n-4}$) completion formulas.
- `PaperLib.Combinatorics.SpectralGraph.AlphaMatrix`: $A_\alpha$-matrix theory, Perron–Frobenius positivity, Nikiforov's bounds, Rayleigh identities, and spectral lower bounds for $K_k + \overline{K_{n-k}}$.

### Paper Modules (`Papers.arxiv_2401_07266`)

- `Papers.arxiv_2401_07266` (`Papers/arxiv-2401.07266.lean`): top-level re-export umbrella.
- `Defs`, `Templates`, `MaximalUnion`: arbitrary-vertex extremal predicates, join/star-union templates, maximal disjoint unions, and replacement lemmas.
- `EdgeExtremalP3`, `EdgeExtremalStructure`: Section 2.1 Proposition 2.1 (`Q' ∈ {0, 1/2, 2/3}`).
- `CommonFeatures`, `CommonFeaturesDegree`, `CommonFeaturesFinish`: Section 2.2 Lemmas 2.3–2.12, Proposition 2.2, and Theorem 1.1 Case (a).
- `EigenweightEstimates`, `Theorem11Cases`, `MainTheorem`, `MainCorollary`: Section 2.3–2.4 Lemmas 2.13–2.16, Theorem 1.1 (a)–(f), Corollary 1.3, and applications/witnesses.
- `CounterexampleFamily`, `CounterexampleExtremal`, `CounterexampleSpectral`: Section 2.5 Lemma 2.17 and Proposition 1.2.
- `AlmostAllTrees`, `CountingTreesMoments`, `CountingTrees`: Section 1.2 almost-all-trees criterion, Lemma 2.18, and Section 2.6 Proposition 1.4.
- `AlphaForbiddenForest`, `AlphaSpectral`, `AlphaMainTheorem`: Section 3 Lemmas 3.1–3.12, Lemma 3.4 counterexample and repair, and Theorem 1.5.
