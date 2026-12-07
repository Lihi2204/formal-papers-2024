# Formalization of `arXiv:2405.15058`: Remoteness of Graphs with Given Size and Connectivity Constraints

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalizes all compiled mathematical definitions, lemmas, propositions, theorems, corollaries, examples, and remarks of Peter Dankelmann, Sonwabile Mafunda, and Sufiyan Mallu (*"Remoteness of graphs with given size and connectivity constraints"*, `arXiv:2405.15058v1`, *Discrete Mathematics*, 2025) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Remoteness of graphs with given size and connectivity constraints*
- **Author(s)**: Peter Dankelmann, Sonwabile Mafunda, Sufiyan Mallu
- **Copyright**: Copyright © 2025 Peter Dankelmann, Sonwabile Mafunda, Sufiyan Mallu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.15058 (`arXiv:2405.15058v1`); DOI: https://doi.org/10.1016/j.disc.2025.114451; *Discrete Mathematics* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Three boundary omissions in the compiled LaTeX source (`main.tex`, `arXiv:2405.15058v1`) are repaired with minimal hypotheses and accompanied by machine-checked counterexamples in `namespace Papers.arxiv_2405_15058`:

1. **Lemma 3.1(c) (`main.tex` lines 219–225)** — *Order lower bound $\kappa + 1 \leq n$ in existence characterization*:
   - **Compiled statement**: "Given $n, \kappa$. Then there exists a $\kappa$-connected path-complete graph of order $n$ and size $m$ if and only if $m \equiv \binom{n-1}{2} \pmod{\kappa}$ and $\frac{1}{2}[n(3\kappa - 1) - 2\kappa^2 - \kappa + 1 - b(\kappa - b)] \leq m \leq \binom{n-1}{2}$, where $b \in \{1, \ldots, \kappa\}$ with $b \equiv n - 1 \pmod{\kappa}$."
   - **Observation**: Every $\kappa$-connected path-complete graph $K_1 + [K_\kappa]^\ell + K_a + K_b$ ($\ell \geq 1, a \geq \kappa, b \geq 1$) has order $n = 1 + \ell\kappa + a + b \geq 2\kappa + 2$. Without requiring $\kappa + 1 \leq n$ (which forces $2\kappa + 2 \leq n$ together with the lower bound on $m$), the arithmetic conditions hold when $n = \kappa$.
   - **Machine-checked counterexample** ([`erratum_lemma_3_2_c_counterexample`](Papers/arxiv_2405_15058/KappaPathComplete.lean#L744-L751)): At $(n, \kappa, m) = (3, 3, 1)$, $b = 2 \in \{1, 2, 3\}$ satisfies $b \equiv 2 \pmod{3}$, $m = 1 \equiv \binom{2}{2} = 1 \pmod{3}$, and the lower/upper size bounds $(3(8) - 18 - 3 + 1 - 2)/2 = 1 \leq 1 \leq \binom{2}{2}$, yet no $3$-connected path-complete graph of order $3$ exists (minimal order is $8$).
   - **Repaired formalization**: [`exists_fin_isKappaPathComplete_iff`](Papers/arxiv_2405_15058/KappaPathComplete.lean#L708-L727) and [`exists_isKappaPathComplete_iff`](Papers/arxiv_2405_15058/KappaPathComplete.lean#L731-L741) include `κ + 1 ≤ n`.

2. **Theorem 3.2(a) (`main.tex` lines 310–314)** — *Order lower bound $2\kappa + 2 \leq n$ for existence of $PK_{n,m,\kappa}$*:
   - **Compiled statement**: "Let $G$ be a $\kappa$-connected $(n, m)$-graph with $m \leq \binom{n-1}{2}$. Then $\rho(G) \leq \rho(PK_{n,m,\kappa})$."
   - **Observation**: A $\kappa$-connected $(n, m)$-graph with $m \leq \binom{n-1}{2}$ exists for $\kappa + 1 \leq n \leq 2\kappa + 1$, whereas $PK_{n,m,\kappa}$ requires a $\kappa$-connected path-complete graph of order $n$ and hence $2\kappa + 2 \leq n$ (in Theorem 3.2(b) and Corollary 3.3, the size lower bound from Lemma 3.1(c) combined with $\kappa + 1 \leq n$ from $\kappa$-connectivity already implies $2\kappa + 2 \leq n$).
   - **Machine-checked counterexamples** ([`erratum_thm_3_3_a_c5_counterexample`](Papers/arxiv_2405_15058/VertexConnectivity.lean#L819-L825) and [`erratum_thm_3_3_a_p3_counterexample`](Papers/arxiv_2405_15058/VertexConnectivity.lean#L831-L838)):
     - At $(n, m, \kappa) = (5, 5, 2)$, `cycleGraph 5` is $2$-vertex-connected of order $5$ and size $5 \leq \binom{4}{2} = 6$, while no $2$-connected path-complete graph of order $5$ exists.
     - At $(n, m, \kappa) = (3, 1, 1)$, `pathGraph 3` is $1$-vertex-connected of order $3$ and size $2 \geq 1 \leq \binom{2}{2} = 1$, while no $1$-connected path-complete graph of order $3$ exists.
   - **Repaired formalization**: [`remoteness_le_pkKappa_of_isVertexConnected`](Papers/arxiv_2405_15058/VertexConnectivity.lean#L772-L780) includes `2 * κ + 2 ≤ n`.

3. **Proposition 4.4(b) (`main.tex` lines 793–798)** — *Strict lower bound $1 < \varepsilon$ vs. non-strict $1 \leq \varepsilon$ when $m < m(PK^3_{n,m})$*:
   - **Compiled statement**: "Let $n, m \in \mathbb{N}$ with $\frac{9}{4}n - \varepsilon_3(n) \leq m < \binom{n}{2}$, where $\varepsilon_3$ is as defined in Lemma 4.1(c). Then $\rho(PK^3_{n,m}) = \frac{n}{4} - \frac{m}{2(n-1)} + \varepsilon$ for some $\varepsilon \in \mathbb{R}$ with $1 < \varepsilon < \frac{3}{2}$."
   - **Observation**: For $\lambda = 3$, $PK^3_{n,m}$ has size $m^* \in \{m, m+1, m+2\}$. When $PK^3_{n,m} = [K_1 + K_3]^k + K_2 + K_b$ (family $G_1^3$ with $a = 2$) and $m^* = m + k + 1$ (in particular $k = 1$, $m^* = m + 2$), the exact remainder is $\varepsilon = 1 + \frac{k + 1 - (m^* - m)}{2(n-1)} = 1$, violating the strict inequality $1 < \varepsilon$.
   - **Machine-checked counterexample** ([`erratum_prop_4_5_b_counterexample`](Papers/arxiv_2405_15058/LambdaApprox.lean#L454-L510)): At $(n, m) = (8, 16)$, $\frac{9}{4}\cdot 8 - \varepsilon_3(8) = 15 \leq 16 < \binom{8}{2} = 28$ (realized by the $4$-regular $3$-edge-connected square cycle [`mobiusChordGraph`](Papers/arxiv_2405_15058/LambdaApprox.lean#L417-L420) $C_8^2$ on `Fin 8` of exact size $16$), while $PK^3_{8,16} \cong K_1 + K_3 + K_2 + K_2$ has $m^* = 18$ edges and $\rho(PK^3_{8,16}) = \frac{13}{7} = \frac{8}{4} - \frac{16}{2\cdot 7} + 1$, so $\varepsilon = 1 \notin (1, \frac{3}{2})$.
   - **Repaired formalization**: [`exists_eps_remoteness_pkLambda_three`](Papers/arxiv_2405_15058/LambdaApprox.lean#L350-L355) proves the sharp bound $1 \leq \varepsilon < \frac{3}{2}$ on the full stated range, and [`exists_eps_remoteness_pkLambda_three_strict`](Papers/arxiv_2405_15058/LambdaApprox.lean#L359-L365) proves the strict bound $1 < \varepsilon < \frac{3}{2}$ whenever $m(PK^3_{n,m}) = m$.

## Module Architecture

### Reusable Graph-Remoteness Foundations (`PaperLib/Combinatorics/SimpleGraph/Remoteness/`)

- [`Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/Remoteness/Basic.lean): Vertex average distance `SimpleGraph.avgDist`, distance remoteness `SimpleGraph.remoteness`, directed out-transmissions `Digraph.outTransmission` and `Digraph.distRemoteness`, monotonicity and strict-drop theorems under edge addition, and `pathGraph` remoteness evaluations.
- [`SeqSum.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/Remoteness/SeqSum.lean): Sequential sums `SimpleGraph.seqSum`, clique sequential sums `SimpleGraph.cliqueSeqSum` and `SimpleGraph.cliqueListSeqSum`, shortest-path distances, transmissions, vertex- and edge-connectivity bounds, and distance-layer partition embedding (`Connected.exists_iso_le_cliqueSeqSum_of_dist`).
- [`ClassicBounds.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/Remoteness/ClassicBounds.lean): Classical remoteness bounds of Zelinka / Aouchiche–Hansen (Theorem 1.1), Entringer–Jackson–Snyder (Theorem 1.2), and Ai–Gerke–Gutin–Mafunda for strongly connected digraphs (Theorem 1.3), with equality characterizations and concrete sharpness witnesses.

### Paper Formalization (`Papers/arxiv_2405_15058/`)

All paper declarations live inside `namespace Papers.arxiv_2405_15058` and are re-exported by [`Papers/arxiv_2405_15058.lean`](Papers/arxiv_2405_15058/):

- [`KappaPathComplete.lean`](Papers/arxiv_2405_15058/KappaPathComplete.lean): Definition 3.1 ($\kappa$-connected path-complete graphs $K_1 + [K_\kappa]^\ell + K_a + K_b$), Lemma 3.1(a)–(c) (monotonicity under edge addition, size-remoteness comparability, existence characterization), extremal family `pkKappa` ($PK_{n,m,\kappa}$), and the `(3, 3, 1)` counterexample for Lemma 3.1(c).
- [`VertexConnectivity.lean`](Papers/arxiv_2405_15058/VertexConnectivity.lean): Theorem 3.2(a)–(b) via Claims 1–3, Corollary 3.3 (linear bound and sharpness via `kappaMStar`), Corollary 3.4 (extremal graph characterization for Entringer–Jackson–Snyder), Theorem 3.2(a) counterexamples (`cycleGraph 5` and `pathGraph 3`), and joint intended-domain witnesses.
- [`LambdaPathCompleteDefs.lean`](Papers/arxiv_2405_15058/LambdaPathCompleteDefs.lean): Definition 4.1 ($\lambda$-edge-connected path-complete families $G_1^\lambda, G_2^\lambda, G_3^\lambda$ for $\lambda \in \{2, 3\}$), exact vertex/edge/transmission formulas, connectivity, non-completeness, and Lemma 4.1(a).
- [`LambdaPathComplete.lean`](Papers/arxiv_2405_15058/LambdaPathComplete.lean): Lemma 4.1(b)–(c) (comparability, size bounds via `eps2`/`eps3`, gap bound), maximum remoteness evaluations for Corollary 4.3, and the extremal graph `pkLambda` ($PK^\lambda_{n,m}$).
- [`EdgeConnExtremal.lean`](Papers/arxiv_2405_15058/EdgeConnExtremal.lean): Theorem 4.2 via Claims 1–3, Corollary 4.3(a)–(b) (order-only bounds for $2$- and $3$-edge-connected graphs with full sharpness), and a joint non-vacuity witness on `Fin 6`.
- [`LambdaApprox.lean`](Papers/arxiv_2405_15058/LambdaApprox.lean): Proposition 4.4(a)–(b), the `(8, 16)` counterexample for Proposition 4.4(b) realized by [`mobiusChordGraph`](Papers/arxiv_2405_15058/LambdaApprox.lean#L417-L420) ($C_8^2$), and the $\lambda = 4$ comparison family (`lambdaFourK2Blocks` vs `g1Blocks 4`).
- [`EdgeConnBounds.lean`](Papers/arxiv_2405_15058/EdgeConnBounds.lean): Corollary 4.5(a)–(b) (piecewise linear upper bounds for $2$- and $3$-edge-connected graphs), additive-constant sharpness witnesses, and a concrete witness on `mobiusChordGraph`.
- [`TriangleFree.lean`](Papers/arxiv_2405_15058/TriangleFree.lean): Theorem 5.1 (upper bound on transmission and remoteness for connected triangle-free graphs) and Example 5.1 (bipartite sharpness graphs `bpkGraph`).
