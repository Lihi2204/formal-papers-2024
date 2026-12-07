# Note on Set Representation of Bounded Degree Hypergraphs (`arXiv:2402.16984`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Two statement discrepancies appear in the compiled LaTeX source `NoteonSetRepresentationofBoundedDegreeHypergraphs.tex` (`arXiv:2402.16984v2`):

### 1. Missing upper bound $\Delta \le n$ in Theorem 1.2 (lines 162–169)

- **Source statement**: Theorem 1.2 asserts that for every $r \ge 3$, there exists $n_0 = n_0(r)$ such that for every $n \ge n_0$ and every $\Delta$, there exists an $r$-uniform hypergraph $G$ on $n$ vertices with $\Delta(G) \le \Delta$ and $\tilde{\theta}(G) \ge \frac{\Delta}{4} \log n$.
- **Note**: No upper bound on $\Delta$ in terms of $n$ is stated in Theorem 1.2, whereas Section 3 (line 597) uses $\Delta \le n$. For any $r$-uniform hypergraph $G$ on $n$ vertices, any set $S$ with one element per edge $1$-represents $G$, so $\tilde{\theta}(G) \le \theta_1(G) \le |E(G)| \le \binom{n}{r}$ unconditionally. Taking $n = \max(n_0, 3)$ (so $\log n > 1$) and $\Delta = 4\binom{n}{r} + 1$ gives
  $$\tilde{\theta}(G) \le \binom{n}{r} < \frac{\Delta}{4} \log n$$
  for every $r$-uniform hypergraph $G$ on $n$ vertices (all of which satisfy $\Delta(G) \le \binom{n-1}{r-1} \le \Delta$).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2402_16984.mainThm2_unguarded_counterexample` in [`LowerBound.lean`](Papers/arxiv_2402_16984/LowerBound.lean).
  - Amended theorem: `Papers.arxiv_2402_16984.lower_bound_main_thm` in [`LowerBound.lean`](Papers/arxiv_2402_16984/LowerBound.lean), adding the hypothesis $\Delta \le n$.

### 2. Overestimate in the union-of-matchings count in Inequality (14) (Section 3, lines 597–601)

- **Source statement**: In Section 3, after defining $\mathcal{H}^{(r)}(n, \Delta)$ and $\mathcal{M}^{(r)}(n)$, the text states that each union of $\Delta$ matchings from $\mathcal{M}^{(r)}(n)$ has maximum degree $\le \Delta$ (with $\Delta \le n$) and deduces Inequality (14):
  $$|\mathcal{H}^{(r)}(n, \Delta)| \ge \binom{|\mathcal{M}^{(r)}(n)|}{\Delta}.$$
- **Note**: Mapping a $\Delta$-set of almost perfect matchings $\{M_1, \dots, M_\Delta\} \subseteq \mathcal{M}^{(r)}(n)$ to the hypergraph $G = \bigcup_{i=1}^{\Delta} M_i$ is not injective because distinct collections of $\Delta$ matchings can have the same edge union. At $r = 3$ and $\Delta = n$, every $G \in \mathcal{H}^{(3)}(n, n)$ has at most $K = \lfloor n^2 / 3 \rfloor$ edges, giving
  $$|\mathcal{H}^{(3)}(n, n)| \le \sum_{k=0}^{K} \binom{\binom{n}{3}}{k} \le (K + 1) \binom{\binom{n}{3}}{K} \le (n^2 + 1)(2n)^{n^2 / 3}$$
  for large $n$, whereas Claim 3.1 gives $|\mathcal{M}^{(3)}(n)| \ge (n / (3e))^{n/2}$, so $\binom{|\mathcal{M}^{(3)}(n)|}{n}$ grows on the order of $n^{n^2 / 2 - O(n^2 / \log n)}$, strictly exceeding $|\mathcal{H}^{(3)}(n, n)|$ for all sufficiently large $n$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2402_16984.eqn_numberofgraphs_counterexample` in [`LowerBound.lean`](Papers/arxiv_2402_16984/LowerBound.lean).
  - Repaired proof: `lower_bound_main_thm` in [`LowerBound.lean`](Papers/arxiv_2402_16984/LowerBound.lean) bounds the multiplicity of each union $G \in \mathcal{H}^{(r)}(n, \Delta)$: since $|E(G)| \le \lfloor \Delta n / r \rfloor \le n^2$, $G$ contains at most $\binom{n^2}{\lfloor n/r \rfloor}$ matchings from $\mathcal{M}^{(r)}(n)$, so each fiber has size at most $\binom{\binom{n^2}{\lfloor n/r \rfloor}}{\Delta}$. Dividing $\binom{|\mathcal{M}^{(r)}(n)|}{\Delta}$ by this fiber bound cancels both $\Delta!$ and $\lfloor n/r \rfloor!$, yielding $|\mathcal{H}^{(r)}(n, \Delta)| \ge \bigl(n^{n - 2\lfloor n/r \rfloor} / (2(er)^n r!)\bigr)^\Delta$, which still beats $(t + 1) 2^{tn}$ at $t = \lfloor \frac{\Delta}{4} \log n \rfloor$ for all sufficiently large $n \ge n_0(r)$.

## Source & Attribution

- **Title**: *Note on set representation of bounded degree hypergaphs*
- **Author(s)**: Ayush Basu, Griffin Johnston, Vojtěch Rödl, Marcelo Sales
- **Copyright**: Copyright © 2024 Ayush Basu, Griffin Johnston, Vojtěch Rödl, Marcelo Sales (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.16984 (`arXiv:2402.16984v2`, updated 2024-12-24); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the compiled LaTeX preprint `arXiv:2402.16984v2` (`NoteonSetRepresentationofBoundedDegreeHypergraphs.tex`) in Lean 4 using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All definitions, lemmas, propositions, claims, and theorems in Sections 1–3 are proved directly on finite `r`-uniform hypergraphs (`TauCeti.UniformHypergraph`), with two source discrepancies in Section 1 / Section 3 documented and repaired in `## Formalization Notes`:
- **Lower bound (Theorem 1.2)**: formalized in `lower_bound_main_thm` with the missing upper bound $\Delta \le n$ restored (which the source proof uses implicitly on the first page of Section 3). Without $\Delta \le n$, `mainThm2_unguarded_counterexample` proves that the stated bound fails for every $r \ge 3$ and $n_0$.
- **Bounded-degree hypergraph count (Inequality (14))**: the direct injection lower bound $|\mathcal{H}^{(r)}(n, \Delta)| \ge \binom{|\mathcal{M}^{(r)}(n)|}{\Delta}$ in Section 3 is false at $\Delta = n$ for all sufficiently large $n$ (`eqn_numberofgraphs_counterexample` at $r = 3$); `lower_bound_main_thm` instead bounds the maximum fiber size of the union-of-matchings map cleanly to establish $\tilde{\theta}(G) \ge \frac{\Delta}{4} \log n$.

## Section-to-Module Map

| Source location (`arXiv:2402.16984v2`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (`k`-representation, $\theta_k$, $\theta$, $\tilde{\theta}$) | [`Defs.lean`](Papers/arxiv_2402_16984/Defs.lean) | `IsKRepFamily`, `IsKRep`, `IsRep`, `kRepNum`, `repNum`, `tildeRepNum`, `exists_isKRep_fin_mul_card_edges`, `exists_k_le_of_tildeRepNum_le` |
| Section 2, Lemma 2.2 (Chernoff Sampling Lemma) | [`ChernoffSampling.lean`](Papers/arxiv_2402_16984/ChernoffSampling.lean) | `chernoff_sampling_lemma` |
| Section 2, Lemma 2.1 (Matching Decomposition) | [`UpperBound.lean`](Papers/arxiv_2402_16984/UpperBound.lean) | `matching_decomposition` |
| Section 2, Construction & Proposition 2.4 (Bounds on Intersections) | [`UpperBound.lean`](Papers/arxiv_2402_16984/UpperBound.lean) | `vertexColorSubset`, `repSetFamily`, `matchingCoverCount`, `card_inter_repSetFamily_eq_sum`, `bounds_on_intersections`, `inter_card_le_two_of_not_mem` |
| Section 2, Lemma 2.3 & Section 1, Theorem 1.1 (Upper Bound) | [`UpperBound.lean`](Papers/arxiv_2402_16984/UpperBound.lean) | `upper_bound_main_lemma`, `upper_bound_main_thm`, `exists_nonvacuous_upper_bound_witness` |
| Section 3, Claim 3.1 & Section 1, Theorem 1.2 (Lower Bound, repaired) | [`LowerBound.lean`](Papers/arxiv_2402_16984/LowerBound.lean) | `boundedDegHypergraphs`, `almostPerfectMatchings`, `factorial_mul_card_almostPerfectMatchings`, `claim_number_of_matchings`, `lower_bound_main_thm` |
| Section 1 (Theorem 1.2) & Section 3 (Inequality (14)) formalization notes | [`LowerBound.lean`](Papers/arxiv_2402_16984/LowerBound.lean) | `mainThm2_unguarded_counterexample`, `eqn_numberofgraphs_counterexample` |
| Umbrella export | [`../arxiv_2402_16984.lean`](Papers/arxiv_2402_16984/) | Re-exports all four modules |
