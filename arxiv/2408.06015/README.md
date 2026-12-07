# Formalization of `arXiv:2408.06015`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) with standard axioms of:

> Andrzej Grzesik, Vojtěch Rödl, and Jan Volec,
> *Subgraphs with a positive minimum semidegree in digraphs with large outdegree*,
> `ordeg.tex` (`arXiv:2408.06015`).

## Formalization Notes

Statement discrepancies noted during formalization of `ordeg.tex`
(*Subgraphs with a positive minimum semidegree in digraphs with large outdegree*, Andrzej Grzesik,
Vojtěch Rödl, and Jan Volec) are documented below with the exact source location, mathematical
explanation, compiling Lean 4 counterexample satisfying all remaining hypotheses, and sharp
amended theorems.

---

### 1. Universal ratio inequality $\ell \le \left(1 + \frac{k+1}{k^2}\right) \frac{d(d+1)}{2n}$ fails for large $n \ge n_0$ (Section 3, Proposition 2, line 234)

1. **Source location**: `ordeg.tex`, Section 3 (`sec:construction`),
   Proposition 2, lines 231–235 (specifically the second inequality in
   line 234:
   $$\max_{H \subseteq T} \delta^\pm(H) \le \ell \le \left(1 + \frac{k+1}{k^2}\right) \cdot \frac{d(d+1)}{2n}$$
   asserted for every integer $n \ge n_0 := (k+1)d + \ell$ with $d := 2k\ell - 1$).
2. **Counterexample explanation**: For fixed positive integers $k, \ell \ge 1$, both $d = 2k\ell - 1$
   and $n_0 = (k+1)d + \ell$ are fixed constants, so as $n \to \infty$ the right-hand side
   $\left(1 + \frac{k+1}{k^2}\right) \frac{d(d+1)}{2n}$ tends to $0$ while $\ell \ge 1$ stays
   constant. Explicitly, take $k = 1$ and $\ell = 1$, giving $d = 1$ and $n_0 = 3$; for $n = 4 \ge
   n_0$, the left-hand side is $\ell = 1$, whereas the right-hand side evaluates to
   $$\left(1 + \frac{1+1}{1^2}\right) \cdot \frac{1 \cdot 2}{2 \cdot 4} = 3 \cdot \frac{1}{4} = \frac{3}{4} < 1.$$
   In the source proof, the ratio inequality (line 273) actually substitutes $n = n_0$ (where
   $\frac{n}{kd} = 1 + \frac{d+\ell}{kd} \le 1 + \frac{k+1}{k^2}$), whereas the $n > n_0$ extension
   (lines 276–280) only preserves $\delta^+(T) = d$ and $\max_{H \subseteq T} \delta^\pm(H) \le \ell$
   for all $n \ge n_0$. Indeed, for fixed $k, \ell \ge 1$, $\ell \le \left(1 + \frac{k+1}{k^2}\right)
   \frac{d(d+1)}{2n}$ holds if and only if $n \le \left(1 + \frac{k+1}{k^2}\right) k d$ (using
   $d + 1 = 2k\ell$).
3. **Compiling Lean counterexample** (`Papers/arxiv-2408.06015/TournamentConstruction.lean`):
   - `Papers.arxiv_2408_06015.not_forall_ge_construction_ratio_bound`
4. **Sharp amended theorems** (`Papers/arxiv-2408.06015/TournamentConstruction.lean`):
   - `Papers.arxiv_2408_06015.exists_isTournament_minOutDegree_eq_and_forall_subgraph_minSemidegree_le`
     (universal tournament construction with $\delta^+(T) = d$ and $\delta^\pm(H) \le \ell$ for all
     $H \subseteq T$ and every $n \ge n_0$)
   - `Papers.arxiv_2408_06015.exists_isTournament_minOutDegree_eq_and_le_ratio_bound` (joint bound including the
     ratio inequality under the sharp upper condition $n \le \left(1 + \frac{k+1}{k^2}\right) k d$)
   - `Papers.arxiv_2408_06015.exists_isTournament_minOutDegree_eq_and_le_ratio_bound_base` (unconditional joint
     bound at $n = n_0$)

## Source & Attribution

- **Title**: *Subgraphs with a positive minimum semidegree in digraphs with large outdegree*
- **Author(s)**: Andrzej Grzesik, Vojtěch Rödl, and Jan Volec
- **Copyright**: Copyright © 2024–2025 the authors (retained under the license)
- **Source**: https://arxiv.org/abs/2408.06015v2 (`arXiv:2408.06015v2`; published in *Innovations in Graph Theory*, Vol. 2 (2025), pp. 301–312, DOI: `10.5802/igt.14`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode)
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint, translating and formalizing its mathematical statements and proofs in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Open conjecture handling**: The conditional Caccetta–Häggkvist consequence in Section 4.3 (`Papers.arxiv_2408_06015.one_div_ceil_le_maxRelativeSemidegree_of_caccettaHaggkvist` and `Papers.arxiv_2408_06015.one_div_ceil_le_maxRelativeSemidegree_of_caccettaHaggkvistConjecture`) assumes the canonical open conjecture predicate `Digraph.CaccettaHaggkvistConjectureAt` / `Digraph.CaccettaHaggkvistConjecture` (`PaperLib.Combinatorics.Digraph.BipartiteCycle`) explicitly as a `Prop` hypothesis.

## Architecture

### Reusable Infrastructure (`PaperLib/`)

- [`PaperLib/Combinatorics/Digraph/Subgraph.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Digraph/Subgraph.lean):
  Canonical `Digraph.Subgraph` lattice, `Subgraph.coe`, `Subgraph.spanningCoe`, `Digraph.induceSubgraph`, `Digraph.toSubgraph`, intrinsic `Set.ncard`/`sInf` degree and semidegree invariants (`Subgraph.minOutDegree`, `Subgraph.minInDegree`, `Subgraph.minSemidegree`, `Subgraph.vertCard`), and copy bridges (`Subgraph.toCopy`, `Copy.toSubgraph`, `Copy.isoToSubgraphCoe`, `Digraph.exists_subgraph_of_containsCopy`).
- [`PaperLib/Combinatorics/Digraph/ShortCycle.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Digraph/ShortCycle.lean):
  Directed cycle blowups `Digraph.directedCycleBlowup`, degree/copy bounds (`Copy.minSemidegree_mul_le_card_directedCycleBlowup`), and the Chvátal–Szemerédi (1983) short-cycle theorem (`Digraph.exists_indexedCycle_mul_lt_two_mul_card`, `Digraph.exists_indexedCycle_lt_two_div_of_real_le_minOutDegree`).
- [`PaperLib/Combinatorics/ExtremalGraphTheory/HypergraphTuran.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/ExtremalGraphTheory/HypergraphTuran.lean):
  Complete multipartite uniform hypergraphs `TauCeti.UniformHypergraph.completeMultipartite`, Erdős's 1964 explicit hypergraph Turán upper bound, and polylogarithmic complete-multipartite supersaturation (`exists_embeds_completeMultipartite_polylog_of_card_edges_ge`).
- [`PaperLib/Combinatorics/Digraph/CycleSupersaturation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Digraph/CycleSupersaturation.lean):
  Oriented regular cluster digraph via Hall's theorem, directed `ℓ`-cycle counting along regular blowup chains, cluster-hypergraph to `directedCycleBlowup` alignment, `Θ(n^ℓ)` cycle supersaturation (`exists_card_indexedCycle_ge_mul_pow_of_minOutDegree`), and polylogarithmic blowup containment (`exists_copy_directedCycleBlowup_polylog_of_minOutDegree`).

### Paper Modules (`Papers/arxiv-2408.06015/`)

- [`Papers/arxiv-2408.06015.lean`](Papers/arxiv_2408_06015/): Umbrella re-exporting the four modules below.
- [`GreedySemidegree.lean`](Papers/arxiv_2408_06015/GreedySemidegree.lean): Spanning `d`-out-regular reduction, Section 2 greedy vertex-removal and double-counting proof of Theorem 1, Section 1.2 positive-outdegree (`≥ 1`) and `√(2n)` (`≥ 2`) corollaries, and the Section 4 `α^2 / 2` dense bound.
- [`TournamentConstruction.lean`](Papers/arxiv_2408_06015/TournamentConstruction.lean): Extremal base and source-extended tournaments (Proposition 2), compiling counterexample for the unbounded `n ≥ n₀` ratio inequality (`Papers.arxiv_2408_06015.not_forall_ge_construction_ratio_bound`), sharp amended bounds, `√(2n) - 2` witness, and rational dense construction ((1)).
- [`DenseDigraphs.lean`](Papers/arxiv_2408_06015/DenseDigraphs.lean): Sections 4.1 (`h(n, α)`, `h(α)`, `1 - √(3 - 4α + α^2) > α^2 / 2` for `α ≥ 0.7832`) and 4.2 (`α < 1 / 2`, `\widehat{h}(n, α)`, `\widehat{h}(α)`, `h(α) ≤ \widehat{h}(α)`, `1 - α - √(3 - 8α + 4α^2) > α^2 / 2` above the unique positive root `α₁ < 0.4528` of `x^4 + 4x^3 - 16x^2 + 24x - 8`), via exact discrete indegree-greedy peeling with zero `O(1 / n)` loss and `circulantDigraph` upper bounds.
- [`NormalizedSemidegree.lean`](Papers/arxiv_2408_06015/NormalizedSemidegree.lean): Section 4.3 relative minimum semidegree `Papers.arxiv_2408_06015.maxRelativeSemidegree` (`μ(G)`), exact evaluation `μ(C_ℓ[b]) = 1 / ℓ ≤ α`, unconditional `α / 2 < μ(G)`, conditional `1 / ⌈1 / α⌉ ≤ μ(G)` on `Digraph.CaccettaHaggkvistConjecture`, and large polylogarithmic `directedCycleBlowup ℓ b` subdigraphs.
- `## Formalization Notes`: Statement discrepancy documentation for Proposition 2 (line 234).
