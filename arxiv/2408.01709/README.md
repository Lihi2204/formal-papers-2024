# A spectral Lovász–Simonovits theorem (`arXiv:2408.01709`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yongtao Li, Lihua Feng, and Yuejian Peng, *A spectral Lovász–Simonovits theorem* (`arXiv:2408.01709`, manuscript dated 2026-03-18).

## Overview & Scope

This formalization covers all definitions, propositions, lemmas, claims, and main theorems proved in Sections 2–6 of `2026-3-18-Spectral_Lovasz-Simonovits_theorem.tex`, all proved solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live inside `namespace Papers.arxiv_2408_01709` and are stated on canonical `SimpleGraph` (`Mathlib`), `SimpleGraph.turanGraph` (`Mathlib`), `SimpleGraph.adjSpectralRadius` (`PaperLib`), `SimpleGraph.triangleCount` (`PaperLib`), and `SimpleGraph.IsBipartition` / `SimpleGraph.cutEdgeCount` / `SimpleGraph.bipartiteDist` (`PaperLib`) carriers.

Three localized statement adjustments in the source preprint—formal refutations and sharp repairs of Example 3.3 and the equality characterization of Lemma 3.4, together with the `1 ≤ k` and `[Nonempty V]` hypotheses in Theorem 3.6—are documented in [Formalization Notes](#formalization-notes). All downstream proofs and all three main theorems (Theorems 2.2, 2.3, and 2.5) are unaffected and proved in full.

## Main Theorems

| Paper Result | Lean Declaration | Module |
|---|---|---|
| Theorem 2.2 (`thm-Yn2q`) | `Papers.arxiv_2408_01709.spectral_lovasz_simonovits_matching` | `SpectralCounting.lean` |
| Theorem 2.3 (`thm-sp-LS`) | `Papers.arxiv_2408_01709.spectral_lovasz_simonovits_star` | `ExtremalUniqueness.lean` |
| Theorem 2.3 (extremal form, §5) | `Papers.arxiv_2408_01709.adjSpectralRadius_le_starTuranGraph_of_triangleCount_le` | `ExtremalUniqueness.lean` |
| Theorem 2.5 (`spectral-BC`) | `Papers.arxiv_2408_01709.spectral_balogh_clemen` | `TriangleCoveringStability.lean` |
| Lemma 3.1 (`lem-LLP`) | `adjSpectralRadius_matchingTuranGraph_isGreatestRoot_{even,odd}`, `sqrt_lt_adjSpectralRadius_matchingTuranGraph`, `adjSpectralRadius_matchingTuranGraph_lt` | `ExtremalGraphs.lean` |
| Proposition 3.2 (`prop-Y-less-T`) | `adjSpectralRadius_matchingTuranGraph_lt_starTuranGraph` | `ExtremalGraphs.lean` |
| Example 3.3 (`exam`, refutation & repair) | `example_tightness_counterexample`, `example_tightness_counterexample_225`, `example_tightness_repaired` | `ExtremalGraphs.lean` |
| Lemma 3.4 (`thm-BN-CFTZ-NZ`) | `triangleCount_ge_spectral_bound`, `triangleCount_eq_spectral_bound_iff`, `spectral_bound_eq_counterexample`, `isCompleteBipartiteGraph_of_spectral_bound_eq_of_ge_half` | `TriangleBounds.lean` |
| Theorem 3.5 (`thm-far-bipartite`) | `triangleCount_ge_of_isFarFromBipartite` | `TriangleBounds.lean` |
| Theorem 3.6 (`thm-tri-effi`) | `spectral_stability_few_triangles` | `TriangleBounds.lean` |
| Lemmas 4.1–4.7 | `exists_approx_bipartition`, `induce_add_induce_le_q`, `refine_partition_and_degree`, `perronVector_entry_gt`, `two_div_mul_turan_sub_sqrt_lt`, `bipartition_balanced`, `adjSpectralRadius_lt_matchingTuranGraph_of_edges_le` | `SpectralCounting.lean` |
| Proposition 4.8 | `turan_add_edges_lt_matchingTuranGraph` | `SpectralCounting.lean` |
| Lemmas 5.1–5.2 | `adjSpectralRadius_lt_of_edgeRotation`, `sum_degree_sq_le` | `TriangleBounds.lean` |
| Lemma 5.3 (`lem-star`) | `extremal_part_isStar_or_isC4` | `ExtremalStar.lean` |
| Lemma 5.4 (`lem-x-S`) | `starTuranGraph_even_perron_sum_bounds`, `starTuranGraph_even_perron_sum_bounds_canon` | `ExtremalSplit.lean` |
| Lemma 5.5 | `extremal_even_one_part_empty`, `extremal_even_single_star` | `ExtremalSplit.lean`, `ExtremalUniqueness.lean` |
| Section 6 Claims 1–2 | `spectral_balogh_clemen_claim1`, `spectral_balogh_clemen_claim2` | `TriangleCoveringStability.lean` |

Section 7 contains open problems and conjectures without proofs; those open questions are outside the proved results of the paper.

## Module Map

- [`Papers/arxiv_2408_01709.lean`](Papers/arxiv_2408_01709/): top-level export module.
- [`Defs.lean`](Papers/arxiv_2408_01709/Defs.lean): extremal graph constructions (`matchingTuranGraph`, `starTuranGraph`, `c4TuranGraph`), `IsFarFromBipartite`, `IsTriangleCover`, `triangleCoveringNumber`, Rayleigh/Perron helpers, and edge/triangle counts.
- [`ExtremalGraphs.lean`](Papers/arxiv_2408_01709/ExtremalGraphs.lean): quotient-matrix characteristic polynomials and spectral radius bounds for `Y_{n,2,q}`, `T_{n,2,q}`, and `c4TuranGraph`, including Lemma 3.1, Proposition 3.2, the refutation and sharp repair of Example 3.3, and `λ(c4TuranGraph n) < λ(T_{n,2,4})`.
- [`TriangleBounds.lean`](Papers/arxiv_2408_01709/TriangleBounds.lean): trace/eigenvalue identities, Lemma 3.4 (inequality, sharp equality characterization, counterexample to the literal isolated-vertex omission, and `λ ≥ n/2` refinement), Theorem 3.5, Theorem 3.6, Lemma 5.1, Lemma 5.2, and bipartition triangle counting.
- [`SpectralCounting.lean`](Papers/arxiv_2408_01709/SpectralCounting.lean): Section 4 structural lemmas (Lemmas 4.1–4.7), Theorem 2.2 (`spectral_lovasz_simonovits_matching`), and Proposition 4.8.
- [`ExtremalStar.lean`](Papers/arxiv_2408_01709/ExtremalStar.lean): `IsStarOn`, `IsC4On`, `IsMaxSpectralWithTriangles`, graph isomorphism bridges, and Lemma 5.3 (`extremal_part_isStar_or_isC4`).
- [`ExtremalSplit.lean`](Papers/arxiv_2408_01709/ExtremalSplit.lean): Lemma 5.4 (`starTuranGraph_even_perron_sum_bounds`) and double-eigenvector single-part elimination (`extremal_even_one_part_empty`).
- [`ExtremalUniqueness.lean`](Papers/arxiv_2408_01709/ExtremalUniqueness.lean): odd- and even-order extremal characterizations, Lemma 5.5, Theorem 2.3 (`spectral_lovasz_simonovits_star`), and concrete non-vacuity witnesses for Theorems 2.2 and 2.3.
- [`TriangleCoveringStability.lean`](Papers/arxiv_2408_01709/TriangleCoveringStability.lean): Section 6 Claims 1–2, direct proofs for `s = 1, 2`, Theorem 2.5 (`spectral_balogh_clemen`), and concrete non-vacuity witnesses.

## Source & Attribution

- **Title**: *A spectral Lovász–Simonovits theorem*
- **Author(s)**: Yongtao Li, Lihua Feng, Yuejian Peng
- **Copyright**: Copyright © 2026 Yongtao Li, Lihua Feng, Yuejian Peng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.01709 (`arXiv:2408.01709v2`, originally posted August 2024; revised manuscript dated 2026-03-18); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source manuscript: `2026-3-18-Spectral_Lovasz-Simonovits_theorem.tex` (`arXiv:2408.01709`, dated 2026-03-18).

### 1. Example 3.3 (lines 758–808): threshold `q = 0.8 √n`

- **Compiled statement**: Example 3.3 (`2026-3-18-Spectral_Lovasz-Simonovits_theorem.tex:758-761`) asserts that if $q = 0.8\sqrt{n}$ and $n \ge 110$ are integers, then $\lambda(T_{n,2,q-1}) > \lambda(Y_{n,2,q})$ while $T_{n,2,q-1}$ has $(q-1)\lfloor n/2\rfloor$ triangles.
- **Discrepancy**: The characteristic-polynomial calculation for $T_{n,2,q-1}$ in the proof (lines 766–773 and 789–799) has an algebraic sign/coefficient error in the difference $x f_i(x) - g_i(x)$. In fact, for **every** pair of integers $n \ge 110$ and $q = \frac{4}{5}\sqrt{n}$, the reverse strict inequality $\lambda(T_{n,2,q-1}) < \lambda(Y_{n,2,q})$ holds.
- **Formal refutation**: `Papers.arxiv_2408_01709.example_tightness_counterexample` (and concrete witness `Papers.arxiv_2408_01709.example_tightness_counterexample_225` at $n = 225, q = 12$) in `ExtremalGraphs.lean`, proved under standard Lean axioms.
- **Sharp repair**: The qualitative tightness conclusion $q = O(\sqrt{n})$ in the Remark following Theorem 2.2 remains completely valid once $q$ exceeds $\sqrt{n}$ slightly: whenever $2 \le q$, $2q \le \lceil n/2 \rceil$, and $n + 4 \le q^2 - 3q$ (in particular for $q \ge \sqrt{n} + 2$ with $n$ large enough), $\lambda(Y_{n,2,q}) < \lambda(T_{n,2,q-1})$ while $t(T_{n,2,q-1}) = (q-1)\lfloor n/2\rfloor$. This is proved in `Papers.arxiv_2408_01709.example_tightness_repaired` (`ExtremalGraphs.lean`).

### 2. Lemma 3.4 (lines 822–829): isolated vertices in the equality case

- **Compiled statement**: Lemma 3.4 (`2026-3-18-Spectral_Lovasz-Simonovits_theorem.tex:822-829`) states that for any graph $G$ with $m$ edges, $t(G) \ge \frac{\lambda(\lambda^2 - m)}{3}$, with equality if and only if $G$ is a complete bipartite graph.
- **Discrepancy**: Adding isolated vertices to a complete bipartite graph leaves $m$, $\lambda(G)$, and $t(G) = 0$ unchanged, so equality holds if and only if $G$ is a complete bipartite graph together with zero or more isolated vertices (`IsCompleteBipartitePlusIsolated G`).
- **Formal refutation**: `Papers.arxiv_2408_01709.spectral_bound_eq_counterexample` (`TriangleBounds.lean`) exhibits $G = K_{1,1} \sqcup K_1$ on `Fin 3`, which attains equality in Lemma 3.4 yet is not a complete bipartite graph on its vertex set, proved under standard Lean axioms.
- **Sharp repair**: `Papers.arxiv_2408_01709.triangleCount_eq_spectral_bound_iff` (`TriangleBounds.lean`) establishes the exact equivalence with `IsCompleteBipartitePlusIsolated G`, and `Papers.arxiv_2408_01709.isCompleteBipartiteGraph_of_spectral_bound_eq_of_ge_half` proves that under the additional hypothesis $\lambda(G) \ge n/2$ used in Theorem 3.6, no isolated vertices can occur and $G \cong K_{n/2, n/2}$.

### 3. Theorem 3.6 (Section 3.3): added hypotheses `1 ≤ k` and `[Nonempty V]`

- **Compiled statement**: Theorem 3.6 states that if $G$ is an $n$-vertex graph with $\lambda(G) \ge n/2$ and $t(G) \le kn/2$, then $e(G) > \frac{n^2}{4} - 3k$, there exists a bipartition $V(G) = S \cup T$ with $e(S,T) \ge \frac{n^2}{4} - 9k$ and $\frac{n}{2} - 3\sqrt{k} \le |S|, |T| \le \frac{n}{2} + 3\sqrt{k}$, and $\frac{n}{2} - 12k \le \delta(G) \le \lambda(G) \le \Delta(G) \le \frac{n}{2} + 9k$.
- **Discrepancy**: The theorem statement does not explicitly restrict $k$ or require $n \ge 1$, leading to two edge-case gaps:
  - When $k = 0$, the complete balanced bipartite graph $G = K_{n/2, n/2}$ (for even $n \ge 2$) satisfies $\lambda(G) = n/2$ and $t(G) = 0 = kn/2$, yet has $e(G) = n^2/4 = n^2/4 - 3k$, violating the strict inequality $e(G) > n^2/4 - 3k$.
  - When $0 < k < 1$, the proof's final degree bounds $\delta(G) > (n/2 - 3\sqrt{k}) - 9k \ge n/2 - 12k$ and $\Delta(G) < (n/2 + 3\sqrt{k}) + 6k \le n/2 + 9k$ rely on the inequality $3\sqrt{k} \le 3k$, which holds for $k \ge 1$ but fails for $0 < k < 1$.
  - Nonemptiness (`[Nonempty V]`, i.e., $n \ge 1$) is also required so that $\delta(G)$, $\Delta(G)$, and division by $n$ in the proof are well-defined.
- **Formalized statement**: `Papers.arxiv_2408_01709.spectral_stability_few_triangles` (`TriangleBounds.lean`) formalizes all conclusions of Theorem 3.6 under the explicit hypotheses `[Nonempty V]` and `hk : 1 ≤ k`, which resolves both gaps while matching the intended positive-parameter regime.
