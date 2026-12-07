# Formalization of `arXiv:2401.12984v1`: *Spectral conditions for graphs in which every edge belongs to a factor*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Omitted $k \ge 2$ hypothesis in Theorems 1.3 and 1.4

- **Location in compiled source**: `arXiv:2401.12984v1`, `main.tex`, Section 1, Theorem 1.3 (`\label{Cai3}`, lines 73–75) and Theorem 1.4 (`\label{Cai4}`, lines 77–79); cf. Section 1, line 41 and Section 4, Lemmas 4.1–4.5 (lines 447, 457, 513, 608, 667).
- **Note**: Section 1 (line 41) defines $S(k) = \{K_{1,1}, \dots, K_{1,k}\}$ for any positive integer $k \ge 1$, noting that a $\{K_{1,1}\}$-factor ($S(1)$-factor) is a $1$-factor, and Theorems 1.3 and 1.4 state spectral sufficient conditions for an $S(k)$-factor covering any given edge in a $K_{1,1}$ or $K_{1,2}$ component without restricting $k$ to $k \ge 2$. Every lemma in Section 4 invoked in the proofs of Theorems 1.3 and 1.4 — including the Chen–Egawa–Kano characterization (Lemma 4.1, citing Chen, Egawa, and Kano, *Ars Combin.* **28** (1989), 65–70) and the quotient-polynomial bounds (Lemmas 4.2–4.5) — explicitly assumes $k \ge 2$. At $k = 1$, an $S(1)$-factor is a $1$-factor, for which the extremal graph on even order $n$ is $K_2 \vee (K_1 \cup K_{n-3})$ (Corollaries 3.1 and 3.2, lines 299–300 and 433–434) rather than $K_2 \vee (2 K_1 \cup K_{n-4})$, and no $1$-factor exists on odd order $n$.
- **Machine-checked counterexamples (`Papers/arxiv_2401_12984/StarFactorSpectral.lean`)**:
  1. **Even order ($n = 10, k = 1$, $G = K_2 \vee (K_1 \cup K_7)$)**: `Papers.arxiv_2401_12984.cliqueJoinIso_two_one_seven_counterexample_at_k_eq_one` verifies that $G = \text{cliqueJoinIso } 2\ 1\ 7$ is a finite simple graph of even order $n = 10$ without isolated vertices (and admitting an $S(1)$-factor globally) satisfying $10 \ge \frac{3}{2}(1) + 7$, $10 \ge 2(1) + 6$, $\rho(G) > \rho(K_2 \vee (2 K_1 \cup K_6))$, $q(G) > q(K_2 \vee (2 K_1 \cup K_6))$, and $G \not\cong K_2 \vee (2 K_1 \cup K_6)$, yet admitting no $S(1)$-factor that contains its outer $K_2$ edge.
  2. **Odd order ($n = 9, k = 1$, $G = K_9$)**: `Papers.arxiv_2401_12984.top_fin_nine_counterexample_at_k_eq_one` verifies that $K_9$ has no isolated vertices and satisfies $9 \ge \frac{3}{2}(1) + 7$, $9 \ge 2(1) + 6$, $\rho(K_9) > \rho(K_2 \vee (2 K_1 \cup K_5))$, $q(K_9) > q(K_2 \vee (2 K_1 \cup K_5))$, and $K_9 \not\cong K_2 \vee (2 K_1 \cup K_5)$, yet admits no $S(1)$-factor by vertex parity.
- **Formalized resolution**: Theorems 1.3 and 1.4 are formalized with the explicit hypothesis `(hk : 2 ≤ k)` in `Papers.arxiv_2401_12984.hasStarFactorWithEdgeInK11OrK12_or_iso_of_adjSpectralRadius` and `Papers.arxiv_2401_12984.hasStarFactorWithEdgeInK11OrK12_or_iso_of_signlessLapSpectralRadius` (`Papers/arxiv_2401_12984/StarFactorSpectral.lean`), while the $k = 1$ ($1$-factor) case on even order $n$ is covered by Corollaries 3.1 and 3.2 (`Papers/arxiv_2401_12984/MatchingSpectral.lean`).

### 2. Boundary case $k = n$ in Lemma 3.1

- **Location in compiled source**: `arXiv:2401.12984v1`, `main.tex`, Section 3, Lemma 3.1 (`\label{matching}`, lines 166–170); cf. Section 1, line 54.
- **Note**: Section 1 (`main.tex` line 54) introduces the problem for a graph on $n$ vertices possessing *"a matching of size (at least) $\frac{n - k}{2}$ for $0 \le k \le n$ containing any given edge"*, whereas Lemma 3.1 states the parameter range $0 \le k \le n$ with $k \equiv n \pmod 2$ for *"a matching of size $\frac{n - k}{2}$ containing any given edge"* without repeating *"(at least)"*. When $0 \le k < n$, $(n - k)/2 \ge 1$ and any matching of size at least $(n - k)/2$ containing a given edge $e$ can be pruned to exact size $(n - k)/2$ while retaining $e$ (`hasMatchingContainingEveryEdge_iff_atLeast`). At the boundary $k = n$, $(n - k)/2 = 0$: under line 54's *"size (at least) $\frac{n - k}{2}$"* reading, the Tutte-type condition holds and every edge lies in a matching of size at least $0$; under the exact-size $0$ reading, no matching of $0$ edges can contain an edge whenever $E(G) \ne \emptyset$. (All applications of Lemma 3.1 in Theorems 1.1 and 1.2 assume $n \ge 5k + 6$, so $k < n$ holds throughout Section 3.)
- **Machine-checked boundary witness (`Papers/arxiv_2401_12984/MatchingCover.lean`)**:
  - **Complete graph $K_2$ at $n = k = 2$**: `Papers.arxiv_2401_12984.top_fin_two_boundary_at_k_eq_n` verifies on $G = K_2$ (`(⊤ : SimpleGraph (Fin 2))`) that $o(G - S) \le |S| + 2$ and $o(G - S) = |S| + 2 \Rightarrow S$ independent hold for every proper subset $S \subset V(K_2)$, and `HasMatchingAtLeastContainingEveryEdge K_2 0` holds, whereas `HasMatchingContainingEveryEdge K_2 0` is false because the edge of $K_2$ cannot belong to a matching of cardinality $0$.
- **Formalized resolution**: Both forms are proved in `Papers/arxiv_2401_12984/MatchingCover.lean`: `Papers.arxiv_2401_12984.hasMatchingAtLeastContainingEveryEdge_iff` for all $0 \le k \le n$ with $k \equiv n \pmod 2$, and `Papers.arxiv_2401_12984.hasMatchingContainingEveryEdge_iff` for all $0 \le k < n$ with $k \equiv n \pmod 2$.

## Source & Attribution

- **Title**: *Spectral conditions for graphs in which every edge belongs to a factor*
- **Author(s)**: Jin Cai, Bo Zhou
- **Copyright**: Copyright © 2024 Jin Cai, Bo Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.12984 (`arXiv:2401.12984v1`, submitted 2024-01-15); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2401_12984.lean` and `Papers/arxiv_2401_12984/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical content of Jin Cai and Bo Zhou, *Spectral conditions for graphs in which every edge belongs to a factor* (`arXiv:2401.12984v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`; Lean `v4.36.0`, `module` system), with zero `sorry`s, zero external axioms, and zero open-conjecture hypotheses:

- **Spectral preliminaries and join-union majorization (Section 2)**:
  - Unified nonnegative $\alpha$-matrix $\alpha \mathbf{D}(G) + \mathbf{A}(G)$ and $\alpha$-spectral radius $\lambda_\alpha(G)$, specializing to the adjacency matrix ($\alpha = 0$, $\rho(G)$) and signless Laplacian matrix ($\alpha = 1$, $q(G)$), connected irreducibility, existence and uniqueness of the positive unit Perron eigenvector, and automorphism invariance.
  - Spanning-subgraph and edge-addition monotonicity, equitable quotient characteristic-root containment and spectral-radius equality, strict spectral increase under edge rotation, and Perron-entry monotonicity across inner cliques of $K_s \vee (K_{n_1} \cup \dots \cup K_{n_t})$ and $s K_1 \vee (K_{n_1} \cup \dots \cup K_{n_t})$.
- **Edge-covering matchings and $1$-factors (Section 1 & Section 3)**:
  - Proof of the Little–Grant–Holton characterization from Tutte's $1$-factor theorem (`SimpleGraph.tutte`) on the auxiliary join $G \vee K_k$, together with violator extraction and odd-component coalescing partitions.
  - Three-block equitable quotient polynomial comparison proving unique maximization of $\rho(K_s \vee ((s + k - 1) K_1 \cup K_{n - 2s - k + 1}))$ and $q(K_s \vee ((s + k - 1) K_1 \cup K_{n - 2s - k + 1}))$ at $s = 2$.
  - Adjacency and signless Laplacian spectral sufficient conditions for matchings of size $(n - k)/2$ containing any given edge, their $k = 0$ $1$-factor specializations, extremal-graph sharpness on $K_2 \vee ((k + 1) K_1 \cup K_{n - k - 3})$, and concrete non-vacuity witnesses on $K_8$ and $K_{13}$.
- **Edge-covering $S(k)$-star factors (Section 1 & Section 4)**:
  - Complete proof of the Amahashi–Kano $S(k)$-factor theorem ($k \ge 2$) via Hall's Marriage Theorem on replicated star centers and the Chen–Egawa–Kano characterization of graphs admitting an $S(k)$-factor ($k \ge 2$) in which every given edge lies in a $K_{1,1}$ or $K_{1,2}$ component.
  - Three-block (and boundary $b = 0$ two-block) quotient characteristic-polynomial root bounds establishing unique maximization at $s = 1$ for $s K_1 \vee ((ks + 1) K_1 \cup K_{n - (k + 1)s - 1})$ and at $s = 2$ for $K_s \vee ((ks - 2k + 2) K_1 \cup K_{n - (k + 1)s + 2k - 2})$, together with strict spanning-subgraph comparison between $G_1$ and $G_2$.
  - Adjacency and signless Laplacian spectral sufficient conditions for edge-covering $S(k)$-factors with the Section 4 standing hypothesis $k \ge 2$ made explicit (see `## Formalization Notes`), extremal sharpness on $K_2 \vee (2 K_1 \cup K_{n - 4})$, $k = 1$ counterexamples on $K_2 \vee (K_1 \cup K_7)$ ($n = 10$) and $K_9$ ($n = 9$), and a joint non-vacuity witness on $K_{10}$ ($n = 10, k = 2$).

## Module Mapping

| Source Section (`main.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| §2 (`\label{inequit}`, lines 82–136) | $\alpha$-matrix Perron–Frobenius theory, automorphism invariance, subgraph/edge monotonicity, equitable quotient eigenvalues, edge-rotation spectral increase | [`Preliminaries.lean`](Papers/arxiv_2401_12984/Preliminaries.lean) |
| §2 (`\label{SP}`, lines 137–156) & §§3–4 majorization | Canonical carriers `cliqueUnion`, `joinCliqueUnion`, `joinIndepUnion`, `cliqueJoinIso`, `indepJoinIso`, Perron inner-clique ordering, iterative edge-rotation majorization | [`JoinSpectral.lean`](Papers/arxiv_2401_12984/JoinSpectral.lean) |
| §§3–4 partition embeddings & 3-block quotients | Spanning-subgraph embeddings from vertex partitions, three-block equitable quotient matrices, characteristic polynomials, cubic greatest-root comparison | [`ThreeBlockQuotients.lean`](Papers/arxiv_2401_12984/ThreeBlockQuotients.lean) |
| §1 & §3 (`\label{matching}`, lines 50–55, 158, 166–170) | Edge-covering matchings and $1$-factors, odd-component counts $o(G - S)$, Little–Grant–Holton characterization via `SimpleGraph.tutte`, coalesced violator partitions | [`MatchingCover.lean`](Papers/arxiv_2401_12984/MatchingCover.lean) |
| §1 & §3 (`\label{Cai1}`, lines 58–65, 173–435) | Unique maximization at $s = 2$ and adjacency/signless Laplacian spectral conditions for edge-covering matchings and $1$-factors, sharpness, $K_8$/$K_{13}$ witnesses | [`MatchingSpectral.lean`](Papers/arxiv_2401_12984/MatchingSpectral.lean) |
| §1 & §2 (lines 37–43, 68–70, 158) & §4 prerequisite | Star components $K_{1,m}$, $S(k)$-factors, $1$-factor equivalence at $k = 1$, isolated vertex count $i(G - S)$, Amahashi–Kano $S(k)$-factor theorem ($k \ge 2$) | [`StarFactorCover.lean`](Papers/arxiv_2401_12984/StarFactorCover.lean) |
| §4 (`\label{CEK}`, lines 446–454, 571–587, 731–747) | Chen–Egawa–Kano characterization of $S(k)$-factors covering every edge in $K_{1,1}$ or $K_{1,2}$ ($k \ge 2$) and violator partition extraction | [`StarFactorEdgeCover.lean`](Papers/arxiv_2401_12984/StarFactorEdgeCover.lean) |
| §4 (`\label{h3}`, lines 456–566, 606–725) | Boundary $b = 0$ quotient root extension, unique maximization at $s = 1$ and $s = 2$ for star-factor join families, strict $G_1 < G_2$ spectral comparison | [`StarFactorQuotients.lean`](Papers/arxiv_2401_12984/StarFactorQuotients.lean) |
| §1 & §4 (`\label{Cai3}`, lines 73–79, 569–601, 728–760) | Adjacency and signless Laplacian spectral conditions for edge-covering $S(k)$-factors ($k \ge 2$), extremal sharpness, $k = 1$ counterexamples, $K_{10}$ witness | [`StarFactorSpectral.lean`](Papers/arxiv_2401_12984/StarFactorSpectral.lean) |
| Umbrella re-export | Re-exports the complete formalization under `namespace Papers.arxiv_2401_12984` | [`Papers/arxiv_2401_12984.lean`](Papers/arxiv_2401_12984/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2401_12984'
lake exe axioms --module 'Papers.arxiv_2401_12984'
```
