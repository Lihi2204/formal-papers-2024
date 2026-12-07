# Cover numbers by certain graph families (`arXiv:2412.08980v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Márton Marits, *Cover numbers by certain graph families*
(`arXiv:2412.08980v2`, `2024-12-12`), proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with sharp edge-case repairs and explicit counterexamples
documented below under [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Cover numbers by certain graph families*
- **Author(s)**: Márton Marits (Yokohama National University)
- **Copyright**: Copyright © 2024 Márton Marits (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2412.08980> (`arXiv:2412.08980v2`, publication date `2024-12-12`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is,
  without warranties or representations of any kind (see Section 5 of CC BY 4.0,
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2412_08980/`, `README.md`,
  `formalization.yaml`, and `Papers/arxiv_2412_08980.lean`, together with the supporting reusable
  graph-theory modules listed below) is an AI-generated Lean 4 formalization adapted from the source
  preprint, translating the edge-covering number formalism, the $\chi$-bounded covering formula, the
  five-class inequality chain, the pairwise separation constructions, and the hypercube unipolar
  lower bound into Lean 4, with sharp edge-case repairs recorded under
  [Formalization Notes](#formalization-notes). No endorsement by or affiliation with the original
  author or copyright holders is implied.

## Formalization Scope and Module Structure

- Umbrella module: [`Papers/arxiv_2412_08980.lean`](Papers/arxiv_2412_08980/)
  (`'Papers.arxiv_2412_08980'`, all paper declarations in `namespace Papers.arxiv_2412_08980`).
- Every compiled mathematical claim in `main.tex` (`arXiv:2412.08980v2`)
  is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)—including
  elementary proofs of Berge perfection for unipolar, co-unipolar, generalized split, and
  comparability graphs and an elementary $3$-uniform Ramsey proof of the unbounded
  comparability-covering family of Gyárfás, Marits, and Tóth (`thm:far2`), avoiding any external
  axiomatic pillars.
- Four formal discrepancies against the compiled source (`thm:triv` on edgeless graphs, the proof
  construction at line 204 of `thm:far`, and omitted ceilings in `thm:far3` and `thm:far4`) are
  repaired sharply and accompanied by compiling counterexamples under
  [Formalization Notes](#formalization-notes).

| Module | Coverage (`main.tex`) | Key Lean declarations (`Papers.arxiv_2412_08980.*`) |
| :--- | :--- | :--- |
| [`ChiBoundedCover.lean`](Papers/arxiv_2412_08980/ChiBoundedCover.lean) | Section 1 (`thm:triv`, `thm:harary`, `l. 101`, `thm:chibound`, `thm:chiomega`, Corollary `ll. 127–131`, `thm:chain`) & Proof of `thm:chibound` (`ll. 180–199`) | `coverNumber_domination_iff`, `erratum_thm_triv_counterexample`, `harary_edgeCoveringNumber_le_chromatic`, `harary_edgeCoveringNumber_le_chromatic_eq_clog`, `IsChiBindingFn`, `IsChiBoundedClass`, `edgeCoveringNumber_chiBounded`, `edgeCoveringNumber_chiBounded_eq_clog`, `edgeCoveringNumber_chromaticNumber_eq_cliqueNum`, `isChiBoundedClass_iff_forall_ceil_le_edgeCoveringNumber`, `edgeCoveringNumber_chain`, `edgeCoveringNumber_class_chain` |
| [`ChiOmegaSeparations.lean`](Papers/arxiv_2412_08980/ChiOmegaSeparations.lean) | Section 1/2 separation of `c_{χ = ω}` and `c_{PERF}` (`thm:far`; `ll. 152–154`, `ll. 201–205`) | `exists_edgeCoveringNumber_chiEqOmega_eq_and_le_perfect`, `erratum_thm_far_proof_counterexample` |
| [`Separations.lean`](Papers/arxiv_2412_08980/Separations.lean) | Section 1/2 hierarchy separations (`thm:far2`, `thm:far3`, `thm:far4`; `ll. 156–166`, `ll. 207–229`) | `exists_isPerfect_edgeCoveringNumber_isComparability_eq`, `exists_isPerfect_half_le_edgeCoveringNumber_isGeneralizedSplit`, `disjCliques_isGeneralizedSplit_and_edgeCoveringNumber_isCoUnipolar`, `exists_isGeneralizedSplit_edgeCoveringNumber_isCoUnipolar`, `disjCliques_edgeCoveringNumber_isGeneralizedSplit_eq_one`, `erratum_thm_far3_unrounded_counterexample`, `top_isCoUnipolar_and_edgeCoveringNumber_isBipartite`, `exists_isCoUnipolar_edgeCoveringNumber_isBipartite`, `erratum_thm_far4_unrounded_counterexample` |
| [`Hypercube.lean`](Papers/arxiv_2412_08980/Hypercube.lean) | Section 1/2 hypercube unipolar bound (`thm:uniplarge`; `ll. 172–174`, `ll. 231–243`) | `hypercubeCoordSubgraph`, `isClusterGraph_hypercubeCoordSubgraph`, `iSup_hypercubeCoordSubgraph_eq`, `card_edgeFinset_le_of_isUnipolar_le_hypercube`, `two_mul_sq_lt_two_pow`, `edgeCoveringNumber_isUnipolar_hypercubeGraph`, `exists_isBipartite_edgeCoveringNumber_isUnipolar_eq` |

Supporting reusable graph-theory infrastructure developed alongside this formalization:
- [`PaperLib/Combinatorics/SimpleGraph/EdgeCover.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/EdgeCover.lean): general `SimpleGraph.IsEdgeCovering`, `SimpleGraph.edgeCoveringNumber`, and Harary–Hsu–Miller bounded-chromatic covering formulas.
- [`PaperLib/Combinatorics/StructuralDecomposition/Unipolar.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/StructuralDecomposition/Unipolar.lean): cluster, unipolar, co-unipolar, and generalized split graphs, elementary perfection via Hall's theorem and multipartite coloring, and the co-unipolar edge-connectivity dichotomy.
- [`PaperLib/Combinatorics/StructuralDecomposition/Comparability.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/StructuralDecomposition/Comparability.lean): comparability graphs, Mirsky-based perfection, two-comparability covers of generalized split graphs, and $3$-uniform Ramsey lower bounds on closed-interval graphs.

## Formalization Notes

The following four formal statement and proof discrepancies were identified when formalizing Márton
Marits, *Cover numbers by certain graph families* (`arXiv:2412.08980v2`, `2024-12-12`,
`main.tex`). Each is accompanied by a compiling counterexample under
standard Lean axioms and a proved sharp repair.

1. **Edgeless graphs in Theorem `thm:triv` (`main.tex:80–88`, `arXiv:2412.08980v2`)**:
   - *Source statement*: Theorem `thm:triv` states that $\mathcal{P} \subseteq \mathcal{Q}$ if and
     only if $c_{\mathcal{P}}(G) \ge c_{\mathcal{Q}}(G)$ for all graphs $G$, arguing that
     $P \in \mathcal{P}$ satisfies $c_{\mathcal{P}}(P) = 1$, whence $c_{\mathcal{Q}}(P) = 1$ and
     $P \in \mathcal{Q}$.
   - *Formal discrepancy*: An edgeless graph $E$ has empty edge set, so the empty edge union gives
     $c_{\mathcal{P}}(E) = c_{\mathcal{Q}}(E) = 0$ even when $E \in \mathcal{P} \setminus \mathcal{Q}$
     (matching the convention $\lceil \log_2 \chi(E) \rceil = 0$ used in `thm:harary`,
     `thm:chibound`, and `thm:chain`).
   - *Counterexample & sharp repair*:
     `Papers.arxiv_2412_08980.erratum_thm_triv_counterexample` ([`ChiBoundedCover.lean`](Papers/arxiv_2412_08980/ChiBoundedCover.lean))
     constructs isomorphism-invariant classes $\mathcal{P}, \mathcal{Q}$ with
     $c_{\mathcal{Q}}(G) \le c_{\mathcal{P}}(G)$ for all $G$ while $\perp \in \mathcal{P} \setminus \mathcal{Q}$.
     The sharp equivalence `Papers.arxiv_2412_08980.coverNumber_domination_iff` proves that
     $c_{\mathcal{Q}}(G) \le c_{\mathcal{P}}(G)$ for all $G$ holds if and only if every
     nonempty-edge graph $H \neq \perp$ in $\mathcal{P}$ belongs to $\mathcal{Q}$. (The unnumbered
     Corollary at `main.tex:127–131` holds verbatim and is proved in
     `Papers.arxiv_2412_08980.isChiBoundedClass_iff_forall_ceil_le_edgeCoveringNumber`.)

2. **Disjoint-union construction in the proof of Theorem `thm:far` (`main.tex:204`, `arXiv:2412.08980v2`)**:
   - *Source proof*: While the statement of Theorem `thm:far` (`main.tex:152–154`) holds for all
     $0 < k \le \ell$, line 204 of its proof sets $G = Z_{2^\ell} \sqcup K_{2^\ell}$ and writes:
     "If $k = 2$, then we are done. Otherwise take a graph $R_k$ which has
     $c_{\{\chi = \omega\}}(R_k) = k$ ... Then the disjoint union
     $Z_{2^\ell} \sqcup K_{2^\ell} \sqcup R_k$ has exactly the desired cover numbers."
   - *Formal discrepancy*: Because $Z_{2^\ell} \sqcup K_{2^\ell}$ already satisfies
     $\chi = \omega = 2^\ell$, it has $c_{\{\chi = \omega\}}(Z_{2^\ell} \sqcup K_{2^\ell}) = 1 \neq 2$,
     and taking any $R_k$ with $\chi(R_k) \le 2^\ell$ (e.g. triangle-free $R_2$ with $\chi = 4$ or
     $R_3 = Z_8$ with $\chi = 8$ when $\ell = 3$) still gives
     $c_{\{\chi = \omega\}}(Z_8 \sqcup K_8 \sqcup R_k) = 1$.
   - *Counterexample & sharp repair*:
     `Papers.arxiv_2412_08980.erratum_thm_far_proof_counterexample`
     ([`ChiOmegaSeparations.lean`](Papers/arxiv_2412_08980/ChiOmegaSeparations.lean)) builds finite Mycielskians $Z$
     ($\omega = 2, \chi = 8$) and $R$ ($\omega = 2, \chi = 4$) with $c_{\{\chi=\omega\}}(R) = 2$
     and $c_{\{\chi=\omega\}}(Z) = 3$, yet $Z \sqcup K_8$, $(Z \sqcup K_8) \sqcup R$, and
     $(Z \sqcup K_8) \sqcup Z$ all have $c_{\{\chi=\omega\}} = 1$. The theorem statement itself is
     proved cleanly in `Papers.arxiv_2412_08980.exists_edgeCoveringNumber_chiEqOmega_eq_and_le_perfect`
     using $K_{2^\ell} \sqcup Z_{(2^\ell)^k}$ ($\omega = 2^\ell$, $\chi = (2^\ell)^k$).

3. **Omitted ceiling in Theorem `thm:far3` (`main.tex:160–162`, `arXiv:2412.08980v2`)**:
   - *Source statement*: Theorem `thm:far3` asserts that for $0 < k \le \ell$, there exists a GSP
     graph $A_{k,\ell}$ with $c_{\mathbf{coUNIP}}(A_{k,\ell}) = \min\{k, \log \ell\}$.
   - *Formal discrepancy*: For non-power-of-two $\ell$ (such as $k = \ell = 3$), $\log_2 3 \in (1, 2)$
     is non-integral, so no natural number equals $\min\{3, \log_2 3\}$; for $3 K_3$ the exact value
     is $2 = \min\{3, \lceil \log_2 3 \rceil\}$.
   - *Counterexample & sharp repair*:
     `Papers.arxiv_2412_08980.erratum_thm_far3_unrounded_counterexample`
     ([`Separations.lean`](Papers/arxiv_2412_08980/Separations.lean)) witnesses $c_{\mathbf{coUNIP}}(3 K_3) = 2$ and
     $\forall m \in \mathbb{N},\; m \neq \min\{3, \log_2 3\}$. The sharp ceiling formula
     $c_{\mathbf{coUNIP}}(k K_\ell) = \min\{k, \lceil \log_2 \ell \rceil\}$ is proved in
     `Papers.arxiv_2412_08980.disjCliques_isGeneralizedSplit_and_edgeCoveringNumber_isCoUnipolar`
     and `Papers.arxiv_2412_08980.exists_isGeneralizedSplit_edgeCoveringNumber_isCoUnipolar`.

4. **Omitted ceiling in Theorem `thm:far4` (`main.tex:164–166`, `arXiv:2412.08980v2`)**:
   - *Source statement*: Theorem `thm:far4` asserts that for $k \ge 1$, there exists a co-unipolar
     graph $B_k$ with $c_{\mathbf{BIP}}(B_k) = \log k$ (omitting the ceiling written in its proof
     at `main.tex:228`).
   - *Formal discrepancy*: At $k = 3$, $\log_2 3 \in (1, 2)$ is non-integral, whereas
     $c_{\mathbf{BIP}}(K_3) = 2 = \lceil \log_2 3 \rceil$.
   - *Counterexample & sharp repair*:
     `Papers.arxiv_2412_08980.erratum_thm_far4_unrounded_counterexample`
     ([`Separations.lean`](Papers/arxiv_2412_08980/Separations.lean)) witnesses $c_{\mathbf{BIP}}(K_3) = 2$ and
     $\forall m \in \mathbb{N},\; m \neq \log_2 3$. The sharp ceiling formula
     $c_{\mathbf{BIP}}(K_k) = \lceil \log_2 k \rceil$ is proved in
     `Papers.arxiv_2412_08980.top_isCoUnipolar_and_edgeCoveringNumber_isBipartite` and
     `Papers.arxiv_2412_08980.exists_isCoUnipolar_edgeCoveringNumber_isBipartite`.

## Verification Commands

```bash
lake build \
  PaperLib.Combinatorics.SimpleGraph.EdgeCover \
  PaperLib.Combinatorics.StructuralDecomposition.Unipolar \
  PaperLib.Combinatorics.StructuralDecomposition.Comparability
lake exe runLinter --no-build \
  PaperLib.Combinatorics.SimpleGraph.EdgeCover \
  PaperLib.Combinatorics.StructuralDecomposition.Unipolar \
  PaperLib.Combinatorics.StructuralDecomposition.Comparability
lake env .lake/build/bin/module-system 'Papers.arxiv_2412_08980' \
  PaperLib.Combinatorics.SimpleGraph.EdgeCover \
  PaperLib.Combinatorics.StructuralDecomposition.Unipolar \
  PaperLib.Combinatorics.StructuralDecomposition.Comparability
```
