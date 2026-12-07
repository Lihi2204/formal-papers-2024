# Edge-Graceful Usual Fan Graphs (`arXiv:2412.08338`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *Edge-graceful usual fan graphs* (`arXiv:2412.08338`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Edge-graceful usual fan graphs*
- **Author(s)**: Aaron D.C. Angel, John Rafael M. Antalan, John Loureynz F. Gamurot, Richard P. Tagle
- **Copyright**: Copyright © 2024 Aaron D.C. Angel, John Rafael M. Antalan, John Loureynz F. Gamurot, Richard P. Tagle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.08338 (`arXiv:2412.08338v2`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

A finite nonempty simple graph $G = (V, E)$ with $p = \lvert V \rvert$ vertices and $q = \lvert E \rvert$ edges is *edge-graceful* if there exists a bijection $f : E \to \{1, \dots, q\}$ such that the induced vertex labeling $f^+(u) \equiv \sum_{v \in N(u)} f(uv) \pmod p$ is a bijection $V \to \mathbb{Z}/p\mathbb{Z}$. For positive integers $m, n$, the fan graph $F_{m,n} = K_m + P_n$ is the graph join of an empty graph on $m$ vertices with the path graph on $n$ vertices; the case $m = 1$ gives the *usual fan graphs* $F_{1,n}$ on $p = n + 1$ vertices and $q = 2n - 1$ edges.

The main result (`isEdgeGraceful_usualFanGraph_iff`) proves that for every integer $n \ge 1$, the usual fan graph $F_{1,n}$ is edge-graceful if and only if $n \in \{2, 3, 11\}$.

## Module Structure

| Module | Source Correspondence | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2412_08338/Defs.lean` | Section 2: Definition 2.1, Figure 1, Definition 2.2, Theorems 2.5–2.6, Theorem 2.8 (Lo's Theorem) | `inducedVertexLabel`, `IsEdgeGracefulLabeling`, `IsEdgeGraceful`, `cycleGraphFiveLabeling`, `isEdgeGraceful_cycleGraph_five`, `fanGraph`, `usualFanGraph`, `card_verts_usualFanGraph`, `card_edges_usualFanGraph`, `int_modEq_symm`, `int_modEq_add`, `lo_theorem`, `lo_theorem_mul_two` |
| `Papers/arxiv_2412_08338/Diophantine.lean` | Section 2.3 & Section 3: Lemma 2.9, Remark 2.10, Table 1, Theorem 3.1 (necessity) | `quadratic_diophantine_identity`, `quadratic_diophantine_transform`, `quadratic_diophantine_inv`, `quadratic_diophantine_c_zero_factor`, `quadratic_diophantine_factor_pair`, `lo_condition_usualFanGraph`, `usualFanGraph_pell_reduction`, `fan_diophantine_solutions_iff`, `lo_necessary_usualFanGraph` |
| `Papers/arxiv_2412_08338/Main.lean` | Section 3 & Appendix A: Figures 3–5, Theorem 3.1 (sufficiency and complete classification) | `fanEdgeLabeling`, `fanInducedVertexFormula`, `usualFanGraphTwoLabeling`, `isEdgeGraceful_usualFanGraph_two`, `usualFanGraphThreeLabeling`, `isEdgeGraceful_usualFanGraph_three`, `usualFanGraphElevenLabeling`, `isEdgeGraceful_usualFanGraph_eleven`, `isEdgeGraceful_usualFanGraph_iff` |
| `Papers/arxiv_2412_08338.lean` | Umbrella export | Re-exports `Defs`, `Diophantine`, and `Main` |

## Formalization Notes

All theorems and definitions from the preprint are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). A few implicit conventions from the source text are made explicit in the Lean statements:

- **Nonempty vertex set in Lo's Theorem (Theorem 2.8)**: `lo_theorem` and `lo_theorem_mul_two` take `[Nonempty V]`, reflecting the paper's convention that $p = \lvert V \rvert \ge 1$ for $\mathbb{Z}/p\mathbb{Z}$.
- **Explicit recovery hypotheses in Lemma 2.9**: `quadratic_diophantine_inv` states explicitly the nonzero (`a ≠ 0`, `D ≠ 0`) and divisibility hypotheses needed to recover integer solutions $(x, y)$ from $(X, Y)$.
- **Positive index $n \ge 1$ in Theorem 3.1**: `isEdgeGraceful_usualFanGraph_iff` explicitly assumes `1 ≤ n`, matching the paper's positive-integer convention for $F_{1,n}$ (at $n = 0$, `usualFanGraph 0` is a single isolated vertex with no edges, which is vacuously edge-graceful).
