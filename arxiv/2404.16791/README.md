# Extreme Points of General Transportation Polytopes (`arXiv:2404.16791v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Patrice Koehl, *"Extreme points of
general transportation polytopes"* (`arXiv:2404.16791v1`), proved unconditionally in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two statement discrepancies in intermediate auxiliary claims of Patrice Koehl,
*"Extreme points of general transportation polytopes"* (`arXiv:2404.16791v1`,
`polytopes.tex`). Neither affects the main result (`Theorem 2`),
nor does either affect `Theorem 1` (Birkhoff–von Neumann), `Lemma 2`, or
`Lemmas 3–8`, all of which hold unconditionally as stated.

---

### 1. Nonemptiness of $\mathcal{U}(R, C)$ and $\mathcal{U}^k(R, C)$ under `[0, 1]` Entry Bounds

- **Source location**: `arXiv:2404.16791v1`, Section 3, Lemma 1 (unlabelled
  `\begin{lemma}...\end{lemma}`, `polytopes.tex`, lines 321–336).
- **Source statement**:
  > *"The polytope $\mathcal{U}(R, C)$ is non-empty if and only if
  > $\sum_{i=1}^n R(i) = \sum_{j=1}^m C(j)$. In addition, $\mathcal{U}^k(R, C)$ is non empty if and
  > only if $k = \sum_{i=1}^n R(i)$, in which case $\mathcal{U}^k(R, C) = \mathcal{U}(R, C)$."*
- **Note**:
  In Definition 1 (`polytopes.tex`, lines 222–227), every matrix $A \in \mathcal{U}(R, C)$ is
  constrained entrywise by $0 \le A(i, j) \le 1$. In the converse direction of Lemma 1, the proof
  constructs the rank-one matrix $A(i, j) = \frac{1}{S} R(i) C(j)$ where
  $S = \sum_{i=1}^n R(i) = \sum_{j=1}^m C(j)$, which characterizes nonemptiness of the
  *uncapacitated* transportation polytope $\{A \ge 0 \mid RA = R,\, CA = C\}$ without the upper
  entry bound $A(i, j) \le 1$, but exceeds $1$ whenever $R(i) C(j) > S$. Even when $1 \le R(i) \le m$,
  $1 \le C(j) \le n$, and $\sum_{i=1}^n R(i) = \sum_{j=1}^m C(j) = k > 0$, the `[0, 1]`-capacitated
  polytopes $\mathcal{U}(R, C)$ and $\mathcal{U}^k(R, C)$ can be empty unless the Gale–Ryser
  bipartite cut inequalities hold. Moreover, in the second sentence, $\mathcal{U}^k(R, C)$ is
  nonempty if and only if *both* $\mathcal{U}(R, C)$ is nonempty and $k = \sum_{i=1}^n R(i)$.
- **Formalized counterexample**:
  `Papers.arxiv_2404_16791.counterexample_exactTransportationPolytope_sum_eq_empty`
  (`Papers/arxiv_2404_16791/BirkhoffAndExact.lean`): on `Fin 3 × Fin 3` with strictly positive
  integral marginals $R = (3, 3, 1)$, $C = (3, 3, 1)$, and $k = 7$, every coordinate satisfies
  $1 \le R(i) \le 3$ and $1 \le C(j) \le 3$, and $\sum_i R(i) = \sum_j C(j) = 7 = k$, yet both
  `exactTransportationPolytope R C` and `exactTransportationPolytopeFixedSum 7 R C` are empty.
- **Amended statements**:
  In `Papers/arxiv_2404_16791/BirkhoffAndExact.lean`:
  - `Papers.arxiv_2404_16791.sum_eq_of_exactTransportationPolytope_nonempty` and
    `Papers.arxiv_2404_16791.bounds_of_exactTransportationPolytope_nonempty`: forward necessary
    conditions $\sum_i R(i) = \sum_j C(j)$, $0 \le R(i) \le |S_2|$, and $0 \le C(j) \le |S_1|$.
  - `Papers.arxiv_2404_16791.exactTransportationPolytope_nonempty_of_mul_le_sum`: rank-one
    sufficient condition validating $A = \frac{1}{S} R C^T$ whenever $R, C \ge 0$,
    $\sum_i R(i) = \sum_j C(j)$, and $R(i) C(j) \le \sum_{i'} R(i')$ for all $(i, j)$.
  - `Papers.arxiv_2404_16791.exactTransportationPolytope_nonempty_iff_binary_nonempty` and
    `Papers.arxiv_2404_16791.exactTransportationPolytope_nonempty_iff_forall_cut`: exact Gale–Ryser
    cut characterization $\sum_{i=1}^n R(i) = \sum_{j=1}^m C(j)$ and
    $\sum_{i \in I} R(i) \le |I|\cdot|J| + \sum_{j \notin J} C(j)$ for all $I \subseteq \{1,\dots,n\}$
    and $J \subseteq \{1,\dots,m\}$.
  - `Papers.arxiv_2404_16791.exactTransportationPolytopeFixedSum_eq_of_eq_sum` and
    `Papers.arxiv_2404_16791.exactTransportationPolytopeFixedSum_nonempty_iff`:
    $\mathcal{U}^k(R, C) = \mathcal{U}(R, C)$ whenever $k = \sum_i R(i)$, and
    $\mathcal{U}^k(R, C)$ is nonempty if and only if $\mathcal{U}(R, C)$ is nonempty and
    $k = \sum_i R(i)$.

---

### 2. Mutability vs. Non-Integral Sum in Claim 3

- **Source location**: `arXiv:2404.16791v1`, Section 5, Claim 3 (`polytopes.tex`, lines 563–570).
- **Source statement**:
  > *"If the matrix $A$ contains one mutable column, then it contains at least 2 mutable columns."*
- **Note**:
  Section 5 (`polytopes.tex`, line 559) defines a column $j$ to be *mutable* if and only if
  $c(j) < CA(j) < C(j)$. The proof of Claim 3 assumes that every mutable column $l$ has a
  *fractional* (non-integral) column sum $CA(l)$ so that if all other columns were non-mutable (and
  hence had integer sums), $\sigma(A) = CA(l) + \sum_{j \ne l} CA(j)$ could not equal the integer
  $k$. However, whenever $C(l) - c(l) \ge 2$, a column can satisfy $c(l) < CA(l) < C(l)$ with an
  *integer* column sum $CA(l) \in \mathbb{Z}$, allowing $A \in \mathcal{U}^k \setminus \mathcal{P}^k$
  to possess a unique mutable column. In the surrounding proof of Lemma 8 (Case 2), the starting
  column $j_1$ contains a *single* fractional entry, so $CA(j_1)$ is indeed non-integral; under that
  non-integrality hypothesis, the proof of Claim 3 applies verbatim.
- **Formalized counterexamples**:
  In `Papers/arxiv_2404_16791/FixedSumPolytope.lean`:
  - `Papers.arxiv_2404_16791.counterexample_unique_isMutableCol_fixedSum`: on `Fin 3 × Fin 2` with
    strictly positive integral bounds $R_{\min} = R_{\max} = (1, 1, 1)$, $C_{\min} = (1, 1)$,
    $C_{\max} = (3, 1)$, and $k = 3$, the fractional matrix $A$ with rows
    $(\frac{1}{2}, \frac{1}{2})$, $(\frac{1}{2}, \frac{1}{2})$, and $(1, 0)$ lies in
    $\mathcal{U}^3(R_{\min}^{\max}, C_{\min}^{\max}) \setminus
    \mathcal{P}^3(R_{\min}^{\max}, C_{\min}^{\max})$ and has column $1$ ($CA(1) = 2 \in (1, 3)$) as
    its unique mutable column.
  - `Papers.arxiv_2404_16791.counterexample_unique_isMutableCol_case_two`: on `Fin 3 × Fin 2` with
    $R_{\min} = (0, 1, 0)$, $R_{\max} = (1, 1, 1)$, $C_{\min} = (0, 1)$, $C_{\max} = (2, 1)$, and
    $k = 2$, the matrix $A$ with rows $(\frac{1}{2}, 0)$, $(\frac{1}{2}, \frac{1}{2})$, and
    $(0, \frac{1}{2})$ lies in $\mathcal{U}^2 \setminus \mathcal{P}^2$, has a single fractional
    entry in row $1$ (placing it inside Case 2 of Lemma 8), and still has a unique mutable column.
- **Amended statements**:
  In `Papers/arxiv_2404_16791/FixedSumPolytope.lean`:
  - `Papers.arxiv_2404_16791.exists_other_isMutableCol_of_not_exists_int_cast` (and row counterpart
    `Papers.arxiv_2404_16791.exists_other_isMutableRow_of_not_exists_int_cast`): for any
    $A \in \mathcal{U}^k(R_{\min}^{\max}, C_{\min}^{\max})$, if column $l$ has non-integral sum
    $CA(l) \notin \mathbb{Z}$, then $l$ is mutable and there exists $j \ne l$ with
    $CA(j) \notin \mathbb{Z}$ that is also mutable.
  - `Papers.arxiv_2404_16791.exists_other_isMutableCol_of_existsUnique_isFractionalEntry` (and row
    counterpart `Papers.arxiv_2404_16791.exists_other_isMutableRow_of_existsUnique_isFractionalEntry`):
    in particular, if column $l$ contains a unique fractional entry, then $l$ is mutable and there
    exists another mutable column $j \ne l$ containing a fractional entry, completing the proof of
    Lemma 8 (`Papers.arxiv_2404_16791.mem_binaryTransportationMatricesFixedSum_of_mem_extremePoints`)
    and Theorem 2b (`Papers.arxiv_2404_16791.transportationPolytopeFixedSum_eq_convexHull`) in full
    generality.

## Source & Attribution

- **Title**: *Extreme points of general transportation polytopes*
- **Author**: Patrice Koehl (Department of Computer Science, University of California, Davis)
- **Copyright**: Copyright © 2024 Patrice Koehl, retained under the Creative Commons Attribution 4.0
  International license.
- **Source**: [https://arxiv.org/abs/2404.16791v1](https://arxiv.org/abs/2404.16791v1)
  (formalized version: `arXiv:2404.16791v1`, submitted 2024-04-25; staged LaTeX source
  `polytopes.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original work is licensed "as-is" and without warranties of any
  kind, as set forth in Section 5 of the CC BY 4.0 legal code
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2404.16791/` and
  `Papers/arxiv-2404.16791.lean`, together with `README.md`, are an AI-generated
  formalization adapted from the preprint `arXiv:2404.16791v1`, translating its definitions,
  statements, and proofs into Lean 4 and documenting two statement refinements for intermediate
  claims in `## Formalization Notes`. No endorsement by or affiliation with the original author is
  implied.

## Mathematical Scope & Module Structure

Every compiled definition, theorem, lemma, claim, and specialization remark in `polytopes.tex`
(`arXiv:2404.16791v1`, Sections 1–5) is formalized in `namespace Papers.arxiv_2404_16791` over
arbitrary finite index types `μ` and `ν`, exported through the umbrella module
[`Papers/arxiv_2404_16791.lean`](Papers/arxiv_2404_16791/):

| Module | Source section (`polytopes.tex`) | Main Lean declarations (in `Papers.arxiv_2404_16791`) |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2404_16791/Defs.lean) | Section 1 (Equations (1)–(4), Definition 1), Section 4 (Lemmas 3–4), Section 5 (Lemmas 6–7) | `transportCost`, `IsMongeKantorovichPlan`, `IsBalancedAssignmentMatrix`, `rowSumVec`, `colSumVec`, `entrySum`, `transportationPolytope`, `transportationPolytopeFixedSum`, `binaryTransportationMatrices`, `binaryTransportationMatricesFixedSum`, `exactTransportationPolytope`, `exactTransportationPolytopeFixedSum`, `IsFractionalEntry`, `IsMutableRow`, `IsMutableCol`, `convex_transportationPolytope`, `mem_extremePoints_transportationPolytope_of_mem_binary`, `convex_transportationPolytopeFixedSum`, `mem_extremePoints_transportationPolytopeFixedSum_of_mem_binary` |
| [`BipartitePerturbation.lean`](Papers/arxiv_2404_16791/BipartitePerturbation.lean) | Sections 2, 4, 5 (alternating fractional cycles and open paths, integrality slack) | `bipartiteLineSum`, `walkPerturbation`, `bipartiteLineSum_walkPerturbation`, `sum_walkPerturbation`, `not_exists_int_cast_row_sum_of_unique_fractional`, `not_exists_int_cast_col_sum_of_unique_fractional`, `exists_other_col_not_int_cast_of_entry_sum_int`, `exists_cycle_perturbation_of_not_isAcyclic`, `exists_leaf_path_of_isAcyclic_adj` |
| [`BirkhoffAndExact.lean`](Papers/arxiv_2404_16791/BirkhoffAndExact.lean) | Section 1 (Theorem 1), Section 2 (Claim 1), Section 3 (unlabelled Lemma 1, Lemma 2, Claim 2) | `exists_other_isFractionalEntry_row_of_mem_doublyStochastic`, `not_mem_extremePoints_doublyStochastic_of_isFractionalEntry`, `mem_doublyStochastic_iff_exists_convex_comb_permMatrix`, `exists_other_isFractionalEntry_row_of_mem_exactTransportationPolytope`, `extremePoints_exactTransportationPolytope`, `exactTransportationPolytope_eq_convexHull`, `exactTransportationPolytopeFixedSum_eq_convexHull`, `counterexample_exactTransportationPolytope_sum_eq_empty`, `exactTransportationPolytope_nonempty_of_mul_le_sum`, `exactTransportationPolytope_nonempty_iff_forall_cut`, `exactTransportationPolytopeFixedSum_nonempty_iff` |
| [`GeneralPolytope.lean`](Papers/arxiv_2404_16791/GeneralPolytope.lean) | Section 1 (Remark ii), Section 4 (Lemma 5, Theorem 2a) | `IsMutableVertex`, `exists_openSegment_mem_transportationPolytope_of_perturbation`, `mem_binaryTransportationMatrices_of_mem_extremePoints`, `extremePoints_transportationPolytope`, `transportationPolytope_eq_convexHull`, `transportationPolytope_zero_one_eq_doublySubstochastic`, `binaryTransportationMatrices_zero_one_eq_range_pequiv`, `doublySubstochastic_eq_convexHull_pequiv`, `extremePoints_doublySubstochastic` |
| [`FixedSumPolytope.lean`](Papers/arxiv_2404_16791/FixedSumPolytope.lean) | Section 1 (Remarks i & iii, Theorem 2), Section 5 (Claim 3, Lemma 8) | `counterexample_unique_isMutableCol_fixedSum`, `counterexample_unique_isMutableCol_case_two`, `exists_other_isMutableCol_of_not_exists_int_cast`, `exists_other_isMutableCol_of_existsUnique_isFractionalEntry`, `mem_binaryTransportationMatricesFixedSum_of_mem_extremePoints`, `extremePoints_transportationPolytopeFixedSum`, `transportationPolytopeFixedSum_eq_convexHull`, `transportationPolytopes_eq_convexHull_binary`, `transportationPolytopeFixedSum_one_eq_doublyStochastic`, `rank_pequiv_toMatrix`, `doublySubstochastic_entrySum_eq_convexHull_pequiv_rank`, `exists_unbalanced_rectangular_transportation_witness` |

## Formalization Context

- **Axioms**: Every declaration in `Papers.arxiv_2404_16791` is proved in Lean with standard
  axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `megatheorem`s, zero open
  conjecture hypotheses, zero custom axioms, and zero `sorry`s.
- **Source discrepancies**: Two intermediate statement discrepancies (Section 3 unlabelled Lemma 1
  on `[0, 1]`-capacitated nonemptiness, and Section 5 Claim 3 on mutable vs. non-integral-sum
  columns) are documented with compiling counterexamples and sharp amended theorems in
  `## Formalization Notes`; all main theorems and extreme-point characterizations hold as stated.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib
lake exe axioms --module 'Papers.arxiv_2404_16791'
```
