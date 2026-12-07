# Noncommutative Distances on Graphs: An Explicit Approach via Birkhoff-James Orthogonality

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Pierre Clare, Chi-Kwong Li, Edward Poon, and Eric Swartz**,
*Noncommutative distances on graphs: An explicit approach via Birkhoff-James orthogonality*
(`arXiv:2409.04146v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero megatheorems.

## Source & Attribution

- **Title**: *Noncommutative distances on graphs: An explicit approach via Birkhoff-James orthogonality*
- **Author(s)**: Pierre Clare, Chi-Kwong Li, Edward Poon, Eric Swartz
- **Copyright**: Copyright © 2025 Pierre Clare, Chi-Kwong Li, Edward Poon, Eric Swartz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.04146 (`arXiv:2409.04146v1`); DOI: https://doi.org/10.1016/j.geomphys.2025.105483; *Journal of Geometry and Physics* **211** (2025), 105483
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2409.04146v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Overview

All definitions, lemmas, propositions, theorems, corollaries, and concrete examples in
`arXiv:2409.04146v1` are formalized under standard Lean axioms inside
`namespace Papers.arxiv_2409_04146` and exported by `Papers/arxiv_2409_04146.lean`, building on
shared matrix analysis foundations in `PaperLib.Analysis.Matrix.SkewNormalForm` and
`PaperLib.Analysis.Matrix.BirkhoffOrthogonality`:

- **`Papers/arxiv_2409_04146/GraphDistance.lean`** (Section 2): Graph-compatible Dirac operators
  (`IsDiracCompatible`), Connes' finite-graph noncommutative distance (`ncDistance`,
  `ncDistanceReal`, `ncDistanceHermitianReal`), the C\*-algebraic real and nonnegative diagonal
  reductions, domination by weighted geodesic distance (`ncDistance_le_geodesicDistance`),
  finiteness iff graph reachability (`ncDistance_lt_top_iff_reachable`), compactness attainment on
  connected graphs, real skew-symmetric canonical form and bilinear orthonormal Rayleigh
  characterization (`prop_skew_canonical`, `prop_skew_rayleigh`, Proposition 2.4), trace
  reformulation (`isGreatest_ncDistanceReal_trace`), inner-product Birkhoff-James equivalence
  (`eq_BJ_ortho`), and the Li–Schneider characterization and local equivalence of matrix
  Birkhoff-James orthogonality (`thm_birkhoff_james`, `eq_BJ_local`, Theorem 2.5).
- **`Papers/arxiv_2409_04146/PathMatrices.lean`** (Section 3.1): Path-graph Dirac operators
  (`pathDiracMatrix`, `eq_pathDiracMatrix_of_symm_tridiag`), weighted symmetric tridiagonal matrices
  $L(d, z)$ (`pathLMatrix`), reduced rectangular lower-bidiagonal matrices $T(d, z)$
  (`pathTMatrix`) and rank-one summands $R_j$ (`pathRMatrix`), parity-shuffle block similarity
  (`parityShuffleEquiv`, `pathLMatrix_reindex_parityShuffleEquiv`), equality of $\ell^2$ operator
  norms and spectral radius, and alternating-sign eigenvalue pairing
  (`gkSignMatrix_mul_pathLMatrix_mul`).
- **`Papers/arxiv_2409_04146/PathWeights.lean`** (Sections 3.1–3.2): Alternating edge-ratio weight
  vectors $\mu(d)$, $\nu(d)$ (`pathMu`, `pathNu`) and unit vectors $x(d)$, $y(d)$ (`pathUnitX`,
  `pathUnitY`), the fundamental pairing $\mu^t T(z) \nu = d_1 \sum z_i$
  (`pathMu_dotProduct_pathTMatrix_mulVec_pathNu`, Lemma 3.5), truncated and prefix slices
  (`truncPathMu`, `truncPathNu`, `prefixPathMu`, `prefixPathNu`), and the edge-splitting
  subadditivity inequality (`sum_norm_pathMu_mul_norm_pathNu_div_slice_le`, Lemma 3.11).
- **`Papers/arxiv_2409_04146/IrreducibleMax.lean`** (Section 3.1): Irreducibility of $L(d, z)$ for
  positive weights, Perron–Frobenius uniqueness of positive singular pairs, and the Birkhoff-James
  variational proof of Proposition 3.6 (`prop_irred`, `prop_irred_sqrt`).
- **`Papers/arxiv_2409_04146/PathEquiv.lean`** (Section 3.1): Unitary and diagonal sign-flip
  congruences, Lemma 3.3 (`lemma_equiv`), induced-subpath invariance (`ncDistanceReal_path_eq_subpath`),
  and the Schur-complement isolated-vertex perturbation lemmas
  (`exists_strictly_larger_sum_of_right_zero`, `exists_strictly_larger_sum_of_left_zero`).
- **`Papers/arxiv_2409_04146/ViableBlocks.lean` & `ViableSystem.lean`** (Sections 3.1–3.2):
  Maximal nonzero runs (`nonzeroBlocks`), block operator-norm decomposition, viable vectors
  (`IsViable`), explicit even/odd viable witnesses (`exists_isViable`), refinement monotonicity
  (`prop_refine`, Proposition 3.12), the quadratic system $T(z) T(z)^t \mu = \mu$ and
  $T(z)^t T(z) \nu = \nu$ (`prop_allviablez`, Proposition 3.15, plus Example 3.16 for $n = 10$),
  and the unique linear-system solution `canonicalPathZ`.
- **`Papers/arxiv_2409_04146/MainTheorems.lean`** (Sections 3.1–3.2): Theorem 3.10
  (`thm_maxatviabledecomp`), Proposition 3.19 (`prop_guaranteedbest`), Corollary 3.21
  (`cor_guaranteedbest`), and Corollary 3.23 (`cor_standardpath`, uniform path distances $k$ for
  $n = 2k$ and $\sqrt{k(k - 1)}$ for $n = 2k - 1$).
- **`Papers/arxiv_2409_04146/SmallPaths.lean`** (Section 4): Complete closed-form distance and
  maximizer classifications for $n = 2, 3$ (`cor_2path`, `cor_3path`, Corollary 4.1), $n = 4$
  (`cor_4path`, Corollary 4.2, plus $d = (3, 2, 1)$), $n = 5$ (`cor_5path`, Corollary 4.3), the
  $n = 6$ non-refinement witness (`remark_refine_nonrefinement_n6`), and all five $n = 6$
  zero-pattern realizations (`example_6path_a`–`example_6path_e`, Example 4.4).

## Formalization Notes

All statements and proofs in `arXiv:2409.04146v1` (`NC_distance_arxiv_v1.tex`) are formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two preliminary matrix
statements in Section 2 omit degenerate $1 \times 1$ / rank-$0$ boundary hypotheses in the
compiled source; both boundary cases have compiling counterexample theorems and sharp repairs in
`Papers.arxiv_2409_04146`, and neither arises in Sections 3–4 (where $n \ge 2$ and
$\|T(z)\| = 1 > 0$ hold throughout):

- **Theorem 2.5 (`\label{T:BJ}`, `NC_distance_arxiv_v1.tex:254-256`, `arXiv:2409.04146v1`)**:
  Stated for arbitrary $A, B \in M_{m,n}(\mathbb{F})$ ($\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$).
  When $m = n = 1$, $A = (0)$, and $B = (1)$, $A$ is Birkhoff–James orthogonal to $B$
  ($\|0\| = 0 \le |\gamma| = \|0 + \gamma \cdot 1\|$ for all $\gamma \in \mathbb{F}$), whereas
  every pair of unit vectors $x, y \in \mathbb{F}^1$ satisfies $|x_0| = |y_0| = 1$ and hence
  $x^* B y \ne 0$ (proved in `Papers.arxiv_2409_04146.erratum_T_BJ_fin_one`). Under the sharp
  hypothesis $A \ne 0$ (or $1 < m \lor 1 < n \lor B = 0$ for $m, n \ge 1$), the characterization
  and all downstream path-graph results hold (`Papers.arxiv_2409_04146.thm_birkhoff_james`,
  `Papers.arxiv_2409_04146.thm_birkhoff_james_of_dims`,
  `Papers.arxiv_2409_04146.thm_birkhoff_james_real`).
- **Proposition 2.4 (`\label{skew}`, `NC_distance_arxiv_v1.tex:180-189`, `arXiv:2409.04146v1`)**:
  Stated for any real skew-symmetric $T \in M_n(\mathbb{R})$ with orthogonal congruence to
  $0_{n - 2r} \oplus \bigoplus_{j=1}^r \begin{pmatrix} 0 & s_j \\ -s_j & 0 \end{pmatrix}$
  ($s_1 \ge \dots \ge s_r > 0$) and $s_1 = \|T\| = \max\{x^t T y : x, y \in \mathbb{R}^n,\,
  x^t x = y^t y = 1,\, x^t y = 0\}$. At $n = 1$, no orthonormal pair $(x, y)$ exists in
  $\mathbb{R}^1$ (`Papers.arxiv_2409_04146.erratum_skew_fin_one`,
  `Papers.arxiv_2409_04146.erratum_skew_rayleigh_fin_one`), and when $r = 0$ ($T = 0$), there
  are no positive $2 \times 2$ blocks $s_j$. The canonical form
  (`Papers.arxiv_2409_04146.prop_skew_canonical`, with `0 < r → s ⟨0, hr⟩ = ‖T‖`), orthonormal
  Rayleigh characterization (`Papers.arxiv_2409_04146.prop_skew_rayleigh`, for $n \ge 2$), and
  all downstream trace and path-graph results hold under these sharp hypotheses.
