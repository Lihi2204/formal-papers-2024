# Total Positivity and Two Inequalities by Athanasiadis and Tzanaki (`arXiv:2404.03500v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lili Mu and Volkmar Welker, *Total positivity and two inequalities by
Athanasiadis and Tzanaki* (`arXiv:2404.03500v2`, submitted 2024-04-04).

## Formalization Notes

Formalization notes on compiled statements and proof steps in Lili Mu and Volkmar Welker, *Total
positivity and two inequalities by Athanasiadis and Tzanaki*, `arXiv:2404.03500v2`
(`main.tex`). All main theorems and corollaries of the paper
(Propositions 1–2, Theorems 1–4, Corollaries 1–3, Lemmas 1–3, Proposition 3, Claim 1, and
Lemma 5) hold as stated.

1. **Boundary hypotheses in the consecutive $2 \times 2$ minor criterion (Appendix, Lemma 4,
   `main.tex` lines 1069–1073)**:
   - *Source statement*: For $A = (a_{ij}) \in \mathbb{R}^{n \times m}$ with $a_{ij} > 0$ for
     $1 < i < n$ and $1 < j < m$, $A$ is $\mathrm{TP}_2$ if and only if all $2 \times 2$ minors of
     consecutive rows and columns are non-negative.
   - *Formalization note*: Two boundary conditions used implicitly in the condensation proof are
     made explicit:
     (a) Entrywise non-negativity $a_{ij} \ge 0$ for all $i, j$: without this condition on boundary
     rows and columns, a $3 \times 3$ matrix with $a_{2,2} = 1 > 0$ and strictly positive
     consecutive $2 \times 2$ minors can have negative $1 \times 1$ minors and negative
     non-consecutive $2 \times 2$ minors
     (`Papers.arxiv_2404_03500.exists_fin_three_pos_interior_counterexample_consecutive_not_tp2`;
     see also `exists_fin_two_counterexample_consecutive_not_tp2` for $n = m = 2$). For $n \ge 3$
     and $m \ge 3$ (and for all square sizes $n = m = d$), adding $a_{ij} \ge 0$ suffices
     (`isTotallyNonnegOfOrder_two_iff_consecutive_of_three_le`,
     `isTotallyNonnegOfOrder_two_square_iff_consecutive`).
     (b) Non-vanishing interior rows when $m = 2$ (and non-vanishing interior columns when $n = 2$):
     when $m = 2$ (the $(d + 1) \times 2$ shape used in Proposition 2, `main.tex` lines
     296–303 and 325–336), the condition $1 < j < 2$ is vacuous, and
     $A = \bigl[\begin{smallmatrix} 0 & 1 \\ 0 & 0 \\ 1 & 0 \end{smallmatrix}\bigr] \in
     \mathbb{R}^{3 \times 2}$ has non-negative entries and non-negative consecutive $2 \times 2$
     minors while $\det A^{1,3}_{1,2} = -1 < 0$
     (`exists_fin_three_two_col_counterexample_consecutive_not_tp2`). Requiring each interior row
     ($1 < i < n$) to contain a positive entry when $m = 2$ (and symmetrically for $n = 2$) gives
     the sharp equivalence (`isTotallyNonnegOfOrder_two_iff_consecutive`,
     `isTotallyNonnegOfOrder_two_two_col_iff_consecutive`) and holds in Proposition 2
     since $h_1^\Delta, \dots, h_{d-1}^\Delta > 0$.

2. **Face-count indexing in Example 1 (`main.tex` lines 399–401)**:
   - *Source text*: After defining $f_{ij} = \#\{\tau \in \Delta': |\tau| \subseteq |\sigma|,
     \dim(\tau) = i\}$ for $0 \le i \le j \le \dim(\Delta)$ (`main.tex` lines 250–252), lines
     399–401 display $f_{ij} = 0$ for $0 \le j < i < d$, $1$ for $j = i < d$, and
     $\binom{d+1}{i}$ for $0 \le j < d = i$ on the cone-over-boundary subdivision of a $d$-simplex.
   - *Formalization note*: Under the closed face-count definition of lines 250–252, subdividing a
     $d$-simplex into the cone over its boundary produces $d + 1$ facets, so $f_{dd} = d + 1 \neq 0$
     (`Papers.arxiv_2404_03500.f_coneBoundaryTriangulation_top_ne_zero`). The display in lines
     399–401 instead records the relative-interior face counts with $i$ and $j$ transposed
     (`interiorFaceCount_coneBoundaryTriangulation`). Both closed and carrier-interior counts are
     proved in `AthTzaPreservation.lean` and yield the displayed transformation matrix $H_{\mathcal{F}}$
     of lines 403–409 (`hMatrix_coneBoundaryTriangulation`) and the unboundedly negative $2 \times 2$
     minors of $H_{\mathcal{F}}^n$ (`not_isTotallyNonnegOfOrder_two_coneBoundaryTriangulation`).

3. **Index range in Equation (3) (`main.tex` lines 455–461)**:
   - *Source text*: Lines 455–457 extend $A(d, i, j)$ to all $d \ge 1$ and all integers $i, j \in
     \mathbb{Z}$ with $A(d, i, j) = 0$ for $i \le -1$ or $i \ge d$, and lines 458–461 state
     $A(d, i, j) = 0 \iff (i = 0 \text{ and } j \neq 0) \text{ or } (i = d - 1 \text{ and }
     j \neq d - 1)$.
   - *Formalization note*: For integer indices outside the matrix range $0 \le i, j \le d - 1$
     (such as $(i, j) = (-1, 0)$, $(d, 0)$, or $(1, -1)$ for $d \ge 3$), $A(d, i, j) = 0$ holds
     while the right-hand side is false
     (`Papers.arxiv_2404_03500.refinedEulerianInt_neg_one_left_counterexample`,
     `refinedEulerianInt_ge_left_counterexample`,
     `refinedEulerianInt_neg_one_right_counterexample`). Restricting to $0 \le i, j < d$ gives the
     intended equivalence (`refinedEulerianInt_eq_zero_iff`, `Nat.refinedEulerianNumber_eq_zero_iff`),
     and `refinedEulerianInt_eq_zero_iff_full` characterizes all $i, j \in \mathbb{Z}$.

4. **Piecewise path map $\Phi$ in the proof of Proposition 3 (`main.tex` lines 656–966)**:
   - *Source proof*: Lines 675–917 define a piecewise map
     $\Phi : P(d, i, j + 1) \times P(d, i + 1, j) \to P(d, i, j) \times P(d, i + 1, j + 1)$ via
     local tail swaps and label replacements, and lines 918–965 argue by case analysis that $\Phi$
     is injective.
   - *Formalization note*: The literal piecewise map (`Papers.arxiv_2404_03500.muWelkerLiteralPhi`)
     maps into $P(d, i, j) \times P(d, i + 1, j + 1)$ (`muWelkerLiteralPhi_mem`), but is not
     injective at $d = 5, i = 1, j = 1$ (`not_injective_muWelkerLiteralPhi_five`): one pair in
     $P(5, 1, 2) \times P(5, 2, 1)$ swaps after step $3$ in the $v_k < u_{k+1}$ branch with
     $(a_4, b_4) = (E, N)$, whereas a distinct pair with $(a_4, b_4) = (N, E)$ enters situation `(U)`
     at step $1$, advances to the endpoint $k' = 5$, and relabels step $5$ to produce the same
     output pair in $P(5, 1, 1) \times P(5, 2, 2)$ (a cross-case collision between a simple swap and
     an endpoint relabeling not covered in lines 920–964; see also minor indexing slips at line 808
     writing "Case (2)" for Case (3) and line 910 writing $k' > k$ rather than $k' > t$).
     Proposition 3 and Theorem 1 themselves hold unconditionally as stated and are proved in
     `BarycentricInjection.lean` via a helical $0\text{–}1$ interval matrix factorization
     (`exists_injective_labeledPathPair`, `nonempty_embedding_labeledPathPair`,
     `isTotallyNonnegOfOrder_two_refinedEulerianMatrix`).

5. **Summation bound in Claim 2 and intermediate sign in the proof of Theorem 4 (`main.tex` lines
   1016–1024 and 1042–1056)**:
   - *Source text*: In the proof of Theorem 4, Claim 2 (line 1043) states
     $\sum_{i=0}^{d-1} f_i(x) i! S(j, i) = x^j (1 - x)^{d - j}$, and the identity for $f_i(x)$ (line
     1019) writes $\sum_{j=i}^d P_j(x) (-1)^{d - j} \binom{d - i}{j - i}$ with evaluation range
     $0 \le a \le d - 1$ in line 1021.
   - *Formalization note*: Because $B_{d+1}$ has size $(d + 1) \times (d + 1)$ ($0 \le i, j \le d$),
     multiplying $(f_0(x), \dots, f_d(x))$ by $B_{d+1}$ sums over $0 \le i \le d$. At $j = d$
     (required for the final column of the matrix product identity in Theorem 4), $S(d, d) = 1$ and
     $f_d(x) d! = \prod_{k=0}^{d-1} ((k+1)x - k) \neq 0$, so for $d \ge 1$ truncating at $d - 1$
     omits the $i = d$ term (`Papers.arxiv_2404_03500.sum_range_d_claimFPoly_mul_stirlingSecond_ne`,
     `sum_range_d_claimFPoly_eval_one_ne`); summing over $0 \le i \le d$ proves the identity for all
     $0 \le j \le d$ (`sum_claimFPoly_mul_stirlingSecond`). Similarly, in the identity for $f_i(x)$,
     the entry $(A_{d+1})_{j, i}$ carries sign $(-1)^{i + j} = (-1)^{j - i}$ rather than
     $(-1)^{d - j}$ (differing by $(-1)^{d - i}$ when $d - i$ is odd,
     `sum_inverseColGenPoly_paper_sign_ne_of_odd`, before line 1025 re-indexes with $(-1)^j$), and
     polynomial interpolation in degree $\le d$ uses the $d + 1$ points $0 \le a \le d$ (`main.tex`
     line 1039). Claim 1 and Theorem 4 hold as stated
     (`sum_inverseColGenPoly_mul_brentiWelkerAMatrix`, `sum_inv_barycentricHMatrix_mul_X_pow`).

## Source & Attribution

- **Title**: *Total positivity and two inequalities by Athanasiadis and Tzanaki*
- **Author(s)**: Lili Mu, Volkmar Welker
- **Copyright**: Copyright © 2024 Lili Mu, Volkmar Welker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.03500 (`arXiv:2404.03500v2`; arXiv math.CO, 2024-04-04)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All proved propositions, lemmas, theorems, claims, corollaries, and examples in this formalization
are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no
additional external axioms or megatheorems:

- **Proved results**: Every proposition, theorem, lemma, corollary, claim, and concrete example of
  `arXiv:2404.03500v2` (including the literature theorems of Athanasiadis `[Atha22]`,
  Brenti–Welker `[BW08]`, Bóna–Ehrenborg `[BE00]`, Diaconis–Fulman `[DF09]`, and Mao–Wang `[MW22]`
  stated and used in Sections 2 and 3, as well as both Appendix lemmas) is proved under standard
  Lean axioms on geometric and combinatorial simplicial complex carriers from `Mathlib`, `TauCeti`,
  and `PaperLib`.
- **Open conjecture (Conjecture 1, `main.tex` lines 388–391)**: The authors' open conjecture that
  $H_{\mathcal{F}}$ is totally nonnegative of all orders (`TP`) for barycentric subdivision is
  formulated as the named `Prop` predicate `Nat.MuWelkerBarycentricTPConjecture` in
  `PaperLib.Combinatorics.Derangements.RefinedEulerian` (with verified unconditional cases
  $1 \le d \le 4$ in `Nat.isTotallyNonneg_refinedEulerianMatrix_of_le_four`) and shown equivalent to
  total nonnegativity of `hMatrix (barycentricFaceUniformTriangulation d)` for all $d \in \mathbb{N}$
  in `Papers.arxiv_2404_03500.muWelkerBarycentricTPConjecture_iff_hMatrix_barycentric`.
- **Open-ended question & experimental remarks (Question 1, `main.tex` lines 427–438)**:
  Question 1 asks which geometric conditions on a face-uniform triangulation $\mathcal{F}$ imply
  that $H_{\mathcal{F}}$ is $\mathrm{TP}_2$ or $\mathrm{TP}$, followed by experimental remarks in
  small dimensions on antiprism and interval subdivisions; as open-ended research questions rather
  than mathematical assertions, these are not represented as theorem statements.

See `## Formalization Notes` for statement and proof notes on `arXiv:2404.03500v2`.

## Module Map

All declarations under `Papers/arxiv_2404_03500/` reside inside `namespace Papers.arxiv_2404_03500`
and are re-exported by `Papers/arxiv_2404_03500.lean`:

- **`PaperLib/Combinatorics/Derangements/RefinedEulerian.lean`**: Refined Eulerian permutation
  fibers `Equiv.Perm.refinedEulerianSet`, numbers `Nat.refinedEulerianNumber`, and matrices
  `Nat.refinedEulerianMatrix`, marginal sums, centrosymmetry, two-sum recurrence, zero/positivity
  characterizations, total nonnegativity for $d \le 4$, and `Nat.MuWelkerBarycentricTPConjecture`.
- **`Papers/arxiv_2404_03500/TotalPositivity.lean`**: Total positivity characterizations (`TP` and
  `TP_r`), three-term condensation identities, repaired consecutive $2 \times 2$ minor criteria and
  counterexamples (Lemma 4, `main.tex` lines 1069–1095), and Cauchy–Binet multiplicative closure
  (Lemma 5, `main.tex` lines 1097–1108).
- **`Papers/arxiv_2404_03500/Subdivisions.lean`**: Reversed-degree $f$- and $h$-polynomials,
  Athanasiadis–Tzanaki conditions (1) and (2), Eulerian sphere equality, geometric face-uniform
  triangulations (`FaceUniformTriangulation`, `IsFaceUniformSubdivisionOf`), and
  $h^{\Delta_{\mathcal{F}}} = H_{\mathcal{F}} h^\Delta$ (first part of Proposition 1, `main.tex`
  lines 262–268).
- **`Papers/arxiv_2404_03500/SimplexCofaceEuler.lean`** &
  **`Papers/arxiv_2404_03500/HMatrixCentrosymmetry.lean`**: Topological Euler-characteristic coface
  alternating sums on triangulated simplices and centrosymmetry
  $(H_{\mathcal{F}})_{d-i, d-j} = (H_{\mathcal{F}})_{i, j}$ (`hMatrix_rev_eq`, second part of
  Proposition 1, `main.tex` lines 269–271).
- **`Papers/arxiv_2404_03500/AthTzaPreservation.lean`**: Proposition 2 (`main.tex` lines 276–341)
  preserving Athanasiadis–Tzanaki conditions (1) and (2) under $\mathrm{TP}_2$ face-uniform
  subdivisions, and Example 1 (`main.tex` lines 395–421) constructing the cone-over-boundary
  triangulation whose $H_{\mathcal{F}}$ has negative $2 \times 2$ minors and unboundedly negative
  minors in $H_{\mathcal{F}}^n$.
- **`Papers/arxiv_2404_03500/BarycentricHVector.lean`**: Integer-indexed refined Eulerian numbers
  (Equation (3), `main.tex` lines 449–462) and Lemma 1 (Brenti–Welker `[BW08]`, `main.tex` lines
  465–470) on `TauCeti`'s barycentric subdivision.
- **`Papers/arxiv_2404_03500/BonaEhrenborgPaths.lean`**: Bóna–Ehrenborg labeled northeast paths
  $P(d)$, Figure 1 (`243165`), Theorem 3 (`[BE00]`, bijection $\Psi : S_d \to P(d)$),
  Equations (4) and (5), and Corollary 3 (`main.tex` lines 473–553).
- **`Papers/arxiv_2404_03500/BarycentricPaths.lean`**: Swap conditions $(A_r), (B_r), (C_r)$,
  Lemma 2, and Lemma 3 (`main.tex` lines 555–654).
- **`Papers/arxiv_2404_03500/BarycentricInjection.lean`**: Helical $0\text{–}1$ interval matrix
  factorization proving Proposition 3 and Theorem 1, lattice path intersection geometry, Figure 2,
  the literal piecewise map $\Phi$, and its $d = 5$ non-injectivity witness (`main.tex` lines
  656–976).
- **`Papers/arxiv_2404_03500/InverseGenerating.lean`**: Brenti–Welker factorization
  $H_{\mathcal{F}} = A_{d+1} B_{d+1} A_{d+1}^{-1}$, Claim 1, Claim 2, and Theorem 4 (`main.tex`
  lines 981–1060).
- **`Papers/arxiv_2404_03500/BarycentricFaceUniform.lean`**: Geometric
  `barycentricFaceUniformTriangulation`, identification of its `hMatrix` with
  `Nat.refinedEulerianMatrix ℝ (d + 1)`, Theorem 1, Conjecture 1 equivalence, and Theorem 4 on
  `hMatrix (barycentricFaceUniformTriangulation d)`.
- **`Papers/arxiv_2404_03500/EdgewiseMatrixTP.lean`** &
  **`Papers/arxiv_2404_03500/EdgewiseFaceUniform.lean`**: Edgewise subdivision $h$-vector
  transformation on `TauCeti`'s `edgewiseSubdivision`, Boehm divided-difference knot insertion,
  Theorem 2 (Mao–Wang `[MW22]` and Diaconis–Fulman `[DF09]`, `main.tex` lines 369–376), and
  geometric `edgewiseFaceUniformTriangulation`.
- **`Papers/arxiv_2404_03500/SubdivisionCorollaries.lean`**: Corollary 1 (`main.tex` lines 359–363),
  Corollary 2 (`main.tex` lines 378–382), and explicit $2$-dimensional sphere and ball witnesses.
