# Beyond Trees: The Metric Geometry of Subsets of Weighted Hamming Cubes

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ian Doust and Anthony Weston, *Beyond trees: the metric geometry of subsets of weighted Hamming cubes*, `arXiv:2404.06684v2` (*Aequationes Math.*, 100 (2026), Paper 11, DOI `10.1007/s00010-025-01254-6`).

## Formalization Notes

The notes below record verified mathematical discrepancies found in the compiled text of Ian Doust and Anthony Weston, *Beyond trees: the metric geometry of subsets of weighted Hamming cubes*, `arXiv:2404.06684v2` (`main.tex`), together with compiling Lean 4 counterexamples on canonical carriers satisfying all standing assumptions of the paper and the sharp amended statements/proofs proved under standard Lean axioms.

---

### 1. Inverse Distance Matrix Entry Sum in Subsection 7.2 ((1) Affine independence and (3) strict $1$-negative type)

- **Source location**: `arXiv:2404.06684v2`, `main.tex`, Subsection 7.2 ("(1) Affine independence and (3) strict $1$-negative type"), line 1239.
- **Compiled claim**: For the four-point subset $X = \{(0,0), (1,0), (1,2), (2,2)\} \subseteq (\mathbb{R}^2, \|\cdot\|_1)$ with distance matrix
  $$D_X = \begin{pmatrix} 0 & 1 & 3 & 4 \\ 1 & 0 & 2 & 3 \\ 3 & 2 & 0 & 1 \\ 4 & 3 & 1 & 0 \end{pmatrix},$$
  the source writes $\langle D_X^{-1} \mathbf{1}, \mathbf{1} \rangle = \frac{506}{4727} > 0$.
- **Note**: Direct calculation gives $\det(D_X) = -32$ and $D_X^{-1} \mathbf{1} = (\tfrac{1}{4}, 0, 0, \tfrac{1}{4})^T$, so $\langle D_X^{-1} \mathbf{1}, \mathbf{1} \rangle = \frac{1}{2} \neq \frac{506}{4727}$. (Indeed, $\frac{1}{2} > 0$ still holds, so the structural conclusion—that $X$ has strict $1$-negative type and invertible $D_X$ while failing affine independence—remains completely true.)
- **Lean counterexample & verification**: `Papers.arxiv_2404_06684.fourPointL1_counterexample` in `Papers/arxiv_2404_06684/ExamplesAndRemarks.lean` computes $D_X$, proves $\neg\,\mathrm{AffineIndependent}\; \mathbb{R}\; X$, $\det(D_X) = -32$, $D_X^{-1} \mathbf{1} = (\tfrac{1}{4}, 0, 0, \tfrac{1}{4})^T$, $\langle D_X^{-1}\mathbf{1}, \mathbf{1}\rangle = 1/2$, $\langle D_X^{-1}\mathbf{1}, \mathbf{1}\rangle \neq 506/4727$, and `Metric.IsStrictPNegativeType 1 X`.

---

### 2. Singular-Matrix Proof Step for the Cofactor Sum Formula (Section 5, Corollary 5.6)

- **Source location**: `arXiv:2404.06684v2`, `main.tex`, Section 5, Corollary 5.6 proof, lines 836–842.
- **Compiled claim**: To prove $\operatorname{cof}(D_X) = 0$ when $D_X$ is singular, the source proof writes:
  > "The standard cofactor expansion formula then gives that for each $i$, $0 = \det(D_X) = \sum_{j=0}^n (-1)^{i+j} \det((D_X)_{i|j})$, and so summing over $i$ shows that $\operatorname{cof}(X) = 0$ which gives the required result."
- **Note**: The Laplace cofactor expansion along row $i$ includes the matrix entries $(D_X)_{i,j}$ as weights: $\det(D_X) = \sum_{j=0}^n (D_X)_{i,j} (-1)^{i+j} \det((D_X)_{i|j})$. Without those entries, $\sum_{j=0}^n (-1)^{i+j} \det(A_{i|j})$ and $\operatorname{cof}(A)$ need not vanish for an arbitrary singular matrix $A$: for $A = \mathrm{diag}(1, 0)$, $\det(A) = 0$ while the row-$1$ minor sum is $1 \neq 0$ and $\operatorname{cof}(A) = 1 \neq 0$.
- **Lean counterexample & repaired proof**:
  - Counterexample: `Papers.arxiv_2404_06684.singularDiag2_cofactor_counterexample` in `Papers/arxiv_2404_06684/ExamplesAndRemarks.lean` proves $A.\det = 0$, $\sum_{j=0}^1 (-1)^{1+j} \det(A_{1|j}) = 1 \neq 0$, and `cofSum A = 1 ≠ 0` for `A = Matrix.diagonal ![1, 0]`.
  - Valid proof of the corollary statement: `Papers.arxiv_2404_06684.cofSum_distMatrix_eq_zero_of_det_eq_zero` and `Papers.arxiv_2404_06684.cofSum_distMatrix_weightedHammingCube` in `Papers/arxiv_2404_06684/MConstant.lean` show that because $(X, \|\cdot\|_1)$ has $1$-negative type, the Doust–Wolf kernel containment (`Metric.ker_pDistLin_one_le_zeroSumSubmodule`) applies to every column of the adjugate $(D_X)^{\mathrm{adj}}$ when $\det(D_X) = 0$ (since $D_X \cdot (D_X)^{\mathrm{adj}} = \det(D_X) I = 0$), forcing every column sum of $(D_X)^{\mathrm{adj}}$—and hence $\operatorname{cof}(D_X)$—to vanish.

---

### 3. Dimension Threshold $2 \le n$ for Non-Ultrametric Subsets and the Polygonal Filtration (Section 7)

- **Source location**: `arXiv:2404.06684v2`, `main.tex`, Section 7, lines 1274–1294.
- **Compiled claim**: Under the paper's standing assumption that $\mathfrak{W} = [w_1, \dots, w_n]$ is a positive weight list ($n \ge 1$) and finite metric spaces are nontrivial ($\lvert H_{\mathfrak{W}} \rvert \ge 2$), the discussion states unconditionally for $H_{\mathfrak{W}}$ that:
  1. there exists a smallest $p \in (1, \infty)$ such that every non-ultrametric subspace of $H_{\mathfrak{W}}$ admits a nontrivial $p$-polygonal equality, and this $p$ equals $\wp(X)$ for some $X \subseteq H_{\mathfrak{W}}$; and
  2. there exist $l \ge 1$ real numbers $1 = p_0 < p_1 < \dots < p_l$ such that $\mathcal{X}_{p_0}, \dots, \mathcal{X}_{p_l}$ are pairwise distinct and strictly nested.
- **Note**: When $n = 1$ (e.g., $\mathfrak{W} = [1]$), $H_{[1]} = \{0, 1\} \subseteq (\mathbb{R}^1, \|\cdot\|_1)$ satisfies all standing assumptions (`IsPosWeight w` and `Nontrivial (weightedHammingCube w)`), yet every subset $X \subseteq H_{[1]}$ has at most $2$ points and is therefore ultrametric ($\wp(X) = \infty$). Consequently, there are no non-ultrametric subspaces of $H_{[1]}$, no $X \subseteq H_{[1]}$ has finite $\wp(X) \in (1, \infty)$, the set $\{p > 1 \mid \forall X \subseteq H_{[1]} \text{ non-ultrametric},\, X \in \mathcal{X}_p\} = (1, \infty)$ has no least element, and $\mathcal{X}_p = \emptyset$ for all $p \ge 1$ (so no $l \ge 1$ strictly increasing filtration exists).
- **Counterexample and formalization**:
  - Dimension-one theorem & counterexample: `Papers.arxiv_2404_06684.isUltrametricDist_of_subset_weightedHammingCube_dim_one` and `Papers.arxiv_2404_06684.dim_one_polyEqSubsets_counterexample` in `Papers/arxiv_2404_06684/ExamplesAndRemarks.lean`.
  - Sharp amended theorems (under $2 \le n$): `Papers.arxiv_2404_06684.exists_nonUltrametric_subset_weightedHammingCube`, `Papers.arxiv_2404_06684.exists_least_nonUltrametric_threshold`, and `Papers.arxiv_2404_06684.polyEqSubsets_step_filtration` in `Papers/arxiv_2404_06684/ExamplesAndRemarks.lean`.

## Source & Attribution

- **Title**: *Beyond trees: the metric geometry of subsets of weighted Hamming cubes*
- **Author(s)**: Ian Doust, Anthony Weston
- **Copyright**: Copyright © 2024 Ian Doust, Anthony Weston (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.06684 (`arXiv:2404.06684v2`); DOI: https://doi.org/10.1007/s00010-025-01254-6; *Aequationes Math.*, 100 (2026), Paper 11, 26pp
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, construction, lemma, proposition, theorem, corollary, remark, and concrete example in `main.tex` (`arXiv:2404.06684v2`) is formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no extra axioms, and no axiomatized external theorems.

The two open questions explicitly noted as unsolved in Section 7 of the paper—a general geometric formula for $(\prod_{k=1}^n w_k) \det(\hat{B})^2 / \Gamma_1(X)$ on affinely independent non-tree subsets of $H_{\mathfrak{W}}$, and an explicit characterization of the threshold values $p_1, \dots, p_l$ and subsets $\mathcal{X}_{p_k}$ for $p > 1$—are open research problems in the source rather than proved claims; the paper's proved existence, monotonicity, stability near $p = 1$, smallest non-ultrametric collapse threshold, and step-filtration theorems on $\mathcal{X}_p$ are formalized unconditionally under `2 ≤ n` (see `## Formalization Notes` for the `n = 1` boundary).

## Module Map

### Supporting `PaperLib` Modules

Shared, paper-independent negative-type theory used across the formalization:

- `PaperLib/Topology/MetricSpace/NegativeType/GeneralizedRoundness.lean`: Enflo generalized roundness, Lennard–Tonge–Weston equivalence with $p$-negative type, interval characterizations, strict invertibility of $D_p$, Li–Weston strict interval, Sánchez's minimum characterization of $\wp(X)$, and the Doust–Weston $p$-negative type gap $\Gamma_p(X)$.
- `PaperLib/Topology/MetricSpace/NegativeType/PolygonalEquality.lean`: $p$-polygonal equalities, coalesced nontriviality, zero-sum quadratic characterization, strict $p$-negative type equivalence, inner-product $2$-polygonal locus and affine-dependence kernel, and variational $\Gamma_2(X)$.
- `PaperLib/Topology/MetricSpace/NegativeType/QuadraticMConstant.lean`: unit-sum hyperplane $F_1(X)$, square-root embeddings, quadratic $M$-constant ($M(X)$ and $M_{\mathrm{fin}}(X)$), Doust–Wolf range and strict-inverse formulas, $\ell^1$ $1$-negative type and Nickolas–Wolf diameter bound, Kelleher–Miller–Osborne–Weston affine-independence theorem, and Nickolas–Wolf circumsphere theorem.

### Paper Modules (`namespace Papers.arxiv_2404_06684`)

- `Papers/arxiv-2404.06684.lean`: root umbrella re-exporting all seven paper modules.
- `Papers/arxiv-2404.06684/Defs.lean`: weighted and unweighted Hamming cubes (`weightedHammingCube`, `hammingCube`), positive weight predicates (`IsPosWeight`), coordinate extraction (`unweightVec`), involutive coordinate reflections (`coordReflect`, `coordReflectImageEquiv`), weighted inner products and Gram/row matrices, and the natural $S$-embedding (`naturalSEmbedding`) into the Euclidean circumsphere centered at `halfSqrtCenter`.
- `Papers/arxiv-2404.06684/Background.lean`: Section 2 definitions and background theorems (`cofSum`, enumerated quadratic forms, Lennard–Tonge–Weston intervals, Sánchez's formula, Faver et al.'s ultrametric characterization, Li–Weston strict interval, Example 2.5 `Ex25Space`, Doust–Wolf and Nickolas–Wolf results, invertible distance matrix iff strict $1$-negative type in $\ell^1$, and $p$-polygonal equality characterizations).
- `Papers/arxiv-2404.06684/HammingDeterminants.lean`: Sections 3–4 and the seven-way omnibus theorem (`tfae_weightedHammingCube`, `tfae_weightedHammingCube_finset`), bordered Gram reduction, Cauchy–Binet minor expansions, affine independence iff $\det(D_X) \neq 0$, full-dimensional determinant formula, and weighted Murugan theorem.
- `Papers/arxiv-2404.06684/PolygonalEqualities.lean`: Section 6 $2$-polygonal equality structure on real and complex inner-product spaces, complete classification of $1$-polygonal equalities and $\ker(D_X)$ in $H_{\mathfrak{W}}$, distance matrix rank formula $\operatorname{rank}(D_X) = \dim\operatorname{span}(X - \mathbf{x}_0) + 1$, $S$-embedding invariance of affine dependence and $\mathcal{F}_0$, and generalized $\Gamma_2(X)$.
- `Papers/arxiv-2404.06684/MConstant.lean`: Section 5 exact $M$-constant formula via Euclidean distance from `halfSqrtCenter w` to `sembeddingAffineHull w X`, antipodal and full-dimensional specializations, inverse distance matrix pairing lower bound, and cofactor sum formula.
- `Papers/arxiv-2404.06684/WeightedTrees.lean`: isometric embeddings of finite weighted metric trees into weighted Hamming cubes (`treeCubeEmbed`), unit determinant $|\det(\hat{B})| = 1$ via topological depth sorting, strict $1$-negative type, Bapat–Kirkland–Neumann determinant formula, Graham–Pollak and introductory unweighted tree invariants, Doust–Weston $1$-negative type gap formula $\Gamma_1(T) = (\sum_e w(e)^{-1})^{-1}$, and cube face-volume ratios.
- `Papers/arxiv-2404.06684/ExamplesAndRemarks.lean`: Section 6–7 counterexamples (`zeroSum_necessity_counterexample`, `nonCubeL1_counterexample`, `fourPointL1_counterexample`), exact `wp(X) = log 3 / log 2` and non-linear `2`-polygonal locus on the 4-vertex star, step filtration on `polyEqSubsets`, non-tree 3D cube check (`nonTreeCube3D_joint_witness`), and verified formalization notes disproofs.
