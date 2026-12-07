# Formalization of *A graph product and its Application* (`arXiv:2410.13388`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A graph product and its Application*
- **Author(s)**: Bishal Sonar, Ravi Srivastava
- **Copyright**: Copyright © 2024 Bishal Sonar, Ravi Srivastava (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.13388 (`arXiv:2410.13388v1`); arXiv math.CO (dated 2024-10-17)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, preliminaries, spectral theorems, corollaries, and
application formulas (Kirchhoff index, spanning tree counts, Wiener index, and Laplacian / signless
Laplacian integrality) of `main.tex` (Sections 1–4) together with
Figure 1 (`Product.pdf`), **strictly under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorem
axioms.

Several claims in the preprint require repaired hypotheses, separated zero-mode terms, or corrected
algebraic/block expressions to hold unconditionally as stated; every such discrepancy is formalized
with both a verified counterexample theorem under standard Lean axioms and a proved sharp repair
in `Papers.arxiv_2410_13388` (see [Formalization Notes](#formalization-notes)). Specifically:
- Subsection 3.2–3.3 $L$- and $Q$-cospectrality corollaries require regularity of the left factors
  when generalized to arbitrary second factors; `\label{Th4}` uses signless Laplacian eigenvalues
  $\nu_{1i}$; and the $n_2 = 1$ corollary of Subsection 3.3 matches $Q(\mathcal{G}_1 \circ \mathcal{G}_2)$
  in general and $L(\mathcal{G}_1 \circ \mathcal{G}_2)$ when $\mathcal{G}_1$ is bipartite.
- Subsection 4.1–4.2 Kirchhoff index and spanning-tree formulas require separating the $i = 1$
  zero-mode root $2 n_2$ (and connectedness of $\mathcal{G}_1$ for Kirchhoff index).
- Subsection 4.3 Wiener index formula holds for connected $\mathcal{G}_1$ iff
  $\operatorname{diam}(\mathcal{G}_2) \le 2$ (alongside an exact formula for arbitrary finite
  $\mathcal{G}_2$ and corrected $2 \times 2$ Kronecker distance blocks).
- Subsection 4.4 integrality theorems clear the denominator of the rational coronal factor (and
  Theorem 4.5 requires regularity on both factors).

## Module Map

All declarations live in `namespace Papers.arxiv_2410_13388`:

- [`Papers/arxiv_2410_13388.lean`](Papers/arxiv_2410_13388/): Top-level re-export umbrella for the
  entire formalization.
- [`GraphProduct.lean`](Papers/arxiv_2410_13388/GraphProduct.lean): Section 2 preliminaries (Schur-complement block
  determinants `\label{L2}`, Kronecker identities, `SimpleGraph.allOnesMatrix` /
  `Matrix.allOnesMatrix` characteristic-polynomial and contraction lemmas, matrix/graph coronals
  `\label{Def2}` over `RatFunc ℝ`, $\chi_{L_{\mathcal{G}}}(x) = n / x$) and Section 3.1 definition
  and basic structure of `graphProd` (`\label{Def1}`: vertex/edge counts, degrees, connectivity,
  $A$/$D$/$L$/$Q$ block decompositions, `n₂ = 1` isomorphism to `SimpleGraph.corona`, and Figure 1
  graphs `K₂ ⊛ K₃`, `K₃ ⊛ K₂`).
- [`Cospectrality.lean`](Papers/arxiv_2410_13388/Cospectrality.lean): Laplacian and signless Laplacian eigenvalue
  enumerations, `AreLapCospectral` / `AreSignlessLapCospectral`, and equivalence with adjacency
  cospectrality (`SimpleGraph.AreCospectral`) on regular graphs.
- [`Spectra.lean`](Papers/arxiv_2410_13388/Spectra.lean): Subsections 3.2–3.3 Laplacian and signless Laplacian
  characteristic polynomials, $n_2 = 1$ corona
  specializations (`\label{C1}` and bipartite equivalence), and repaired $L$-/$Q$-cospectrality
  corollaries.
- [`SpectralCounterexamples.lean`](Papers/arxiv_2410_13388/SpectralCounterexamples.lean): Explicit standard-Lean-axioms
  counterexamples for the four unqualified statements in Subsections 3.2–3.3.
- [`KirchhoffAndTrees.lean`](Papers/arxiv_2410_13388/KirchhoffAndTrees.lean): Subsection 4.1 Kirchhoff index
  (`kirchhoffIndex`, bridged via `SimpleGraph.effectiveResistance` and Gutman–Mohar) and
  Subsection 4.2 spanning tree counts (`Nat.card G.SpanningTree`, bridged via Kirchhoff's
  Matrix-Tree Theorem), with zero-mode separation and connectedness witnesses.
- [`WienerAndIntegral.lean`](Papers/arxiv_2410_13388/WienerAndIntegral.lean): Subsection 4.3 distances and Wiener index
  (local `wienerIndex` built directly on `SimpleGraph.transmission`, since upstream
  `PaperLib.Combinatorics.SimpleGraph.WienerIndex` imports `VertexSpan.Metric`, which collides
  on `SimpleGraph.wheelGraph` with `FailedZeroForcing.Products` needed for `SimpleGraph.corona`;
  exact general formula, sharp $\operatorname{diam}(\mathcal{G}_2) \le 2$ characterization, and
  counterexamples) and Subsection 4.4 repaired Laplacian and signless Laplacian integrality criteria
  with positive and negative witnesses.
- [`ApplicationsCounterexamples.lean`](Papers/arxiv_2410_13388/ApplicationsCounterexamples.lean): Exact $2 \times 2$
  distance-matrix Kronecker block decomposition (`main.tex` lines 290–293), block and proof-line
  counterexamples (`main.tex` lines 290–299), and non-regular / rational-coronal counterexamples for
  `\label{Th4}` and Theorems 4.4–4.5 (`main.tex` lines 192, 307–319).

## Formalization Notes

All references below are to `main.tex` (`arXiv:2410.13388`). Every
discrepancy below is demonstrated by a compiling counterexample theorem in `namespace
Papers.arxiv_2410_13388` proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), together with a proved repaired formulation.

1. **Subsection 3.2, Unlabelled $L$-cospectrality corollary, Part 1 (`main.tex` lines 180–183)**
   - **Discrepancy**: States that for any two cospectral graphs $\mathcal{G}_1, \mathcal{G}_2$ and
     any graph $\mathcal{G}$, the products $\mathcal{G}_1 \circledast \mathcal{G}$ and
     $\mathcal{G}_2 \circledast \mathcal{G}$ are $L$-cospectral, omitting the regularity
     assumption on $\mathcal{G}_1$ and $\mathcal{G}_2$.
   - **Counterexamples**:
     - `Papers.arxiv_2410_13388.exists_nonregular_lapCospectral_not_areLapCospectral_graphProd`
       constructs two connected, non-regular, $L$-cospectral $6$-vertex graphs `lapCounterG₁` and
       `lapCounterG₂` whose left products with $\overline{K_2}$ have unequal $\mathrm{tr}(L^3)$
       and are therefore not $L$-cospectral.
     - `Papers.arxiv_2410_13388.not_areLapCospectral_graphProd_completeBipartite_one_four` gives
       the $A$-cospectral non-regular pair $K_{1,4}$ and $C_4 \sqcup K_1$, whose left products with
       $\overline{K_2}$ have unequal $\mathrm{tr}(L^2)$.
   - **Repair**: Proved under `G₁.IsRegularOfDegree r₁` and `G₂.IsRegularOfDegree r₂` (for
     arbitrary `G`) in `Papers.arxiv_2410_13388.areLapCospectral_graphProd_left` and
     `Papers.arxiv_2410_13388.areLapCospectral_graphProd_left_of_areCospectral`.

2. **Subsection 3.3, Theorem `\label{Th4}` (`main.tex` lines 190–193)**
   - **Discrepancy**: Introduces $\nu_{i1},\dots,\nu_{in_i}$ as "Laplacian eigenvalues" (rather
     than signless Laplacian eigenvalues). Additionally, if regularity of $\mathcal{G}_1$ is
     omitted, the factored formula fails even when both $\mathcal{G}_1$ and $\mathcal{G}_2$ are
     signless Laplacian integral and $\mathcal{G}_2$ is regular.
   - **Counterexamples**:
     - `Papers.arxiv_2410_13388.not_charpoly_signlessLapMatrix_graphProd_with_lapEigenvalues`
       shows on $K_3 \circledast K_1$ that substituting `lapEigenvalues` for `signlessLapEigenvalues`
       breaks the `\label{Th4}` characteristic-polynomial identity.
     - `Papers.arxiv_2410_13388.not_charpoly_signlessLapMatrix_graphProd_path_three_top_two`
       shows on $P_3 \circledast K_2$ (where $P_3$ is non-regular and $Q$-integral) that no scalar
       $c \in \mathbb{R}$ makes the `\label{Th4}` product equal the characteristic polynomial, nor
       does $(X - 2(r_1 + 1))^3$ divide it for any $r_1 \ge 1$.
   - **Repair**: Proved with `signlessLapEigenvalues` under left-factor regularity in
     `Papers.arxiv_2410_13388.charpoly_signlessLapMatrix_graphProd_of_isRegularOfDegree_left`
     and under two-factor regularity in
     `Papers.arxiv_2410_13388.charpoly_signlessLapMatrix_graphProd_eq_of_isRegularOfDegree`.

3. **Subsection 3.3, First unlabelled corollary (`main.tex` lines 211–213)**
   - **Discrepancy**: States that for $n_2 = 1$, the signless Laplacian characteristic polynomial
     of $\mathcal{G}_1 \circledast \mathcal{G}_2$ coincides with the *Laplacian* characteristic
     polynomial of the corona product $\mathcal{G}_1 \circ \mathcal{G}_2$.
   - **Counterexample**:
     `Papers.arxiv_2410_13388.not_charpoly_signlessLapMatrix_eq_lapMatrix_corona` witnesses on
     $K_3 \circledast K_1$ that $\det Q(K_3 \circledast K_1) = 4 \ne 0 = \det L(K_3 \circ K_1)$.
   - **Repair**: `Papers.arxiv_2410_13388.charpoly_signlessLapMatrix_corona_of_isRegularOfDegree`
     proves equality with $f(Q_{\mathcal{G}_1 \circ \mathcal{G}_2}, x)$, and
     `Papers.arxiv_2410_13388.charpoly_signlessLapMatrix_graphProd_eq_lapMatrix_corona_of_isBipartite`
     proves that equality with $f(L_{\mathcal{G}_1 \circ \mathcal{G}_2}, x)$ holds when
     $\mathcal{G}_1$ is bipartite.

4. **Subsection 3.3, Second unlabelled $Q$-cospectrality corollary, Part 1 (`main.tex` lines 218–221)**
   - **Discrepancy**: States that for any two cospectral graphs $\mathcal{G}_1, \mathcal{G}_2$ and
     any graph $\mathcal{G}$, the products $\mathcal{G}_1 \circledast \mathcal{G}$ and
     $\mathcal{G}_2 \circledast \mathcal{G}$ are $Q$-cospectral, omitting regularity of
     $\mathcal{G}_1, \mathcal{G}_2$.
   - **Counterexample**:
     `Papers.arxiv_2410_13388.exists_nonregular_signlessLapCospectral_not_graphProd` constructs
     the non-regular $Q$-cospectral pair $K_{1,3}$ (`signlessCounterG₁`) and $K_3 \sqcup K_1$
     (`signlessCounterG₂`) whose left products with $\overline{K_2}$ have unequal $\mathrm{tr}(Q^3)$.
   - **Repair**: `Papers.arxiv_2410_13388.areSignlessLapCospectral_graphProd_left` and
     `Papers.arxiv_2410_13388.areSignlessLapCospectral_graphProd_left_of_areCospectral`.

5. **Subsection 4.1, Kirchhoff Index Theorem (`main.tex` lines 231–233, 258–264)**
   - **Discrepancy**: Sums $\sum_{i=1}^{n_1} \frac{2+\mu_{1i}}{n_2 \mu_{1i}}$ starting from
     $i = 1$ while assuming $0 = \mu_{11} \le \mu_{12} \le \dots \le \mu_{1n_1}$. The $i = 1$
     quadratic $x^2 - 2n_2 x$ has one zero root and one nonzero root $2n_2$, contributing
     $\frac{1}{2n_2}$ to the bracket rather than the singular ratio $\frac{2 + \mu_{11}}{n_2 \mu_{11}}$.
     Connectedness of $\mathcal{G}_1$ is also required so that $\mu_{1i} > 0$ for all $i \ge 2$.
   - **Counterexamples**:
     - `Papers.arxiv_2410_13388.kirchhoffIndex_graphProd_top_fin_two_top_fin_one` establishes on
       connected regular $K_2 \circledast K_1$ ($\cong P_4$) that $\mu_{11} = 0$ and
       $\mathrm{Kf}(K_2 \circledast K_1) = 10$, whereas dropping (or zero-totalizing) the singular
       $i = 1$ summand gives $8 \ne 10$.
     - `Papers.arxiv_2410_13388.kirchhoffIndex_graphProd_bot_fin_two_top_fin_two_ne` demonstrates
       sharpness of connectedness on $\overline{K_2} \circledast K_2$.
   - **Repair**: `Papers.arxiv_2410_13388.kirchhoffIndex_graphProd_of_connected_of_isRegularOfDegree_left`
     separates out $\frac{1}{2 n_2}$ and sums $\frac{2+\mu_{1i}}{n_2\mu_{1i}}$ over $i \ge 2$ for
     connected regular $\mathcal{G}_1$ and arbitrary nonempty $\mathcal{G}_2$.

6. **Subsection 4.2, Spanning Tree Theorem (`main.tex` lines 271–273, 278)**
   - **Discrepancy**: Includes $i = 1$ in $\prod_{i=1}^{n_1} n_2^2 \mu_{1i}$ with $\mu_{11} = 0$,
     so the stated product evaluates identically to $0$ rather than separating the nonzero root
     $2 n_2$ of $x^2 - 2n_2 x$ and taking the product over $i = 2,\dots,n_1$.
   - **Counterexample**:
     `Papers.arxiv_2410_13388.card_spanningTree_graphProd_top_fin_two_top_fin_one` proves
     $t(K_2 \circledast K_1) = 1 \ne 0$ while $\prod_{i=1}^2 n_2^2 \mu_{1i} = 0$.
   - **Repair**: `Papers.arxiv_2410_13388.card_spanningTree_graphProd_of_isRegularOfDegree_left`
     (requiring only left-factor regularity and nonempty finite vertex sets).

7. **Subsection 4.3, Theorem 4.3 — Wiener Index Formula (`main.tex` lines 284–286)**
   - **Discrepancy**: Claims $W(\mathcal{G}_1 \circledast \mathcal{G}_2) = 4n_2^2 W(\mathcal{G}_1) + n_1 W(\mathcal{G}_2) + n_1 n_2(2 n_1 n_2 - 1)$
     for general graphs without requiring $\mathcal{G}_1$ to be connected or
     $\operatorname{diam}(\mathcal{G}_2) \le 2$. In fact, every non-adjacent pair inside a
     second-layer copy $b_{r,i}, b_{r,j}$ has distance $2$ via $a_{r,1}$.
   - **Counterexamples**:
     - `Papers.arxiv_2410_13388.not_wienerIndex_graphProd_formula_pathGraph_four` proves on the
       connected pair $K_2 \circledast P_4$ ($\operatorname{diam}(P_4) = 3$) that
       $W(K_2 \circledast P_4) = 202 \ne 204$.
     - `Papers.arxiv_2410_13388.not_wienerIndex_graphProd_formula_bot_fin_two` ($K_2 \circledast \overline{K_2}$, $48 \ne 44$)
       and `Papers.arxiv_2410_13388.not_wienerIndex_graphProd_formula_disconnected_left`
       ($\overline{K_2} \circledast K_1$, $2 \ne 6$) cover disconnected factors.
   - **Repair**: `Papers.arxiv_2410_13388.wienerIndex_graphProd_of_connected` gives the exact
     formula $4n_2^2 W(\mathcal{G}_1) + n_1(n_2(n_2 - 1) - e_2) + n_1 n_2(2 n_1 n_2 - 1)$ for all
     connected $\mathcal{G}_1$ and arbitrary nonempty $\mathcal{G}_2$, and
     `Papers.arxiv_2410_13388.wienerIndex_graphProd_eq_iff_ediam_le_two_of_connected` characterizes
     equality by $\mathcal{G}_2.\mathrm{ediam} \le 2$ (`Papers.arxiv_2410_13388.wienerIndex_graphProd_eq_of_ediam_le_two`).

8. **Subsection 4.3, Distance Matrix Blocks and Proof Display (`main.tex` lines 290–293, 299)**
   - **Discrepancies**:
     - The `(1, 1)`-block expression on line 291 reverses the Kronecker order ($V_2 \times V_1$ vs
       $V_1 \times V_2$ indexing $a_{11},\dots,a_{n_1 n_2}$);
       `Papers.arxiv_2410_13388.not_distanceMatrix_graphProd_block₁₁_complete_two_three` witnesses
       entry $(0,1)$ discrepancy $2 \ne 1$ on $K_2 \circledast K_3$ (reconciled up to `Equiv.prodComm`
       in `Papers.arxiv_2410_13388.reindex_claimed_distanceMatrix_block₁₁`).
     - The `(1, 2)`-block expression on line 291 writes $D(\mathcal{G}_1 + J_{n_1})$ for
       $D(\mathcal{G}_1) + J_{n_1}$ and orders columns as $V_2 \times V_1$ rather than $V_1 \times V_2$;
       `Papers.arxiv_2410_13388.not_distanceMatrix_graphProd_block₁₂_complete_two_three` witnesses
       entry $(0,1)$ discrepancy $1 \ne 2$ on $K_2 \circledast K_3$.
     - The `(2, 2)`-block expression on line 292 places $D(\mathcal{G}_2)$ instead of
       $2(J_{n_2} - I_{n_2}) - A_{\mathcal{G}_2}$ in the diagonal $I_{n_1}$ term;
       `Papers.arxiv_2410_13388.not_distanceMatrix_graphProd_block₂₂_path_four` witnesses $2 \ne 3$
       at `((0, 0), (0, 3))` on $K_2 \circledast P_4$.
     - Line 299 prints $4 n_2 W(\mathcal{G}_1)$ (missing the exponent on $n_2$);
       `Papers.arxiv_2410_13388.not_wienerIndex_proof_line_complete_two_two` witnesses $46 \ne 38$
       on $K_2 \circledast K_2$.
   - **Repair**: Exact general $2 \times 2$ Kronecker decomposition in
     `Papers.arxiv_2410_13388.distanceMatrix_graphProd_of_connected` and $\mathrm{ediam}(\mathcal{G}_2) \le 2$
     specialization in `Papers.arxiv_2410_13388.distanceMatrix_graphProd_of_ediam_le_two`.

9. **Subsection 4.4, Theorems 4.4 and 4.5 — Integrality Criteria (`main.tex` lines 307–319)**
   - **Discrepancies**:
     - Both Theorems 4.4 (`main.tex` line 308) and 4.5 (`main.tex` line 315) describe the coronal
       factors $x - n_2 - n_2\mu_{1i} - n_2 \chi_{L_{\mathcal{G}_2}}(x - n_2)$ and
       $x - n_2 - n_2\nu_{1i} - n_2 \chi_{Q_{\mathcal{G}_2}}(x - n_2)$ as polynomials, whereas both
       are non-polynomial rational functions with poles.
     - Moreover, Theorem 4.5 states its criterion for arbitrary graphs $\mathcal{G}_1, \mathcal{G}_2$
       without regularity hypotheses (despite invoking Theorem `\label{Th4}`, and printing
       $\mathcal{G}_1 \circledast \mathcal{G}$ in the conclusion).
   - **Counterexamples**:
     - `Papers.arxiv_2410_13388.not_exists_poly_theorem44_factor_complete_two_one` shows that the
       literal Theorem 4.4 factor for $K_2 \circledast K_1$ is not a polynomial in $\mathbb{R}[X]$.
     - `Papers.arxiv_2410_13388.not_charpoly_signlessLapMatrix_graphProd_path_three_top_two`
       shows that on $P_3 \circledast K_2$ ($P_3$ non-regular and $Q$-integral, $K_2$ regular and
       $Q$-integral), Theorem `\label{Th4}` fails and $P_3 \circledast K_2$ is not $Q$-integral.
     - `Papers.arxiv_2410_13388.matrixCoronalShift_signlessLapMatrix_path_three_ne_regular_form`
       and `Papers.arxiv_2410_13388.not_exists_poly_theorem45_factor_complete_one_path_three`
       show on $K_1 \circledast P_3$ that non-regular $Q$-integral $\mathcal{G}_2 = P_3$ has
       two-pole shifted coronal $(3(X-3)-1)/((X-3)(X-6))$ and a non-polynomial Theorem 4.5 factor.
   - **Repair**: Cleared-denominator polynomial criteria in
     `Papers.arxiv_2410_13388.isLaplacianIntegral_graphProd_iff_of_isRegularOfDegree_left`
     (without requiring regularity of $\mathcal{G}_2$) and
     `Papers.arxiv_2410_13388.isSignlessLaplacianIntegral_graphProd_iff_of_isRegularOfDegree`
     (with regularity on both factors).
