# Arborescences of Random Covering Graphs (`arXiv:2412.12633v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Arborescences of Random Covering Graphs* by Muchen Ju, Junjie Ni, Kaixin Wang, and Yihan Xiao (`arXiv:2412.12633v4`, `main-ArXiv.tex`, submitted `2025-06-05`, updated `2025-06-06`). All definitions, propositions, and theorems in Sections 1–4 of the paper—along with the main worked examples and TikZ figures (Examples 2.2, 2.5, 3.5 / Figures 1–2, 3.8, 4.1, and 4.3; excluding the illustrative 2-vertex Example 3.9)—are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external or custom axioms, inside `namespace Papers.arxiv_2412_12633`.

## Formalization Notes

Source paper: Muchen Ju, Junjie Ni, Kaixin Wang, and Yihan Xiao, *Arborescences of Random Covering Graphs*, `arXiv:2412.12633v4` (https://arxiv.org/abs/2412.12633v4; `main-ArXiv.tex`, submitted `2025-06-05`, updated `2025-06-06`).

---

### 1. Section 3, Definition 3.1(5) (`arXiv:2412.12633v4`, `main-ArXiv.tex`): Local Homeomorphism vs. Star Cardinality Equality

#### Source statement

In Definition 3.1 (`main-ArXiv.tex`), a $k$-fold covering graph $\tilde{\Gamma} = (\tilde{V}, \tilde{E}, \mathrm{wt})$ of a weighted directed graph $\Gamma = (V, E, \mathrm{wt})$ is characterized by a projection $\pi : \tilde{\Gamma} \to \Gamma$ satisfying:

1. $\pi$ maps vertices to vertices and edges to edges;
2. $|\pi^{-1}(v)| = |\pi^{-1}(e)| = k$ for all $v \in V$, $e \in E$;
3. If $\tilde{e} \in \tilde{E}$ is an edge from $\tilde{v}$ to $\tilde{w}$, then $\pi(\tilde{e})$ is an edge from $\pi(\tilde{v})$ to $\pi(\tilde{w})$;
4. For all $\tilde{e} \in \tilde{E}$, we have $\mathrm{wt}(\tilde{e}) = \mathrm{wt}(\pi(\tilde{e}))$;
5. *"$\pi$ is a local homeomorphism. Equivalently, $|E_s(\tilde{v})| = |E_s(\pi(\tilde{v}))|$ and $|E_t(\tilde{v})| = |E_t(\pi(\tilde{v}))|$ for all $\tilde{v} \in \tilde{V}$."*

#### Note

Local homeomorphism of a directed graph morphism $\pi : \tilde{\Gamma} \to \Gamma$ requires that at every covering vertex $\tilde{v} \in \tilde{V}$, $\pi$ restricts to a bijection from the outgoing star $E_s(\tilde{v})$ onto $E_s(\pi(\tilde{v}))$ and from the incoming star $E_t(\tilde{v})$ onto $E_t(\pi(\tilde{v}))$. While starwise bijectivity immediately implies the cardinality equalities $|E_s(\tilde{v})| = |E_s(\pi(\tilde{v}))|$ and $|E_t(\tilde{v})| = |E_t(\pi(\tilde{v}))|$, the converse implication does not hold under conditions (1)–(4) alone.

Specifically, if a base vertex $v \in V$ has two outgoing edges $e_1, e_2 \in E_s(v)$ and $k = 2$, both lifts of $e_1$ can originate at one lift $\tilde{v}_0 \in \pi^{-1}(v)$ while both lifts of $e_2$ originate at the other lift $\tilde{v}_1 \in \pi^{-1}(v)$. Every vertex then satisfies $|E_s(\tilde{v})| = |E_s(\pi(\tilde{v}))|$ and $|E_t(\tilde{v})| = |E_t(\pi(\tilde{v}))|$, together with $2$-element vertex and edge fibers, yet $\pi$ is neither injective nor surjective on $E_s(\tilde{v}_0)$ or $E_s(\tilde{v}_1)$. Without starwise bijectivity, neither the Gross–Tucker permutation-voltage characterization (Theorem 3.4) nor the root-lift invariance of the arborescence ratio $A_{\tilde{v}}(\tilde{\Gamma}) / A_v(\Gamma)$ (Section 3, Theorem 3.7) holds.

#### Formalized counterexample

In `Papers/arxiv_2412_12633/Background.lean`, the declarations `Papers.arxiv_2412_12633.errataBaseGraph`, `errataBaseWeight`, `errataCoverGraph`, `errataCoverWeight`, `errataProj`, and `counterexample_card_stars_not_isKFoldCover` construct and verify a concrete finite counterexample satisfying all standing assumptions of the paper:

- **Base digraph $\Gamma$ (`errataBaseGraph`, `errataBaseWeight`)**: finite, loopless, simple, strongly connected directed graph on `Fin 3` with four directed edges $0 \to 1$ (weight $1$), $0 \to 2$ (weight $2$), $1 \to 0$ (weight $1$), and $2 \to 0$ (weight $1$).
- **Candidate $2$-fold cover $\tilde{\Gamma}$ (`errataCoverGraph`, `errataCoverWeight`, `errataProj`)**: finite, loopless, simple, strongly connected directed graph on $\mathrm{Fin}\,3 \times \mathrm{Fin}\,2$ with eight directed edges $\mathrm{Fin}\,4 \times \mathrm{Fin}\,2$, first-coordinate projection $\pi$, and lifted weights $\mathrm{wt}(\tilde{e}) = \mathrm{wt}(\pi(\tilde{e})) > 0$, where both lifts of $0 \to 1$ originate at $(0, 0)$ (targeting $(1, 0)$ and $(1, 1)$), both lifts of $0 \to 2$ originate at $(0, 1)$ (targeting $(2, 0)$ and $(2, 1)$), and the lifts of $1 \to 0$ and $2 \to 0$ map $(1, s) \to (0, s)$ and $(2, s) \to (0, s)$ for $s \in \{0, 1\}$.

The theorem `Papers.arxiv_2412_12633.counterexample_card_stars_not_isKFoldCover` proves under standard Lean axioms that:

1. Both $\Gamma$ and $\tilde{\Gamma}$ are loopless, simple, strongly connected, and strictly positively weighted;
2. Every vertex fiber and every edge fiber of $\pi$ has cardinality $2$, $\pi$ preserves edge weights, and $|E_s(\tilde{v})| = |E_s(\pi(\tilde{v}))|$ and $|E_t(\tilde{v})| = |E_t(\pi(\tilde{v}))|$ hold for every $\tilde{v} \in \tilde{V}$;
3. $\pi$ is not a local star bijection (`¬ IsKFoldCover errataCoverGraph errataCoverWeight errataBaseGraph errataBaseWeight errataProj 2`);
4. $\tilde{\Gamma}$ is not isomorphic as a weighted digraph to `derivedGraph errataBaseGraph ν` for any permutation-voltage assignment $\nu : \mathrm{Fin}\,4 \to S_2$; and
5. $A_0(\Gamma) = 1$, whereas $A_{(0, 0)}(\tilde{\Gamma}) = 2$ and $A_{(0, 1)}(\tilde{\Gamma}) = 1$, so $A_{\tilde{v}}(\tilde{\Gamma}) / A_0(\Gamma)$ differs across the two lifts of $0$.

#### Formalized resolution

`Papers.arxiv_2412_12633.IsKFoldCover` in `Papers/arxiv_2412_12633/Background.lean` formalizes clause (5) directly as the topological local-homeomorphism condition: $\pi$ restricts bijectively (`Set.BijOn`) from $E_s(\tilde{v})$ onto $E_s(\pi(\tilde{v}))$ and from $E_t(\tilde{v})$ onto $E_t(\pi(\tilde{v}))$ for every $\tilde{v} \in \tilde{V}$. Under `IsKFoldCover`, the forward star-cardinality equalities (`IsKFoldCover.card_outEdges_eq`, `IsKFoldCover.card_inEdges_eq`), the Gross–Tucker theorem (`exists_derivedGraph_iso_of_isKFoldCover`), root-lift invariance (`arborescenceWeightSum_div_eq_of_isKFoldCover`), and the Chepuri et al. voltage-Laplacian determinant formula (`arborescenceWeightSum_div_eq_det_coverVoltageLaplacian`) all hold in full generality.

## Source & Attribution

- **Title**: *Arborescences of Random Covering Graphs*
- **Author(s)**: Muchen Ju, Junjie Ni, Kaixin Wang, Yihan Xiao
- **Copyright**: Copyright © 2025 Muchen Ju, Junjie Ni, Kaixin Wang, Yihan Xiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.12633v4 (`arXiv:2412.12633v4`, `main-ArXiv.tex`, submitted `2025-06-05`, updated `2025-06-06`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Main Results

For an edge-weighted finite directed multigraph $\Gamma = (V, E, \mathrm{wt})$ (`DirectedMultigraph V E`) and positive sheet count $k \ge 1$ (`[NeZero k]`), independent and uniformly distributed edge permutation voltages $\sigma_e \in \mathfrak{S}_k$ (`Equiv.Perm (Fin k)`) define a random $k$-fold derived covering digraph $\tilde{\Gamma}$ (`derivedGraph Γ σ`). Let $A_v(\Gamma)$ (`DirectedMultigraph.arborescenceWeightSum`) denote the weighted sum of spanning in-arborescences rooted at $v$, and let $R(\tilde{\Gamma}) = \frac{1}{k} \det \mathcal{L}(\Gamma)$ (`voltageArborescenceRatio`) denote the Galashin–Pylyavskyy / Chepuri et al. arborescence ratio, which equals $A_{\tilde{v}}(\tilde{\Gamma}) / A_v(\Gamma)$ for every vertex $v \in V$ with $A_v(\Gamma) \neq 0$ and every lift $\tilde{v}$ of $v$.

All results are proved unconditionally under standard Lean axioms:

1. **Expected Arborescence Ratio of Random Covering Digraphs (Theorem 1.1)**:
   $$\mathbb{E}[R(\tilde{\Gamma})] = \frac{1}{k} \prod_{w \in V} \left(\sum_{\alpha \in E_s(w)} \mathrm{wt}(\alpha)\right)^{k - 1}$$
   proved both on an arbitrary probability space $(\Omega, P)$ carrying mutually independent (`ProbabilityTheory.iIndepFun`) uniform (`ProbabilityTheory.HasLaw` with `Equiv.Perm.uniformMeasure (Fin k)`) edge voltages (`integral_voltageArborescenceRatio_of_iIndepFun`), in division-free weighted-sum form $\mathbb{E}[A_{(v, x)}(\tilde{\Gamma})] = \frac{1}{k} A_v(\Gamma) \prod_{w \in V} (\sum_{\alpha \in E_s(w)} \mathrm{wt}(\alpha))^{k - 1}$ (`integral_derivedGraph_arborescenceWeightSum_of_iIndepFun`), in literal field-quotient form when $A_v(\Gamma) \neq 0$ (`integral_derivedGraph_arborescenceQuotient_of_iIndepFun`), and specialized to the canonical finite uniform probability space `ProbabilityTheory.uniformOn Set.univ` on `E → Equiv.Perm (Fin k)` (`integral_voltageArborescenceRatio_uniformOn`, `integral_derivedGraph_arborescenceWeightSum_uniformOn`, `integral_derivedGraph_arborescenceQuotient_uniformOn`).
2. **Root-Invariance & Voltage-Laplacian Arborescence Ratio Formula (Definition 3.6 & Theorem 3.7)**:
   For any $k$-fold covering digraph $\pi : \tilde{\Gamma} \to \Gamma$ (`IsKFoldCover`) equipped with a fiber sheet trivialization (`FiberTrivialization`), the covering arborescence weight sum satisfies the universal commutative-ring identity $k \cdot A_{\tilde{v}}(\tilde{\Gamma}) = A_v(\Gamma) \det \mathcal{L}(\Gamma)$ (`mul_arborescenceWeightSum_of_isKFoldCover_eq`), the root-lift invariance identities $A_{\tilde{v}}(\tilde{\Gamma}) A_u(\Gamma) = A_{\tilde{u}}(\tilde{\Gamma}) A_v(\Gamma)$ (`arborescenceWeightSum_cross_mul_of_isKFoldCover`) and $A_{\tilde{v}}(\tilde{\Gamma}) / A_v(\Gamma) = A_{\tilde{u}}(\tilde{\Gamma}) / A_u(\Gamma)$ (`arborescenceWeightSum_div_eq_of_isKFoldCover`), and the field ratio identity $A_{\tilde{v}}(\tilde{\Gamma}) / A_v(\Gamma) = \frac{1}{k} \det \mathcal{L}(\Gamma)$ (`arborescenceWeightSum_div_eq_det_coverVoltageLaplacian`).
3. **Gross–Tucker Characterization of Covering Digraphs (Theorem 3.4)**:
   Every $k$-fold covering digraph of a finite weighted directed multigraph $\Gamma$ is isomorphic over $\Gamma$ (`DigraphCoverIso`) to the derived covering digraph of some permutation-voltage assignment $\nu : E \to \mathfrak{S}_k$ (`exists_derivedGraph_iso_of_isKFoldCover`), and conversely every permutation-voltage derived digraph is a $k$-fold cover (`isKFoldCover_derivedGraph`).
4. **Shifted Permutation Moments & Expected Voltage Determinant (Proposition 4.2 & Section 4)**:
   For pairwise distinct source sheets $i_1, \dots, i_t \in \{2, \dots, k\}$ and pairwise distinct target sheets $j_1, \dots, j_t \in \{2, \dots, k\}$ ($t \ge 1$), the product of shifted permutation indicators $Y_{e, i, j} = \mathbf{1}_{\sigma_e(i) = j} - \mathbf{1}_{\sigma_e(i) = 1}$ satisfies $\mathbb{E}[\prod_{l = 1}^t Y_{e, i_l, j_l}] = (1 - t) \frac{(k - t)!}{k!}$ (`integral_prod_shiftedPermIndicator_uniformMeasure`, `integral_prod_shiftedPermIndicator_finset_bij`), vanishing at $t = 1$ and invariant under permuting $\{j_1, \dots, j_t\}$. Expanding $\det(D - \mathcal{A})$ by multilinearity and pairing multi-occurrences of a single edge via sheet transpositions yields the universal ring identity $\sum_{\nu : E \to \mathfrak{S}_k} \det \mathcal{L}(\nu) = (k!)^{|E|} \det D$ (`sum_det_voltageLaplacianMatrix`) and $\mathbb{E}[\det(D - \mathcal{A})] = \det D$ (`integral_det_voltageLaplacianMatrix_of_iIndepFun`).
5. **Directed Matrix-Tree Theorem & Worked Examples / Figures (Sections 2, 3, 4)**:
   Includes the outgoing-Laplacian Matrix-Tree Theorem (Theorem 2.4, `arborescenceWeightSum_eq_det_submatrix_laplacianMatrix`), the $3$-vertex complete digraph and $2 \times 2$ minor expansions (Examples 2.2 & 2.5, `laplacianMatrix_completeDigraph_fin3`, `arborescenceWeightSum_completeDigraph_fin3_zero`), the monomial coefficient expansion via functional choice digraphs (`coeff_prod_X_det_submatrix_completeDigraph`), the $3$-vertex, $5$-edge "Santa hat" permutation-voltage digraph and its $9$-vertex, $15$-edge $3$-fold cover from Example 3.5 / TikZ Figures 1 and 2 together with its $6 \times 6$ voltage Laplacian from Example 3.8 and determinant $3(a+b)bc^2d(d+e)$ (`SantaHat.lean`), and the $n = 1, k = 3$ two-loop digraph from Examples 4.1 and 4.3 (`twoLoopDigraph`, `integral_det_voltageLaplacianMatrix_twoLoopDigraph_three`). The illustrative $2$-vertex Example 3.9 is not formalized.

## Module Structure & Source Correspondence

| Module | Paper Sections | Key Formalized Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2412_12633/Background.lean` | Section 2 (Defs 2.1, 2.3, Thm 2.4, Examples 2.2, 2.5), Section 3 (Defs 3.1–3.3, Thm 3.4) | `degreeMatrix`, `adjacencyMatrix`, `laplacianMatrix`, `completeDigraph`, Matrix-Tree Theorem (`arborescenceWeightSum_eq_det_submatrix_laplacianMatrix`), choice-digraph monomial expansion (`coeff_prod_X_det_submatrix_completeDigraph`), `IsKFoldCover`, disconnected cover vanishing (`arborescenceWeightSum_eq_zero_of_not_connected`), `derivedGraph`, Gross–Tucker theorem (`exists_derivedGraph_iso_of_isKFoldCover`), Definition 3.1(5) counterexample (`counterexample_card_stars_not_isKFoldCover`) |
| `Papers/arxiv_2412_12633/RandomMatrix.lean` | Section 3 (Def 3.6 derived form), Section 4 (Examples 4.1 & 4.3, Prop 4.2) | `NonZeroSheet`, `VoltageIndex`, `permIndicator`, `shiftedPermIndicator`, `voltageDegreeMatrix`, `voltageAdjMatrix`, `voltageLaplacianMatrix`, Proposition 4.2 (`integral_prod_shiftedPermIndicator_uniformMeasure`, `integral_prod_shiftedPermIndicator_finset_bij`), universal sum and expected determinant (`sum_det_voltageLaplacianMatrix`, `integral_det_voltageLaplacianMatrix_of_iIndepFun`), two-loop $n = 1, k = 3$ example (`twoLoopDigraph`) |
| `Papers/arxiv_2412_12633/SantaHat.lean` | Section 3 (Example 3.5, Figures 1 & 2 `Santa_hat.tex` / `Santa_hat_covering.tex`, Example 3.8) | `santaHatGraph`, `santaHatWeight`, `santaHatVoltage`, color-grouped lifted edges of `derivedGraph santaHatGraph santaHatVoltage`, explicit $6 \times 6$ `santaHatExpectedMatrix` and basis isomorphism (`voltageLaplacianMatrix_santaHat_submatrix`), determinant evaluation $3(a+b)bc^2d(d+e)$ (`det_voltageLaplacianMatrix_santaHat`), base arborescence sums and expected random-voltage ratio |
| `Papers/arxiv_2412_12633/MainTheorem.lean` | Section 1 (Thm 1.1), Section 3 (root-invariance, Def 3.6, Thm 3.7), Section 4 | `FiberTrivialization`, `coverDegreeMatrix`, `coverVoltageAdjMatrix`, `coverVoltageLaplacian`, reduction to `voltageLaplacianMatrix`, block/column-sum proof of Galashin–Pylyavskyy root-invariance and Chepuri et al. Theorem 3.7 (`arborescenceWeightSum_div_eq_det_coverVoltageLaplacian`), Theorem 1.1 (`integral_voltageArborescenceRatio_of_iIndepFun`, `integral_voltageArborescenceRatio_uniformOn`), non-degenerate witness (`intended_domain_nonvacuity_witness`) |
| `Papers/arxiv_2412_12633.lean` | Sections 1–4 | Public umbrella module re-exporting `Background`, `RandomMatrix`, `SantaHat`, and `MainTheorem` |

## Formalization & Notation Notes

- **Sheet indexing (`Fin k` and `NonZeroSheet k`)**: For a $k$-fold cover (`[NeZero k]`), the distinguished sheet $1$ in `{1, 2, ..., k}` is represented by `(0 : Fin k)`, and the $k - 1$ non-base sheets `{2, ..., k}` indexing the $n(k - 1) \times n(k - 1)$ voltage Laplacian are represented by `NonZeroSheet k := {x : Fin k // x ≠ 0}` (`VoltageIndex V k := V × NonZeroSheet k`).
- **Sheet count $k$ vs. vertex count $n$ in Section 4 (`main-ArXiv.tex`)**: In `arXiv:2412.12633v4` (`main-ArXiv.tex`), the statement and proof of Proposition 4.2 already use the sheet count $k$ ($t \in \{1, \dots, k - 1\}$ and $i_l, j_l \in \{2, \dots, k\}$), whereas two surrounding paragraphs in Section 4 (immediately before Proposition 4.2 and in Case 2 after Proposition 4.2) retain the typographical notation $\{2, \dots, n\}$ for the sheet indices. In `RandomMatrix.lean`, sheet indices are typed in `NonZeroSheet k` for arbitrary sheet count $k$ and independent vertex set $V$.
- **Division-free and field-quotient formulations of $R(\tilde{\Gamma})$**: Theorem 3.7 and Theorem 1.1 are formalized both in division-free polynomial/ring form (`k * A_{(v, x)}(Γ̃) = A_v(Γ) * det L`, valid over every commutative ring even when $A_v(\Gamma) = 0$) and as literal quotients over characteristic-zero fields whenever $A_v(\Gamma) \neq 0$, as well as directly for $R(\tilde{\Gamma}) := \frac{1}{k} \det \mathcal{L}(\Gamma)$ (`voltageArborescenceRatio`).
- **Covering local homeomorphism (Definition 3.1(5))**: See `## Formalization Notes` for the formalization note and verified counterexample concerning starwise bijectivity vs. star-cardinality equality in Definition 3.1(5).
