# On Moment Functionals with Signed Representing Measures (`arXiv:2405.08899`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Konrad Schmüdgen, *"On Moment Functionals with Signed Representing Measures"* (`arXiv:2405.08899`, May 2024), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `axiom`s.

## Formalization Notes

- **Dimension bound in Corollary 7 (`corollary_starCondition`)**: In `main.tex`, the proof of Corollary 7 bounds the degree of each polynomial $p \in \mathcal{N}_m(K)$ in each variable $x_j$ by $2m$, and notes finite-dimensionality (writing $\dim \mathcal{N}_m(K) \le 2dm$, whereas the coordinatewise degree bound $\deg_{x_j}(p) \le 2m$ gives $\dim \mathcal{N}_m(K) \le (2m + 1)^d$). The formalization uses `MvPolynomial.restrictDegree (Fin (m + 1)) ℝ (2 * n)` directly to establish finite-dimensionality, and also deduces Zariski density from `StarCondition K` (`starCondition_isZariskiDense`) and constructs a closed countable subset $K' \subseteq K$ satisfying `StarCondition K'` so `IsClosed K` is not required.
- **Compact complements (`compl_compact_generalMomentFunctional`)**: The formalization includes the natural hypothesis `1 ≤ d` (for $d = 0$, $\mathbb{R}^0$ is a compact singleton, so its complement is empty).
- **Lemma 14 (`finite_boundedFormSubspace_radialPow`)**: Proves `Module.Finite ℂ` and `Module.finrank ℝ Mk ≤ 2 * Module.finrank ℝ (growthSubspace a K (2 * k))` directly without requiring injectivity of `diagRepAlgHom x`.

## Source & Attribution

- **Title**: *On the Moment Functionals with Signed Representing Measures*
- **Author(s)**: Konrad Schmüdgen
- **Copyright**: Copyright © 2024 Konrad Schmüdgen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.08899 (`arXiv:2405.08899v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, theorem, corollary, example, and remark in `main.tex` (`arXiv:2405.08899`) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The two external topological results cited in Section 4 of the preprint—Schmüdgen's characterization of when the uniform topology $\tau_\mathcal{D}$ on a countably $*$-generated $O^*$-algebra equals the finest locally convex topology, and Schaefer's weak-normality theorem for normal cones—are likewise proved from first principles in `PaperLib` under standard Lean axioms.

## Module Structure

- [`Papers/arxiv-2405.08899.lean`](Papers/arxiv_2405_08899/): Umbrella export module importing all paper components below.
- [`Papers/arxiv-2405.08899/Defs.lean`](Papers/arxiv_2405_08899/Defs.lean): Real character space embeddings (character variety description), signed representing Radon measures (`IsSignedRepresentingMeasure`, `IsGeneralMomentFunctional`), growth subspaces $\mathcal{N}_n(K)$ (`growthSubspace`, `growthSeminorm`), point separation (`SeparatesPoints`), and Section 3 polynomial bridges (`polyGrowthSubspace`, `IsPolyGeneralMomentFunctional`, `StarCondition`).
- [`Papers/arxiv-2405.08899/Representation.lean`](Papers/arxiv_2405_08899/Representation.lean): Complexification $\mathbb{C} \otimes_\mathbb{R} A$, extraction of a countable dense sequence $(x_n)$ in $K$, the finite-support sequence space $\mathcal{D} \subset \ell^2(\mathbb{N})$, the diagonal $*$-representation $\pi$ (`diagOStarAlg`), and Section 5 Lemmas 12–14 (`mem_posCone_diagOStarAlg_iff`, `boundedFormSubspace_le_radialPow`, `finite_boundedFormSubspace_radialPow`).
- [`Papers/arxiv-2405.08899/MainTheorem.lean`](Papers/arxiv_2405_08899/MainTheorem.lean): Theorem 2 (`mainTheorem1`, `mainTheorem1_sufficiency`, `mainTheorem1_necessity`) and Example 3, the non-separating quotient $\mathbb{R}[x]/(x^2)$ (`QuotPolyXSq`, `example_quotient_poly_x_sq`).
- [`Papers/arxiv-2405.08899/ComplexStar.lean`](Papers/arxiv_2405_08899/ComplexStar.lean): Remark 4 extending Theorem 2 to finitely generated commutative unital complex $*$-algebras (`remark_complex_starAlgebra`).
- [`Papers/arxiv-2405.08899/PolynomialApps.lean`](Papers/arxiv_2405_08899/PolynomialApps.lean): Section 3 applications to polynomial algebras $\mathbb{R}[x_1,\dots,x_d]$: Theorem 5 (`mainTheorem2`), Corollary 6 (Pólya's theorem, `polya_corollary`, `polya_corollary_polynomial`), condition `(*)` and Corollary 7 (`starCondition_isZariskiDense`, `corollary_starCondition`), Sherman's theorems (`sherman_univ`, `sherman_nonneg`), compact complements $\mathbb{R}^d \setminus M$ (`compl_compact_generalMomentFunctional`), Example 8 (2D affine cone and infinite-grid examples, `example_affine_cone_two`, `example_infinite_grid_two`), and Corollary 9 (bounded-polynomial obstruction, `corollary_bounded_nonconst_poly`, `strip_not_all_generalMomentFunctional`).

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 2 (character variety) | `charCoords`, `isClosedEmbedding_charCoords`, `range_charCoords_eq_zeroLocus` |
| Definition 1 (general moment functional) | `IsSignedRepresentingMeasure`, `IsGeneralMomentFunctional` |
| Section 2 $\mathcal{N}_n(K)$ & point separation | `radialWeight`, `growthSubspace`, `growthSeminorm`, `SeparatesPoints` |
| Theorem 2 | `mainTheorem1`, `mainTheorem1_sufficiency`, `mainTheorem1_necessity` |
| Example 3 ($\mathbb{R}[x]/(x^2)$) | `QuotPolyXSq`, `quotPolyXSqChar`, `quotPolyXSqEvalOne`, `example_quotient_poly_x_sq` |
| Remark 4 (complex $*$-algebras) | `complexStarPointTopology`, `complexGrowthSubspace`, `remark_complex_starAlgebra` |
| Section 3 $\mathcal{N}_n(K)$ & Zariski density | `polyGrowthSubspace`, `isZariskiDenseSet_iff_separatesPoints` |
| Theorem 5 | `mainTheorem2` |
| Corollary 6 (Pólya's theorem, $d = 1$) | `polya_corollary`, `polya_corollary_polynomial` |
| Condition `(*)` & Corollary 7 | `StarCondition`, `starCondition_isZariskiDense`, `corollary_starCondition` |
| Sherman's Theorems & $\mathbb{R}^d \setminus M$ | `sherman_univ`, `sherman_nonneg`, `compl_compact_generalMomentFunctional` |
| Example 8 (2D affine cone & infinite grid) | `example_affine_cone_two`, `example_infinite_grid_two` |
| Corollary 9 & strip $[a,b]\times\mathbb{R}$ | `corollary_bounded_nonconst_poly`, `strip_not_all_generalMomentFunctional` |
| Proposition 10 (Schmüdgen 1980) | `OperatorAlgebra.OStarAlgebra.uniformTopology_eq_finestLocallyConvexTopology_iff` |
| Proposition 11 (Schaefer Ch. V) | `PointedCone.IsSeminormNormal.exists_sub_nonneg_continuousLinearMap` |
| Section 4 $\mathcal{A}_+$ normality on $\mathcal{A}_h$ | `OperatorAlgebra.OStarAlgebra.isSeminormNormal_posCone`, `exists_sub_nonneg_continuousLinearMap_hermitian` |
| Lemma 12 | `mem_posCone_diagOStarAlg_iff` |
| Lemma 13 | `boundedFormSubspace_le_radialPow` |
| Lemma 14 | `finite_boundedFormSubspace_radialPow` |

## Upstream Reusable Theories

- `PaperLib.Analysis.LocallyConvex.WeaklyNormalCone`: Normal cones in locally convex spaces are weakly normal.
- `PaperLib.Analysis.OperatorAlgebras.OStarAlgebra`: $O^*$-algebras, graph and uniform topologies, polarization equivalence, and normality of $\mathcal{A}_+$.
- `PaperLib.Analysis.OperatorAlgebras.UniformTopology`: Characterization of when $\tau_\mathcal{D} = \tau_{st}$ on countably $*$-generated $O^*$-algebras.
- `PaperLib.Probability.Moments.MultivariateHaviland`: Multivariate Riesz–Haviland theorem on closed subsets of $\mathbb{R}^d$ and character spaces.
- `PaperLib.Dynamics.Nonarchimedean.LinearOrbit` & `TauCeti.RingTheory.MvPolynomial.ZariskiClosure`: Zariski density APIs.
