# A Cramér–Wold Theorem for Mixtures (`arXiv:2410.22038v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"A Cramér–Wold theorem for mixtures"* by Ricardo Fraiman, Leonardo Moreno,
and Thomas Ransford (`arXiv:2410.22038v2`, June 5, 2025), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Ricardo Fraiman, Leonardo Moreno, and Thomas Ransford, *"A Cramér–Wold theorem for
mixtures"*, `arXiv:2410.22038v2` (June 5, 2025; `arXiv_R1.tex`).

### 1. Theorem 4.3 (`arXiv_R1.tex` lines 561–567 and 598–608): Openness under Repeated Tuple Coordinates

#### Source Statement
For $d \ge 2$ and $k \ge D := (d^2 + d)/2$, Theorem 4.3 defines
$$
V := \bigl\{(v_1, \dots, v_k) \in (\mathbb{R}^d)^k : \{v_1, \dots, v_k\} \text{ is a strong sm-uniqueness set}\bigr\}
$$
and states that $V$ is an open subset of $\mathbb{R}^{dk}$ and $\mathbb{R}^{dk} \setminus V$ has
Lebesgue measure zero. Its proof identifies $\mathbb{R}^{dk} \setminus V$ with the finite union
$$
\bigcup_{1 \le j_1 < j_2 < \dots < j_D \le k}
  \bigl\{(v_1, \dots, v_k) \in (\mathbb{R}^d)^k : \det(\widehat{v}_{j_1} \mid \cdots \mid \widehat{v}_{j_D}) = 0\bigr\}.
$$

#### Note
The Lebesgue measure-zero conclusion $\mathrm{vol}(\mathbb{R}^{dk} \setminus V) = 0$ (and the
probabilistic consequence on lines 569–572 for independent random vectors with densities) holds
unconditionally as written. However, for $k > D$, the set $V$ defined via the unordered set image
$\{v_1, \dots, v_k\}$ is not open in $(\mathbb{R}^d)^k$ (even if one additionally requires
$|\{v_1, \dots, v_k\}| \ge D$).

Specifically, take $d = 2$ ($D = 3$) and $k = 4 \ge 3$. Consider
$$
v^{(0)} := \bigl((1, 0),\; (1, 0),\; (0, 1),\; (1, 1)\bigr) \in (\mathbb{R}^2)^4.
$$
Its set of entries $\{v^{(0)}_1, v^{(0)}_2, v^{(0)}_3, v^{(0)}_4\} = \{(1, 0), (0, 1), (1, 1)\}$
has cardinality $3 = D$ and is an sm-uniqueness set, so every $3$-element subset of the set image is
an sm-uniqueness set and therefore $v^{(0)} \in V$. Yet for every $\varepsilon > 0$, the perturbed
tuple
$$
v^{(\varepsilon)} := \bigl((1, 0),\; (1 + \varepsilon, 0),\; (0, 1),\; (1, 1)\bigr)
$$
has $3$-element subset $T_\varepsilon := \{(1, 0), (1 + \varepsilon, 0), (0, 1)\}$, on which the
nonzero real symmetric matrix $A = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ satisfies
$x^\top A x = 0$ for all $x \in T_\varepsilon$. Thus $v^{(\varepsilon)} \notin V$ for all
$\varepsilon > 0$, showing $v^{(0)}$ is not an interior point of $V$. In the proof on lines
599–602, a $D$-element index choice $1 \le j_1 < \dots < j_D \le k$ corresponds to a $D$-element
subset $\{v_{j_1}, \dots, v_{j_D}\}$ of $\{v_1, \dots, v_k\}$ precisely when $v_1, \dots, v_k$ are
pairwise distinct (whereas repeated coordinates make $\det(\widehat{v}_1 \mid \widehat{v}_2 \mid \widehat{v}_3) = 0$
at $v^{(0)}$ even though $v^{(0)} \in V$).

#### Formalization in `Papers/arxiv-2410.22038/SMUniqueness.lean`
- **Unconditional full-measure statement for literal $V$**:
  `Papers.arxiv_2410_22038.volume_compl_strongSMUniquenessTupleSet_eq_zero` proves that
  $(\mathbb{R}^d)^k \setminus V$ has Lebesgue measure zero for all $d \ge 2$ and $k \ge (d^2+d)/2$.
- **Counterexample to openness of literal $V$ at $d = 2, k = 4$**:
  `Papers.arxiv_2410_22038.not_isOpen_strongSMUniquenessTupleSet_two_four` and
  `Papers.arxiv_2410_22038.not_isOpen_encard_ge_and_strongSMUniquenessTupleSet_two_four` prove
  that neither $V$ nor $\{v \in V : |\{v_1, \dots, v_k\}| \ge D\}$ is open in $(\mathbb{R}^2)^4$.
- **Amended open and conull tuple locus**:
  `Papers.arxiv_2410_22038.distinctStrongSMUniquenessTupleSet` restricts $V$ to pairwise-distinct
  $k$-tuples (`Function.Injective v ∧ IsStrongSMUniquenessSet (Set.range v)`), matching the
  complement of the sub-determinant hypersurface union
  (`distinctStrongSMUniquenessTupleSet_eq_compl`), and proves both openness
  (`isOpen_distinctStrongSMUniquenessTupleSet`) and full Lebesgue measure
  (`volume_compl_distinctStrongSMUniquenessTupleSet_eq_zero`) for all $d \ge 2$ and
  $k \ge (d^2 + d)/2$.

## Source & Attribution

- **Title**: *A Cramér–Wold theorem for mixtures*
- **Author(s)**: Ricardo Fraiman, Leonardo Moreno, Thomas Ransford
- **Copyright**: Copyright © 2025 Ricardo Fraiman, Leonardo Moreno, Thomas Ransford (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.22038 (`arXiv:2410.22038v2`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, theorems, propositions, formalizable remarks, and sharpness
examples in Sections 1–4 of `arXiv:2410.22038v2` (`arXiv_R1.tex`) are
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
external `megatheorem` axioms and zero unproved hypotheses. Section 5 (*Concluding remarks*)
consists solely of qualitative statistical commentary without formal statements.

In addition to the paper-specific modules under `Papers/arxiv-2410.22038/`, the general complex
analytic theory of holomorphic logarithm branches on simply connected domains in complex normed
spaces and the Borel–Green theorem on vanishing sums of entire exponentials are developed in
`PaperLib/Analysis/Nevanlinna/ExponentialSum.lean`.

One minor topological boundary condition in Theorem 4.3 concerning repeated
tuple entries when $k > (d^2 + d)/2$ is documented with a verified counterexample and sharp
pairwise-distinct formulation in `## Formalization Notes`.

## Module Map & Source Correspondence

All paper-specific declarations live inside `namespace Papers.arxiv_2410_22038` and are exported
via [`Papers/arxiv-2410.22038.lean`](Papers/arxiv_2410_22038/):

| Paper Section & Item (`arXiv_R1.tex`) | Module | Principal Lean Declarations |
|:--- |:--- |:--- |
| §2.1 Subspace projections, lines & Cramér–Wold systems (lines 138–160) | [`Mixtures.lean`](Papers/arxiv_2410_22038/Mixtures.lean) | `projMeasure`, `lineSubspace`, `IsCramerWoldSystem`, `isCramerWoldSystem_allLines` |
| §2.2 & §3.1 Linear independence, mixtures, identifiability & Theorem 2.1 | [`Mixtures.lean`](Papers/arxiv_2410_22038/Mixtures.lean) | `IsMeasureLinearDependent`, `IsMeasureLinearIndependent`, `IsMixtureOfCard`, `IsMixture`, `IsIdentifiable`, `isIdentifiable_iff_isMeasureLinearIndependent`, `cramerWold_mixture` |
| §3.2 Theorem 3.1 & Eq. (1) | [`Identifiability.lean`](Papers/arxiv_2410_22038/Identifiability.lean) | `univariateGaussianDensity`, `univariateGaussianMeasure`, `univariateGaussianFamily`, `isMeasureLinearIndependent_univariateGaussian` |
| §3.2 Theorem 3.2 & univariate $t$-moments | [`Identifiability.lean`](Papers/arxiv_2410_22038/Identifiability.lean) | `univariateTDensity`, `univariateTMeasure`, `integral_id_univariateTMeasure`, `variance_id_univariateTMeasure`, `isMeasureLinearIndependent_univariateT`, `univariateTMeasure_injective` |
| §3.3 Theorem 3.3, Lemma 3.4, Remark 3.3(iv) & Eq. (2) | [`Identifiability.lean`](Papers/arxiv_2410_22038/Identifiability.lean) | `borel_green_sum_exp_eq_zero`, `isMeasureLinearIndependent_of_holomorphic_zeroFree_charFun`, `exists_three_measures_holomorphic_charFun_zeroFree_on_reals_linearDependent`, `affinePushforward`, `charFun_affinePushforward`, `isMeasureLinearIndependent_affinePushforward` |
| §4.1–4.2 Gaussian densities (Eq. (3)), sm-uniqueness characterization & Theorem 4.1 | [`GaussianMixtures.lean`](Papers/arxiv_2410_22038/GaussianMixtures.lean) | `multivariateGaussianDensity`, `gaussianMeasureFamily`, `IsGaussianMixtureOfCard`, `isCramerWoldSystem_gaussianMeasureFamily_iff`, `cramerWold_gaussianMixture` |
| §4.3 Multivariate Student-$t$ distributions & Theorem 4.2 | [`TMixtures.lean`](Papers/arxiv_2410_22038/TMixtures.lean) | `multivariateTDensity`, `integral_multivariateTDensity_eq_one`, `multivariateTMeasure`, `multivariateTMeasure_eq_map_ellipticalTransform`, `map_inner_multivariateTMeasure_of_ne_zero`, `isCramerWoldSystem_multivariateTMeasureFamily_iff`, `cramerWold_tMixture`, `nonvacuity_tMixture_two_two` |
| §4.2 & §4.4 Strong sm-uniqueness sets, Lemma 4.4 & Theorem 4.3 | [`SMUniqueness.lean`](Papers/arxiv_2410_22038/SMUniqueness.lean) | `symMatrixDim`, `IsSMUniquenessSet`, `IsStrongSMUniquenessSet`, `upperTriLift`, `isSMUniquenessSet_range_iff_det_ne_zero`, `volume_compl_strongSMUniquenessTupleSet_eq_zero`, `isOpen_distinctStrongSMUniquenessTupleSet`, `volume_compl_distinctStrongSMUniquenessTupleSet_eq_zero`, `not_isOpen_strongSMUniquenessTupleSet_two_four` |
| §4.5 Quadratic-$d$ & linear-$m$ sharpness: Theorem 4.5, Example 4.6 & Example 4.7 | [`GaussianMixtures.lean`](Papers/arxiv_2410_22038/GaussianMixtures.lean) | `exists_gaussianMeasure_ne_of_encard_lt`, `exampleFourLineSet`, `example_four_lines_gaussianMixture_two`, `regularPolygonBisectorSet`, `example_regularPolygon_gaussianMixture` |
