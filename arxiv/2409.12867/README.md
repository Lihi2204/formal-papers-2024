# Complex Solutions of Polynomial Equations on the Unit Circle (`arXiv:2409.12867v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vahagn Aslanyan, *Complex solutions of polynomial equations on the unit circle*, `arXiv:2409.12867v1` (https://arxiv.org/abs/2409.12867).

## Formalization Notes

The notes below record minor statement discrepancies identified while formalizing Vahagn Aslanyan, *Complex solutions of polynomial equations on the unit circle*, `arXiv:2409.12867v1` (`tori.tex`), together with the corresponding counterexamples and amended theorems in `namespace Papers.arxiv_2409_12867`. All counterexamples and amended statements below are proved solely from standard Lean axioms.

### 1. Theorem 1.3 (`tori.tex:233-240` and `tori.tex:418-425`)

- **Compiled statement**: Let $V \subseteq \mathbb{C}^n$ be an irreducible algebraic variety of dimension $d$ whose projection to the first $d$ coordinates is dominant. Theorem 1.3 states that $V \cap \mathbb{S}_1^n$ is Zariski dense in $V$ if and only if there is a holomorphic map $F = (f_1, \dots, f_{n-d}) : U \to \mathbb{C}^{n-d}$ on an open set $U \subseteq (\mathbb{C}^\times)^d$ whose graph lies in $V$ and satisfies $\overline{f_k(\mathbf{z})} \cdot f_k(\mathbf{z}^*) = 1$ on $U \cap U^*$ (equivalently $\overline{f_k(\bar{\mathbf{z}})} \cdot f_k(\mathbf{z}^{-1}) = 1$ on $\bar{U} \cap U^{-1}$), adding afterward: *"Moreover, the map $F$ is necessarily algebraic and we may assume $U \cap \mathbb{S}_1^d \neq \emptyset$."*
- **Note**: For the backward direction, the condition $U \cap \mathbb{S}_1^d \neq \emptyset$ cannot be omitted from the equivalence. On the irreducible plane curve
  $$V = \{(z_0, z_1) \in \mathbb{C}^2 \mid z_0 z_1^2 - (z_0^2 + 5 z_0 + 1) z_1 + z_0 = 0\},$$
  any $(z_0, z_1) \in V \cap \mathbb{S}_1^2$ would satisfy $2 \mathrm{Re}(z_1) = 2 \mathrm{Re}(z_0) + 5 \ge 3$, which is impossible for $|z_1| = 1$, so $V \cap \mathbb{S}_1^2 = \emptyset$. Nevertheless, around a non-branching point $c_0 \in B(3, 1/2)$ there is a small $^*$-invariant open union $U = B(c_0, r) \cup B(c_0, r)^* \subseteq \mathbb{C}^\times$ (disjoint from $\mathbb{S}_1$) on which an analytic branch $F : U \to \mathbb{C}$ parametrizes $V$ and satisfies $\overline{F(z)} \cdot F(z^*) = 1$ on $U \cap U^* = U$. (In the proof at `tori.tex:445`, extending $U$ to meet $\mathbb{S}_1^d$ encounters branch points of $V$.)
- **Lean counterexample and amended theorems**:
  - Counterexample: `Papers.arxiv_2409_12867.thm_1_3_unrepaired_counterexample`
  - Repaired equivalence (including $(U \cap \mathbb{S}_1^d) \neq \emptyset$ inside the existential criterion): `Papers.arxiv_2409_12867.theorem_1_3_star` and `Papers.arxiv_2409_12867.theorem_1_3_conj_inv`

### 2. Proposition 1.5, Part 1 (`tori.tex:264-268` and `tori.tex:462-466`)

- **Compiled statement**: For an irreducible algebraic variety $V \subseteq \mathbb{C}^n$ of dimension $d$, if $V \cap \mathbb{S}_1^n$ is Zariski dense in $V$, then $\bar{V} = V^{-1}$ (restated at `tori.tex:465` as $V = V^*$), where $(\cdot)^{-1}$ and $(\cdot)^*$ are defined in §2.1 (`tori.tex:300-302`) on $(\mathbb{C}^\times)^n$.
- **Note**: Because $V^{-1}$ and $V^*$ consist strictly of tuples in $(\mathbb{C}^\times)^n$, literal set equality $\bar{V} = V^{-1}$ or $V = V^*$ fails whenever $V$ contains a point with a zero coordinate. For instance, the irreducible curve
  $$V = \{(z_0, z_1) \in \mathbb{C}^2 \mid (2 - z_0) z_1 = 2 z_0 - 1\}$$
  is the graph of the Blaschke factor $(2 z_0 - 1)/(2 - z_0)$, so $V \cap \mathbb{S}_1^2$ is Zariski dense in $V$, yet $(1/2, 0) \in V$ has second coordinate $0$, giving $(1/2, 0) \in \bar{V} \setminus V^{-1}$ and $(1/2, 0) \in V \setminus V^*$.
- **Lean counterexample and amended theorems**:
  - Counterexample: `Papers.arxiv_2409_12867.prop_1_5_part1_unrepaired_counterexample`
  - Repaired torus-trace and Zariski-closure formulations: `Papers.arxiv_2409_12867.proposition_1_5_part1` ($V^* = V \cap (\mathbb{C}^\times)^n$ and $\overline{V \cap (\mathbb{C}^\times)^n} = V^{-1}$) and `Papers.arxiv_2409_12867.proposition_1_5_part1_zariskiClosure` ($\overline{V^*}^{\mathrm{Zar}} = V$); literal Part 2 holds as stated via `Papers.arxiv_2409_12867.proposition_1_5_part2_literal_star` and `Papers.arxiv_2409_12867.proposition_1_5_part2_literal_conj_inv`, and `Papers.arxiv_2409_12867.proposition_1_5_part2` (paired with `Papers.arxiv_2409_12867.prop_1_5_part2_unrepaired_counterexample`) covers the torus-trace hypothesis $V^* = V \cap (\mathbb{C}^\times)^n \neq \emptyset$.

### 3. Proposition 1.6, Univariate Specialization (`tori.tex:280-281` and `tori.tex:508-509`)

- **Compiled statement**: After proving in the multivariate part of Proposition 1.6 that every rational function mapping $\mathbb{S}_1^n$ to $\mathbb{S}_1$ has the form $\beta \mathbf{z}^{\mathbf{t}} p(\mathbf{z}) / \bar{p}(\mathbf{z}^{-1})$ with $\beta \in \mathbb{S}_1$ and $\mathbf{t} \in \mathbb{Z}^n$, the second paragraph states: *"In particular, any rational function in a single variable fixing $\mathbb{S}_1$ setwise is of the form $\prod_{k=1}^m \frac{z - \alpha_k}{1 - \overline{\alpha_k} z}$ where the $\alpha_k$'s are arbitrary complex numbers."*
- **Note**: Every factor $\frac{z - \alpha_k}{1 - \overline{\alpha_k} z}$ (after cancelling the removable singularity when $|\alpha_k| = 1$, which yields the unimodular constant $-\alpha_k$) is holomorphic at $z = 0$ because its denominator $1 - \overline{\alpha_k} z$ evaluates to $1 \neq 0$ at $z = 0$. Consequently, any rational function agreeing with a finite product $\prod_{k=1}^m \frac{z - \alpha_k}{1 - \overline{\alpha_k} z}$ on the infinite set $\mathbb{S}_1$ (away from poles) must be holomorphic at $z = 0$ and therefore cannot represent a function with a pole at $0$ such as $r(z) = 1/z$ (which maps $\mathbb{S}_1$ bijectively onto $\mathbb{S}_1$, fixing $\mathbb{S}_1$ setwise). Retaining the explicit prefactor $\beta z^t$ ($\beta \in \mathbb{S}_1$, $t \in \mathbb{Z}$) both covers poles at $0$ ($t < 0$) and yields the canonical minimal factorization over the exact `p.natDegree` roots of $p$ without artificial cancelling pairs $(2u, u/2)$.
- **Lean counterexample and amended theorem**:
  - Counterexample ($r(z) = 1/z$ on $\mathbb{S}_1$): `Papers.arxiv_2409_12867.prop_1_6_univariate_unrepaired_counterexample`
  - Repaired univariate factorization (retaining $\beta z^t$ with $\beta \in \mathbb{S}_1$ and $t \in \mathbb{Z}$): `Papers.arxiv_2409_12867.prop_1_6_univariate`

### 4. Proposition 3.3, Local Formula `(3.1)` on Reducible Varieties (`tori.tex:545-556`)

- **Compiled statement**: Proposition 3.3 states that for an arbitrary algebraic variety $V \subseteq \mathbb{C}^n$, Zariski density of $V \cap \mathbb{S}_1^n$ in $V$ is decidable; its proof (`tori.tex:551-554`) lets $d := \dim V$, assumes the first $d$ coordinates are dominant on $V$, and asserts that by Corollary 1.4, $V \cap \mathbb{S}_1^n$ is Zariski dense in $V$ if and only if the single-point local lifting formula `(3.1)` holds:
  $$\exists \mathbf{u} \in \mathbb{S}_1^d \; \exists \delta > 0 \; \forall \mathbf{z} \in \mathbb{S}_1^d \, \bigl(|\mathbf{z} - \mathbf{u}| < \delta \to \exists \mathbf{w} \in \mathbb{S}_1^{n-d} \, (\mathbf{z}, \mathbf{w}) \in V\bigr).$$
- **Note**: Formula `(3.1)` characterizes Zariski density of $V \cap \mathbb{S}_1^n$ in $V$ when $V$ is **irreducible**, because a $d$-dimensional real torus patch has Zariski closure of complex dimension $d$ inside an irreducible $d$-dimensional variety. When $V$ is reducible, however, formula `(3.1)` tests only whether *some* top-dimensional component contains a $d$-dimensional torus patch, leaving other irreducible components (of dimension $\le d$) unchecked. Specifically, on the reducible plane curve
  $$V = \{(z_0, z_1) \in \mathbb{C}^2 \mid (z_0 - z_1)(z_1 - 2) = 0\} = \{z_0 = z_1\} \cup \{z_1 = 2\},$$
  we have $\dim V = 1$, projection to $z_0$ is dominant, and formula `(3.1)` holds globally with $u = 1$, $\delta = 1$, and $w = z_0$ along the component $\{z_0 = z_1\}$, yet $V \cap \mathbb{S}_1^2 \subseteq \{z_0 = z_1\}$ is not Zariski dense in $V$ since $z_0 - z_1$ vanishes on $V \cap \mathbb{S}_1^2$ but not at $(0, 2) \in V$.
- **Lean counterexample and amended theorems**:
  - Counterexample: `Papers.arxiv_2409_12867.prop_3_5_reducible_unrepaired_counterexample`
  - Irreducible local equivalence and RCF decidability: `Papers.arxiv_2409_12867.proposition_3_5_castLE`, `Papers.arxiv_2409_12867.proposition_3_5_coordFree`, `Papers.arxiv_2409_12867.real_realize_zariskiDenseRCFSentenceCoordFree_iff`, and `Papers.arxiv_2409_12867.exists_computable_decider_zariskiDenseIn_irreducible`
  - Reducible irredundant-component characterization and RCF decidability: `Papers.arxiv_2409_12867.proposition_3_5_reducible_components`, `Papers.arxiv_2409_12867.real_realize_zariskiDenseRCFSentenceComponents_iff`, and `Papers.arxiv_2409_12867.exists_computable_decider_zariskiDenseIn_components`
  - Unrestricted decision procedure from arbitrary `ℚ(i)`-polynomial lists: `Papers.arxiv_2409_12867.exists_computable_decider_zariskiDenseIn` (via `Papers.arxiv_2409_12867.exists_negWitnessSentence_iff` and `Papers.arxiv_2409_12867.exists_posWitnessSentence_iff`)

### 5. Section 4, Linear Three-Term Trichotomy (`tori.tex:583-590`)

- **Compiled statement**: For the linear three-term equation $z + \alpha w = \beta$ on $\mathbb{S}_1^2$ with $\alpha, \beta \in \mathbb{C}^\times$, item (3) of the case analysis (`tori.tex:589`) states: *"3. $|\alpha| + 1 > |\beta|$. Then $S(\beta, |\alpha|) \cap \mathbb{S}_1$ consists of two points which give two possibilities for the value of $z$, each of which uniquely determines $w$. Hence, (4.2) has two solutions."*
- **Note**: Two circles of radii $1$ and $|\alpha|$ at center distance $|\beta| > 0$ intersect in two points if and only if *both* triangle inequalities $\bigl||\alpha| - 1\bigr| < |\beta| < |\alpha| + 1$ hold strictly. When $|\beta| < \bigl||\alpha| - 1\bigr|$ (one circle strictly inside the other, e.g. $\alpha = 5, \beta = 1$, where $|\alpha| + 1 = 6 > 1 = |\beta|$), there are **0** solutions on $\mathbb{S}_1^2$; when $|\beta| = \bigl||\alpha| - 1\bigr|$ (internal tangency, e.g. $\alpha = 3, \beta = 2$, where $|\alpha| + 1 = 4 > 2 = |\beta|$), there is **1** solution $(z, w) = (-1, 1)$ on $\mathbb{S}_1^2$.
- **Lean counterexamples and repaired trichotomy**:
  - Counterexamples: `Papers.arxiv_2409_12867.linear_three_term_unrepaired_counterexample_zero` and `Papers.arxiv_2409_12867.linear_three_term_unrepaired_counterexample_one`
  - Complete solution-count trichotomy: `Papers.arxiv_2409_12867.linear_three_term_ncard_zero`, `Papers.arxiv_2409_12867.linear_three_term_ncard_one`, and `Papers.arxiv_2409_12867.linear_three_term_ncard_two`

## Source & Attribution

- **Title**: *Complex solutions of polynomial equations on the unit circle*
- **Author(s)**: Vahagn Aslanyan
- **Copyright**: Copyright © 2024 Vahagn Aslanyan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.12867 (`arXiv:2409.12867v1`); arXiv math.CV (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Covered material**: All main results, intermediate lemmas, motivational background facts in §1 (`Papers.arxiv_2409_12867.fact_iharaSerreTate`, `Papers.arxiv_2409_12867.fact_iharaSerreTate_iff`, `Papers.arxiv_2409_12867.fact_maninMumford`, and `Papers.arxiv_2409_12867.fact_maninMumford_zeroLocus`, via `MultiplicativeTorus.laurent_maninMumford`), examples, simple-curve classifications, exercises (Exercises 1–10 in §5), and statement-discrepancy counterexamples from `arXiv:2409.12867v1` are proved under standard Lean axioms.
- **Open research question (§5, Item 11)**: Item 11 in §5 (`tori.tex:663`) poses an open research problem asking whether Proposition 1.6 can be extended to general rational varieties and rational plane curves $\{(f(z), g(z)) : z \in \mathbb{C} \setminus P\}$; as an open problem without a claimed theorem, it is documented here rather than asserted in Lean.
- **Statement discrepancies**: Minor statement discrepancies in `arXiv:2409.12867v1` together with their counterexamples and amended formulations are documented in `## Formalization Notes`.

## Module Structure

- `Papers/arxiv_2409_12867/Defs.lean`: Core geometric, algebraic, and analytic definitions (§2.1–§2.5), Example 2.2, and Facts 1.1, 1.2, and 2.8.
- `Papers/arxiv_2409_12867/ZariskiDensity.lean`: Theorem 1.3 (`theorem_1_3_conj_inv`, `theorem_1_3_star`), coordinate-projection Zariski density (`dense_in_variety_of_proj_zariskiDense`), and algebraicity of analytic maps with graph in a variety (`isAlgebraicMap_of_graph_subset`).
- `Papers/arxiv_2409_12867/DimensionDichotomy.lean`: Irredundant irreducible decomposition of complex affine varieties, real dimension upper bound (`realDim_unitTorus_inter_le_complexDim`), Corollary 1.4 (`corollary_1_4`), $\dim_{\mathbb{R}} V = 2 \dim_{\mathbb{C}} V$ (`realDim_complexToReal_eq_two_mul_complexDim`), dominant-projection characterization of complex dimension (`complexDim_eq_iSup_dominantProj`), and the §2.3 unit-circle examples.
- `Papers/arxiv_2409_12867/InvolutionOddDegree.lean`: Proposition 1.5 (`proposition_1_5_part1`, `proposition_1_5_part2`, and counterexamples), Remark 3.4 real-root / odd-degree analogy, and §5 Exercises 2, 4 (Remark 3.1), and 5.
- `Papers/arxiv_2409_12867/AnalyticAndAlgebraicMaps.lean`: Analytic identity principle from $\mathbb{S}_1^n$ (§5 Exercise 6: `analyticOnNhd_eqOn_zero_of_unitTorus`), Lemma 3.2 (`lemma_3_3_part1`, `lemma_3_3_part2`), and §5 Exercise 7 (`exercise_5_7_part1`, `exercise_5_7_part2`).
- `Papers/arxiv_2409_12867/RationalMaps.lean`: Laurent polynomial ring UFD structure (`laurent_uniqueFactorizationMonoid`), Proposition 1.6 (`prop_1_6_part1_conj_num`, `prop_1_6_part1_conj_den`, `prop_1_6_part2`, `prop_1_6_part2_laurent`, `prop_1_6_univariate`, and univariate counterexample), and §5 Exercise 3 (`exercise_5_3`).
- `Papers/arxiv_2409_12867/MeromorphicUnitCircle.lean`: Finite Blaschke product classification on the closed unit disc (§5 Exercise 8: `exercise_5_8_analytic`, `exercise_5_8_meromorphic`) and essential singularity construction on $\mathbb{C}^\times$ (§5 Exercise 9: `exercise_5_9`).
- `Papers/arxiv_2409_12867/SimpleCurvesAndExercises.lean`: Section 4 analysis of one-term, two-term, linear three-term (Figure 1 circle-intersection trichotomy and inner-circle counterexamples), and general three-term equations on $\mathbb{S}_1^2$, plus §5 Exercises 1 and 10 (`exercise_5_1`, `exercise_5_10`, `exercise_5_10_finTwo`).
- `Papers/arxiv_2409_12867/SharpnessAndExamples.lean`: Section 1 motivating examples, Theorem 1.3 unmodified counterexample (`thm_1_3_unrepaired_counterexample`), Proposition 1.5 Zariski-closure and literal variants, Fact 1.1 converse, Definition 2.4 existence theorems, and Examples 2.5, 2.6, and 2.7.
- `Papers/arxiv_2409_12867/LocalTorusDensity.lean`: Proposition 3.3 geometric local torus-lifting equivalences (`proposition_3_5_castLE`, `proposition_3_5_castLE_sumSq`, `proposition_3_5_coordFree`), reducible-curve counterexample (`prop_3_5_reducible_unrepaired_counterexample`), and irredundant-component characterization (`proposition_3_5_reducible_components`).
- `Papers/arxiv_2409_12867/RCFSentence.lean`: Concrete $\mathbb{Q}(i)$ polynomial syntax (`QIPoly`, `varietyOfQISystem`) and fixed-component first-order real-closed-field sentences (`zariskiDenseRCFSentence`, `zariskiDenseRCFSentenceCoordFree`, `zariskiDenseRCFSentenceComponents`) with semantic equivalence over $\mathbb{R}$.
- `Papers/arxiv_2409_12867/BirationalWitness.lean`: Birational hypersurface parametrization of irreducible complex varieties (`exists_birational_hypersurface_of_irreducible`, `birational_hypersurface_irreducible_dim`, `localTorusDensitySumSqCond_of_dominant`).
- `Papers/arxiv_2409_12867/GeneralRCFSentenceDefs.lean`: Concrete first-order `RCF` witness sentences `negWitnessSentence` and `posWitnessSentence` over exponent boxes `expsBox` / `expsBoxTU` for arbitrary $\mathbb{Q}(i)$-polynomial systems.
- `Papers/arxiv_2409_12867/GeneralRCFRealize.lean`: Semantic realization lemmas over $\mathbb{R}$ for the general `RCF` witness terms and bounded formulas.
- `Papers/arxiv_2409_12867/GeneralRCFSentenceComp.lean`: Semantic realization equivalence for single-component validity formulas (`realize_compValidFormula`).
- `Papers/arxiv_2409_12867/GeneralRCFSentence.lean`: Unrestricted completeness and soundness equivalences for `negWitnessSentence` (`exists_negWitnessSentence_iff`) and `posWitnessSentence` (`exists_posWitnessSentence_iff`).
- `Papers/arxiv_2409_12867/GeneralRCFEncodeBase.lean`: Primitive-recursive base Gödel-code constructors and subterm/subformula encodings for general `RCF` witness sentences.
- `Papers/arxiv_2409_12867/GeneralRCFEncode.lean`: Primitive-recursive Gödel encodings for `negWitnessSentence` (`primrec_encode_negWitnessSentence`) and `posWitnessSentence` (`primrec_encode_posWitnessSentence`).
- `Papers/arxiv_2409_12867/Decidability.lean`: Primitive-recursive Gödel encoding and Tarski RCF algorithmic decidability (`exists_computable_decider_zariskiDenseIn_irreducible`, `exists_computable_decider_zariskiDenseIn_components`), culminating in the unrestricted general decision procedure (`rePred_negWitness`, `rePred_posWitness`, `computablePred_zariskiDenseIn`, `exists_computable_decider_zariskiDenseIn`).

## Paper-to-Lean Correspondence

| Paper item (`tori.tex`) | Lean declaration(s) in `namespace Papers.arxiv_2409_12867` |
|:--- |:--- |
| §1 Examples (`tori.tex:198, 208`) | `example_1_binomial_curve`, `example_1_line_z_add_w_eq_two`, `example_1_surface_xy_add_z_eq_two` |
| Fact 1.1 (`tori.tex:200-206`) | `fact_iharaSerreTate`, `fact_iharaSerreTate_reverse`, `fact_iharaSerreTate_iff` |
| Fact 1.2 (`tori.tex:210-212`) | `fact_maninMumford`, `fact_maninMumford_zeroLocus` |
| Theorem 1.3 (`tori.tex:233-240, 418-425`) | `theorem_1_3_conj_inv`, `theorem_1_3_star`, `isAlgebraicMap_of_graph_subset`, `thm_1_3_unrepaired_counterexample` |
| Corollary 1.4 (`tori.tex:246-249`) | `corollary_1_4`, `realDim_unitTorus_inter_le_complexDim` |
| Proposition 1.5 (`tori.tex:264-271, 462-469`) | `proposition_1_5_part1`, `proposition_1_5_part1_zariskiClosure`, `proposition_1_5_part2`, `proposition_1_5_part2_literal_star`, `proposition_1_5_part2_literal_conj_inv`, `prop_1_5_part1_unrepaired_counterexample`, `prop_1_5_part2_unrepaired_counterexample` |
| Proposition 1.6 (`tori.tex:277-282, 505-510`) | `prop_1_6_part1_conj_num`, `prop_1_6_part1_conj_den`, `prop_1_6_part2`, `prop_1_6_part2_laurent`, `prop_1_6_univariate`, `prop_1_6_univariate_unrepaired_counterexample` |
| §2.1 Notation (`tori.tex:291-313`) | `unitCircle`, `unitTorus`, `nonzeroTorus`, `conjTuple`, `invTuple`, `starTuple`, `conjSet`, `invSet`, `starSet`, `monomialTuple`, `conjFn`, `conjMvPoly`, `coordProj` |
| Definition 2.1 (`tori.tex:317-329`) | `IsAlgebraicVariety`, `IsIrreducibleVariety`, `ZariskiDenseIn`, `zariskiDenseIn_univ_of_infinite_finOne` |
| Example 2.2 (`tori.tex:331-333`) | `unitTorus_zariskiDense_univ` |
| Definition 2.3 & §2.3 (`tori.tex:338-350`) | `complexDim`, `complexToReal`, `realDim`, `complexDim_eq_iSup_dominantProj`, `realDim_complexToReal_eq_two_mul_complexDim`, `realDim_unitTorus_one_eq_one`, `not_isAlgebraicVariety_unitTorus_one` |
| Definition 2.4 (`tori.tex:354-362`) | `IsDominantProj`, `projDegree`, `exists_dominantProj_of_complexDim`, `exists_zariskiClosed_fiber_ncard_eq_projDegree` |
| Examples 2.5 & 2.6 (`tori.tex:364-378`) | `example_2_5_parabola`, `example_2_10_parabola_monodromy` |
| Example 2.7 (`tori.tex:380-382`) | `example_2_7_cubic_curve` |
| Fact 2.8 & §2.5 (`tori.tex:390-395`) | `fact_algMaps`, `fact_algMaps_first`, `IsAlgebraicHolomorphic`, `IsAlgebraicMap` |
| Remark 3.1 (`tori.tex:451-453`) | `exercise_5_4` |
| Lemma 3.2 (`tori.tex:482-484`) | `lemma_3_3_part1`, `lemma_3_3_part2` |
| Proposition 3.3 (`tori.tex:545-556`) | `proposition_3_5_castLE`, `proposition_3_5_coordFree`, `proposition_3_5_reducible_components`, `prop_3_5_reducible_unrepaired_counterexample`, `real_realize_zariskiDenseRCFSentence_iff`, `real_realize_zariskiDenseRCFSentenceCoordFree_iff`, `real_realize_zariskiDenseRCFSentenceComponents_iff`, `exists_negWitnessSentence_iff`, `exists_posWitnessSentence_iff`, `computablePred_zariskiDenseRCFSentence`, `computablePred_zariskiDenseRCFSentenceCoordFree`, `computablePred_zariskiDenseRCFSentenceComponents`, `exists_computable_decider_zariskiDenseIn_irreducible`, `exists_computable_decider_zariskiDenseIn_components`, `rePred_negWitness`, `rePred_posWitness`, `computablePred_zariskiDenseIn`, `exists_computable_decider_zariskiDenseIn` |
| Remark 3.4 (`tori.tex:560-562`) | `odd_natDegree_exists_real_root`, `even_natDegree_no_real_root_witness`, `even_deg_star_invariant_empty_unitTorus_witness` |
| §4 Simple cases & Figure 1 (`tori.tex:567-635`) | `one_term_unitTorus_empty`, `two_term_unitTorus_nonempty_iff`, `two_term_unitTorus_fiber_ncard`, `linear_three_term_circle_equiv`, `linear_three_term_ncard_zero`, `linear_three_term_ncard_one`, `linear_three_term_ncard_two`, `linear_three_term_finite`, `linear_three_term_unrepaired_counterexample_zero`, `linear_three_term_unrepaired_counterexample_one`, `general_three_term_reduction`, `general_three_term_finite_of_det_ne_zero`, `general_three_term_infinite_of_nonempty_of_det_eq_zero`, `general_three_term_det_eq_zero_empty_witness` |
| §5 Exercises 1–10 (`tori.tex:643-661`) | `exercise_5_1`, `exercise_5_2`, `exercise_5_3`, `exercise_5_4`, `exercise_5_5`, `analyticOnNhd_eqOn_zero_of_unitTorus`, `exercise_5_7_part1`, `exercise_5_7_part2`, `exercise_5_8_analytic`, `exercise_5_8_meromorphic`, `exercise_5_9`, `exercise_5_10`, `exercise_5_10_finTwo` |

## Formalization Conventions

- **Non-vanishing denominators for rational functions**: Because division in Lean is totalized (`z / 0 = 0`), hypotheses on rational maps $p / q$ mapping $\mathbb{S}_1^n$ into $\mathbb{S}_1$ explicitly guard points where the denominator $q$ does not vanish (`MvPolynomial.eval z q ≠ 0` or `Polynomial.eval z q ≠ 0`).
- **Domain connectedness for analytic continuation**: In Lemma 3.2 (`tori.tex:482-484`) and §5 Exercises 6–7 (`tori.tex:653-655`), open domains $U \subseteq \mathbb{C}^n$ (and $U \cap U^*$ where identity continuation is applied) carry standard preconnectedness hypotheses (`IsPreconnected U`), accompanied by disconnected-union sharpness witnesses (`exercise_5_6_unrepaired_counterexample`, `lem_3_3_part1_unrepaired_counterexample`, `lem_3_3_part2_unrepaired_counterexample`).
- **Effective presentation for algorithmic decidability**: Proposition 3.3 (`tori.tex:545-547`) asks for an algorithm deciding whether $V \cap \mathbb{S}_1^n$ is Zariski dense in $V$. To represent affine varieties as finite syntactic inputs to a computable procedure, `RCFSentence.lean` and `Decidability.lean` represent polynomial systems with coefficients in $\mathbb{Q}(i)$ (via `QIPoly` and `varietyOfQISystem`). The unrestricted procedure `exists_computable_decider_zariskiDenseIn` constructs a total computable Boolean decider `dec : ℕ × List QIPoly → Bool` given only `(n, P)` (without pre-supplied dimension, irreducibility, or component decomposition witnesses) by dovetailing positive birational-component witnesses (`posWitnessSentence`) and negative witness polynomials (`negWitnessSentence`) via Tarski RCF decidability and Post's theorem (`ComputablePred.computable_iff_re_compl_re'`).
