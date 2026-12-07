# Non-invertible quasihomogeneous singularities and their Landau–Ginzburg orbifolds

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Anton Rarovskii, *"Non-invertible quasihomogeneous singularities and their Landau-Ginzburg orbifolds"* (`arXiv:2405.17091v2`, 2025-07-18 revision).

## Formalization Notes

All references below are to the compiled source `main.tex` of Anton Rarovskii, *"Non-invertible quasihomogeneous singularities and their Landau-Ginzburg orbifolds"* (`arXiv:2405.17091v2`, 2025-07-18 revision). Each discrepancy below is repairable, verified by a concrete counterexample proved under standard Lean axioms, and paired with a sharp repaired theorem used throughout the downstream formalization.

### 1. Divisibility condition for three-variable AGV family $f_6$ (`main.tex:493`)

- **Source statement**: In Section 3.2 (following Theorem 10), the paper states for
  $$f_6 = x_1^{a_1}x_2 + x_2^{a_2}x_3 + x_3^{a_3}x_2 + \varepsilon_{1,3} x_1^{b_1} x_3^{b_3}$$
  the divisibility condition $(a_2 - 1)\cdot \gcd(a_1, a_3) \mid (a_1 - 1)$.
- **Counterexample**: Taking $(a_1, a_2, a_3) = (2, 3, 3)$ and $(b_1, b_3) = (2, 1)$ gives
  $$f = x_1^2 x_2 + x_2^3 x_3 + x_3^3 x_2 + x_1^2 x_3,$$
  which is quasihomogeneous with reduced weights $(3/8, 1/4, 1/4)$ (cleared weights $(3, 2, 2)$ of degree $8$), has no mixed quadratic terms, and defines an isolated singularity at the origin over every field of characteristic zero, whereas $(a_2 - 1)\gcd(a_1, a_3) = 2 \cdot 1 = 2 \nmid 1 = a_1 - 1$.
  - Formalized as `Papers.arxiv_2405_17091.agv_f6_weight_equation_and_divisibility_counterexample` (`ChoicePolynomials.lean`).
- **Repair**: The reduced weights of $f_6$ are $\bigl(\frac{a_3(a_2 - 1)}{a_1(a_2 a_3 - 1)}, \frac{a_3 - 1}{a_2 a_3 - 1}, \frac{a_2 - 1}{a_2 a_3 - 1}\bigr)$, so $b_1 q_1 + b_3 q_3 = 1$ is equivalent to $(a_2 - 1)(b_1 a_3 + b_3 a_1) = a_1(a_2 a_3 - 1)$, which yields the divisibility condition
  $$(a_2 - 1)\cdot \gcd(a_1, a_3) \mid a_1(a_3 - 1).$$
  - Formalized as `Papers.arxiv_2405_17091.agv_f6_rationalWeight_and_divisibility` (`ChoicePolynomials.lean`).

### 2. Admissible collection condition in Section 4 (`main.tex:683–689`, affecting Lemma 21 and Theorem 19)

- **Source statement**: Condition (2) of the Definition of an admissible collection $A_R$ (`main.tex:687`) requires that for every failing set $J \in F_R$, there exists $J_k \in A_R$ such that $J \setminus J_k$ is not failing (without requiring $J_k \subseteq J$). However, the proofs of Lemma 21 (`main.tex:720`) and Theorem 22 (`main.tex:781`) write $J = J_k \sqcup J_k^c$, i.e. $J_k \subseteq J$.
- **Counterexample**: For $\kappa(1) = \kappa(2) = \kappa(3) = \kappa(4) = 4$ and $f_\kappa = x_1^4 x_4 + x_2^4 x_4 + x_3^6 x_4 + x_4^4$ with weights $(3, 3, 2, 4)$ and degree $16$, the failing sets are precisely the subsets of $\{1, 2, 3\}$ of size $\ge 2$. The singleton collection $A_R = \{\{2, 3\}\}$ satisfies the literal condition (since $|J \setminus \{2, 3\}| \le 1$ for every failing set $J$) and admits the positive weight-$16$ multipower $x_2^4 x_3^2$. Nevertheless, $\{1, 2\}$ remains a failing set for $R' = R \cup (\mathbb{Z}_{\ge 0}^{\{2,3\}})_{16}$, contradicting Lemma 21, and $f_\kappa + \varepsilon x_2^4 x_3^2$ is degenerate at the origin for every $\varepsilon \in K$ over any algebraically closed field $K$, contradicting Theorem 19.
  - Formalized as `Papers.arxiv_2405_17091.literalAdmissibleCollection_counterexample_lemma_Rf` and `Papers.arxiv_2405_17091.literalAdmissibleCollection_counterexample_thm_kappaJ` (`FailingSets.lean`).
- **Repair**: Strengthen condition (2) to require that for every failing set $J \in F_R$, there exists $J_k \in A_R$ with $J_k \subseteq J$ (matching the paper's own proofs at `main.tex:720` and `main.tex:781`). Under this definition (`Papers.arxiv_2405_17091.IsAdmissibleCollection`), both Lemma 21 (`not_isFailingSet_union_of_isAdmissibleCollection`, `satisfiesC1_union_weightedLattice_of_isAdmissibleCollection`) and Theorem 19 (`exists_admissible_fAdd_isNonDegenerateAtOrigin`) hold in full generality.

### 3. Loop-only vertex index set in Theorem 22 (`main.tex:737, 770–772`)

- **Source statement**: Section 5 restricts the index $m$ in $A_R = \bigcup_{m=1}^n A^m$ to vertices on the loop $\{1, \dots, n\}$ and states in Theorem 22 that $A_R$ is an admissible collection for $R = \mathrm{supp}(f_\kappa)$ for any loop-with-branches graph $\Gamma_\kappa$.
- **Counterexample**: Consider the four-vertex loop-with-branches graph $\kappa$ with edges $1 \to 3$, $2 \to 3$, $3 \to 4$ and fixed point $\kappa(4) = 4$ (0-indexed `![2, 2, 3, 3]`, exponents $(2, 2, 2, 2)$). Two branches merge at the non-loop vertex $3$, while the unique loop vertex $4$ has only a single incoming arrow ($3 \to 4$). Consequently, the loop-only union is empty ($\bigcup_{m \in \mathrm{loop}} A^m = \emptyset$), yet $\{1, 2\}$ is a failing set, so the loop-only collection is not admissible under either the repaired or the literal definition.
  - Formalized as `Papers.arxiv_2405_17091.not_isAdmissibleCollection_loopOnly_counterexample` (`FailingSets.lean`).
- **Repair**: Two sharp repairs are formalized in `FailingSets.lean`:
  1. **General graphs**: Take the union over all vertices $m \in \{1, \dots, N\}$, i.e. `allVertexAdmissibleCollection κ`, which is unconditionally admissible for any choice map $\kappa$ (`isAdmissibleCollection_allVertexAdmissibleCollection`, `exists_loopWithBranches_fAdd_isNonDegenerateAtOrigin`).
  2. **Unbranched trees on the loop**: Retain the loop-only collection `loopOnlyAdmissibleCollection κ` under the additional hypothesis that every non-periodic (branch) vertex has in-degree $\le 1$ (`isAdmissibleCollection_loopOnlyAdmissibleCollection_of_nonPeriodic_inDegree_le_one`, `exists_loopOnly_fAdd_isNonDegenerateAtOrigin`).

### 4. Typographical error in the glued polynomial of the Section 6.2 Example (`main.tex:875`)

- **Source statement**: Starting from $f = x_1^3 + x_2^4 x_1 + x_3^8 x_1 + x_2^4 x_3^4 + x_4^2$ with $g(x_1, x_2, x_3, x_4) = (x_1, -x_2, x_3, -x_4)$, `main.tex:875` prints $\bar{f} = x_1^3 + x_2^2 x_1 + x_3^8 x_1 + x_2^2 x_3^4 + x_4^2 x_3$ with $\bar{f}_{\mathrm{add}} = x_2^2 x_4^4$ and reduced weights $(1/3, 1/3, 1/12, 1/3)$, whereas the accompanying quiver diagram at `main.tex:876–884` draws the arrow $4 \to 2$.
- **Counterexample**: The literal printed polynomial with $+ x_4^2 x_3$ is not quasihomogeneous for any positive-degree weight tuple $(v, d)$ having reduced weights $(1/3, 1/3, 1/12, 1/3)$, because the term $x_4^2 x_3$ has reduced weight $2 \cdot \frac{1}{3} + \frac{1}{12} = \frac{3}{4} \neq 1$ (likewise, $x_2^2 x_4^4$ has reduced weight $2 \neq 1$).
  - Formalized as `Papers.arxiv_2405_17091.example865_paper_typo_not_weightedHomogeneous` (`IteratedGluing.lean`).
- **Repair**: Replacing $+ x_4^2 x_3$ with $+ x_4^2 x_2$ (and $\bar{f}_{\mathrm{add}} = x_2^2 x_3^4$, matching the diagram at `main.tex:876–884` and Theorem 26) produces the non-degenerate quasihomogeneous polynomial $\bar{f} = x_1^3 + x_2^2 x_1 + x_3^8 x_1 + x_2^2 x_3^4 + x_4^2 x_2$ with reduced weights $(1/3, 1/3, 1/12, 1/3)$ and the claimed $\mathbb{Z}/2\mathbb{Z}$ orbifold equivalence (`Papers.arxiv_2405_17091.example865Glued`, `example865_orbifold_equivalence`).

## Source & Attribution

- **Title**: *Non-invertible quasihomogeneous singularities and their Landau-Ginzburg orbifolds*
- **Author(s)**: Anton Rarovskii
- **Copyright**: Copyright © 2025 Anton Rarovskii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.17091 (`arXiv:2405.17091v2`); arXiv math.AG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, examples, lemmas, propositions, theorems, and corollaries of the paper are formalized in `namespace Papers.arxiv_2405_17091`.

- **Repaired source discrepancies**: Four minor mathematical discrepancies in the source preprint (the divisibility formula for AGV family $f_6$, the $J \setminus J_k$ admissibility clause in Section 4, the loop-only vertex range in Theorem 22, and the typo $x_4^2 x_3$ in the Section 6.2 example) are resolved with explicit counterexamples under standard Lean axioms and sharp repairs covering all downstream results; see `## Formalization Notes`.

## Module Map

| Module | Paper Section(s) | Main Formalized Results |
|---|---|---|
| `QuasihomogeneousBasics.lean` | §§2, 3.1 | Weighted homogeneity, Milnor/Jacobian algebra, `hasFiniteMilnorNumber_iff_isNonDegenerateAtOrigin`, `IsInvertibleSingularity`, `maximalDiagSymmetryGroup`, Ebeling–Takahashi Prop. 5 (`nonDegenerate_fixedLocus_of_mem_maximalDiagSymmetryGroup`), Hertling–Kurbel Lemma 2.1 (`hk_lemma_tfae`) and Theorem 8 (`hk_thm_NDcy_necessity`, `hk_thm_NDcy_equivalence`, `hk_thm_NDcy_fullSupport`) |
| `ChoiceGraphs.lean` | §3.2 | Choice maps and graph types (`SameGraphType`, `SameComponent`, `IsPeriodic`, `IsLoopWithBranches`), Hertling–Kurbel Lemma 3.1 (`component_loop_with_branches_decomposition`), vertex gluing (`gluePoint`, `gluePoints`, `example576_gluing`), and AGV 3-variable 7-type classification (`agv_classification_fin3`, `existsUnique_agvCanonicalMap`) |
| `ChoicePolynomials.lean` | §3.2 | Choice polynomials (`choicePoly`, `unitChoicePoly`), Proposition 12 (`exists_rescale_choicePoly_eq_unitChoicePoly`), exponent matrices and reduced weights $q_i \le 1/2$, Hertling–Kurbel Lemma 3.5 (`isInvertibleSingularity_iff_exists_choicePoly`), AGV families $f_3$ & $f_6$ (`agv_f3_rationalWeight_and_divisibility`, `agv_f6_rationalWeight_and_divisibility`, `agv_f6_weight_equation_and_divisibility_counterexample`) |
| `FailingSets.lean` | §§4, 5 | Failing sets `(NC1)` (`IsFailingSet`), Section 4 Proposition (`not_pair_subset_of_isFailingSet_choiceSupport`), Example 17 (`exampleEaF_failingSets`) and Example 20 (`isNonDegenerateAtOrigin_example700Poly`), repaired admissible collections (`IsAdmissibleCollection`), Lemma 21 (`not_isFailingSet_union_of_isAdmissibleCollection`), Theorem 19 (`exists_admissible_fAdd_isNonDegenerateAtOrigin`), Theorem 22 (`isAdmissibleCollection_allVertexAdmissibleCollection`, `isAdmissibleCollection_loopOnlyAdmissibleCollection_of_nonPeriodic_inDegree_le_one`), Corollary 23 & Example 24 (`isNonDegenerateAtOrigin_example790Poly`), plus counterexamples to the literal Section 4 and Section 5 statements |
| `OrbifoldEquivalence.lean` | §§6, 7 | Theorem 25 (`crepant_orbifold_equivalence`, `a1_crepant_orbifold_equivalence`), $\mathbb{Z}/2\mathbb{Z}$ leaf-and-isolated-vertex setup (`preGluedPoly`, `gluedPoly`, `leafQuadSignAction`, `leafQuadFan`), Proposition 28 on weights (`glued_reducedWeights`, `isWeightedHomogeneous_gluedPoly`), Corollary 29 (`gluedPoly_graph_correspondence`), Proposition 30 on critical points (`chartPullback_one_no_critical_points`, `isNonDegenerateAtOrigin_gluedPoly`), and Theorem 26 (`orbifold_equivalence_gluedPoly`) |
| `MultiLeafFan.lean` | §7 | Direct $(\mathbb{Z}/2\mathbb{Z})^k$ sign action (`multiLeafQuadSignAction`), $2^k$-chart projective crepant toric fan (`multiLeafQuadFan`), simultaneous halving (`multiHalveCoord`), chart `0` pullback, and nonzero-chart smoothness (`chartPullback_nonzero_multiLeafQuadFan_no_critical_points`) |
| `IteratedGluing.lean` | §§6.2, 7 | Remark 31 on iterated $(\mathbb{Z}/2\mathbb{Z})^k$ gluing (`iterated_gluing_orbifold_equivalence`, giving both the step-by-step chain and the composed $(\mathbb{Z}/2\mathbb{Z})^k$ equivalence), Example 27 (`example865_orbifold_equivalence`), and verification of the printed typo (`example865_paper_typo_not_weightedHomogeneous`) |
| `DifferenceClifford.lean` | §8 | Difference derivatives (`diffDeriv`, `diffDeriv_identity`), Shklyarov Hessian coefficients (`shklyarovHessianCoeff`), Clifford algebra `Cl_n` (`cliffordQuad`, `cliffordTheta`, `cliffordDTheta`), Fock representation (`cliffordFockAction`, `cliffordFockQuotientEquiv`), and contraction map `Υ` (`shklyarovUpsilon`) |
| `ShklyarovConstants.lean` | §8 | Fixed/non-fixed loci (`fixedSet`, `nonFixedSet`), `shklyarovH`, `shklyarovHTwist`, `floorMap`, structure constants `shklyarovSigma`, and the $\mathbb{Z}/2\mathbb{Z}$ evaluation `shklyarovSigma_z2_self` |
| `OrbifoldJacobian.lean` | §8 | Shklyarov $\mathbb{Z}/2\mathbb{Z}$ orbifold Jacobian algebra `OrbifoldJacobianZ2`, group action `orbifoldAction`, and invariant subalgebra `OrbifoldJacobianInv` |
| `OrbifoldJacobianHom.lean` | §8 | Coordinate halving/doubling (`halveEvenVar`, `doubleVar`) and algebra homomorphism `orbifoldJacobianHom` |
| `OrbifoldJacobianIso.lean` | §8 | Proposition 34 (`orbifoldJacobianIso`, `gluedPolyOrbifoldJacobianIso`), explicit generator formulas (`orbifoldJacobianIso_X_of_ne`, `orbifoldJacobianIso_X_left`, `orbifoldJacobianIso_X_right`, `orbifoldJacobianIso_xiG_sq`), and a non-trivial four-variable complex witness (`example_glued_orbifoldJacobianIso`) |

## Supporting Reusable Library Modules

Two paper-independent modules were added to `PaperLib/`:

- `PaperLib.AlgebraicGeometry.Singularity.QuasihomogeneousNonDegeneracy` — origin non-degeneracy of multivariate polynomials, diagonal rescaling invariance, Ebeling–Takahashi fixed-locus preservation, and the Hertling–Kurbel / Saito / Shcherbak / Kreuzer–Skarke combinatorial equivalence and Zariski-generic sufficiency criterion (proved completely under standard Lean axioms).
- `PaperLib.RingTheory.MatrixFactorization.EquivariantOrbifold` — semilinear $G$-equivariant matrix factorizations, equivariant homotopy categories, projective crepant toric fans and chart pullbacks, the two-chart $A_1$ crepant toric fan, the Baranovsky–Pecharich / Ionov crepant orbifold equivalence megatheorem, and unconditional base-case and sharpness theorems.
