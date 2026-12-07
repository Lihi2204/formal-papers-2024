# A Higher-Order Generalization of Group Theory (`arXiv:2407.07815v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Balázs Szegedy**, *"A higher-order generalization of group theory"*, `arXiv:2407.07815v1` (2024-07-10), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations specific to this paper live in `namespace Papers.arxiv_2407_07815` and are re-exported by `Papers/arxiv_2407_07815.lean`.

## Source & Attribution

- **Title**: *A higher-order generalization of group theory*
- **Author(s)**: Balazs Szegedy
- **Copyright**: Copyright © 2024 Balazs Szegedy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.07815 (`arXiv:2407.07815v1`, 2024-07-10); arXiv `math.GR` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, lemmas, propositions, corollaries, and theorems in Sections 1–15 of `arXiv:2407.07815v1` under standard Lean axioms (with zero external axiom pillars or conditional conjecture hypotheses):

1. **Affine homomorphisms, non-commutative cubes, and Haar cube distributions (Sections 2–4)**:
   - Characterization of affine group homomorphisms $f : G \to H$ via left/right translates of homomorphisms and quadruple preservation $ab^{-1}cd^{-1} = 1 \implies f(a)f(b)^{-1}f(c)f(d)^{-1} = 1$, freeness of pointed generators $\{1\} \cup S$ in free groups $F_S$, and quotient lifting.
   - Equivalence of simple cubes $v \mapsto a_0 \prod_{i=1}^k a_i^{v_i}$, pullbacks along the fundamental cube $\tau_k : \{0,1\}^k \to F_k$, and general cubes $v \mapsto \prod_{i=1}^k a_{i, v_i}$ for $k \ge 1$.
   - Uniqueness of left- and right-invariant Haar probability measure (`TauCeti.haarProb G`) on compact topological groups, preservation of joint independence under conjugation by an independent Haar-uniform element (under `[MeasurableMul₂ G]`), and equality of the random simple and general cube distributions $\nu_{G,k} = \nu'_{G,k}$ ($k \ge 1$).
2. **Non-commutative Gowers uniformity norms (Section 5)**:
   - Cubic products $(\mathcal{F})_{U_n}$, face projection operators $Q_{i,j}$, positivity of face-symmetrized products, and the non-commutative Gowers–Cauchy–Schwarz inequality $|(\mathcal{F})_{U_n}| \le \prod_{v \in \{0,1\}^n} \|f_v\|_{U_n}$ (assuming `[MeasurableMul₂ G]` for product-measure integration on $G$).
   - Seminorm properties and monotonicity $\|f\|_{U_{n-1}} \le \|f\|_{U_n}$, correlation convolution $f \star g$, the identity $\|f\|_{U_2} = \|f \star f\|_2^{1/2}$, non-degeneracy $\|f\|_{U_n} = 0 \iff f = 0$ a.e. for $n \ge 2$, and the normed complex vector space structure `WithNoncommGowersNorm G n` on $L^\infty(G)$.
3. **Cube morphisms, nilspaces, groupspaces, and classifications (Sections 6–10 & 13)**:
   - Nilspace and groupspace cube morphism categories $\mathcal{N}$ and $\mathcal{G}$, dependency indices $\gamma_\phi$, transitive reflection action of $R_n \simeq (\mathbb{Z}/2\mathbb{Z})^n$, and characterizations via affine homomorphisms $\mathbb{Z}^n \to \mathbb{Z}^m$ and $F_n \to F_m$.
   - Axioms for nilspaces and groupspaces, $k$-step uniqueness, $k$-ergodicity, downward/upward determination from $C^{k+1}(X)$, morphisms, isomorphisms, and compact groupspaces.
   - Classification of $1$-step groupspaces up to isomorphism as degree-one structures $\mathcal{D}_1(G)$ on arbitrary (possibly non-commutative) groups $G$.
   - Higher-degree nilspace structures $\mathcal{D}_k(A)$ on abelian groups $A$ ($k \ge 1$) via equality of the generated and kernel cube subgroups $V(A, n, k) = V'(A, n, k)$, together with the polynomial characterization of continuous morphisms $\mathcal{D}_1(\mathbb{R}) \to \mathcal{D}_k(\mathbb{R})$.
   - Central extension cube structures $\mathcal{H}_{Z,k}(G)$ ($Z \le Z(G)$, $k \ge 1$) providing $k$-step groupspaces that are not nilspaces, instantiated explicitly on $\mathrm{Perm}(\mathrm{Fin}\ 3) \times \mathrm{Multiplicative}(\mathrm{ZMod}\ 2)$.
4. **Simplicial gluing, cube composition, characteristic factors, and iterated principal bundles (Sections 11–12 & 14–15)**:
   - Simplicial sets, simplicial gluing, the ordered three-cube construction $(T_n, \mathrm{fold}_n, \mathrm{flat}_n, \alpha_n)$, cube composition $\boxplus_i$, and face equivalence relations $\thickapprox_i$.
   - Classification of $k$-step, $k$-ergodic groupspaces for $k \ge 2$ as $\mathcal{D}_k(A)$ for an abelian group $A$, proved via the Eckmann–Hilton interchange argument on $C^k(X) / {\thickapprox_i}$.
   - Higher-order congruence relations $\sim_i$, characteristic factors $X_i = X / {\sim_i}$ (proved for all groupspaces as well as nilspaces), universal property as the largest $i$-step factor, and the coherent projection tower $\pi_{j,k} \circ \pi_{i,j} = \pi_{i,k}$.
   - Fibers of $k$-step groupspaces over $X_{k-1}$, the fiber isomorphism theorem ($k \ge 2$), canonical structure groups $G_k$ ($k \ge 1$), and the canonical basepoint-independent principal bundle action of $G_k$ on $k$-step groupspaces ($k \ge 2$).

### Routine Formalization Conventions

- **Natural-number indexing (`ℕ` starting at `0`)**: Where the paper writes $\mathbb{N} = \{1, 2, \dots\}$ (e.g., equivalence of simple and general cubes and random cube measures for $k \ge 1$, $\mathcal{D}_k(A)$ and $\mathcal{H}_{Z,k}(G)$ for $k \ge 1$, and $\sim_{k-1}$-fibers of $k$-step groupspaces for $k \ge 1$), Lean's `0`-based `ℕ` uses explicit positivity bounds (`0 < k` or `1 ≤ k`), while hypercube coordinates $[n]$ are indexed by `Fin n` (`0`-based, so the paper's $\thickapprox_1$ and $e^{k+1}_{1,\bullet}$ correspond to index `0 : Fin (k + 1)`).
- **Product-Borel measurability on compact groups**: Integration against product Haar probability measures on $G^m$ assumes `[MeasurableMul₂ G]` so multiplication $G \times G \to G$ is measurable with respect to the product Borel $\sigma$-algebra (synthesized automatically in Lean whenever $G$ is second-countable or countable).

## Section-to-Module Mapping

| Paper section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sections 2, 3, and 4 (algebraic) | `Papers/arxiv_2407_07815/AffineCubes.lean` | `Cube`, `cubeHeight`, `orderedProd`, `IsAffineGroupHom`, `isAffineGroupHom_iff_quadruple`, `freeGenPointedEquivAffine`, `exists_isAffineGroupHom_lift_quotient`, `fundamentalCube`, `IsSimpleCube`, `IsGeneralCube`, `isSimpleCube_iff_isGeneralCube` |
| Sections 2 and 4 (probabilistic) | `Papers/arxiv_2407_07815/HaarCubeMeasures.lean` | `eq_haarProb_of_isMulLeftInvariant_isProbabilityMeasure`, `eq_haarProb_of_isMulRightInvariant_isProbabilityMeasure`, `simpleCubeMeasure`, `generalCubeMeasure`, `iIndepFun_groupConj_snoc`, `simpleCubeMeasure_eq_generalCubeMeasure` |
| Section 5 (cubic products & Cauchy–Schwarz) | `Papers/arxiv_2407_07815/CubicProducts.lean` | `IsBoundedBorel`, `parityConj`, `cubicProd`, `noncommGowersNorm`, `faceSystemOp`, `cubicProd_faceSystemOp_re_nonneg`, `norm_cubicProd_le_faceSystemOp`, `norm_cubicProd_le_prod_noncommGowersNorm` |
| Section 5 (seminorms, $U_2$ & normed space) | `Papers/arxiv_2407_07815/GowersNorms.lean` | `noncommGowersNorm_add_le`, `noncommGowersNorm_pred_le`, `corrConv`, `noncommGowersNorm_two_eq_corrConv`, `noncommGowersNorm_two_eq_zero_iff`, `noncommGowersNorm_eq_zero_iff`, `WithNoncommGowersNorm` |
| Sections 6 and 7 | `Papers/arxiv_2407_07815/CubeMorphisms.lean` | `IsNilspaceCubeMorphism`, `IsGroupspaceCubeMorphism`, `cubeReflectGroupEquiv`, `isNilspaceCubeMorphism_iff_extends_intAffine`, `isGroupspaceCubeMorphism_iff_extends_freeGroupAffine`, `CubeStructure`, `IsGroupspace`, `IsNilspace`, `IsKStep`, `IsKErgodic`, `eq_of_isGroupspace_isKStep_of_cubes_succ_eq`, `GroupspaceIso`, `IsCompactGroupspace` |
| Section 8 | `Papers/arxiv_2407_07815/StepOneClassification.lean` | `degreeOneStruct`, `mem_degreeOneStruct_cubes_two_iff`, `isGroupspace_degreeOneStruct`, `isKStep_one_degreeOneStruct`, `groupOfStepOne`, `exists_group_iso_degreeOneStruct` |
| Section 9 | `Papers/arxiv_2407_07815/HigherDegreeAbelian.lean` | `alternatingCubeSum`, `genCubeSubgroup`, `kerCubeSubgroup`, `kerCubeSubgroup_eq_genCubeSubgroup`, `higherDegreeStruct`, `isNilspace_higherDegreeStruct`, `existsUnique_nilspace_cubes_succ_iff_alternatingCubeSum_eq_zero`, `continuous_and_isGroupspaceMorphism_higherDegreeStruct_real_iff`, `mulHigherDegreeStruct` |
| Section 10 | `Papers/arxiv_2407_07815/CentralExtensionExamples.lean` | `centralExtStruct`, `inv_mul_mem_degreeOneStruct_of_quotient_eq`, `isGroupspace_centralExtStruct`, `isKStep_centralExtStruct`, `not_isNilspace_exampleCentralExtStruct`, `exists_higherStep_nonNilspace_groupspace` |
| Sections 11 and 12 | `Papers/arxiv_2407_07815/GluingAndComposition.lean` | `IsSimplicialCubeSet`, `IsCubePreserving`, `IsGroupspace.exists_mem_cubes_extend_of_isCubePreserving`, `threeCubeSet`, `threeCubeFold`, `threeCubeFlat`, `threeCubeDiag`, `AreComposable`, `cubeCompose`, `FaceEquiv`, `FaceQuotient`, `classCompose` |
| Section 13 | `Papers/arxiv_2407_07815/ErgodicClassification.lean` | `pointCube`, `pointCubeEquiv`, `faceQuotientOp`, `eckmann_hilton_eq_and_comm_and_assoc`, `faceQuotientAddCommGroup`, `exists_addCommGroup_iso_higherDegreeStruct`, `nonempty_groupspaceIso_higherDegreeStruct_iff` |
| Section 14 | `Papers/arxiv_2407_07815/CharacteristicFactors.lean` | `pushforwardStruct`, `IsGroupspaceCongruence`, `StepRel`, `CharacteristicFactor`, `characteristicStruct`, `IsGroupspace.isGroupspace_characteristicStruct`, `IsGroupspace.isKStep_characteristicStruct`, `factorTransition`, `existsUnique_groupspaceMorphism_comp_factorProj`, `characteristicIsoOfIsKStep` |
| Section 15 | `Papers/arxiv_2407_07815/PrincipalBundles.lean` | `Fiber`, `fiberStruct`, `isGroupspace_fiberStruct`, `exists_fiber_cube_faceEquiv`, `nonempty_groupspaceIso_fiberStruct`, `StepStructureGroup`, `HigherStructureGroup`, `stepStructureVAdd`, `instAddActionStepStructureGroup`, `fiberAddTorsor`, `exampleCentralExtStruct_two_principalBundle_summary` |
