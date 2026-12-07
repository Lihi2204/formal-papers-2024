# The Geometry of Simplicial Distributions on Suspension Scenarios

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Aziz Kharoof, *The geometry of simplicial distributions on suspension scenarios* (`arXiv:2412.10963v1`).

## Source & Attribution

- **Title**: *The geometry of simplicial distributions on suspension scenarios*
- **Author(s)**: Aziz Kharoof
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2412.10963 (`arXiv:2412.10963v1`); arXiv quant-ph (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2412.10963v1` (latest version at the time of formalization), covering all definitions, lemmas, propositions, theorems, corollaries, examples, and remarks in the compiled text of `main.tex` (Introduction and Sections 2–5).
- **Carriers and assumptions**: Measurements and outcomes use `SSet.{0}`, `CategoryTheory.Limits.pushout`, `CategoryTheory.nerve`, `CategoryTheory.Codiscrete`, `CategoryTheory.SingleObj`, `SSet.join`, `CategoryTheory.SimplicialObject.decalage`, `Convexity.StdSimplex ℝ`, `Convexity.ConvexSpace ℝ`, and `Convexity.ConvexSpace.AffineMap ℝ`. Standing assumptions on modulus positivity (`[NeZero m]` or `2 ≤ m` for nontriviality of deterministic vertices) and connected measurement spaces (`IsConnectedSSet X`) are carried explicitly in theorem signatures.
- **Formalization notes**: None (`## Formalization Notes`).

## Module Map

All declarations reside in `namespace Papers.arxiv_2412_10963` and are exported via `Papers/arxiv_2412_10963.lean`.

### Section 2 — Simplicial Distributions, Contextuality, Convexity, and Monoid Structure
- `Papers/arxiv_2412_10963/Defs.lean`: Simplicial scenarios, distribution monad $D$ (`distFunctor`, `distUnit`, `distMul`), `sDist`, `detDist`, `deltaSSet`, `deltaZMod`, `sigmaSSet`, bundle scenarios `IsBundleScenario` / `sDistBundle` / `sSect`, push-forward maps, and `BellTerm` / `BellInequality`.
- `Papers/arxiv_2412_10963/Contextuality.lean`: $\Theta_{X,Y}$ (`thetaMap`), $\Theta_f$ (`thetaBundleMap`), `IsNoncontextual` / `IsContextual`, projection-bundle equivalence `sDistProjBundleEquiv`, `IsBellInequalitySystem`, extremal points `IsVertex`, support preorder `SupportLe`, `Vsupp`, `IsClosedVertexSet`, and line/connected/finitely-generated predicates.
- `Papers/arxiv_2412_10963/MonoidAndVertexUnion.lean`: Equivalence of line connectedness and finite generation with `SSet.IsConnected` and `SSet.Finite`, vertex support characterization on unions of subcomplexes (`isVertex_iff_unique_of_union`), convolution product `distConv` / `sDistMul`, average group `{avgElem m j}`, uniform distributions, and group action `sMapAct`.
- `Papers/arxiv_2412_10963/SimplicialLines.lean`: Simplicial lines $L^{(k)}$ (`lineSSet`) and cyclic measurement spaces $C_N$ (`cycleSSet`), vertex/edge constructors, hom classifications `lineDeltaHomEquiv` / `cycleDeltaHomEquiv`, and canonical monomorphisms.
- `Papers/arxiv_2412_10963/CHSHScenario.lean`: CHSH scenario $(C_4, \Delta_{\mathbb{Z}_2})$, non-signaling identities, the eight CHSH Bell inequalities `chshInequalities`, distributions $p_+, p_-$, and all eight PR boxes `prBoxFamily`.
- `Papers/arxiv_2412_10963/ExamplesCHSH.lean`: Fine's characterization (`isNoncontextual_chsh_iff`), completeness of the CHSH Bell inequality system (`isBellInequalitySystem_chsh`), and contextuality of PR boxes.

### Section 3 — Decomposition of the Event Space
- `Papers/arxiv_2412_10963/ConvexJoin.lean`: Pointed convex spaces `PointedConvex`, finite joins (coproducts in $\mathbf{Conv}$) `ConvexJoin`, vertex characterization (`isVertex_convexJoin_iff`), and the canonical equivalence `sigmaStdSimplexEquiv` ($D(\bigsqcup_i X_i) \cong \bigstar_i D(X_i)$).
- `Papers/arxiv_2412_10963/SummandMass.lean`: Subcomplex summands `IsSummand`, face/degeneracy invariance and constancy of summand mass over connected bases, normalized restrictions `bundleSummandRestrict` and `sDistSummandRestrict`, and compatibility with `sDistProjBundleEquiv`.
- `Papers/arxiv_2412_10963/EventSpaceDecomposition.lean`: Disjoint-union join equivalences `sDistBundleSigmaEquiv` and `sDistSigmaEquiv` over connected measurement spaces.
- `Papers/arxiv_2412_10963/EventSpaceContextuality.lean`: Disconnected $\Delta^0 \sqcup \Delta^0$ counterexample (`disconnectedCounterexample_not_surjective`), vertex decomposition (`isVertex_sDistBundle_sigma_iff`, `isVertex_sDist_sigma_iff`), section/hom join decompositions (`sSectSigmaEquiv`, `homSigmaEquiv`), naturality of $\Theta$, and componentwise noncontextuality (`isBundleNoncontextual_sigma_iff`, `isNoncontextual_sigma_iff`).

### Section 4 — Simplicial Distributions on Cone Scenarios
- `Papers/arxiv_2412_10963/DecalageCat.lean`: Categorical décalage `DecCat`, natural isomorphism $N \circ \mathrm{Dec}^0 \cong \mathrm{Dec}^0 \circ N$, groupoid hom cardinalities, codiscrete splitting $\mathrm{Dec}^0(\mathcal{C}_G) \cong \bigsqcup_{x \in G} \mathcal{C}_G$, and $\mathrm{Dec}^0(\Delta_{\mathbb{Z}_m}) \cong \bigsqcup_{a \in \mathbb{Z}_m} \Delta_{\mathbb{Z}_m}$.
- `Papers/arxiv_2412_10963/ConeBase.lean`: Cone simplicial set `coneSSet X` via `SSet.join Δ[0] X`, base inclusion `coneIncl`, functoriality `coneMap`, explicit simplex constructors, and `conePairMap`.
- `Papers/arxiv_2412_10963/ConeAdjunction.lean`: Degreewise cone decomposition `coneSimplexEquiv`, connectedness and finiteness of $CX$, and the connected cone–décalage adjunction `connectedConeHomEquiv`.
- `Papers/arxiv_2412_10963/ConeScenarios.lean`: Commutation `distDecalageIso`, naturality diagram for $\Theta_{CX, \Delta_{\mathbb{Z}_m}}$, cone join decomposition `coneSDistEquiv`, component embeddings `coneBeta`, and explicit weight/component formulas.
- `Papers/arxiv_2412_10963/ConeContextuality.lean`: Cone contextuality (`isNoncontextual_cone_iff`), cone vertex characterization (`isVertex_cone_iff`), and cone vertex-support decomposition (`vsupp_cone_eq`).
- `Papers/arxiv_2412_10963/ConeBellInequalities.lean`: Lifted Bell inequalities `coneBellInequality` (`isBellInequalitySystem_cone`) and the 16 explicit Bell inequalities `coneChshInequalities` on $(CC_4, \Delta_{\mathbb{Z}_2})$.

### Section 5 — Simplicial Distributions on Suspension Scenarios
- `Papers/arxiv_2412_10963/SuspensionBase.lean`: Suspension pushout `suspSSet X`, cone inclusions `suspInl` / `suspInr`, connectedness and finite generation, the commutative cube and front pullback square `suspSDist_isPullback` in $\mathbf{Conv}$, and unique coordinate decompositions `suspMk` / `suspMkComb`.
- `Papers/arxiv_2412_10963/SuspensionScenarios.lean`: Discrete conditional-product coupling lemma `exists_coupling_of_map_eq`, characterization of noncontextuality on $(\Sigma X, \Delta_{\mathbb{Z}_m})$ (`isNoncontextual_susp_iff`), and vertex uniqueness (`isVertex_susp_iff_cone_unique`).
- `Papers/arxiv_2412_10963/SuspensionDetVertices.lean`: Complete collections of deterministic distributions `IsCompleteDetCollectionWith` / `IsCompleteDetCollection`, odd-$m$ family `compDetCollectionExam`, uniqueness lemma `eq_uniform_of_iConvexComb_detDist_eq_sMapAct`, and contextual suspension vertices `suspDetVertex`.
- `Papers/arxiv_2412_10963/SuspensionDetExamples.lean`: CHSH contextual vertex `chshBarrettEq27` (Barrett et al. Eq. (27)), general $\Sigma L^{(3)}$ contextual vertex `suspLine3DetVertex`, closedness of `compDetCollectionExam` with odd $m \ge 3$ instantiation, and the non-closed $m = 2$ complete collection `nonClosedExamPhi`.
- `Papers/arxiv_2412_10963/SuspensionAvgVertices.lean`: Average group distributions `avgDist1` / `avgLineDist`, complete collections of average distributions `IsCompleteAvgCollection`, general $(m!)^2$-collection uniqueness lemma `eq_uniform_of_iConvexComb_avg_eq_sMapAct`, contextual suspension vertices `suspAvgVertex`, and CHSH contextual vertex `chshBarrettEq28` (Barrett et al. Eq. (28)).

## Verification

Verified with `lake build`, `lake exe runLinter --no-build`, `lake exe module-system 'Papers.arxiv_2412_10963'`, and `lake exe axioms --module 'Papers.arxiv_2412_10963'`.
