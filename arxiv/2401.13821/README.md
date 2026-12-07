# Formalization of arXiv:2401.13821v3 — *Homology generators and relations for the ordered configuration space of a star graph*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Notes on statement discrepancies encountered while formalizing Nicholas Wawrykow, *Homology
generators and relations for the ordered configuration space of a star graph* (`arXiv:2401.13821v3`,
*Transactions of the American Mathematical Society, Series B*, 2025, DOI `10.1090/btran/241`;
`RepStabStarGraphspostsubmissionfixes.tex`).

---

### 1. $3$-Torsion in $H_2(N(\mathcal{U}_{5, 5}); \mathbb{Z}) \cong H_2(\Delta_{5, 5}; \mathbb{Z})$ and Exactness of Degree-$5$ Integral Presentation at $k = 5$

1. **Source Location** (`arXiv:2401.13821v3`,
   `RepStabStarGraphspostsubmissionfixes.tex`, Section 6, Remark
   following Theorem 1.2, lines 1025–1028):
   - Line 1026: *"Similar arguments can be used to show that $H_1(F_\bullet(\Gamma_4))$ cannot be
     presented in degree $6$ and $H_1(F_\bullet(\Gamma_6))$ cannot be presented in degree $4$."*
     (Since Theorem 1.2 proves presentation **in** degrees $6$ and $4$ for $k = 4$ and $k = 6$,
     the intended sharper lower-bound exclusion is degree $5$ for $k = 4$ and degree $3$ for
     $k = 6$.)
   - Line 1028: *"Similar calculations show that $H_2(N(\mathcal{U}_{5, 5}); \mathbb{Z}/2\mathbb{Z})
     = 0$; since there is no reason to believe that this complex has torsion, this would imply that
     $H_1(F_\bullet(\Gamma_5))$ can be presented in degree $4$."*
2. **Mathematical Discussion**:
   The nerve $N(\mathcal{U}_{5, 5})$ is simplicially isomorphic to the $5 \times 5$ chessboard
   complex $\Delta_{5, 5}$ (`openCoverNerve_starConfigOpenCover_eq`). By a theorem of Shareshian
   and Wachs (*Torsion in the matching complex and chessboard complex*, *Topology* **46** (2007),
   Theorem 1.2), $\Delta_{5, 5}$ carries nontrivial $3$-torsion: although
   $H_2(\Delta_{5, 5}; \mathbb{Q}) = 0$ and $H_2(\Delta_{5, 5}; \mathbb{Z}/2\mathbb{Z}) = 0$, its
   second integral homology is
   $$H_2(\Delta_{5, 5}; \mathbb{Z}) \cong \mathbb{Z}/3\mathbb{Z} \neq 0, \qquad
     H_2(\Delta_{5, 5}; \mathbb{Z}/3\mathbb{Z}) \cong \mathbb{Z}/3\mathbb{Z} \neq 0.$$
   Concretely, the $8$-triangle octahedral $2$-cycle
   $$z = \sum_{(b_0, b_1, b_2) \in \{0, 1\}^3} (-1)^{b_0 + b_1 + b_2}\,
     [(0, b_0),\, (1, 2 + b_1),\, (2 + b_2, 4)]$$
   is an integral $2$-cycle on $\Delta_{5, 5}^{\mathrm{lex}}$ on which the
   $\mathrm{AGL}(1, 5)^2$-equivariant Vandermonde–determinant $\mathbb{Z}/3\mathbb{Z}$-cocycle
   evaluates to $2 \not\equiv 0 \pmod{3}$, while vanishing on the boundary of every $3$-simplex of
   $\Delta_{5, 5}^{\mathrm{lex}}$. Because
   $\ker(\mathrm{stepInsertQuotMap}_3) \cong H_2(|\Delta_{5, 5}|; R)$
   (`kerStepInsertQuotMapLinearEquiv`), $H_1(F_\bullet(\Gamma_5); \mathbb{Z})$ (with the paper's
   standing integral coefficients) cannot be presented in degree $\le 4$: its exact presentation
   degree over $\mathbb{Z}$ is $5 = \mathrm{starPresDeg}(5)$, showing that Theorem 1.2's upper
   bound $(6, 5, 4, 3)$ is exact over $\mathbb{Z}$ for every $k \ge 4$.
3. **Compiling Lean Counterexamples** (`Papers/arxiv_2401_13821/PresentationSharpness.lean`):
   - `Papers.arxiv_2401_13821.StarGraphConfig.not_isZero_singularHomology_two_chessboardComplex_five_five_zmod3`
     and
     `Papers.arxiv_2401_13821.StarGraphConfig.not_isZero_singularHomology_two_chessboardComplex_five_five_int`.
   - `Papers.arxiv_2401_13821.StarGraphConfig.not_starConfigHomologyOne_int_isPresentedInDegreeLE_four_of_five`
     and
     `Papers.arxiv_2401_13821.StarGraphConfig.not_starConfigHomologyOne_zmod3_isPresentedInDegreeLE_four_of_five`.
4. **Sharp Amended Statements** (`Papers/arxiv_2401_13821/PresentationSharpness.lean`):
   - `Papers.arxiv_2401_13821.StarGraphConfig.not_starConfigHomologyOne_int_isPresentedInDegreeLE_five_of_four`
     ($k = 4$, not presented in degree $\le 5$),
     `Papers.arxiv_2401_13821.StarGraphConfig.not_starConfigHomologyOne_int_isPresentedInDegreeLE_four_of_five`
     ($k = 5$, not presented in degree $\le 4$), and
     `Papers.arxiv_2401_13821.StarGraphConfig.not_starConfigHomologyOne_int_isPresentedInDegreeLE_three_of_six`
     ($k = 6$, not presented in degree $\le 3$).
   - `Papers.arxiv_2401_13821.StarGraphConfig.starConfigHomologyOne_int_isPresentedInDegreeLE_iff_all`:
     for every $k \ge 4$ and $m \in \mathbb{N}$,
     `(starConfigHomologyModule k ℤ 1).IsPresentedInDegreeLE m ↔ starPresDeg k ≤ m`.

## Source & Attribution

- **Title**: *Homology generators and relations for the ordered configuration space of a star graph*
- **Author(s)**: Nicholas Wawrykow
- **Copyright**: Copyright © 2025 Nicholas Wawrykow (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.13821 (`arXiv:2401.13821v3`); DOI: https://doi.org/10.1090/btran/241; *Transactions of the American Mathematical Society, Series B* (2025); staged TeX source: `RepStabStarGraphspostsubmissionfixes.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Entrypoint**: `Papers/arxiv_2401_13821.lean` (`Papers.arxiv_2401_13821`)
- **Scope**: Formalizes all definitions, intermediate lemmas, propositions, corollaries, and main theorems of `arXiv:2401.13821v3` on $\mathrm{FI}_{d,o}$-spaces and $\mathrm{FI}_{d,o}$-modules, ordered configuration spaces $F_n(\Gamma_k)$ of star graphs, Lütgehetmann's $1$-dimensional cube complex $K_n(\Gamma_k)$, the Čech–Mayer–Vietoris five-term exact sequence, chessboard nerve complexes $\Delta_{n+1, k}$, generation and presentation degree bounds (Theorems 1.1 and 1.2), exact sharpness over $\mathbb{Z}$ across all $k \ge 4$, non-finite presentability for $k = 3$ (Theorem 1.3), and non-Noetherianity of the twisted algebra $H_0(F_\bullet(\mathbb{R}); \mathbb{C})$ (Proposition 2.9). In Section 2, the recalled classical theorem of Church–Ellenberg–Farb and Miller–Wilson for connected non-compact manifolds of dimension at least $2$ (Theorem 2.2) is expository motivation contrasting manifolds of dimension $\ge 2$ with $1$-dimensional graphs and is not invoked in any proof; in Section 3, Lütgehetmann's equivariant deformation retraction (Theorem 3.1) and Ghrist's free-group fundamental group formula (Proposition 3.3) are proved directly from scratch for all star graphs $\Gamma_k$.

## Mathematical Overview

1. **Topological Configuration Spaces & Equivariant Deformation Retraction**:
   - Models the $k$-leaf star graph $\Gamma_k$ as the geometric realization `StarGraphSpace k` of the $1$-dimensional simplicial complex of `starSimpleGraph k`, and its ordered configuration spaces via `OrderedConfigurationSpace (StarGraphSpace k) (Fin n)` with genuine `singularHomologyFunctor` groups and `FundamentalGroup` isomorphisms.
   - Constructs Lütgehetmann's $1$-dimensional cube complex $K_n(\Gamma_k)$ (`starConfigGraph k n`) and proves the $S_n$-equivariant strong deformation retraction $F_n(\Gamma_k) \simeq |K_n(\Gamma_k)|$ (`starConfigDeformHomotopy`, `starConfigRetract_smul`), Ghrist's free-group rank formula $\pi_1(F_n(\Gamma_k)) \simeq F_Q$ (`starConfig_fundamentalGroup_mulEquiv_freeGroup`), and $H_i(F_n(\Gamma_k); R) = 0$ for $i \ge 2$.
2. **Čech–Mayer–Vietoris Exact Sequence & Chessboard Complex Bridge**:
   - Develops the general Čech–Mayer–Vietoris double complex, $E^2_{p, 0}$ nerve homology isomorphism, and $5$-term exact sequence for $H_1$ in `PaperLib.AlgebraicTopology.SpectralSequence.{DoubleComplex,MayerVietoris}`, and the homology theory of chessboard complexes $\Delta_{m, k}$ in `PaperLib.AlgebraicTopology.SimplicialComplex.{Chessboard,ChessboardHomology,ChessboardVanishing}`.
   - Identifies the nerve $N(\mathcal{U}_{n+1, k})$ of the good open cover of $F_{n+1}(\Gamma_k)$ with $\Delta_{n+1, k}$ (`openCoverNerve_starConfigOpenCover_eq`) and establishes the $\mathrm{FI}_{k,o}$ two-step presentation bridge $\ker(\mathrm{stepInsertQuotMap}_n) \simeq_R H_2(|\Delta_{n+2, k}|; R)$ (`kerStepInsertQuotMapLinearEquiv`).
3. **Main Theorems, Exact Presentation Sharpness, & Non-Noetherianity**:
   - **Theorem 1.1 (`rep_stability_for_star`)**: finite generation of $H_i(F_\bullet(\Gamma_k); R)$ in degree `starGenDeg k` ($4, 3, 2$ for $k = 3, 4, \ge 5$) when $i = 1$ and $0$ when $i \neq 1$, with iff optimality over $\mathbb{Z}$ (`starConfigHomologyModule_one_int_isGeneratedInDegreeLE_iff`).
   - **Theorem 1.2 & Exact Sharpness (`starConfigHomologyModule_one_isPresentedInDegreeLE`, `starConfigHomologyOne_int_isPresentedInDegreeLE_iff_all`)**: finite presentation in degree `starPresDeg k` ($6, 5, 4, 3$ for $k = 4, 5, 6, \ge 7$), together with explicit octahedral $2$-cycle / Vandermonde $2$-cocycle proofs showing that `starPresDeg k` is exact over $\mathbb{Z}$ for every $k \ge 4$.
   - **Theorem 1.3 (`not_isFinitelyPresented_starConfigHomologyModule_three`)**: non-finite presentability of $H_1(F_\bullet(\Gamma_3); \mathbb{Z})$ as an $\mathrm{FI}_{3,o}$-module via Schanuel presentation independence (`exists_finitePresentation_starConfigHomologyModule`) and non-finite generation of relation kernels (`not_ker_isFinitelyGenerated_starConfig_three`).
   - **Proposition 2.9 (`NonNoetherian.h0ConfigReal_not_isNoetherian`)**: non-Noetherianity of the twisted algebra $H_0(F_\bullet(\mathbb{R}); \mathbb{C})$ under topological concatenation.

## Reusable `PaperLib` Prerequisites

- `PaperLib/AlgebraicTopology/FundamentalGroup/Graph.lean`
- `PaperLib/AlgebraicTopology/SimplicialComplex/RegularNeighborhood.lean`
- `PaperLib/AlgebraicTopology/SimplicialComplex/Chessboard.lean`
- `PaperLib/AlgebraicTopology/SimplicialComplex/ChessboardHomology.lean`
- `PaperLib/AlgebraicTopology/SimplicialComplex/ChessboardVanishing.lean`
- `PaperLib/AlgebraicTopology/SpectralSequence/DoubleComplex.lean`
- `PaperLib/AlgebraicTopology/SpectralSequence/MayerVietoris.lean`
- `PaperLib/RepresentationTheory/RepresentationStability/FIOrdered.lean`
- `PaperLib/RepresentationTheory/RepresentationStability/FIOrderedModule.lean`
- `PaperLib/RepresentationTheory/RepresentationStability/FIOrderedPresentation.lean`

## Section-to-Module Correspondence

All declarations in `Papers/arxiv_2401_13821/` reside inside `namespace Papers.arxiv_2401_13821`:

| Paper Item (`RepStabStarGraphspostsubmissionfixes.tex`) | Primary Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Thm. 1.1 (representation stability for $\Gamma_k$) | `Papers/arxiv_2401_13821/MainTheorems.lean` | `StarGraphConfig.starGenDeg`, `StarGraphConfig.rep_stability_for_star`, `StarGraphConfig.starConfigHomologyModule_one_int_isGeneratedInDegreeLE_iff` |
| Thm. 1.2 & Remark (finite presentability for $k \ge 4$, lines 1024–1030) | `Papers/arxiv_2401_13821/{MainTheorems,PresentationSharpness}.lean` | `StarGraphConfig.starPresDeg`, `StarGraphConfig.starConfigHomologyModule_one_isPresentedInDegreeLE`, `StarGraphConfig.starConfigHomologyModule_one_isFinitelyPresented`, `StarGraphConfig.starConfigHomologyOne_int_isPresentedInDegreeLE_iff_all` |
| Thm. 1.3 (non-finite presentability for $k = 3$) | `Papers/arxiv_2401_13821/MainTheorems.lean` | `StarGraphConfig.not_isFinitelyPresented_starConfigHomologyModule_three` |
| Def. 2.3 & Prop. 2.4 ($\mathrm{FI}_{d,o}$ and insertion-map criterion) | `PaperLib/.../FIOrdered.lean` | `RepresentationStability.FIOrderedHom`, `RepresentationStability.FIOrderedHom.exists_eq_ofPerm_comp_insertStep_chain`, `RepresentationStability.FIOrderedSpace.ofInsertionMaps` |
| Lem. 2.5 & Cor. 2.6 ($F_\bullet(\Gamma_k)$ as an $\mathrm{FI}_{k,o}$-space and homology module) | `Papers/arxiv_2401_13821/{StarGraphConfig,StarGraphCover}.lean` | `StarGraphConfig.starConfigInsert`, `StarGraphConfig.starConfigFIOrderedSpace`, `StarGraphConfig.starConfigHomologyModule` |
| Prop. 2.7 (dimension of free $\mathrm{FI}_{d,o}$-modules) | `PaperLib/.../FIOrderedModule.lean` | `RepresentationStability.FIOrderedModule.finrank_freeMod`, `RepresentationStability.FIOrderedHom.card_fiOrderedHom` |
| Prop. 2.9 (non-Noetherianity of $H_0(F_\bullet(\mathbb{R}); \mathbb{C})$) | `Papers/arxiv_2401_13821/NonNoetherian.lean` | `NonNoetherian.h0ConfigRealTwistedAlgebra`, `NonNoetherian.nonFGSubmodule`, `NonNoetherian.not_isFinitelyGenerated_nonFGSubmodule`, `NonNoetherian.h0ConfigReal_not_isNoetherian` |
| Thm. 3.1 (Lütgehetmann's cube complex retraction) | `Papers/arxiv_2401_13821/{StarGraphRetract,StarGraphRetractMap,StarGraphHomotopy}.lean` | `StarGraphConfig.starConfigDeformHomotopy`, `StarGraphConfig.starConfigRetract_smul`, `StarGraphConfig.starConfigHomotopyEquiv` |
| Prop. 3.2 & Prop. 3.3 (homology vanishing for $i \ge 2$ and Ghrist's $\pi_1$ rank formula) | `Papers/arxiv_2401_13821/{StarGraphConfig,StarGraphHomotopy}.lean` | `StarGraphConfig.starConfig_singularHomology_isZero_of_two_le`, `StarGraphConfig.starConfigBettiOne_int_eq`, `StarGraphConfig.starConfig_fundamentalGroup_mulEquiv_freeGroup`, `StarGraphConfig.starConfig_singularHomologyOne_linearEquiv` |
| Prop. 4.1 ($E^2_{p,0}$ nerve homology isomorphism) | `PaperLib/.../MayerVietoris.lean`, `Papers/arxiv_2401_13821/StarGraphMayerVietoris.lean` | `AlgebraicTopology.cechRowZeroHomologyIsoNerveSingular`, `StarGraphConfig.starConfigCechRowZeroHomologyIsoNerve`, `StarGraphConfig.starConfigCechRowZeroHomologyIsoChessboard` |
| Prop. 5.1 & Prop. 5.2 (good open cover $\mathcal{U}_{n+1, k}$ and retraction) | `Papers/arxiv_2401_13821/{StarGraphCover,StarGraphMayerVietoris}.lean` | `StarGraphConfig.starComplexOutermostDeformation`, `StarGraphConfig.starCoverLeafDeformHomotopy`, `StarGraphConfig.starCoverMemberHomotopyEquiv`, `StarGraphConfig.iUnion_starConfigOpenCover_eq_univ`, `StarGraphConfig.openCoverNerve_starConfigOpenCover_eq` |
| Props. 5.3–5.5, Lem. 5.6, Cor. 5.7 ($3$-cycles, length-$3$ paths, and vanishing of $H_1(N(\mathcal{U}_{n+1, k}))$ and $E^2_{1,0}$) | `PaperLib/.../ChessboardHomology.lean`, `Papers/arxiv_2401_13821/MainTheorems.lean` | `StarGraphConfig.threeCycle_mem_openCoverNerve_and_eq_boundary`, `StarGraphConfig.five_types_of_length_three_paths`, `StarGraphConfig.shorten_length_three_path_openCoverNerve`, `StarGraphConfig.isZero_homology_one_openCoverNerve_starConfig`, `StarGraphConfig.isZero_cechRowZero_homology_one_starConfig` |
| Props. 6.1–6.3 & Lem. 6.4 (closed-star cover and $H_2(N(\mathcal{U}_{n+1, k}))$) | `PaperLib/.../{Chessboard,ChessboardVanishing}.lean`, `Papers/arxiv_2401_13821/MainTheorems.lean` | `StarGraphConfig.exists_subset_starNerveClosedStarVerts`, `StarGraphConfig.starNerveClosedStarInterHomeomorphNerve`, `StarGraphConfig.isZero_homology_one_two_starCoverNerve`, `StarGraphConfig.isZero_homology_two_openCoverNerve_starConfig`, `StarGraphConfig.bettiNumber_two_openCoverNerve_three_particles`, `StarGraphConfig.bettiNumber_two_openCoverNerve_three_leaves` |
| Props. 6.7 & 6.9 (non-finitely generated relation kernels for $k = 3$ and presentation independence) | `PaperLib/.../FIOrderedPresentation.lean`, `Papers/arxiv_2401_13821/MainTheorems.lean` | `StarGraphConfig.not_ker_isFinitelyGenerated_starConfig_three`, `StarGraphConfig.not_ker_starConfigTruncateGenHom_isFinitelyGenerated_three`, `StarGraphConfig.exists_finitePresentation_starConfigHomologyModule`, `RepresentationStability.FIOrderedModule.exists_finitePresentation_of_isFinitelyPresented` |
