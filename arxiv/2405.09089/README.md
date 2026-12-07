# An Example of Homogeneous Cones Whose Basic Relative Invariant Has Maximal Degree

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hideto Nakashima, *"An example of homogeneous cones whose basic relative invariant has maximal degree"*, `arXiv:2405.09089v1` (https://arxiv.org/abs/2405.09089).

Every compiled definition, construction, lemma, proposition, theorem, and remark in `note_deg.tex` (lines 1–1359) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). One typographical omission of a matrix transpose in the concluding Case-(2) dual invariant display (`note_deg.tex:1338`) is documented with a counterexample and repaired identity in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *An example of homogeneous cones whose basic relative invariant has maximal degree*
- **Author(s)**: Hideto Nakashima
- **Copyright**: Copyright © 2024 Hideto Nakashima (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.09089 (`arXiv:2405.09089v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

### Shared Background (`PaperLib/`)

- `PaperLib/LinearAlgebra/QuadraticForm/HurwitzRadon.lean`: Bilinear sum-of-squares composition formulas (`HurwitzRadon.SumOfSquaresFormula`), Hurwitz admissibility (`HurwitzRadon.IsHurwitzAdmissible`), left/right matrix representations and orthogonality relations, Bott period-16 Kronecker sufficiency, Adams–Clifford necessity, the Hurwitz–Radon theorem (`HurwitzRadon.isHurwitzAdmissible_self_iff`), and Hurwitz's `1, 2, 4, 8` theorem (`HurwitzRadon.isHurwitzAdmissible_triple_eq_iff`), proved under standard Lean axioms.

### Paper Formalization (`Papers/arxiv_2405_09089/`)

- `Papers/arxiv_2405_09089.lean`: Top-level umbrella module re-exporting all submodules below.
- `Papers/arxiv_2405_09089/Defs.lean`: Open regular convex cones (`IsOpenRegularConvexCone`), linear automorphisms (`coneAutGroup`), homogeneous cones (`IsHomogeneousCone`), dual cones (`dualCone`), symmetric cones (`IsSymmetricCone`), irreducibility (`IsIrreducibleHomogeneousCone`), and Ishi matrix systems (`IshiSystem`) realizing real homogeneous cones.
- `Papers/arxiv_2405_09089/ConeProperties.lean`: Cholesky-type lower-triangular group (`IshiSystem.lowerGroup`), transitive congruence action (`IshiSystem.rho`), openness/convexity/pointedness of `S.cone`, trailing subsystem (`IshiSystem.tail`), and proof that `S.cone` is a homogeneous open convex cone (`IshiSystem.isHomogeneousCone_cone`).
- `Papers/arxiv_2405_09089/PolyDefs.lean`: Ambient inner product (`IshiSystem.ambientInner`), coordinate basis (`IshiSystem.coordBasis`), polynomial evaluation (`IshiSystem.evalPoly`), basic relative invariants (`IshiSystem.IsBasicRelativeInvariants`), diagonal degree matrix `σ = (σ_{ji})`, and degree identity (`IshiSystem.IsBasicRelativeInvariants.totalDegree_eq`).
- `Papers/arxiv_2405_09089/NakashimaAlg.lean`: Nakashima's combinatorial recursion vectors `l_i^(j)` (`nakashimaL`), binary step indicators `ε_{ji}` (`nakashimaEps`), elementary lower-unitriangular factors (`nakashimaElemMat`), degree matrix `σ = ℰ_{r-1} ⋯ ℰ_1` (`nakashimaSigma`), degree vector (`nakashimaDegrees`), and Remark 2.2 combinatorial evaluation (`nakashimaSigma_powTwoDimMat`, `nakashimaDegrees_powTwoDimMat`).
- `Papers/arxiv_2405_09089/Irreducibility.lean`: Block-adjacency graph (`IshiSystem.blockGraph`) on `Fin r` and equivalence between irreducibility of `S.cone` and connectivity of `S.blockGraph` (`IshiSystem.isIrreducibleHomogeneousCone_iff_connected`).
- `Papers/arxiv_2405_09089/TailSchur.lean`: Polynomial Schur-complement reduction (`IshiSystem.tailSchurAlgHom`) preserving ambient subspaces, homogeneity, and cone positivity.
- `Papers/arxiv_2405_09089/BasicInvariants.lean`: Inductive construction (`IshiSystem.basicRelInv`, `IshiSystem.basicSigma`, `IshiSystem.basicCancelExp`) and existence/uniqueness proofs (`IshiSystem.isBasicRelativeInvariants_basicRelInv`, `IshiSystem.IsBasicRelativeInvariants.unique`) for irreducible polynomial basic relative invariants cutting out `S.cone`.
- `Papers/arxiv_2405_09089/ColZeroGramSchmidt.lean`: Tail compatibility of `nakashimaSigma`, column-`0` block-orthogonal Gram–Schmidt filtration (`IshiSystem.gsStep`, `IshiSystem.gsDiag`, `IshiSystem.gsUnit`), dimension identity (`IshiSystem.finrank_orthSubspace_eq_nakashimaL`), and density of generic column-`0` tuples (`IshiSystem.exists_genericColZero_near`).
- `Papers/arxiv_2405_09089/DegreeAlgorithm.lean`: Proof of Lemma 2.1 (`IshiSystem.basicSigma_eq_nakashimaSigma`, `IshiSystem.IsBasicRelativeInvariants.sigma_eq_nakashimaSigma`, `IshiSystem.IsBasicRelativeInvariants.totalDegree_eq_nakashimaDegrees`) via generic column-`0` Cholesky elimination, plus Remark 2.2 (`IshiSystem.remark_2_2_sigma`, `IshiSystem.remark_2_2_degrees`).
- `Papers/arxiv_2405_09089/MaximalDegree.lean`: Inductive double-extension (`IshiSystem.doubleExt`), Lemma 3.1 (`IshiSystem.doubleExt_isHomogeneousCone` and structure-constant doubling identities), iterated family (`maximalDegSeq`, `maximalDegSystem`), Theorem 1.1 (`maximalDegSystem_top_degree`, `exists_homogeneousCone_maximal_degree`), and Remark 3.2 (`remark_3_2_omega1`, `remark_3_2_omega2`, `remark_3_2_omega3`).
- `Papers/arxiv_2405_09089/RankThreeCone.lean`: Hurwitz admissibility of rank-3 structure constants (`isHurwitzAdmissible_of_rank3`, `exists_rank3_iff_isHurwitzAdmissible`), Remark 4.1 (`not_exists_rank3_of_not_isHurwitzAdmissible`, `rank3_eq_dims_mem_hurwitz`, `exists_rank3_16_16_31_iff`), Remark 4.2 (`blockNorm_mul`), and Proposition 4.3 Part (1) (`rank3System`, `rank3ParamEquiv_mem_cone_iff`, `rank3System_det`).
- `Papers/arxiv_2405_09089/RankThreeDuality.lean`: Proposition 4.3 Parts (2)–(3) (`rank3DualCone`, `rank3DualParamEquiv_mem_cone_iff`, `rank3DualCone_det`, `mem_rank3DualCone_iff_coupling_pos`, `mem_rank3Cone_iff_coupling_pos`, `dualCone_rank3System_eq`) and Remark 4.4 (`formula357`, `cone357System`, `cone357DualCone`, `cone357_dims`, `dualCone_cone357System_equiv`).
- `Papers/arxiv_2405_09089/RankThreeZero.lean`: Primal (`rank3ZeroSystem`) and dual (`rank3ZeroDualSystem`) rank-3 realizations when `d₃₂ = 0` (`s, n ≥ 1`), canonical isometric equivalence (`rank3ZeroCanonEquiv`), and mutual duality (`dualCone_rank3ZeroSystem_eq`, `rank3ZeroDualIso_image_dualCone`).
- `Papers/arxiv_2405_09089/RankThreeClassification.lean`: Self-duality in Case (1) (`isSymmetricCone_of_rank3_eq_dims`), positive-parameter dual cone isomorphism (`rank3DualIsoOfPos_image_dualCone`), and Proposition 4.5 (`prop_4_5_case1`, `prop_4_5_case2`, `prop_4_5_case3`, `prop_4_5_case4`, `prop_4_5_classification`).
- `Papers/arxiv_2405_09089/RankThreeCaseTwo.lean`: Concluding Case-(2) analysis (`note_deg.tex:1308-1342`), counterexample to the literal `Δ'_1(Ξ)` expression at `note_deg.tex:1338` (`rank3Dual_literal_delta1_neg_6_8_8`), and sharp transpose-repaired identity (`rank3Dual_repaired_delta1_det`).

## Source-to-Lean Correspondence

| Source item (`note_deg.tex`) | Lean declaration(s) in `namespace Papers.arxiv_2405_09089` |
| :--- | :--- |
| Theorem 1.1 (`L159–163`) | `maximalDegSystem_top_degree`, `exists_homogeneousCone_maximal_degree` |
| Preliminaries: homogeneous, dual, symmetric, and irreducible cones (`L213–365`) | `IsOpenRegularConvexCone`, `IsHomogeneousCone`, `dualCone`, `IsSymmetricCone`, `IshiSystem`, `IshiSystem.isHomogeneousCone_cone`, `IshiSystem.isIrreducibleHomogeneousCone_iff_connected`, `IshiSystem.isBasicRelativeInvariants_basicRelInv` |
| Lemma 2.1 (`L366–392`) | `IshiSystem.basicSigma_eq_nakashimaSigma`, `IshiSystem.IsBasicRelativeInvariants.sigma_eq_nakashimaSigma`, `IshiSystem.IsBasicRelativeInvariants.totalDegree_eq_nakashimaDegrees` |
| Remark 2.2 (`L394–421`) | `nakashimaSigma_powTwoDimMat`, `nakashimaDegrees_powTwoDimMat`, `IshiSystem.remark_2_2_sigma`, `IshiSystem.remark_2_2_degrees` |
| Lemma 3.1 (`L456–538`) | `IshiSystem.doubleExt`, `IshiSystem.doubleExt_isHomogeneousCone`, `IshiSystem.doubleExt_dim_succ_succ`, `IshiSystem.doubleExt_dim_one_zero`, `IshiSystem.doubleExt_dim_succ_zero_of_pos` |
| Remark 3.2 (`L558–588`) | `remark_3_2_omega1`, `remark_3_2_omega2`, `remark_3_2_omega3` |
| Remark 4.1 (`L653–669`) | `isHurwitzAdmissible_of_rank3`, `exists_rank3_iff_isHurwitzAdmissible`, `not_exists_rank3_of_not_isHurwitzAdmissible`, `rank3_eq_dims_mem_hurwitz`, `exists_rank3_16_16_31_iff` |
| Remark 4.2 (`L671–684`) | `blockNorm_mul` |
| Proposition 4.3 (`L720–987`) | `rank3System`, `isHomogeneousCone_rank3System`, `isIrreducibleHomogeneousCone_rank3System`, `rank3ParamEquiv_mem_cone_iff`, `rank3System_det`, `rank3DualCone`, `rank3DualParamEquiv_mem_cone_iff`, `rank3DualCone_det`, `dualCone_rank3System_eq` |
| Remark 4.4 (`L999–1101`) | `formula357`, `leftMat357`, `rightMat357`, `cone357System`, `cone357DualCone`, `cone357_dims`, `dualCone_cone357System_equiv` |
| Proposition 4.5 (`L1129–1301`) | `Rank3PrimalDualDegrees`, `prop_4_5_case1`, `prop_4_5_case2`, `prop_4_5_case3`, `prop_4_5_case4`, `prop_4_5_classification` |
| Case (2) concluding invariant formulas (`L1308–1342`) | `rightMatrix_mul_transpose_ne_iff_exists_norm_ne`, `rightMatrix_mul_transpose_ne_of_lt`, `leftMatrix_inv_norm_orthogonal`, `leftMatrix_mulVec_norm_sq`, `rank3DualRepairedDelta1`, `rank3Dual_quartic_eq_mul_repaired_delta1`, `rank3Dual_repaired_delta1_det` (plus `rank3Dual_literal_delta1_neg_6_8_8`; see [Formalization Notes](#formalization-notes)) |

## Formalization Notes

**Paper**: Hideto Nakashima, *"An example of homogeneous cones whose basic relative invariant has maximal degree"*, `arXiv:2405.09089v1` (https://arxiv.org/abs/2405.09089).

---

### 1. Missing Transpose on $L(\boldsymbol{\xi})$ in the Case-(2) Cubic Invariant $\Delta'_1(\Xi)$ (`note_deg.tex:1338`)

### Location in Compiled Source

Section 4, concluding discussion of Case (2) ($1 \le r < s = n$), `note_deg.tex:1335–1342` (`arXiv:2405.09089v1`):

```tex
\Delta'_1(\Xi)=\xi_{11}\xi_{22}\xi_{33}+2\innV{\bs{\eta}}{L(\bs{\xi})\bs{\zeta}}-\xi_{11}\norm{\bs{\xi}}^2-\xi_{22}\norm{\bs{\zeta}}^2-\xi_{33}\norm{\bs{\eta}}^2,
```

### Mathematical Explanation

Following Proposition 4.3 (`note_deg.tex:994–997`, equation (4.8)), the quartic factor in the determinant of an element $\Xi \in \Omega'$ of the dual cone is
$$(\xi_{11}\xi_{33} - \|\boldsymbol{\zeta}\|^2)(\xi_{22}\xi_{33} - \|\boldsymbol{\xi}\|^2) - \|\xi_{33}\boldsymbol{\eta} - {}^t L(\boldsymbol{\xi})\boldsymbol{\zeta}\|^2,$$
where ${}^t L(\boldsymbol{\xi})$ enters the cross term $-2\xi_{33}\langle \boldsymbol{\eta} \mid {}^t L(\boldsymbol{\xi})\boldsymbol{\zeta}\rangle = -2\xi_{33}\langle \boldsymbol{\zeta} \mid L(\boldsymbol{\xi})\boldsymbol{\eta}\rangle$.

When $s = n$, the square matrix $L(\boldsymbol{\xi}) \in M_n(\mathbb{R})$ satisfies ${}^t L(\boldsymbol{\xi}) L(\boldsymbol{\xi}) = \|\boldsymbol{\xi}\|^2 I_n$ and hence $L(\boldsymbol{\xi}) {}^t L(\boldsymbol{\xi}) = \|\boldsymbol{\xi}\|^2 I_n$, so $\|{}^t L(\boldsymbol{\xi})\boldsymbol{\zeta}\|^2 = \|\boldsymbol{\xi}\|^2 \|\boldsymbol{\zeta}\|^2$. Substituting this identity into (4.8) cancels the quartic norm product $+\|\boldsymbol{\xi}\|^2\|\boldsymbol{\zeta}\|^2$ and factors out $\xi_{33}$:
$$(\xi_{11}\xi_{33} - \|\boldsymbol{\zeta}\|^2)(\xi_{22}\xi_{33} - \|\boldsymbol{\xi}\|^2) - \|\xi_{33}\boldsymbol{\eta} - {}^t L(\boldsymbol{\xi})\boldsymbol{\zeta}\|^2 = \xi_{33}\Bigl(\xi_{11}\xi_{22}\xi_{33} + 2\langle \boldsymbol{\eta} \mid {}^t L(\boldsymbol{\xi})\boldsymbol{\zeta}\rangle - \xi_{11}\|\boldsymbol{\xi}\|^2 - \xi_{22}\|\boldsymbol{\zeta}\|^2 - \xi_{33}\|\boldsymbol{\eta}\|^2\Bigr).$$

At `note_deg.tex:1338`, the transpose symbol ${}^t$ on $L(\boldsymbol{\xi})$ in the bilinear term $2\langle \boldsymbol{\eta} \mid {}^t L(\boldsymbol{\xi})\boldsymbol{\zeta}\rangle$ was omitted, producing $2\langle \boldsymbol{\eta} \mid L(\boldsymbol{\xi})\boldsymbol{\zeta}\rangle$. Whenever $L(\boldsymbol{\xi})$ is not symmetric—which necessarily occurs for every Hurwitz sum-of-squares formula at $(r, s, n) = (6, 8, 8)$ since $\mathbb{R}^8$ cannot support six pairwise-anticommuting symmetric involutions—choosing $\boldsymbol{\eta} = {}^t L(\boldsymbol{\xi}_0)\boldsymbol{\zeta}_0 \neq L(\boldsymbol{\xi}_0)\boldsymbol{\zeta}_0$, $\xi_{33} = 1$, and $\xi_{11}, \xi_{22}$ slightly above $\|\boldsymbol{\zeta}_0\|^2, \|\boldsymbol{\xi}_0\|^2$ yields a genuine point $\Xi \in \Omega'$ on which the literal expression at line 1338 is strictly negative while $\det \Xi > 0$ and $(\xi_{22}\xi_{33} - \|\boldsymbol{\xi}_0\|^2)^{n-1} > 0$.

### Lean 4 Counterexample, Non-Vacuity Witness, and Sharp Repair

All declarations below are proved in `Papers/arxiv_2405_09089/RankThreeCaseTwo.lean` under standard Lean axioms:

- **Standing-hypothesis non-vacuity witness** (`1 ≤ 6 < 8 = 8`, Hurwitz-admissible since $6 \le \rho(8) = 8$):
  - `Papers.arxiv_2405_09089.isHurwitzAdmissible_6_8_8`
  - `Papers.arxiv_2405_09089.nonempty_sumOfSquaresFormula_6_8_8`
- **Asymmetry of $L(\boldsymbol{\xi})$ and disproof of literal line 1338 on $\Omega'$**:
  - `Papers.arxiv_2405_09089.exists_leftMatrix_not_symmetric_6_8_8`: for every `F : HurwitzRadon.SumOfSquaresFormula 6 8 8`, there exists $\boldsymbol{\xi}$ with ${}^t L(\boldsymbol{\xi}) \neq L(\boldsymbol{\xi})$.
  - `Papers.arxiv_2405_09089.rank3Dual_literal_delta1_neg_6_8_8`: for every `F : HurwitzRadon.SumOfSquaresFormula 6 8 8`, there exists a point $\Xi \in \Omega'$ (`rank3DualCone F`) at which `rank3DualLiteralDelta1 < 0` and $\det \Xi \neq (\xi_{22}\xi_{33} - \|\boldsymbol{\xi}\|^2)^{8-1} \cdot \text{rank3DualLiteralDelta1}$.
- **Sharp repair (`2 ⟨η | L(ξ)ᵀ ζ⟩ = 2 ⟨ζ | L(ξ) η⟩`)**:
  - `Papers.arxiv_2405_09089.rank3DualRepairedDelta1` and `Papers.arxiv_2405_09089.rank3DualRepairedDelta1_eq_zeta_dot`
  - `Papers.arxiv_2405_09089.rank3Dual_quartic_eq_mul_repaired_delta1`
  - `Papers.arxiv_2405_09089.rank3DualParamEquiv_mem_cone_iff_repaired`
  - `Papers.arxiv_2405_09089.rank3Dual_repaired_delta1_det`
