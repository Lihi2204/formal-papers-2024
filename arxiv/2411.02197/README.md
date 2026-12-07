# Matroid Products via Submodular Coupling (`arXiv:2411.02197v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of all compiled mathematical results from *Matroid Products via Submodular Coupling* inside `namespace Papers.arxiv_2411_02197`.

**Scope & Axioms**: All 13 modules compile under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external pillar axioms. Every compiled proposition, lemma, theorem, corollary, claim, and formalizable remark from `coupling_aic.tex` (`arXiv:2411.02197v3`) is formalized.

## Formalization Notes

Formalization notes for Kristóf Bérczi, Boglárka Gehér, András Imolay, László Lovász, Balázs Maga, and Tamás Schwarcz, *Matroid Products via Submodular Coupling* (`arXiv:2411.02197v3`, *Advances in Combinatorics*, 2026:11, DOI `10.19086/aic.2026.11`), compiled from `coupling_aic.tex` (where a shared `[thm]` counter is used per section).

---

### 1. Proposition 2.2 (`prop:empty`): Empty Ground Set in $B(\varphi)$

- **Source statement**: States that if $\varphi \colon 2^S \to \mathbb{R}_+$ is nonnegative and submodular, then $B(\varphi)$ is nonempty, and if $\varphi$ is integer-valued then the vertices of $B(\varphi)$ are integer.
- **Boundary condition**: When $S = \emptyset$ and $\varphi(\emptyset) > 0$, every $x \in \mathbb{R}^\emptyset_+$ satisfies $x(\emptyset) = 0 \neq \varphi(\emptyset)$, so $B(\varphi) = \emptyset$. Nonemptiness holds if and only if $S \neq \emptyset$ or $\varphi(\emptyset) = 0$ (which holds for polymatroid functions and any nonempty finite ground set), whereas integrality of extreme points holds unconditionally.
- **Formalization & Lean witnesses**:
  - `Papers.arxiv_2411_02197.posBasePolyhedron_nonempty_iff` and `posBasePolyhedron_nonempty` (`HelgasonBase.lean`) state the exact hypothesis `Nonempty S ∨ φ ∅ = 0`.
  - `Papers.arxiv_2411_02197.posBasePolyhedron_eq_empty_of_isEmpty` and `exists_isEmpty_nonneg_submodular_posBasePolyhedron_empty` (`HelgasonBase.lean`) verify that the constant function $\varphi \equiv 1$ on `Empty` is nonnegative, submodular, and integer-valued with $B(\varphi) = \emptyset$.

### 2. Corollary 3.19 (`cor:inftens`): Hypothesis $\varphi_2(\emptyset) = 0$

- **Source statement**: States that any coverage function $\varphi_1$ and increasing submodular function $\varphi_2$ admit an increasing submodular tensor product, derived by applying Theorem 3.18 (`thm:infk`, $k = 2$) where $2$-alternating functions satisfy $\varphi_2(\emptyset) = 0$.
- **Boundary condition**: Without $\varphi_2(\emptyset) = 0$, if $\varphi_1(\emptyset) = 0$ and $\varphi_1(S_1) > 0$, no tensor product $\varphi$ of $\varphi_1$ and $\varphi_2$ exists at all, since $\emptyset \times S_2 = \emptyset = S_1 \times \emptyset$ forces $0 = \varphi_1(\emptyset)\varphi_2(S_2) = \varphi(\emptyset) = \varphi_1(S_1)\varphi_2(\emptyset)$.
- **Formalization & Lean witness**:
  - `Papers.arxiv_2411_02197.exists_monotone_submodular_tensorProduct_of_coverage` (`Coverage.lean`) includes `φ₂ ∅ = 0`.
  - `Papers.arxiv_2411_02197.not_exists_tensorProduct_of_coverage_when_empty_ne_zero` (`Coverage.lean`) constructs $\varphi_1 = \varphi_{\mathrm{univ}}$ and $\varphi_2(Y) = |Y| + 1$ on `Fin 2`, proving $\varphi_1$ is coverage, $\varphi_2$ is strictly positive, monotone, and submodular, and no tensor product exists.

### 3. Theorem 4.2 (`thm:countable`): Non-Vacuity of Finite Normalized Witnesses

- **Source statement**: States that any finitary, closed, extendable, liftable, and $b$-bounded ($b \ge 1$) property $P$ admits a universal function on $(\mathbb{Z}, 2^{\mathbb{Z}})$.
- **Boundary condition**: By definition (Section 4.1), a universal function for $P$ is normalized ($F(\mathbb{Z}) = 1$) and belongs to $P$. Since $P$ is finitary, the trivial $1$-part quotient of $F$ gives a finite normalized witness in $P$ on `Fin 1`. Conversely, the identically zero property satisfies all five structural assumptions of Theorem 4.2 yet contains no normalized function and thus admits no universal function.
- **Formalization & Lean witnesses**:
  - `Papers.arxiv_2411_02197.exists_universal_setFn_on_int` (`UniversalExistence.lean`) explicitly includes `∃ n : ℕ, 0 < n ∧ ∃ φ : Set (Fin n) → ℝ, P univ isSetAlgebra_univ φ ∧ IsNormalized φ`.
  - `Papers.arxiv_2411_02197.universal_imp_exists_finite_normalized` and `not_exists_universal_zeroProperty` (`UniversalExistence.lean`) prove both necessity and the `zeroProp` counterexample.

### 4. Corollary 4.3 (`cor:univ_increasing_submod`): Condition $\varphi(\emptyset) = 0$

- **Source statement**: The paragraph preceding Corollary 4.3 introduces universal increasing submodular functions "which has value $0$ on the empty set (apart from the constant $0$)", while Corollary 4.3 and its proof omit explicitly repeating $\varphi(\emptyset) = 0$.
- **Boundary condition**: Every partition quotient $(F / \mathcal{Q})(\emptyset) = F(\emptyset)$ takes the same value at $\emptyset$, so no single function $F \colon 2^{\mathbb{Z}} \to \mathbb{R}$ can simultaneously have normalized increasing submodular quotients with $\psi_0(\emptyset) = 0$ and $\psi_1(\emptyset) = 1$. In accordance with the preceding paragraph, `exists_universal_polymatroid_on_int` (`UniversalApplications.lean`) formalizes universal normalized polymatroid functions (`IsNormalized φ ∧ IsSetAlgPolymatroid ℬ φ`, which fixes $\varphi(\emptyset) = 0$).
- **Lean witness**: `Papers.arxiv_2411_02197.not_exists_quotient_both_empty_zero_and_one` (`UniversalExistence.lean`) exhibits $\psi_0(X) = |X|/2$ and $\psi_1(X) = 1$ on `Fin 2`.

## Source & Attribution

- **Title**: *Matroid products via submodular coupling*
- **Author(s)**: Kristóf Bérczi, Boglárka Gehér, András Imolay, László Lovász, Balázs Maga, Tamás Schwarcz
- **Copyright**: Copyright © 2026 Kristóf Bérczi, Boglárka Gehér, András Imolay, László Lovász, Balázs Maga, Tamás Schwarcz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.02197 (`arXiv:2411.02197v3`); DOI: https://doi.org/10.19086/aic.2026.11; K. Bérczi, B. Gehér, A. Imolay, L. Lovász, B. Maga, T. Schwarcz: Matroid products via submodular coupling, Advances in Combinatorics, 2026:11
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Source Mapping

The source file `coupling_aic.tex` (`arXiv:2411.02197v3`) uses a shared `[thm]` theorem counter within each section.

| Source Result (`coupling_aic.tex`) | Module | Key Lean Declaration(s) (`Papers.arxiv_2411_02197`) |
|:--- |:--- |:--- |
| Sec. 2 Preliminaries (`sec:prelim`) | `Defs` | `xFiber`, `yFiber`, `xSlice`, `ySlice`, `proj₁`, `proj₂`, `IsCoupling`, `IsTensorProduct`, `SatisfiesIngleton`, `kAltSum`, `IsCoverageFn`, `IsMatroidCoupling`, `IsMatroidTensorProduct`, `IsFreeAmalgam`, `prodSetAlgebra`, `MeasurablePartition`, `quotientSetFn`, `IsMultiCoupling`, `IsUniversalFor` |
| Prop. 2.1 (`prop:helgason`) | `HelgasonBase` | `helgasonMatroid`, `exists_matroid_rk_preimage_nat`, `exists_matroid_rk_preimage` |
| Prop. 2.2 (`prop:empty`) | `HelgasonBase` | `posBasePolyhedron_nonempty_iff`, `posBasePolyhedron_nonempty`, `posBasePolyhedron_extremePoints_int`, `exists_int_mem_posBasePolyhedron`, `exists_isEmpty_nonneg_submodular_posBasePolyhedron_empty` |
| Prop. 2.3 (`prop:extremal`) & $(k\text{-Alt})$ | `Coverage` | `satisfiesKAlt_one_iff_monotone`, `satisfiesKAlt_two_iff_monotone_submodular`, `sum_coverageCoeff_extremalCoverage`, `isCoverageFn_iff_forall_kAlternating`, `extremePoints_coverage_normalized` |
| Thm. 3.1 (`thm:submod`) | `SubmodularCoupling` | `submodCouplingB`, `submodCouplingB_prod`, `isSubmodular_submodCouplingB`, `isCoupling_submodCouplingB`, `exists_submodular_coupling`, `exists_int_submodular_coupling` |
| Thm. 3.3 (`thm:poly`), Claims 3.4–3.6 (`cl:b`, `cl:inc`, `cl:varphi_on_product`) | `HelgasonBase`, `SubmodularCoupling` | `monotonize`, `submodCouplingB_prod_le`, `polymatroidCoupling`, `exists_kPolymatroid_coupling`, `exists_polymatroid_coupling` |
| Cor. 3.7 (`cor:matroid`) & fiber isos | `MatroidAmalgam`, `MatroidIsoCount` | `matroidCoupling`, `isMatroidCoupling_matroidCoupling`, `matroidCoupling_rk_eq_sInf`, `matroidCoupling_rk_prod_of_subset_base`, `matroidCouplingRestrictRightIso`, `matroidCouplingRestrictLeftIso`, `exists_matroid_coupling_of_isBase`, `exists_matroid_coupling` |
| Rmk. 3.9 | `MatroidIsoCount` | `isoClassCount`, `isoClassCount_eq_zero_iff`, `exists_matroid_over_pow_isoClassCount`, `exists_matroid_over_pow_isoClassCount_of_card` |
| Prop. 3.11 (`prop:amalgam`) | `MatroidAmalgam` | `amalgamRank_submod_of_isModularMatroid`, `isMatroidRankOn_amalgamRank_of_submod`, `isFreeAmalgam_of_amalgamRank_submod` |
| Thm. 3.12 (`thm:coupalgam`) | `MatroidAmalgam` | `rowCopyMatroid`, `colCopyMatroid`, `matroidCoupling_restrict_eq_properAmalgam`, `isMatroidCoupling_of_amalgam_and_loops` |
| Thm. 3.13 (`thm:tensor`), Claim 3.14 (`cl:direct_sum`), Cor. 3.15 | `TensorIngleton` | `IsMatroidCoupling.restrict_prod_eq_disjointSigma_left`, `IsMatroidCoupling.rk_indep_prod_eq_sum_toFinset`, `isMatroidTensorProduct_tfae`, `IsMatroidCoupling.isMatroidTensorProduct_of_loopless` |
| Thm. 3.16 (`thm:tensor_ingleton`), Cor. 3.17 & linear matroids | `TensorIngleton`, `VamosIngleton` | `u23Rank`, `satisfiesDisjointIngleton_of_submodular_tensorProduct_u23Rank`, `satisfiesIngleton_of_polymatroid_tensorProduct_u23Rank`, `exists_isMatroidTensorProduct_of_isRepresentableOver`, `satisfiesIngleton_rk_of_isRepresentableOver`, `vamosMatroid`, `not_satisfiesDisjointIngleton_vamosMatroid`, `not_exists_matroidTensorProduct_vamos_unif_two_three`, `not_isRepresentableOver_vamosMatroid` |
| Thm. 3.18 (`thm:infk`), Cor. 3.19 (`cor:inftens`), Rmk. 3.20, Cor. 3.21 (`cor:inf`), Rmk. 3.22 | `Coverage` | `exists_kAlternating_tensorProduct_of_coverage`, `exists_monotone_submodular_tensorProduct_of_coverage`, `not_exists_tensorProduct_of_coverage_when_empty_ne_zero`, `not_exists_submodular_tensorProduct_coverage_cut`, `exists_coverage_tensorProduct`, `not_isCoverageFn_unif_two_three`, `isCoverageFn_partitionMatroid_unit` |
| Thm. 3.24 (`thm:inf1`), Thm. 3.25 (`thm:inf2`), Claims 3.26–3.28 (`cl:infb`, `cl:infinc`, `cl:infvarphi_on_product`) | `InfiniteCoupling` | `chargeIntegral`, `chargeIntegral_slice_comm`, `infSubmodCouplingB`, `infSubmodCouplingB_isSubmodular_and_coupling`, `basicMinorizingCharges_nonempty`, `infPolymatroidCoupling`, `exists_setAlg_polymatroid_coupling` |
| Lem. 4.1 (`lem:independent`), Thm. 4.2 (`thm:countable`) | `UniversalExistence` | `exists_continuum_independent_family_int`, `exists_isMultiCoupling_of_isLiftableProperty`, `exists_universal_setFn_on_int`, `not_exists_universal_zeroProperty`, `not_exists_extension_of_empty_part`, `not_exists_quotient_both_empty_zero_and_one` |
| Cor. 4.3 (`cor:univ_increasing_submod`) & Cor. 4.4 (`cor:infalt`) | `UniversalApplications` | `normPolymatroidProp`, `exists_universal_polymatroid_on_int`, `IsUniversalFor.quotient_matroid_rank`, `exists_universal_matroid_rank_quotient`, `normCoverageProp`, `exists_universal_coverage_on_int` |
| Thm. 4.6 (`thm:construction`), Claims 4.7–4.10 (`cl:1`, `cl:2`, `cl:4`, `cl:3`) | `UniversalBorelSteps`, `UniversalCoverageBorel` | `borelSetAlgebra`, `fractCoverage`, `isSetAlgCoverage_fractCoverage`, `bStep_nonneg`, `bStep_le_parent_sub_sum`, `exists_vennAtom_piece`, `phiStep_sdiff_eq`, `exists_measurablePartition_fractCoverage`, `isUniversalFor_fractCoverage` |

## Statement Notes and Boundary Hypotheses

See `## Formalization Notes` for four boundary hypotheses and convention notes identified during formalization (each verified with compiling Lean counterexamples where applicable).

## Building

```bash
lake build
```
