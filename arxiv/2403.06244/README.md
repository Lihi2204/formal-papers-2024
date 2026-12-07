# Formalization of *Quotient Category of a Multiring Category*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Quotient Category of a Multiring Category*
- **Author(s)**: Zhenbang Zuo, Gongxiang Liu
- **Copyright**: Copyright © 2025 Zhenbang Zuo, Gongxiang Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.06244v2 (`arXiv:2403.06244v2`); DOI: https://doi.org/10.1080/00927872.2025.2595312; Communications in Algebra (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of every definition, lemma, proposition, theorem, and structural corollary in `main.tex` (`arXiv:2403.06244v2`), together with Examples 4.7 and 4.13 (the final groupoid example, Example 4.17, is not formalized). All proofs depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or `sorry`s.

- **Source erratum**: The literal statement of Lemma 4.1 (`main.tex:489-491`) omits the exactness hypothesis on the tensor product that is used in its own proof (`main.tex:527`) and stated explicitly in Lemmas 4.2–4.3 and Propositions 4.4–4.8. Both counterexamples to the un-hypothesized statement and the sharp repaired versions under left/right exactness and biexactness are proved in Lean and documented in [Formalization Notes](#formalization-notes).
- **Dual convention**: Etingof–Gelaki–Nikshych–Ostrik's "left dual $X^*$" (equipped with $\mathrm{ev}_X : X^* \otimes X \to \mathbf{1}$ and $\mathrm{coev}_X : \mathbf{1} \to X \otimes X^*$) corresponds to Mathlib's `HasRightDual X` (`Xᘁ`, `RightRigidCategory A`). All results stated in the paper for a multiring category with left duals are formalized using `RightRigidCategory A`.

## Shared Background Modules

Two paper-independent textbook modules were added under `PaperLib/` to provide the canonical EGNO definitions and unit-decomposition theory on top of `Mathlib`:

- `PaperLib/CategoryTheory/Monoidal/MultiringCategory.lean`: Locally finite $k$-linear abelian categories (`IsHomFiniteCategory`, `IsLocallyFiniteLinearAbelian`), biexact monoidal categories (`IsBiexactMonoidal`), multiring, ring, multitensor, and tensor categories (`IsMultiringCategory`, `IsRingCategory`, `IsMultitensorCategory`, `IsTensorCategory`), two-sided Serre tensor-ideals (`ObjectProperty.IsTwoSidedSerreTensorIdeal`), and indecomposability (`IsRingCategory.not_equiv_prod_nonzero`, `IsTensorCategory.not_equiv_prod_nonzero`), instantiated on `FGModuleCat k`.
- `PaperLib/CategoryTheory/Monoidal/MultiringUnitDecomposition.lean`: EGNO Theorem 4.3.8 — simplicity of the tensor unit $\mathbf{1}$ in a ring category with left duals, semisimple unit decomposition $\mathbf{1} \cong \bigoplus_{i \in I} \mathbf{1}_i$ into pairwise non-isomorphic simple objects in a multiring category with left duals, orthogonality $\mathbf{1}_i \otimes \mathbf{1}_j = 0$ ($i \neq j$), idempotency $\mathbf{1}_i \otimes \mathbf{1}_i \cong \mathbf{1}_i$, self-duality $\mathbf{1}_i^{\ast} \cong \mathbf{1}_i$, primitive idempotents of $\mathrm{End}(\mathbf{1})$, and the Peirce component decomposition $\mathcal{A} = \bigoplus_{i,j \in I} \mathcal{A}_{i,j}$.

## Paper Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2403_06244` and are exported by `Papers/arxiv_2403_06244.lean`:

| Module | Paper Coverage | Main Declarations |
| --- | --- | --- |
| `Papers/arxiv_2403_06244/Preliminaries.lean` | Section 2: Defs 2.1, 2.3, 2.5, 2.6, 2.8; Lemmas 2.2, 2.4 | `isSerreClass_iff_exact`, `SerreQuot`, `canonFunctor`, `serreQuotAbelian`, `GabrielRoof`, `exists_gabrielRoof`, `gabrielRoof_eq_iff`, `map_eq_zero_iff`, `mono_map_iff`, `epi_map_iff`, `isIso_map_iff`, `isZero_obj_iff` |
| `Papers/arxiv_2403_06244/LocallyFiniteQuotient.lean` | Section 3: Lemma 3.1, Prop 3.2, Lemma 3.3, Prop 3.4 | `simple_obj_length_zero_or_one`, `objectLength_map_le`, `isLengthAbelianCat_quotient`, `finiteDimensional_hom_quotient`, `isHomFiniteCategory_quotient`, `isLocallyFiniteLinearAbelian_quotient`, `isLocallyFiniteLinearAbelian_serreQuot` |
| `Papers/arxiv_2403_06244/Lemma41Counterexample.lean` | Section 4: Lemma 4.1 counterexamples | `lemma_4_1_ker_counterexample`, `lemma_4_1_coker_counterexample` |
| `Papers/arxiv_2403_06244/QuotientMonoidal.lean` | Section 4: Repaired Lemma 4.1, Lemmas 4.2–4.3, Props 4.4–4.5, Def 4.6, Prop 4.8 | `kernel_tensorHom_mem_of_leftExact`, `cokernel_tensorHom_mem_of_rightExact`, `kernel_tensorHom_mem`, `cokernel_tensorHom_mem`, `mono_tensorHom_of_biexact`, `epi_tensorHom_of_biexact`, `tensor_quotient_iso_cokernel_kernel`, `GabrielRoof.tensor`, `gabrielRoof_tensor_eval_eq`, `serreQuotMonoidalCategory`, `canonFunctor_map_tensorHom`, `canonFunctorMonoidal` |
| `Papers/arxiv_2403_06244/QuotientMultiring.lean` | Section 4: Props 4.9–4.10 | `serreQuotMonoidalPreadditive`, `serreQuotMonoidalLinear`, `serreQuotBiexactMonoidal`, `isMultiringCategory_serreQuot`, `serreQuotExactPairing`, `serreQuotRigidCategory`, `isMultitensorCategory_serreQuot` |
| `Papers/arxiv_2403_06244/TensorIdealsAndStructure.lean` | Section 2: Thm 2.7; Section 4: Props 4.11–4.12, Lemma 4.14, Prop 4.15 | `simple_unit_of_isRingCategory_with_leftDuals`, `exists_unitDecomposition_of_isMultiringCategory_with_leftDuals`, `twoSidedSerreTensorIdeal_trivial_of_isTensorCategory`, `quotient_of_isTensorCategory_isZero_or_equiv`, `serreClass_trivial_of_monoidal_canonFunctor`, `imageEvIsoSummand`, `component_inter_ideal_dichotomy`, `isZero_component_cross_of_twoSidedSerreTensorIdeal`, `twoSidedSerreTensorIdeal_eq_componentSum` |
| `Papers/arxiv_2403_06244/ComponentDecomposition.lean` | Section 4: Prop 4.16, Peirce equivalence, classification bijection, quotient unit decomposition, essential images | `exists_biprod_splitting_of_twoSidedSerreTensorIdeal`, `quotientRestriction_isEquivalence`, `quotientEquivComplComponentSum`, `isTwoSidedSerreTensorIdeal_componentSum`, `twoSidedSerreTensorIdealEquivAdmissible`, `quotientUnitDecomposition`, `isAdmissibleIndexSet_quotient_diff`, `isTwoSidedSerreTensorIdeal_essentialImage` |
| `Papers/arxiv_2403_06244/Example47.lean` | Section 4: Example 4.7 (`⨁_i Mat_{n_i}(Vec)`) | `MatVec`, `DirectSumMatVec`, `DirectSumMatVec.isMultitensorCategory`, `DirectSumMatVec.summandIdeal`, `DirectSumMatVec.instIsTwoSidedSerreTensorIdeal_summandIdeal`, `DirectSumMatVec.isZero_tensor_of_distinct_summands`, `DirectSumMatVec.projFunctor_isLocalization`, `DirectSumMatVec.serreQuotEquiv` |
| `Papers/arxiv_2403_06244/Examples.lean` | Section 4: Example 4.13 (`Rep(k[ℤ₂])`) | `Z2`, `W₁`, `W₂`, `W₂IsoUnit`, `z2TensorIso`, `simple_W₁`, `simple_W₂`, `isEmpty_W₁_iso_W₂`, `z2_decomp_biproduct`, `z2_simple_iso_W₁_or_W₂`, `fdRepZ2_isTensorCategory`, `example413_mem_W₂_of_mem_W₁`, `example413_eq_top_of_mem_W₁`, `example413_not_mem_W₂_of_not_isZero_unit`, `example413_not_mem_W₁_W₂_of_isTensorCategory` |

## Formalization Notes

### 1. Lemma 4.1 (`main.tex:489-491`)

- **Statement in source**: Lemma 4.1 states that if $\mathcal{A}$ is an abelian monoidal category and $\mathcal{C}$ is a two-sided Serre tensor-ideal of $\mathcal{A}$, then $\ker f, \ker g \in \mathcal{C}$ implies $\ker(f \otimes g) \in \mathcal{C}$, and $\mathrm{coker}\, f, \mathrm{coker}\, g \in \mathcal{C}$ implies $\mathrm{coker}(f \otimes g) \in \mathcal{C}$.
- **Missing hypothesis**: The literal statement omits the hypothesis that the tensor product is exact (biexact, or left exact for the kernel statement and right exact for the cokernel statement). The proof itself invokes $\ker(f \otimes \mathrm{id}) = \ker f \otimes X$ and $\ker(\mathrm{id} \otimes g) = N \otimes \ker g$ (`main.tex:527`), and the biexactness hypothesis is stated explicitly in Lemmas 4.2–4.3 and Propositions 4.4–4.5 and 4.8.
- **Counterexamples (proved under standard Lean axioms)**:
  - **Kernel part** (`Papers.arxiv_2403_06244.lemma_4_1_ker_counterexample` in `Papers/arxiv_2403_06244/Lemma41Counterexample.lean`): Over any field $k$, in the abelian monoidal category $\mathcal{A} = \mathrm{Mod}(k[\varepsilon]/(\varepsilon^2))$ (`ModuleCat (DualNumber k)`) with $\mathcal{C} = \{0\}$ (`IsZero`, which is a two-sided Serre tensor-ideal), let $K = k[\varepsilon]/(\varepsilon^2)/(\varepsilon) \cong k$, let $f : K \hookrightarrow k[\varepsilon]/(\varepsilon^2)$ be $x \mapsto \varepsilon x$, and let $g = \mathrm{id}_K$. Then $\ker f = 0$ and $\ker g = 0$, whereas $f \otimes g = 0$ on $K \otimes_{k[\varepsilon]/(\varepsilon^2)} K \cong k \neq 0$, so $\ker(f \otimes g) \cong K \otimes K \neq 0$.
  - **Cokernel part** (`Papers.arxiv_2403_06244.lemma_4_1_coker_counterexample` in `Papers/arxiv_2403_06244/Lemma41Counterexample.lean`): Dualizing to the opposite category $(\mathrm{Mod}(k[\varepsilon]/(\varepsilon^2)))^{\mathrm{op}}$ with $\mathcal{C} = \{0\}$ yields morphisms $f^{\mathrm{op}}, g^{\mathrm{op}}$ with $\mathrm{coker}(f^{\mathrm{op}}) = 0$ and $\mathrm{coker}(g^{\mathrm{op}}) = 0$, yet $\mathrm{coker}(f^{\mathrm{op}} \otimes g^{\mathrm{op}}) \neq 0$.
- **Sharp repair (proved in `Papers/arxiv_2403_06244/QuotientMonoidal.lean`)**:
  - `Papers.arxiv_2403_06244.kernel_tensorHom_mem_of_leftExact`: assumes left exactness of $-\otimes X$ and $N \otimes -$ (`PreservesFiniteLimits`).
  - `Papers.arxiv_2403_06244.cokernel_tensorHom_mem_of_rightExact`: assumes right exactness of $-\otimes X$ and $N \otimes -$ (`PreservesFiniteColimits`).
  - `Papers.arxiv_2403_06244.kernel_tensorHom_mem` and `Papers.arxiv_2403_06244.cokernel_tensorHom_mem`: both parts under `[IsBiexactMonoidal A]`, which matches the standing biexactness hypothesis of all downstream results in Section 4.
