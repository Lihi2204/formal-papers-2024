# A Categorical Development of Right Derived Functors (`arXiv:2405.10332v1`)

## Formalization Notes

The notes below record two minor omitted hypotheses identified while formalizing Skyler Marks, *A Categorical Development of Right Derived Functors* (`arXiv:2405.10332v1`, `pset.tex`), together with compiling counterexamples on the abelian category `AddCommGrpCat` (`ℤ ⊞ ℤ`) in [`Errata.lean`](Papers/arxiv_2405_10332/Errata.lean) and sharp amended theorems in [`AdditiveCategory.lean`](Papers/arxiv_2405_10332/AdditiveCategory.lean).

### 1. Cross-Annihilation in the Definition of Biproducts (Definition 1.2 & Lemma 1.3)

- **Source location**: `pset.tex`, Definition 1.2 (lines 143–148, equation (1)) and proof of Lemma 1.3 (lines 192–212), in `arXiv:2405.10332v1`.
- **Note**: Definition 1.2 defines a biproduct $A \oplus B$ as an object that is simultaneously a binary product $(\pi_1, \pi_2)$ and a binary coproduct $(\iota_1, \iota_2)$ satisfying $\pi_1 \circ \iota_1 = 1_A$ and $\pi_2 \circ \iota_2 = 1_B$, omitting the cross-annihilation conditions $\pi_1 \circ \iota_2 = 0$ and $\pi_2 \circ \iota_1 = 0$ (which are subsequently proved in Lemma 1.5 using the biproduct map $f \oplus g$). Additionally, the proof of Lemma 1.3 (lines 203–209) simplifies $\iota_1 \circ \pi_1 \circ (f \oplus g) \circ i_1 = \iota_1 \circ f \circ p_1 \circ i_1$ to $(f \oplus g) \circ i_1 = \iota_1 \circ f$ by canceling $\iota_1 \circ \pi_1$ on the left, whereas $\iota_1 \circ \pi_1 \ne 1_{B \oplus B}$ in general (the standard argument checks equality after post-composing with $\pi_1$ and $\pi_2$ using $\pi_1 \circ \iota_2 = 0$ and $\pi_2 \circ \iota_1 = 0$).
- **Counterexample ([`Errata.lean`](Papers/arxiv_2405_10332/Errata.lean))**: On `ℤ ⊞ ℤ` in `AddCommGrpCat`, equip `ℤ ⊞ ℤ` with the standard coproduct inclusions `biprod.inl`, `biprod.inr` and the skewed projections `skewBiprodFst := biprod.fst + biprod.snd` (`(a, b) ↦ a + b`) and `skewBiprodSnd := biprod.snd` (`(a, b) ↦ b`). `isLimitSkewBiprodCone` proves that `(ℤ ⊞ ℤ, skewBiprodFst, skewBiprodSnd)` is a binary product cone, and `skewBiprod_diag_identities` proves both $\pi_1 \circ \iota_1 = 1_{\mathbb{Z}}$ and $\pi_2 \circ \iota_2 = 1_{\mathbb{Z}}$, yet `skewBiprod_inr_fst_ne_zero` proves $\pi_1 \circ \iota_2 = 1_{\mathbb{Z}} \ne 0$, and `skewBiprod_fst_inl_ne_id` proves $\pi_1 \circ \iota_1$ (and hence $\iota_1 \circ \pi_1$) does not cancel on the left.
- **Amended statement ([`AdditiveCategory.lean`](Papers/arxiv_2405_10332/AdditiveCategory.lean))**: Using Mathlib's `HasBinaryBiproducts` (which includes `biprod.inl_snd : biprod.inl ≫ biprod.snd = 0` and `biprod.inr_fst : biprod.inr ≫ biprod.fst = 0`, recorded in `biprod_cross_zero`), `biprodMap_inj` proves $(f \oplus g) \circ i_1 = \iota_1 \circ f$ and $(f \oplus g) \circ i_2 = \iota_2 \circ g$ via `biprod.hom_ext`.

### 2. Zero Unitality in the Uniqueness of Morphism Addition (Theorem 1.9)

- **Source location**: `pset.tex`, Theorem 1.9 (lines 446–450), in `arXiv:2405.10332v1`.
- **Note**: Theorem 1.9 states that any binary addition operation on morphisms over which composition distributes agrees with the biproduct-induced addition (2), omitting the hypothesis that the zero morphism $0 : A \to B$ is an additive identity ($0 + f = f = f + 0$).
- **Counterexample ([`Errata.lean`](Papers/arxiv_2405_10332/Errata.lean))**: On `AddCommGrpCat`, the constant zero operation `zeroAddOp f g := 0` satisfies both left and right distributivity of composition (`zeroAddOp_bilinear`), yet `zeroAddOp_ne_biproductAdd` proves `zeroAddOp (𝟙 ℤ) 0 = 0 ≠ 𝟙 ℤ = biproductAdd (𝟙 ℤ) 0`.
- **Amended statement ([`AdditiveCategory.lean`](Papers/arxiv_2405_10332/AdditiveCategory.lean))**: `biproductAdd_unique_of_bilinear` proves uniqueness under the explicit hypotheses `zero_addOp : ∀ f, addOp 0 f = f` and `addOp_zero : ∀ f, addOp f 0 = f` alongside bilateral distributivity over composition.

## Source & Attribution

- **Title**: *A Categorical Development of Right Derived Functors*
- **Author(s)**: Skyler Marks
- **Copyright**: Copyright © 2024 Skyler Marks (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.10332 (`arXiv:2405.10332v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, theorems, and corollaries of Skyler Marks, *A Categorical Development of Right Derived Functors* (`arXiv:2405.10332v1`, `pset.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across universe-polymorphic categories `C : Type u`, `[Category.{v} C]`.

All constructions are stated on Mathlib's categorical infrastructure (`CategoryTheory.Limits`, `CategoryTheory.Preadditive`, `CategoryTheory.Abelian`, `CochainComplex`, `CategoryTheory.InjectiveResolution`, and `CategoryTheory.Functor.rightDerived`) while faithfully reproducing the paper's biproduct-induced morphism addition, two-term test complex argument for degreewise monics and epimorphisms, diagram-chasing construction of induced cohomology maps, inductive construction of injective resolutions, and comparison theorems, together with canonical isomorphisms identifying each construction with its Mathlib counterpart.

Two minor omitted hypotheses in the preprint (cross-annihilation $\pi_1 \circ \iota_2 = 0 = \pi_2 \circ \iota_1$ in Definition 1.2 and zero unitality in Theorem 1.9) are documented in `## Formalization Notes` with compiling counterexamples on `AddCommGrpCat` (`ℤ ⊞ ℤ`) and sharp amended theorems.

## Module Structure

| Paper Section | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 1.2 & 1.2.1 (Additive Categories & Functors) | [`AdditiveCategory.lean`](Papers/arxiv_2405_10332/AdditiveCategory.lean) | `diagMap`, `codiagMap`, `biproductAdd`, `AdditiveFromBiproducts`, `preadditiveOfBiproducts`, `biproductAdd_unique_of_bilinear`, `map_biproductAdd_iff_additive` |
| Section 1.3 (Abelian Categories) | [`AbelianCategory.lean`](Papers/arxiv_2405_10332/AbelianCategory.lean) | `mono_iff_comp_eq_zero`, `epi_iff_comp_eq_zero`, `kernel_unique_up_to_iso`, `cokernel_unique_up_to_iso`, `AbelianFromBiproducts`, `abelianOfAbelianFromBiproducts`, `subobjectQuotient`, `image_kernel_iso_kernel`, `coimage_cokernel_iso_cokernel`, `abelian_epi_mono_factorisation` |
| Section 2.1 (Sequences and Homology) | [`CochainCohomology.lean`](Papers/arxiv_2405_10332/CochainCohomology.lean) | `imageToKernelFactor`, `coimageFromCokernelFactor`, `twoTermTestComplex`, `cochain_mono_degreewise`, `cochain_epi_degreewise`, `cochainAbelian`, `cohomologyObj`, `cohomologyObjIsoMathlib`, `IsExactAt`, `isZero_cohomologyObj_of_isExactAt`, `cohomologyMap`, `cohomologyFunctor` |
| Section 2.2 & 2.3 (Injective Resolutions & Derived Functors) | [`DerivedFunctors.lean`](Papers/arxiv_2405_10332/DerivedFunctors.lean) | `isIso_coimageFromCokernelFactor_of_isExactAt`, `isExactAt_zero_left_iff_mono`, `isExactAt_zero_right_iff_epi`, `nextInjectiveStep`, `exists_injectiveResolution`, `CochainHomotopy`, `comparisonLift`, `comparisonHomotopy`, `rightDerivedFunctorWith`, `rightDerivedObjIsoOfResolutions`, `rightDerivedObjWithIsoMathlib` |
| Section 1.2 Discrepancies | [`Errata.lean`](Papers/arxiv_2405_10332/Errata.lean) | `skewBiprodFst`, `skewBiprodSnd`, `isLimitSkewBiprodCone`, `skewBiprod_inr_fst_ne_zero`, `skewBiprod_fst_inl_ne_id`, `zeroAddOp`, `zeroAddOp_ne_biproductAdd` |
