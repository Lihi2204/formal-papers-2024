# Formalization of `arXiv:2401.02928`

> This formalization is of v7 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Leonid Positselski's paper *The categories of corings and coalgebras over a ring are locally countably presentable* (`arXiv:2401.02928`, DOI: `https://doi.org/10.1007/s10474-025-01538-y`, *Acta Math. Hungarica* 176 (2025), #1, pp. 58–85), from `coalgebras-corings.tex`.

## Source & Attribution

- **Title**: *The categories of corings and coalgebras over a ring are locally countably presentable*
- **Author(s)**: Leonid Positselski
- **Copyright**: Copyright © 2025 Leonid Positselski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.02928 (`arXiv:2401.02928v7`); DOI: https://doi.org/10.1007/s10474-025-01538-y; Acta Math. Hungarica 176 (2025), #1, p.58-85
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all 19 numbered statements (Lemmas 3.1 and 5.1; Propositions 1.1, 1.5, 1.6, 7.1, 7.2, 8.1, and 8.2; Theorems 1.2, 1.3, 1.4, 2.1, 3.2, 4.1, 5.2, 6.1, 7.3, and 8.3) from `coalgebras-corings.tex`, together with the categories of comonoids, cocommutative comonoids, coalgebras, cocommutative/flat coalgebras, bimodules, corings, bimodule-flat corings, surjective-counit corings (including non-existence of an initial object), flat-kernel corings, one-sided/two-sided flat bimodules and corings, and non-trivial concrete witnesses across sections.
- **Namespace**: All declarations in `Papers/arxiv_2401_02928.lean` and `Papers/arxiv_2401_02928/*.lean` lie inside `namespace Papers.arxiv_2401_02928`.
- **Notes**: See [Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`Papers.arxiv_2401_02928`)

| File | Contents |
| :--- | :--- |
| [Papers/arxiv_2401_02928.lean](Papers/arxiv_2401_02928/) | Top-level export module importing all 11 paper leaf modules |
| [Preliminaries.lean](Papers/arxiv_2401_02928/Preliminaries.lean) | Section 1: Products, inserters, equifiers, pseudopullbacks, and modules/flat modules (Prop 1.1, Thms 1.2–1.4, Props 1.5–1.6) |
| [CoalgebraDefs.lean](Papers/arxiv_2401_02928/CoalgebraDefs.lean) | Section 3 foundations: colimits in `Comon`/`CommComon`, `CommCoalgCat`, `FlatCoalgCat`, `FlatCommCoalgCat`, coideal construction, Lemma 3.1 (`coalgebras_cocomplete`) |
| [Comonoids.lean](Papers/arxiv_2401_02928/Comonoids.lean) | Section 2: accessible tensor bifunctors, pre-comonoids, and Theorem 2.1(a, b) (`comonoids_accessible_theorem`, `cocomm_comonoids_accessible_theorem`) |
| [Coalgebras.lean](Papers/arxiv_2401_02928/Coalgebras.lean) | Sections 3–4: Theorems 3.2(a, b) and 4.1(a, b), plus non-flat coalgebra witness `nonFlatIntCoalg` |
| [CoringDefs.lean](Papers/arxiv_2401_02928/CoringDefs.lean) | Section 5 foundations: `algAsMon`, `BimodCat`, equivalence `bimodEquivEnvelopingMod`, `CoringCat`, regular coring, and Lemma 5.1 (`corings_cocomplete`) |
| [Corings.lean](Papers/arxiv_2401_02928/Corings.lean) | Sections 5–6: Theorems 5.2 and 6.1, plus `zeroCoring`, `sweedlerCoring`, and Sweedler coring flatness witnesses |
| [SurjectiveCorings.lean](Papers/arxiv_2401_02928/SurjectiveCorings.lean) | Section 7 (part 1): Propositions 7.1–7.2, left/right countably Noetherian rings, `SurjectiveCoringCat`, `surjectiveCorings_no_initial`, and Theorem 7.3(a) |
| [CoringsFlatKernel.lean](Papers/arxiv_2401_02928/CoringsFlatKernel.lean) | Section 7 (part 2): `FlatKernelCoringCat`, `counitKernelFunctor`, Theorem 7.3(b), and $M_2(\mathbb{Z})$ Sweedler-coring flat-kernel witnesses |
| [ModuleFlatCoringDefs.lean](Papers/arxiv_2401_02928/ModuleFlatCoringDefs.lean) | Section 8 foundations: `RightFlatBimodCat`, `LeftRightFlatBimodCat`, `RightFlatCoringCat`, `LeftRightFlatCoringCat`, and filtered colimit closures |
| [ModuleFlatBimodules.lean](Papers/arxiv_2401_02928/ModuleFlatBimodules.lean) | Section 8 (part 1): enveloping-algebra cardinality bound and Proposition 8.1(a, b) (`one_sided_flat_bimodules`) |
| [ModuleFlatCorings.lean](Papers/arxiv_2401_02928/ModuleFlatCorings.lean) | Section 8 (part 2): Proposition 8.2, Theorem 8.3(a, b), and witnesses distinguishing bimodule-flatness from left-and-right flatness |

### Supporting Library Leaves (`PaperLib.CategoryTheory.Presentable.*`)

| Module | Contents |
| :--- | :--- |
| `PaperLib.CategoryTheory.Presentable.Product` | `κ`-presentability of indexed products of `κ`-accessible categories (`|Ξ| < κ`) |
| `PaperLib.CategoryTheory.Presentable.InserterColimits` | Colimit creation along `Inserter.proj`, `κ`-filtered colimits, `κ`-accessibility of `Inserter.proj`, and `κ`-presentability transfer for `CategoryTheory.Inserter` |
| `PaperLib.CategoryTheory.Presentable.Inserter` | `κ`-accessibility of inserter categories and local `κ`-presentability criteria |
| `PaperLib.CategoryTheory.Presentable.Equifier` | `κ`-accessibility of equifier categories and presentable-object characterization |
| `PaperLib.CategoryTheory.Presentable.Pseudopullback` | `κ`-accessibility and local `κ`-presentability of pseudopullbacks |
| `PaperLib.CategoryTheory.Presentable.ModuleCat` | Local `κ`-presentability of `ModuleCat R`, `FlatModuleCat R`, `Arrow (ModuleCat R)`, and `ModuleCat.EpiArrow R` |

## Claim Correspondence (`coalgebras-corings.tex`)

| Paper Label (`file:line`) | Paper Statement | Lean Declaration(s) |
| :--- | :--- | :--- |
| Prop 1.1 (`product-proposition`, L384) | Product of `< κ` many `κ`-accessible categories is `κ`-accessible | `product_proposition`, `product_proposition_prod` |
| Thm 1.2 (`inserter-theorem`, L419) | Inserter of `κ`-accessible / `λ`-colimit functors is `κ`-accessible | `inserter_theorem`, `inserter_theorem_locallySmall` |
| Thm 1.3 (`equifier-theorem`, L459) | Equifier of `κ`-accessible functors is `κ`-accessible | `equifier_theorem` |
| Thm 1.4 (`pseudopullback-theorem`, L500) | Pseudopullback of `κ`-accessible / locally `κ`-presentable functors | `pseudopullback_theorem`, `pseudopullback_theorem_general` |
| Prop 1.5 (`modules-locally-presentable`, L532) | `Mod(R)` is locally `κ`-presentable; `κ`-presentable modules characterized | `modules_locally_presentable`, `isCardinalPresentable_iff_exists_cokernel_free` |
| Prop 1.6 (`flat-modules-accessible`, L541) | `FlatModuleCat R` is `κ`-accessible (`ℵ₀` and `κ ≥ ℵ₁`) | `flat_modules_accessible` |
| Thm 2.1 (`comonoids-accessible-theorem`, L617) | `Comon M` and `CommComon M` are `κ`-accessible with `κ`-presentable objects | `comonoids_accessible_theorem`, `cocomm_comonoids_accessible_theorem`, `comon_isCardinalPresentable_iff`, `commComon_isCardinalPresentable_iff` |
| Lemma 3.1 (`coalgebras-cocomplete`, L784) | `CoalgCat R` and `CommCoalgCat R` are cocomplete; forgetful functors preserve colimits | `coalgebras_cocomplete` |
| Thm 3.2 (`coalgebras-locally-presentable-theorem`, L842) | `CoalgCat R` and `CommCoalgCat R` are locally `ℵ₁`-presentable | `coalgebras_locally_presentable_theorem`, `coalgebras_locally_presentable_noncocomm`, `coalgebras_locally_presentable_cocomm` |
| Thm 4.1 (`flat-coalgebras-accessible-theorem`, L1204) | `FlatCoalgCat R` and `FlatCommCoalgCat R` are `ℵ₁`-accessible | `flat_coalgebras_accessible_theorem`, `flat_coalgebras_accessible_noncocomm`, `flat_coalgebras_accessible_cocomm` |
| Lemma 5.1 (`corings-cocomplete`, L1377) | `CoringCat k R` is cocomplete; forgetful functor preserves colimits | `corings_cocomplete` |
| Thm 5.2 (`corings-locally-presentable-theorem`, L1388) | `CoringCat k R` is locally `ℵ₁`-presentable | `corings_locally_presentable_theorem`, `corings_isCardinalPresentable_iff_module` |
| Thm 6.1 (`bimodule-flat-corings-accessible-theorem`, L1485) | `BimoduleFlatCoringCat k R` is `ℵ₁`-accessible | `bimodule_flat_corings_accessible_theorem`, `bimodule_flat_corings_isCardinalPresentable_iff_module` |
| Prop 7.1 (`morphisms-of-modules`, L1583) | `Arrow (ModuleCat S)` is locally `κ`-presentable | `morphisms_of_modules`, `morphisms_of_modules_iff_module` |
| Prop 7.2 (`epimorphisms-of-modules`, L1599) | `ModuleCat.EpiArrow S` is locally `κ`-presentable | `epimorphisms_of_modules`, `epimorphisms_of_modules_iff_module` |
| Thm 7.3(a) (`corings-with-flat-kernel-accessible-theorem`, L1630) | `SurjectiveCoringCat k R` is `ℵ₁`-accessible (and lacks an initial object) | `corings_with_surjective_counit_accessible_theorem`, `surjectiveCorings_no_initial` |
| Thm 7.3(b) (`corings-with-flat-kernel-accessible-theorem`, L1630) | `FlatKernelCoringCat k R` is `ℵ₁`-accessible when `R ⊗[k] Rᵐᵒᵖ` is left countably Noetherian | `corings_with_flat_kernel_accessible_theorem`, `flatKernelCorings_isCardinalPresentable_iff_module` |
| Prop 8.1 (`one-sided-flat-bimodules`, L1776) | `RightFlatBimodCat k R` and `LeftRightFlatBimodCat k R` are `κ`-accessible (`#R + ℵ₀ < κ`, no cardinality bound on `k`) | `one_sided_flat_bimodules`, `rightFlatBimod_kappa_accessible`, `leftRightFlatBimod_kappa_accessible` |
| Prop 8.2 (`corings-kappa-locally-presentable`, L1842) | `CoringCat k R` is locally `κ`-presentable for regular `κ > ℵ₀` | `corings_kappa_locally_presentable`, `corings_kappa_presentable_iff_bimod` |
| Thm 8.3 (`module-flat-corings-kappa-accessible`, L1861) | `RightFlatCoringCat k R` and `LeftRightFlatCoringCat k R` are `κ`-accessible | `module_flat_corings_kappa_accessible`, `rightFlatCorings_kappa_accessible`, `leftRightFlatCorings_kappa_accessible` |
| Witnesses & Counterexamples | Non-trivial instances across Sections 1–8 (`nonFlatIntCoalg`, `sweedlerCoring`, `M₂(ℤ[X])` non-bimodule-flat regular bimodule/coring) | `preliminaries_nontrivial_witness`, `comonoids_nontrivial_witness`, `coalgebras_nontrivial_witness`, `coringDefs_nontrivial_witness`, `corings_nontrivial_witness`, `coringsFlatKernel_nontrivial_witness`, `moduleFlatCorings_nontrivial_witness` |

## Verification

Every module builds with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:

```bash
lake build
```

## Formalization Notes

*Verification notes on `coalgebras-corings.tex` (`arXiv:2401.02928`, published in Acta Math. Hungarica 176 (2025), #1, pp. 58–85):*
- All 19 numbered statements (Lemmas 3.1 and 5.1; Propositions 1.1, 1.5, 1.6, 7.1, 7.2, 8.1, and 8.2; Theorems 1.2, 1.3, 1.4, 2.1, 3.2, 4.1, 5.2, 6.1, 7.3, and 8.3) are mathematically sound as stated in the paper.
- Proposition 1.1 (`product-proposition`) incorporates Positselski's published cardinality hypothesis `|Ξ| < κ` correcting Adámek–Rosický Proposition 2.67, and Theorems 1.2 and 1.3 (`inserter-theorem`, `equifier-theorem`) drop the redundant hypothesis that `G` preserves `λ`-indexed chain colimits; these improvements are already present in the source paper.
- On line 1531 of `coalgebras-corings.tex` (Section 6), the informal prose remarks that "$R_k\text{-Bimod-}_kR$ is *not* a monoidal category with respect to the tensor product operation $\otimes_R$", meaning the bimodule-flat subcategory $R_k\text{-Bimod}_{\mathrm{bifl}}\text{-}_kR$ as explained in the immediately following sentence (the unit object $R$ and tensor products over $R$ of $(R \otimes_k R^{\mathrm{op}})$-flat bimodules need not be $(R \otimes_k R^{\mathrm{op}})$-flat; formalized on $k = \mathbb{Z}$, $R = M_2(\mathbb{Z}[X])$ in `not_isBimoduleFlatCoringProp_reg_matrix_poly_int`).
