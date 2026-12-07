# Pirashvili--Richter-Type Theorems for the Reflexive and Dihedral Homology Theories (`arXiv:2401.12884`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Pirashvili--Richter-type theorems for the reflexive and dihedral homology theories*
- **Author(s)**: Daniel Graves
- **Copyright**: Copyright © 2025 Daniel Graves (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.12884 (`arXiv:2401.12884v1`); DOI: https://doi.org/10.5802/crmath.698; Comptes Rendus. Mathématique (Rank #136)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

This directory formalizes the entire mathematical content of Daniel Graves's paper (`PR_type_thm5.tex`, `arXiv:2401.12884`, published in *Comptes Rendus. Mathématique* 2025, DOI `10.5802/crmath.698`), expressing dihedral and reflexive functor homology—and, in particular, the dihedral homology `HD_*(A)` and reflexive homology `HR_*(A, M)` of involutive algebras and bimodules—as `Tor` functors over the categories of involutive non-commutative sets `IF(as)` (equivalently, `ΔH`) and based involutive non-commutative sets `IΓ(as)` via the Słomińska--Zimmermann category-factorization base-change theorem.

All Lean 4 declarations are placed strictly inside `namespace Papers.arxiv_2401_12884`, reuse canonical upstream carriers from `Mathlib`, `TauCeti`, and `PaperLib` (including `FunctorHomology`, `CategoryFactorization`, `CyclicCategory`, `ReflexiveCategory`, `DihedralCategory`, `HyperoctahedralCategory`, `NonCommSetCat`, `InvolutiveNonCommSetCat`, and the Pirashvili--Richter base-change theorems), and are verified with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- `Papers/arxiv_2401_12884.lean` — Root barrel exporting all paper modules.
- `Papers/arxiv_2401_12884/GroupsAndGroupoids.lean` — Finite permutation actions for `R_{n+1}`, `C_{n+1}`, and `D_{n+1}` (§2.1); Lemma 2.2 (`dihedralSubgroupEquiv`); groupoids `GroupoidD` and `GroupoidR` (§2.4); Lemma 7.2 (`groupoidHFactorization : H = D ∘ H⁺`).
- `Papers/arxiv_2401_12884/InvolutiveNonCommSets.lean` — Reflexive, dihedral, and hyperoctahedral homology functors (`reflexiveHomology`, `dihedralHomology`, `hyperoctahedralHomology`, §2.3); `C₂`-fiber action `c2FiberAct` and based subcategory `BasedInvolutiveNonCommSetCat` (`IΓ(as)`, §3.2); faithful dihedral embeddings and factorizations `ifasDihedralFactorization` (`IF(as) = ΔD ∘ H⁺`) and `ifasDihedralOpFactorization` (`IF(as) = ΔDᵒᵖ ∘ H⁺`); Lemma 8.1 (`reflexiveOpToBasedIFas`, `instFaithfulReflexiveOpToBasedIFas`); Lemma 8.2 (`igammaFactorization : IΓ(as) = ΔRᵒᵖ ∘ H⁺`).
- `Papers/arxiv_2401_12884/InvolutiveAlgebrasAndBars.lean` — `InvolutiveAlgebra` and `InvolutiveBimodule` (§4.1); hyperoctahedral bar constructions `hyperoctahedralBar` (Definition 4.6) and `hyperoctahedralBarIFas` (Definition 4.7); reflexive bar construction `reflexiveBar` (Definition 4.8) and Remark 4.9 (`reflexiveBar_self_iso`).
- `Papers/arxiv_2401_12884/LodayFunctors.lean` — Simplicial Loday functor `lodaySimplicial` with face and degeneracy formulas (Definition 4.3); reflexive Loday functor `lodayReflexive` and `reflexiveHomologyAlg` (`HR_n(A, M)`, Definition 4.4).
- `Papers/arxiv_2401_12884/DihedralLodayAndBridges.lean` — Dihedral Loday functor `lodayDihedral` and `dihedralHomologyAlg` (`HD_n(A)`, Definition 4.5); functorial bridges `reflexiveOp_comp_reflexiveBar_iso` (`i ⋙ R(A, M) ≅ L(A, M)`) and `dihedralOp_comp_hyperoctahedralBarIFas_iso` (`i ∘ D ⋙ H_A ≅ L(A)`).
- `Papers/arxiv_2401_12884/DihedralAndReflexiveTheorems.lean` — Pirashvili--Richter theorems (§5: `pirashviliRichter_fas_iso`, `pirashviliRichter_gamma_iso`); Lemma 7.1 (`ifasSimplicialFactorization`); Definition 9.1 (`functorB`, `functorBDeltaH`, `functorB_obj_equiv`, `functorB_map_single`); Theorem 9.2 (`dihedralHomology_iso_ifas`, `dihedralHomology_iso_deltaH`, `dihedralHomology_iso_deltaH_full`); Corollary 9.3 (`dihedralHomologyAlg_iso_ifas`, `dihedralHomologyAlg_iso_deltaH`, `dihedralHomologyAlg_iso_deltaH_full`); Theorem 10.1 (`functorBPrime`, `functorBPrime_iso`, `reflexiveHomology_iso_igamma`); Corollary 10.2 (`reflexiveHomologyAlg_iso_igamma`); joint non-vacuity witness `nonvacuity_matrix_involutive_homology` on the noncommutative involutive `ℤ`-algebra `Matrix (Fin 2) (Fin 2) ℤ`.

## Main Theorems & Source Correspondence

| Paper Reference | Formalization Declaration |
|:--- |:--- |
| §2.1–§2.4 (`groups-defn`, `groupoids-defn`), Lemma 2.2 (`dihedral-subgroup-lem`) | `reflexiveAction`, `cyclicAction`, `dihedralAction`, `dihedralSubgroupEquiv`, `GroupoidD`, `GroupoidR` |
| §2.3, §3.2 (Definition 3.5 `action-defn`, Definition 3.8) | `reflexiveHomology`, `dihedralHomology`, `hyperoctahedralHomology`, `c2FiberAct`, `BasedInvolutiveNonCommSetCat` |
| §4.1–§4.4 (Definitions 4.1–4.8, `Loday-func-Hochschild-defn`, `loday-defn`, `dihedral-loday`, `hyperoctahedral-bar-defn`, Remark 4.9) | `InvolutiveAlgebra`, `InvolutiveBimodule`, `lodaySimplicial`, `lodayReflexive`, `lodayDihedral`, `hyperoctahedralBar`, `hyperoctahedralBarIFas`, `reflexiveBar`, `reflexiveBar_self_iso` |
| §5 (`[PR02, 1.3]`) | `pirashviliRichter_fas_iso`, `pirashviliRichter_gamma_iso` |
| Lemma 7.1 (`ifas-decomp-lem`) | `ifasSimplicialFactorization` |
| Lemma 7.2 (`hyp-groupoid-decomp`) | `groupoidHFactorization` |
| Lemma 8.1 (`Delta-R-subcat-lem`) | `reflexiveOpToBasedIFas`, `instFaithfulReflexiveOpToBasedIFas` |
| Lemma 8.2 (`I-gamma-as-decomp-lem`) | `igammaFactorization` |
| Definition 9.1 (`functor-B-defn`) | `functorB`, `functorBDeltaH`, `functorB_obj_equiv`, `functorB_map_single` |
| Theorem 9.2 (`dihedral-thm`) | `dihedralHomology_iso_ifas`, `dihedralHomology_iso_deltaH`, `dihedralHomology_iso_deltaH_full` |
| Corollary 9.3 (`dihedral-cor`) | `dihedralHomologyAlg_iso_ifas`, `dihedralHomologyAlg_iso_deltaH`, `dihedralHomologyAlg_iso_deltaH_full` |
| Theorem 10.1 (`reflexive-thm`) | `functorBPrime`, `functorBPrime_iso`, `reflexiveHomology_iso_igamma` |
| Corollary 10.2 (`reflexive-cor`) | `reflexiveHomologyAlg_iso_igamma` |

## Upstream Shared Modules Used

- `PaperLib.Algebra.Homology.FunctorHomology`
- `PaperLib.Algebra.Homology.CategoryFactorization`
- `PaperLib.AlgebraicTopology.SimplexCategory.CyclicDihedral`
- `PaperLib.AlgebraicTopology.SimplexCategory.NonCommutativeSets`
- `PaperLib.AlgebraicTopology.SimplexCategory.CrossedSimplicial`
- `PaperLib.AlgebraicTopology.SimplexCategory.PirashviliRichter`
