# Formalization of *Isbell's subfactor projections in a noetherian form*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Isbell's subfactor projections in a noetherian form*
- **Author(s)**: Kishan Dayaram, Amartya Goswami, Zurab Janelidze
- **Copyright**: Copyright © 2024 Kishan Dayaram, Amartya Goswami, Zurab Janelidze (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.05731 (`arXiv:2408.05731v2`); Adv. Stud. Euro- Tbil. Math. J., 17(3), (2024), pp. 63-78
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This Lean 4 formalization covers every compiled axiom, definition, lemma, proposition, theorem, corollary, and concrete example/counterexample in Sections 1–4 of Dayaram, Goswami, and Janelidze (`DGJ.tex`), built over paper-independent foundations for noetherian forms and concrete group forms in `PaperLib`. Section 5 (`SecD`) is comparative historical prose containing no formal definitions or theorems.

- **Axiom profile**: Every declaration across all modules in `Papers.arxiv_2408_05731` and its `PaperLib.CategoryTheory.NoetherianForm` dependencies is proved under **standard Lean axioms** only (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero extra axioms.
- **Errata and repairs**: Two omitted hypotheses in the abstract `Lemma proj` (`Subfactor Projection Lemma`, Section 3 of `DGJ.tex`) are documented with compiling `DihedralGroup 4` counterexamples and proved sharp repairs in `Papers/arxiv_2408_05731/Subfactors.lean`; see [Formalization Notes](#formalization-notes). All concrete group claims and all downstream abstract theorems (`Theorem ThmA`, `Lemma butterfly`, `Lemma proj iso terms`, `Theorem refinement`, and the Section 4 `ZMod 6` counterexample) hold unconditionally under the paper's stated assumptions.

## Module Structure

### Paper-Specific Formalization (`Papers/arxiv_2408_05731/`)

All paper declarations reside strictly inside `namespace Papers.arxiv_2408_05731` and are re-exported by [Papers/arxiv_2408_05731.lean](Papers/arxiv_2408_05731/):

- [`Papers/arxiv_2408_05731/Subfactors.lean`](Papers/arxiv_2408_05731/Subfactors.lean): Canonical subfactor quotient zigzag (`EquH`), `LemA` order isomorphism and chasing identities (`lemA_chaseBwd_Icc`, `lemA_orderIso`, `lemA_chaseFwd_chaseBwd`), `FiberInterval`, projections (`projSubgroup`, `projInterval`, `ProjectsOnto`), sharp repaired `Lemma proj` (`subfactorProjection_idem`, `isSubfactor_projInterval`) with `DihedralGroup 4` counterexamples (`erratum_proj_idem_counterexample`, `erratum_proj_isSubfactor_counterexample`), and the Section 1 concrete `GroupSubfactor` projection lemma (`groupSubfactor_proj_isSubfactor`, `groupSubfactor_proj_idem`).
- [`Papers/arxiv_2408_05731/Preliminaries.lean`](Papers/arxiv_2408_05731/Preliminaries.lean): Section 2 (`SecA`) axioms (`AxD`, `AxA`, `AxF`, `AxB`), functorial duality (`Table 1`), Lattice Isomorphism Theorem (`lit_orderIso`), Frobenius reciprocity (`EquB`), Restricted Modular Law (`rml_left`, `rml_right`), subset modular law (`EquC`, `subset_modular_law`), Homomorphism Induction (`hit`), Universal Isomorphism (`uit`), relative normality (`lem_meet_nor`, `lem_join_nor`), and Less Restricted Modular Law (`rml2_left`, `rml2_right`).
- [`Papers/arxiv_2408_05731/Butterfly.lean`](Papers/arxiv_2408_05731/Butterfly.lean): `Theorem ThmA` (`thmA`, `thmA_uniqueIso`), concrete `GrpCat` zigzag isomorphism theorem (`groupSubfactor_thmA`), and `Lemma butterfly` in arbitrary noetherian forms (`butterfly`, `butterfly_iso`) and `GroupSubfactor` (`groupSubfactor_butterfly`).
- [`Papers/arxiv_2408_05731/Refinement.lean`](Papers/arxiv_2408_05731/Refinement.lean): `StrictSubnormalSeries`, `IsRefinement`, `IsProjectivelyIsomorphic`, `Lemma proj iso terms` (`projIsoTerms_other_eq`, `projIsoTerms_bijection`, `IsProjectivelyIsomorphic.len_eq`, `IsProjectivelyIsomorphic.symm`), Schreier Refinement Theorem (`refinement`, `exists_common_refinement`, `refinement_canonical_isomorphisms`), concrete group specialization (`refinement_grpFormFunctor`), and a non-abelian `DihedralGroup 4` witness (`dihedralFour_refinement_witness`).
- [`Papers/arxiv_2408_05731/Counterexample.lean`](Papers/arxiv_2408_05731/Counterexample.lean): Section 4 (`SecC`) `Multiplicative (ZMod 6)` counterexample disproving Isbell's extra coarsest-refinement claims `(E1)` (`disproof_isbell_E1`, `disproof_isbell_E1_general`) and `(E2)` (`disproof_isbell_E2`, `disproof_isbell_E2_not_coarsest`), plus universal left monotonicity (`projInterval_mono_left`) and failure of the implicit bridge (`disproof_isbell_E1_bridge_fails`).

### Supporting `PaperLib` Foundations

- `PaperLib.CategoryTheory.NoetherianForm.Defs`: Faithful amnestic forms, fiber partial order, Axiom (D), bounded lattice fibers, Axiom (A), embeddings/projections, Axioms (F) and (B), `IsNoetherianForm`, and functorial duality `F.op`.
- `PaperLib.CategoryTheory.NoetherianForm.BasicExt`: Lattice Isomorphism Theorem, Restricted Modular Law, embedding/projection characterizations, `IsRelNormal`, `IsRelNormal.inf_left`, `IsRelNormal.sup`, and Less Restricted Modular Law.
- `PaperLib.CategoryTheory.NoetherianForm.Zigzag`: Zigzags, subobject chasing, exact pullback/pushout squares, Beck–Chevalley reciprocity, pasting laws, zigzag equivalence, and `Induces` / `InducesIso`.
- `PaperLib.CategoryTheory.NoetherianForm.HomomorphismInduction`: Confluence modulo isomorphism of projection–embedding zigzags (`induces_unique`), Homomorphism Induction Theorem (`homomorphismInduction`), and Universal Isomorphism Theorem (`universalIsomorphism`).
- `PaperLib.CategoryTheory.NoetherianForm.GroupForm`: Concrete noetherian form `grpFormFunctor : GrpSubgroupPair ⥤ GrpCat` (`IsNoetherianForm`), characterizations of normal/conormal/relatively normal subgroups, and `DihedralGroup 4` non-vacuity witnesses.

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2408_05731'
lake exe axioms --module 'Papers.arxiv_2408_05731'
```

## Formalization Notes

Notes on mathematical statement discrepancies found while formalizing Kishan Dayaram, Amartya Goswami, and Zurab Janelidze, *Isbell's subfactor projections in a noetherian form* (`arXiv:2408.05731`; Adv. Stud. Euro-Tbil. Math. J., **17**(3), 2024, pp. 63–78) against `DGJ.tex`.

### 1. Omitted conormality hypothesis in `Lemma proj` (Part 1)

- **Compiled source location**: `DGJ.tex`, Section 3, Lemma `Subfactor Projection Lemma` (`\label{proj}`, lines 274–277) and its proof (lines 283–291).
- **Discrepancy**: Part 1 states that for any intervals $X$ and $Y$ in a fiber $\mathsf{Sub}(G)$ of an arbitrary noetherian form,
  $$(YX)Y = XY$$
  assuming only that $X$ is a subfactor ($X^- \lhd X^+$). However, line 287 of the proof invokes the Less Restricted Modular Law (`\label{RML2}`, `lessRestrictedModularLaw_left`) with $Z = Y^+ \wedge X^+$, which requires $Y^+ \wedge X^+$ to be conormal. While every subgroup is conormal in the concrete noetherian form of groups (`grpFormFunctor`), an arbitrary noetherian form (such as the dual form $F^{\mathsf{op}}$) need not satisfy this condition.
- **Formal counterexample**: Verified in `Papers.arxiv_2408_05731.erratum_proj_idem_counterexample` (`Papers/arxiv_2408_05731/Subfactors.lean`). Over the dual noetherian form `grpFormFunctor.op` on `DihedralGroup 4`, taking
  - $X = [X^-, X^+]$ corresponding in group order to $X_{\mathrm{grp}}^+ = \bot \le X_{\mathrm{grp}}^- = \langle \mathrm{sr}\,1 \rangle$ (which is a subfactor in `grpFormFunctor.op` because $\bot$ is normal in $D_4$, hence conormal in the dual form, and every subgroup in the dual form is normal), and
  - $Y = [Y^-, Y^+]$ corresponding in group order to $Y_{\mathrm{grp}}^+ = \langle \mathrm{sr}\,0 \rangle \le Y_{\mathrm{grp}}^- = \langle r^2, \mathrm{sr}\,0 \rangle$,
  yields $((YX)Y)^- \neq (XY)^-$ (in group order, $\langle \mathrm{sr}\,0 \rangle \neq \langle r^2, \mathrm{sr}\,0 \rangle$).
- **Sharp repair**: Add the hypothesis `F.IsConormal (Y.upper ⊓ X.upper)` (or `F.IsConormal Y.upper`, or `Y.IsSubfactor`). Formalized as `Papers.arxiv_2408_05731.subfactorProjection_idem` (with corollaries `subfactorProjection_idem_of_isConormal` and `subfactorProjection_idem_of_isSubfactor`) in `Papers/arxiv_2408_05731/Subfactors.lean`.

### 2. Omitted subfactor hypothesis on $Y$ in `Lemma proj` (Part 2)

- **Compiled source location**: `DGJ.tex`, Section 3, Lemma `Subfactor Projection Lemma` (`\label{proj}`, line 276) and its proof (line 293).
- **Discrepancy**: Part 2 states that $YX$ is a subfactor assuming only that $X$ is a subfactor and $(YX)^+ = Y^+ X$ is conormal. However, line 293 of the proof applies Lemma `meet nor` (`IsRelNormal.inf_left`) to obtain $Y^- \wedge X^+ \lhd Y^+ \wedge X^+$, which requires $Y^- \lhd Y^+$ (i.e., $Y$ must also be a subfactor, not merely an arbitrary interval).
- **Formal counterexample**: Verified in `Papers.arxiv_2408_05731.erratum_proj_isSubfactor_counterexample` (`Papers/arxiv_2408_05731/Subfactors.lean`). In `grpFormFunctor` over `DihedralGroup 4`, taking $X = [\bot, \top]$ (a subfactor) and $Y = [\langle \mathrm{sr}\,0 \rangle, \top]$ (an interval that is not a subfactor since $\langle \mathrm{sr}\,0 \rangle$ is not normal in $D_4$) gives $(YX)^+ = \top$, which is conormal, yet $YX = Y$ is not a subfactor.
- **Sharp repair**: Require `Y.IsSubfactor` alongside `X.IsSubfactor` and `F.IsConormal (projInterval Y X).upper`. Formalized as `Papers.arxiv_2408_05731.isSubfactor_projInterval` in `Papers/arxiv_2408_05731/Subfactors.lean`.

### Downstream Compatibility

- **Section 1 concrete group lemma**: In the concrete noetherian form of groups (`GroupSubfactor`), both arguments are subfactors and every subgroup is conormal, so the introduction lemma holds unconditionally (`groupSubfactor_proj_isSubfactor`, `groupSubfactor_proj_idem`).
- **Section 3 downstream theorems**: `Theorem ThmA` (`thmA`), `Lemma butterfly` (`butterfly`), `Lemma proj iso terms` (`projIsoTerms_other_eq`, `projIsoTerms_bijection`), and `Theorem refinement` (`refinement`) apply `Lemma proj` exclusively to pairs of subfactors under the explicitly stated conormality conditions, and therefore hold unconditionally as written.
- **Section 4 (`SecC`)**: The counterexample in `ZMod 6` disproving Isbell's extra coarsest-refinement claims `(E1)` and `(E2)` is part of the paper itself and is faithfully formalized in `Papers/arxiv_2408_05731/Counterexample.lean`.
