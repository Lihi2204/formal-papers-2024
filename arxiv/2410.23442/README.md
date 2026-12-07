# Étale Algebras over Finite Heyting Algebras (`arXiv:2410.23442v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Kuznetsov Evgeny, *Étale algebras over finite Heyting algebras* (`arXiv:2410.23442v1`).

## Formalization Notes

**Source**: Kuznetsov Evgeny, *Étale algebras over finite Heyting algebras*, `arXiv:2410.23442v1`.

- **Corollary 4.14 (finite colimits in $\mathbf{\acute{E}t}(H)$)**: The source statement states that for a finite Heyting algebra $H$, all finite colimits in $\mathbf{\acute{E}t}(H)$ coincide with those computed in the category of bounded distributive lattices. As the dual of Lemma 4.13 (finite limits in $\mathbf{LH}_{\mathbf{E}}/X$ computed in ordered spaces *over* $X$), the exact algebraic dual is that the forgetful functor $\mathbf{\acute{E}t}(H) \to H/\mathbf{BddDistLat}$ (`Under (BddDistLat.of H)`) preserves all finite colimits (`instPreservesFiniteColimitsEtaleToUnderBddDistLat`). Into the unbased category `BddDistLat`, empty colimits (initial objects: $H$ in $\mathbf{\acute{E}t}(H)$ vs. the two-element Boolean algebra $\mathbf{2}$ in `BddDistLat`) and discrete binary coproducts (pushouts over $H$ vs. coproducts in `BddDistLat`) are not preserved in general when $H \not\cong \mathbf{2}$; accordingly, the formalization proves preservation of all *connected* finite colimits along $\mathbf{\acute{E}t}(H) \to \mathbf{BddDistLat}$ (`instPreservesConnectedFiniteColimitsEtaleToBddDistLat`), matching Corollary 4.12 for binary coproducts as pushouts over $H$.

## Source & Attribution

- **Title**: *Etale algebras over finite Heyting algebras*
- **Author(s)**: Kuznetsov Evgeny
- **Copyright**: Copyright © 2024 Kuznetsov Evgeny (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.23442 (`arXiv:2410.23442`); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- **Coverage**: Formalizes all compiled definitions, lemmas, propositions, corollaries, diagrams (Figures 1 and 2), and the ordinal counterexample in `main.tex` (Sections 1–5, `arXiv:2410.23442v1`), all placed inside `namespace Papers.arxiv_2410_23442`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

### Supporting Library Module (`PaperLib`)

- `PaperLib/Logic/NonClassical/PriestleyDuality.lean`: Paper-independent Priestley duality for bounded distributive lattices (`PriestleySpace.Spectrum`, `Order.PartOrdTopCat`, `Order.PriestleyCat`, `BddDistLat.priestleyDuality`), explicit small limits in `Order.PartOrdTopCat` and `Order.PriestleyCat`, colimits in `BddDistLat`, compatibility with `EsakiaCat` and `HeytAlg`, and finite non-Boolean separation witnesses.

### Paper Modules (`Papers/arxiv_2410_23442`)

- `Papers/arxiv_2410_23442.lean`: Top-level module re-exporting the complete formalization.
- `Papers/arxiv_2410_23442/Defs.lean`: Stone spaces, Priestley/Esakia duality background, closedness of principal upsets/downsets, $p$-morphisms and strict $p$-morphisms (including the cancellation lemma), local homeomorphisms, slice/coslice categories, $\mathbf{LH}_{\mathbf{E}}/X$ (`EsakiaLocalHomeoOver`), étale Heyting $H$-algebras $\mathbf{\acute{E}t}(H)$ (`IsEtaleHeytingHom`, Tarski $\mathrm{HSP}$ equivalence `isEtaleHeytingHom_iff_inductiveEtaleHeytingHom`, `EtaleHeytingAlg`), the étale axiom $(\acute{E}t)_H$ (`ValidatesEtaleAxiom`, `EtaleAxiomAlg`), copresheaves, and poset categories.
- `Papers/arxiv_2410_23442/OrderedLocalHomeo.lean`: Principal-upset characterizations of monotonicity and $p$-morphisms, Alexandroff upset-topology continuity and openness, strict $p$-morphism criteria from simultaneous ordinary/upset local homeomorphisms, invertibility of continuous strict $p$-morphisms on principal upsets, and local-section decomposition of clopen upsets.
- `Papers/arxiv_2410_23442/StonePresheaves.lean`: Validity of $(\acute{E}t)_H$ on $\mathbf{\acute{E}t}(H)$ for finite $H$, bi-implication criteria for strict $p$-morphisms, dual equivalences between $\mathbf{LH}_{\mathbf{E}}/X$ and $\mathcal{V}_{(\acute{E}t)_{H_X}}$, and the Grothendieck equivalence $\mathbf{LH}_{\mathbf{E}}/X \simeq \mathbf{S}^X$ (`esakiaLocalHomeoEquivStonePresheaf`).
- `Papers/arxiv_2410_23442/EtaleDualityAndColimits.lean`: Subfunctors and categorical images, étaleness of Grothendieck projections $\pi_F^*$, the full finite-base equivalence cycle $\mathbf{\acute{E}t}(H) \simeq \mathcal{V}_{(\acute{E}t)_H} \simeq (\mathbf{LH}_{\mathbf{E}}/X_H)^{\mathrm{op}} \simeq (\mathbf{S}^{X_H})^{\mathrm{op}}$ (`isEtaleHeytingHom_iff_validatesEtaleAxiom`, `etaleEquivAxiomAlg`, `stonePresheafDualEquivEtaleHeytingAlg`), preservation of finite limits along $\mathbf{LH}_{\mathbf{E}}/X \hookrightarrow \mathbf{PartOrdTop}/X$, finite colimits in $\mathbf{\acute{E}t}(H)$ (`instPreservesFiniteColimitsEtaleToUnderBddDistLat`, `instPreservesConnectedFiniteColimitsEtaleToBddDistLat`), and binary coproducts in $\mathbf{\acute{E}t}(H)$ as pushouts in `BddDistLat` (`etaleCoprodIsPushoutInBddDistLat`).
- `Papers/arxiv_2410_23442/InfiniteCase.lean`: Surjectivity of restriction to closed upper subspaces and étaleness of $f^*$ for arbitrary continuous strict $p$-morphisms (`IsStrictPMorphism.isEtaleHeytingHom_comapHeytingHom`), together with the infinite-base counterexample $\pi : \omega + 2 \to \omega + 1$ whose dual $\pi^* : H_{\omega + 1} \to H_{\omega + 2}$ belongs to $\mathbf{\acute{E}t}(H_{\omega + 1})$ (via the subquotient $A/\mathcal{F} \simeq_{\mathrm{o}} H'$) even though $\pi$ is not strict (`exists_esakiaHom_isEtaleHeytingHom_not_isStrictPMorphism`), plus a non-Boolean finite benchmark on `Fin 3`.

## Build & Verification

- `lake build PaperLib.Logic.NonClassical.PriestleyDuality`
- `lake exe runLinter --no-build PaperLib.Logic.NonClassical.PriestleyDuality`
- `lake exe axioms --module Papers.arxiv_2410_23442`
