# Domain Theory in Univalent Foundations I: Directed Complete Posets and Scott's $D_\infty$

Formalization in Lean 4 of Tom de Jong, *"Domain theory in univalent foundations I: Directed complete posets and Scott's $D_\infty$"* (`arXiv:2407.06952v1`).

## Source & Attribution

- **Title**: *Domain theory in univalent foundations I: Directed complete posets and Scott's $D_\infty$*
- **Author(s)**: Tom de Jong
- **Copyright**: Copyright © 2024 Tom de Jong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.06952 (`arXiv:2407.06952v1`); arXiv cs.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Foundations

This formalization covers all mathematical definitions, examples, lemmas, propositions, and theorems across Sections 2–8 of `arXiv:2407.06952v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all declarations placed inside `namespace Papers.arxiv_2407_06952`.

- **Universe-tracked propositions, powersets, and truncations**: Propositions at universe level $u$ are represented by `PropU.{u}` in `Type (u + 1)` with `Type u` subsingleton carriers, $\mathcal{V}$-powersets by `Powerset.{u, v} X`, and propositional truncation elimination for weakly constant maps into sets (`truncRecOfConst`) via `Trunc`.
- **Universe-indexed dcpos and Scott continuous maps**: Preorders, posets, $\mathcal{V}$-dcpos (`DCPO.{v, u, t}`), pointed dcpos (`PointedDCPO.{v, u, t}`), local smallness, $\Omega_{\mathcal{V}}$ and $\mathcal{P}_{\mathcal{V}}(X)$ as pointed dcpos, $\omega$-completeness, Scott continuous maps, semidirected and propositional suprema, dcpo isomorphisms, and Scott continuous retracts.
- **Constructive lifting**: The constructive reduction from $\omega$-completeness of $\mathbb{N}_\bot$ to Bishop's LPO (`flat_nat_omegaComplete_implies_LPO`), the lifting monad `Lifting.{v, u}`, the equivalence $\mathcal{L}_{\mathcal{V}}(X) \simeq X + \mathbf{1}$ iff excluded middle holds (`lifting_equiv_iff_lem`), and the free pointed $\mathcal{V}$-dcpo universal properties for both sets (`Lifting.liftHom`) and $\mathcal{V}$-dcpos (`Lifting.dcpoLiftHom`).
- **Products, exponentials, bilimits, and Scott's $D_\infty$**: Binary products, separate-vs-joint Scott continuity, exponentials $E^D$, Kleene's least fixed point theorem (`PointedDCPO.lfp`, `PointedDCPO.lfpHom`), directed bilimits of embedding-projection pairs (`Bilimit`, limit and colimit universal properties, local smallness preservation), and the construction of Scott's $D_\infty : \mathrm{DCPO}_{0,1,1}$ together with the isomorphism $D_\infty \cong D_\infty^{D_\infty}$ (`ScottDInfty.dInftyIsoSelfExp`) and nontriviality (`ScottDInfty.instNontrivialDInfty`).

## Module Map

| Paper Section | Lean Module | Main Contents |
|:--- |:--- |:--- |
| Section 2 (`sec:foundations`) | [Foundations.lean](Papers/arxiv_2407_06952/Foundations.lean) | `IsProp`, `IsSet`, `isSet_of_weaklyConstEndo`, `truncRecOfConst`, `IsSmall`, `PropU`, `Powerset` |
| Section 3 (`sec:dcpos`) | [Dcpo.lean](Papers/arxiv_2407_06952/Dcpo.lean) | `PreorderU`, `PosetU`, `posets_are_sets`, `IsSemidirected`, `IsDirected`, `IsSupremum`, `DCPO`, `PointedDCPO`, `DCPO.IsLocallySmall`, `omegaPointedDCPO`, `powersetPointedDCPO`, `DCPO.chainSup` |
| Section 4 (`sec:Scott-continuous-maps`) | [ScottContinuous.lean](Papers/arxiv_2407_06952/ScottContinuous.lean) | `IsScottContinuous`, `DCPOHom`, `IsScottContinuous.monotone`, `isScottContinuous_iff_le_sup`, `IsStrict`, `PointedDCPO.semidirectedSup`, `PointedDCPO.propSup`, `DCPOIso`, `ContinuousRetract` |
| Section 5 (`sec:lifting`) | [Lifting.lean](Papers/arxiv_2407_06952/Lifting.lean) | `NatBot`, `flat_nat_omegaComplete_implies_LPO`, `Lifting`, `lifting_equiv_iff_lem`, `lifting_eq_iff`, `Lifting.kleisli`, `Lifting.pointedDCPO`, `Lifting.liftHom`, `Lifting.dcpoPointedDCPO`, `Lifting.dcpoLiftHom` |
| Section 6 (`sec:products-and-exponentials`) | [ProductsExponentials.lean](Papers/arxiv_2407_06952/ProductsExponentials.lean) | `DCPO.prod`, `DCPO.prodMkHom`, `isScottContinuous_prod_iff`, `DCPO.exp`, `DCPO.evalHom`, `DCPO.curryHom`, `PointedDCPO.lfp`, `PointedDCPO.lfpHom` |
| Section 7 (`sec:bilimits`) | [Bilimits.lean](Papers/arxiv_2407_06952/Bilimits.lean) | `IsDeflation`, `EPPair`, `DirectedEPDiagram`, `Bilimit`, `Bilimit.dcpo`, `Bilimit.projInfty`, `Bilimit.kappa`, `Bilimit.rho`, `Bilimit.embInfty`, `Bilimit.epPairInfty`, `Bilimit.coneHom`, `Bilimit.coconeHom`, `Bilimit.isLocallySmall` |
| Section 8 (`sec:Scott-D-infty`) | [ScottDInfty.lean](Papers/arxiv_2407_06952/ScottDInfty.lean) | `ScottDInfty.scottD`, `ScottDInfty.scottStepEP`, `ScottDInfty.scottEP`, `ScottDInfty.dInfty`, `ScottDInfty.pointedDInfty`, `ScottDInfty.phi`, `ScottDInfty.psi`, `ScottDInfty.dInftyIsoSelfExp`, `ScottDInfty.instNontrivialDInfty` |
| Umbrella | [arxiv-2407.06952.lean](Papers/arxiv_2407_06952/) | Re-exports all modules of the formalization |
