# Dynamical Characterization of Central Sets in Adequate Partial Semigroups (`arXiv:2406.16918v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Pintu Debnath, Sayan Goswami, and Sourav Kanti Patra, *"Dynamical characterization of central sets in adequate partial semigroups"* (`arXiv:2406.16918v1`).

## Source & Attribution

- **Title**: *Dynamical characterization of central sets in adequate partial semigroups*
- **Author(s)**: Pintu Debnath, Sayan Goswami, Sourav Kanti Patra
- **Copyright**: Copyright © 2024 Pintu Debnath, Sayan Goswami, Sourav Kanti Patra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.16918 (`arXiv:2406.16918v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries in `arXiv:2406.16918v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms:

1. **Adequate partial semigroups and the Stone–Čech semigroup $\delta S$** (`PaperLib.Topology.Algebra.BetaSemigroup.Ultralimit`, `PaperLib.Topology.Algebra.BetaSemigroup.PartialSemigroup`, `PaperLib.Topology.Algebra.BetaSemigroup.DeltaSemigroup`):
   - Relational and chosen ultrafilter $p$-limits (`Ultrafilter.HasPLimit`, `Ultrafilter.pLim`), subtype restrictions (`Ultrafilter.restrict`), and iterated ultralimits (`Ultrafilter.pLim_mul`).
   - Partial semigroups (`PartialSemigroup`), adequacy (`PartialSemigroup.IsAdequate`), unitization `WithOne S`, rectangular matrices `PartialSemigroup.RectMatrix R` (non-adequate), ordered nonempty finite subsets `PartialSemigroup.NonemptyFinset α` (adequate for nonempty linear orders without a maximum element), and distinct ordered finite products `PartialSemigroup.orderedFinsetProd`.
   - The closed compact subsemigroup `PartialSemigroup.delta S` ($\delta S \subseteq \beta S$), unique partial operation extension `PartialSemigroup.extendOp`, central sets (`PartialSemigroup.IsCentral`), $\check{c}$-syndetic sets (`PartialSemigroup.IsCSyndetic`), algebraic syndeticity (`PartialSemigroup.IsSyndetic`), and McLeod's separation (`PartialSemigroup.exists_isAdequate_isCSyndetic_not_isSyndetic`).

2. **Combinatorial characterization of syndetic sets** (`Papers/arxiv_2406_16918/Syndeticity.lean`):
   - $\check{a}$-syndetic sets (`Papers.arxiv_2406_16918.IsASyndetic`) and equivalence with algebraic syndeticity in $\delta S$ (`Papers.arxiv_2406_16918.isASyndetic_iff_isSyndetic`).

3. **Topological dynamics of partial semigroup actions and iterated ultralimits** (`Papers/arxiv_2406_16918/PartialDynamics.lean`):
   - Dynamical systems for partial semigroup actions (`Papers.arxiv_2406_16918.PartialDynamicalSystem`) and ultrafilter actions (`PartialDynamicalSystem.ultralimitAction`).
   - Uniformly recurrent points (`IsUniformlyRecurrent`), proximal points (`AreProximal`), dynamically central sets (`IsDynamicallyCentral`), the ultrafilter characterization of proximality (`areProximal_iff_exists_delta_ultralimitAction_eq`), and iterated ultralimit identities (`betaMulDelta_eq_pLim_restrict`, `pLim_betaMulDelta`, `ultralimitAction_betaMulDelta`).

4. **Dynamical characterization of central sets** (`Papers/arxiv_2406_16918/CentralCharacterization.lean`):
   - Minimal-left-ideal characterization of uniform recurrence (`tfae_isUniformlyRecurrent`), existence of proximal uniformly recurrent points (`exists_isUniformlyRecurrent_areProximal`), minimal left ideals for proximal pairs (`exists_isMinimalLeftIdeal_forall_ultralimitAction_eq`), minimal-idempotent characterization (`exists_isMinimalIdempotentElem_ultralimitAction_eq_iff`), symbolic shift dynamical systems (`shiftDynamicalSystem`, `shiftWithOneDynamicalSystem`) together with a formal counterexample to the literal left-shift formulation (`exists_isAdequate_leftShift_not_act_mul`), the main equivalence (`isCentral_iff_isDynamicallyCentral`), its total-semigroup specialization (`semigroup_isCentral_iff_isDynamicallyCentral`), and a non-vacuity witness on `PartialSemigroup.NonemptyFinset ℕ+` (`exists_nontrivial_central_and_dynamicallyCentral_witness`).

## Module Mapping

| Source Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1.1–1.4 Preliminaries (Definitions 1.1–1.12, Theorem 1.6, Examples 1.7, Lemma 1.10, Theorem 1.11) | `PaperLib/Topology/Algebra/BetaSemigroup/{Ultralimit,PartialSemigroup,DeltaSemigroup}.lean`, `Papers/arxiv_2406_16918/PartialDynamics.lean`, `Papers/arxiv_2406_16918/CentralCharacterization.lean` | `PartialSemigroup`, `PartialSemigroup.IsAdequate`, `PartialSemigroup.delta`, `PartialSemigroup.mem_smulUltrafilter_iff`, `PartialSemigroup.mem_betaMulDelta_iff`, `PartialSemigroup.instIsRightTopologicalSemigroupDelta`, `PartialSemigroup.IsCentral`, `SemigroupDynamicalSystem`, `semigroup_isCentral_iff_isDynamicallyCentral` |
| Section 2, Definition 2.2, Lemma 2.3, Definition 2.4, Theorem 2.5, Definition 2.6, Theorem 2.7 | `Papers/arxiv_2406_16918/Syndeticity.lean` | `IsASyndetic`, `isASyndetic_iff_isSyndetic`, `isASyndetic_iff_closure_inter_nonempty` |
| Section 2, Definition 2.1, Definitions 2.8–2.10, Theorem 2.11, Lemma 2.12, Theorems 2.13–2.14, Lemma 2.15, Theorem 2.16, Corollary 2.17 | `Papers/arxiv_2406_16918/PartialDynamics.lean`, `PaperLib/Topology/Algebra/BetaSemigroup/{Ultralimit,DeltaSemigroup}.lean` | `PartialDynamicalSystem`, `IsUniformlyRecurrent`, `AreProximal`, `IsDynamicallyCentral`, `areProximal_iff_exists_delta_ultralimitAction_eq`, `PartialSemigroup.existsUnique_extendOp`, `Ultrafilter.pLim_mul`, `betaMulDelta_eq_pLim_restrict`, `pLim_betaMulDelta`, `ultralimitAction_betaMulDelta` |
| Section 2, Lemma 2.18, Theorem 2.19, Theorem 2.20, Theorem 2.21, Lemma 2.22, Theorem 2.23 | `Papers/arxiv_2406_16918/CentralCharacterization.lean` | `tfae_isUniformlyRecurrent`, `exists_isUniformlyRecurrent_areProximal`, `exists_isMinimalLeftIdeal_forall_ultralimitAction_eq`, `exists_isMinimalIdempotentElem_ultralimitAction_eq_iff`, `shiftDynamicalSystem`, `shiftWithOneDynamicalSystem`, `exists_isAdequate_leftShift_not_act_mul`, `isCentral_iff_isDynamicallyCentral` |

## Formalization Notes

- **Right-multiplication shift in Lemma 2.22 and Theorem 2.23**: In the source preprint, Lemma 2.22 (`main.tex:446-454`) and the necessity direction of Theorem 2.23 (`main.tex:502-508`) write the shift action as $T_s(x)(t) = x(s \cdot t)$ for $t \in \phi(s)$ and $0$ otherwise. Composing these maps fails the action law $T_s \circ T_t = T_{s \cdot t}$ both on noncommutative semigroups and on adequate partial semigroups with restricted domains (for example, on `PartialSemigroup.NonemptyFinset ℕ+` with $s = \{1\}$, $t = \{2\}$, $u = \{3\}$, and $x = \mathbf{1}_{\{\{1, 2, 3\}\}}$, as proved formally under standard Lean axioms in `Papers.arxiv_2406_16918.exists_isAdequate_leftShift_not_act_mul`). Following the standard convention (Hindman–Strauss, Lemma 19.14), the formalization defines `shiftDynamicalSystem` via the right-multiplication shift $T_s(x)(u) = x(u \cdot s)$ for $s \in \phi(u)$ (and $0$ otherwise), and analogously `shiftWithOneDynamicalSystem` on `WithOne S → Fin 2` for Theorem 2.23 (`main.tex:498-520`). This satisfies $T_s \circ T_t = T_{s \cdot t}$ for all $t \in \phi(s)$ on every partial semigroup and yields the full statement of Theorem 2.23 without weakening.
- **Explicit nonemptiness hypothesis in Theorem 1.6**: The total-semigroup specialization `semigroup_isCentral_iff_isDynamicallyCentral` (`main.tex:167-169`) includes an explicit `[Nonempty S]` hypothesis (implicit in the source paper's convention that semigroups are nonempty), which is required because on an empty semigroup `IsDynamicallyCentral ∅` holds vacuously while `Ultrafilter S` is empty.
