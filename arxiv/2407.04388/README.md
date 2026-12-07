# On a problem of Nathanson on non-minimal additive complements

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shi-Qiang Chen and Yuchen Ding, *On a problem of Nathanson on non-minimal additive complements* (`arXiv:2407.04388`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

## Source & Attribution

- **Title**: *On a problem of Nathanson on non-minimal additive complements*
- **Author(s)**: Shi--Qiang Chen, Yuchen Ding
- **Copyright**: Copyright © 2024 Shi--Qiang Chen, Yuchen Ding (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.04388 (`arXiv:2407.04388v2`, submitted 2024-07-05); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, proposition, example, remark, and cited background theorem in `main.tex` (`arXiv:2407.04388`, submitted 2024-07-05) is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Open Problems 1 and 2 are stated as open questions in the paper and are not proved.

## Section-to-Module Mapping

All paper-specific declarations live in `namespace Papers.arxiv_2407_04388` and are re-exported by [`Papers/arxiv_2407_04388.lean`](Papers/arxiv_2407_04388/). Shared additive-complement definitions and cited classical theorems live in `PaperLib.Combinatorics.Additive.MinimalComplement.*`.

| Paper item (`main.tex`) | Module | Declaration(s) |
|:--- |:--- |:--- |
| Definitions of additive complement, minimal complement, symmetries, residues, eventual periodicity (Sec. 1) | `PaperLib.Combinatorics.Additive.MinimalComplement.Defs` | `MinimalComplement.IsAddComplement`, `MinimalComplement.IsMinimalAddComplement`, `MinimalComplement.HasMinimalAddComplement`, `MinimalComplement.hasMinimalAddComplement_neg_iff`, `MinimalComplement.hasMinimalAddComplement_vadd_iff`, `MinimalComplement.exists_shift_subset_pos_of_bddBelow_nonempty`, `Set.modResidues`, `Set.IsEventuallyPeriodic` |
| Nathanson's theorem, Chen–Yang Theorem A, Theorem B(a) (`\label{THMB}`(a)) (Sec. 1) | `PaperLib.Combinatorics.Additive.MinimalComplement.Enumeration` | `MinimalComplement.IsAddComplement.exists_subset_isMinimalAddComplement_of_finite`, `MinimalComplement.HasMinimalAddComplement.of_finite_nonempty`, `MinimalComplement.HasMinimalAddComplement.of_not_bddBelow_not_bddAbove`, `MinimalComplement.HasMinimalAddComplement.of_strictMono_limsup_gaps` |
| Eventually periodic normal form (`\eqref{eq1}`), Kiss–Sándor–Yang Theorem D & Theorem E (Sec. 1) | `PaperLib.Combinatorics.Additive.MinimalComplement.Periodic` | `Set.eventuallyPeriodicSet`, `Set.IsEventuallyPeriodic.exists_shift_eq_eventuallyPeriodicSet`, `MinimalComplement.exists_modResidues_of_hasMinimalAddComplement_eventuallyPeriodic`, `MinimalComplement.hasMinimalAddComplement_of_modResidues_eventuallyPeriodic` |
| Theorem 1 (`\label{thm1}`, Sec. 1 & Sec. 2) and Chen–Yang Theorem B(b) (`\label{THMB}`(b)) | [`Papers/arxiv_2407_04388/GapCriterion.lean`](Papers/arxiv_2407_04388/GapCriterion.lean) | `chen_ding_theorem1`, `chen_yang_theoremB_b` |
| Example 1, Remark 1, and Kiss–Sándor–Yang remark (Sec. 1) | [`Papers/arxiv_2407_04388/GapExamples.lean`](Papers/arxiv_2407_04388/GapExamples.lean) | `example1Set`, `example1_complement_eq`, `example1_gap_bounds`, `example1_not_hasMinimalAddComplement`, `theorem1_implies_limsup_complement_gaps_eq_top`, `remark1Set`, `remark1_sharpness`, `remark1Set_hasMinimalAddComplement` |
| Eventual-periodicity gap bound (Sec. 1), Proposition 1 (`\label{thm2}`, Sec. 3), and Theorem 2 (`\label{newtheorem}`, Sec. 1 & Sec. 3) | [`Papers/arxiv_2407_04388/PeriodicCriterion.lean`](Papers/arxiv_2407_04388/PeriodicCriterion.lean) | `limsup_gaps_le_of_isEventuallyPeriodic`, `empty_or_bddBelow_not_bddAbove_of_add_ray_nonminimal`, `chen_ding_proposition1`, `add_ray_nonminimal_nat_mul`, `chen_ding_theorem2`, `theorem2_witness_nonempty_infinite` |
