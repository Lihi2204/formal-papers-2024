# Boolean Gates Based on Liquid Marbles (`arXiv:2405.17180`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package is a Lean 4 formalization of Luca Cavenaghi, Sandro Erba, and Claudio Zandron,
*"Boolean Gates Based on Liquid Marbles"* (`arXiv:2405.17180`), proving all gate constructions,
truth tables, marble-conservation balances, worked simulation traces, and reversible/conservative
circuit universality unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Boolean Gates Based on Liquid Marbles*
- **Author(s)**: Luca Cavenaghi, Sandro Erba, Claudio Zandron
- **Copyright**: Copyright © 2024 Luca Cavenaghi, Sandro Erba, Claudio Zandron (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.17180 (`arXiv:2405.17180v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2405_17180` and are re-exported by
`Papers/arxiv_2405_17180.lean`:

| Module | Scope |
| :--- | :--- |
| `Papers/arxiv_2405_17180/InteractionGate.lean` | Weber number `We = r D v² / s`, 60% surface-energy coalescence criterion, five-channel pre-scalpel mass conservation, six-lane post-scalpel interaction gate, and the recalled half-adder and cascaded 1-bit full-adder (`main.tex:75-125`). |
| `Papers/arxiv_2405_17180/StandardGates.lean` | Liquid-marble `AND`, `XOR`, `OR`, `NOT` (sensor/syringe and interaction-gate variants), `NAND`, and `NOR` (chained `OR + NOT` and concatenated-`NOT` variants), marble-conservation balances, irreversibility and non-conservativity of standard gates, and `Cslib.Circuits` completeness (`main.tex:126-238`). |
| `Papers/arxiv_2405_17180/ReversibleGates.lean` | Reversibility (`Function.Bijective`) and conservativity (`Cslib.BitString.weight` invariance), Toffoli gate (`Table 1`, `AND + XOR` LM realization, universality in `Cslib.Circuits`), and Fredkin gate (`Table 2`, standard-gate realization with internal waste, and direct two-interaction-gate realization with clash-free joins, zero waste, and both worked simulation traces; `main.tex:240-371`). |
| `Papers/arxiv_2405_17180/ConservativeUniversality.lean` | `Cslib.Circuits` completeness of the direct LM Fredkin gate, physical `FredkinNetwork` compilation of arbitrary De Morgan circuits (`≤ 3 * c.size` constant ancilla tracks, `≤ 4 * c.size` interaction gates), universal strictly conservative and reversible computation without adding or removing liquid marbles at runtime, and an explicit 5-track `NAND` witness (`main.tex:101,338,370,380`). |
| `Papers/arxiv_2405_17180.lean` | Top-level re-export umbrella for the package. |

## Paper-to-Lean Correspondence

| Source location (`main.tex`) | Content | Lean declaration(s) in `Papers.arxiv_2405_17180` |
| :--- | :--- | :--- |
| Section 1 (`main.tex:87-96`) | Weber number `We = r D v² / s`, 60% coalescence threshold, `0.21 m/s` vs `0.29 m/s` velocity ordering | `weberNumber`, `weberNumber_nonneg`, `weberNumber_pos`, `weberNumber_strictMono_vel`, `weberNumber_experimental_velocities_lt`, `coalescenceCondition`, `CollisionMode`, `collisionModeOfEnergy`, `collisionModeOfEnergy_eq_merge_iff`, `collisionModeOfEnergy_eq_rebound_iff` |
| Sections 1–2 (`main.tex:96-125,142-148`) | Five-channel interaction gate, double-mass coalescence, hydrophobic scalpel, six-lane unit-marble conservation | `RawChannel`, `rawInteractionMass`, `rawInteractionMass_center_merge`, `sum_rawInteractionMass`, `InteractionOutput`, `interactionGate`, `interactionGate_collLeft`, `interactionGate_collRight`, `interactionGate_collLeft_disjoint`, `interactionGate_collRight_disjoint`, `interactionGate_marbleCount`, `interactionGate_weight_eq_input` |
| Section 1 (`main.tex:98`) | Single-gate half-adder and cascaded two-gate 1-bit full-adder | `halfAdderSum`, `halfAdderCarry`, `halfAdder_spec`, `fullAdderSum`, `fullAdderCarry`, `fullAdder_carries_disjoint`, `fullAdder_spec` |
| Section 3 (`main.tex:140-155`) | `AND` gate, waste channel, and four input cases (a)–(d) | `andGate`, `andWasteCount`, `andGate_eq`, `andGate_output_count`, `andGate_marble_balance`, `andGate_cases` |
| Section 3 (`main.tex:157-167`) | `XOR` gate and clash-free outer-channel output | `xorGate`, `xorWasteCount`, `xorGate_eq`, `xorGate_output_disjoint`, `xorGate_output_count`, `xorGate_marble_balance` |
| Section 3 (`main.tex:169-176`) | `OR` gate and clash-free channel join | `orGate`, `orWasteCount`, `orGate_eq`, `orGate_output_count`, `orGate_marble_balance` |
| Section 3 (`main.tex:178-188`) | Motion-sensor and syringe `NOT` gate | `SensorNotOutput`, `notSensorGate`, `notSensorGate_output`, `notSensorGate_marble_balance` |
| Section 3 (`main.tex:190-205`) | Interaction-gate `NOT` with constant control marble and unreachable rightmost path | `notInteractionGate`, `notInteractionWasteCount`, `notInteraction_outerRight_false`, `notInteractionGate_eq`, `notInteractionGate_marble_balance` |
| Section 3 (`main.tex:207,219-226`) | Chained `NAND` gate (`AND + NOT`) and single unassisted interaction-gate zero-preservation | `nandGate`, `nandWasteCount`, `nandGate_eq`, `nandGate_marble_balance`, `single_interactionGate_routing_false_false` |
| Section 3 (`main.tex:209-210,228-236`) | Chained `OR + NOT` `NOR` gate and alternative two-concatenated-`NOT` `NOR` gate with single control marble | `norChainedGate`, `norChainedGate_eq`, `norChainedGate_marble_balance`, `norAltGate`, `norAltGate_eq`, `norAltGate_marble_balance`, `norAltGate_eq_norChainedGate` |
| Abstract, Section 1 & Section 3 (`main.tex:64-65,100-101,129`) | Irreversibility and non-conservativity of standard gates; circuit completeness of the standard LM basis | `andGate_not_injective`, `xorGate_not_injective`, `orGate_not_injective`, `nandGate_not_injective`, `norAltGate_not_injective`, `notInteractionGate_bijective`, `standard_gates_not_conservative`, `lmStandardSignature`, `lmStandardInterpretation_simulates_boolean`, `lmStandardInterpretation_isComplete` |
| Section 4 (`main.tex:244,307`) | Reversibility (bijectivity) and conservativity (`1`-bit / LM count preservation) | `IsReversible`, `IsConservative`, `isReversible_iff`, `isConservative_iff`, `IsReversible.comp`, `IsConservative.comp` |
| Section 4 (`main.tex:250-303`, Table 1) | Toffoli gate truth table, reversibility, non-conservativity, `AND + XOR` LM realization, `(1,1,0)` example, universality | `toffoliGate`, `toffoliGate_truthTable`, `toffoliGate_involutive`, `toffoliGate_isReversible`, `toffoliGate_not_isConservative`, `lmToffoliGate`, `lmToffoliGate_eq`, `lmToffoliGate_example_110`, `toffoliInterpretation_simulates_boolean`, `toffoliInterpretation_isComplete` |
| Section 4 (`main.tex:304-348`, Table 2) | Fredkin gate truth table, parallel/swap semantics, reversibility, conservativity, standard-gate realization and internal waste | `fredkinGate`, `fredkinGate_truthTable`, `fredkinGate_parallel_of_control_true`, `fredkinGate_swap_of_control_false`, `fredkinGate_involutive`, `fredkinGate_isReversible`, `fredkinGate_isConservative`, `lmStandardFredkinGate`, `lmStandardFredkinGate_eq`, `lmStandardFredkinGate_internal_waste_pos` |
| Section 4 (`main.tex:350-370`) | Direct two-interaction-gate Fredkin gate: correctness across both collision regimes, clash-free joins, zero waste, `(0,1,0)` and `(1,0,1)` traces | `DirectFredkinTrace`, `directFredkinTrace`, `directFredkinGate`, `directFredkinGate_eq`, `directFredkinGate_isReversible`, `directFredkinGate_isConservative`, `directFredkinTrace_clashFree`, `directFredkinTrace_zero_waste`, `directFredkinTrace_example_010`, `directFredkinTrace_example_101` |
| Sections 1, 4 & 5 (`main.tex:101,338,370,380`) | Universal reversible and strictly marble-conserving computation using only direct LM Fredkin gates and fixed initial marbles | `fredkinInterpretation_simulates_boolean`, `fredkinInterpretation_isComplete`, `PlacedFredkinGate`, `FredkinNetwork`, `FredkinNetwork.eval_mode_independent`, `FredkinNetwork.eval_isReversible`, `FredkinNetwork.eval_isConservative`, `compile_boolean_program`, `compile_boolean_circuit`, `exists_conservative_reversible_lm_circuit_computes`, `nand_conservative_network_witness` |

## Upstream Library Reuse

This formalization builds directly on canonical upstream carriers and completeness theorems:

- `Cslib.Foundations.Data.BitString` (`Cslib.BitString`, `Cslib.BooleanFunction`)
- `CslibFrontier.Foundations.Data.BitString.Weight` (`Cslib.BitString.weight`, `Cslib.BitString.weight_eq_sum_toNat`, `Cslib.BitString.weight_comp_equiv`)
- `Cslib.Computability.Circuit.Basic`, `Cslib.Computability.Circuit.Boolean.Basic`, `Cslib.Computability.Circuit.Boolean.Complexity`, and `Cslib.Computability.Circuit.Simulation` (`Cslib.Circuits.Circuit`, `Cslib.Circuits.Program`, `Cslib.Circuits.Signature`, `Cslib.Circuits.Interpretation`, `Cslib.Circuits.Interpretation.Simulates`, `Cslib.Circuits.Interpretation.IsComplete`, and `Cslib.Circuits.Boolean.interpretation`'s completeness instance)

## Formalization Notes

- The staged arXiv source contains `main.tex` without the external `.jpg` figure files referenced by `\includegraphics`. All gate constructions, channel routings, truth tables (`Table 1` and `Table 2`), and worked simulation traces (`(1, 1, 0)` for Toffoli; `(0, 1, 0)` and `(1, 0, 1)` for the direct Fredkin gate) are formalized directly from the prose descriptions and tables in `main.tex`.
- For the first (non-internally-conservative) Fredkin implementation from standard gates (`main.tex:340-348`, Fig. `fig:FredkinGate`), the formalization models the canonical multiplexer decomposition `y₁ = OR(AND(u, x₁), AND(NOT u, x₂))`, `y₂ = OR(AND(NOT u, x₁), AND(u, x₂))` over Section 3's liquid-marble `NOT`, `AND`, and `OR` gates, exhibiting both exact functional agreement with `Table 2` and strictly positive internal waste (`lmStandardFredkinGate_internal_waste_pos`).
- No mathematical discrepancies were found in the compiled text of `arXiv:2405.17180`; every formalized claim holds unconditionally under standard Lean axioms.
