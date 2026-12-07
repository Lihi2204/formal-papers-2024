# Diagonal operator decomposition on restricted topologies via enumeration of quantum state subsets (`arXiv:2403.02109`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jan Tułowiecki, Łukasz Czerwiński, Konrad Deka, Jan Gwinner, Witold Jarnicki, and Adam Szady, *"Diagonal operator decomposition on restricted topologies via enumeration of quantum state subsets"* (`arXiv:2403.02109`).

Every compiled mathematical definition, lemma, proposition, theorem, corollary, Appendix A identity, and Section 5.1 observation in `the paper (`arXiv:2403.02109`)` is formalized in `namespace Papers.arxiv_2403_02109` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Diagonal operator decomposition on restricted topologies via enumeration of quantum state subsets*
- **Author(s)**: Jan Tułowiecki, Łukasz Czerwiński, Konrad Deka, Jan Gwinner, Witold Jarnicki, Adam Szady
- **Copyright**: Copyright © 2024 Jan Tułowiecki, Łukasz Czerwiński, Konrad Deka, Jan Gwinner, Witold Jarnicki, Adam Szady (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.02109v1 (`arXiv:2403.02109v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

This formalization builds directly on canonical upstream libraries rather than re-defining quantum circuits or Gray codes:

- `CslibFrontier.Computability.Circuit.Quantum.Basic` and `CslibFrontier.Computability.Circuit.Quantum.GateMatrix`: `Cslib.Quantum.{Qubits, Gate, PlacedGate, Circuit, ket, Gate.cnot, Gate.cnot_apply, Circuit.matrix, Circuit.eval, Circuit.run}` for exact `n`-qubit unitary semantics of phase + `CX` circuits.
- `PaperLib.Combinatorics.Words.GrayCode`: `PaperLib.Coding.binaryReflectedGrayCode`, `PaperLib.Coding.isGrayCode_binaryReflectedGrayCode`, `(PaperLib.Coding.isGrayCode_binaryReflectedGrayCode _).bijective`, and `PaperLib.Coding.binaryReflectedGrayCode_zero_eq_zero` for the Gray-code construction in the fully-connected NPA theorem (`thm:npa-fully-connected`).
- `Mathlib`: `SimpleGraph`, `Matrix`, `ZMod 2`, `Polynomial`, `AdjoinRoot`, `FiniteField`, `Asymptotics.IsTheta`, and linear independence / order-of-element APIs.

## Module Structure

- `Papers/arxiv-2403.02109.lean`: Umbrella module re-exporting all eight submodules.
- `Papers/arxiv-2403.02109/Defs.lean`: Phase/`CX` quantum gates, generic diagonal circuits, wire signatures, `lem:vkt-linear-independence`, `linearGraph`/`circularGraph`, SPA/WPA/NPA variants, and `cor:variants-inequalities`.
- `Papers/arxiv-2403.02109/GeneralCase.lean`: `lem:vkt-upper-bound`, exact quantum circuit execution, Appendix A Walsh–Hadamard inversion (`sec:hat-theta`), `thm:simplify-phase-gates`, `cor:phase-gate-count`, `cor:cx-lower-bound`, and the Section 5.1 observation.
- `Papers/arxiv-2403.02109/FullyConnected.lean`: `thm:wpa-lower-bound`, `thm:npa-fully-connected`, `cor:wpa-npa-fully-conn`, fully-connected SPA optimality, and the `n = 2` separation witness `exact_genericDiagonal_minCX_ne_minSPA_two`.
- `Papers/arxiv-2403.02109/LinearGray.lean`: `V(i, j)` circuits (`lem:vij-circuit`), recursive `GRAY_n` (`lem:gray-circuit` and exact gate count), and `thm:linear-spa-upper-bound`.
- `Papers/arxiv-2403.02109/LinearGrayOptimal.lean`: Optimality of `GRAY_n` among linear-topology circuits not using the middle wire as control.
- `Papers/arxiv-2403.02109/LinearReachability.lean`: Linear-topology basis reachability in `≤ 2n²` gates (`thm:reachability-upper-bound`) and `Θ(2ⁿ)` linear-topology NPA complexity.
- `Papers/arxiv-2403.02109/CircularTopology.lean`: Trinomial shift-transvection theory (`charpoly_circMatrix_eq_trinomial`), `circle_topo_thm`, primitive-trinomial coprimality and WPA existence, `cor:spa_circle_optimal`, and `cor:circle_not_primitive`.
- `Papers/arxiv-2403.02109/Witnesses.lean`: Unconditional non-degenerate intended-domain non-vacuity witnesses (`witness_primitive_trinomial_3`, `witness_grayCircuit_optimal_3`, `witness_generic_diagonal_2`).

## Main Formalized Results

All declarations below are in `namespace Papers.arxiv_2403_02109`.

| Paper item (`main.tex` location) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition (Wire signature, `main.tex:136-146`) | `wireSignature`, `achievedSignatures` | `Defs.lean` |
| Lemma `lem:vkt-upper-bound` (`main.tex:149-162`) | `achievedSignatures_card_le`, `phaseCXAchievedSignatures_card_le` | `GeneralCase.lean` |
| Proposition `thm:simplify-phase-gates` (`main.tex:178-197`) | `simplifyPhaseCX`, `simplify_phase_gates` | `GeneralCase.lean` |
| Corollary `cor:phase-gate-count` (`main.tex:199-202`) | `phaseGateCount_simplifyPhaseCX_le`, `simplifyGeneric_isGenericDiagonal_and_phaseCount` | `GeneralCase.lean` |
| Corollary `cor:cx-lower-bound` (`main.tex:204-212`) | `cxCount_ge_of_enumeratesNonzero`, `cxCount_ge_of_isGenericDiagonalUpToPerm`, `minCXGenericDiagonalUpToPerm_eq_minSPA`, `minCXGenericDiagonal_eq_minNPA` | `GeneralCase.lean` |
| Lemma `lem:vkt-linear-independence` (`main.tex:230-240`) | `wireSignature_linearIndependent`, `wireSignature_span`, `wireSignatureBasis` | `Defs.lean` |
| Corollary `cor:variants-inequalities` (`main.tex:298-303`) | `variants_inequalities` | `Defs.lean` |
| Theorem `thm:wpa-lower-bound` (`main.tex:312-327`) | `wpa_length_ge` | `FullyConnected.lean` |
| Theorem `thm:npa-fully-connected` (`main.tex:329-339`) | `fullyConnectedNPA`, `fullyConnectedNPA_isNPASolution`, `minNPA_fullyConnected` | `FullyConnected.lean` |
| Corollary `cor:wpa-npa-fully-conn` (`main.tex:351-359`) | `minWPA_eq_minNPA_fullyConnected` | `FullyConnected.lean` |
| Theorem (Fully-connected SPA, `main.tex:363-373`) | `fullyConnectedSPA`, `fullyConnectedSPA_isSPASolution`, `minSPA_fullyConnected` | `FullyConnected.lean` |
| Definition (`V` circuit, `main.tex:389-400`) | `vCircuit` | `LinearGray.lean` |
| Lemma `lem:vij-circuit` (`main.tex:414-437`) | `vCircuit_length`, `vCircuit_respects_linear`, `vCircuit_ctrl_ne_targ`, `applyCXCircuitFinal_vCircuit` | `LinearGray.lean` |
| Lemma `lem:gray-circuit` (`main.tex:473-495`) | `grayCircuit`, `grayCircuit_respects_linear`, `grayCircuit_middle_not_ctrl`, `grayCircuit_spec` | `LinearGray.lean` |
| Lemma (`GRAY_n` length, `main.tex:497-513`) | `grayCircuit_length_int`, `grayCircuit_length_rat` | `LinearGray.lean` |
| Theorem `thm:linear-spa-upper-bound` (`main.tex:515-563`) | `linearSPACircuit`, `linearSPACircuit_isSPASolution`, `linearSPACircuit_length_rat`, `linear_spa_upper_bound` | `LinearGray.lean` |
| Theorem (`GRAY_n` optimality, `main.tex:565-613`) | `grayCircuit_optimal` | `LinearGrayOptimal.lean` |
| Theorem `thm:reachability-upper-bound` (`main.tex:617-685`) | `linear_reachability_to_std`, `linear_reachability_upper_bound`, `linear_reachability_basis_to_basis` | `LinearReachability.lean` |
| Theorem (Linear NPA `Θ(2ⁿ)`, `main.tex:687-697`) | `linear_npa_upper_bound`, `linear_npa_isTheta` | `LinearReachability.lean` |
| Theorem `circle_topo_thm` (`main.tex:703-767`) | `charpoly_circMatrix_eq_trinomial`, `circle_topo_thm` | `CircularTopology.lean` |
| Corollary (Primitive trinomial WPA, `main.tex:769-774`) | `coprime_of_primitive_trinomial`, `exists_circular_wpa_of_primitive_trinomial` | `CircularTopology.lean` |
| Corollary `cor:spa_circle_optimal` (`main.tex:779-786`) | `spa_circle_optimal` | `CircularTopology.lean` |
| Corollary `cor:circle_not_primitive` (`main.tex:788-806`) | `circular_wpa_of_irreducible_trinomial` | `CircularTopology.lean` |
| Section 5.1 observation (`main.tex:826`) | `visit_allOnes_three_requires_weight_two` | `GeneralCase.lean` |
| Appendix A `sec:hat-theta` (`main.tex:847-859`) | `hadamard_mul_parityMatrix`, `walshHadamardTheta`, `sum_walshHadamardTheta` | `GeneralCase.lean` |

## Formalization Notes

1. **Corollary `cor:cx-lower-bound` (`main.tex:204-212`, `arXiv:2403.02109`) — Exact vs. up-to-permutation generic diagonal circuits.**
   The statement and proof sketch of `cor:cx-lower-bound` equate the minimal number of `CX` gates needed for a generic diagonal circuit with the minimal number of `CX` gates needed to enumerate all nonzero signatures in `𝔽₂ⁿ \ {0}` (the SPA variant), and conclude the lower bound `2ⁿ - n - 1`. While the lower bound `2ⁿ - n - 1` holds for all variants, exact generic diagonal circuits (`IsGenericDiagonalCircuit`, whose final wire signatures must return to the standard basis `e_k`) correspond to the **NPA** variant, whereas generic diagonal circuits up to a computational basis state permutation (`IsGenericDiagonalUpToPerm`) correspond to the **SPA** variant. On `n = 2` qubits with the fully-connected topology, `minCXGenericDiagonal ⊤ = minNPA ⊤ = 2` whereas `minSPA ⊤ = 1`; this separation is witnessed by `Papers.arxiv_2403_02109.exact_genericDiagonal_minCX_ne_minSPA_two` in `FullyConnected.lean`. Both exact equivalences — `minCXGenericDiagonalUpToPerm_eq_minSPA` and `minCXGenericDiagonal_eq_minNPA` — together with the universal lower bound `cxCount_ge_of_isGenericDiagonalUpToPerm` are proved in `GeneralCase.lean`.

2. **Corollary `cor:circle_not_primitive` (`main.tex:788-806`, `arXiv:2403.02109`) — Final permutation return step for WPA.**
   The proof sketch of `cor:circle_not_primitive` iterates `q = (2ⁿ - 1) / r` blocks of `r` circular `CX` gates interleaved with `q - 1` linear-topology reachability blocks (`O(n²)` gates each) to visit all `q` cosets of `⟨A⟩`. After the final `r`-gate block when `q ≥ 2`, the state matrix is `C^{-kr} G^{q-1}`, which need not be a wire-permutation matrix (solving SPA rather than WPA directly). Appending one additional linear-topology reachability block (`≤ 2n²` gates via `linear_reachability_to_std`, using `linearGraph n ≤ circularGraph n`) restores the identity wire basis (solving NPA, hence WPA) within the same asymptotic bound `2ⁿ + 4(q - 1)n² = 2ⁿ + (q - 1) O(n²)`. This complete WPA construction is formalized in `Papers.arxiv_2403_02109.circular_wpa_of_irreducible_trinomial` in `CircularTopology.lean`.
