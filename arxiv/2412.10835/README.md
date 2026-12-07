# Qubit Optimized Quantum Implementation of SLIM (`arXiv:2412.10835`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the classical SLIM block cipher, its ancilla-free 112-qubit quantum
circuit implementation, and its gate-count, quantum-cost, circuit-depth, and benchmark resource
analyses from H. O. Cildiroglu and O. Yayla, *Qubit Optimized Quantum Implementation of SLIM*
(`arXiv:2412.10835`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Qubit Optimized Quantum Implementation of SLIM*
- **Author(s)**: Hasan Ozgur Cildiroglu, Oguz Yayla
- **Copyright**: Copyright © 2024 Hasan Ozgur Cildiroglu, Oguz Yayla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.10835 (`arXiv:2412.10835v1`); DOI: https://doi.org/10.1088/1402-4896/ae1336
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2412_10835` and build directly on canonical
upstream cryptographic and quantum-circuit carriers from `CslibFrontier` (`Cslib.BitString`,
`Cslib.Crypto.LubyRackoff`, `Cslib.Crypto.SPN`, and `Cslib.Quantum`).

- `Papers.arxiv_2412_10835.ClassicalSLIM` — Section 2 (`main.tex:160-203`) and Section 3
  classical components (`main.tex:263-326`): 4-bit PRESENT S-box and inverse DNF equations,
  16-bit P-box cycle permutation `(0 7 5 14 9 10 15 12 3 8 4 11)(1 13 6 2)` and its inverse,
  parallel 4-bit S-box layer, 16-bit `KSP` bijection (linked to `Cslib.Crypto.SPN.spnRoundEquiv`),
  80-bit SLIM key schedule, and 32-round Feistel encryption/decryption built directly on
  `Cslib.Crypto.LubyRackoff.feistelNetwork`.
- `Papers.arxiv_2412_10835.QuantumGates` — Section 3 quantum preliminaries (`main.tex:204-245`):
  single-qubit normalization on `Cslib.Quantum.Qubits 1`, the 2-qubit `SWAP` gate
  (`Cslib.Quantum.Gate 2`), typed reversible `{NOT, CNOT, CCNOT, SWAP}` circuits compiling to
  `Cslib.Quantum.Circuit n`, exact basis-state and full-superposition unitary inversion theorems,
  wire embedding, parallel CNOT/SWAP layers, Shende–Markov quantum cost (`1, 1, 5, 0`), and
  ASAP quantum circuit depth (`1, 1, 7, 0`).
- `Papers.arxiv_2412_10835.QuantumSLIM` — Section 3 quantum SLIM construction
  (`main.tex:246-340`): explicit ancilla-free 4-qubit PRESENT S-box circuit (`2` NOT, `5` CNOT,
  `4` CCNOT, cost `27`, depth `33`) and gate-reversed `S⁻¹` circuit, 16-qubit zero-cost SWAP
  P-box and `P⁻¹`-box circuits, 80-qubit ancilla-free key-schedule step circuit (`20` NOT,
  `130` CNOT, `40` CCNOT, cost `350`, depth `≤ 35`), ancilla-free `KSP` / `KSP⁻¹` Feistel round,
  and the complete 32-round, 112-qubit, zero-ancilla quantum SLIM encryption and decryption
  circuits verified against classical SLIM on all `2¹¹²` computational basis states and arbitrary
  superpositions in `Cslib.Quantum.Qubits 112`.
- `Papers.arxiv_2412_10835.SboxCert` — Decidable truth-table (`TT16`) and finite search-state
  certificate trees (`treeW0`–`treeW3`) for the exhaustive 4-Toffoli `PRESENT` `S⁻¹` bound.
- `Papers.arxiv_2412_10835.SboxNL` — Algebraic normal form nonlinearity (`nl`, `circuitNL`) and
  elimination of `cnotCount C₀ = 2` before the first Toffoli gate in 4-Toffoli `S⁻¹` circuits.
- `Papers.arxiv_2412_10835.SboxBounds` — Soundness of `SboxCert` against `RevCircuit 4`, proving
  `not_cnotCount_le_two_of_ccnotCount_eq_four_presentSboxInv`.
- `Papers.arxiv_2412_10835.Resources` — Section 4 (`main.tex:342-396`), Table 2, and Table 3:
  compositional gate-resource algebra deriving every cell of Table 2 (`1848` NOT, `9452` CNOT,
  `3184` CCNOT, `14484` total gates, `27220` cost, `4066` depth), reconciliation with the
  verified 112-qubit circuit (`9482` gates, cost `17898`, depth `≤ 3153`), the depth-`32`,
  cost-`27` `S⁻¹` circuit `sBoxInvDepth32Circuit`, unconditional `RevCircuit 4` gate/cost lower
  bounds (`NOT ≥ 1`, `CCNOT ≥ 4`, `CNOT ≥ 3` at `CCNOT ≤ 4`, `cost ≥ 24`) ruling out
  `table2SBoxInvProfile`, the general `(R - 1) * w` ancilla-vs-uncomputation tradeoff (`112` vs
  `608` qubits, saving `496` qubits; ancilla-based cost `14426`), and Table 3 qubit-count
  optimality (`112` < every competitor).

## Main Results

| Source section / item (`main.tex`) | Lean declaration (`Papers.arxiv_2412_10835.*`) | Summary |
| :--- | :--- | :--- |
| §2 (`main.tex:165, 195`) | `slimEncryptEquiv`, `slimDecrypt_eq_reverse_subkeys` | 32-round SLIM Feistel bijection and reverse-subkey decryption |
| §3 Eq. `(3)`–`(4)` (`main.tex:272-295`) | `sboxDnfOr_eq_presentSbox`, `sboxInvDnfOr_eq_presentSboxInv` | Exact PRESENT `S` and `S⁻¹` DNF verification |
| §3 P-box (`main.tex:324-325`) | `pBoxInvPerm_eq_symm`, `evalBit_pBoxCircuit`, `evalBit_pBoxInvCircuit` | Cycle inverse and zero-cost 14-SWAP quantum realization |
| §3 S-box (`main.tex:270-286, 357, 371`) | `evalBit_sBoxCircuit`, `quantumCost_sBoxCircuit`, `quantumDepth_sBoxCircuit` | 4-qubit ancilla-free `S` circuit (`2, 5, 4`, cost `27`, depth `33`) |
| §3 Key schedule (`main.tex:263, 359, 371`) | `evalBit_keyScheduleStepCircuit`, `quantumCost_keyScheduleStepCircuit`, `quantumDepth_keyScheduleStepCircuit_le` | 80-qubit ancilla-free `K_{i>5}` (`20, 130, 40`, cost `350`, depth `≤ 35`) |
| §1, §3 Headline (`main.tex:155, 246-259`) | `slimQuantumCircuit_eval_ket`, `slimQuantumDecrypt_eval_encrypt`, `slimQuantumCircuit_nondegenerate_witness` | Exact 32-round, 112-qubit, zero-ancilla quantum SLIM unitary and inverse |
| §4 Table 2 (`main.tex:347-372`) | `table2_row_sBox`, `table2_row_keySched`, `table2_slim_totals`, `verifiedSlimProfile_matches_circuit`, `verifiedSlim_strictly_improves_table2` | Exact Table 2 derivation (`27220`, `4066`) and verified circuit (`17898`, `≤ 3153`) |
| §4 Table 2 Row 2 (`main.tex:358, 371`) | `evalBit_sBoxInvDepth32Circuit`, `three_le_cnotCount_of_ccnotCount_le_four_presentSboxInv`, `not_exists_revCircuit_table2SBoxInvProfile`, `twentyFour_le_quantumCost_of_evalBit_presentSboxInv` | Depth-`32` cost-`27` `S⁻¹` realization, `CNOT ≥ 3` at `CCNOT ≤ 4`, `cost ≥ 24`, and impossibility of `(4, 2, 4)` |
| §4 Ancilla tradeoff & Table 3 (`main.tex:372-395`) | `ancillaFree_qubit_savings`, `slim_ancilla_tradeoff`, `slim_qubits_lt_table3` | `496` ancilla qubits saved (`112` vs `608`), cost `14426`, `112 <` all Table 3 peers |

## Formalization Notes

Three statement discrepancies in the compiled source `main.tex` (`arXiv:2412.10835`) were identified
and addressed with compiling witness theorems under standard Lean axioms (items 1–3), together
with a note on Table 2 Row 2's omitted `S⁻¹`-box figure and proved resource bounds (item 4):

1. **Single-qubit normalization (`main.tex:209`, Eq. `(1)`):** The source writes
   `|\psi⟩ = a|1⟩ + b|0⟩` with `a, b ∈ ℂ` and `a² + b² = 1`, omitting the complex moduli. Over
   `ℂ`, `a² + b² = 1` neither implies nor is implied by unit Hilbert-space norm
   `‖a‖² + ‖b‖² = 1`, witnessed by `Papers.arxiv_2412_10835.exists_sq_sum_eq_one_norm_ne_one`
   (`a = √2`, `b = i`, norm squared `3`) and
   `Papers.arxiv_2412_10835.exists_unit_qubit_sq_sum_ne_one` (`a = 0`, `b = i`, `a² + b² = -1`).
   The formalization uses the standard complex Euclidean norm characterization
   `Papers.arxiv_2412_10835.norm_qubitState_eq_one_iff`.
2. **S-box Boolean connective (`main.tex:272-277`):** The four Boolean formulas for the
   PRESENT/SLIM S-box write XOR (`⊕`) between overlapping Karnaugh-map prime implicants rather
   than Boolean disjunction `+` (as used for `S⁻¹` at `main.tex:290-295`). Evaluating Eq. `(3)`
   (`main.tex:272-277`) literally with bitwise XOR yields a non-injective map (inputs `5` and
   `11` both map to `0`) that disagrees with the PRESENT S-box on `7` of `16` inputs, proved in
   `Papers.arxiv_2412_10835.not_injective_sboxDnfXor` and
   `Papers.arxiv_2412_10835.sboxDnfXor_ne_presentSbox`. Interpreting the connective as Boolean
   OR recovers the exact bijective PRESENT S-box (`sboxDnfOr_eq_presentSbox`), matching the
   inverse DNF (`sboxInvDnfOr_eq_presentSboxInv`).
3. **Key-schedule reversibility (`main.tex:265-266`) and Table 2 `KSP⁻¹_{i>5}` accounting
   (`main.tex:363`):** The text states that `K⁻¹ = K` because the operations of CNOT,
   substitution, and circular shift are reversible when applied in the same sequence. While the
   16-qubit key-addition XOR sublayer is indeed an involution
   (`Papers.arxiv_2412_10835.keyAdd_involutive`), the 80-qubit key-schedule update `K_{i>5}`
   is **not** an involution (`Papers.arxiv_2412_10835.not_keyScheduleStep_involutive`, and
   likewise `Papers.arxiv_2412_10835.not_keyScheduleStepSwapped_involutive` under
   half-swapping); its true inverse reverses the gate sequence and replaces `S` by `S⁻¹`
   (`keyScheduleStepInvCircuit`). Moreover, during forward encryption, `KSP⁻¹` only needs to
   uncompute the 16-qubit key-addition XOR on `D` while keeping the 80-qubit key register at
   `K_i` for the next round. Eliminating the duplicate `K_{i>5}` execution from `KSP⁻¹_{i>5}`
   reduces the total quantum cost of our verified 112-qubit circuit (`slimQuantumCircuit`,
   using the gate-reversed 11-gate cost-27 depth-33 `sBoxInvCircuit`) to `17,898` and depth
   `≤ 3,153` (`verifiedSlim_strictly_improves_table2`), while `table2_slim_totals` faithfully
   reproduces the paper's tabulated `27,220` cost and `4,066` depth under the doubled
   key-schedule accounting.
4. **Table 2 Row 2 `S⁻¹`-box resource specification (`main.tex:358, 371`):** Table 2 reports a
   `10`-gate `S⁻¹`-box circuit with `4` NOT, `2` CNOT, and `4` CCNOT gates (`cost = 26`,
   `depth = 32`), referencing `FIGURE11b.png` which is absent from `.source/`. In
   `Resources.lean`, `table2SBoxInvProfile` models this tabulated profile for the exact Table 2
   derivation (`table2_row_sBoxInv`, `table2_slim_totals`), while the compiled quantum SLIM
   circuit uses the gate-reversed `11`-gate cost-`27` depth-`33` `sBoxInvCircuit`, and
   `Papers.arxiv_2412_10835.sBoxInvDepth32Circuit` realizes `presentSboxInv` on `4` qubits with
   `2` NOT, `5` CNOT, and `4` CCNOT gates (`11` gates, cost `27`) at exact ASAP quantum depth
   `32` (`evalBit_sBoxInvDepth32Circuit`, `ofRevCircuit_sBoxInvDepth32Circuit_eq`). Moreover,
   `Resources.lean` proves unconditionally under standard Lean axioms that no `RevCircuit 4`
   over `{NOT, CNOT, CCNOT, SWAP}` computing `presentSboxInv` (or `presentSbox`) can achieve
   Table 2 Row 2's `(4, 2, 4)` gate counts: any `RevCircuit 4` for `presentSboxInv` requires at
   least `1` NOT (`one_le_notCount_of_evalBit_presentSboxInv`) and at least `4` CCNOT gates
   (`four_le_ccnotCount_of_evalBit_presentSboxInv`, and `four_le_ccnotCount_of_evalBit_presentSbox`
   for `presentSbox`), any 4-Toffoli circuit requires at least `3` CNOT gates
   (`three_le_cnotCount_of_ccnotCount_le_four_presentSboxInv`,
   `three_le_cnotCount_of_ccnotCount_le_four_presentSbox`), no `RevCircuit 4` for
   `presentSboxInv` can have `(4, 2, 4)` or match `table2SBoxInvProfile`
   (`not_exists_revCircuit_4_2_4_presentSboxInv`, `not_exists_revCircuit_table2SBoxInvProfile`),
   and its Shende–Markov quantum cost is at least `24`
   (`twentyFour_le_quantumCost_of_evalBit_presentSboxInv`).
