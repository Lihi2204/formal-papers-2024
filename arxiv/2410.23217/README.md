# Crosstalk Attack Resilient RNS Quantum Addition (`arXiv:2410.23217`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the deductive mathematical claims in Bhaskar Gaur and
Himanshu Thapliyal, *Crosstalk Attack Resilient RNS Quantum Addition* (`arXiv:2410.23217`), proved
strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Crosstalk Attack Resilient RNS Quantum Addition*
- **Author(s)**: Bhaskar Gaur, Himanshu Thapliyal
- **Copyright**: Copyright © 2024 Bhaskar Gaur, Himanshu Thapliyal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.23217 (`arXiv:2410.23217v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every deductive mathematical construction and closed-form claim in
`main.tex` (`arXiv:2410.23217`):

- **Quantum crosstalk attack circuits (Figure 1, Sections I–II, Equations (1)–(5))**: exact
  two-qubit `Cslib.Quantum.Circuit 2` models of the Existing CNOT Attack, Alternate CNOT
  (Attack 1), Superposition Alternate CNOT / SAC (Attack 2), and Alternate Phase Change / APC
  (Attack 3, formalized under both the diagram-literal `R_Y(π)/R_Z(π)` and prose-literal `CY/CZ`
  gate conventions), together with exact closed-form state orbits, periodicities, phase
  characterizations, and bipartite von Neumann entanglement entropies (`Matrix.vonNeumannEntropy`).
- **Residue Number System (RNS) Parallel Quantum Addition (Sections III and V, Figure 2, Table I)**:
  pairwise coprimality and dynamic range `2^(3k) - 2^k` of the canonical moduli triple
  `(2^k - 1, 2^k, 2^k + 1)` (`k ≥ 1`), three-modulus Chinese Remainder Theorem carry-free ring
  isomorphism (`ZMod.chineseRemainder`), unitary Quantum Modulo Adders (QMA), unitary intertwining
  of parallel tensor-product QMA operators with full modular quantum addition on arbitrary quantum
  superpositions, and dynamic-range verification of the four Table I moduli triples `(3, 4, 5)`,
  `(4, 5, 9)`, `(5, 8, 9)`, and `(7, 8, 9)`.

The noise-based simulations on a commercial 20-qubit ion-trap quantum computer emulator
(empirical output probability measurements and attack-effectiveness percentages reported in
Section V, Tables I–III, and Figures 3–4) are experimental hardware-emulator measurements rather
than deductive theorems and are therefore outside the scope of formal proof.

As documented in `## Formalization Notes` below, Equations (4)–(5) for Attack 3 (APC) do not match
the circuit of Figure 1(d) under either gate convention (even up to global phase), and Equation (5)
is maximally entangled (`Real.log 2`) rather than near zero; meanwhile Equations (2) and (3) hold
sharply for `x = false` (with Qiskit little-endian ket order `|q₁ q₀⟩` in Equation (3)) and fail
at `x = true`. Exact closed-form characterizations and compiling disproof theorems for all of these
claims are included under standard Lean axioms, and no downstream deductive results are omitted.

## Formalization Notes

1. **Attack 1 (Alternate CNOT), Equation (2) (`main.tex:77-82, 202-204`, `arXiv:2410.23217`)**:
   Equation (2) states `|ψ_Attack1⟩ = |(~)^(n-1) 1⟩ ⊗ |(~)^(n-1) x⟩` for `n ≥ 1` without
   restricting the initial bottom-qubit basis state `|x⟩`. For `x = false` (`|0⟩`), the circuit of
   Figure 1(b) satisfies Equation (2) for all `n ≥ 1` (`altCnot_eq_eq2_of_false`) and flips both
   qubits at every step (`altCnot_switches_both_qubits_of_false`). For `x = true` (`|1⟩`), the
   intermittent output before the first `NOT` gate is `|1⟩` rather than `|0⟩`, so slice `n = 1`
   produces `|00⟩ ≠ |11⟩` (`altCnot_not_eq_eq2_of_true`), and the circuit follows a `6`-periodic
   orbit `(|00⟩, |11⟩, |01⟩, |00⟩, |11⟩, |10⟩)` (`altCnot_orbit_true`).
2. **Attack 2 (SAC), Equation (3) (`main.tex:91-96, 209-215`, `arXiv:2410.23217`)**:
   Equation (3) implicitly assumes Qiskit little-endian ket ordering `|q₁ q₀⟩` (`ketLE`, with top
   wire `q₀ = |1⟩` as the rightmost bit) and `x = false` (`|0⟩`), under which it holds identically
   for all `n ≥ 1` (`sac_eq_eq3_of_false`). For `x = true`, the output is shifted by one step in
   the `3`-cycle (`sac_eq_eq3_succ_of_true`) and disagrees with Equation (3) at `n = 1`
   (`sac_not_eq_eq3_of_true`); under big-endian ordering `|q₀ q₁⟩`, the `3`-cycle runs in reverse
   and disagrees at `x = false, n = 2` (`sac_not_eq_eq3_bigEndian`). Note also that the prose at
   `main.tex:207` refers to the four computational-basis terms as "four mixed states";
   mathematically every SAC output is a pure, separable product state with zero entanglement
   entropy (`sac_entanglementEntropy_eq_zero`).
3. **Attack 3 (APC), Figure 1(d), Equations (4)–(5), and entanglement entropy
   (`main.tex:98-110, 217-228`, `arXiv:2410.23217`)**:
   Figure 1(d) draws controlled `R_Y(π)` and `R_Z(π)` gates, whereas the prose (`main.tex:218`)
   names `CY` and `CZ`. Under the diagram-literal `R_Y(π)/R_Z(π)` gates, the even slice is the
   exact inverse of the odd slice (`apcRot_even_mul_odd`), giving a period-`2` orbit of separable
   states with exact entanglement entropy `0` (`apcRot_entanglementEntropy_eq_zero`, explaining the
   numerical simulator values `4.805e-16` and `2.73e-15` in `main.tex:218` as floating-point
   rounding around zero) while disagreeing with Equations (4) and (5) at `k = 1` and `j = 2` even
   up to global phase (`apcRot_not_eq_eq4_up_to_phase`, `apcRot_not_eq_eq5_up_to_phase`). Under
   the prose-literal Pauli `CY/CZ` gates, slice `n = 1` for `x = false` matches Equation (4) at
   `k = 1` (`apcPauli_step1_eq_eq4`), and one odd–even pair acts as `diag(1, -1, -i, -i)` of order
   `4` (`apcPauli_period_eight`), with entanglement entropy alternating between `0` (`n % 4 ∈ {0, 1}`)
   and `Real.log 2` (`n % 4 ∈ {2, 3}`, `apcPauli_entanglementEntropy`); it disagrees with
   Equation (5) at `j = 2` and Equation (4) at `k = 3` even up to global phase
   (`apcPauli_not_eq_eq5_up_to_phase`, `apcPauli_not_eq_eq4_step3_up_to_phase`). Finally,
   Equation (5) itself has reduced density matrix `(1 / 2) • I₂` and exact von Neumann entropy
   `Real.log 2 > 2.73e-15` for every even `j = 2n` (`apcEq5_entanglementEntropy_eq_log_two`,
   `apcEq5_entanglementEntropy_gt_claimed`).
4. **Table I RNS dynamic ranges (`main.tex:251, 268-271`, `arXiv:2410.23217`)**:
   For the canonical moduli family `(2^k - 1, 2^k, 2^k + 1)` (`k ≥ 1`), the exact dynamic range is
   `2^(3k) - 2^k < 2^(3k)` (`rnsDynamicRange`, `rnsDynamicRange_lt_pow`). Consequently, while the
   Table I sets `(4, 5, 9)` (`M = 180 ≥ 2^7`) and `(5, 8, 9)` (`M = 360 ≥ 2^8`) cover full `7`-bit
   and `8`-bit outputs (`table1_size7_rns`, `table1_size8_rns`), the sets `(3, 4, 5)` (`M = 60 < 2^6`)
   and `(7, 8, 9)` (`M = 504 < 2^9`) fall short of `2^6` and `2^9` by `4` and `8` states
   respectively; for the paper's maximum-input QFA test case `A = B = 2^(n-1) - 1` (`main.tex:251`),
   `31 + 31 = 62 ≡ 2 (mod 60)` (`table1_size6_rns`) and `255 + 255 = 510 ≡ 6 (mod 504)`
   (`table1_size9_rns`). Exact integer addition holds whenever `A + B < m₁ * m₂ * m₃`
   (`pqa_eval_nat_add`).

## Modules and Correspondence

| Module | Source Reference (`main.tex`) | Main Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2410_23217.Gates` | Figure 1 (`L62-110`), §§I–II | `bitPair`, `ketPair`, `ketLE`, `pauliYGate`, `rotYGate`, `rotZGate`, `h0`–`crz10`, `reducedDensity`, `entanglementEntropy`, `entanglementEntropy_eq_zero_of_idempotent`, `entanglementEntropy_eq_log_two_of_half_one` |
| `Papers.arxiv_2410_23217.CnotAttacks` | Fig. 1(a)–(b), Eqs. (1)–(2) (`L69-82, 188-204`) | `existingAttackCircuit`, `existingAttack_eq`, `altCnotCircuit`, `altCnot_eq_eq2_of_false`, `altCnot_not_eq_eq2_of_true`, `altCnot_orbit_true` |
| `Papers.arxiv_2410_23217.SacAttack` | Fig. 1(c), Eq. (3) (`L91-96, 206-215`) | `sacLayer`, `sacCircuit`, `sacLayer_matrix_pow_three`, `sac_eq_eq3_of_false`, `sac_eq_eq3_succ_of_true`, `sac_not_eq_eq3_of_true`, `sac_not_eq_eq3_bigEndian`, `sac_amplitudes_phase_zero_or_pi`, `sac_entanglementEntropy_eq_zero` |
| `Papers.arxiv_2410_23217.ApcAttack` | Fig. 1(d), Eqs. (4)–(5) (`L98-110, 217-228`) | `apcRotCircuit`, `apcRot_even_mul_odd`, `apcRot_run_ofLp`, `apcRot_entanglementEntropy_eq_zero`, `apcPauliCircuit`, `apcPauli_period_eight`, `apcPauli_step1_eq_eq4`, `apcPauli_entanglementEntropy`, `apcRot_not_eq_eq4_up_to_phase`, `apcRot_not_eq_eq5_up_to_phase`, `apcPauli_not_eq_eq5_up_to_phase`, `apcPauli_not_eq_eq4_step3_up_to_phase`, `apcEq5_entanglementEntropy_eq_log_two`, `apcEq5_entanglementEntropy_gt_claimed` |
| `Papers.arxiv_2410_23217.RnsAddition` | §§III & V, Fig. 2, Table I (`L230-273, 288-289`) | `rnsModuliTriple_coprime_12`, `rnsModuliTriple_coprime_23`, `rnsModuliTriple_coprime_13`, `rnsDynamicRange`, `rnsRingEquiv`, `qmaUnitary`, `pqaUnitary`, `rnsEncode`, `pqa_intertwines_qma`, `pqa_eval_nat_add`, `rnsCanonicalTriple_pqa_intertwines`, `table1_size6_rns`–`table1_size9_rns` |
