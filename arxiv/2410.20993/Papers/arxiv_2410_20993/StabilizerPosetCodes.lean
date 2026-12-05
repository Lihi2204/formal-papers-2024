module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahir Bilen Can, "MDS Stabilizer Poset
   Codes", arXiv:2410.20993 (v1), https://arxiv.org/abs/2410.20993v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20993.StabilizerPosetCodes.DefsAndTransfer
public import Papers.arxiv_2410_20993.StabilizerPosetCodes.BoundsAndMDS
public import Papers.arxiv_2410_20993.StabilizerPosetCodes.Existence
public import Papers.arxiv_2410_20993.StabilizerPosetCodes.Witnesses

/-!
# MDS Stabilizer Poset Codes

Formalization of Mahir Bilen Can, *"MDS Stabilizer Poset Codes"* (`arXiv:2410.20993v1`), in Lean
under standard Lean axioms:

1. **Definitions and symplectic transfer** (`StabilizerPosetCodes.DefsAndTransfer`): operator
   `P`-weight `opPosetWeight`, non-scalar error predicate `IsNonScalarError`, Knill–Laflamme
   minimum quantum poset weight `HasQuantumPosetMinDist` and `quantumPosetMinDist`, `P`-purity
   `IsPosetPureTo` and `IsPosetPure`, MDS stabilizer `P`-codes `IsMDSStabilizerPosetCode`,
   `I`-ideal-perfect stabilizer `P`-codes `IsIdealPerfectStabilizerPosetCode`, stabilizer
   structural properties (`stabilizer_structure_facts`, `symplecticCode_image_centralizer`,
   `stabilizer_transfer_self_orthogonal`), and the transfer theorem
   (`hasQuantumPosetMinDist_transfer`, `quantumPosetMinDist_eq_sInf_symplecticPosetWeight_sdiff`,
   `quantumPosetMinDist_eq_symplecticPosetMinDist_sdiff`).
2. **Singleton bound, purity, and MDS characterizations** (`StabilizerPosetCodes.BoundsAndMDS`):
   unconditional dual Singleton bound `quantum_poset_singleton_bound_unconditional`, repaired
   `P`-pure Quantum Poset Singleton Bound `quantum_poset_singleton_bound`, purity equivalences
   `isPosetPure_stabilizer_iff_dual` and `isPosetPure_stabilizer_iff_eq_dual`, MDS characterizations
   `isMDSStabilizerPosetCode_iff_dual_isMDSPosetCode`, `isMDSPosetCode_of_isMDSStabilizerPosetCode`,
   and `isMDSStabilizerPosetCode_iff_idealPerfect`, and explicit `Fin 2` counterexamples
   `remark_pure_and_intro_T1_counterexample` and `intro_T5_log_q_counterexample`.
3. **Existence theorems** (`StabilizerPosetCodes.Existence`): lifting isotropic additive codes
   `exists_stabilizerSubgroup_of_symplecticCode_le_symplecticDual` and repaired existence
   theorems `exists_mdsStabilizerPosetCode_of_traceAlternatingDual_lt` (and Hermitian /
   isotropic dual forms).
4. **Concrete counterexamples and witnesses** (`StabilizerPosetCodes.Witnesses`): Section 2.2
   group-order witness `quditErrorGroup_card_discrepancy`, explicit `Fin 4` counterexamples
   `intro_T4_counterexample`, and the `[[3, 2, 2]]_2` witness
   `witness_mdsStabilizerPosetCode_three_two_two`.

## Source correspondence

Formalizes `smds.tex` (`arXiv:2410.20993v1`), Sections 1, 2.2, 3,
4, 5, 6, and 7.

## Formalization Notes

1. **Purity and Quantum Poset Singleton Bound (Section 3, Remark `R:Pure` part 2, and Section 5,
   Theorem `intro:T1`)**: Theorem `intro:T1` (`K ≤ q^{n - 2 d_P + 2}`) fails for impure stabilizer
   codes (`Fin 2` over `ZMod 2`, chain `0 < 1`, `S = ⟨X ⊗ I⟩` has `K = 2`, `d_P(Q) = 2`, and
   `2 > 2^{2 - 4 + 2}`), and Remark `R:Pure` part 2 misidentifies `P`-purity of `Q` with
   `P`-purity of `D` (since `D ≤ D^{⊥_a}`, `d_P(D^{⊥_a}) ≤ d_P(D)` holds for every nontrivial
   stabilizer code, whereas `Q` is `P`-pure iff `d_P(Q) ≤ d_P(D)`). Moreover, `d_P(Q)` equals the
   minimum weight over `C^{⊥_s} \ C` unconditionally for `K > 1`, whereas the pairwise minimum
   distance `symplecticPosetMinDist P (C^{⊥_s} \ C)` equals `d_P(Q)` iff `Q` is `P`-pure.
2. **Ideal-Perfect Characterization (Section 1 & Section 6, Theorem `intro:T5`)**: Because
   `D^{⊥_a} ≤ E^n` has alphabet size `q^2` rather than `q`, the integrality and ideal-size
   conditions use `log_{q^2} |D^{⊥_a}| = (log_q K + n) / 2` (requiring `log_q K + n` to be even,
   and `|I| = n - log_{q^2} |D^{⊥_a}|`, whereas `n - log_q |D^{⊥_a}| = -log_q K < 0` for `K > 1`).
3. **Existence Theorem Parameters and Characteristic-2 Lift (Section 1 & Section 7, Theorem
   `intro:T4`)**: For `D^{⊥_a} < D` of `E`-dimension `k`, the stabilizer code `Q` is determined by
   `D^{⊥_a}` (dimension `n - k`), giving `K = q^{2k - n}` (rate parameter `2k - n`, not `n - 2k`)
   and `d_P(Q) = n - k + 1` (not `k + 1`), requires `P` to admit a minimum-weight codeword of `D`
   outside `D^{⊥_a}`, and in characteristic `p = 2` requires vanishing `ZMod 2`-symplectic trace
   `tr_{q/2}(a · b) = 0` on `ψ⁻¹(D^{⊥_a})` so that a lift `S ≤ G_n` has `Q(S) ≠ ⊥`.
-/
