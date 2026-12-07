# Exact Synthesis of Multiqutrit Clifford-Cyclotomic Circuits

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrew N. Glaudell, Neil J. Ross, John van de Wetering, and Lia Yeh,
*Exact Synthesis of Multiqutrit Clifford-Cyclotomic Circuits* (`arXiv:2405.08136`).

All 46 core compiled definitions, lemmas, propositions, theorems, and corollaries in
`main.tex` are formalized and verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, including parity-sharp repairs and
compiling counterexamples for the background reversible-synthesis result Theorem A.2 (see
[Formalization Notes](#formalization-notes)). Every main result of the paper — including exact
synthesis over `G_1` (`prop_exactsynthbase`), catalytic exact synthesis over `G_k`
(`prop_exactsynthstep`), the exact characterization of multiqutrit Clifford-cyclotomic unitaries
(`thm_characterization`), and the uniform gate-count complexity theorem (`thm_complexitystep`) —
holds unconditionally as stated.

## Source & Attribution

- **Title**: *Exact Synthesis of Multiqutrit Clifford-Cyclotomic Circuits*
- **Author(s)**: Andrew N. Glaudell, Neil J. Ross, John van de Wetering, Lia Yeh
- **Copyright**: Copyright © 2024 Andrew N. Glaudell, Neil J. Ross, John van de Wetering, Lia Yeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.08136 (`arXiv:2405.08136v5`); DOI: https://doi.org/10.4204/EPTCS.406.2
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live under `namespace Papers.arxiv_2405_08136` and are re-exported by
`Papers/arxiv_2405_08136.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2405_08136.lean` | Root export module re-exporting all 14 submodules |
| `RingsAndGroups.lean` | Section 2: `ω_k`, `ℤ[ω_k]`, `λ = 1 - ω`, quotients, residues, `ℤ[1/3, ω_k]`, `lde`, `U_n(ℤ[1/3, ω_k])` |
| `Generators.lean` | Section 3 & Lemma 7.1: `m`-level matrices, `S_n`, Hadamard reduction, exact generation, `O(2^m · lde(U))` bound |
| `CatalyticEmbeddings.lean` | Section 5: catalytic embeddings, composition, `Ω_k`, `|c_k⟩`, single-step and `3^{k-1}`-dimensional embeddings |
| `QutritCircuits.lean` | Trit indexing `tritEquiv`, `placeQutrit`, `QutritCircuit`, fresh and borrowed ancilla representation semantics |
| `PrimitiveGates.lean` | Primitive gates (`X, Z, S, H, T_k, P_{12}, CX, C_{|0⟩}X, CCX`), gate sets `G_k`, Clifford+`T_k`, soundness |
| `ReversibleParity.lean` | Appendix A.1 (Theorem A.2): parity obstruction counterexamples and sharp ancilla-free repairs |
| `GateEquivalences.lean` | Appendix A.1: borrowed-ancilla equivalences (Lemma A.3, Proposition A.4, Lemma A.6, Lemma A.7, Proposition A.8) |
| `ReversibleLinear.lean` | Linear-size ancilla-free and 1-borrowed-ancilla multiply-controlled `X` circuits over `{X, C_{|0⟩}X}` and `G_1` |
| `BasisMovers.lean` | In-place classical reversible compilation and `O(n)` single-, pair-, and triple-basis-state movers |
| `ControlledGates.lean` | Multiply-controlled single-qutrit matrix algebra, conjugation identities, and 2-qutrit `S` construction |
| `CircuitConstructions.lean` | Appendix A.2 (`G_1`): `TCZ`, `TCS`, `TCHmw`, `TCminus1`, `TCH`, 2-level swap, and exact ancilla counts for `S_{3^n}` |
| `LinearSynthesis.lean` | Linear-size `O(n)` circuit representation of every generator in `S_{3^n}` over `G_1` with 2 fresh ancillae |
| `HigherDegreePhases.lean` | Appendix A.2 (`G_2` & `G_k`): `w2Sdag`, `w2`, Proposition A.16 (exact `G_2` ancilla counts), and `(ω_k)_{[x]}` with `k` ancillae |
| `ExactSynthesis.lean` | Sections 4, 6 & 7: catalyst prep/uncomputation, `prop_exactsynthbase`, `prop_exactsynthstep`, `thm_characterization`, `thm_complexitystep`, non-vacuity witness |

## Formalization Coverage

Every core compiled item in `main.tex` maps 1:1 to Lean declarations
in `namespace Papers.arxiv_2405_08136`:

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Def. 2.1 (L341) | `omega`, `omega_pow_three_pow`, `omega_pow_eq_one_iff` | `RingsAndGroups` |
| Def. 2.2 (L352) | `cyclotomicInt`, `existsUnique_decomp_cyclotomicInt_one`, `existsUnique_decomp_cyclotomicInt_succ` | `RingsAndGroups` |
| Def. 2.3 (L385) | `lam`, `lamInt`, `lam_eq_one_sub_omega`, `lam_sq` | `RingsAndGroups` |
| Prop. 2.4 (L394) | `quotThreeAddEquiv`, `quotLamRingEquiv` | `RingsAndGroups` |
| Prop. 2.5 (L410) | `conj_mul_mod_lam` | `RingsAndGroups` |
| Prop. 2.6 (L427) | `not_mod_lam_zero_iff_mod_three` | `RingsAndGroups` |
| Def. 2.7 (L460) | `localizedCyclotomic`, `mem_localizedCyclotomic_iff`, `mem_localizedCyclotomic_iff_lam` | `RingsAndGroups` |
| Def. 2.8 (L484) | `IsDenomExp`, `lde`, `IsVecDenomExp`, `vecLde`, `IsMatDenomExp`, `matLde` | `RingsAndGroups` |
| Def. 2.9 (L504) | `unitaryCyclotomic`, `MemUnitaryCyclotomic`, `AllUnitaryCyclotomic` | `RingsAndGroups` |
| Def. 3.1 (L519) | `matNegOne`, `matOmega`, `matSwap`, `matHadamard` | `Generators` |
| Def. 3.2 (L551) | `levelMatrix`, `levelMatrix_mul`, `levelMatrix_mem_unitaryGroup` | `Generators` |
| Def. 3.3 (L590) | `genNegOne`, `genOmega`, `genSwap`, `genHadamard`, `genSet` | `Generators` |
| Lem. 3.4 (L599) | `hadamard_reduction` | `Generators` |
| Lem. 3.5 (L643) | `unit_vec_lde_zero` | `Generators` |
| Lem. 3.6 (L666) | `lde_reduction_step` | `Generators` |
| Lem. 3.7 (L687) | `column_reduction` | `Generators` |
| Prop. 3.8 (L706) | `memUnitaryCyclotomic_iff_genSet_prod` | `Generators` |
| Prop. 4.1 (L751) | `prop_circuits_G1`, `genSet_representsBorrowed_G1`, `genSet_representable_G1_linear` | `CircuitConstructions`, `LinearSynthesis` |
| Thm. 4.2 (L760) | `prop_exactsynthbase`, `prop_exactsynthbase_bound` | `ExactSynthesis` |
| Def. 5.1 (L779) | `CatalyticEmbedding` | `CatalyticEmbeddings` |
| Def. 5.2 (L796) | `CatalyticEmbedding.comp` | `CatalyticEmbeddings` |
| Def. 5.3 (L811) | `omegaMat`, `catalystVec` | `CatalyticEmbeddings` |
| Prop. 5.4 (L871) | `phiKMat`, `phiKMat_mem_unitaryCyclotomic`, `matLde_phiKMat_le` | `CatalyticEmbeddings` |
| Prop. 5.5 (L911) | `catEmbStep` | `CatalyticEmbeddings` |
| Cor. 5.7 (L945) | `iterCatalyst`, `exists_catEmbIter` | `CatalyticEmbeddings` |
| Prop. 6.1 (L974) | `prop_exactsynthstep`, `prop_exactsynthstep_bound` | `ExactSynthesis` |
| Thm. 6.3 (L1026) | `thm_characterization`, `thm_characterization_ancillae`, `witness_main_theorems` | `ExactSynthesis` |
| Lem. 7.1 (L1051) | `complexity_base`, `synthesis_genSet_bound` | `Generators` |
| Thm. 7.2 (L1080) | `thm_complexitystep`, `witness_main_theorems` | `ExactSynthesis` |
| Def. A.1 (qudit `C_{|0⟩}X`, L1207) | `quditC0X`, `gateC0X`, `gateC0X_eq_quditC0X` | `PrimitiveGates` |
| Thm. A.2 (L1228) | `thm_daryrev_counterexample`, `thm_daryrev_counterexample_concrete`, `thm_daryrev_even`, `thm_daryrev_with_swap` | `ReversibleParity` |
| Lem. A.3 (L1249) | `lem_constructCX`, `cxOverToffoliCircuit_spec` | `GateEquivalences` |
| Prop. A.4 (L1263) | `prop_construct_czerox`, `c0xOverG1Circuit_spec` | `GateEquivalences` |
| Lem. A.6 (L1339) | `lem_ZCX_CliffT` | `GateEquivalences` |
| Lem. A.7 (L1347) | `lem_sgate` | `GateEquivalences` |
| Prop. A.8 (L1355) | `prop_kgeq2equiv_zero`, `prop_kgeq2equiv` | `GateEquivalences` |
| Lem. A.9 (`TCZ`, L1400) | `lem_TCZ_in_place`, `lem_TCZ` | `CircuitConstructions` |
| Lem. A.10 (L1411) | `lem_w1lvl` | `CircuitConstructions` |
| Lem. A.11 (L1427) | `lem_TCHmw` | `CircuitConstructions` |
| Lem. A.12 (L1435) | `lem_minus1`, `neg_one_two_qutrit_G1` | `CircuitConstructions` |
| Lem. A.13 (L1448) | `lem_TCH`, `ctrlMat_gateH_G1` | `CircuitConstructions` |
| Prop. (unnumbered, restating Prop. 4.1, L1461) | `prop_circuits_G1`, `swap_2level_G1`, `genSet_representsBorrowed_G1` | `CircuitConstructions` |
| Lem. A.14 (L1509) | `lem_w2Sdag` | `HigherDegreePhases` |
| Lem. A.15 (L1527) | `lem_w2` | `HigherDegreePhases` |
| Prop. A.16 (L1535) | `prop_app_ct`, `neg_one_1level_G2`, `swap_2level_G2`, `hadamard_3level_G2` | `HigherDegreePhases` |
| Prop. A.17 (`(ω_k)_{[x]}`, L1557) | `prop_omegaK_1level`, `lem_omegak1`, `lem_omegak2` | `HigherDegreePhases` |

## Formalization Notes

- **Theorem A.2 (`main.tex:1228–1233`, `arXiv:2405.08136`)**:
  The statement quoted from `[liaRC, Theorem 2]` asserts that every ternary classical reversible
  function `f : {0, 1, 2}^n → {0, 1, 2}^n` can be represented by an ancilla-free circuit over
  `{X, C_{|0⟩} X}`. On any `n ≥ 1` qutrits, however, every placement of `X` is a product of
  `3^{n-1}` disjoint 3-cycles and every placement of `C_{|0⟩} X` is a product of `3^{n-2}` disjoint
  3-cycles; both are even permutations (`sign_permX`, `sign_permC0X`, `sign_liftPerm`,
  `classicalRevCircuit_eq_even_perm`). Consequently, no odd permutation of `{0, 1, 2}^n` can be
  represented over `{X, C_{|0⟩} X}`, even with arbitrarily many borrowed ancillae.
  - **Counterexamples (standard Lean axioms)**: `Papers.arxiv_2405_08136.thm_daryrev_counterexample`
    proves that no odd permutation `σ` (`Equiv.Perm.sign σ = -1`, including `permP12` via
    `sign_permP12`) is representable over `classicalRevGateSet = {X, C_{|0⟩} X}` with any number
    `a` of borrowed ancillae, and `Papers.arxiv_2405_08136.thm_daryrev_counterexample_concrete`
    instantiates this on `n = 1` qutrit with `0` ancillae for the odd transposition
    `Equiv.swap (fun _ ↦ 0) (fun _ ↦ 1)` swapping `|0⟩ ↔ |1⟩`.
  - **Sharp repairs (standard Lean axioms)**: `Papers.arxiv_2405_08136.thm_daryrev_even` proves
    that every *even* permutation (`Equiv.Perm.sign σ = 1`) is representable ancilla-free over
    `{X, C_{|0⟩} X}`, and `Papers.arxiv_2405_08136.thm_daryrev_with_swap` proves that *every*
    ternary permutation (even or odd, for `n ≥ 1`) is representable ancilla-free over
    `{X, P_{12}, C_{|0⟩} X}`.
  - **Downstream preservation**: Every main theorem and appendix proposition of `arXiv:2405.08136`
    holds unconditionally without modification. Multiply-controlled `X` gates are even permutations
    (`sign_permMultiCtrlX`, `multiCtrlX_ancilla_free_classicalRev`), all basis-state movers used for
    1-, 2-, and 3-level generators are realized with even permutations in `O(n)` gates
    (`single_mover_linear`, `pair_mover_linear`, `triple_mover_linear`), and over `G_1` or `G_2`
    the transposition `P_{12}` is obtained directly from `H^2 = -P_{12}` (`gateH_sq`,
    `swap_2level_G1`, `gateP12_zero_Gk`, `permGate_zero_Gk`).

## Conventions

- The single-qutrit Hadamard gate `gateH` uses the `ℤ[1/3, ω]` matrix `matHadamard` from
  Definition 3.1 (`main.tex:542`), `H = (-ω^2 / λ) [1, 1, 1; 1, ω, ω^2; 1, ω^2, ω]`,
  which satisfies `gateH_sq : H^2 = -P_{12}`, `gateH_pow_four : H^4 = 1`, and
  `gateH_mul_gateX_mul_gateH_cube : H X H^3 = Z`. With this convention, single-qutrit catalyst
  preparation satisfies `(T_ℓ^{3^ℓ - 1} · H) |0⟩ = (-ω^2) |c_ℓ⟩` (`catalyst_prep_one`), and exact
  uncomputation via `H^3 T_ℓ` cancels both the catalyst state and the global phase identically
  (`uncompCatalystAux_mul_prepCatalystAux`).
