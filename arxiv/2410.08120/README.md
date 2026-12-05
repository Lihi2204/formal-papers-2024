# Formalization of `arXiv:2410.08120`: CCA-Secure Key-Aggregate Proxy Re-Encryption for Secure Cloud Storage

This package formalizes Wei-Hao Chen, Chun-I Fan, and Yi-Fan Tseng, *CCA-Secure Key-Aggregate Proxy Re-Encryption for Secure Cloud Storage* (`arXiv:2410.08120`) in Lean 4 (`v4.36.0`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

**Scope summary.** All sound definitions, constructions, and positive theorems of the paper are formally verified in full:
- Definitions 2.1–2.6 (bilinear mapping, 3-wDBDHI assumption and exact equivalence of its original and inverted formulations, unidirectional key-aggregate PRE syntax and correctness, IND-2PRE-CCA, IND-1PRE-CCA, and MSS-PRE security models);
- Theorem 2.1 (`IND-1PRE-CCA` implies `MSS-PRE`);
- Section 3.2 proposed eight-algorithm KA-PRE scheme, validity equations `(Eq. 1)`–`(Eq. 6)`, Section 3.2.3 10-type concrete re-encryption key example, and Section 3.3 correctness proofs (including `(Eq. 5)` soundness);
- Theorem 4.3 (`MSS-PRE` security of the proposed KA-PRE scheme under 3-wDBDHI), proved directly from 3-wDBDHI without passing through the refuted CCA claims;
- **Refuted key results (Theorems 4.1 and 4.2):** Both CCA security claims for the proposed scheme — Theorem 4.1 (IND-2PRE-CCA) and Theorem 4.2 (IND-1PRE-CCA) — are false as stated even for collision-free (injective) hash functions `H₁` and arbitrarily large prime group orders `p`, and are formally disproved under standard Lean axioms. See `## Refuted Key Results` and `## Formalization Notes` below.

## Source & Attribution

- **Title**: *CCA-Secure Key-Aggregate Proxy Re-Encryption for Secure Cloud Storage*
- **Author(s)**: Wei-Hao Chen, Chun-I Fan, Yi-Fan Tseng
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2410.08120 (`arXiv:2410.08120`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Under all standing and local hypotheses of `arXiv:2410.08120` (and jointly inhabited on a concrete prime-order bilinear group `ZMod 23` with `n = 10` file types and an injective hash function `H₁` in `Papers.arxiv_2410_08120.concreteParams23_nonvacuous`), the following two key claims are formally refuted under standard Lean axioms:

- **Theorem 4.1 (`main.tex:530-546`, `arXiv:2410.08120`) — IND-2PRE-CCA security of the proposed KA-PRE scheme:** Disproved by `Papers.arxiv_2410_08120.not_isIND2PreCcaSecure_kapreScheme` and `Papers.arxiv_2410_08120.refute_theorem_ind2PreCca_under_wDBDHI` (supported by the zero-corruption attack `Papers.arxiv_2410_08120.ind2PreCcaAttackHonest_advantage` achieving exact advantage `1 / 2` and the zero-decryption-oracle attack `Papers.arxiv_2410_08120.reEnc_mutated_c8_recovers`).
- **Theorem 4.2 (`main.tex:660-669`, `arXiv:2410.08120`) — IND-1PRE-CCA security of the proposed KA-PRE scheme:** Disproved by `Papers.arxiv_2410_08120.not_isIND1PreCcaSecure_kapreScheme` and `Papers.arxiv_2410_08120.refute_theorem_ind1PreCca_under_wDBDHI` (supported by the 1-decryption-query attack `Papers.arxiv_2410_08120.ind1PreCcaAttack_advantage` achieving exact advantage `1 / 2`).

Downstream results not formalized (depend on refuted Theorem 4.1 / Theorem 4.2): None. Although the paper's short proof of Theorem 4.3 (`main.tex:727-732`) invokes Theorems 4.1 and 4.2 via Theorem 2.1, Theorem 4.3 itself holds unconditionally under 3-wDBDHI and is proved directly in `Papers.arxiv_2410_08120.mssPre_reduces_to_wdbdhi3` and `Papers.arxiv_2410_08120.kapreScheme_mssPreSecure_of_wdbdhi3`.

## Modules

All declarations live under `namespace Papers.arxiv_2410_08120` and are exported by `Papers/arxiv_2410_08120.lean`. The formalization reuses `Cslib` cryptographic and probabilistic primitives (`Cslib.Crypto.PairingGroupFamily`, `Cslib.Crypto.Game`, `Cslib.Crypto.Experiment`, `Cslib.ProbComp`, `Cslib.ProbOracleComp`, `Cslib.OracleComp`, `Cslib.Probability.PMF`) alongside `Mathlib`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2410_08120.lean` | Package root re-exporting all six submodules. |
| `Papers/arxiv_2410_08120/Bilinear.lean` | Symmetric prime-order bilinear groups (Def. 2.1), `Cslib.Crypto.PairingGroupFamily` bridge (`ofPairingGroupFamily`), concrete additive `ZMod p` instance (`zmodBilinearGroup`), 3-wDBDHI experiments and exact equivalence of original and inverted forms (Def. 2.2). |
| `Papers/arxiv_2410_08120/PREModel.lean` | Unidirectional single-use key-aggregate PRE syntax and correctness (Def. 2.3), stateful `ProbOracleComp` games for IND-2PRE-CCA, IND-1PRE-CCA, and MSS-PRE (Defs. 2.4–2.6), and Theorem 2.1 (`mssPre_reduces_to_ind1PreCca`, `isMSSPreSecure_of_isIND1PreCcaSecure`). |
| `Papers/arxiv_2410_08120/Scheme.lean` | The proposed eight-algorithm KA-PRE scheme (`kapreScheme`), `(Eq. 1)`–`(Eq. 6)`, Section 3.3 correctness proofs (`kapreScheme_isCorrect`, `eq5Check_soundness`), and Section 3.2.3 concrete 10-type example (`reKeyGen_example_ten`). |
| `Papers/arxiv_2410_08120/CCARefutation.lean` | Unconditional refutations of Theorems 4.1 and 4.2, unconditional zero-advantage disproofs of the paper's reductions `B₁` and `B₂`, algebraic analysis of simulated `c₇*`, and the Section 4.1 Coron optimization note. |
| `Papers/arxiv_2410_08120/MasterSecretSim.lean` | Zero-`O_rk`-abort stateful oracle simulation (`mssToWdbdhi3Distinguisher`) and exact probabilistic state coupling (`runWith_sim_eq_flag_of_not_aborted`, `mssOracle_step_simulation`). |
| `Papers/arxiv_2410_08120/MasterSecretSecurity.lean` | Coron coin lower bound, direct proof of Theorem 4.3 (`mssPre_reduces_to_wdbdhi3`, `kapreScheme_mssPreSecure_of_wdbdhi3`), and concrete intended-domain joint non-vacuity witness (`concreteParams23`, `concreteParams23_H1_injective`, `concreteParams23_nonvacuous`). |

## Formalized Items

| Source Item (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Definition 2.1 (`main.tex:165-172`, Bilinear Mapping) | `SymmetricBilinearGroup`, `ofPairingGroupFamily`, `zmodBilinearGroup` | Formalized |
| Definition 2.2 (`main.tex:176-187`, 3-wDBDHI) | `wdbdhi3OrigAdvantage`, `wdbdhi3Advantage`, `wdbdhi3FixedAdvantage`, `IsWDBDHI3Hard`, `wdbdhi3OrigAdvantage_eq_wdbdhi3Advantage` | Formalized |
| Definition 2.3 (`main.tex:193-221`, Key-Aggregate PRE) | `KAPREScheme`, `KAPREScheme.IsCorrect` | Formalized |
| Definition 2.4 (`main.tex:238-254`, IND-2PRE-CCA) | `ind2PreCcaGame`, `ind2PreCcaAdvantage`, `IND2Adversary.IsValid`, `IsIND2PreCcaSecure` | Formalized |
| Definition 2.5 (`main.tex:258-274`, IND-1PRE-CCA) | `ind1PreCcaGame`, `ind1PreCcaAdvantage`, `IND1Adversary.IsValid`, `IsIND1PreCcaSecure` | Formalized |
| Definition 2.6 (`main.tex:278-288`, MSS-PRE) | `mssPreGame`, `mssPreAdvantage`, `MSSAdversary.WithinQueries`, `IsMSSPreSecure` | Formalized |
| Theorem 2.1 (`main.tex:289-293`, IND-1PRE-CCA implies MSS-PRE) | `mssPre_reduces_to_ind1PreCca`, `mssToInd1Adversary_isValid`, `isMSSPreSecure_of_isIND1PreCcaSecure` | Proved |
| Section 3.2–3.3 (`main.tex:318-524`, Scheme, Correctness, Example) | `KAPREParams`, `kapreScheme`, `eq1Check`–`eq6Check`, `eq5Check_soundness`, `reEnc_enc2Det`, `dec1_enc1Det`, `dec2_enc2Det`, `kapreScheme_isCorrect`, `reKeyGen_example_ten` | Proved |
| Theorem 4.1 (`main.tex:530-546`, IND-2PRE-CCA) | `not_isIND2PreCcaSecure_kapreScheme`, `refute_theorem_ind2PreCca_under_wDBDHI`, `ind2PreCcaAttackHonest_advantage`, `reEnc_mutated_c8_recovers` | Refuted |
| Theorem 4.2 (`main.tex:660-669`, IND-1PRE-CCA) | `not_isIND1PreCcaSecure_kapreScheme`, `refute_theorem_ind1PreCca_under_wDBDHI`, `ind1PreCcaAttack_advantage` | Refuted |
| Theorem 4.3 (`main.tex:727-732`, MSS-PRE under 3-wDBDHI) | `mssToWdbdhi3Distinguisher`, `mssPre_reduces_to_wdbdhi3`, `kapreScheme_mssPreSecure_of_wdbdhi3` | Proved (direct) |
| Intended-domain joint non-vacuity witness | `concreteParams23`, `concreteParams23_H1_injective`, `concreteMSSWitness_withinQueries`, `concreteParams23_nonvacuous` | Proved |

## Formalization Notes

1. **Theorem 4.2 (`main.tex:660-669`, `arXiv:2410.08120`) — Unauthenticated `(c₅', c₆')` in first-level ciphertexts.**
   In the first-level ciphertext verification equation `(Eq. 4)` (`main.tex:387`), `e(c₁', u^h · v^k · w) = e(c₄', d)` with `h = H(c₁', c₃')`, neither `c₅'` nor `c₆'` enters the check, and `Dec₁` (`main.tex:421-430`) accepts any tuple passing `(Eq. 4)` whose `(c₅', c₆')` satisfies `(Eq. 6)` `H₁(K, c₅') = c₆'` (`main.tex:427`). Given the challenge ciphertext `C'^* = (k^*, c₁'^*, c₂'^*, c₃'^*, c₄'^*, c₅'^*, c₆'^*)`: if `c₁'^* = c₅'^*`, then `c₆'^* = H₁(K, c₁'^*)` already exposes `m_δ = c₃'^* ⊕ c₆'^*` locally (`0` decryption queries); otherwise, replacing `(c₅'^*, c₆'^*)` by `(c₁'^*, c₃'^* ⊕ m₀)` yields a distinct ciphertext `C̃' ≠ C'^*` that still passes `(Eq. 4)` and passes `(Eq. 6)` if and only if `m_δ = m₀` (`dec1_forged_eq`). Thus a valid IND-1PRE-CCA adversary making `(q_pk = 1, q_sk = 0, q_rk = 0, q_d ≤ 1)` queries (`ind1PreCcaAttack`) wins with exact advantage `1 / 2` unconditionally (`ind1PreCcaAttack_advantage`), refuting Theorem 4.2 (`not_isIND1PreCcaSecure_kapreScheme`, `refute_theorem_ind1PreCca_under_wDBDHI`) for every prime `p` and every hash pair `(H, H₁)` (including injective `H₁`, as witnessed jointly in `Papers.arxiv_2410_08120.concreteParams23_nonvacuous` and `Papers.arxiv_2410_08120.concreteParams23_H1_injective`).
   - *Proof-step discrepancy (`main.tex:698, 721`):* In the Section 4.2 proof, the reduction `B₁` claims that `α₁ h' + α₂ k + α₃ = 0 (mod p)` (`DecErr`) occurs on each `O_{1d}` query with probability at most `1 / p`. On `ind1PreCcaAttack`'s forged query, `(c₁', c₃', k) = (c₁'^*, c₃'^*, k^*)` verbatim, so `α₁ h' + α₂ k + α₃ = 0 (mod p)` holds with probability `1`. Consequently `B₁` triggers `DecErr` on every run and achieves exact 3-wDBDHI advantage `0` (`paperInd1ReductionOnAttack_advantage_zero`), violating the claimed lower bound whenever `p ≥ 7` (`paperInd1Reduction_violates_bound`).

2. **Theorem 4.1 (`main.tex:530-546`, `arXiv:2410.08120`) — Unauthenticated `c₈` and transferable `(c₅', c₆')` malleability in second-level ciphertexts.**
   Two independent valid IND-2PRE-CCA attacks break Theorem 4.1 unconditionally for every prime `p` and every `(H, H₁)`:
   - *Zero-corruption attack (`ind2PreCcaAttackHonest`, `q_pk = 2, q_sk = 0, q_rk = 0, q_re = 1, q_d ≤ 1`):* Query `O_reenc` on the challenge second-level ciphertext `C^*` under an honest delegatee `pk₂` to obtain a valid first-level ciphertext `C'`, then apply the `(c₅', c₆')` forgery to `C'` (yielding a distinct ciphertext `C̃' ≠ C'` not returned by `O_reenc`, or reading `m_δ` locally when `c₁' = c₅'`) and submit `C̃'` to `O_dec1`. This recovers the challenge bit with exact advantage `1 / 2` (`ind2PreCcaAttackHonest_advantage`), refuting Theorem 4.1 (`not_isIND2PreCcaSecure_kapreScheme`, `refute_theorem_ind2PreCca_under_wDBDHI`).
   - *Zero-decryption-oracle attack (`ind2PreCcaAttackCorrupt`, `q_pk = 2, q_sk = 1, q_rk = 0, q_re = 1, q_d = 0`):* Because `(Eq. 1)`–`(Eq. 3)` and `(Eq. 5)` (`main.tex:365-371, 408`) do not bind `c₈ = η • g`, mutating `c₈^* ↦ c₈^* + g ≠ c₈^*` in `C^*` produces a distinct second-level ciphertext `C̃ ≠ C^*` that passes `ReEnc`'s validity check and is accepted by `O_reenc` even for a corrupted delegatee `pk₂` (since the game only forbids re-encrypting the exact challenge `C^*` to a corrupted user). Decrypting the re-encrypted ciphertext with `sk₂` recovers `K` and hence `m_δ` (`reEnc_mutated_c8_recovers`, `ind2PreCcaAttackCorrupt_isValid`).
   - *Proof-step discrepancies (`main.tex:622, 641-645, 651-652`):* (i) In the Section 4.1 challenge construction (`main.tex:622, 641-645`), the simulator defines `k^* = -(α₁ h^* + α₃) / α₂` (cancelling `A₁` for `h^*`, not `h'^*`) and sets `c₇^* = (β₁ h'^* + β₂ k^* + β₃) • B`; `paperInd2Challenge_c7_eq_iff` proves that with `r^* = b / a²`, `c₇^*` equals the required `r^* • (h'^* • u + k^* • v + w)` if and only if `α₁ · (h'^* - h^*) · b = 0 (mod p)`. (ii) Just as with `DecErr` in Section 4.2, on `ind2PreCcaAttackCorrupt`'s mutated query `C̃`, `(c₁, c₅, k)` match the challenge `(c₁^*, c₅^*, k^*)`, so `ReEErr` (`α₁ h + α₂ k + α₃ = 0 mod p`) holds with probability `1` rather than `≤ 1 / p`, giving the Section 4.1 reduction `B₂` exact 3-wDBDHI advantage `0` (`paperInd2ReductionOnCorruptAttack_advantage_zero`).

3. **Section 4.1 Coron optimization formula (`main.tex:651`, `arXiv:2410.08120`).**
   In `main.tex:651`, the expression `(1 - 2θ)^{q_sk + q_rk} · θ` is stated to be maximized at `θ_opt = (q_sk + q_rk) / (2 (1 + q_sk + q_rk))`, yielding at least `1 / (2 e (1 + q_sk + q_rk))`. Setting `N = q_sk + q_rk`, the true maximizer is `θ = 1 / (2 (1 + N))` (`coron_true_maximizer_bound`), whereas substituting the written `θ_paper = N / (2 (1 + N))` at `N = 3` gives `3 / 512 < 1 / (2 e (1 + 3))` (`coron_paper_formula_counterexample`).

4. **Theorem 4.3 (`main.tex:727-732`, `arXiv:2410.08120`) — Direct proof bypassing the refuted CCA theorems.**
   In `main.tex:730-732`, Theorem 4.3 (Master Secret Security under 3-wDBDHI) is argued by reducing MSS-PRE to IND-1PRE-CCA / IND-2PRE-CCA. Because Theorems 4.1 and 4.2 are false, that indirect route is unavailable. However, Theorem 4.3 itself is true: we construct a direct 3-wDBDHI reduction `mssToWdbdhi3Distinguisher` that simulates all `O_rk` queries without ever aborting (using `A_{-1} = g^{1/a}` for `coin = 0 → coin ≠ 0` edges) and aborts only on `O_sk` queries for `coin = 0` keys, yielding the unconditional quantitative bound `Adv_{3-wDBDHI}(B) ≥ ((p - 1) / p) · Adv_{MSS}(A) / (e (1 + q_sk))` (`mssPre_reduces_to_wdbdhi3`, `kapreScheme_mssPreSecure_of_wdbdhi3`).
