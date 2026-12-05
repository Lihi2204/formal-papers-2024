# Noise-Resilient Homomorphic Encryption: A Framework for Secure Data Processing in Health care Domain (`arXiv:2412.11474`)

Lean 4 formalization of the Homomorphic Integrity Model (HIM) from B. Shuriya, S. Vimal Kumar,
and K. Bagyalakshmi, *Noise-Resilient Homomorphic Encryption: A Framework for Secure Data
Processing in Health care Domain* (`arXiv:2412.11474`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

All mathematical definitions, worked matrix calculations, positive sub-regimes, and asymptotic
complexity equations of Section 3 (`main.tex`) are formalized in
Lean 4. Because the paper's literal main recovery theorem (`main.tex:348-399`), literal modulo-2
decryption (`main.tex:176, 273`), modular evaluation (`main.tex:165`), Table 3 indistinguishability
security claim (`main.tex:481`), and Sieve of Eratosthenes bit-length complexity assertion
(`main.tex:405`) do not hold for the paper's own Equation (1)–(5) scheme, each of those claims is
formally refuted under standard Lean axioms alongside unconditional non-vacuity witnesses for the
standing hypotheses and positive theorems characterizing the repaired unreduced, bit-plaintext,
and upstream `CslibFrontier` FHE regimes. Empirical timing and storage benchmarks in Section 4
(`main.tex:429-542`) are non-mathematical experimental measurements and are outside the formal
theorem scope.

## Source & Attribution

- **Title**: *Noise-Resilient Homomorphic Encryption: A Framework for Secure Data Processing in Health care Domain*
- **Author(s)**: B. Shuriya, S. Vimal Kumar, K. Bagyalakshmi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2412.11474 (`arXiv:2412.11474`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

All refutations below are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and paired with unconditional standing-hypothesis non-vacuity witnesses
(`Papers.arxiv_2412_11474.workedKey_valid`,
`Papers.arxiv_2412_11474.him_standing_hypotheses_nonvacuous`, and
`Papers.arxiv_2412_11474.exists_valid_key_refuting_recovery`):

- **Theorem 1 — Recovery of Original Data from Homomorphic Encryption** (`main.tex:348-399`, `arXiv:2412.11474`): refuted for exact recovery on `[1, 100]` by `Papers.arxiv_2412_11474.refute_theorem_recovery_exact` (with concrete collision `Papers.arxiv_2412_11474.worked_bootstrap_collision` and joint valid-key witness `Papers.arxiv_2412_11474.exists_valid_key_refuting_recovery`) and refuted for arbitrary-tolerance approximate recovery (`d_adjusted ≈ M`, `main.tex:396`) on `ℤ` by `Papers.arxiv_2412_11474.refute_theorem_recovery_approx`. Downstream results not formalized (depend on refuted Theorem 1): None (Theorem 1 is the sole compiled theorem in `main.tex`; Section 4 reports empirical experiments).
- **Equation (5) & Step 5 Decryption (`mod 2`)** (`main.tex:175-178, 272-273`, `arXiv:2412.11474`): refuted for every plaintext `d ∉ {0, 1}` by `Papers.arxiv_2412_11474.refute_decrypt_eq5_non_bit`, `Papers.arxiv_2412_11474.refute_decrypt_step5_non_bit`, `Papers.arxiv_2412_11474.worked_decrypt_step5_ne_plaintext`, `Papers.arxiv_2412_11474.refute_himScalarPKE_correct`, and `Papers.arxiv_2412_11474.refute_himMatrixPKE_correct`. Downstream results not formalized (depend on refuted Equation (5) / Step 5): None.
- **Equation (3) Modular Evaluation (`(CT₁ + CT₂) mod a₀`)** (`main.tex:164-168`, `arXiv:2412.11474`): parity-homomorphism failure for every odd modulus `a₀` (including `a₀ = 19`) and non-injectivity for every `a₀ > 0` proved by `Papers.arxiv_2412_11474.refute_evalAddMod_odd_modulus_parity`, `Papers.arxiv_2412_11474.refute_evalAddMod_worked_parity`, and `Papers.arxiv_2412_11474.refute_evalAddMod_not_injective`. Downstream results not formalized (depend on refuted Equation (3)): None.
- **Table 3 Indistinguishability Security Claim for Proposed Method** (`main.tex:481`, `arXiv:2412.11474`): refuted in `Cslib.Crypto.PKE.cpaExperiment` with exact distinguishing advantage `1` for every probabilistic HIM key generator and integer randomness/noise distribution by `Papers.arxiv_2412_11474.refute_table3_indistinguishability_scalar`, `Papers.arxiv_2412_11474.refute_table3_indistinguishability_matrix`, and `Papers.arxiv_2412_11474.refute_table3_not_indistinguishable_family`. Downstream results not formalized (depend on refuted Table 3 security claim): None.
- **Section 3 Sieve of Eratosthenes Bit-Length Complexity (`k = 1`)** (`main.tex:405`, `arXiv:2412.11474`): refuted by `Papers.arxiv_2412_11474.refute_sieve_bitlength_poly` and `Papers.arxiv_2412_11474.refute_sieve_bitlength_linear`. Downstream results not formalized (depend on refuted `k = 1` sieve claim): None.

## Formalized Modules and Results

| Module | Compiled source (`main.tex`) | Main Lean declarations (`Papers.arxiv_2412_11474.*`) |
| :--- | :--- | :--- |
| `Defs.lean` | §3 Eqs. (1)–(5), Steps 1–5 (`L152-346`) | `HIMPublicKey`, `HIMKey`, `HIMKey.Valid`, `HIMNoiseTable`, `encryptScalar`, `encryptMatrix`, `evalAddMod`, `ratModTwo`, `bootstrapScalar`, `bootstrapMatrix`, `roundingTerm`, `decryptEq5`, `decryptStep5`, `decryptUnreduced`, `encryptScalar_mod_two`, `ratModTwo_eq_of_int_mod_two_eq` |
| `WorkedExample.lean` | §3 Worked `2 × 2` matrix example (`L182-346`) | `workedKey_valid`, `him_standing_hypotheses_nonvacuous`, `worked_encrypt_matrix`, `worked_eval_add_raw`, `worked_eval_scalar_mul`, `worked_eval_add_mod`, `worked_decrypt_unreduced`, `worked_boot_weights_sum`, `worked_bootstrap_matrix`, `step2_literal_range_no_prime`, `step2_a0_prime_iff`, `step2_upper_limit_bounds` |
| `RecoveryRefutation.lean` | §3 Theorem 1 & Eqs. (2)–(5) (`L159-178, 348-399`) | `bootstrapMatrix_eq_of_mod_two_eq`, `refute_theorem_recovery_exact`, `refute_theorem_recovery_approx`, `exists_valid_key_refuting_recovery`, `refute_decrypt_eq5_non_bit`, `refute_decrypt_step5_non_bit`, `refute_evalAddMod_odd_modulus_parity`, `bit_decryptStep5_correct`, `bit_unreduced_add_hom_mod_two`, `bit_unreduced_mul_hom_mod_two`, `repaired_unreduced_matrix_recovery`, `cslib_fixedKey_bootstrapped_recovery` |
| `SecurityRefutation.lean` | §3 Eq. (2), Step 2, Step 5, §4 Table 3 (`L160, 201-214, 273, 481`) | `himScalarPKE`, `himMatrixPKE`, `himScalarParityAdversary`, `himMatrixParityAdversary`, `refute_table3_indistinguishability_scalar`, `refute_table3_indistinguishability_matrix`, `refute_table3_not_indistinguishable_family`, `refute_himScalarPKE_correct`, `refute_himMatrixPKE_correct`, `himUnreducedPKE_correct`, `step2_public_key_exposes_private_key` |
| `Complexity.lean` | §3 Computational complexity (`L400-428`) | `HasKeygenComplexity`, `HasEncryptComplexity`, `HasDecryptComplexity`, `HasAddComplexity`, `HasMulComplexity`, `HasBootstrapComplexity`, `totalComplexity`, `bootstrap_complexity_isBigO_cube`, `total_complexity_isBigO`, `total_complexity_isBigO_cube`, `complexity_hypotheses_nonvacuous`, `refute_sieve_bitlength_poly`, `refute_sieve_bitlength_linear` |

## Formalization Notes

1. **Irrecoverable information loss in Equation (4) bootstrapping (`main.tex:170-173, 311-346, 348-399`, `arXiv:2412.11474`)**:
   All standing HIM key hypotheses are unconditionally inhabited both on the worked key (`workedKey_valid`) and on a non-degenerate key with `q₀ = 5 > 1` and nonzero noise table (`him_standing_hypotheses_nonvacuous`). Equation (4) defines bootstrapping as `Output = (CT - ∑_{t=0}^S v_t) mod 2` over rational numbers, which maps the worked ciphertext `[[43, 48], [53, 58]]` (encrypting `[[5, 10], [15, 20]]`) to `[[0.4, 1.4], [0.4, 1.4]]` (`worked_bootstrap_matrix`). Because rational reduction modulo `2` is `2`-periodic (`ratModTwo_add_two_mul_int`) and Equation (2) encryption preserves plaintext parity modulo `2` (`encryptScalar_mod_two`), any two integer plaintext matrices agreeing entrywise modulo `2` yield identical bootstrapped ciphertexts (`bootstrapMatrix_eq_of_mod_two_eq`). In particular, `[[5, 10], [15, 20]]` and `[[15, 20], [5, 10]]` both lie in `[1, 100]` and collide identically after bootstrapping (`worked_bootstrap_collision`), refuting both exact recovery (`refute_theorem_recovery_exact`, with joint valid-key witness `exists_valid_key_refuting_recovery`) and arbitrary-tolerance approximate recovery `d_adjusted ≈ M` (`refute_theorem_recovery_approx`). When lossy modulo reductions are omitted and affine operations are tracked, exact recovery holds (`repaired_unreduced_matrix_recovery`), and for genuine bootstrappable FHE schemes over Boolean circuits, full homomorphic recovery holds via `Cslib.Crypto.Homomorphic.FixedKey.correct` (`cslib_fixedKey_bootstrapped_recovery`).
2. **Modulo-2 decryption discrepancy in Equation (5) and Step 5 (`main.tex:175-178, 272-287`, `arXiv:2412.11474`)**:
   Both Equation (5) (`d = (CT - ∑ ...) mod 2`) and Step 5 (`d = [CT - 2r] mod 2`) reduce modulo `2`, restricting outputs to `{0, 1}` (`decryptEq5_mem_zero_one`, `decryptStep5_mem_zero_one`). Consequently, the literal formulas cannot recover any integer plaintext `d ∉ {0, 1}` (`refute_decrypt_eq5_non_bit`, `refute_decrypt_step5_non_bit`), failing `Cslib.Crypto.PKE.Correct` (`refute_himScalarPKE_correct`, `refute_himMatrixPKE_correct`), and Step 5's literal formula evaluates to `[[1, 0], [1, 0]] ≠ [[5, 10], [15, 20]]` (`worked_decrypt_step5_literal`, `worked_decrypt_step5_ne_plaintext`). Lines 276–282 silently omit `mod 2` to compute `43 - 38 = 5`, etc., which is formalized as `decryptUnreduced` (`worked_decrypt_unreduced`, `himUnreducedPKE_correct`). For bit plaintexts `d ∈ {0, 1}`, literal Step 5 decryption and unreduced arithmetic are correct modulo `2` (`bit_decryptStep5_correct`, `bit_unreduced_add_hom_mod_two`, `bit_unreduced_mul_hom_mod_two`).
3. **Modular reduction in Equation (3) vs. Step 4 (`main.tex:164-168, 244-254`, `arXiv:2412.11474`)**:
   Equation (3) reduces sums modulo `a₀ = q₀ * r`, which breaks parity modulo `2` for every odd `a₀` (`refute_evalAddMod_odd_modulus_parity`, with worked witness `((43 + 53) mod 19) mod 2 = 1 ≠ (5 + 15) mod 2` in `refute_evalAddMod_worked_parity`) and is non-injective on `ℤ` (`refute_evalAddMod_not_injective`). Step 4 (`main.tex:244-254`) computes raw addition `[[44, 50], [56, 62]]` without reducing modulo `a₀ = 19` (`worked_eval_add_mod_ne_raw`).
4. **Parity leakage and public-key exposure (`main.tex:160, 201-214, 481`, `arXiv:2412.11474`)**:
   Every Equation (2) ciphertext satisfies `CT ≡ d (mod 2)` (`encryptScalar_mod_two`), enabling a deterministic two-stage chosen-plaintext adversary in `Cslib.Crypto.PKE.cpaExperiment` to achieve distinguishing advantage `1` across all randomized key and noise samplers (`refute_table3_indistinguishability_scalar`, `refute_table3_indistinguishability_matrix`, `refute_table3_not_indistinguishable_family`), refuting the indistinguishability claim in Table 3 (`main.tex:481`). In addition, setting `q₀ = 1` in Step 2 (`main.tex:201-214`) makes `a₀ = q₀ * r = r`, placing the private key verbatim inside the public key (`step2_public_key_exposes_private_key`, `workedKey_public_exposes_private`), while any `q₀ > 1` makes `a₀` composite (`step2_a0_prime_iff`), conflicting with `main.tex:157`.
5. **Step 2 parameter-range and arithmetic notes (`main.tex:191-209`, `arXiv:2412.11474`)**:
   Line 191 writes the prime range as `[2^(δ-1), 2^(δ-1)]`, which for `δ = 4` is the singleton `{8}` containing no prime (`step2_literal_range_no_prime`); even the standard `4`-bit interval `[8, 15]` excludes the worked prime `r = 19` (`step2_bitlen_range_excludes_worked_prime`). Line 200 approximates `2^10 / 19 ≈ 53.68`, whereas `1024 / 19 ∈ (53.89, 53.90)` (`step2_upper_limit_bounds`). Line 209 writes `1 < i < β` for `β = 2`, which has no integer solution (`step2_index_range_empty`).
6. **Computational complexity and Sieve of Eratosthenes (`main.tex:402-425`, `arXiv:2412.11474`)**:
   Assuming each operation meets its stated Section 3 asymptotic bound for fixed `k, m`, the total complexity is `O(n^(max k 3))`, reducing to `O(n^3)` when `k ≤ 3` (`total_complexity_isBigO`, `total_complexity_isBigO_cube`). However, line 405 specifies `n` as the bit-length of the prime and cites `k = 1` for the Sieve of Eratosthenes; sieving up to `2^(n - 1)` is exponential in `n` and cannot be `O(n^k)` for any `k : ℕ` (`refute_sieve_bitlength_poly`, `refute_sieve_bitlength_linear`).

## Upstream Libraries Reused

- **`Mathlib`**: `Matrix`, `Nat.Prime`, `Int.floor`, `Finset.sum`, `Asymptotics.IsBigO`, `Real.log`, `Filter.atTop`, and `tendsto_pow_const_div_const_pow_of_one_lt`.
- **`Cslib` & `CslibFrontier`**: `Cslib.Crypto.PKE`, `Cslib.Crypto.PKE.Correct`, `Cslib.Crypto.PKE.cpaExperiment`, `Cslib.Crypto.TwoStage`, `Cslib.Crypto.MessagePair`, `Cslib.Crypto.Experiment.advantage`, `Cslib.Crypto.Game.Indistinguishable`, `Cslib.Crypto.Negligible`, `Cslib.ProbComp`, `Cslib.Crypto.Homomorphic.Scheme`, and `Cslib.Crypto.Homomorphic.FixedKey.correct`.
