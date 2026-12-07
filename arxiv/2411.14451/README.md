# The Evolution of Cryptography through Number Theory (`arXiv:2411.14451`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, equations, cryptographic
constructions, security properties, and worked examples in Fernando Peralta Castro,
*"The Evolution of Cryptography through Number Theory"* (`arXiv:2411.14451`). Every theorem is
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
reusing canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers.

## Source & Attribution

- **Title**: *The Evolution of Cryptography through Number Theory*
- **Author(s)**: Fernando Peralta Castro
- **Copyright**: Copyright © 2024 Fernando Peralta Castro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.14451 (`arXiv:2411.14451v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Overview

All declarations live in `namespace Papers.arxiv_2411_14451` and are re-exported by
`Papers/arxiv_2411_14451.lean`.

| Module | Source Coverage (`paper.md`) | Main Declarations |
| :--- | :--- | :--- |
| `Alphabet.lean` | 1-indexed Caesar (`A=1..Z=26`) and 0-indexed Vigenère (`A=0..Z=25`) encodings (`paper.md:41, 57`) | `vigenereIndex`, `caesarIndex`, `caesarIndexNat`, `caesarIndex_add_commute` |
| `Caesar.lean` | Equations (1)–(3) (`paper.md:31, 38, 44`), frequency analysis (`paper.md:47–48`), Tables 1–3 (`paper.md:172–216`) | `caesarEncryptChar`, `caesarDecryptChar`, `caesarEncrypt`, `caesarScheme`, `caesarEncrypt_count_eq`, `caesarScheme_perfectlySecret_iff`, `caesarTable1_shift3`, `caesarTable2_encrypt_cipher`, `caesarTable3_decrypt_flskhu` |
| `Vigenere.lean` | Figure 1 (`paper.md:298–338`), Equations (4)–(5) (`paper.md:54, 61`), keyspace & repetition (`paper.md:64–66`), Tables 5–6 (`paper.md:242–296`) | `vigenereSquare`, `vigenereEncrypt`, `vigenereDecrypt`, `vigenereScheme`, `vigenere_keySpace_seven`, `vigenereEncrypt_coset_eq_caesar`, `vigenereScheme_perfectlySecret_iff`, `vigenereTable5_encrypt`, `vigenereTable6_decrypt` |
| `NumberTheory.lean` | Primes/composites (`paper.md:27`), coprimality (`paper.md:80`), Euclidean algorithm Eq. (6) (`paper.md:81–97`), Euler totient Eq. (7) (`paper.md:97–104`), extended Euclid Eq. (8) (`paper.md:104–108`) | `prime_iff_one_lt_and_divisors`, `composite_iff_exists_mul`, `coprime_example_18_35`, `euclidean_division_step`, `euclidean_algorithm_terminates`, `euclidean_example_270_192`, `totient_mul_primes_eq`, `euler_totient_theorem`, `extended_euclid_modInv_spec`, `modInv_solution_iff` |
| `RSA.lean` | Five-step key generation (`paper.md:70–80`), Equations (9)–(11) (`paper.md:116, 123, 139`), factoring security (`paper.md:68, 111`), worked example (`paper.md:120–144`) | `RSAPublicKey`, `RSADesc`, `rsaEncrypt`, `rsaDecrypt`, `rsaKeyGen`, `rsaKeyGen_spec`, `rsa_decrypt_encrypt`, `rsa_encrypt_bijective_fin`, `rsa_totientHard_iff_factoringHard`, `rsa_oneWay_implies_factoringHard`, `rsaExampleDesc`, `rsaExample_encrypt_B`, `rsaExample_decrypt_D` |

### Upstream Library Reuse

- **`Mathlib`**: `ZMod`, `ZMod.finEquiv`, `Nat.Prime`, `Nat.Coprime`, `Nat.divisors`, `Nat.gcd_eq_gcd_ab`, `Nat.totient`, `Nat.totient_mul`, `Nat.totient_prime`, `Nat.ModEq.pow_totient`.
- **`Cslib`**: `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, `EncScheme.ofPure`, `EncScheme.PerfectlySecret`, `EncScheme.CiphertextIndist`, `EncScheme.perfectlySecret_iff_ciphertextIndist`, `EncScheme.perfectlySecret_keySpace_ge`.
- **`CslibFrontier`**:
  - `Cslib.Crypto.Protocols.PerfectSecrecy.additiveOTP`, `additiveOTP_ciphertextDist_eq_uniform`, `additiveOTP_perfectlySecret`, `EncScheme.ciphertextIndist_ofPure_uniformOfFintype_iff`, `EncScheme.ciphertextIndist_ofPure_uniformOfFintype_of_existsUnique`.
  - `Turing.MultiTapeTM.BinaryGcd.gcdStep`, `BinaryGcd.iterate_gcdStep_eq`, `BinaryGcd.modInv`, `BinaryGcd.mul_modInv_modEq_one`, `ComputableInPolyTime.binary_gcd`, `ComputableInPolyTime.binary_modInv`.
  - `Cslib.Crypto.RSAPublicKey`, `RSADesc`, `rsaEval`, `rsaInvert`, `rsa_pow_mul_modEq`, `rsaInvert_rsaEval`, `rsaEval_rsaInvert`, `rsaEval_bijective_fin`, `rsaEval_bijective_units`, `computableInPolyTime_rsaEval`, `computableInPolyTime_rsaInvert`, `RSADesc.factorOfTotient_eq`, `totientHard_iff_modulusFactoringHard`, `RSAOneWay.rsaKeyRecoveryHard`, `RSAOneWay.totientHard`, `RSAOneWay.modulusFactoringHard`.

## Formalization Notes

The following minor statement discrepancies and clerical misprints in `arXiv:2411.14451`
(`paper.md`) were clarified during formalization; each
mathematical discrepancy is accompanied by a compiling Lean theorem under standard Lean axioms:

1. **Distinct primes in Equation (7) (`paper.md:98–102`)**: The source states that if `n = p * q`
   is the product of two primes `p` and `q`, then `Φ(n) = Φ(p) Φ(q) = (p - 1)(q - 1)`, without
   explicitly stating `p ≠ q`. When `p = q`, `φ(p * p) = p * (p - 1) ≠ (p - 1) * (p - 1)`
   (`Papers.arxiv_2411_14451.totient_prime_sq_ne`, with concrete counterexample `p = 2` in
   `Papers.arxiv_2411_14451.totient_eq7_counterexample_two`). Adding `p ≠ q` yields the
   sharp identity in `Papers.arxiv_2411_14451.totient_mul_primes_eq` (matching `RSADesc.hpq`).
2. **Coprimality condition misprint (`paper.md:104`)**: While Step 4a (`paper.md:76`) and the
   worked example (`paper.md:126`) correctly require `gcd(e, φ(n)) = 1`, `paper.md:104` prints
   `gcd(en, e) = 1`. For any `e > 1` and any `n : ℕ`, `gcd(e * n, e) = e ≠ 1`
   (`Papers.arxiv_2411_14451.gcd_mul_self_ne_one`). The formalization uses the intended
   condition `Nat.Coprime e ((p - 1) * (q - 1))`.
3. **Table 5 and Table 6 row-1 numeric misprint (`paper.md:248, 276`)**: Under the paper's
   0-indexed Vigenère convention `A = 0, B = 1, ..., L = 11, M = 12, ..., Z = 25` (`paper.md:57`),
   row 1 of Table 5 (`paper.md:248`) prints the numeric plaintext value of `M` as `11` alongside
   key `D = 3` and ciphertext `15` (`P`), and row 1 of Table 6 (`paper.md:276`) prints the
   decrypted value of `P = 15` under `D = 3` as `11`. In fact `(11 + 3) mod 26 = 14 ≠ 15` and
   `(15 + (26 - 3)) mod 26 = 12 ≠ 11`, whereas using the true index `M = 12` yields
   `(12 + 3) mod 26 = 15` (`P`) and `(15 + (26 - 3)) mod 26 = 12` (`M`), matching the paper's
   ciphertext `'PILJZWKIDTDATSHP'` (`Papers.arxiv_2411_14451.vigenereTable5_row1_misprint_refuted`,
   `Papers.arxiv_2411_14451.vigenereTable6_row1_misprint_refuted`).
4. **Remainder inequality in Equation (6) (`paper.md:84–85`)**: Equation (6) writes non-strict
   bounds `0 ≤ r ≤ b` and `0 ≤ r₁ ≤ r` in the Euclidean algorithm. Allowing `r = b` admits
   stationary divisions such as `6 = 6 * 0 + 6` that do not strictly decrease the remainder
   (`Papers.arxiv_2411_14451.euclidean_nonstrict_bound_stall`). The formalization uses strict
   Euclidean division `0 ≤ r < b` (`Papers.arxiv_2411_14451.euclidean_division_step`).
5. **Non-theorem source content and minor prose clarifications**: Table 4 (`paper.md:217–238`)
   reproduces empirical English-language letter frequencies from Tan et al. (2021) rather than
   a mathematical claim, and Figure 1 row `W` (`paper.md:327`) omits one cell (`S`) in the OCR
   table while the complete Vigenère square is formalized via `vigenereSquare`. On `paper.md:65`,
   the count `26 ^ K` (with `26 ^ 7 = 8,031,810,176` verified in `vigenere_keySpace_seven`) is
   formalized as the number of length-`K` keywords over the 26-letter alphabet (rather than
   values for a single letter). Notice also that the worked RSA example (`p = 2, q = 7, n = 14`,
   `M = 2`) has `gcd(2, 14) = 2 ≠ 1`, so its decryption correctness relies on the full CRT/Fermat
   identity `rsa_pow_mul_modEq` rather than Euler's totient theorem on units alone.
