# Formalization of `arXiv:2401.14076`

Lean 4 formalization of *Quantum Resistant Ciphertext-Policy Attribute-Based Encryption Scheme with Flexible Access Structure* by Shida Shamsazad (`arXiv:2401.14076`). All definitions, theorems, counterexamples, and non-vacuity witnesses are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms, building on canonical negacyclic-ring, Module-LWE, Shamir secret sharing, and probabilistic oracle-game libraries from `Mathlib` and `CslibFrontier`.

**Scope summary:** All sound results in the paper — Section 3.1 (Theorem 4 on scaled-error Ring-LWE), Section 3.2 (access-tree sharing `Share` and repaired Lagrange reconstruction `Combain`), and Sections 3.7–3.8 (Theorem 5 on adaptive semantic security in `R_q`, proved via a corrected two-hybrid Ring-LWE argument) — are formalized in full. Section 3.6 (decryption correctness in `R_q`, Equations (13)–(16)) is **refuted** for every valid parameter set both constructively (`decryptRq_correctness_refuted`) and cryptographically under Ring-LWE (`authorized_decryption_impossible_in_Rq`), while its algebraic counterpart modulo `p` admits a key-free public-key attack (`public_key_keyfree_attack_mod_p`); see [Section 3.6 Decryption Correctness (Refuted in `R_q`)](#section-36-decryption-correctness-refuted-in-r_q) and [Formalization Notes](#formalization-notes) below.

## Source & Attribution

- **Title**: *Quantum Resistant Ciphertext-Policy Attribute-Based Encryption Scheme with Flexible Access Structure*
- **Author(s)**: Shida Shamsazad
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2401.14076 (`arXiv:2401.14076`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Section 3.6 Decryption Correctness (Refuted in `R_q`)

- **Section 3.6 Decryption Correctness — Equations (13)–(16) (`paper.md:191-229`, `arXiv:2401.14076`)**: constructively refuted in `R_q` by `Papers.arxiv_2401_14076.decryptRq_correctness_refuted` (paired with the standing-hypothesis non-vacuity witness `Papers.arxiv_2401_14076.standing_hypotheses_nonvacuous`) and cryptographically refuted under Ring-LWE by `Papers.arxiv_2401_14076.authorized_decryption_impossible_in_Rq`. For every valid parameter set `params : CPABEParams` (arbitrary `n ≥ 1`, distinct odd primes `2 < p < q`, `U ≥ 1`), even with zero noise on all keys and ciphertexts, all polynomials invertible modulo `p` and `q`, plaintext `M = 0`, and a single-leaf satisfied tree `T = leaf 0`, both unsigned (`ZMod.val`) and centered (`ZMod.valMinAbs`) decryption in `R_q` output `q mod p ≠ 0 = M`. Moreover, under Ring-LWE, no PPT decryption algorithm can distinguish encryptions of `0` and `1` in `R_q` even when given the complete valid secret key for every attribute in `U`. Conversely, `Papers.arxiv_2401_14076.decrypt_mod_p_algebraic` verifies that Equations (13)–(16) hold identically if arithmetic is performed in `R_p` (omitting modulo-`q` reduction), while `Papers.arxiv_2401_14076.public_key_keyfree_attack_mod_p` proves that in `R_p` any passive eavesdropper with only `(a', PK_0, C', C)` recovers `M` without any secret key or `KeyGen` query. Downstream results not formalized (depend on refuted Section 3.6 Decryption Correctness): none; Theorem 4 (Section 3.1), access-tree secret sharing (Section 3.2), and Theorem 5 (Sections 3.7–3.8) are mathematically independent of Section 3.6 and are formalized in full.

## Formalization Notes

1. **Lagrange weight index swap in Section 3.2, Equation (5) (`paper.md:121`, `arXiv:2401.14076`)**:
   - The printed Lagrange coefficient $\Delta_{i_j, S}(0) = \prod_{t \in S,\, t \ne j} \frac{-i_j}{i_t - i_j}$ swaps the numerator and denominator index orientation relative to the standard weight $\prod_{t \in S,\, t \ne j} \frac{-i_t}{i_j - i_t}$.
   - `Papers.arxiv_2401_14076.paperLagrangeWeight_counterexample` proves that the literal printed formula fails on `q = 5`, `S = {1, 2}`, and `P(y) = y` (yielding `3 ≠ 0 = P(0)`).
   - Replacing Equation (5) with the standard Shamir Lagrange weight (`Shamir.Polynomial.lagrangeWeightAtZero`) repairs reconstruction completely: `Papers.arxiv_2401_14076.combine_shareMap_eq` proves exact recovery `combine T S (shareMap T r rand) = r` over `R_q` for every prime `q`, well-formed distinct-leaf access tree `T`, and satisfying attribute set `S`.

2. **Decryption in `R_q` vs. `R_p` in Section 3.6, Equations (13)–(16) (`paper.md:191-229`, `arXiv:2401.14076`)**:
   - Equations (13)–(16) combine `a_i · [a_i]_p⁻¹ = 1 + k_i · p` (an identity modulo `p`, i.e., in `ℤ[X]/(X^n + 1)`) with arithmetic in `R_q = ℤ_q[X]/(X^n + 1)` where `p` is invertible modulo `q`. Reducing products modulo `q` adds unknown multiples of `q` whose residues modulo `p` do not vanish (since `gcd(p, q) = 1`), breaking recovery even at zero noise (`decryptRq_correctness_refuted`).
   - Moreover, in `R_q` the secret keys `{SK_{i,u}}` do not cancel the `p`-scaled Ring-LWE mask on `C`, and `authorized_decryption_impossible_in_Rq` shows that under Ring-LWE no alternative PPT decryption algorithm in `R_q` can recover plaintexts even for a fully authorized user.
   - Conversely, carrying out the scheme in `R_p` makes Equations (13)–(16) hold identically (`decrypt_mod_p_algebraic`), but reduces `PK_0 ≡ a · s (mod p)`, `C' ≡ a' · r (mod p)`, and `C ≡ PK_0 · r + M (mod p)` with `a = a'` (or `PK_0 = a' · s`), allowing anyone holding only the public key and ciphertext to recover `M = C - [a']_p⁻¹ · PK_0 · C'` (`public_key_keyfree_attack_mod_p`).

3. **Exact `1/2` claim in Hybrid 1 — Section 3.8, Equation (23) (`paper.md:290-294`, `arXiv:2401.14076`)**:
   - Section 3.8 transitions from the real CP-ABE game to Hybrid 1 (uniform `(PK_0, {PK_i}, {SK_u})`) and asserts in Equation (23) that `Pr(b = b') = 1/2` identically in Hybrid 1.
   - `Papers.arxiv_2401_14076.eq_23_hybrid1_counterexample` proves that Equation (23) is false as stated: on the valid parameter set `n = 1`, `p = 3`, `q = 7`, `U = 1` with the non-degenerate centered binomial noise distribution `CBD_1` on `{-1, 0, 1} ⊆ ℤ_7`, the zero-query admissible adversary `hybrid1Distinguisher` that tests `ct.cMain ≠ 0` wins Hybrid 1 with exact probability `15 / 28 > 1 / 2` (caused by the event `PK_0 = 0`, where `PK_0 · r = 0` leaves the short noise term `p · e'''` non-uniform).
   - Theorem 5 itself (`paper.md:245-248`, Eq. (17) & (24)) remains **true** in `R_q` and is proved in `Papers.arxiv_2401_14076.Security` by adding a second Ring-LWE hybrid (`ctHopReduction`) over the encryption randomness `r`, using the exact affine-shift identity `shareMap_add_const` (`shareMap T r rand i = r + shareMap T 0 rand i`) to replace `(C', C - M_b, {C_i - PK_i · Δ_i})` with independent uniform elements of `R_q` and thereby achieve exact winning probability `≤ 1 / 2` in Hybrid 2.

4. **Notation clarifications**:
   - The paper uses `n` for both the ring degree in `R_q = ℤ_q[X]/(X^n + 1)` and the size of the attribute universe `U`; `CPABEParams` separates them cleanly as `n` and `numAttrs`.
   - `Setup` (`paper.md:134`) defines `PK_i = a_i · s + p · e_i` (matching Equations (12)–(13) and the Hybrid 1 reduction in `paper.md:258`), and access trees carry distinct leaf attributes (`L_T ⊆ U`, matching Equations (11) and (21)) with fewer than `q` children per inner node so evaluation points `1, …, |ch_v|` are distinct in `ℤ_q`.

## Module Structure & Main Results

| Source section / claim (`paper.md`) | Module | Main Lean declaration(s) | Status |
| :--- | :--- | :--- | :--- |
| §3.1 Definitions 1 & 3 (`paper.md:50-61`) | `ScaledRLWE.lean` | `Rq`, `DecisionRLWE`, `scaledNoise`, `scaleSampleWord` | Formalized |
| §3.1 Theorem 4 (`paper.md:62-69`, Eq. (1)) | `ScaledRLWE.lean` | `theorem_4_scaled_module_lwe`, `theorem_4_scaled_rlwe`, `theorem_4_scaled_rlwe_encoded`, `decisionRLWE_guessing_bound`, `theorem_4_hypotheses_nonvacuous` | Proved |
| §3.2 Access Tree & `Share`/`Combain` (`paper.md:70-125`, Eq. (2)–(5)) | `AccessTree.lean` | `AccessTree`, `satisfies_mono`, `toAccessStructure`, `shareMap`, `shareMap_add_const`, `combine`, `combine_add`, `combine_mul_const`, `combine_shareMap_eq`, `paperLagrangeWeight_counterexample`, `accessTree_nonvacuous` | Proved (Eq. (5) repaired with counterexample) |
| §3.3–3.5 `Setup`/`KeyGen`/`Enc` (`paper.md:127-190`, Eq. (6)–(11)) | `Scheme.lean` | `Rp`, `CPABEParams`, `PublicKey`, `MasterSecretKey`, `UserSecretKey`, `Ciphertext`, `setupWithCoins`, `keyGenWithCoins`, `encryptWithCoins`, `standing_hypotheses_nonvacuous` | Formalized |
| §3.6 Decryption Correctness (`paper.md:191-229`, Eq. (13)–(16)) | `Scheme.lean`, `Security.lean` | `decryptRq_correctness_refuted`, `authorized_decryption_impossible_in_Rq`, `decrypt_mod_p_algebraic`, `public_key_keyfree_attack_mod_p` | Refuted in `R_q`; mod-`p` key-free attack |
| §3.7–3.8 Adaptive Semantic Security — Theorem 5 (`paper.md:230-303`, Eq. (17)–(24)) | `Security.lean` | `AdaptiveAdversary`, `cpabeGame`, `cpabeGameWithAdm_eq_keyHop_realGame`, `keyHop_randomGame_eq_ctHop_realGame`, `ctHop_randomGame_succProbability_le_half`, `theorem_5_concrete_bound`, `theorem_5_adaptive_semantic_security`, `theorem_5_hypotheses_nonvacuous` | Proved (two-hybrid proof) |
| §3.8 Eq. (23) Hybrid-1 exact-`1/2` claim (`paper.md:290-294`) | `HybridCounterexample.lean` | `hybrid1CounterexampleParams`, `cbd1Noise`, `hybrid1Distinguisher`, `eq_23_hybrid1_counterexample` | Counterexample (`15/28 > 1/2`) |
