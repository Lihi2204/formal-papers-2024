# Offline Digital Euro: a Minimum Viable CBDC using Groth-Sahai proofs

Lean 4 formalization of the cryptographic protocol, algebraic proofs, security reductions, and
efficiency analysis from *Offline Digital Euro: a Minimum Viable CBDC using Groth-Sahai proofs*
by Leon Kempen and Johan Pouwelse (`arXiv:2407.13776v1`).

All definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2407_13776`, building directly on canonical
cryptographic carriers from `CslibFrontier` (`PrimeOrderGroupFamily`, `PairingGroupFamily`,
`DiscreteLog`, `CDH`, `DDH`, `elGamalEncrypt`, `elGamalDecrypt`, `symmetricDDHCheck`,
`schnorrNativeROMScheme`) and `Mathlib`.

**Scope:** This formalization covers all mathematical definitions, protocol equations, correctness,
blindness, soundness, knowledge extraction, double-spending detection, and symbolic/Table 1 size
claims across Sections 4, 5, 6, and 7.3 of `main.tex`. The Kotlin/IPv8 mobile prototype UI
(§7.1), JPBC elliptic-curve library configuration (§7.2), and hardware runtime measurements (§7.4)
are empirical engineering evaluations outside formal theorem scope.

## Source & Attribution

- **Title**: *Offline Digital Euro: a Minimum Viable CBDC using Groth-Sahai proofs*
- **Author(s)**: Leon Kempen, Johan Pouwelse
- **Copyright**: Copyright © 2024 Leon Kempen, Johan Pouwelse (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.13776 (`arXiv:2407.13776v1`, July 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0 / `CC-BY-4.0`) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Lean Formalization License**: Apache License, Version 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0) for the Lean 4 source files and companion documentation in this directory.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode, and Section 7 of Apache-2.0; see https://www.apache.org/licenses/LICENSE-2.0).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Paper Correspondence

| Source Section / Equation (`main.tex`) | Lean Module | Main Declarations |
| :--- | :--- | :--- |
| §4 Security assumptions (`main.tex:232–240`) & §5.1 Blind Schnorr Signatures, Fig. 1 (`main.tex:247–296`) | `Papers.arxiv_2407_13776.BlindSchnorr` | `BlindSchnorrSignature`, `BlindSchnorrTranscript`, `bssRun`, `bssVerify`, `schnorrSign`, `bss_complete`, `bss_unique_blinding`, `bss_perfect_blindness`, `bss_view_independent_of_msg`, `bss_sig_independent_of_nonce`, `bss_units_blinding_support_exclusion`, `bss_special_soundness`, `bss_unhashed_malleability`, `schnorr_eufCma_of_cdh` |
| §5.2 Bilinear pairings, Eq. 1 (`main.tex:298–335`) & §5.3 Groth–Sahai proofs, Eqs. 2–3 (`main.tex:337–425`) | `Papers.arxiv_2407_13776.GrothSahai` | `extendedPairing`, `GSCrs`, `GSTrapdoor`, `GSRandomization`, `GSProof`, `gsCommitX`, `gsCommitY`, `gsProveWithRand`, `gsProve`, `gsVerify`, `gsExtractX`, `gsExtractY`, `pair_nondegenerate_of_ne_zero`, `extendedPairing_add_left`, `extendedPairing_add_right`, `gsVerify_gsProve`, `gsExtractX_gsProve`, `gsExtractY_gsProve`, `gsVerify_sound`, `gsVerify_iff_exists_gsProve`, `gsCommitX_oneWay_of_cdh`, `gsCommitX_indcpa_of_ddh`, `symmetric_no_ddh`, `symmetric_gsCommitX_public_test_iff` |
| §6.1–6.5 Digital euro protocol & double-spending detection, Eqs. 4a–4b (`main.tex:459–525`) | `Papers.arxiv_2407_13776.Protocol` | `TransactionRecord`, `DigitalEuro`, `TransferPackage`, `txTargetAt`, `withdrawEuro`, `makeTransferPackage`, `applyTransfer`, `ValidTransferPackage`, `ValidEuroChain`, `tx_pairing_target`, `tx_link_inverse`, `tx_link_unique_d1`, `withdrawEuro_valid`, `makeTransferPackage_valid`, `applyTransfer_valid`, `transfer_preserves_valid`, `validChain_targets_determined`, `validChain_every_proof_extracts`, `exists_unique_first_divergence`, `doubleSpend_distinct_theta1_of_ne_rand`, `doubleSpend_randomness_collision_prob`, `doubleSpend_randomness_collision_negligible`, `doubleSpend_case1_equal_pre_deposit`, `doubleSpend_ttp_identifies_cheater`, `doubleSpend_same_rand_mismatch` |
| §6.6 Efficiency analysis, Eq. 5 (`main.tex:526–535`) & §7.3 Table 1 (`main.tex:591–636`) | `Papers.arxiv_2407_13776.Efficiency` | `gsProofSize`, `digitalEuroSize`, `digitalEuroSize_symmetric_withTarget`, `digitalEuroSize_symmetric_withoutTarget`, `digitalEuroSize_succ`, `table1_typeA_size`, `table1_typeE_size`, `table1_typeF_size`, `table1_size_ordering` |
| End-to-end concrete prime-order witnesses | `Papers.arxiv_2407_13776.Witness` | `primeModGroupFamily`, `primeModPairingFamily`, `desc7`, `witness_blindSchnorr`, `witness_grothSahai_and_symmetric_test`, `witness_digitalEuro_lifecycle_and_doubleSpend` |

## Formalization Notes

1. **Additive group convention & scalar conversions (`main.tex:309–315`, `483–485`, `505`):**
   Following `Cslib.Crypto.PrimeOrderGroupFamily` and `Cslib.Crypto.PairingGroupFamily`, prime-order
   groups `G₁`, `G₂`, and `G_T` are written additively as `ZMod p`-modules (`a • g` for `g^a`,
   `+` for group multiplication, `0` for identity). In §6.3 (`main.tex:483`, `505`), the target
   exponents `e(g₁, g₂)^σ` and `e(g₁, g₂)^{T_{i-1}}` implicitly convert signatures and target-group
   elements into scalars in `ZMod p`; the formalization parameterizes these conversions explicitly
   by `sigmaToScalar` and `targetToScalar`.

2. **Figure 1 Blind Schnorr arrow label (`main.tex:283` vs. `main.tex:263`):**
   In the tabular protocol summary (Figure 1, `main.tex:283`), the client-to-signer message arrow is
   typeset as `c`, whereas the numbered protocol specification (`main.tex:263–264`, Steps 3–4)
   correctly states that the client sends the blinded challenge `c' = c + β` and the signer computes
   `σ' = k - c' x`. `bssRun` follows Steps 3–4 (`c' = c + β`).

3. **Blind Schnorr blinding domain `(ZMod q)ˣ` vs. `ZMod q` (`main.tex:262`):**
   Step 2 of §5.1 (`main.tex:262`) samples blinding factors `α, β ∈ (ZMod q)ˣ`. As proved in
   `Papers.arxiv_2407_13776.bss_units_blinding_support_exclusion`, restricting `α, β` to nonzero
   units forces `sig.sigma ≠ tr.blindedResponse` and `sig.challenge ≠ tr.blindedChallenge`, whereas
   sampling `(α, β)` uniformly over all of `ZMod q × ZMod q` yields exact statistical independence
   between the signer's transcript and the client's final signature (`bss_perfect_blindness`,
   `bss_view_independent_of_msg`, `bss_sig_independent_of_nonce`).

4. **Symmetric vs. asymmetric pairings and commitment hiding (`main.tex:352`, `479`, `608`, `681–682`):**
   Section 5.3 notes that both symmetric (`G₁ = G₂`, such as Type A and Type E curves in §7.3–7.4)
   and asymmetric pairings work functionally for the protocol. Indeed, our proofs of Groth–Sahai
   completeness (`gsVerify_gsProve`), perfect soundness (`gsVerify_sound`), trapdoor extraction
   (`gsExtractX_gsProve`, `gsExtractY_gsProve`), multi-hop validity (`transfer_preserves_valid`),
   and TTP double-spending revocation (`doubleSpend_ttp_identifies_cheater`) hold uniformly for all
   symmetric and asymmetric `PairingGroupFamily` instances. However, because the paper's commitment
   `(c₁, c₂) = (r • g₁, r • u + X)` is ElGamal encryption in `G₁`, its IND-CPA hiding property
   (`gsCommitX_indcpa_of_ddh`) relies on DDH in `G₁`, which holds only in asymmetric pairings
   (e.g. Type F BN-curves). On any symmetric pairing (`P.G₁ = P.G₀.self`), DDH fails
   (`symmetric_no_ddh`) and any observer knowing only the public CRS `(g₁, u)` can deterministically
   test whether a candidate public key `X'` matches a transaction proof via two pairing evaluations
   (`symmetric_gsCommitX_public_test_iff`, witnessed concretely at `p = 7` in
   `witness_grothSahai_and_symmetric_test`). Note also that under `P.G₀.CDH`, recovering a random
   committed public key `X` from `(c₁, c₂)` alone remains computationally hard
   (`gsCommitX_oneWay_of_cdh`).
