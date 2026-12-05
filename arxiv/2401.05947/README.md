# Send Message to the Future? Blockchain-based Time Machines for Decentralized Reveal of Locked Information (`arXiv:2401.05947`)

Lean 4 (`v4.36.0`) formalization of the reveal-verifiable secret sharing protocol, its security analysis (Lemmas 6.1–6.4), and the worked numerical example (Appendix A) from Zhuolun Li, Srijoni Majumdar, and Evangelos Pournaras (`arXiv:2401.05947`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Send Message to the Future? Blockchain-based Time Machines for Decentralized Reveal of Locked Information*
- **Author(s)**: Zhuolun Li, Srijoni Majumdar, Evangelos Pournaras
- **Copyright**: Copyright © 2024 Zhuolun Li, Srijoni Majumdar, Evangelos Pournaras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.05947 (`arXiv:2401.05947`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Modeling Conventions

This package formalizes all mathematical definitions, protocol constructions, correctness properties, security lemmas, and the numerical example in `main.tex`:

- **Section 2.2 (`main.tex:123-149`)**: Shamir secret sharing and one-time pad background recalled directly from `Cslib.Crypto.Protocols.SecretSharing.Shamir` and `Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad`.
- **Section 5 (`main.tex:248-329`)**: The reveal-verifiable secret sharing (RVSS) protocol over `Cslib.Crypto.PairingGroupFamily`, `Cslib.Crypto.Protocols.SecretSharing.Shamir.Params`, and `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, including Diffie–Hellman share derivation, bilinear pairing reveal-verification, threshold-$t$ Lagrange reconstruction, broadcast ciphertext count, and end-to-end message decryption.
- **Section 6.2 (`main.tex:343-378`, Lemmas 6.1–6.3)**: Message secrecy before decryption formalized in an algebraic Dolev–Yao symbolic model (`MvPolynomial` exponents over `ℤ` for group/exponentiation/bilinear-pairing algebra, `Finsupp` over `ZMod 2` for exact AC-UN XOR payloads, bidirectional `G₁ ↔ Payload` conversion, and threshold-$t$ Lagrange interpolation), mirroring the paper's Tamarin Prover model and proving both honest threshold recovery completeness and secrecy against external adversaries and coalitions of up to $t - 1$ malicious secret holders. In addition, `ComputationalSecrecy.lean` establishes an exact fixed-group reduction to `Cslib.Crypto.coCdhExperiment` in the maximal-threshold regime ($t = n$, covering Lemma 6.1's 3-holder broadcast $(g_1, g_2, pk_1, pk_2, pk_3, g_1^r, g_2^r, \alpha_3)$).
- **Section 6.2.1 (`main.tex:380-393`, Lemma 6.4)**: Public verifiability of correct decryption under arbitrary malicious-client broadcasts $(a, b) \in G_1 \times G_2$, together with uniform polynomial-time boolean verifiers on encoded group elements.
- **Appendix A (`main.tex:521-531`)**: Full verification of every intermediate value in the 4-holder, threshold-3 numerical example modulo 23 ($g_1 = 11$, $sk = (3, 4, 5, 6)$, $k = 22$, $r = 7$, $P(x) = 6x^2 + 16x + 22$, $\alpha_3 = 24$, $\alpha_4 = 17$, and reconstruction of $k = 22$ from any 3 shares), together with a concrete prime-order `Cslib.Crypto.PairingGroupFamily` over `ZMod q` and unconditional non-degenerate witnesses.

Sections 3–4 (system architecture narrative), Section 7 (Arbitrum Sepolia empirical latency, scalability, and energy measurements), and Section 8 (PrefLib empirical strategic-voting simulations) contain no formal mathematical claims and are outside formalization scope.

Following `CslibFrontier.Crypto.Computational.Pairing`, prime-order cyclic groups are written additively (`r • g` for multiplicative $g^r$, `x + y` for $x \cdot y$, and `0` for identity $1$). In `Shamir.Params F (Fin n)`, the field `params.threshold` equals $t - 1$, so the reconstruction threshold is $t = \text{params.threshold} + 1$ with 0-indexed holders `i : Fin n` corresponding to paper indices $1, \dots, n$.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2401_05947.lean` | Root re-export umbrella for the package. |
| `Papers/arxiv_2401_05947/Protocol.lean` | Section 5 RVSS protocol definitions, pairing verification, threshold reconstruction correctness, end-to-end decryption, and Section 2.2 Shamir/OTP background recalls. |
| `Papers/arxiv_2401_05947/Verifiability.lean` | Section 6.2.1 Lemma 6.4 (malicious-client verifiability) and polynomial-time public verifiers. |
| `Papers/arxiv_2401_05947/SymbolicSecrecy.lean` | Section 6.2 symbolic Dolev–Yao / Tamarin model, honest protocol completeness, constructive holder-elimination homomorphism, and Lemmas 6.1, 6.2, and 6.3. |
| `Papers/arxiv_2401_05947/ComputationalSecrecy.lean` | Exact fixed-group co-CDH reduction over `Cslib.Crypto.coCdhExperiment` for maximal-threshold external share secrecy. |
| `Papers/arxiv_2401_05947/Examples.lean` | Complete Appendix A numerical example verification, concrete `zmodPairingGroupFamily`, and non-vacuity witnesses. |

## Paper-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| §2.2 Shamir & OTP background (`main.tex:125-130, 293`) | `Papers.arxiv_2401_05947.background_shamir_correct`, `background_shamir_privacy`, `background_otp_perfectlySecret` |
| §5.2–5.3 Share agreement (`main.tex:289, 315, 324`) | `Papers.arxiv_2401_05947.holderShare_eq_clientShare` |
| §5.2–5.3 Honest pairing verification (`main.tex:291, 304, 326`) | `Papers.arxiv_2401_05947.verifyShare_iff_eq_clientShare`, `verifyShare_holderShare` |
| §5.2–5.3 Threshold reconstruction & decryption (`main.tex:293, 304, 327-328`) | `Papers.arxiv_2401_05947.reconstructKey_eq_secret`, `reconstructKey_and_decrypt_of_verified_shares`, `card_maskedHolderFinset` |
| §6.2 Lemma 6.1 (`\label{lemma: tamarin}`, `main.tex:348-355`) | `Papers.arxiv_2401_05947.lemma_6_1_tamarin_three_holders`, `lemma_6_1_tamarin_three_holders_exact`, `lemma_6_1_computational_three_holders` |
| §6.2 Lemma 6.2 (`\label{lemma: any_external}`, `main.tex:359-367`) | `Papers.arxiv_2401_05947.lemma_6_2_any_external_adversary`, `lemma_6_2_holder_reduction_step`, `derivable_dropLastTerm_external` |
| §6.2 Lemma 6.3 (`\label{lemma: adversarial_secret_holders}`, `main.tex:371-378`) | `Papers.arxiv_2401_05947.lemma_6_3_adversarial_secret_holders`, `coalition_cannot_derive_secret_or_honest_share` |
| §6.2.1 Lemma 6.4 (`main.tex:385-391`) | `Papers.arxiv_2401_05947.lemma_6_4_verifiability_under_malicious_client`, `verifyClient_iff_exists_common_scalar`, `verifyShare_iff_eq_holderShare_of_verifyClient`, `not_verifyShare_of_ne_scalars`, `computableInPolyTime_publicCheckClient`, `computableInPolyTime_publicCheckShare` |
| Appendix A numerical example (`main.tex:523-530`) | `Papers.arxiv_2401_05947.appendixA_publicKeys`, `appendixA_broadcast`, `appendixA_shares`, `appendixA_sharingPoly`, `appendixA_evals`, `appendixA_ciphertexts`, `appendixA_recover_eval_3`, `appendixA_reconstruct_123`, `appendixA_reconstruct_all_triples` |

## Upstream Libraries Reused

- **`Cslib`**: `Cslib.Crypto.Protocols.SecretSharing.Shamir` (`Params`, `authorized`, `reconstruct`, `schemeWith`, `reconstruct_view_eq_secret`, `view_indist_of_tailSampler`), `Cslib.Crypto.Protocols.PerfectSecrecy.{Encryption,OneTimePad}` (`EncScheme`, `otp`, `otp_perfectlySecret`).
- **`CslibFrontier`**: `CslibFrontier.Crypto.Computational.Pairing` (`PairingGroupFamily`, `ofSmulGenerator`, `pair_generator`, `computableInPolyTime_pairEncoded`), `CslibFrontier.Crypto.Computational.Pairing.Assumptions` (`coCdhExperiment`, `coCdhAdvantage`), `CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation` (`Params.pointOrZero`, `Params.pointOrZero_injective`), `CslibFrontier.Foundations.Data.Polynomial.LagrangeEval` (`Lagrange.eval_basis_ne_zero`), `CslibFrontier.Probability.PMF.Uniform` (`uniformOfFintype_bind_equiv`, `uniformOfFintype_bind_bind_fst_equiv`), `CslibFrontier.Computability.Machines.Turing.MultiTape.*` (`ComputableInPolyTime`).
- **`Mathlib`**: `Mathlib.LinearAlgebra.Lagrange`, `Mathlib.Algebra.MvPolynomial.CommRing`, `Mathlib.Data.Finsupp.Basic`, `Mathlib.Data.ZMod.Basic`, `Mathlib.Data.BitVec`, `Mathlib.Data.Nat.Bitwise`.
