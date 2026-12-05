# Blockchain Based Zero-Knowledge Proof of Location in IoT (`arXiv:2406.18389`)

Lean 4 (`v4.36.0`) formalization of Wei Wu, Erwu Liu, Xinglin Gong, and Rui Wang,
*Blockchain Based Zero-Knowledge Proof of Location in IoT* (`arXiv:2406.18389`, IEEE ICC 2020),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Blockchain Based Zero-Knowledge Proof of Location in IoT*
- **Author(s)**: Wei Wu, Erwu Liu, Xinglin Gong, Rui Wang
- **Copyright**: Copyright © 2024 Wei Wu, Erwu Liu, Xinglin Gong, Rui Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.18389 (`arXiv:2406.18389`); DOI: https://doi.org/10.1109/ICC40277.2020.9149366
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Structure

All declarations live in `namespace Papers.arxiv_2406_18389` and are re-exported by
`Papers/arxiv_2406_18389.lean`. The formalization covers all mathematical definitions,
cryptographic protocol constructions, algebraic verification identities, and security claims in
Sections II, III, and IV.A of `main.tex`. Section IV.B (`main.tex:400–427`) reports hardware
execution-time measurements (Circom/Snarkjs on a MateBook 13) rather than mathematical theorems
and is therefore outside the scope of formal proof.

| Module | Source Coverage (`main.tex`) | Key Definitions & Results |
| :--- | :--- | :--- |
| `Papers/arxiv_2406_18389/QAP.lean` | §II.B, §III.B (Eqs. (2)–(6), (15), (19)) | `QAP`, `targetPoly`, `Satisfies`, `SatisfiesGates`, `qap_satisfies_iff_satisfiesGates`, `QAP.quotientPoly_unique`, `QAP.natDegree_quotientPoly_le`, `qap_eval_soundness_bound`, `eq4_product_breaks_linearity`, `sampleQAP_satisfies` |
| `Papers/arxiv_2406_18389/Pinocchio.lean` | §II.B, §III.B, §IV.A (Eqs. (7)–(9), (16)–(27)) | `BilinearGroup`, `basicProtocol_complete`, `setup`, `prove`, `verify`, `prove_setup_eq`, `verify_iff_scalar_eqs`, `zkPoL_pinocchio_complete`, `toxicWaste_forgery`, `toxicWaste_forges_unsatisfiable_witness`, `eq23_literal_typo_fails_restriction`, `agm_consistency_soundness_bound`, `agm_validOps_soundness_bound`, `unblinded_prove_witness_distinguishable`, `blindedProve_complete`, `blindedProve_perfect_zk` |
| `Papers/arxiv_2406_18389/Protocol.lean` | §II.A, §III.A, §III.B Table I, §IV.A (Eqs. (10)–(14), (24), (28)–(30)) | `Block`, `IsValidChainFrom`, `blockchain_tamper_evidence`, `LocationCert`, `PrivacyLevel`, `privacyLevel_partition`, `privacyLevel_strict_hierarchy`, `rand_always_private`, `pcs_level2_public_count`, `reassembleCert_splitCert`, `genRequest`, `apProcessRequest`, `userProcessResponse`, `generation_scheme_complete`, `location_cheating_rejected`, `pk_spoofing_reduces_to_eufCma_and_collision`, `service_verification_complete`, `no_double_spend_same_serial`, `no_double_spend_per_cert`, `digest_preimage_negligible_of_oneWay`, `witness_exponent_negligible_of_discreteLog`, `sampleProtocol_endToEnd_witness` |

## Upstream Libraries Reused

- **Mathlib**: `Polynomial` division and roots (`Mathlib.Algebra.Polynomial.*`), bilinear maps
  (`Mathlib.LinearAlgebra.BilinearMap`), `ZMod` finite fields (`Mathlib.Algebra.Field.ZMod`),
  and metric spaces (`Mathlib.Topology.MetricSpace.Pseudo.Defs`).
- **Cslib / CslibFrontier**:
  - `Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq`
    (`CslibFrontier.Probability.PMF.PolynomialAgreement`) for univariate Schwartz–Zippel soundness
    (`qap_eval_soundness_bound`, `agm_validOps_soundness_bound`).
  - `MvPolynomial.card_filter_eval_eq_zero_mul_card_le`
    (`CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel`) for multivariate variable
    consistency soundness (`agm_consistency_soundness_bound`).
  - `Cslib.Probability.PMF.uniformOfFintype_map_equiv`
    (`CslibFrontier.Probability.PMF.Uniform`) for exact perfect zero-knowledge
    (`blindedProve_perfect_zk`).
  - `Cslib.Crypto.PKE` (`CslibFrontier.Crypto.Computational.Encryption.Scheme`) and
    `Cslib.Crypto.Signature.Scheme` (`CslibFrontier.Crypto.Computational.Signature.Scheme`) for
    the certificate generation scheme (`generation_scheme_complete`, `location_cheating_rejected`).
  - `Cslib.Crypto.AnonymousToken.extracted_succProbability_le`
    (`CslibFrontier.Crypto.Protocols.AnonymousToken.Basic`) for the public-key spoofing reduction
    to signature EUF-CMA plus hash collision (`pk_spoofing_reduces_to_eufCma_and_collision`).
  - `Cslib.Crypto.OneWay` (`CslibFrontier.Crypto.Computational.OneWay`) and
    `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog`
    (`CslibFrontier.Crypto.Computational.DiscreteLog`) for privacy inference reductions
    (`digest_preimage_negligible_of_oneWay`, `witness_exponent_negligible_of_discreteLog`).

## Formalization Notes

Several minor typographical and modeling discrepancies in the compiled source
`main.tex` (`arXiv:2406.18389`) were clarified during formalization;
each mathematical discrepancy is accompanied by a compiling witness under standard Lean axioms:

1. **QAP linear combination typo in Eq. (4) (`main.tex:132–136`)**: Eq. (4)
   prints `\prod_{i=0}^n v_i l_i(x)` (and similarly for `R(x)` and `O(x)`), whereas the
   immediately preceding text (`main.tex:131`) describes them as the *sum* of the variable
   polynomials and Eq. (20) (`main.tex:320`) uses `\sum_{i=m+1}^n v_i l_i(s)`. Theorem
   `Papers.arxiv_2406_18389.eq4_product_breaks_linearity` confirms on `sampleQAP` that the
   literal product reading fails the linear identity of Eq. (5) (`main.tex:141`). The formalization
   uses the intended sum in `QAP.leftAssignment`, `QAP.rightAssignment`, and `QAP.outAssignment`.
2. **Consistency sum notation in Eq. (5) (`main.tex:139–144`)**: Eq. (5) places `v_i` outside
   `\sum_{i=1}^n`, omits parentheses around `\beta_l l_i(x) + \beta_r r_i(x) + \beta_o o_i(x)`,
   and starts the index at `i = 1` rather than `i = 0`. `QAP.consistencyPoly` formalizes the
   intended sum `∑_{i=0}^n v_i (β_l l_i(x) + β_r r_i(x) + β_o o_i(x))`, which satisfies
   `QAP.consistencyPoly_eq_linear_comb`.
3. **Proof slot base typo in Eq. (23) (`main.tex:336–339`)**: Eq. (23) writes `g_o^{R_p(s)}` in
   the third component of `pro_i`, whereas `main.tex:326` and verification Eqs. (25)–(27)
   (`main.tex:352–360`) require `g_r^{R_p(s)}`. Theorems
   `Papers.arxiv_2406_18389.eq23_literal_typo_fails_restriction` and
   `Papers.arxiv_2406_18389.eq23_literal_typo_counterexample` prove that placing `g_o^{R_p(s)}`
   in the `piR` slot fails Eq. (25) whenever `ρ_l ≠ 1`, `ρ_r ≠ 0`, `α_r ≠ 0`, and `R_p(s) ≠ 0`.
   `Proof` and `prove` use the consistent `g_r^{R_p(s)}` base matching Eqs. (25)–(27).
4. **Unblinded proof generation in Eqs. (20)–(23) (`main.tex:319–338`) and zero-knowledge
   (`main.tex:105, 398`)**: Unlike the full Pinocchio construction (Parno et al., 2013), Eqs.
   (20)–(23) omit random blinding shifts `(δ_l, δ_r, δ_o)` along `t(s)`. Consequently, the
   literal prover `prove` is deterministic in `(pk, v)` and distinguishes two different witnesses
   for the same public statement (`Papers.arxiv_2406_18389.unblinded_prove_witness_distinguishable`).
   We formalize both the paper's unblinded scheme (completeness, AGM soundness, and toxic-waste
   forgery) and the standard blinded Pinocchio repair (`blindedProve`, `blindedProveDist`),
   proving both completeness (`blindedProve_complete`) and exact perfect zero-knowledge
   (`blindedProve_perfect_zk`, `sampleBlinded_perfect_zk_indistinguishable`) against a
   witness-free simulator.
5. **Privacy-level reference at `main.tex:372`**: Line 372 refers to the preceding PCS
   walkthrough as "level 1", whereas Section III.B (`main.tex:266, 271, 285`) defines PCS as
   Level 2 with `m = 1` public parameter (`<longitude, latitude>`). Our Table I formalization
   follows `main.tex:248–285` (`pcs_level2_public_count`).
6. **Empirical benchmarks (`main.tex:400–427`)**: Section IV.B reports timing percentages and
   runtime graphs measured via Circom and Snarkjs; these hardware experiments are not formal
   mathematical claims and are not formalized.
