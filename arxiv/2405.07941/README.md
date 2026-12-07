# Efficient and Universal Merkle Tree Inclusion Proofs via OR Aggregation (`arXiv:2405.07941v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **arXiv:2405.07941v1**, built strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of canonical Merkle tree, monotone Boolean formula, access structure, and Sigma protocol definitions in `CslibFrontier` and `Mathlib`.

**Scope summary:** This formalization proves all mathematically sound constructions and properties from Sections 2–4 (Merkle tree inclusion and position binding, full-tree AND aggregation and its `32 GiB` benchmark overhead, Maru embedded-path verification and leaf-specificity, repaired recursive binary-tree OR aggregation, and Section 4.2 nested AND/OR acceptance functions with a full zero-knowledge Sigma-protocol realization), and **formally refutes** two mathematical claims from the source paper under standard Lean axioms: (1) the literal Section 3.2 OR-aggregation verification formula, which is independent of the queried leaf hash and thus accepts non-members, and (2) the central claim in Sections 3.3, 3.4, and 4.1 (Table 1) that a universal single-hash inclusion proof can have proof size independent of the number of leaves $n = 2^d$.

## Source & Attribution

- **Title**: *Efficient and Universal Merkle Tree Inclusion Proofs via OR Aggregation*
- **Author(s)**: Oleksandr Kuznetsov, Alex Rusnak, Anton Yezhov, Dzianis Kanonik, Kateryna Kuznetsova, Oleksandr Domin
- **Copyright**: Copyright © 2024 Oleksandr Kuznetsov, Alex Rusnak, Anton Yezhov, Dzianis Kanonik, Kateryna Kuznetsova, Oleksandr Domin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.07941v1 (`arXiv:2405.07941v1`); DOI: https://doi.org/10.3390/cryptography8030028
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### Refuted Source Claims

- **Section 3.3 / Section 3.4 / Table 1 Row 3 (`arXiv:2405.07941v1`)**: Refutes the central claim that a single universal OR-aggregated proof `π_ORroot` can have proof size independent of the number of leaves $n = 2^d$ while being verified from only a single leaf hash (and optionally the Merkle root). Disproved for exact membership by `Papers.arxiv_2405_07941.no_constant_size_exact_universal_merkle_proof`, `Papers.arxiv_2405_07941.card_choose_le_card_proof_mul_root_exact`, and `Papers.arxiv_2405_07941.merkle_exact_universal_proof_lower_bound`; disproved even under 50% false-positive tolerance by `Papers.arxiv_2405_07941.no_constant_size_approx_universal_merkle_proof` and `Papers.arxiv_2405_07941.pow_le_card_proof_mul_root_approx`; quantified at the Section 3.1 benchmark scale ($n = 2^{30}$, 256-bit hashes) by `Papers.arxiv_2405_07941.exact_universal_proof_paper_scale_lower_bound` ($|\Pi| \ge 2^{226 \cdot 2^{30} - 256}$, over `28 GiB`); non-vacuity witness: `Papers.arxiv_2405_07941.universal_lower_bound_nonvacuity`. Downstream claims not formalized (depend on refuted Section 3.3 / Table 1 Row 3): the simultaneous *Compact* + *Single leaf hash* + *Universal* claim in Section 4.1, Table 1 Row 3 and the Section 3.4 leaf-count-independent scalability/efficiency claims; see `Papers.arxiv_2405_07941.table1_or_aggregation_trilemma` for the sharp trade-off.
- **Section 3.2 OR-Aggregation Equation (`arXiv:2405.07941v1`)**: Refutes soundness of the literal verification equation $\mathcal{V}(\pi_{\mathrm{OR}}, h_i) \equiv \bigvee_{j=1}^m \mathcal{V}(\pi_j, h_j)$ against the Sections 3.2–3.3 inclusion equivalence claims. Disproved by `Papers.arxiv_2405_07941.literalOrAggregateVerify_soundness_refuted` (concrete Merkle witness: `Papers.arxiv_2405_07941.literalOrAggregateVerify_refutation_witness`), and repaired under query-evaluated OR aggregation by `Papers.arxiv_2405_07941.OrProofTree.merkle_leafHash_iff` (at linear proof size $2^d$).

### Detailed Notes

1. **Query variable in Section 3.2 OR-aggregation definition (Section 3.2 vs. Sections 3.2–3.3 inclusion equivalences, `arXiv:2405.07941v1`)**:
   Section 3.2 writes $\mathcal{V}(\pi_{\mathrm{OR}}, h_i) \equiv \bigvee_{j=1}^m \mathcal{V}(\pi_j, h_j)$, where each constituent proof $\pi_j$ on the right-hand side is evaluated on its own fixed leaf hash $h_j$ rather than on the verifier's queried input $h_i$. As proved in `Papers.arxiv_2405_07941.literalOrAggregateVerify_soundness_refuted` (with non-degenerate depth-2 Merkle witness `literalOrAggregateVerify_refutation_witness`), whenever at least one constituent proof is valid, this literal verifier accepts *every* query hash, including non-members. Evaluating each constituent proof on the queried hash instead ($\mathcal{V}(\pi_{\mathrm{OR}}, h) \equiv \bigvee_{j=1}^m \mathcal{V}(\pi_j, h)$) restores exact universal leaf-hash inclusion (`OrProofTree.merkle_leafHash_iff`).

2. **Information-theoretic impossibility of constant-size universal single-hash inclusion proofs (Abstract, Sections 3.3–3.4, and Section 4.1 Table 1 Row 3, `arXiv:2405.07941v1`)**:
   Sections 3.3, 3.4, and Table 1 claim that $\pi_{\mathrm{ORroot}}$ achieves proof size independent of the number of leaves $n = 2^d$, requires only a single leaf hash during verification (with no per-leaf authentication path), and universally verifies inclusion for all leaves while rejecting non-members. Because the map from an $n$-element leaf-hash set $S \subseteq \mathcal{H}$ to an accepting pair $(\pi_S, r_S)$ must be injective for exact membership, pure counting yields $\binom{|\mathcal{H}|}{n} \le |\Pi| \cdot |R|$ (`card_choose_le_card_proof_mul_root_exact` and `merkle_exact_universal_proof_lower_bound`). Even when allowing false positives up to half the digest space ($2m \le |\mathcal{H}|$, vastly weaker than cryptographic soundness), double counting forces $2^n \le |\Pi| \cdot |R|$ (`pow_le_card_proof_mul_root_approx` and `no_constant_size_approx_universal_merkle_proof`), ruling out any proof size bound independent of $n = 2^d$. By contrast, explicit recursive binary-tree OR aggregation (`OrProofTree.build`) and standard Cramer–Damgård–Schoenmakers Sigma-protocol OR composition (`formulaProtocol` on `orTree d`) are mathematically sound and universal, at the unavoidable $\Theta(2^d)$ size (`OrProofTree.leafCount_eq`, `formulaProtocol_transcript_counts`).

3. **Data-block equivalence modulo hash collisions (Sections 3.1–3.3, `arXiv:2405.07941v1`)**:
   The display equations in Sections 3.1–3.3 state inclusion equivalences directly for data blocks $b_i \in \mathcal{M}$ from a leaf hash $h_i = H(b_i)$. For any fixed-length (necessarily non-injective) cryptographic hash function $H$, completeness holds unconditionally for all $b \in \mathcal{M}$, while soundness holds unconditionally at the leaf-hash level (`OrProofTree.merkle_leafHash_iff`) and at the data-block level modulo hash collisions (`maru_embedded_path_soundness_or_collision`, `OrProofTree.merkle_block_soundness_or_collision`, `merkle_position_binding`). Exact data-block equivalence holds when $H$ is injective (`OrProofTree.merkle_block_iff_of_injective`), and `maru_block_iff_collision_counterexample` exhibits an explicit collision witness when $H$ is non-injective.

4. **Binary-prefix unit convention in Section 3.1 (Section 3.1 benchmark calculation, `arXiv:2405.07941v1`)**:
   Section 3.1 states that $2^{30}$ leaf hashes of 256 bits (32 bytes) each require "32 GB" of communication overhead. In binary units this is $2^{30} \times 32 = 32 \cdot 2^{30} = 34{,}359{,}738{,}368$ bytes (`32 GiB`, `2 ^ 38` bits), verified in `andVerificationDataBytes_paper_example`.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2405_07941.Defs` | Leaf-hash Merkle verifier (`merkleVerifyLeafHash`) bridged to `Cslib.Crypto.merkleVerify`, AND/OR verifiers, `OrProofTree`, and `PosFormula` trees (`andTree`, `orTree`, `groupAAndOrGroupB`). |
| `Papers.arxiv_2405_07941.MerkleAggregation` | Section 3.1 AND aggregation & `32 GiB` calculation, Maru completeness/binding/leaf-specificity & collision counterexample, literal Section 3.2 OR refutation, and repaired `OrProofTree` inclusion theorems. |
| `Papers.arxiv_2405_07941.UniversalProofLowerBound` | Binomial lower bounds, exact and false-positive universal single-hash proof lower bounds, direct `merkleLeafLevel`/`merkleRoot` bound, `2 ^ 30`-leaf benchmark bound, and non-vacuity witness. |
| `Papers.arxiv_2405_07941.ComplexAcceptance` | Section 4.2 monotone acceptance formulas, `AccessStructure` bridge, recursive zero-knowledge `SigmaProtocol` composition (`formulaProtocol`) preserving Completeness, Special Soundness, and Special HVZK, and Schnorr witness over `ZMod 7`. |
| `Papers.arxiv_2405_07941.ComparisonTable` | Section 4.1 Table 1 synthesis and `table1_or_aggregation_trilemma`. |
| `Papers.arxiv_2405_07941` | Root umbrella re-exporting all five modules. |

## Upstream Declarations Reused

- `CslibFrontier.Crypto.Computational.MerkleTree` & `Binding`: `merkleLeafLevel`, `merkleRoot`, `merklePath`, `merkleRootOfPath`, `merkleVerify`, `merkleVerify_merklePath`, `merkleVerify_merklePath_of_clog_eq`, `isCollision_of_merkleVerify`, `isCollision_of_merkleVerify_merklePath`, `merklePositionBinding_of_hashFamily`.
- `CslibFrontier.Computability.Circuit.Boolean.ReadOnce`: `PosFormula`, `PosFormula.eval`, `PosFormula.leafSize`, `PosFormula.numAnd`, `PosFormula.numOr`, `PosFormula.monotone_eval`.
- `CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic`: `AccessStructure`.
- `CslibFrontier.Crypto.Protocols.SigmaProtocol.{Basic,Composition,Linear}`: `SigmaProtocol`, `andProof`, `orProof`, `andProof_complete`, `andProof_specialSoundness`, `andProof_specialHVZK`, `orProof_complete`, `orProofWith_specialSoundness`, `orProof_specialHVZK`, `schnorr`, `schnorr_complete`, `schnorr_specialSoundness`, `schnorr_specialHVZK`.
