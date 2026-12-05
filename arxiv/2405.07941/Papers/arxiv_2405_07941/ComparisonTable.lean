module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Kuznetsov, Alex Rusnak, Anton
   Yezhov, Dzianis Kanonik, Kateryna Kuznetsova, Oleksandr Domin, "Efficient and Universal
   Merkle Tree Inclusion Proofs via OR Aggregation", arXiv:2405.07941,
   https://arxiv.org/abs/2405.07941, DOI: https://doi.org/10.3390/cryptography8030028. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07941.ComplexAcceptance
public import Papers.arxiv_2405_07941.MerkleAggregation
public import Papers.arxiv_2405_07941.UniversalProofLowerBound

/-!
# Comparative Analysis and Trade-Off Trilemma (`arXiv:2405.07941`, Section 4.1, Table 1)

This module synthesizes the comparative analysis in Section 4.1 and Table 1
(`paper.md:199-222`) of Kuznetsov et al., *"Efficient and Universal Merkle Tree Inclusion Proofs
via OR Aggregation"* (`arXiv:2405.07941`), contrasting:

1. **Traditional AND Aggregation** (Table 1, Row 1): universal over the tree, but requires all
   `2 ^ d` leaf hashes as verification data (`2 ^ d * w` bits).
2. **Maru Embedded-Path AND Aggregation** (Table 1, Row 2): single leaf hash + root verification
   data (with `d` sibling hashes embedded in the proof), but leaf-specific (cannot verify two
   distinct blocks at the same position without a hash collision).
3. **OR Aggregation** (Table 1, Row 3):
   * The paper's claimed simultaneous combination of **compact proof size independent of `n`** +
     **single-hash verification data** + **universality** is formally refuted by
     `UniversalProofLowerBound`.
   * Dropping compactness yields the repaired explicit binary-tree OR aggregation
     (`OrProofTree.build`), which achieves universality and single-hash verification with
     `2 ^ d` constituent leaf proofs and `2 ^ d - 1` OR gates (and whose Sigma-protocol
     realization `formulaProtocol P sim (orTree d)` likewise has `2 ^ d` commitment slots and
     `2 ^ d - 1` split challenge shares).

## Main results

* `table1_and_aggregation_strict_overhead`: full-tree AND verification data strictly exceeds
  single-hash verification data for every non-trivial depth `d ≥ 1` and digest width `w ≥ 1`.
* `table1_maru_properties`: joint completeness, path-length bound `d`, and leaf-specificity
  modulo collisions for Maru embedded-path verification.
* `table1_or_aggregation_trilemma`: formal synthesis proving that no scheme can achieve
  simultaneous compactness (`L + w < 2 ^ d`), single-hash verification, and universality (even
  with 50% false-positive tolerance), while explicit binary-tree OR aggregation achieves
  universality + single-hash verification at `2 ^ d` leaf proof size.
* `table1_trilemma_nonvacuity`: unconditional concrete non-degenerate witness on a depth-2
  Merkle tree.
-/

public section

namespace Papers.arxiv_2405_07941

open Cslib.Crypto

/-- **Table 1, Row 1 (AND Aggregation verification-data separation, `paper.md:215`)**:
for every tree of depth `d ≥ 1` and digest bit-width `w ≥ 1`, full-tree AND verification
data `andVerificationDataBits d w = 2 ^ d * w` is strictly greater than single-hash
verification data `w`, and strictly greater than the `d * w` bits of a classical Merkle
authentication path whenever `d < 2 ^ d` (which holds for all `d : ℕ`). -/
theorem table1_and_aggregation_strict_overhead {d w : ℕ} (hd : 1 ≤ d) (hw : 1 ≤ w) :
    w < andVerificationDataBits d w ∧ d * w < andVerificationDataBits d w :=
  lt_andVerificationDataBits hd hw

/-- **Table 1, Row 2 (Maru Embedded-Path properties, `paper.md:216`)**:
for any `2 ^ d`-leaf Merkle tree with fixed digest length `ℓ`, Maru embedded-path verification
(1) accepts every honest leaf `i < 2 ^ d` using a path of exact length `d`, and
(2) is leaf-specific modulo collision resistance: accepting two distinct blocks at position `i`
with the same path yields an explicit hash collision of `H k`. -/
theorem table1_maru_properties {H : List Bool → List Bool → List Bool} {k : List Bool}
    {ℓ d : ℕ} (hlen : ∀ x, (H k x).length = ℓ) {leaves : List (List Bool)}
    (hleaves : leaves.length = 2 ^ d) :
    (∀ i : ℕ, i < 2 ^ d →
      (merklePath H k leaves i).length = d ∧
      merkleVerifyLeafHash H k d (merkleRoot H k leaves) i (H k (leaves.getD i []))
        (merklePath H k leaves i) = true) ∧
    (∀ i : ℕ, ∀ root b₁ b₂ : List Bool, ∀ path : List (List Bool),
      merkleVerifyLeafHash H k d root i (H k b₁) path = true →
      merkleVerifyLeafHash H k d root i (H k b₂) path = true →
      b₁ ≠ b₂ → ∀ n : ℕ,
      isCollision H (fun _ _ => true) n k
        (extractMerkleCollision H k b₁ b₂ i path path).1
        (extractMerkleCollision H k b₁ b₂ i path path).2 = true) := by
  refine ⟨fun i hi => ?_, fun i root b₁ b₂ path h₁ h₂ hne n =>
    maru_embedded_path_leaf_specific h₁ h₂ hne n⟩
  refine ⟨?_, maru_embedded_path_completeness hlen hleaves hi⟩
  rw [length_merklePath, hleaves, Nat.clog_pow 2 d (by decide)]

/-- **Table 1, Row 3 (Merkle Aggregation Trilemma, `paper.md:217`)**:
simultaneously formalizes both sides of the information-theoretic trade-off for `2 ^ d`-leaf
Merkle trees:
1. **Impossibility of Table 1 Row 3 as claimed**: for any finite proof space `Proof` with
   `Fintype.card Proof ≤ 2 ^ L`, root space `Root` with `Fintype.card Root ≤ 2 ^ w`, digest space
   `Digest`, and false-positive ceiling `m` (`2 ^ d ≤ m`, `2 * m ≤ Fintype.card Digest`), once
   `L + w < 2 ^ d` no verifier `V : Proof → Root → Digest → Bool` can admit universal single-hash
   inclusion proofs (even with up to 50% false positives).
2. **Achievability without compactness**: repaired recursive binary-tree OR aggregation
   (`OrProofTree.build d`) achieves exact universal single-hash inclusion verification for every
   `2 ^ d`-leaf Merkle tree, with `2 ^ d` leaf proofs and `2 ^ d - 1` OR gates (matching the
   `2 ^ d` commitment slots and `2 ^ d - 1` challenge shares of `formulaProtocol` on `orTree d`).
-/
theorem table1_or_aggregation_trilemma {Proof Root Digest : Type*} [Fintype Proof]
    [Fintype Root] [Fintype Digest] {L w d m : ℕ}
    (hP : Fintype.card Proof ≤ 2 ^ L) (hR : Fintype.card Root ≤ 2 ^ w)
    (hdm : 2 ^ d ≤ m) (hD : 2 * m ≤ Fintype.card Digest) (hbig : L + w < 2 ^ d) :
    (¬ ∃ V : Proof → Root → Digest → Bool,
        ∀ S : Finset Digest, S.card = 2 ^ d →
          ∃ (π : Proof) (r : Root), (∀ h ∈ S, V π r h = true) ∧
            (Finset.univ.filter fun h : Digest => V π r h = true).card ≤ m) ∧
    (∀ {LeafProof : Type*} {H : List Bool → List Bool → List Bool} {k : List Bool}
        {leaves : List (List Bool)}, leaves.length = 2 ^ d →
        ∀ {Vleaf : LeafProof → List Bool → Bool} {proofs : Fin (2 ^ d) → LeafProof},
        (∀ i : Fin (2 ^ d), ∀ h, Vleaf (proofs i) h = true ↔ h = H k (leaves.getD i.1 [])) →
        (∀ h, (OrProofTree.build d proofs).verify Vleaf h = true ↔
          h ∈ merkleLeafLevel H k leaves) ∧
        (OrProofTree.build d proofs).leafCount = 2 ^ d ∧
        (OrProofTree.build d proofs).orGateCount = 2 ^ d - 1) ∧
    (formulaCommitmentSlots (orTree d) = 2 ^ d ∧
      formulaChallengeShareCount (orTree d) = 2 ^ d - 1) := by
  refine ⟨no_constant_size_approx_universal_merkle_proof hP hR hdm hD hbig, ?_, ?_⟩
  · intro LeafProof H k leaves hleaves Vleaf proofs hleaf
    exact ⟨OrProofTree.merkle_leafHash_iff hleaves hleaf,
      OrProofTree.leafCount_eq _, OrProofTree.orGateCount_eq _⟩
  · exact ⟨by rw [(formulaProtocol_transcript_counts (orTree d)).1, (orTree_size_counts d).1],
      by rw [(formulaProtocol_transcript_counts (orTree d)).2, (orTree_size_counts d).2.2]⟩

/-- Unconditional concrete non-degenerate witness inhabiting all hypotheses of
`table1_or_aggregation_trilemma` and `table1_and_aggregation_strict_overhead` (`d = 2`,
`n = 4` leaves, `w = 2`-bit roots, `L = 1`-bit proofs, `4`-bit digests). -/
theorem table1_trilemma_nonvacuity :
    (2 < andVerificationDataBits 2 2 ∧ 2 * 2 < andVerificationDataBits 2 2) ∧
    (¬ ∃ V : Fin 2 → Fin 4 → Fin 16 → Bool,
        ∀ S : Finset (Fin 16), S.card = 2 ^ 2 →
          ∃ (π : Fin 2) (r : Fin 4), (∀ h ∈ S, V π r h = true) ∧
            (Finset.univ.filter fun h : Fin 16 => V π r h = true).card ≤ 8) ∧
    (formulaCommitmentSlots (orTree 2) = 4 ∧ formulaChallengeShareCount (orTree 2) = 3) := by
  have htri := table1_or_aggregation_trilemma.{0, 0, 0, 0}
    (Proof := Fin 2) (Root := Fin 4) (Digest := Fin 16) (L := 1) (w := 2) (d := 2) (m := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨table1_and_aggregation_strict_overhead (d := 2) (w := 2) (by decide) (by decide),
    htri.1, htri.2.2⟩

end Papers.arxiv_2405_07941

end
