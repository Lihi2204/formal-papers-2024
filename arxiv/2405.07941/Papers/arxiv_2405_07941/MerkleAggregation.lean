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

public import Papers.arxiv_2405_07941.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log

/-!
# Merkle Tree AND/OR Proof Aggregation (`arXiv:2405.07941`, Sections 3.1–3.3)

This module formalizes the Merkle tree proof-aggregation constructions and claims in Sections
3.1–3.3 of Kuznetsov et al., *"Efficient and Universal Merkle Tree Inclusion Proofs via OR
Aggregation"* (`arXiv:2405.07941`), built directly on `CslibFrontier`'s Merkle tree library
(`CslibFrontier.Crypto.Computational.MerkleTree.Binding`):

## Main results

* **AND aggregation (§3.1, `paper.md:72-92`)**:
  `andAggregateVerify_merkleTree_iff`, `andVerificationDataBits_eq`,
  `andVerificationDataBytes_paper_example` (`2 ^ 30` leaves × `32`-byte hashes = `32 * 2 ^ 30`
  bytes = `32 GiB`).
* **Maru embedded-path verification (§3.1, `paper.md:100-125`)**:
  `maru_embedded_path_completeness`, `maru_embedded_path_soundness_or_collision`,
  `maru_embedded_path_leaf_specific`, and `maru_block_iff_collision_counterexample` (showing
  that the literal data-block equivalence `paper.md:104` requires collision-freeness of `H`).
* **Refutation of the literal §3.2 OR-aggregation formula (`paper.md:135,146` vs `161,180`)**:
  `literalOrAggregateVerify_soundness_refuted` and `literalOrAggregateVerify_refutation_witness`,
  proving that evaluating `⋁_j V(π_j, h_j)` independently of the queried hash accepts every
  non-member hash whenever at least one constituent proof is valid.
* **Repaired recursive binary-tree OR aggregation (§3.2–3.3, `paper.md:151-162,176-181`)**:
  `OrProofTree.verify_build_eq_orAggregateVerify`, `OrProofTree.merkle_leafHash_iff`,
  `OrProofTree.merkle_block_completeness`, `OrProofTree.merkle_block_soundness_or_collision`,
  `OrProofTree.merkle_block_iff_of_injective`, `OrProofTree.leafCount_eq`,
  `OrProofTree.orGateCount_eq`, and unconditional non-degenerate witness
  `OrProofTree.merkle_universal_nonvacuity`.
-/

public section

namespace Papers.arxiv_2405_07941

open Cslib.Crypto

/-! ### Section 3.1: Traditional AND aggregation & verification data overhead -/

/-- Full-tree AND aggregation over a `2 ^ d`-leaf Merkle tree verifies iff every leaf proof
verifies its corresponding leaf hash `H k (leaves.getD i [])` (Section 3.1, `paper.md:87-90`). -/
theorem andAggregateVerify_merkleTree_iff {Proof : Type*}
    {H : List Bool → List Bool → List Bool} {k : List Bool} {d : ℕ}
    {V : Proof → List Bool → Bool} {leaves : List (List Bool)}
    {proofs : Fin (2 ^ d) → Proof} :
    andAggregateVerify V proofs (fun i => H k (leaves.getD i.1 [])) = true ↔
      ∀ i : Fin (2 ^ d), V (proofs i) (H k (leaves.getD i.1 [])) = true :=
  andAggregateVerify_eq_true_iff

/-- Total verification data in bits required by full-tree AND aggregation when each of the
`2 ^ d` leaves has a `hashBits`-bit hash (Section 3.1, `paper.md:92`). -/
@[expose] def andVerificationDataBits (d hashBits : ℕ) : ℕ :=
  2 ^ d * hashBits

/-- Verification-data lower bounds for full-tree AND aggregation: for `d ≥ 1` and `hashBits ≥ 1`,
the full-tree AND verification data strictly exceeds both a single hash (`hashBits`) and a
classical `d`-sibling Merkle authentication path (`d * hashBits`). -/
theorem lt_andVerificationDataBits {d hashBits : ℕ} (hd : 1 ≤ d) (hw : 1 ≤ hashBits) :
    hashBits < andVerificationDataBits d hashBits ∧
      d * hashBits < andVerificationDataBits d hashBits := by
  have h2d : 2 ≤ 2 ^ d := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hd)
  have hlt : d < 2 ^ d := Nat.lt_two_pow_self
  unfold andVerificationDataBits
  exact ⟨by nlinarith, Nat.mul_lt_mul_of_pos_right hlt hw⟩

/-- Total verification data in bytes for a `2 ^ d`-leaf tree with `hashBytes`-byte hashes. -/
@[expose] def andVerificationDataBytes (d hashBytes : ℕ) : ℕ :=
  2 ^ d * hashBytes

/-- Numerical benchmark from Section 3.1 (`paper.md:92`): a Merkle tree with `2 ^ 30` leaves and
256-bit (32-byte) hashes requires `32 * 2 ^ 30` bytes (`32 GiB`, `2 ^ 38` bits) of leaf hashes
to validate an AND-aggregated proof. -/
theorem andVerificationDataBytes_paper_example :
    andVerificationDataBits 30 256 = 2 ^ 38 ∧
      andVerificationDataBytes 30 32 = 32 * 2 ^ 30 ∧
      andVerificationDataBytes 30 32 = 34359738368 := by
  unfold andVerificationDataBits andVerificationDataBytes
  decide

/-- Unconditional non-degenerate witness for full-tree AND aggregation on a depth-2 Merkle tree
with 4 distinct 4-bit leaves. -/
theorem andAggregateVerify_merkle_nonvacuity :
    ∃ (H : List Bool → List Bool → List Bool) (k : List Bool) (leaves : List (List Bool))
      (V : List Bool → List Bool → Bool) (proofs : Fin (2 ^ 2) → List Bool),
      leaves.length = 2 ^ 2 ∧
      leaves.Nodup ∧
      andAggregateVerify V proofs (fun i => H k (leaves.getD i.1 [])) = true := by
  let H : List Bool → List Bool → List Bool := fun _ x => x
  let leaves : List (List Bool) :=
    [[false, false], [false, true], [true, false], [true, true]]
  let V : List Bool → List Bool → Bool := fun p h => p == h
  let proofs : Fin (2 ^ 2) → List Bool := fun i => leaves.getD i.1 []
  refine ⟨H, [], leaves, V, proofs, by decide, by decide, ?_⟩
  rw [andAggregateVerify_merkleTree_iff]
  intro i
  simp [H, V, proofs]

/-! ### Section 3.1: Maru embedded-path AND aggregation -/

/-- **Completeness of Maru embedded-path verification** (`paper.md:102-105`): for any `2 ^ d`-leaf
Merkle tree with fixed digest length `ℓ`, the embedded authentication path for leaf `i < 2 ^ d`
verifies `(H k (leaves.getD i []), merkleRoot H k leaves)`. -/
theorem maru_embedded_path_completeness {H : List Bool → List Bool → List Bool} {k : List Bool}
    {ℓ d : ℕ} (hlen : ∀ x, (H k x).length = ℓ) {leaves : List (List Bool)}
    (hleaves : leaves.length = 2 ^ d) {i : ℕ} (hi : i < 2 ^ d) :
    merkleVerifyLeafHash H k d (merkleRoot H k leaves) i (H k (leaves.getD i []))
      (merklePath H k leaves i) = true := by
  rw [merkleVerifyLeafHash_hash_eq_merkleVerify]
  exact merkleVerify_merklePath_of_clog_eq hlen (by rw [hleaves, Nat.clog_pow 2 d (by decide)]) hi

/-- **Soundness modulo collision resistance for Maru embedded-path verification**
(`paper.md:102-105`): if a path verifies `H k b` at position `i` against `merkleRoot H k leaves`
at depth `d` (with `leaves.length = 2 ^ d`), then either `b = leaves.getD i []` (so `b ∈ leaves`)
or `extractMerkleCollision` yields an explicit collision of `H k`. -/
theorem maru_embedded_path_soundness_or_collision {H : List Bool → List Bool → List Bool}
    {k : List Bool} {d i : ℕ} {leaves : List (List Bool)} (hleaves : leaves.length = 2 ^ d)
    {b : List Bool} {path : List (List Bool)}
    (hver : merkleVerifyLeafHash H k d (merkleRoot H k leaves) i (H k b) path = true) (n : ℕ) :
    (b = leaves.getD i [] ∧ b ∈ leaves) ∨
      isCollision H (fun _ _ => true) n k
        (extractMerkleCollision H k b (leaves.getD i []) i path (merklePath H k leaves i)).1
        (extractMerkleCollision H k b (leaves.getD i []) i path (merklePath H k leaves i)).2 =
          true := by
  rw [merkleVerifyLeafHash_hash_eq_merkleVerify] at hver
  by_cases hEq : b = leaves.getD i []
  · left
    refine ⟨hEq, ?_⟩
    obtain ⟨-, hi, -, -⟩ := merkleVerify_eq_true_iff.mp hver
    have hlt : i < leaves.length := hleaves ▸ hi
    rw [hEq, List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt
  · right
    exact isCollision_of_merkleVerify_merklePath
      (by rw [hleaves, Nat.clog_pow 2 d (by decide)]) hver hEq n

/-- **Leaf-specificity of Maru embedded-path proofs** (`paper.md:100,125`): a single embedded
authentication path cannot verify two distinct data blocks `b₁ ≠ b₂` at the same position `i`
against `root` without producing a collision of `H k`. -/
theorem maru_embedded_path_leaf_specific {H : List Bool → List Bool → List Bool} {k : List Bool}
    {d i : ℕ} {root b₁ b₂ : List Bool} {path : List (List Bool)}
    (h₁ : merkleVerifyLeafHash H k d root i (H k b₁) path = true)
    (h₂ : merkleVerifyLeafHash H k d root i (H k b₂) path = true)
    (hne : b₁ ≠ b₂) (n : ℕ) :
    isCollision H (fun _ _ => true) n k
      (extractMerkleCollision H k b₁ b₂ i path path).1
      (extractMerkleCollision H k b₁ b₂ i path path).2 = true := by
  rw [merkleVerifyLeafHash_hash_eq_merkleVerify] at h₁ h₂
  exact isCollision_of_merkleVerify h₁ h₂ hne n

/-- **Collision counterexample to literal data-block equivalence** (`paper.md:104`): for a
non-injective fixed-length hash function `H`, an out-of-tree data block `b* ∉ leaves` sharing a
leaf hash with `leaves[0]` is accepted by `merkleVerifyLeafHash`, showing that the literal
equivalence `V(π_AND(b), (H(b), h_root)) = 1 ↔ b ∈ M` holds only modulo hash collisions. -/
theorem maru_block_iff_collision_counterexample :
    ∃ (H : List Bool → List Bool → List Bool) (k : List Bool) (leaves : List (List Bool))
      (bStar : List Bool),
      (∀ x, (H k x).length = 2) ∧
      leaves.length = 2 ^ 2 ∧
      bStar ∉ leaves ∧
      merkleVerifyLeafHash H k 2 (merkleRoot H k leaves) 0 (H k bStar)
        (merklePath H k leaves 0) = true := by
  let H : List Bool → List Bool → List Bool := fun _ x =>
    [x.headD false, (x.tail).headD false]
  let leaves : List (List Bool) :=
    [[false, false], [false, true], [true, false], [true, true]]
  let bStar : List Bool := [false, false, true]
  refine ⟨H, [], leaves, bStar, fun _ => rfl, by decide, by decide, ?_⟩
  have hhash : H [] bStar = H [] (leaves.getD 0 []) := rfl
  rw [hhash]
  exact maru_embedded_path_completeness (H := H) (k := []) (ℓ := 2) (d := 2)
    (fun _ => rfl) (by decide) (by decide)

/-! ### Section 3.2: Refutation of the literal OR-aggregation formula -/

/-- **Refutation of the literal Section 3.2 OR-aggregation equation** (`paper.md:135,146` vs
`paper.md:161,180`): under the literal definition
`V(π_OR, h) ≡ ⋁_{j=1}^m V(π_j, h_j)` (`literalOrAggregateVerify`), if at least one constituent
proof `proofs j` is valid for its own leaf hash `boundHashes j`, then the aggregated verifier
accepts *every* query hash `hStar` — including non-members `hStar ∉ range boundHashes`,
contradicting the soundness direction of `paper.md:161,180`. -/
theorem literalOrAggregateVerify_soundness_refuted {Proof Digest : Type*} {m : ℕ}
    {V : Proof → Digest → Bool} {proofs : Fin m → Proof} {boundHashes : Fin m → Digest}
    (hvalid : ∃ j : Fin m, V (proofs j) (boundHashes j) = true)
    (hStar : Digest) (hnotmem : ∀ j : Fin m, boundHashes j ≠ hStar) :
    literalOrAggregateVerify V proofs boundHashes hStar = true ∧
      ¬ (∀ h : Digest,
        literalOrAggregateVerify V proofs boundHashes h = true ↔
          ∃ j : Fin m, boundHashes j = h) := by
  have hacc : literalOrAggregateVerify V proofs boundHashes hStar = true :=
    literalOrAggregateVerify_eq_true_iff.mpr hvalid
  refine ⟨hacc, ?_⟩
  intro hiff
  obtain ⟨j, hj⟩ := (hiff hStar).mp hacc
  exact hnotmem j hj

/-- **Non-vacuity and concrete Merkle witness for the literal Section 3.2 refutation**: on a
depth-2 Merkle tree (`4` distinct leaves, `4`-bit digests via `merkleLeafLevel`), all standing
hypotheses hold and `literalOrAggregateVerify` falsely accepts an out-of-tree hash `hStar`. -/
theorem literalOrAggregateVerify_refutation_witness :
    ∃ (H : List Bool → List Bool → List Bool) (k : List Bool) (leaves : List (List Bool))
      (V : List Bool → List Bool → Bool) (proofs : Fin (2 ^ 2) → List Bool)
      (hStar : List Bool),
      (∀ x, (H k x).length = 3) ∧
      leaves.length = 2 ^ 2 ∧
      leaves.Nodup ∧
      (∀ i : Fin (2 ^ 2), ∀ h, V (proofs i) h = true ↔ h = H k (leaves.getD i.1 [])) ∧
      hStar ∉ merkleLeafLevel H k leaves ∧
      literalOrAggregateVerify V proofs (fun i => H k (leaves.getD i.1 [])) hStar = true := by
  let H : List Bool → List Bool → List Bool := fun _ x =>
    [x.headD false, x.tail.headD false, x.tail.tail.headD false]
  let leaves : List (List Bool) :=
    [[false, false, false], [false, false, true], [false, true, false], [false, true, true]]
  let V : List Bool → List Bool → Bool := fun p h => p == h
  let proofs : Fin (2 ^ 2) → List Bool := fun i => H [] (leaves.getD i.1 [])
  let hStar : List Bool := [true, true, true]
  have hsound : ∀ i : Fin (2 ^ 2), ∀ h, V (proofs i) h = true ↔ h = H [] (leaves.getD i.1 []) := by
    intro i h
    simp only [V, proofs, beq_iff_eq]
    exact eq_comm
  have hnotmem : hStar ∉ merkleLeafLevel H [] leaves := by
    rw [mem_merkleLeafLevel_iff_of_pow (d := 2) (by decide)]
    rintro ⟨⟨i, hi⟩, heq⟩
    interval_cases i <;> simp [H, leaves, hStar] at heq
  have href := literalOrAggregateVerify_soundness_refuted
    (V := V) (proofs := proofs) (boundHashes := fun i => H [] (leaves.getD i.1 []))
    ⟨⟨0, by decide⟩, (hsound ⟨0, by decide⟩ _).mpr rfl⟩ hStar (by
      intro j hj
      exact hnotmem ((mem_merkleLeafLevel_iff_of_pow (d := 2) (by decide)).mpr ⟨j, hj⟩))
  exact ⟨H, [], leaves, V, proofs, hStar, fun _ => rfl, by decide, by decide, hsound, hnotmem,
    href.1⟩

/-! ### Sections 3.2–3.3: Repaired recursive binary-tree OR aggregation -/

namespace OrProofTree

/-- Structural leaf count of any depth-`d` binary OR-aggregation tree is `2 ^ d`. -/
theorem leafCount_eq {Proof : Type*} : ∀ {d : ℕ} (t : OrProofTree Proof d),
    t.leafCount = 2 ^ d
  | 0, .leaf _ => rfl
  | d + 1, .node l r => by
    simp only [leafCount_node, leafCount_eq l, leafCount_eq r, pow_succ, mul_two]

/-- Structural OR-gate count of any depth-`d` binary OR-aggregation tree is `2 ^ d - 1`. -/
theorem orGateCount_eq {Proof : Type*} : ∀ {d : ℕ} (t : OrProofTree Proof d),
    t.orGateCount = 2 ^ d - 1
  | 0, .leaf _ => rfl
  | d + 1, .node l r => by
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    simp only [orGateCount_node, orGateCount_eq l, orGateCount_eq r, pow_succ, mul_two]
    omega

/-- Verifying a single query `h` against the recursively built depth-`d` binary OR tree accepts
iff at least one of the `2 ^ d` constituent leaf proofs accepts `h` (repaired Sections 3.2–3.3,
`paper.md:153-162`). -/
theorem verify_build_eq_true_iff {Proof Digest : Type*} {V : Proof → Digest → Bool} :
    ∀ {d : ℕ} {proofs : Fin (2 ^ d) → Proof} {h : Digest},
      (build d proofs).verify V h = true ↔ ∃ i : Fin (2 ^ d), V (proofs i) h = true
  | 0, proofs, h => by
    simp only [build_zero, verify_leaf]
    constructor
    · intro hp
      exact ⟨⟨0, by decide⟩, hp⟩
    · rintro ⟨⟨i, hi⟩, hp⟩
      have hi0 : i = 0 := by omega
      subst hi0
      exact hp
  | d + 1, proofs, h => by
    simp only [build_succ, verify_node, Bool.or_eq_true, verify_build_eq_true_iff]
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨⟨i.1, lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by decide) (Nat.le_succ d))⟩, hi⟩
      · exact ⟨⟨2 ^ d + i.1, by rw [pow_succ, mul_two]; omega⟩, hi⟩
    · rintro ⟨⟨i, hi⟩, hp⟩
      by_cases hlt : i < 2 ^ d
      · left
        exact ⟨⟨i, hlt⟩, hp⟩
      · right
        have hsub : i - 2 ^ d < 2 ^ d := by rw [pow_succ, mul_two] at hi; omega
        refine ⟨⟨i - 2 ^ d, hsub⟩, ?_⟩
        have heq : (⟨2 ^ d + (i - 2 ^ d), by rw [pow_succ, mul_two]; omega⟩ :
            Fin (2 ^ (d + 1))) = ⟨i, hi⟩ := by
          ext
          dsimp
          omega
        rwa [heq]

/-- Recursive binary-tree OR verification agrees identically with flat query-evaluated OR
aggregation `orAggregateVerify`. -/
theorem verify_build_eq_orAggregateVerify {Proof Digest : Type*} (V : Proof → Digest → Bool)
    (d : ℕ) (proofs : Fin (2 ^ d) → Proof) (h : Digest) :
    (build d proofs).verify V h = orAggregateVerify V proofs h := by
  apply Bool.eq_iff_iff.mpr
  rw [verify_build_eq_true_iff, orAggregateVerify_eq_true_iff]

/-- **Universal leaf-hash inclusion equivalence for repaired binary-tree OR aggregation**
(Sections 3.2–3.3, `paper.md:161,180`): when each leaf proof `proofs i` is complete and sound for
its leaf hash `H k (leaves.getD i [])`, the root OR-aggregated tree `build d proofs` verifies a
single query hash `h` iff `h ∈ merkleLeafLevel H k leaves`. -/
theorem merkle_leafHash_iff {Proof : Type*} {H : List Bool → List Bool → List Bool}
    {k : List Bool} {d : ℕ} {leaves : List (List Bool)} (hleaves : leaves.length = 2 ^ d)
    {V : Proof → List Bool → Bool} {proofs : Fin (2 ^ d) → Proof}
    (hleaf : ∀ i : Fin (2 ^ d), ∀ h : List Bool,
      V (proofs i) h = true ↔ h = H k (leaves.getD i.1 []))
    (h : List Bool) :
    (build d proofs).verify V h = true ↔ h ∈ merkleLeafLevel H k leaves := by
  rw [verify_build_eq_true_iff, mem_merkleLeafLevel_iff_of_pow hleaves]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, ((hleaf i h).mp hi).symm⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (hleaf i h).mpr hi.symm⟩

/-- **Unconditional data-block completeness for repaired binary-tree OR aggregation**: every block
`b ∈ leaves` is accepted via its leaf hash `H k b` by the single root proof `build d proofs`. -/
theorem merkle_block_completeness {Proof : Type*} {H : List Bool → List Bool → List Bool}
    {k : List Bool} {d : ℕ} {leaves : List (List Bool)} (hleaves : leaves.length = 2 ^ d)
    {V : Proof → List Bool → Bool} {proofs : Fin (2 ^ d) → Proof}
    (hleaf : ∀ i : Fin (2 ^ d), ∀ h : List Bool,
      V (proofs i) h = true ↔ h = H k (leaves.getD i.1 []))
    {b : List Bool} (hb : b ∈ leaves) :
    (build d proofs).verify V (H k b) = true := by
  rw [merkle_leafHash_iff hleaves hleaf, mem_merkleLeafLevel_iff_of_pow hleaves]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  refine ⟨⟨i, by omega⟩, ?_⟩
  rw [List.getD_eq_getElem _ _ hi]

/-- **Data-block soundness modulo hash collisions for repaired binary-tree OR aggregation**:
if `build d proofs` accepts `H k b`, then either `b ∈ leaves` or `b` collides with some leaf
block under `H k`. -/
theorem merkle_block_soundness_or_collision {Proof : Type*}
    {H : List Bool → List Bool → List Bool} {k : List Bool} {d : ℕ}
    {leaves : List (List Bool)} (hleaves : leaves.length = 2 ^ d)
    {V : Proof → List Bool → Bool} {proofs : Fin (2 ^ d) → Proof}
    (hleaf : ∀ i : Fin (2 ^ d), ∀ h : List Bool,
      V (proofs i) h = true ↔ h = H k (leaves.getD i.1 []))
    (b : List Bool) (hacc : (build d proofs).verify V (H k b) = true) :
    b ∈ leaves ∨
      ∃ j : Fin (2 ^ d), b ≠ leaves.getD j.1 [] ∧ H k b = H k (leaves.getD j.1 []) := by
  rw [merkle_leafHash_iff hleaves hleaf, mem_merkleLeafLevel_iff_of_pow hleaves] at hacc
  obtain ⟨j, hj⟩ := hacc
  by_cases hEq : b = leaves.getD j.1 []
  · left
    have hlt : j.1 < leaves.length := by omega
    rw [hEq, List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt
  · right
    exact ⟨j, hEq, hj.symm⟩

/-- **Exact data-block inclusion equivalence when `H k` is injective**: under an injective hash
`H k`, the repaired binary-tree OR proof satisfies the exact equivalence
`V(π_ORroot, H(b)) = 1 ↔ b ∈ M` (`paper.md:161,180`). -/
theorem merkle_block_iff_of_injective {Proof : Type*} {H : List Bool → List Bool → List Bool}
    {k : List Bool} {d : ℕ} {leaves : List (List Bool)} (hleaves : leaves.length = 2 ^ d)
    (hinj : Function.Injective (H k)) {V : Proof → List Bool → Bool}
    {proofs : Fin (2 ^ d) → Proof}
    (hleaf : ∀ i : Fin (2 ^ d), ∀ h : List Bool,
      V (proofs i) h = true ↔ h = H k (leaves.getD i.1 []))
    (b : List Bool) :
    (build d proofs).verify V (H k b) = true ↔ b ∈ leaves := by
  constructor
  · intro hacc
    rcases merkle_block_soundness_or_collision hleaves hleaf b hacc with hmem | ⟨_, hne, heq⟩
    · exact hmem
    · exact absurd (hinj heq) hne
  · exact merkle_block_completeness hleaves hleaf

/-- Unconditional non-degenerate intended-domain witness for `OrProofTree.merkle_leafHash_iff`
on a depth-2 Merkle tree with 4 distinct leaves, verifying every member hash and rejecting a
non-member hash. -/
theorem merkle_universal_nonvacuity :
    ∃ (H : List Bool → List Bool → List Bool) (k : List Bool) (leaves : List (List Bool))
      (V : List Bool → List Bool → Bool) (proofs : Fin (2 ^ 2) → List Bool)
      (hStar : List Bool),
      leaves.length = 2 ^ 2 ∧
      leaves.Nodup ∧
      (∀ h, (build 2 proofs).verify V h = true ↔ h ∈ merkleLeafLevel H k leaves) ∧
      (build 2 proofs).verify V (H k (leaves.getD 0 [])) = true ∧
      (build 2 proofs).verify V hStar = false ∧
      (build 2 proofs).leafCount = 4 ∧
      (build 2 proofs).orGateCount = 3 := by
  let H : List Bool → List Bool → List Bool := fun _ x => x
  let leaves : List (List Bool) :=
    [[false, false, false], [false, false, true], [false, true, false], [false, true, true]]
  let V : List Bool → List Bool → Bool := fun p h => p == h
  let proofs : Fin (2 ^ 2) → List Bool := fun i => H [] (leaves.getD i.1 [])
  let hStar : List Bool := [true, true, true]
  have hleaf : ∀ i : Fin (2 ^ 2), ∀ h, V (proofs i) h = true ↔ h = H [] (leaves.getD i.1 []) := by
    intro i h
    simp only [V, proofs, beq_iff_eq]
    exact eq_comm
  have hiff := merkle_leafHash_iff (H := H) (k := []) (d := 2) (by decide) hleaf
  have hacc0 : (build 2 proofs).verify V (H [] (leaves.getD 0 [])) = true :=
    (hiff _).mpr ((mem_merkleLeafLevel_iff_of_pow (d := 2) (by decide)).mpr ⟨⟨0, by decide⟩, rfl⟩)
  have hrej : (build 2 proofs).verify V hStar = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    have hmem := (hiff hStar).mp htrue
    rw [mem_merkleLeafLevel_iff_of_pow (d := 2) (by decide)] at hmem
    obtain ⟨⟨i, hi⟩, heq⟩ := hmem
    interval_cases i <;> simp [H, leaves, hStar] at heq
  exact ⟨H, [], leaves, V, proofs, hStar, by decide, by decide, hiff, hacc0, hrej,
    leafCount_eq _, orGateCount_eq _⟩

end OrProofTree

end Papers.arxiv_2405_07941

end
