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

public import CslibFrontier.Computability.Circuit.Boolean.ReadOnce
public import CslibFrontier.Crypto.Computational.MerkleTree.Binding
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Log

/-!
# Core Definitions for Merkle Tree Proof Aggregation (`arXiv:2405.07941`)

Core definitions formalizing the Merkle tree setup, AND/OR proof aggregation verifiers,
recursive binary OR-aggregation trees, leaf-hash Merkle verification, and nested monotone
acceptance formulas from Oleksandr Kuznetsov, Alex Rusnak, Anton Yezhov, Dzianis Kanonik,
Kateryna Kuznetsova, and Oleksandr Domin, *"Efficient and Universal Merkle Tree Inclusion
Proofs via OR Aggregation"* (`arXiv:2405.07941`, Sections 2–4).

All Merkle tree primitives are built directly on top of the canonical upstream library
`CslibFrontier.Crypto.Computational.MerkleTree` and
`CslibFrontier.Crypto.Computational.MerkleTree.Binding`, and monotone acceptance formulas reuse
`Cslib.Circuits.Boolean.PosFormula` from `CslibFrontier.Computability.Circuit.Boolean.ReadOnce`.

## Main definitions

* `Papers.arxiv_2405_07941.merkleRootOfLeafHash`,
  `Papers.arxiv_2405_07941.merkleVerifyLeafHash`: recomputing and verifying a Merkle root
  directly from a single leaf hash `h_i = H k b_i` and its `d`-element authentication path
  (Section 3.1).
* `Papers.arxiv_2405_07941.andAggregateVerify`: AND aggregation verifier over `m` constituent
  proofs and `m` leaf hashes (Section 3.1).
* `Papers.arxiv_2405_07941.literalOrAggregateVerify`: the literal Section 3.2 OR-aggregation
  formula `⋁_j V(π_j, h_j)` whose RHS is independent of the queried hash (Section 3.2).
* `Papers.arxiv_2405_07941.orAggregateVerify`, `Papers.arxiv_2405_07941.OrProofTree`:
  query-evaluated OR aggregation and depth-indexed recursive binary OR-aggregation trees over
  `2 ^ d` leaves (Sections 3.2–3.3).
* `Papers.arxiv_2405_07941.andTree`, `Papers.arxiv_2405_07941.orTree`,
  `Papers.arxiv_2405_07941.groupAAndOrGroupB`, `Papers.arxiv_2405_07941.evalFormulaVerify`:
  positive Boolean formulas representing nested AND/OR acceptance functions (Section 4.2).

## Main results

* `merkleRootOfLeafHash_hash_eq_merkleRootOfPath`, `merkleVerifyLeafHash_hash_eq_merkleVerify`:
  exact equivalence between leaf-hash Merkle verification and `Cslib.Crypto.merkleVerify`.
* `merkleLeafLevel_length_of_pow`, `mem_merkleLeafLevel_iff_of_pow`: exact level size and leaf
  hash characterization for `2 ^ d`-leaf Merkle trees.
* `merkle_honest_opening_accepts`, `merkle_position_binding`: direct recalls of honest Merkle
  completeness and collision-resistant position binding from `CslibFrontier`.
-/

public section

namespace Papers.arxiv_2405_07941

open Cslib.Crypto Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Merkle tree primitives and leaf-hash verification (§2.2, §3.1) -/

/-- One step of leaf-hash root recomputation: pair the current node digest with its sibling
(putting the node on the left when the position is even) and apply `H k`. -/
@[expose] def merkleLeafHashStep (H : List Bool → List Bool → List Bool) (k : List Bool)
    (state : List Bool × ℕ) (sibling : List Bool) : List Bool × ℕ :=
  let pair := if state.2 % 2 = 0 then
    encPair encBits encBits (state.1, sibling)
  else
    encPair encBits encBits (sibling, state.1)
  (H k pair, state.2 / 2)

/-- Recompute the Merkle root from a pre-hashed leaf digest `leafHash`, position `i`, and
authentication path `path` (Section 3.1). -/
@[expose] def merkleRootOfLeafHash (H : List Bool → List Bool → List Bool) (k : List Bool)
    (leafHash : List Bool) (i : ℕ) (path : List (List Bool)) : List Bool :=
  (path.foldl (merkleLeafHashStep H k) (leafHash, i)).1

/-- Verify a leaf hash `leafHash` against a depth-`d` Merkle root `root` at position `i` using
sibling path `path`, checking path length `d`, position bound `i < 2 ^ d`, digest-length
consistency, and root equality (Section 3.1). -/
@[expose] def merkleVerifyLeafHash (H : List Bool → List Bool → List Bool) (k : List Bool)
    (d : ℕ) (root : List Bool) (i : ℕ) (leafHash : List Bool) (path : List (List Bool)) : Bool :=
  path.length == d && decide (i < 2 ^ d) && path.all (fun s => s.length == root.length) &&
    merkleRootOfLeafHash H k leafHash i path == root

private theorem foldl_merkleLeafHashStep_eq_merkleInputsStep
    (H : List Bool → List Bool → List Bool) (k leaf : List Bool) (i : ℕ)
    (path : List (List Bool)) :
    path.foldl (merkleLeafHashStep H k) (H k leaf, i) =
      (H k ((path.foldl (merkleInputsStep H k) ([leaf], i)).1.headD []),
        (path.foldl (merkleInputsStep H k) ([leaf], i)).2) := by
  induction path using List.reverseRecOn with
  | nil => simp
  | append_singleton path sib ih =>
    simp only [List.foldl_concat, ih, merkleLeafHashStep, merkleInputsStep, List.headD_cons]

/-- Recomputing the root from the leaf hash `H k leaf` agrees identically with
`Cslib.Crypto.merkleRootOfPath` on `leaf`. -/
theorem merkleRootOfLeafHash_hash_eq_merkleRootOfPath (H : List Bool → List Bool → List Bool)
    (k leaf : List Bool) (i : ℕ) (path : List (List Bool)) :
    merkleRootOfLeafHash H k (H k leaf) i path = merkleRootOfPath H k leaf i path := by
  unfold merkleRootOfLeafHash merkleRootOfPath merkleInputs
  rw [foldl_merkleLeafHashStep_eq_merkleInputsStep]

/-- Verifying the leaf hash `H k leaf` against `root` agrees identically with
`Cslib.Crypto.merkleVerify` on the data block `leaf`. -/
theorem merkleVerifyLeafHash_hash_eq_merkleVerify (H : List Bool → List Bool → List Bool)
    (k : List Bool) (d : ℕ) (root : List Bool) (i : ℕ) (leaf : List Bool)
    (path : List (List Bool)) :
    merkleVerifyLeafHash H k d root i (H k leaf) path =
      merkleVerify H k d root i leaf path := by
  simp only [merkleVerifyLeafHash, merkleVerify, merkleRootOfLeafHash_hash_eq_merkleRootOfPath]

/-- Characterization of `merkleVerifyLeafHash = true` as a conjunction of checks. -/
theorem merkleVerifyLeafHash_eq_true_iff {H : List Bool → List Bool → List Bool} {k : List Bool}
    {d : ℕ} {root : List Bool} {i : ℕ} {leafHash : List Bool} {path : List (List Bool)} :
    merkleVerifyLeafHash H k d root i leafHash path = true ↔
      path.length = d ∧ i < 2 ^ d ∧ (∀ s ∈ path, s.length = root.length) ∧
        merkleRootOfLeafHash H k leafHash i path = root := by
  simp only [merkleVerifyLeafHash, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, and_assoc]

/-- For a Merkle tree with exactly `2 ^ d` leaves, `Nat.clog 2 leaves.length = d` and the leaf
level has `2 ^ d` hashed entries (Section 3.1). -/
theorem merkleLeafLevel_length_of_pow {H : List Bool → List Bool → List Bool} {k : List Bool}
    {leaves : List (List Bool)} {d : ℕ} (hlen : leaves.length = 2 ^ d) :
    (merkleLeafLevel H k leaves).length = 2 ^ d := by
  rw [length_merkleLeafLevel, hlen, Nat.clog_pow 2 d (by decide)]

/-- Entry `i < 2 ^ d` of `merkleLeafLevel` for a `2 ^ d`-leaf tree is `H k (leaves.getD i [])`. -/
theorem mem_merkleLeafLevel_iff_of_pow {H : List Bool → List Bool → List Bool} {k : List Bool}
    {leaves : List (List Bool)} {d : ℕ} (hlen : leaves.length = 2 ^ d) {h : List Bool} :
    h ∈ merkleLeafLevel H k leaves ↔ ∃ i : Fin (2 ^ d), H k (leaves.getD i.1 []) = h := by
  simp only [merkleLeafLevel, hlen, Nat.clog_pow 2 d (by decide), List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩
  · rintro ⟨⟨i, hi⟩, rfl⟩
    exact ⟨i, hi, rfl⟩

/-- Direct recall of honest Merkle opening completeness from
`CslibFrontier.Crypto.Computational.MerkleTree.Binding` (Section 2.2). -/
theorem merkle_honest_opening_accepts {H : List Bool → List Bool → List Bool} {k : List Bool}
    {ℓ : ℕ} (hlen : ∀ x, (H k x).length = ℓ) (leaves : List (List Bool)) {i : ℕ}
    (hi : i < 2 ^ Nat.clog 2 leaves.length) :
    merkleVerify H k (Nat.clog 2 leaves.length) (merkleRoot H k leaves) i (leaves.getD i [])
      (merklePath H k leaves i) = true :=
  merkleVerify_merklePath hlen leaves hi

/-- Direct recall of Merkle tree position binding under collision resistance from
`CslibFrontier.Crypto.Computational.MerkleTree.Binding` (Section 2.2). -/
theorem merkle_position_binding {H : List Bool → List Bool → List Bool} (hH : HashFamily H)
    (leafSpace : ℕ → List Bool → Bool) :
    MerklePositionBinding H leafSpace :=
  merklePositionBinding_of_hashFamily hH leafSpace

/-! ### Abstract AND and OR proof aggregation (§3.1–3.3) -/

/-- Traditional AND aggregation verifier: accepts a tuple of `m` constituent proofs against all
`m` leaf hashes iff every constituent proof verifies its corresponding hash (Section 3.1). -/
@[expose] def andAggregateVerify {Proof Digest : Type*} {m : ℕ} (V : Proof → Digest → Bool)
    (proofs : Fin m → Proof) (hashes : Fin m → Digest) : Bool :=
  (List.finRange m).all fun j => V (proofs j) (hashes j)

/-- Characterization of AND aggregation acceptance (Section 3.1). -/
theorem andAggregateVerify_eq_true_iff {Proof Digest : Type*} {m : ℕ} {V : Proof → Digest → Bool}
    {proofs : Fin m → Proof} {hashes : Fin m → Digest} :
    andAggregateVerify V proofs hashes = true ↔ ∀ j : Fin m, V (proofs j) (hashes j) = true := by
  simp only [andAggregateVerify, List.all_eq_true, List.mem_finRange, forall_const]

/-- Literal OR aggregation equation written in Section 3.2:
`V(π_OR, h_i) ≡ ⋁_{j=1}^m V(π_j, h_j)`. Notice the RHS evaluates each constituent proof `π_j` on
its own bound hash `h_j` rather than on the queried hash `query`. -/
@[expose] def literalOrAggregateVerify {Proof Digest : Type*} {m : ℕ} (V : Proof → Digest → Bool)
    (proofs : Fin m → Proof) (boundHashes : Fin m → Digest) (_query : Digest) : Bool :=
  (List.finRange m).any fun j => V (proofs j) (boundHashes j)

/-- Characterization of the literal Section 3.2 OR-aggregation formula (Section 3.2). -/
theorem literalOrAggregateVerify_eq_true_iff {Proof Digest : Type*} {m : ℕ}
    {V : Proof → Digest → Bool} {proofs : Fin m → Proof} {boundHashes : Fin m → Digest}
    {query : Digest} :
    literalOrAggregateVerify V proofs boundHashes query = true ↔
      ∃ j : Fin m, V (proofs j) (boundHashes j) = true := by
  simp only [literalOrAggregateVerify, List.any_eq_true, List.mem_finRange, true_and]

/-- Repaired query-evaluated OR aggregation verifier: accepts a single queried hash `query` iff at
least one constituent proof `proofs j` verifies `query` (repaired form of Section 3.2). -/
@[expose] def orAggregateVerify {Proof Digest : Type*} {m : ℕ} (V : Proof → Digest → Bool)
    (proofs : Fin m → Proof) (query : Digest) : Bool :=
  (List.finRange m).any fun j => V (proofs j) query

/-- Characterization of repaired query-evaluated OR aggregation acceptance. -/
theorem orAggregateVerify_eq_true_iff {Proof Digest : Type*} {m : ℕ} {V : Proof → Digest → Bool}
    {proofs : Fin m → Proof} {query : Digest} :
    orAggregateVerify V proofs query = true ↔ ∃ j : Fin m, V (proofs j) query = true := by
  simp only [orAggregateVerify, List.any_eq_true, List.mem_finRange, true_and]

/-- A depth-indexed binary OR-aggregation tree mirroring the structure of a `2 ^ d`-leaf Merkle
tree (Sections 3.2–3.3). -/
inductive OrProofTree (Proof : Type*) : ℕ → Type _ where
  /-- Leaf proof at depth `0`. -/
  | leaf (proof : Proof) : OrProofTree Proof 0
  /-- Internal OR-aggregation node combining left and right depth-`d` subtrees. -/
  | node {d : ℕ} (left right : OrProofTree Proof d) : OrProofTree Proof (d + 1)

namespace OrProofTree

/-- Build a depth-`d` binary OR-aggregation tree over `2 ^ d` leaf proofs, matching the binary
tree structure of a `2 ^ d`-leaf Merkle tree (Sections 3.2–3.3). -/
@[expose] def build {Proof : Type*} : ∀ d : ℕ, (Fin (2 ^ d) → Proof) → OrProofTree Proof d
  | 0, proofs => .leaf (proofs ⟨0, by decide⟩)
  | d + 1, proofs =>
    let leftProofs : Fin (2 ^ d) → Proof :=
      fun i => proofs ⟨i.1, lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by decide) (Nat.le_succ d))⟩
    let rightProofs : Fin (2 ^ d) → Proof :=
      fun i => proofs ⟨2 ^ d + i.1, by rw [pow_succ, mul_two]; omega⟩
    .node (build d leftProofs) (build d rightProofs)

@[simp] theorem build_zero {Proof : Type*} (proofs : Fin (2 ^ 0) → Proof) :
    build 0 proofs = .leaf (proofs ⟨0, by decide⟩) := rfl

@[simp] theorem build_succ {Proof : Type*} (d : ℕ) (proofs : Fin (2 ^ (d + 1)) → Proof) :
    build (d + 1) proofs =
      .node
        (build d fun i =>
          proofs ⟨i.1, lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by decide) (Nat.le_succ d))⟩)
        (build d fun i =>
          proofs ⟨2 ^ d + i.1, by rw [pow_succ, mul_two]; omega⟩) := rfl

/-- Verify a single queried hash `h` against a binary OR-aggregation tree using constituent
verifier `V` (repaired recursive binary OR semantics, Sections 3.2–3.3). -/
@[expose] def verify {Proof Digest : Type*} (V : Proof → Digest → Bool) :
    ∀ {d : ℕ}, OrProofTree Proof d → Digest → Bool
  | 0, .leaf p, h => V p h
  | _ + 1, .node l r, h => l.verify V h || r.verify V h

@[simp] theorem verify_leaf {Proof Digest : Type*} (V : Proof → Digest → Bool) (p : Proof)
    (h : Digest) :
    (OrProofTree.leaf p).verify V h = V p h := rfl

@[simp] theorem verify_node {Proof Digest : Type*} (V : Proof → Digest → Bool) {d : ℕ}
    (l r : OrProofTree Proof d) (h : Digest) :
    (OrProofTree.node l r).verify V h = (l.verify V h || r.verify V h) := rfl

/-- Number of constituent leaf proofs stored in an `OrProofTree`. -/
@[expose] def leafCount {Proof : Type*} : ∀ {d : ℕ}, OrProofTree Proof d → ℕ
  | 0, .leaf _ => 1
  | _ + 1, .node l r => l.leafCount + r.leafCount

@[simp] theorem leafCount_leaf {Proof : Type*} (p : Proof) :
    (OrProofTree.leaf p).leafCount = 1 := rfl

@[simp] theorem leafCount_node {Proof : Type*} {d : ℕ} (l r : OrProofTree Proof d) :
    (OrProofTree.node l r).leafCount = l.leafCount + r.leafCount := rfl

/-- Number of binary OR-aggregation gates in an `OrProofTree`. -/
@[expose] def orGateCount {Proof : Type*} : ∀ {d : ℕ}, OrProofTree Proof d → ℕ
  | 0, .leaf _ => 0
  | _ + 1, .node l r => l.orGateCount + r.orGateCount + 1

@[simp] theorem orGateCount_leaf {Proof : Type*} (p : Proof) :
    (OrProofTree.leaf p).orGateCount = 0 := rfl

@[simp] theorem orGateCount_node {Proof : Type*} {d : ℕ} (l r : OrProofTree Proof d) :
    (OrProofTree.node l r).orGateCount = l.orGateCount + r.orGateCount + 1 := rfl

end OrProofTree

/-! ### Complex AND/OR acceptance formulas (§4.2) -/

/-- Relabel the input variable indices of a `PosFormula` along `f : Fin m → Fin n`. -/
@[expose] def mapFormula {m n : ℕ} (f : Fin m → Fin n) : PosFormula m → PosFormula n
  | .var i => .var (f i)
  | .and l r => .and (mapFormula f l) (mapFormula f r)
  | .or l r => .or (mapFormula f l) (mapFormula f r)

@[simp] theorem mapFormula_var {m n : ℕ} (f : Fin m → Fin n) (i : Fin m) :
    mapFormula f (.var i) = .var (f i) := rfl

@[simp] theorem mapFormula_and {m n : ℕ} (f : Fin m → Fin n) (l r : PosFormula m) :
    mapFormula f (.and l r) = .and (mapFormula f l) (mapFormula f r) := rfl

@[simp] theorem mapFormula_or {m n : ℕ} (f : Fin m → Fin n) (l r : PosFormula m) :
    mapFormula f (.or l r) = .or (mapFormula f l) (mapFormula f r) := rfl

/-- Evaluating a relabeled positive formula composes with the relabeling map. -/
theorem eval_mapFormula {m n : ℕ} (f : Fin m → Fin n) (F : PosFormula m)
    (x : Cslib.BitString n) :
    (mapFormula f F).eval x = F.eval (fun i => x (f i)) := by
  induction F with
  | var i => rfl
  | and l r ihl ihr => simp only [mapFormula_and, PosFormula.eval_and, ihl, ihr]
  | or l r ihl ihr => simp only [mapFormula_or, PosFormula.eval_or, ihl, ihr]

/-- Relabeling variables preserves the leaf count of a positive formula. -/
@[simp] theorem leafSize_mapFormula {m n : ℕ} (f : Fin m → Fin n) (F : PosFormula m) :
    (mapFormula f F).leafSize = F.leafSize := by
  induction F <;> simp [mapFormula, *]

/-- Relabeling variables preserves the number of AND gates of a positive formula. -/
@[simp] theorem numAnd_mapFormula {m n : ℕ} (f : Fin m → Fin n) (F : PosFormula m) :
    (mapFormula f F).numAnd = F.numAnd := by
  induction F <;> simp [mapFormula, *]

/-- Relabeling variables preserves the number of OR gates of a positive formula. -/
@[simp] theorem numOr_mapFormula {m n : ℕ} (f : Fin m → Fin n) (F : PosFormula m) :
    (mapFormula f F).numOr = F.numOr := by
  induction F <;> simp [mapFormula, *]

/-- Balanced depth-`d` binary AND-aggregation formula over `2 ^ d` leaves (Section 3.1). -/
@[expose] def andTree : ∀ d : ℕ, PosFormula (2 ^ d)
  | 0 => .var ⟨0, by decide⟩
  | d + 1 =>
    .and
      (mapFormula (fun i =>
        ⟨i.1, lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by decide) (Nat.le_succ d))⟩) (andTree d))
      (mapFormula (fun i =>
        ⟨2 ^ d + i.1, by rw [pow_succ, mul_two]; omega⟩) (andTree d))

@[simp] theorem andTree_zero : andTree 0 = .var ⟨0, by decide⟩ := rfl

@[simp] theorem andTree_succ (d : ℕ) :
    andTree (d + 1) =
      .and
        (mapFormula (fun i =>
          ⟨i.1, lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by decide) (Nat.le_succ d))⟩)
          (andTree d))
        (mapFormula (fun i =>
          ⟨2 ^ d + i.1, by rw [pow_succ, mul_two]; omega⟩) (andTree d)) := rfl

/-- Balanced depth-`d` binary OR-aggregation formula over `2 ^ d` leaves (Sections 3.2–3.3). -/
@[expose] def orTree : ∀ d : ℕ, PosFormula (2 ^ d)
  | 0 => .var ⟨0, by decide⟩
  | d + 1 =>
    .or
      (mapFormula (fun i =>
        ⟨i.1, lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by decide) (Nat.le_succ d))⟩) (orTree d))
      (mapFormula (fun i =>
        ⟨2 ^ d + i.1, by rw [pow_succ, mul_two]; omega⟩) (orTree d))

@[simp] theorem orTree_zero : orTree 0 = .var ⟨0, by decide⟩ := rfl

@[simp] theorem orTree_succ (d : ℕ) :
    orTree (d + 1) =
      .or
        (mapFormula (fun i =>
          ⟨i.1, lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by decide) (Nat.le_succ d))⟩)
          (orTree d))
        (mapFormula (fun i =>
          ⟨2 ^ d + i.1, by rw [pow_succ, mul_two]; omega⟩) (orTree d)) := rfl

/-- Conjunction over all `m + 1` variables in `Fin (m + 1)`. -/
@[expose] def andChain : ∀ m : ℕ, PosFormula (m + 1)
  | 0 => .var ⟨0, by decide⟩
  | m + 1 =>
    .and (mapFormula Fin.castSucc (andChain m)) (.var (Fin.last (m + 1)))

@[simp] theorem andChain_zero : andChain 0 = .var ⟨0, by decide⟩ := rfl

@[simp] theorem andChain_succ (m : ℕ) :
    andChain (m + 1) =
      .and (mapFormula Fin.castSucc (andChain m)) (.var (Fin.last (m + 1))) := rfl

/-- Disjunction over all `k + 1` variables in `Fin (k + 1)`. -/
@[expose] def orChain : ∀ k : ℕ, PosFormula (k + 1)
  | 0 => .var ⟨0, by decide⟩
  | k + 1 =>
    .or (mapFormula Fin.castSucc (orChain k)) (.var (Fin.last (k + 1)))

@[simp] theorem orChain_zero : orChain 0 = .var ⟨0, by decide⟩ := rfl

@[simp] theorem orChain_succ (k : ℕ) :
    orChain (k + 1) =
      .or (mapFormula Fin.castSucc (orChain k)) (.var (Fin.last (k + 1))) := rfl

/-- The explicit Section 4.2 smart-contract acceptance formula (Section 4.2): either all
`m + 1` participants from group A satisfy the condition, OR at least one of the `k + 1`
participants from group B satisfies the condition. -/
@[expose] def groupAAndOrGroupB (m k : ℕ) : PosFormula ((m + 1) + (k + 1)) :=
  .or
    (mapFormula (Fin.castAdd (k + 1)) (andChain m))
    (mapFormula (Fin.natAdd (m + 1)) (orChain k))

/-- Evaluation of `groupAAndOrGroupB m k` decomposes into the disjunction of `andChain m` on
group A and `orChain k` on group B. -/
theorem eval_groupAAndOrGroupB (m k : ℕ) (x : Cslib.BitString ((m + 1) + (k + 1))) :
    (groupAAndOrGroupB m k).eval x =
      ((andChain m).eval (fun i => x (Fin.castAdd (k + 1) i)) ||
        (orChain k).eval (fun j => x (Fin.natAdd (m + 1) j))) := by
  simp only [groupAAndOrGroupB, PosFormula.eval_or, eval_mapFormula]

/-- Evaluate a nested AND/OR acceptance formula `F` against constituent proof verifiers `V`,
proofs `proofs`, and statements/hashes `hashes` (Section 4.2). -/
@[expose] def evalFormulaVerify {Proof Digest : Type*} {n : ℕ} (F : PosFormula n)
    (V : Fin n → Proof → Digest → Bool) (proofs : Fin n → Proof) (hashes : Fin n → Digest) :
    Bool :=
  F.eval fun i => V i (proofs i) (hashes i)

end Papers.arxiv_2405_07941

end
