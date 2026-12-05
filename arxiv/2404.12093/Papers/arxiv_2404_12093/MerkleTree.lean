module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Kuznetsov, Alex Rusnak, Anton
   Yezhov, Kateryna Kuznetsova, Dzianis Kanonik, Oleksandr Domin, "Evaluating the Security of
   Merkle Trees in the Internet of Things: An Analysis of Data Falsification Probabilities",
   arXiv:2404.12093, https://arxiv.org/abs/2404.12093, DOI:
   https://doi.org/10.3390/cryptography8030033. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12093.Defs

import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log

/-!
# Deterministic Merkle Tree Construction, Completeness, and Collision Partition

Formalizes the deterministic Merkle tree mechanism of Section III.A of Kuznetsov et al.
(`arXiv:2404.12093`) and bridges it to `Cslib.Crypto`'s Merkle tree library:

## Main definitions

* `merklePathNode`: the sequence of intermediate parent digests `N_{par_0}, ..., N_{par_m}`
  obtained by ascending a Merkle path under a level-indexed hash family.

## Main results

* `merkleRootOfPathHash_merklePathOfHash`, `merkleVerifyOfHash_merklePathOfHash`,
  `exists_collision_of_merkleRootOfPathHash_eq`, `merkleRootOfPathHash_ne_of_injective`:
  completeness, binding/collision extraction, and injective tamper detection for the canonical
  `Cslib.Crypto` Merkle tree.
* `merklePathNode_root_eq_iff_exists_unique_first_collision`,
  `merklePathNode_root_ne_iff_forall_ne`: exact deterministic partition of root collisions
  `R = R'` into `m + 1` pairwise disjoint first-collision-level events (connecting Section III.A
  to the stepwise sum in Section IV).
* `length_merkleDupLevel`, `length_merkleDupLevel_top`, `merkleDupRoot_eq_merkleRoot_of_pow_two`,
  `merkleRootOfPathHash_merkleDupPath`, `exists_collision_of_merkleDupRoot_tampered`: level sizes,
  power-of-two coincidence with `Cslib.Crypto.merkleRoot`, opening completeness, and tamper
  detection for the odd-duplicating Merkle tree construction described in Section III.A.
-/

public section

namespace Papers.arxiv_2404_12093

open Cslib Cslib.Crypto Turing.MultiTapeTM

/-! ### Upstream `Cslib.Crypto` Merkle tree completeness and binding -/

/-- **Honest path completeness (Section III.A)**: reconstructing the Merkle root from leaf `i`
along its honest authentication path recovers the tree's Merkle root (1:1 recall of
`Cslib.Crypto.merkleRootOfPath_merklePath`). -/
theorem merkleRootOfPathHash_merklePathOfHash (h : List Bool → List Bool)
    (leaves : List (List Bool)) {i : ℕ} (hi : i < 2 ^ Nat.clog 2 leaves.length) :
    merkleRootOfPathHash h (leaves.getD i []) i (merklePathOfHash h leaves i) =
      merkleRootOfHash h leaves :=
  merkleRootOfPath_merklePath (H := fun _ => h) (k := []) leaves hi

/-- **Verifier completeness (Section III.A)**: when every digest of `h` has length `ℓ`, honest
openings pass `merkleVerifyOfHash` (1:1 recall of `Cslib.Crypto.merkleVerify_merklePath`). -/
theorem merkleVerifyOfHash_merklePathOfHash (h : List Bool → List Bool) {ℓ : ℕ}
    (hlen : ∀ x, (h x).length = ℓ) (leaves : List (List Bool)) {i : ℕ}
    (hi : i < 2 ^ Nat.clog 2 leaves.length) :
    merkleVerifyOfHash h (Nat.clog 2 leaves.length) (merkleRootOfHash h leaves) i
      (leaves.getD i []) (merklePathOfHash h leaves i) = true :=
  merkleVerify_merklePath (H := fun _ => h) (k := []) hlen leaves hi

/-- **Tamper detection / collision extraction (Section III.A & III.C)**: if two distinct data
blocks `leaf₁ ≠ leaf₂` reconstruct the same Merkle root at position `i` along paths of equal
length, then `h` admits a concrete hash collision `x₁ ≠ x₂` with `h x₁ = h x₂`
(via `Cslib.Crypto.isCollision_extractMerkleCollision`). -/
theorem exists_collision_of_merkleRootOfPathHash_eq (h : List Bool → List Bool)
    {leaf₁ leaf₂ : List Bool} {i : ℕ} {path₁ path₂ : List (List Bool)}
    (hlen : path₁.length = path₂.length) (hne : leaf₁ ≠ leaf₂)
    (hroot : merkleRootOfPathHash h leaf₁ i path₁ = merkleRootOfPathHash h leaf₂ i path₂) :
    ∃ x₁ x₂, x₁ ≠ x₂ ∧ h x₁ = h x₂ := by
  have hcol := isCollision_extractMerkleCollision (H := fun _ => h) (k := []) 0 hlen hne hroot
  simp only [isCollision, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, true_and] at hcol
  exact ⟨_, _, hcol.1, hcol.2⟩

/-- If `h` is collision-free (injective), altering a data block `D_i` to `D_i' ≠ D_i` along any
Merkle path necessarily changes the reconstructed root `R' ≠ R` (Section III.A). -/
theorem merkleRootOfPathHash_ne_of_injective {h : List Bool → List Bool}
    (hinj : Function.Injective h) {leaf₁ leaf₂ : List Bool} {i : ℕ}
    (path : List (List Bool)) (hne : leaf₁ ≠ leaf₂) :
    merkleRootOfPathHash h leaf₁ i path ≠ merkleRootOfPathHash h leaf₂ i path := by
  intro hroot
  obtain ⟨x₁, x₂, hxne, hxeq⟩ :=
    exists_collision_of_merkleRootOfPathHash_eq h rfl hne hroot
  exact hxne (hinj hxeq)

/-! ### Deterministic first-collision partition along a Merkle path -/

/-- Level-`k` intermediate parent digest `N_{par_k}` computed while ascending from `leaf` at
position `i` along `path` under a level-indexed hash family `H : ℕ → List Bool → List Bool`
(Section III.A & III.C). -/
@[expose] def merklePathNode (H : ℕ → List Bool → List Bool) (leaf : List Bool) (i : ℕ)
    (path : List (List Bool)) : ℕ → List Bool
  | 0 => H 0 leaf
  | k + 1 =>
    let cur := merklePathNode H leaf i path k
    let sib := path.getD k []
    let pair := if (i / 2 ^ k) % 2 = 0 then pairHashInput cur sib else pairHashInput sib cur
    H (k + 1) pair

@[simp]
theorem merklePathNode_zero (H : ℕ → List Bool → List Bool) (leaf : List Bool) (i : ℕ)
    (path : List (List Bool)) :
    merklePathNode H leaf i path 0 = H 0 leaf := rfl

theorem merklePathNode_succ (H : ℕ → List Bool → List Bool) (leaf : List Bool) (i : ℕ)
    (path : List (List Bool)) (k : ℕ) :
    merklePathNode H leaf i path (k + 1) =
      H (k + 1) (if (i / 2 ^ k) % 2 = 0 then
          pairHashInput (merklePathNode H leaf i path k) (path.getD k [])
        else
          pairHashInput (path.getD k []) (merklePathNode H leaf i path k)) := rfl

private theorem merklePathNode_prefix (H : ℕ → List Bool → List Bool) (leaf : List Bool) (i : ℕ)
    (path : List (List Bool)) (sibling : List Bool) (k : ℕ) (hk : k ≤ path.length) :
    merklePathNode H leaf i (path ++ [sibling]) k = merklePathNode H leaf i path k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < path.length := Nat.lt_of_succ_le hk
    rw [merklePathNode_succ, merklePathNode_succ, ih hlt.le]
    have hget : (path ++ [sibling]).getD k [] = path.getD k [] := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hlt,
        List.getElem_append_left hlt]
    rw [hget]

/-- At `k = path.length`, `merklePathNode` equals pure evaluation of `levelMerkleRootOfPathProg`. -/
theorem merklePathNode_length_eq_evalPure (H : ℕ → List Bool → List Bool) (leaf : List Bool)
    (i : ℕ) (path : List (List Bool)) :
    merklePathNode H leaf i path path.length =
      OracleComp.evalPure (fun p : ℕ × List Bool => H p.1 p.2)
        (levelMerkleRootOfPathProg leaf i path) := by
  induction path using List.reverseRecOn with
  | nil =>
    simp [levelMerkleRootOfPathProg_nil]
  | append_singleton path sibling ih =>
    rw [List.length_append, List.length_singleton, merklePathNode_succ,
      merklePathNode_prefix H leaf i path sibling path.length le_rfl, ih,
      levelMerkleRootOfPathProg_concat, OracleComp.evalPure_bind, OracleComp.evalPure_query]
    have hget : (path ++ [sibling]).getD path.length [] = sibling := by
      rw [List.getD_eq_getElem _ _ (by simp)]
      simp
    rw [hget]

/-- Once two path evaluations coincide at level `k`, they remain identical at every ancestor level
`j ≥ k` (the monotonicity of collision propagation used in Section IV). -/
theorem merklePathNode_eq_of_eq_le (H : ℕ → List Bool → List Bool) (leaf₁ leaf₂ : List Bool)
    (i : ℕ) (path : List (List Bool)) {k j : ℕ} (hkj : k ≤ j)
    (heq : merklePathNode H leaf₁ i path k = merklePathNode H leaf₂ i path k) :
    merklePathNode H leaf₁ i path j = merklePathNode H leaf₂ i path j := by
  induction j with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hkj
    exact heq
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
    · exact heq
    · rw [merklePathNode_succ, merklePathNode_succ, ih (Nat.le_of_lt_succ hlt)]

/-- **Deterministic first-collision partition (Sections III.A & IV)**: the falsified root matches
the original root (`N_{par_m} = N_{par_m}'`) if and only if there is a **unique** level
`k ∈ {0, ..., m}` at which the two reconstructions first collide (no collision at levels `< k`,
and collision at level `k`). -/
theorem merklePathNode_root_eq_iff_exists_unique_first_collision
    (H : ℕ → List Bool → List Bool) (leaf₁ leaf₂ : List Bool) (i : ℕ)
    (path : List (List Bool)) :
    merklePathNode H leaf₁ i path path.length = merklePathNode H leaf₂ i path path.length ↔
      ∃! k, k ≤ path.length ∧
        (∀ j < k, merklePathNode H leaf₁ i path j ≠ merklePathNode H leaf₂ i path j) ∧
        merklePathNode H leaf₁ i path k = merklePathNode H leaf₂ i path k := by
  constructor
  · intro hroot
    classical
    have hex : ∃ k, merklePathNode H leaf₁ i path k = merklePathNode H leaf₂ i path k :=
      ⟨path.length, hroot⟩
    refine ⟨Nat.find hex, ⟨Nat.find_min' hex hroot, fun j hj => Nat.find_min hex hj,
      Nat.find_spec hex⟩, ?_⟩
    intro k' ⟨_, hmin', hspec'⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Nat.find_min hex hlt hspec'
    · exact hmin' (Nat.find hex) hgt (Nat.find_spec hex)
  · rintro ⟨k, ⟨hle, -, heq⟩, -⟩
    exact merklePathNode_eq_of_eq_le H leaf₁ leaf₂ i path hle heq

/-- Complementary form: the reconstructed roots differ (`R ≠ R'`) if and only if no collision
occurs at any level `k ∈ {0, ..., m}`. -/
theorem merklePathNode_root_ne_iff_forall_ne (H : ℕ → List Bool → List Bool)
    (leaf₁ leaf₂ : List Bool) (i : ℕ) (path : List (List Bool)) :
    merklePathNode H leaf₁ i path path.length ≠ merklePathNode H leaf₂ i path path.length ↔
      ∀ k ≤ path.length, merklePathNode H leaf₁ i path k ≠ merklePathNode H leaf₂ i path k := by
  constructor
  · intro hne k hk heq
    exact hne (merklePathNode_eq_of_eq_le H leaf₁ leaf₂ i path hk heq)
  · intro hall
    exact hall path.length le_rfl

/-! ### Section III.A: Odd-duplicating Merkle tree construction -/

/-- One odd-duplicating parent layer halves the level length rounded up:
`⌈len / 2⌉ = (len + 1) / 2`. -/
@[simp]
theorem length_merkleDupParents (h : List Bool → List Bool) (level : List (List Bool)) :
    (merkleDupParents h level).length = (level.length + 1) / 2 := by
  match level with
  | [] => simp
  | [x] => simp
  | x :: y :: rest =>
    simp only [merkleDupParents_cons_cons, List.length_cons]
    rw [length_merkleDupParents h rest]
    omega

/-- Element `i` of `merkleDupParents h level` hashes children `2 * i` and `2 * i + 1` (or duplicates
child `2 * i` when `2 * i` is the trailing element of an odd-length level). -/
theorem getD_merkleDupParents (h : List Bool → List Bool) (level : List (List Bool)) {i : ℕ}
    (hi : i < (level.length + 1) / 2) :
    (merkleDupParents h level).getD i [] =
      h (pairHashInput (level.getD (2 * i) [])
        (level.getD (if 2 * i + 1 < level.length then 2 * i + 1 else 2 * i) [])) := by
  match level with
  | [] => simp at hi
  | [x] =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp
  | x :: y :: rest =>
    cases i with
    | zero =>
      simp
    | succ i =>
      have hi' : i < (rest.length + 1) / 2 := by
        simp only [List.length_cons] at hi
        omega
      simp only [merkleDupParents_cons_cons, List.getD_cons_succ, List.length_cons]
      rw [getD_merkleDupParents h rest hi']
      have h1 : 2 * (i + 1) = 2 * i + 2 := by omega
      rw [h1]
      split_ifs with hlt₁ hlt₂
      · simp
      · omega
      · omega
      · simp

/-- Level `j` of an odd-duplicating Merkle tree over nonempty `leaves` has
`⌈leaves.length / 2 ^ j⌉ = (leaves.length + 2 ^ j - 1) / 2 ^ j` nodes. -/
theorem length_merkleDupLevel (h : List Bool → List Bool) {leaves : List (List Bool)}
    (hne : leaves ≠ []) (j : ℕ) :
    (merkleDupLevel h leaves j).length = (leaves.length + 2 ^ j - 1) / 2 ^ j := by
  have hpos : 0 < leaves.length := List.length_pos_iff.mpr hne
  induction j with
  | zero =>
    simp [merkleDupLevel_zero]
  | succ j ih =>
    rw [merkleDupLevel_succ, length_merkleDupParents, ih]
    have h2pos : 0 < 2 ^ j := Nat.two_pow_pos j
    rw [← Nat.add_div_right _ h2pos, Nat.div_div_eq_div_mul, ← pow_succ]
    congr 1
    omega

/-- At height `d = Nat.clog 2 leaves.length`, the odd-duplicating Merkle tree terminates in a
unique root node (a level of length `1`). -/
theorem length_merkleDupLevel_top (h : List Bool → List Bool) {leaves : List (List Bool)}
    (hne : leaves ≠ []) :
    (merkleDupLevel h leaves (Nat.clog 2 leaves.length)).length = 1 := by
  rw [length_merkleDupLevel h hne]
  have hpos : 0 < leaves.length := List.length_pos_iff.mpr hne
  have hle : leaves.length ≤ 2 ^ Nat.clog 2 leaves.length :=
    Nat.le_pow_clog (by decide : 1 < 2) leaves.length
  have h2pos : 0 < 2 ^ Nat.clog 2 leaves.length := Nat.two_pow_pos _
  have hge :
      1 * 2 ^ Nat.clog 2 leaves.length ≤ leaves.length + 2 ^ Nat.clog 2 leaves.length - 1 := by
    omega
  have hlt : leaves.length + 2 ^ Nat.clog 2 leaves.length - 1 <
      2 * 2 ^ Nat.clog 2 leaves.length := by
    omega
  exact Nat.div_eq_of_lt_le hge hlt

/-- On any even-length level, `merkleDupParents` agrees identically with
`Cslib.Crypto.merkleParents`. -/
theorem merkleDupParents_eq_merkleParents_of_even (h : List Bool → List Bool)
    {level : List (List Bool)} (heven : level.length % 2 = 0) :
    merkleDupParents h level = merkleParents (fun _ => h) [] level := by
  apply List.ext_getElem
  · rw [length_merkleDupParents, length_merkleParents]
    omega
  · intro i hi₁ hi₂
    have hi_half : i < level.length / 2 := by simpa [length_merkleParents] using hi₂
    have hlt1 : 2 * i + 1 < level.length := by omega
    rw [← List.getD_eq_getElem _ [] hi₁, ← List.getD_eq_getElem _ [] hi₂,
      getD_merkleDupParents h level (by rw [length_merkleDupParents] at hi₁; exact hi₁),
      getD_merkleParents hi_half]
    simp [hlt1, pairHashInput_eq_encPair]

/-- When `leaves.length = 2 ^ d` is a power of two, the odd-duplicating tree coincides level by
level with `Cslib.Crypto.merkleLevel`. -/
theorem merkleDupLevel_eq_merkleLevel_of_pow_two (h : List Bool → List Bool)
    {leaves : List (List Bool)} {d : ℕ} (hlen : leaves.length = 2 ^ d) (j : ℕ) (hj : j ≤ d) :
    merkleDupLevel h leaves j = merkleLevel (fun _ => h) [] leaves j := by
  have hclog : Nat.clog 2 leaves.length = d := by
    rw [hlen, Nat.clog_pow 2 d (by decide : 1 < 2)]
  induction j with
  | zero =>
    simp only [merkleDupLevel_zero, merkleLevel, Function.iterate_zero, id, merkleLeafLevel, hclog,
      ← hlen]
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp only [List.getElem_map, List.getElem_range]
      have hi : i < leaves.length := by simpa using hi₁
      rw [List.getD_eq_getElem _ _ hi]
  | succ j ih =>
    rw [merkleDupLevel_succ, merkleLevel_succ, ih (Nat.le_of_succ_le hj)]
    apply merkleDupParents_eq_merkleParents_of_even
    rw [length_merkleLevel, hclog]
    have hpow : 2 ^ d / 2 ^ j = 2 ^ (d - j) := Nat.pow_div (by omega) (by decide)
    rw [hpow]
    have hdsub : 1 ≤ d - j := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hdsub
    rw [hk, pow_succ]
    omega

/-- When `leaves.length = 2 ^ d`, the odd-duplicating Merkle root coincides with
`Cslib.Crypto.merkleRoot`. -/
theorem merkleDupRoot_eq_merkleRoot_of_pow_two (h : List Bool → List Bool)
    {leaves : List (List Bool)} {d : ℕ} (hlen : leaves.length = 2 ^ d) :
    merkleDupRoot h leaves = merkleRootOfHash h leaves := by
  have hclog : Nat.clog 2 leaves.length = d := by
    rw [hlen, Nat.clog_pow 2 d (by decide : 1 < 2)]
  rw [merkleDupRoot_eq_headD, merkleRootOfHash_eq_headD, hclog]
  rw [merkleDupLevel_eq_merkleLevel_of_pow_two h hlen d le_rfl]

private theorem merkleRootOfPathHash_take_merkleDupPath (h : List Bool → List Bool)
    {leaves : List (List Bool)} {i : ℕ} (hi : i < leaves.length) (j : ℕ)
    (hj : j ≤ Nat.clog 2 leaves.length) :
    merkleRootOfPathHash h (leaves.getD i []) i ((merkleDupPath h leaves i).take j) =
      (merkleDupLevel h leaves j).getD (i / 2 ^ j) [] := by
  have hne : leaves ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
  induction j with
  | zero =>
    simp only [List.take_zero, merkleRootOfPathHash_nil, merkleDupLevel_zero, pow_zero,
      Nat.div_one]
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simpa using hi),
      List.getElem_map]
  | succ j ih =>
    have hpath : j < (merkleDupPath h leaves i).length := by
      rw [length_merkleDupPath]
      exact Nat.lt_of_succ_le hj
    rw [List.take_succ_eq_append_getElem hpath]
    have hlen_take : ((merkleDupPath h leaves i).take j).length = j :=
      List.length_take_of_le hpath.le
    rw [merkleRootOfPathHash_concat, hlen_take, ih (Nat.le_of_succ_le hj),
      getElem_merkleDupPath h leaves i j hpath, merkleDupLevel_succ]
    have hbound : i / 2 ^ j < (merkleDupLevel h leaves j).length := by
      rw [length_merkleDupLevel h hne]
      have h2pos : 0 < 2 ^ j := Nat.two_pow_pos j
      have hle : i + 1 ≤ leaves.length := hi
      have hdiv_le : i / 2 ^ j < (leaves.length + 2 ^ j - 1) / 2 ^ j := by
        rw [Nat.lt_div_iff_mul_lt h2pos]
        have hmul : i / 2 ^ j * 2 ^ j ≤ i := Nat.div_mul_le_self i (2 ^ j)
        omega
      exact hdiv_le
    have hq : i / 2 ^ (j + 1) < ((merkleDupLevel h leaves j).length + 1) / 2 := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      omega
    rw [getD_merkleDupParents h (merkleDupLevel h leaves j) hq, pow_succ,
      ← Nat.div_div_eq_div_mul]
    rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ j) with hp | hp
    · have h1 : 2 * (i / 2 ^ j / 2) = i / 2 ^ j := by omega
      simp only [hp, ↓reduceIte, merkleDupSibling_even hp, h1]
    · have h1 : 2 * (i / 2 ^ j / 2) = i / 2 ^ j - 1 := by omega
      have h2 : 2 * (i / 2 ^ j / 2) + 1 = i / 2 ^ j := by omega
      rw [h2, h1]
      simp only [hp, one_ne_zero, ↓reduceIte, merkleDupSibling_odd hp, hbound]

/-- **Completeness of the odd-duplicating Merkle tree (Section III.A)**: for any data block
`D_i` (`i < leaves.length`), reconstructing the root from `D_i` and `merkleDupPath h leaves i`
via `Cslib.Crypto.merkleRootOfPath` yields `merkleDupRoot h leaves`. -/
theorem merkleRootOfPathHash_merkleDupPath (h : List Bool → List Bool)
    {leaves : List (List Bool)} {i : ℕ} (hi : i < leaves.length) :
    merkleRootOfPathHash h (leaves.getD i []) i (merkleDupPath h leaves i) =
      merkleDupRoot h leaves := by
  have htake := merkleRootOfPathHash_take_merkleDupPath h hi (Nat.clog 2 leaves.length) le_rfl
  rw [← length_merkleDupPath h leaves i, List.take_length, length_merkleDupPath] at htake
  rw [htake, merkleDupRoot_eq_headD, List.headD_eq_getD]
  have hlt : i < 2 ^ Nat.clog 2 leaves.length :=
    Nat.lt_of_lt_of_le hi (Nat.le_pow_clog (by decide : 1 < 2) leaves.length)
  rw [Nat.div_eq_of_lt hlt]

/-- **Tamper detection for the odd-duplicating Merkle tree (Section III.A & III.C)**: replacing
data block `D_i` with `leaf' ≠ D_i` while keeping the honest path `merkleDupPath h leaves i`
can match `merkleDupRoot h leaves` only if `h` admits a hash collision. -/
theorem exists_collision_of_merkleDupRoot_tampered (h : List Bool → List Bool)
    {leaves : List (List Bool)} {i : ℕ} (hi : i < leaves.length) {leaf' : List Bool}
    (hne : leaf' ≠ leaves.getD i [])
    (hroot : merkleRootOfPathHash h leaf' i (merkleDupPath h leaves i) =
      merkleDupRoot h leaves) :
    ∃ x₁ x₂, x₁ ≠ x₂ ∧ h x₁ = h x₂ := by
  have hhonest := merkleRootOfPathHash_merkleDupPath h hi
  exact exists_collision_of_merkleRootOfPathHash_eq h rfl hne (hroot.trans hhonest.symm)

end Papers.arxiv_2404_12093
