module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Kuznetsov, Anton Yezhov, Kateryna
   Kuznetsova, Oleksandr Domin, "Probabilistic Analysis and Empirical Validation of Patricia
   Tries in Ethereum State Management", arXiv:2408.14217, https://arxiv.org/abs/2408.14217.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Probabilistic Analysis of Ethereum Patricia Tries

This module defines the mathematical objects studied in Kuznetsov, Yezhov, Kuznetsova, and Domin,
*Probabilistic Analysis and Empirical Validation of Patricia Tries in Ethereum State Management*
(`arXiv:2408.14217`, Sections 3–6):

## Main definitions

- `Nibble`, `HexKey`, `EthAddress`: hexadecimal nibbles (`Fin 16`), fixed-length `L`-nibble keys,
  and 40-nibble (160-bit) Ethereum addresses (Sections 3.2.1, 4.1.1, 4.2.1).
- `sharesPrefix`, `listLcp`, `lcpPair`, `lcpInSet`, `lcpInFamily`, `hasPrefixMatch`: common-prefix
  predicates and longest common prefix lengths (Sections 4.2.4, 5.1.2, 5.2.3).
- `PatriciaTrie`, `IsValidMPT`, `PatriciaTrie.lookup`, `PatriciaTrie.keys`,
  `PatriciaTrie.pathNodes`, `PatriciaTrie.pathLength`, `PatriciaTrie.branchCount`,
  `PatriciaTrie.extensionCount`: Ethereum Modified Merkle Patricia Tries with all four node types
  (`null`, `leaf`, `extension`, `branch`) and path-length observables (Sections 3.1.1, 5.1.1).
- `addrPMF`, `ethAddrPMF`, `trieKeysPMF`, `ethTrieKeysPMF`: uniform i.i.d. address probability
  distributions built on Mathlib `PMF.uniformOfFintype` and `Cslib.Probability.PMF.iid`
  (Section 4).
- `paperPMF`, `paperCDF`, `repairedPaperCDF`, `paperFiniteExpectedPL`, `paperInfiniteExpectedPL`,
  `exactLcpCDF`, `exactLcpSurvival`, `exactLcpPlusOnePMF`, `exactExpectedLcpPlusOne`: closed-form
  path-length probability distributions and expectations from Sections 5.2, 5.3, and 6.1 alongside
  their repaired exact counterparts.
-/

public section

namespace Papers.arxiv_2408_14217

universe u

/-! ### Hexadecimal Nibbles and Ethereum Addresses (Sections 3.2.1, 4.1.1, 4.2.1) -/

/-- A single hexadecimal character (nibble) taking values in `{0, …, 15}` (Section 4.2.1). -/
abbrev Nibble : Type := Fin 16

/-- A fixed-length hexadecimal key consisting of `L` nibbles. -/
abbrev HexKey (L : ℕ) : Type := Fin L → Nibble

/-- An Ethereum address as a 40-character hexadecimal string (160 bits, Section 3.2.1). -/
abbrev EthAddress : Type := HexKey 40

/-- There are 16 hexadecimal nibbles. -/
theorem card_nibble : Fintype.card Nibble = 16 := by
  simp [Nibble]

/-- There are `16 ^ L` fixed-length `L`-nibble hexadecimal keys. -/
theorem card_hexKey (L : ℕ) : Fintype.card (HexKey L) = 16 ^ L := by
  simp [HexKey, Nibble]

/-! ### Prefix Sharing and Longest Common Prefix (Sections 4.2.4, 5.1.2, 5.2.3) -/

/-- Two `L`-nibble keys share a prefix of length `k` if their first `k` nibbles agree
(Section 4.2.4). -/
@[expose] def sharesPrefix {L : ℕ} (k : ℕ) (a b : HexKey L) : Prop :=
  ∀ i : Fin L, i.val < k → a i = b i

instance instDecidableSharesPrefix {L : ℕ} (k : ℕ) (a b : HexKey L) :
    Decidable (sharesPrefix k a b) :=
  inferInstanceAs (Decidable (∀ i : Fin L, i.val < k → a i = b i))

/-- Length of the longest common prefix of two lists of elements with decidable equality. -/
@[expose] def listLcp {α : Type*} [DecidableEq α] : List α → List α → ℕ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => if x = y then 1 + listLcp xs ys else 0

@[simp] theorem listLcp_nil_left {α : Type*} [DecidableEq α] (l : List α) :
    listLcp [] l = 0 := rfl

@[simp] theorem listLcp_nil_right {α : Type*} [DecidableEq α] (l : List α) :
    listLcp l [] = 0 := by
  cases l <;> rfl

@[simp] theorem listLcp_cons_cons {α : Type*} [DecidableEq α] (x y : α) (xs ys : List α) :
    listLcp (x :: xs) (y :: ys) = if x = y then 1 + listLcp xs ys else 0 := rfl

/-- Symmetry of `listLcp`. -/
theorem listLcp_symm {α : Type*} [DecidableEq α] :
    ∀ l₁ l₂ : List α, listLcp l₁ l₂ = listLcp l₂ l₁
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [listLcp_cons_cons]
    by_cases h : x = y
    · subst h
      simp [listLcp_symm xs ys]
    · have h' : y ≠ x := Ne.symm h
      simp [h, h']

/-- `listLcp` of a list with itself is its length. -/
@[simp] theorem listLcp_self {α : Type*} [DecidableEq α] :
    ∀ l : List α, listLcp l l = l.length
  | [] => rfl
  | x :: xs => by
    simp only [listLcp_cons_cons, ↓reduceIte, List.length_cons, listLcp_self xs]
    omega

/-- `listLcp` is bounded above by the length of its left argument. -/
theorem listLcp_le_length_left {α : Type*} [DecidableEq α] :
    ∀ l₁ l₂ : List α, listLcp l₁ l₂ ≤ l₁.length
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | x :: xs, y :: ys => by
    simp only [listLcp_cons_cons, List.length_cons]
    split_ifs
    · have := listLcp_le_length_left xs ys
      omega
    · omega

/-- `listLcp` is bounded above by the length of its right argument. -/
theorem listLcp_le_length_right {α : Type*} [DecidableEq α] (l₁ l₂ : List α) :
    listLcp l₁ l₂ ≤ l₂.length := by
  rw [listLcp_symm]
  exact listLcp_le_length_left l₂ l₁

/-- Prepending a common prefix `p` adds `p.length` to `listLcp`. -/
@[simp] theorem listLcp_append_left {α : Type*} [DecidableEq α] :
    ∀ (p l₁ l₂ : List α), listLcp (p ++ l₁) (p ++ l₂) = p.length + listLcp l₁ l₂
  | [], l₁, l₂ => by simp
  | x :: ps, l₁, l₂ => by
    simp only [List.cons_append, listLcp_cons_cons, ↓reduceIte, List.length_cons,
      listLcp_append_left ps l₁ l₂]
    omega

/-- `listLcp` equals the length of two equal-length lists iff the lists are equal. -/
theorem listLcp_eq_length_iff {α : Type*} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.length = l₂.length → (listLcp l₁ l₂ = l₁.length ↔ l₁ = l₂)
  | [], [], _ => by simp
  | x :: xs, y :: ys, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [listLcp_cons_cons, List.length_cons, List.cons.injEq]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, true_and]
      constructor
      · intro h
        exact (listLcp_eq_length_iff hlen).mp (by omega)
      · intro h
        have := (listLcp_eq_length_iff hlen).mpr h
        omega
    · simp only [hxy, ↓reduceIte, false_and, iff_false]
      omega

/-- Characterization of `k ≤ listLcp l₁ l₂` in terms of entrywise agreement on indices `< k`. -/
theorem le_listLcp_iff {α : Type*} [DecidableEq α] :
    ∀ {l₁ l₂ : List α} {k : ℕ}, k ≤ l₁.length → k ≤ l₂.length →
      (k ≤ listLcp l₁ l₂ ↔ ∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length),
        i < k → l₁[i]'h₁ = l₂[i]'h₂)
  | [], _, 0, _, _ => by simp
  | _ :: _, [], 0, _, _ => by simp
  | x :: xs, y :: ys, 0, _, _ => by simp
  | x :: xs, y :: ys, k + 1, h1, h2 => by
    simp only [List.length_cons] at h1 h2
    simp only [listLcp_cons_cons]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      have ih := le_listLcp_iff (l₁ := xs) (l₂ := ys) (k := k) (by omega) (by omega)
      constructor
      · intro hk i hi1 hi2 hik
        cases i with
        | zero => rfl
        | succ j =>
          exact ih.mp (by omega) j (by simpa using hi1) (by simpa using hi2) (by omega)
      · intro hall
        have hk : k ≤ listLcp xs ys := ih.mpr fun j hj1 hj2 hjk ↦
          hall (j + 1) (Nat.succ_lt_succ hj1) (Nat.succ_lt_succ hj2) (Nat.succ_lt_succ hjk)
        omega
    · simp only [hxy, ↓reduceIte]
      constructor
      · intro h
        omega
      · intro hall
        exact absurd (hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)) hxy

/-- Length of the longest common prefix (in nibbles) of two fixed-length keys `a` and `b`. -/
@[expose] def lcpPair {L : ℕ} (a b : HexKey L) : ℕ :=
  listLcp (List.ofFn a) (List.ofFn b)

/-- `lcpPair` is bounded above by the key length `L`. -/
theorem lcpPair_le {L : ℕ} (a b : HexKey L) : lcpPair a b ≤ L := by
  simpa [lcpPair, List.length_ofFn] using listLcp_le_length_left (List.ofFn a) (List.ofFn b)

/-- Symmetry of `lcpPair`. -/
theorem lcpPair_symm {L : ℕ} (a b : HexKey L) : lcpPair a b = lcpPair b a :=
  listLcp_symm (List.ofFn a) (List.ofFn b)

/-- `lcpPair` of a key with itself equals `L`. -/
@[simp] theorem lcpPair_self {L : ℕ} (a : HexKey L) : lcpPair a a = L := by
  simp [lcpPair]

/-- `lcpPair a b = L` if and only if `a = b`. -/
theorem lcpPair_eq_length_iff {L : ℕ} (a b : HexKey L) : lcpPair a b = L ↔ a = b := by
  have h := listLcp_eq_length_iff (l₁ := List.ofFn a) (l₂ := List.ofFn b) (by simp)
  simpa [lcpPair, List.ofFn_inj] using h

/-- For `k ≤ L`, `k ≤ lcpPair a b` holds if and only if `a` and `b` share a prefix of length `k`. -/
theorem le_lcpPair_iff {L : ℕ} {a b : HexKey L} {k : ℕ} (hk : k ≤ L) :
    k ≤ lcpPair a b ↔ sharesPrefix k a b := by
  have h := le_listLcp_iff (l₁ := List.ofFn a) (l₂ := List.ofFn b) (k := k)
    (by simpa using hk) (by simpa using hk)
  rw [lcpPair, h]
  constructor
  · intro hall i hi
    have hget := hall i.val (by simp [i.isLt]) (by simp [i.isLt]) hi
    simpa [List.getElem_ofFn] using hget
  · intro hsp i hi1 hi2 hik
    simp only [List.length_ofFn] at hi1
    have hget := hsp ⟨i, hi1⟩ hik
    simpa [List.getElem_ofFn] using hget

/-- Longest common prefix length of a list key `x` with any other key in a finite set `S`. -/
@[expose] def listLcpInSet (x : List Nibble) (S : Finset (List Nibble)) : ℕ :=
  (S.erase x).sup (listLcp x)

/-- Upper-bound characterization of `listLcpInSet`. -/
theorem listLcpInSet_eq_sup (x : List Nibble) (S : Finset (List Nibble)) :
    listLcpInSet x S = (S.erase x).sup (listLcp x) := by rfl

/-- Longest common prefix length `LCP(x, S)` of a fixed-length key `x` with any other key in `S`
(Section 5.1.2). -/
@[expose] def lcpInSet {L : ℕ} (x : HexKey L) (S : Finset (HexKey L)) : ℕ :=
  (S.erase x).sup (lcpPair x)

/-- `listLcpInSet` of `List.ofFn x` on `S.image List.ofFn` agrees with `lcpInSet x S`. -/
theorem listLcpInSet_image_ofFn {L : ℕ} (x : HexKey L) (S : Finset (HexKey L)) :
    listLcpInSet (List.ofFn x) (S.image List.ofFn) = lcpInSet x S := by
  have herase : (S.image List.ofFn).erase (List.ofFn x) = (S.erase x).image List.ofFn := by
    ext l
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hlx, a, ha, rfl⟩
      exact ⟨a, ⟨fun hax ↦ hlx (congrArg List.ofFn hax), ha⟩, rfl⟩
    · rintro ⟨a, ⟨hax, ha⟩, rfl⟩
      exact ⟨fun h ↦ hax (List.ofFn_injective h), a, ha, rfl⟩
  simp only [listLcpInSet, lcpInSet, herase, Finset.sup_image]
  rfl

/-- Event `E_k` from Section 5.2.3: key `i₀` shares its first `k` nibbles with at least one other
key `j ≠ i₀` in the family `keys : Fin N → HexKey L`. -/
@[expose] def hasPrefixMatch {N L : ℕ} (keys : Fin N → HexKey L) (i₀ : Fin N) (k : ℕ) : Prop :=
  ∃ j : Fin N, j ≠ i₀ ∧ sharesPrefix k (keys i₀) (keys j)

instance instDecidableHasPrefixMatch {N L : ℕ} (keys : Fin N → HexKey L) (i₀ : Fin N) (k : ℕ) :
    Decidable (hasPrefixMatch keys i₀ k) :=
  inferInstanceAs (Decidable (∃ j : Fin N, j ≠ i₀ ∧ sharesPrefix k (keys i₀) (keys j)))

/-- Longest common prefix length of key `i₀` with any other index `j ≠ i₀` in a key family
`keys : Fin N → HexKey L`. -/
@[expose] def lcpInFamily {N L : ℕ} (keys : Fin N → HexKey L) (i₀ : Fin N) : ℕ :=
  (Finset.univ.erase i₀).sup (fun j ↦ lcpPair (keys i₀) (keys j))

/-- For `2 ≤ N` and `k ≤ L`, `k ≤ lcpInFamily keys i₀` holds iff key `i₀` shares its first `k`
nibbles with some other key `j ≠ i₀`. -/
theorem le_lcpInFamily_iff {N L : ℕ} (hN : 2 ≤ N) (keys : Fin N → HexKey L) (i₀ : Fin N)
    {k : ℕ} (hk : k ≤ L) :
    k ≤ lcpInFamily keys i₀ ↔ hasPrefixMatch keys i₀ k := by
  have hne : (Finset.univ.erase i₀).Nonempty := by
    have hcard : 1 ≤ (Finset.univ.erase i₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
      omega
    exact Finset.card_pos.mp (by omega)
  cases k with
  | zero =>
    obtain ⟨j, hj⟩ := hne
    simp only [Nat.zero_le, true_iff, hasPrefixMatch, sharesPrefix, Nat.not_lt_zero,
      IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨j, (Finset.mem_erase.mp hj).1⟩
  | succ m =>
    constructor
    · intro hle
      obtain ⟨j, hj, hsup⟩ := Finset.exists_mem_eq_sup _ hne (fun j ↦ lcpPair (keys i₀) (keys j))
      refine ⟨j, (Finset.mem_erase.mp hj).1, (le_lcpPair_iff hk).mp ?_⟩
      simpa [lcpInFamily, hsup] using hle
    · rintro ⟨j, hji, hsp⟩
      have hjmem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      exact le_trans ((le_lcpPair_iff hk).mpr hsp)
        (Finset.le_sup (f := fun t ↦ lcpPair (keys i₀) (keys t)) hjmem)

/-- When `keys : Fin N → HexKey L` is injective, `lcpInFamily` agrees with `lcpInSet` on the image
key set. -/
theorem lcpInFamily_eq_lcpInSet {N L : ℕ} {keys : Fin N → HexKey L}
    (hinj : Function.Injective keys) (i₀ : Fin N) :
    lcpInFamily keys i₀ = lcpInSet (keys i₀) (Finset.univ.image keys) := by
  have herase :
      (Finset.univ.image keys).erase (keys i₀) = (Finset.univ.erase i₀).image keys := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, and_true, true_and]
    constructor
    · rintro ⟨hy, j, rfl⟩
      exact ⟨j, fun hji ↦ hy (congrArg keys hji), rfl⟩
    · rintro ⟨j, hji, rfl⟩
      exact ⟨fun h ↦ hji (hinj h), j, rfl⟩
  simp only [lcpInFamily, lcpInSet, herase, Finset.sup_image]
  rfl

/-! ### Ethereum Modified Merkle Patricia Tries (Sections 3.1.1 and 5.1.1) -/

/-- An Ethereum Modified Merkle Patricia Trie (MPT) over hexadecimal nibbles (`Fin 16`), comprising
all four node types of Section 3.1.1: `null`, `leaf`, `extension`, and 17-element `branch`
(16 nibble child slots plus an optional terminator value). -/
inductive PatriciaTrie (V : Type u) : Type u where
  /-- Empty (null) node. -/
  | null : PatriciaTrie V
  /-- Leaf node storing a remaining nibble suffix and its associated value. -/
  | leaf (suffix : List Nibble) (val : V) : PatriciaTrie V
  /-- Extension node compressing a shared nibble prefix into a single link to `child`. -/
  | extension (shared : List Nibble) (child : PatriciaTrie V) : PatriciaTrie V
  /-- Branch node with 16 hexadecimal child pointers and an optional terminator value. -/
  | branch (children : Nibble → PatriciaTrie V) (val : Option V) : PatriciaTrie V

/-- Canonical Ethereum MPT structural well-formedness for fixed-length `r`-nibble keys:
- `null` is valid at any remaining key length `r`;
- `leaf s v` has suffix length `r`;
- `extension p (.branch ch none)` has nonempty shared prefix `1 ≤ p.length ≤ r` pointing strictly
  to a valid `branch` node of remaining length `r - p.length`;
- `branch ch none` occurs only at `1 ≤ r`, stores no inline value (since fixed-length keys are
  prefix-free), has at least two distinct non-null children, and each child is valid at `r - 1`. -/
inductive IsValidMPT {V : Type u} : ℕ → PatriciaTrie V → Prop where
  | null (r : ℕ) : IsValidMPT r .null
  | leaf {r : ℕ} {s : List Nibble} (hs : s.length = r) (v : V) :
      IsValidMPT r (.leaf s v)
  | extension {r : ℕ} {p : List Nibble} {ch : Nibble → PatriciaTrie V}
      (hp_pos : 1 ≤ p.length) (hp_le : p.length ≤ r)
      (hchild : IsValidMPT (r - p.length) (.branch ch none)) :
      IsValidMPT r (.extension p (.branch ch none))
  | branch {r : ℕ} {ch : Nibble → PatriciaTrie V}
      (hr : 1 ≤ r)
      (hdeg : ∃ d₁ d₂ : Nibble, d₁ ≠ d₂ ∧ ch d₁ ≠ .null ∧ ch d₂ ≠ .null)
      (hch : ∀ d : Nibble, IsValidMPT (r - 1) (ch d)) :
      IsValidMPT r (.branch ch none)

/-- Lookup of a nibble key `k` in a `PatriciaTrie`. -/
def PatriciaTrie.lookup {V : Type u} : PatriciaTrie V → List Nibble → Option V
  | .null, _ => none
  | .leaf s v, k => if k = s then some v else none
  | .extension p child, k =>
      if p.isPrefixOf k then child.lookup (k.drop p.length) else none
  | .branch _ v, [] => v
  | .branch ch _, d :: rest => (ch d).lookup rest

@[simp] theorem PatriciaTrie.lookup_null {V : Type u} (k : List Nibble) :
    (PatriciaTrie.null : PatriciaTrie V).lookup k = none := by rfl

@[simp] theorem PatriciaTrie.lookup_leaf {V : Type u} (s : List Nibble) (v : V)
    (k : List Nibble) :
    (PatriciaTrie.leaf s v).lookup k = if k = s then some v else none := by rfl

@[simp] theorem PatriciaTrie.lookup_extension {V : Type u} (p : List Nibble)
    (child : PatriciaTrie V) (k : List Nibble) :
    (PatriciaTrie.extension p child).lookup k =
      if p.isPrefixOf k then child.lookup (k.drop p.length) else none := by rfl

@[simp] theorem PatriciaTrie.lookup_branch_nil {V : Type u} (ch : Nibble → PatriciaTrie V)
    (v : Option V) :
    (PatriciaTrie.branch ch v).lookup [] = v := by rfl

@[simp] theorem PatriciaTrie.lookup_branch_cons {V : Type u} (ch : Nibble → PatriciaTrie V)
    (v : Option V) (d : Nibble) (rest : List Nibble) :
    (PatriciaTrie.branch ch v).lookup (d :: rest) = (ch d).lookup rest := by rfl

/-- Finite set of all nibble keys stored in a `PatriciaTrie`. -/
def PatriciaTrie.keys {V : Type u} : PatriciaTrie V → Finset (List Nibble)
  | .null => ∅
  | .leaf s _ => {s}
  | .extension p child => child.keys.image (p ++ ·)
  | .branch ch v =>
      (Finset.univ.biUnion fun d : Nibble ↦ (ch d).keys.image (d :: ·)) ∪
        (if v.isSome then {[]} else ∅)

@[simp] theorem PatriciaTrie.keys_null {V : Type u} :
    (PatriciaTrie.null : PatriciaTrie V).keys = ∅ := by rfl

@[simp] theorem PatriciaTrie.keys_leaf {V : Type u} (s : List Nibble) (v : V) :
    (PatriciaTrie.leaf s v).keys = {s} := by rfl

@[simp] theorem PatriciaTrie.keys_extension {V : Type u} (p : List Nibble)
    (child : PatriciaTrie V) :
    (PatriciaTrie.extension p child).keys = child.keys.image (p ++ ·) := by rfl

@[simp] theorem PatriciaTrie.keys_branch_none {V : Type u} (ch : Nibble → PatriciaTrie V) :
    (PatriciaTrie.branch ch none).keys =
      Finset.univ.biUnion fun d : Nibble ↦ (ch d).keys.image (d :: ·) := by
  simp [PatriciaTrie.keys]

@[simp] theorem PatriciaTrie.keys_branch_some {V : Type u} (ch : Nibble → PatriciaTrie V)
    (x : V) :
    (PatriciaTrie.branch ch (some x)).keys =
      (Finset.univ.biUnion fun d : Nibble ↦ (ch d).keys.image (d :: ·)) ∪ {[]} := by
  simp [PatriciaTrie.keys]

/-- Sequence of trie nodes traversed from the root to the terminal node containing `k`, inclusive
of both root and leaf (Section 3.2.3 Merkle proof path and Section 5.1.1 `Path(root_T, leaf_k)`). -/
def PatriciaTrie.pathNodes {V : Type u} :
    PatriciaTrie V → List Nibble → Option (List (PatriciaTrie V))
  | .null, _ => none
  | .leaf s v, k => if k = s then some [.leaf s v] else none
  | .extension p child, k =>
      if p.isPrefixOf k then
        (child.pathNodes (k.drop p.length)).map (.extension p child :: ·)
      else none
  | .branch ch v, [] => if v.isSome then some [.branch ch v] else none
  | .branch ch v, d :: rest => ((ch d).pathNodes rest).map (.branch ch v :: ·)

@[simp] theorem PatriciaTrie.pathNodes_null {V : Type u} (k : List Nibble) :
    (PatriciaTrie.null : PatriciaTrie V).pathNodes k = none := by rfl

@[simp] theorem PatriciaTrie.pathNodes_leaf {V : Type u} (s : List Nibble) (v : V)
    (k : List Nibble) :
    (PatriciaTrie.leaf s v).pathNodes k = if k = s then some [.leaf s v] else none := by rfl

@[simp] theorem PatriciaTrie.pathNodes_extension {V : Type u} (p : List Nibble)
    (child : PatriciaTrie V) (k : List Nibble) :
    (PatriciaTrie.extension p child).pathNodes k =
      if p.isPrefixOf k then
        (child.pathNodes (k.drop p.length)).map (.extension p child :: ·)
      else none := by rfl

@[simp] theorem PatriciaTrie.pathNodes_branch_nil {V : Type u} (ch : Nibble → PatriciaTrie V)
    (v : Option V) :
    (PatriciaTrie.branch ch v).pathNodes [] =
      if v.isSome then some [.branch ch v] else none := by rfl

@[simp] theorem PatriciaTrie.pathNodes_branch_cons {V : Type u} (ch : Nibble → PatriciaTrie V)
    (v : Option V) (d : Nibble) (rest : List Nibble) :
    (PatriciaTrie.branch ch v).pathNodes (d :: rest) =
      ((ch d).pathNodes rest).map (.branch ch v :: ·) := by rfl

/-- Path length `PL(k, T)` (Section 5.1.1): number of nodes traversed from the root of `T` to the
leaf node containing `k`, inclusive of both the root and leaf nodes (`none` if `k` is absent). -/
@[expose] def PatriciaTrie.pathLength {V : Type u} (t : PatriciaTrie V) (k : List Nibble) :
    Option ℕ :=
  (t.pathNodes k).map List.length

/-- Path length equals the mapped length of `pathNodes`. -/
theorem PatriciaTrie.pathLength_eq_map_pathNodes {V : Type u} (t : PatriciaTrie V)
    (k : List Nibble) :
    t.pathLength k = (t.pathNodes k).map List.length := by rfl

@[simp] theorem PatriciaTrie.pathLength_null {V : Type u} (k : List Nibble) :
    (PatriciaTrie.null : PatriciaTrie V).pathLength k = none := by
  simp [PatriciaTrie.pathLength]

@[simp] theorem PatriciaTrie.pathLength_leaf {V : Type u} (s : List Nibble) (v : V)
    (k : List Nibble) :
    (PatriciaTrie.leaf s v).pathLength k = if k = s then some 1 else none := by
  by_cases h : k = s <;> simp [PatriciaTrie.pathLength, h]

@[simp] theorem PatriciaTrie.pathLength_extension {V : Type u} (p : List Nibble)
    (child : PatriciaTrie V) (k : List Nibble) :
    (PatriciaTrie.extension p child).pathLength k =
      if p.isPrefixOf k then (child.pathLength (k.drop p.length)).map (· + 1) else none := by
  by_cases h : p.isPrefixOf k = true
  · simp only [PatriciaTrie.pathLength, PatriciaTrie.pathNodes_extension, h, ↓reduceIte,
      Option.map_map]
    rfl
  · simp [PatriciaTrie.pathLength, h]

@[simp] theorem PatriciaTrie.pathLength_branch_nil {V : Type u} (ch : Nibble → PatriciaTrie V)
    (v : Option V) :
    (PatriciaTrie.branch ch v).pathLength [] = if v.isSome then some 1 else none := by
  cases v <;> simp [PatriciaTrie.pathLength]

@[simp] theorem PatriciaTrie.pathLength_branch_cons {V : Type u} (ch : Nibble → PatriciaTrie V)
    (v : Option V) (d : Nibble) (rest : List Nibble) :
    (PatriciaTrie.branch ch v).pathLength (d :: rest) = ((ch d).pathLength rest).map (· + 1) := by
  simp only [PatriciaTrie.pathLength, PatriciaTrie.pathNodes_branch_cons, Option.map_map]
  rfl

/-- Number of branch nodes traversed along the root-to-leaf path for `k` (`none` if absent). -/
def PatriciaTrie.branchCount {V : Type u} : PatriciaTrie V → List Nibble → Option ℕ
  | .null, _ => none
  | .leaf s _, k => if k = s then some 0 else none
  | .extension p child, k =>
      if p.isPrefixOf k then child.branchCount (k.drop p.length) else none
  | .branch _ v, [] => if v.isSome then some 0 else none
  | .branch ch _, d :: rest => ((ch d).branchCount rest).map (· + 1)

@[simp] theorem PatriciaTrie.branchCount_null {V : Type u} (k : List Nibble) :
    (PatriciaTrie.null : PatriciaTrie V).branchCount k = none := by rfl

@[simp] theorem PatriciaTrie.branchCount_leaf {V : Type u} (s : List Nibble) (v : V)
    (k : List Nibble) :
    (PatriciaTrie.leaf s v).branchCount k = if k = s then some 0 else none := by rfl

@[simp] theorem PatriciaTrie.branchCount_extension {V : Type u} (p : List Nibble)
    (child : PatriciaTrie V) (k : List Nibble) :
    (PatriciaTrie.extension p child).branchCount k =
      if p.isPrefixOf k then child.branchCount (k.drop p.length) else none := by rfl

@[simp] theorem PatriciaTrie.branchCount_branch_nil {V : Type u} (ch : Nibble → PatriciaTrie V)
    (v : Option V) :
    (PatriciaTrie.branch ch v).branchCount [] = if v.isSome then some 0 else none := by rfl

@[simp] theorem PatriciaTrie.branchCount_branch_cons {V : Type u} (ch : Nibble → PatriciaTrie V)
    (v : Option V) (d : Nibble) (rest : List Nibble) :
    (PatriciaTrie.branch ch v).branchCount (d :: rest) =
      ((ch d).branchCount rest).map (· + 1) := by rfl

/-- Number of extension nodes traversed along the root-to-leaf path for `k` (`none` if absent). -/
def PatriciaTrie.extensionCount {V : Type u} : PatriciaTrie V → List Nibble → Option ℕ
  | .null, _ => none
  | .leaf s _, k => if k = s then some 0 else none
  | .extension p child, k =>
      if p.isPrefixOf k then (child.extensionCount (k.drop p.length)).map (· + 1) else none
  | .branch _ v, [] => if v.isSome then some 0 else none
  | .branch ch _, d :: rest => (ch d).extensionCount rest

@[simp] theorem PatriciaTrie.extensionCount_null {V : Type u} (k : List Nibble) :
    (PatriciaTrie.null : PatriciaTrie V).extensionCount k = none := by rfl

@[simp] theorem PatriciaTrie.extensionCount_leaf {V : Type u} (s : List Nibble) (v : V)
    (k : List Nibble) :
    (PatriciaTrie.extensionCount (.leaf s v) k) = if k = s then some 0 else none := by rfl

@[simp] theorem PatriciaTrie.extensionCount_extension {V : Type u} (p : List Nibble)
    (child : PatriciaTrie V) (k : List Nibble) :
    (PatriciaTrie.extension p child).extensionCount k =
      if p.isPrefixOf k then (child.extensionCount (k.drop p.length)).map (· + 1) else none := by
  rfl

@[simp] theorem PatriciaTrie.extensionCount_branch_nil {V : Type u} (ch : Nibble → PatriciaTrie V)
    (v : Option V) :
    (PatriciaTrie.branch ch v).extensionCount [] = if v.isSome then some 0 else none := by rfl

@[simp] theorem PatriciaTrie.extensionCount_branch_cons {V : Type u} (ch : Nibble → PatriciaTrie V)
    (v : Option V) (d : Nibble) (rest : List Nibble) :
    (PatriciaTrie.branch ch v).extensionCount (d :: rest) = (ch d).extensionCount rest := by rfl

/-- Natural-valued path length `PL(k, T)`, returning `0` when `k ∉ T`. -/
@[expose] def PatriciaTrie.pathLengthNat {V : Type u} (t : PatriciaTrie V) (k : List Nibble) : ℕ :=
  (t.pathLength k).getD 0

/-- Natural-valued branch count along `k`'s path in `T`, returning `0` when `k ∉ T`. -/
@[expose] def PatriciaTrie.branchCountNat {V : Type u} (t : PatriciaTrie V) (k : List Nibble) : ℕ :=
  (t.branchCount k).getD 0

/-- `pathLengthNat` unwraps `pathLength` with default `0`. -/
theorem PatriciaTrie.pathLengthNat_eq_getD {V : Type u} (t : PatriciaTrie V) (k : List Nibble) :
    t.pathLengthNat k = (t.pathLength k).getD 0 := by rfl

@[simp] theorem PatriciaTrie.pathLengthNat_leaf_self {V : Type u} (s : List Nibble) (v : V) :
    (PatriciaTrie.leaf s v).pathLengthNat s = 1 := by
  simp [PatriciaTrie.pathLengthNat]

/-- Traversing an extension node increments `pathLengthNat` by `1` on any key stored in `child`. -/
theorem PatriciaTrie.pathLengthNat_extension_append {V : Type u} (p rest : List Nibble)
    {child : PatriciaTrie V} (h : (child.pathLength rest).isSome) :
    (PatriciaTrie.extension p child).pathLengthNat (p ++ rest) = child.pathLengthNat rest + 1 := by
  rcases Option.isSome_iff_exists.mp h with ⟨d, hd⟩
  have hpre : p.isPrefixOf (p ++ rest) = true := List.isPrefixOf_iff_prefix.mpr ⟨rest, rfl⟩
  simp [PatriciaTrie.pathLengthNat, hpre, hd]

/-- Traversing a branch node increments `pathLengthNat` by `1` on any key stored in `ch d`. -/
theorem PatriciaTrie.pathLengthNat_branch_cons {V : Type u} {ch : Nibble → PatriciaTrie V}
    {v : Option V} {d : Nibble} {rest : List Nibble} (h : ((ch d).pathLength rest).isSome) :
    (PatriciaTrie.branch ch v).pathLengthNat (d :: rest) = (ch d).pathLengthNat rest + 1 := by
  rcases Option.isSome_iff_exists.mp h with ⟨n, hn⟩
  simp [PatriciaTrie.pathLengthNat, hn]

@[simp] theorem PatriciaTrie.branchCountNat_leaf_self {V : Type u} (s : List Nibble) (v : V) :
    (PatriciaTrie.leaf s v).branchCountNat s = 0 := by
  simp [PatriciaTrie.branchCountNat]

/-- Traversing an extension node preserves `branchCountNat`. -/
theorem PatriciaTrie.branchCountNat_extension_append {V : Type u} (p rest : List Nibble)
    (child : PatriciaTrie V) :
    (PatriciaTrie.extension p child).branchCountNat (p ++ rest) = child.branchCountNat rest := by
  have hpre : p.isPrefixOf (p ++ rest) = true := List.isPrefixOf_iff_prefix.mpr ⟨rest, rfl⟩
  simp [PatriciaTrie.branchCountNat, hpre]

/-- Traversing a branch node increments `branchCountNat` by `1` on any key stored in `ch d`. -/
theorem PatriciaTrie.branchCountNat_branch_cons {V : Type u} {ch : Nibble → PatriciaTrie V}
    {v : Option V} {d : Nibble} {rest : List Nibble} (h : ((ch d).branchCount rest).isSome) :
    (PatriciaTrie.branch ch v).branchCountNat (d :: rest) = (ch d).branchCountNat rest + 1 := by
  rcases Option.isSome_iff_exists.mp h with ⟨b, hb⟩
  simp [PatriciaTrie.branchCountNat, hb]

/-! ### Uniform Address Probability Model (Section 4) -/

/-- Uniform probability mass function on `L`-nibble hexadecimal keys. -/
@[expose] noncomputable def addrPMF (L : ℕ) : PMF (HexKey L) :=
  Cslib.Probability.PMF.uniformOfFintype (HexKey L)

/-- `addrPMF L` is the uniform `PMF` on `HexKey L`. -/
theorem addrPMF_eq_uniform (L : ℕ) :
    addrPMF L = Cslib.Probability.PMF.uniformOfFintype (HexKey L) := by rfl

/-- Uniform probability mass function on 40-nibble (160-bit) Ethereum addresses (Section 4.1.3). -/
@[expose] noncomputable def ethAddrPMF : PMF EthAddress :=
  addrPMF 40

/-- `ethAddrPMF` is `addrPMF 40`. -/
theorem ethAddrPMF_eq_addrPMF : ethAddrPMF = addrPMF 40 := by rfl

/-- Probability mass function of `N` i.i.d. uniformly random `L`-nibble keys. -/
@[expose] noncomputable def trieKeysPMF (N L : ℕ) : PMF (Fin N → HexKey L) :=
  Cslib.Probability.PMF.iid (addrPMF L) N

/-- `trieKeysPMF N L` is the uniform distribution on `Fin N → HexKey L`. -/
theorem trieKeysPMF_eq_uniform (N L : ℕ) :
    trieKeysPMF N L = Cslib.Probability.PMF.uniformOfFintype (Fin N → HexKey L) := by
  simpa [trieKeysPMF, addrPMF] using
    Cslib.Probability.PMF.iid_uniformOfFintype (α := HexKey L) N

/-- Probability mass function of `N` i.i.d. uniformly random Ethereum addresses (Section 4.1). -/
@[expose] noncomputable def ethTrieKeysPMF (N : ℕ) : PMF (Fin N → EthAddress) :=
  trieKeysPMF N 40

/-- Collision event for `N` sampled values: two distinct indices yield the same address
(Section 4.1.4). -/
@[expose] def hasCollision {α : Type*} {N : ℕ} (f : Fin N → α) : Prop :=
  ¬ Function.Injective f

/-- Event `E_k` as a subset of key tuples `Fin N → HexKey L` (Section 5.2.3): the first `k`
nibbles of key `i₀` match at least one other key `j ≠ i₀`. -/
@[expose] def eventE (N L : ℕ) (i₀ : Fin N) (k : ℕ) : Set (Fin N → HexKey L) :=
  {keys | hasPrefixMatch keys i₀ k}

/-- Membership characterization of `eventE N L i₀ k`. -/
theorem mem_eventE_iff {N L : ℕ} {i₀ : Fin N} {k : ℕ} {keys : Fin N → HexKey L} :
    keys ∈ eventE N L i₀ k ↔ ∃ j : Fin N, j ≠ i₀ ∧ sharesPrefix k (keys i₀) (keys j) := by
  rfl

/-! ### Path-Length Probability Model Formulas (Sections 5.2, 5.3, and 6.1) -/

/-- The paper's closed-form path-length PMF formula (Sections 5.2.5, 5.3.1, and 6.1):
`P(PL = k) = (1 - (1/16)^k * (15/16))^N - (1 - (1/16)^(k-1) * (15/16))^N`. -/
@[expose] noncomputable def paperPMF (N k : ℕ) : ℝ :=
  (1 - (1 / 16 : ℝ) ^ k * (15 / 16)) ^ N - (1 - (1 / 16 : ℝ) ^ (k - 1) * (15 / 16)) ^ N

/-- Evaluation formula for `paperPMF`. -/
theorem paperPMF_val (N k : ℕ) :
    paperPMF N k =
      (1 - (1 / 16 : ℝ) ^ k * (15 / 16)) ^ N -
        (1 - (1 / 16 : ℝ) ^ (k - 1) * (15 / 16)) ^ N := by rfl

/-- The literal expression written as `F(k) = P(PL ≤ k)` in Section 6.1:
`1 - (1 - (1/16)^k * (15/16))^N`. As proved in `PathLengthProb.lean`, this expression is actually
strictly decreasing in `k` and equals the survival function `P(PL > k)`, not the CDF. -/
@[expose] noncomputable def paperCDF (N k : ℕ) : ℝ :=
  1 - (1 - (1 / 16 : ℝ) ^ k * (15 / 16)) ^ N

/-- Evaluation formula for `paperCDF`. -/
theorem paperCDF_val (N k : ℕ) :
    paperCDF N k = 1 - (1 - (1 / 16 : ℝ) ^ k * (15 / 16)) ^ N := by rfl

/-- Repaired monotone CDF associated with `paperPMF`:
`F_rep(N, k) = (1 - (1/16)^k * (15/16))^N`, satisfying
`F_rep(N, k) - F_rep(N, k - 1) = paperPMF N k` and `lim_{k → ∞} F_rep(N, k) = 1`. -/
@[expose] noncomputable def repairedPaperCDF (N k : ℕ) : ℝ :=
  (1 - (1 / 16 : ℝ) ^ k * (15 / 16)) ^ N

/-- Evaluation formula for `repairedPaperCDF`. -/
theorem repairedPaperCDF_val (N k : ℕ) :
    repairedPaperCDF N k = (1 - (1 / 16 : ℝ) ^ k * (15 / 16)) ^ N := by rfl

/-- The paper's finite-sum expected path length over `2 ≤ k ≤ 41` (Section 6.1). -/
@[expose] noncomputable def paperFiniteExpectedPL (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc (2 : ℕ) 41, (k : ℝ) * paperPMF N k

/-- Evaluation formula for `paperFiniteExpectedPL`. -/
theorem paperFiniteExpectedPL_val (N : ℕ) :
    paperFiniteExpectedPL N = ∑ k ∈ Finset.Icc (2 : ℕ) 41, (k : ℝ) * paperPMF N k := by rfl

/-- Unbounded-key-length expected path length for `paperPMF` summed over all `k ≥ 1`. -/
@[expose] noncomputable def paperInfiniteExpectedPL (N : ℕ) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * paperPMF N (k + 1)

/-- Evaluation formula for `paperInfiniteExpectedPL`. -/
theorem paperInfiniteExpectedPL_val (N : ℕ) :
    paperInfiniteExpectedPL N = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * paperPMF N (k + 1) := by rfl

/-- Exact CDF `P(LCP + 1 ≤ k) = (1 - (1/16)^k)^(N - 1)` for `N` i.i.d. uniform keys (with `k ≤ L`
or unbounded key length), repairing Section 5.2.4 and Section 6.1. -/
@[expose] noncomputable def exactLcpCDF (N k : ℕ) : ℝ :=
  (1 - (1 / 16 : ℝ) ^ k) ^ (N - 1)

/-- Evaluation formula for `exactLcpCDF`. -/
theorem exactLcpCDF_val (N k : ℕ) :
    exactLcpCDF N k = (1 - (1 / 16 : ℝ) ^ k) ^ (N - 1) := by rfl

/-- Exact survival function `P(E_k) = P(LCP ≥ k) = 1 - (1 - (1/16)^k)^(N - 1)` for `N` i.i.d.
uniform keys, repairing Section 5.2.4. -/
@[expose] noncomputable def exactLcpSurvival (N k : ℕ) : ℝ :=
  1 - exactLcpCDF N k

/-- Evaluation formula for `exactLcpSurvival`. -/
theorem exactLcpSurvival_val (N k : ℕ) :
    exactLcpSurvival N k = 1 - exactLcpCDF N k := by rfl

/-- Exact PMF `P(LCP + 1 = k) = (1 - (1/16)^k)^(N - 1) - (1 - (1/16)^(k-1))^(N - 1)` for `2 ≤ N`
and `1 ≤ k`, repairing Section 5.2.5. -/
@[expose] noncomputable def exactLcpPlusOnePMF (N k : ℕ) : ℝ :=
  exactLcpCDF N k - exactLcpCDF N (k - 1)

/-- Evaluation formula for `exactLcpPlusOnePMF`. -/
theorem exactLcpPlusOnePMF_val (N k : ℕ) :
    exactLcpPlusOnePMF N k = exactLcpCDF N k - exactLcpCDF N (k - 1) := by rfl

/-- Unbounded-key-length expected value `E[LCP_N + 1]` under the exact i.i.d. uniform model. -/
@[expose] noncomputable def exactExpectedLcpPlusOne (N : ℕ) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * exactLcpPlusOnePMF N (k + 1)

/-- Evaluation formula for `exactExpectedLcpPlusOne`. -/
theorem exactExpectedLcpPlusOne_val (N : ℕ) :
    exactExpectedLcpPlusOne N = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * exactLcpPlusOnePMF N (k + 1) := by rfl

/-- Unbounded-key-length expected value `E[LCP_N + 2]` (exact uncompressed 16-ary trie expected
path length) under the exact i.i.d. uniform model. -/
@[expose] noncomputable def exactExpectedLcpPlusTwo (N : ℕ) : ℝ :=
  ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * exactLcpPlusOnePMF N (k + 1)

/-- Evaluation formula for `exactExpectedLcpPlusTwo`. -/
theorem exactExpectedLcpPlusTwo_val (N : ℕ) :
    exactExpectedLcpPlusTwo N = ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * exactLcpPlusOnePMF N (k + 1) := by rfl

end Papers.arxiv_2408_14217
