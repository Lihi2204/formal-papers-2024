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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2408_14217.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Analysis of Ethereum Modified Merkle Patricia Tries (Sections 3 and 5.1)

This module develops the deterministic structural theory of Ethereum Modified Merkle Patricia
Tries (`PatriciaTrie`, `IsValidMPT`) from Sections 3 and 5.1 of Kuznetsov, Yezhov, Kuznetsova,
and Domin (`arXiv:2408.14217`), proved unconditionally under standard Lean axioms.

## Main results

- `mem_keys_iff_lookup_isSome`, `pathNodes_head`, `pathNodes_getLast_isLeaf`,
  `pathLength_eq_branchCount_add_extensionCount_add_one`: fundamental key-set, Merkle-path, and
  node-count identities (Sections 3.2.3, 5.1.1).
- `two_le_pathLength`, `pathLength_eq_two_of_root_divergence`, `pathLength_singleton`:
  minimum path length `PL_min(T) = 2` for `N ≥ 2` keys (Section 5.1.2).
- `pathLength_le_keyLength_add_one`, `eth_pathLength_le_41`, `exists_eth_pathLength_eq_41`:
  maximum path length `PL_max(T) ≤ 41` for 40-nibble Ethereum addresses and sharpness attainment
  (Section 5.1.2).
- `pathLength_le_listLcp_add_two`, `pathLength_ofFn_le_lcpInSet_add_two`,
  `pathLength_eq_listLcp_add_two_of_no_extension`: prefix bound `PL(k, T) ≤ LCP(k, T) + 2` and
  equality without extension compression (Section 5.1.2).
- `kraft_branchCount_le_one`, `log16_le_avg_branchCount`, `log16_add_one_le_avg_pathLength`:
  deterministic 16-ary Kraft inequality and Jensen lower bound
  `avg PL(T) ≥ log_16(|T|) + 1` for every nonempty valid Patricia trie.
- `exists_nondegenerate_eth_mpt`: unconditional non-degenerate witness for `IsValidMPT 40`.
-/

public section

namespace Papers.arxiv_2408_14217

universe u

/-! ### Key-Set, Lookup, and Path-Node Identities (Sections 3.2.3 and 5.1.1) -/

/-- A nibble key belongs to `t.keys` if and only if `t.lookup` finds a value for it. -/
theorem mem_keys_iff_lookup_isSome {V : Type u} :
    ∀ (t : PatriciaTrie V) (k : List Nibble), k ∈ t.keys ↔ (t.lookup k).isSome
  | .null, _ => by simp
  | .leaf s v, k => by
    simp only [PatriciaTrie.keys_leaf, Finset.mem_singleton, PatriciaTrie.lookup_leaf]
    by_cases h : k = s <;> simp [h]
  | .extension p child, k => by
    rw [PatriciaTrie.keys_extension, PatriciaTrie.lookup_extension, Finset.mem_image]
    constructor
    · rintro ⟨rest, hrest, rfl⟩
      have hpre : p.isPrefixOf (p ++ rest) = true := List.isPrefixOf_iff_prefix.mpr ⟨rest, rfl⟩
      simp only [hpre, ↓reduceIte, List.drop_left]
      exact (mem_keys_iff_lookup_isSome child rest).mp hrest
    · intro h
      by_cases hpre : p.isPrefixOf k = true
      · simp only [hpre, ↓reduceIte] at h
        refine ⟨k.drop p.length, (mem_keys_iff_lookup_isSome child _).mpr h, ?_⟩
        obtain ⟨rest, rfl⟩ := List.isPrefixOf_iff_prefix.mp hpre
        simp
      · simp [hpre] at h
  | .branch ch v, [] => by
    cases v with
    | none =>
      simp only [PatriciaTrie.keys_branch_none, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, PatriciaTrie.lookup_branch_nil, Option.isSome_none, Bool.false_eq_true,
        iff_false, not_exists, not_and]
      intro d rest _ hcons
      exact List.cons_ne_nil d rest hcons
    | some x =>
      simp [PatriciaTrie.keys_branch_some]
  | .branch ch v, d :: rest => by
    cases v with
    | none =>
      rw [PatriciaTrie.keys_branch_none, PatriciaTrie.lookup_branch_cons, Finset.mem_biUnion]
      constructor
      · rintro ⟨c, _, hc⟩
        rw [Finset.mem_image] at hc
        rcases hc with ⟨tail, htail, hcons⟩
        rcases List.cons.inj hcons with ⟨rfl, rfl⟩
        exact (mem_keys_iff_lookup_isSome (ch c) tail).mp htail
      · intro h
        exact ⟨d, Finset.mem_univ d,
          Finset.mem_image.mpr ⟨rest, (mem_keys_iff_lookup_isSome (ch d) rest).mpr h, rfl⟩⟩
    | some x =>
      rw [PatriciaTrie.keys_branch_some, PatriciaTrie.lookup_branch_cons, Finset.mem_union]
      have hnotnil : (d :: rest) ∉ ({[]} : Finset (List Nibble)) := by simp
      simp only [hnotnil, or_false, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨c, tail, htail, hcons⟩
        rcases List.cons.inj hcons with ⟨rfl, rfl⟩
        exact (mem_keys_iff_lookup_isSome (ch c) tail).mp htail
      · intro h
        exact ⟨d, rest, (mem_keys_iff_lookup_isSome (ch d) rest).mpr h, rfl⟩

/-- `t.pathNodes k` succeeds if and only if `t.lookup k` succeeds. -/
theorem pathNodes_isSome_iff_lookup_isSome {V : Type u} :
    ∀ (t : PatriciaTrie V) (k : List Nibble), (t.pathNodes k).isSome ↔ (t.lookup k).isSome
  | .null, _ => by simp
  | .leaf s v, k => by
    simp only [PatriciaTrie.pathNodes_leaf, PatriciaTrie.lookup_leaf]
    by_cases h : k = s <;> simp [h]
  | .extension p child, k => by
    simp only [PatriciaTrie.pathNodes_extension, PatriciaTrie.lookup_extension]
    by_cases h : p.isPrefixOf k = true
    · simp only [h, ↓reduceIte, Option.isSome_map]
      exact pathNodes_isSome_iff_lookup_isSome child (k.drop p.length)
    · simp [h]
  | .branch ch v, [] => by
    simp only [PatriciaTrie.pathNodes_branch_nil, PatriciaTrie.lookup_branch_nil]
    cases v <;> simp
  | .branch ch v, d :: rest => by
    simp only [PatriciaTrie.pathNodes_branch_cons, PatriciaTrie.lookup_branch_cons,
      Option.isSome_map]
    exact pathNodes_isSome_iff_lookup_isSome (ch d) rest

/-- `t.pathLength k` is `some _` if and only if `k ∈ t.keys`. -/
theorem pathLength_isSome_iff_mem_keys {V : Type u} (t : PatriciaTrie V) (k : List Nibble) :
    (t.pathLength k).isSome ↔ k ∈ t.keys := by
  rw [PatriciaTrie.pathLength_eq_map_pathNodes, Option.isSome_map,
    pathNodes_isSome_iff_lookup_isSome, ← mem_keys_iff_lookup_isSome]

/-- `t.branchCount k` is `some _` if and only if `k ∈ t.keys`. -/
theorem branchCount_isSome_iff_mem_keys {V : Type u} :
    ∀ (t : PatriciaTrie V) (k : List Nibble), (t.branchCount k).isSome ↔ k ∈ t.keys
  | .null, _ => by simp
  | .leaf s v, k => by
    simp only [PatriciaTrie.branchCount_leaf, PatriciaTrie.keys_leaf, Finset.mem_singleton]
    by_cases h : k = s <;> simp [h]
  | .extension p child, k => by
    rw [PatriciaTrie.branchCount_extension, mem_keys_iff_lookup_isSome,
      PatriciaTrie.lookup_extension]
    by_cases h : p.isPrefixOf k = true
    · simp only [h, ↓reduceIte]
      rw [branchCount_isSome_iff_mem_keys child, mem_keys_iff_lookup_isSome]
    · simp [h]
  | .branch ch v, [] => by
    rw [PatriciaTrie.branchCount_branch_nil, mem_keys_iff_lookup_isSome,
      PatriciaTrie.lookup_branch_nil]
    cases v <;> simp
  | .branch ch v, d :: rest => by
    rw [PatriciaTrie.branchCount_branch_cons, Option.isSome_map, mem_keys_iff_lookup_isSome,
      PatriciaTrie.lookup_branch_cons, ← mem_keys_iff_lookup_isSome]
    exact branchCount_isSome_iff_mem_keys (ch d) rest

/-- `t.extensionCount k` is `some _` if and only if `k ∈ t.keys`. -/
theorem extensionCount_isSome_iff_mem_keys {V : Type u} :
    ∀ (t : PatriciaTrie V) (k : List Nibble), (t.extensionCount k).isSome ↔ k ∈ t.keys
  | .null, _ => by simp
  | .leaf s v, k => by
    simp only [PatriciaTrie.extensionCount_leaf, PatriciaTrie.keys_leaf, Finset.mem_singleton]
    by_cases h : k = s <;> simp [h]
  | .extension p child, k => by
    rw [PatriciaTrie.extensionCount_extension, mem_keys_iff_lookup_isSome,
      PatriciaTrie.lookup_extension]
    by_cases h : p.isPrefixOf k = true
    · simp only [h, ↓reduceIte, Option.isSome_map]
      rw [extensionCount_isSome_iff_mem_keys child, mem_keys_iff_lookup_isSome]
    · simp [h]
  | .branch ch v, [] => by
    rw [PatriciaTrie.extensionCount_branch_nil, mem_keys_iff_lookup_isSome,
      PatriciaTrie.lookup_branch_nil]
    cases v <;> simp
  | .branch ch v, d :: rest => by
    rw [PatriciaTrie.extensionCount_branch_cons, mem_keys_iff_lookup_isSome,
      PatriciaTrie.lookup_branch_cons, ← mem_keys_iff_lookup_isSome]
    exact extensionCount_isSome_iff_mem_keys (ch d) rest

/-- Whenever `t.pathNodes k = some nodes`, the path begins at the root `t` (Section 5.1.1). -/
theorem pathNodes_head {V : Type u} :
    ∀ (t : PatriciaTrie V) (k : List Nibble) (nodes : List (PatriciaTrie V)),
      t.pathNodes k = some nodes → nodes.head? = some t
  | .null, _, _, h => by simp at h
  | .leaf s v, k, nodes, h => by
    simp only [PatriciaTrie.pathNodes_leaf] at h
    by_cases hk : k = s
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h
      subst h
      rfl
    · simp [hk] at h
  | .extension p child, k, nodes, h => by
    simp only [PatriciaTrie.pathNodes_extension] at h
    by_cases hpre : p.isPrefixOf k = true
    · simp only [hpre, ↓reduceIte] at h
      cases hopt : child.pathNodes (k.drop p.length) with
      | none => simp [hopt] at h
      | some rest =>
        simp only [hopt, Option.map_some, Option.some.injEq] at h
        subst h
        rfl
    · simp [hpre] at h
  | .branch ch v, [], nodes, h => by
    simp only [PatriciaTrie.pathNodes_branch_nil] at h
    by_cases hv : v.isSome = true
    · simp only [hv, ↓reduceIte, Option.some.injEq] at h
      subst h
      rfl
    · simp [hv] at h
  | .branch ch v, d :: rest, nodes, h => by
    simp only [PatriciaTrie.pathNodes_branch_cons] at h
    cases hopt : (ch d).pathNodes rest with
    | none => simp [hopt] at h
    | some tl =>
      simp only [hopt, Option.map_some, Option.some.injEq] at h
      subst h
      rfl

/-- In a valid fixed-length MPT, every root-to-key path ends at a leaf node (Section 5.1.1). -/
theorem pathNodes_getLast_isLeaf {V : Type u} {r : ℕ} {t : PatriciaTrie V}
    (ht : IsValidMPT r t) :
    ∀ {k : List Nibble} {nodes : List (PatriciaTrie V)},
      t.pathNodes k = some nodes → ∃ s v, nodes.getLast? = some (.leaf s v) := by
  induction ht with
  | null _ =>
    intro k nodes h
    simp at h
  | @leaf r s hs v =>
    intro k nodes h
    simp only [PatriciaTrie.pathNodes_leaf] at h
    by_cases hk : k = s
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨s, v, rfl⟩
    · simp [hk] at h
  | @extension r p ch hp_pos hp_le hchild ih =>
    intro k nodes h
    simp only [PatriciaTrie.pathNodes_extension] at h
    by_cases hpre : p.isPrefixOf k = true
    · simp only [hpre, ↓reduceIte] at h
      cases hopt : (PatriciaTrie.branch ch none).pathNodes (k.drop p.length) with
      | none => simp [hopt] at h
      | some tl =>
        simp only [hopt, Option.map_some, Option.some.injEq] at h
        subst h
        have hne : tl ≠ [] := by
          intro hnil
          subst hnil
          have := pathNodes_head _ _ [] hopt
          simp at this
        rw [List.getLast?_cons_of_ne_nil hne]
        exact ih hopt
    · simp [hpre] at h
  | @branch r ch hr hdeg hch ih =>
    intro k nodes h
    cases k with
    | nil => simp at h
    | cons d rest =>
      simp only [PatriciaTrie.pathNodes_branch_cons] at h
      cases hopt : (ch d).pathNodes rest with
      | none => simp [hopt] at h
      | some tl =>
        simp only [hopt, Option.map_some, Option.some.injEq] at h
        subst h
        have hne : tl ≠ [] := by
          intro hnil
          subst hnil
          have := pathNodes_head _ _ [] hopt
          simp at this
        rw [List.getLast?_cons_of_ne_nil hne]
        exact ih d hopt

/-- Every key stored in a valid `r`-nibble MPT has length `r`. -/
theorem length_eq_of_mem_keys {V : Type u} {r : ℕ} {t : PatriciaTrie V}
    (ht : IsValidMPT r t) : ∀ {k : List Nibble}, k ∈ t.keys → k.length = r := by
  induction ht with
  | null _ =>
    intro k hk
    simp at hk
  | @leaf _ s hs _ =>
    intro k hk
    simp only [PatriciaTrie.keys_leaf, Finset.mem_singleton] at hk
    subst hk
    exact hs
  | @extension r p ch hp_pos hp_le hchild ih =>
    intro k hk
    simp only [PatriciaTrie.keys_extension, Finset.mem_image] at hk
    rcases hk with ⟨rest, hrest, rfl⟩
    have hlen := ih hrest
    simp only [List.length_append, hlen]
    omega
  | @branch r ch hr hdeg hch ih =>
    intro k hk
    simp only [PatriciaTrie.keys_branch_none, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at hk
    rcases hk with ⟨d, rest, hrest, rfl⟩
    have hlen := ih d hrest
    simp only [List.length_cons, hlen]
    omega

private theorem mem_keys_branch_none_exists {V : Type u} {ch : Nibble → PatriciaTrie V}
    {k : List Nibble} (hk : k ∈ (PatriciaTrie.branch ch none).keys) :
    ∃ d rest, rest ∈ (ch d).keys ∧ k = d :: rest := by
  simp only [PatriciaTrie.keys_branch_none, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image] at hk
  rcases hk with ⟨d, rest, hrest, rfl⟩
  exact ⟨d, rest, hrest, rfl⟩

/-- Exact decomposition `PL(k, T) = branchCount(k, T) + extensionCount(k, T) + 1` for every key
stored in a valid MPT. -/
theorem pathLength_eq_branchCount_add_extensionCount_add_one {V : Type u} {r : ℕ}
    {t : PatriciaTrie V} (ht : IsValidMPT r t) :
    ∀ {k : List Nibble}, k ∈ t.keys →
      t.pathLengthNat k = t.branchCountNat k + (t.extensionCount k).getD 0 + 1 := by
  induction ht with
  | null _ =>
    intro k hk
    simp at hk
  | @leaf _ s hs v =>
    intro k hk
    simp only [PatriciaTrie.keys_leaf, Finset.mem_singleton] at hk
    subst hk
    simp
  | @extension r p ch hp_pos hp_le hchild ih =>
    intro k hk
    rw [PatriciaTrie.keys_extension, Finset.mem_image] at hk
    rcases hk with ⟨rest, hrest, rfl⟩
    have hpre : p.isPrefixOf (p ++ rest) = true := List.isPrefixOf_iff_prefix.mpr ⟨rest, rfl⟩
    have hpl := (pathLength_isSome_iff_mem_keys (.branch ch none) rest).mpr hrest
    have hec := (extensionCount_isSome_iff_mem_keys (.branch ch none) rest).mpr hrest
    rcases Option.isSome_iff_exists.mp hec with ⟨e, he⟩
    have hih := ih hrest
    rw [he, Option.getD_some] at hih
    rw [PatriciaTrie.pathLengthNat_extension_append p rest hpl,
      PatriciaTrie.branchCountNat_extension_append p rest (.branch ch none),
      PatriciaTrie.extensionCount_extension]
    simp only [hpre, ↓reduceIte, List.drop_left, he, Option.map_some, Option.getD_some]
    omega
  | @branch r ch hr hdeg hch ih =>
    intro k hk
    rcases mem_keys_branch_none_exists hk with ⟨d, rest, hrest, rfl⟩
    have hpl := (pathLength_isSome_iff_mem_keys (ch d) rest).mpr hrest
    have hbc := (branchCount_isSome_iff_mem_keys (ch d) rest).mpr hrest
    have hih := ih d hrest
    rw [PatriciaTrie.pathLengthNat_branch_cons hpl,
      PatriciaTrie.branchCountNat_branch_cons hbc,
      PatriciaTrie.extensionCount_branch_cons]
    omega

/-- For every key in a valid MPT, `branchCount + 1 ≤ pathLength`. -/
theorem branchCount_add_one_le_pathLength {V : Type u} {r : ℕ} {t : PatriciaTrie V}
    (ht : IsValidMPT r t) {k : List Nibble} (hk : k ∈ t.keys) :
    t.branchCountNat k + 1 ≤ t.pathLengthNat k := by
  have h := pathLength_eq_branchCount_add_extensionCount_add_one ht hk
  omega

/-- Every non-null valid MPT stores at least one key. -/
theorem keys_nonempty_of_ne_null {V : Type u} {r : ℕ} {t : PatriciaTrie V}
    (ht : IsValidMPT r t) (hne : t ≠ .null) : t.keys.Nonempty := by
  induction ht with
  | null _ => exact absurd rfl hne
  | @leaf _ s _ _ => exact ⟨s, by simp⟩
  | @extension _ p _ _ _ _ ih =>
    obtain ⟨rest, hrest⟩ := ih (by simp)
    exact ⟨p ++ rest, by rw [PatriciaTrie.keys_extension]; exact Finset.mem_image_of_mem _ hrest⟩
  | @branch _ _ _ hdeg _ ih =>
    rcases hdeg with ⟨d₁, _, _, hd₁, _⟩
    obtain ⟨rest, hrest⟩ := ih d₁ hd₁
    refine ⟨d₁ :: rest, ?_⟩
    rw [PatriciaTrie.keys_branch_none]
    exact Finset.mem_biUnion.mpr ⟨d₁, Finset.mem_univ d₁, Finset.mem_image_of_mem _ hrest⟩

/-- Every valid branch node stores at least two distinct keys. -/
theorem two_le_card_keys_of_branch {V : Type u} {r : ℕ} {ch : Nibble → PatriciaTrie V}
    (ht : IsValidMPT r (.branch ch none)) :
    2 ≤ (PatriciaTrie.branch ch none).keys.card := by
  cases ht with
  | branch _ hdeg hch =>
    rcases hdeg with ⟨d₁, d₂, hne, hd₁, hd₂⟩
    obtain ⟨k₁, hk₁⟩ := keys_nonempty_of_ne_null (hch d₁) hd₁
    obtain ⟨k₂, hk₂⟩ := keys_nonempty_of_ne_null (hch d₂) hd₂
    have hm₁ : d₁ :: k₁ ∈ (PatriciaTrie.branch ch none).keys := by
      rw [PatriciaTrie.keys_branch_none]
      exact Finset.mem_biUnion.mpr ⟨d₁, Finset.mem_univ d₁, Finset.mem_image_of_mem _ hk₁⟩
    have hm₂ : d₂ :: k₂ ∈ (PatriciaTrie.branch ch none).keys := by
      rw [PatriciaTrie.keys_branch_none]
      exact Finset.mem_biUnion.mpr ⟨d₂, Finset.mem_univ d₂, Finset.mem_image_of_mem _ hk₂⟩
    have hdiff : d₁ :: k₁ ≠ d₂ :: k₂ := fun h ↦ hne (List.cons.inj h).1
    have hsub : ({d₁ :: k₁, d₂ :: k₂} : Finset (List Nibble)) ⊆
        (PatriciaTrie.branch ch none).keys := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hm₁
      · exact hm₂
    have hcard : ({d₁ :: k₁, d₂ :: k₂} : Finset (List Nibble)).card = 2 :=
      Finset.card_pair hdiff
    calc 2 = ({d₁ :: k₁, d₂ :: k₂} : Finset (List Nibble)).card := hcard.symm
      _ ≤ (PatriciaTrie.branch ch none).keys.card := Finset.card_le_card hsub

/-- Every valid extension node stores at least two distinct keys. -/
theorem two_le_card_keys_of_extension {V : Type u} {r : ℕ} {p : List Nibble}
    {ch : Nibble → PatriciaTrie V}
    (ht : IsValidMPT r (.extension p (.branch ch none))) :
    2 ≤ (PatriciaTrie.extension p (.branch ch none)).keys.card := by
  cases ht with
  | extension _ _ hchild =>
    rw [PatriciaTrie.keys_extension,
      Finset.card_image_of_injective _ (List.append_right_injective p)]
    exact two_le_card_keys_of_branch hchild

/-! ### Section 5.1.2: Minimum, Maximum, and Prefix-Length Path Bounds -/

/-- For a single-key trie (`leaf`), the path length is `1` (root equals leaf). -/
theorem pathLength_singleton {V : Type u} (s : List Nibble) (v : V) :
    (PatriciaTrie.leaf s v).pathLength s = some 1 := by
  simp

/-- Minimum path length (Section 5.1.2): in any valid MPT storing `≥ 2` keys,
every stored key has path length at least `2`. -/
theorem two_le_pathLength {V : Type u} {r : ℕ} {t : PatriciaTrie V} (ht : IsValidMPT r t)
    (hcard : 2 ≤ t.keys.card) {k : List Nibble} (hk : k ∈ t.keys) :
    2 ≤ t.pathLengthNat k := by
  cases ht with
  | null _ => simp at hk
  | leaf _ _ => simp at hcard
  | @extension _ p ch hp_pos hp_le hchild =>
    rw [PatriciaTrie.keys_extension, Finset.mem_image] at hk
    rcases hk with ⟨rest, hrest, rfl⟩
    have hsub : 2 ≤ (PatriciaTrie.branch ch none).pathLengthNat rest :=
      two_le_pathLength hchild (two_le_card_keys_of_branch hchild) hrest
    have hpl := (pathLength_isSome_iff_mem_keys (.branch ch none) rest).mpr hrest
    rw [PatriciaTrie.pathLengthNat_extension_append p rest hpl]
    omega
  | @branch _ ch hr hdeg hch =>
    rcases mem_keys_branch_none_exists hk with ⟨d, rest, hrest, rfl⟩
    have hpl := (pathLength_isSome_iff_mem_keys (ch d) rest).mpr hrest
    have hpos : 1 ≤ (ch d).pathLengthNat rest := by
      have hge := branchCount_add_one_le_pathLength (hch d) hrest
      omega
    rw [PatriciaTrie.pathLengthNat_branch_cons hpl]
    omega

/-- Attainment of `PL_min(T) = 2` (Section 5.1.2): when the root is a branch node
and a key diverges from all others at the root (`ch d = leaf s v`), its path length is `2`. -/
theorem pathLength_eq_two_of_root_divergence {V : Type u} (ch : Nibble → PatriciaTrie V)
    (d : Nibble) (s : List Nibble) (v : V) (hd : ch d = .leaf s v) :
    (PatriciaTrie.branch ch none).pathLength (d :: s) = some 2 := by
  simp [hd]

/-- Maximum path length bound (Section 5.1.2): in any valid `r`-nibble MPT, every stored key has
path length at most `r + 1`. -/
theorem pathLength_le_keyLength_add_one {V : Type u} {r : ℕ} {t : PatriciaTrie V}
    (ht : IsValidMPT r t) :
    ∀ {k : List Nibble}, k ∈ t.keys → t.pathLengthNat k ≤ r + 1 := by
  induction ht with
  | null _ =>
    intro k hk
    simp at hk
  | leaf _ _ =>
    intro k hk
    simp only [PatriciaTrie.keys_leaf, Finset.mem_singleton] at hk
    subst hk
    simp
  | @extension r p ch hp_pos hp_le hchild ih =>
    intro k hk
    rw [PatriciaTrie.keys_extension, Finset.mem_image] at hk
    rcases hk with ⟨rest, hrest, rfl⟩
    have hpl := (pathLength_isSome_iff_mem_keys (.branch ch none) rest).mpr hrest
    have hih := ih hrest
    rw [PatriciaTrie.pathLengthNat_extension_append p rest hpl]
    omega
  | @branch r ch hr hdeg hch ih =>
    intro k hk
    rcases mem_keys_branch_none_exists hk with ⟨d, rest, hrest, rfl⟩
    have hpl := (pathLength_isSome_iff_mem_keys (ch d) rest).mpr hrest
    have hih := ih d hrest
    rw [PatriciaTrie.pathLengthNat_branch_cons hpl]
    omega

/-- Specialization to 40-nibble Ethereum addresses (Section 5.1.2):
`PL_max(T) ≤ 41`. -/
theorem eth_pathLength_le_41 {V : Type u} {t : PatriciaTrie V} (ht : IsValidMPT 40 t)
    {k : List Nibble} (hk : k ∈ t.keys) :
    t.pathLengthNat k ≤ 41 :=
  pathLength_le_keyLength_add_one ht hk

private def maxDepthComb : (r : ℕ) → PatriciaTrie Unit
  | 0 => .leaf [] ()
  | r + 1 =>
    .branch (fun d ↦
      if d = 0 then maxDepthComb r
      else if d = 1 then .leaf (List.replicate r 0) ()
      else .null) none

private theorem maxDepthComb_isValid : ∀ r : ℕ, IsValidMPT r (maxDepthComb r)
  | 0 => IsValidMPT.leaf (r := 0) (s := []) rfl ()
  | r + 1 => by
    refine IsValidMPT.branch (by omega) ?_ ?_
    · refine ⟨0, 1, by decide, ?_, by simp⟩
      cases r <;> simp [maxDepthComb]
    · intro d
      by_cases h0 : d = 0
      · subst h0
        simpa [maxDepthComb] using maxDepthComb_isValid r
      · by_cases h1 : d = 1
        · subst h1
          simpa [maxDepthComb] using
            IsValidMPT.leaf (List.length_replicate (n := r) (a := (0 : Nibble))) ()
        · simpa [maxDepthComb, h0, h1] using IsValidMPT.null r

private theorem maxDepthComb_pathLength :
    ∀ r : ℕ, (maxDepthComb r).pathLength (List.replicate r 0) = some (r + 1)
  | 0 => by simp [maxDepthComb]
  | r + 1 => by
    have ih := maxDepthComb_pathLength r
    simp [maxDepthComb, List.replicate_succ, ih]

/-- Sharpness of the maximum path length bound (Section 5.1.2): there exists a
valid 40-nibble Ethereum MPT containing a key whose path length equals `41`. -/
theorem exists_eth_pathLength_eq_41 :
    ∃ (t : PatriciaTrie Unit) (k : List Nibble),
      IsValidMPT 40 t ∧ k ∈ t.keys ∧ t.pathLength k = some 41 := by
  refine ⟨maxDepthComb 40, List.replicate 40 0, maxDepthComb_isValid 40, ?_,
    maxDepthComb_pathLength 40⟩
  rw [← pathLength_isSome_iff_mem_keys, maxDepthComb_pathLength 40]
  rfl

private theorem listLcpInSet_image_append (p rest : List Nibble) (S : Finset (List Nibble))
    (hne : (S.erase rest).Nonempty) :
    listLcpInSet (p ++ rest) (S.image (p ++ ·)) = p.length + listLcpInSet rest S := by
  have herase :
      (S.image (p ++ ·)).erase (p ++ rest) = (S.erase rest).image (p ++ ·) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hxne, y, hy, rfl⟩
      exact ⟨y, ⟨fun h ↦ hxne (congrArg (p ++ ·) h), hy⟩, rfl⟩
    · rintro ⟨y, ⟨hyne, hy⟩, rfl⟩
      exact ⟨fun h ↦ hyne (List.append_right_injective p h), y, hy, rfl⟩
  simp only [listLcpInSet_eq_sup, herase, Finset.sup_image]
  have hfn : (listLcp (p ++ rest) ∘ (p ++ ·)) = fun y ↦ p.length + listLcp rest y := by
    funext y
    exact listLcp_append_left p rest y
  rw [hfn]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun y hy ↦ ?_
    exact Nat.add_le_add_left (Finset.le_sup (f := listLcp rest) hy) p.length
  · obtain ⟨y, hy, hsup⟩ := Finset.exists_mem_eq_sup _ hne (listLcp rest)
    rw [hsup]
    exact Finset.le_sup (f := fun z ↦ p.length + listLcp rest z) hy

private theorem listLcpInSet_branch_of_sub_nonempty {V : Type u}
    (ch : Nibble → PatriciaTrie V) (d : Nibble) (rest : List Nibble)
    (hne : ((ch d).keys.erase rest).Nonempty) :
    listLcpInSet (d :: rest) (PatriciaTrie.branch ch none).keys =
      1 + listLcpInSet rest (ch d).keys := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun y hy ↦ ?_
    rw [Finset.mem_erase, PatriciaTrie.keys_branch_none, Finset.mem_biUnion] at hy
    rcases hy with ⟨hyne, c, _, hcy⟩
    rw [Finset.mem_image] at hcy
    rcases hcy with ⟨tail, htail, rfl⟩
    by_cases hcd : c = d
    · subst hcd
      have htailne : tail ≠ rest := fun h ↦ hyne (congrArg (c :: ·) h)
      have hmem : tail ∈ (ch c).keys.erase rest := Finset.mem_erase.mpr ⟨htailne, htail⟩
      simp only [listLcp_cons_cons, ↓reduceIte]
      exact Nat.add_le_add_left (Finset.le_sup (f := listLcp rest) hmem) 1
    · have hdc : d ≠ c := Ne.symm hcd
      simp only [listLcp_cons_cons, hdc, ↓reduceIte]
      exact Nat.zero_le _
  · obtain ⟨y, hy, hsup⟩ := Finset.exists_mem_eq_sup _ hne (listLcp rest)
    rw [listLcpInSet_eq_sup, hsup]
    have hyne : y ≠ rest := (Finset.mem_erase.mp hy).1
    have hymem : y ∈ (ch d).keys := (Finset.mem_erase.mp hy).2
    have hmem : d :: y ∈ (PatriciaTrie.branch ch none).keys.erase (d :: rest) := by
      rw [Finset.mem_erase, PatriciaTrie.keys_branch_none, Finset.mem_biUnion]
      exact ⟨fun h ↦ hyne (List.cons.inj h).2, d, Finset.mem_univ d,
        Finset.mem_image_of_mem _ hymem⟩
    have hle : listLcp (d :: rest) (d :: y) ≤
        listLcpInSet (d :: rest) (PatriciaTrie.branch ch none).keys :=
      Finset.le_sup (f := listLcp (d :: rest)) hmem
    simp only [listLcp_cons_cons, ↓reduceIte] at hle
    exact hle

/-- Fundamental prefix-path bound (Section 5.1.2): for every valid MPT `t` and
every stored key `k ∈ t.keys`, `PL(k, t) ≤ LCP(k, t) + 2`. -/
theorem pathLength_le_listLcp_add_two {V : Type u} {r : ℕ} {t : PatriciaTrie V}
    (ht : IsValidMPT r t) :
    ∀ {k : List Nibble}, k ∈ t.keys → t.pathLengthNat k ≤ listLcpInSet k t.keys + 2 := by
  induction ht with
  | null _ =>
    intro k hk
    simp at hk
  | leaf _ _ =>
    intro k hk
    simp only [PatriciaTrie.keys_leaf, Finset.mem_singleton] at hk
    subst hk
    simp
  | @extension r p ch hp_pos hp_le hchild ih =>
    intro k hk
    rw [PatriciaTrie.keys_extension, Finset.mem_image] at hk
    rcases hk with ⟨rest, hrest, rfl⟩
    have hcard : 2 ≤ (PatriciaTrie.branch ch none).keys.card := two_le_card_keys_of_branch hchild
    have hne : ((PatriciaTrie.branch ch none).keys.erase rest).Nonempty := by
      have hc : 1 ≤ ((PatriciaTrie.branch ch none).keys.erase rest).card := by
        rw [Finset.card_erase_of_mem hrest]
        omega
      exact Finset.card_pos.mp (by omega)
    have hlcp : listLcpInSet (p ++ rest) (PatriciaTrie.extension p (.branch ch none)).keys =
        p.length + listLcpInSet rest (PatriciaTrie.branch ch none).keys := by
      rw [PatriciaTrie.keys_extension]
      exact listLcpInSet_image_append p rest _ hne
    have hpl := (pathLength_isSome_iff_mem_keys (.branch ch none) rest).mpr hrest
    have hih := ih hrest
    rw [PatriciaTrie.pathLengthNat_extension_append p rest hpl, hlcp]
    omega
  | @branch r ch hr hdeg hch ih =>
    intro k hk
    rcases mem_keys_branch_none_exists hk with ⟨d, rest, hrest, rfl⟩
    have hpl := (pathLength_isSome_iff_mem_keys (ch d) rest).mpr hrest
    by_cases hsub : ((ch d).keys.erase rest).Nonempty
    · have hlcp := listLcpInSet_branch_of_sub_nonempty ch d rest hsub
      have hih := ih d hrest
      rw [PatriciaTrie.pathLengthNat_branch_cons hpl, hlcp]
      omega
    · have hempty : (ch d).keys.erase rest = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsub
      have hcard1 : (ch d).keys.card = 1 := by
        have h1 : (ch d).keys.card - 1 = 0 := by
          rw [← Finset.card_erase_of_mem hrest, hempty, Finset.card_empty]
        have hpos : 1 ≤ (ch d).keys.card := Finset.card_pos.mpr ⟨rest, hrest⟩
        omega
      have hleaf : ∃ s v, ch d = .leaf s v := by
        cases hchd : ch d with
        | null =>
          rw [hchd] at hrest
          simp at hrest
        | leaf s v => exact ⟨s, v, rfl⟩
        | extension p child =>
          have hval := hch d
          rw [hchd] at hval hcard1
          cases hval with
          | extension hp_pos hp_le hcb =>
            have h2 := two_le_card_keys_of_extension (IsValidMPT.extension hp_pos hp_le hcb)
            omega
        | branch ch' v =>
          have hval := hch d
          rw [hchd] at hval hcard1
          cases hval with
          | branch hr' hdeg' hch' =>
            have h2 := two_le_card_keys_of_branch (IsValidMPT.branch hr' hdeg' hch')
            omega
      rcases hleaf with ⟨s, v, hchd⟩
      have hrs : rest = s := by
        rw [hchd] at hrest
        simpa using hrest
      subst hrs
      rw [PatriciaTrie.pathLengthNat_branch_cons hpl, hchd, PatriciaTrie.pathLengthNat_leaf_self]
      omega

/-- `HexKey L` form of `pathLength_le_listLcp_add_two` (Section 5.1.2). -/
theorem pathLength_ofFn_le_lcpInSet_add_two {L : ℕ} {V : Type u} {t : PatriciaTrie V}
    (ht : IsValidMPT L t) {S : Finset (HexKey L)} (hkeys : t.keys = S.image List.ofFn)
    {x : HexKey L} (hx : x ∈ S) :
    t.pathLengthNat (List.ofFn x) ≤ lcpInSet x S + 2 := by
  have hmem : List.ofFn x ∈ t.keys := by
    rw [hkeys]
    exact Finset.mem_image_of_mem _ hx
  have h := pathLength_le_listLcp_add_two ht hmem
  rw [hkeys, listLcpInSet_image_ofFn] at h
  exact h

/-- Equality condition in Section 5.1.2: if a valid MPT stores `≥ 2` keys and no
extension node lies on `k`'s path (`t.extensionCount k = some 0`), so every nibble of `k`'s
longest common prefix is represented by its own branch node, then `PL(k, t) = LCP(k, t) + 2`. -/
theorem pathLength_eq_listLcp_add_two_of_no_extension {V : Type u} {r : ℕ} {t : PatriciaTrie V}
    (ht : IsValidMPT r t) :
    2 ≤ t.keys.card → ∀ {k : List Nibble},
      k ∈ t.keys → t.extensionCount k = some 0 → t.pathLengthNat k = listLcpInSet k t.keys + 2 := by
  induction ht with
  | null _ =>
    intro _ k hk
    simp at hk
  | leaf _ _ =>
    intro hcard
    simp at hcard
  | @extension r p ch hp_pos hp_le hchild _ =>
    intro _ k hk hext
    rw [PatriciaTrie.keys_extension, Finset.mem_image] at hk
    rcases hk with ⟨rest, hrest, rfl⟩
    have hpre : p.isPrefixOf (p ++ rest) = true := List.isPrefixOf_iff_prefix.mpr ⟨rest, rfl⟩
    simp only [PatriciaTrie.extensionCount_extension, hpre, ↓reduceIte, List.drop_left] at hext
    cases hopt : (PatriciaTrie.branch ch none).extensionCount rest with
    | none => simp [hopt] at hext
    | some e =>
      simp only [hopt, Option.map_some, Option.some.injEq] at hext
      omega
  | @branch r ch hr hdeg hch ih =>
    intro _ k hk hext
    rcases mem_keys_branch_none_exists hk with ⟨d, rest, hrest, rfl⟩
    rw [PatriciaTrie.extensionCount_branch_cons] at hext
    have hpl := (pathLength_isSome_iff_mem_keys (ch d) rest).mpr hrest
    by_cases hsub : ((ch d).keys.erase rest).Nonempty
    · have hlcp := listLcpInSet_branch_of_sub_nonempty ch d rest hsub
      have hcard_d : 2 ≤ (ch d).keys.card := by
        obtain ⟨y, hy⟩ := hsub
        have hpos : 1 ≤ ((ch d).keys.erase rest).card := Finset.card_pos.mpr ⟨y, hy⟩
        rw [Finset.card_erase_of_mem hrest] at hpos
        omega
      have hih := ih d hcard_d hrest hext
      rw [PatriciaTrie.pathLengthNat_branch_cons hpl, hlcp, hih]
      omega
    · have hempty : (ch d).keys.erase rest = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsub
      have hcard1 : (ch d).keys.card = 1 := by
        have h1 : (ch d).keys.card - 1 = 0 := by
          rw [← Finset.card_erase_of_mem hrest, hempty, Finset.card_empty]
        have hpos : 1 ≤ (ch d).keys.card := Finset.card_pos.mpr ⟨rest, hrest⟩
        omega
      have hleaf : ∃ s v, ch d = .leaf s v := by
        cases hchd : ch d with
        | null =>
          rw [hchd] at hrest
          simp at hrest
        | leaf s v => exact ⟨s, v, rfl⟩
        | extension p child =>
          have hval := hch d
          rw [hchd] at hval hcard1
          cases hval with
          | extension hp_pos hp_le hcb =>
            have h2 := two_le_card_keys_of_extension (IsValidMPT.extension hp_pos hp_le hcb)
            omega
        | branch ch' v =>
          have hval := hch d
          rw [hchd] at hval hcard1
          cases hval with
          | branch hr' hdeg' hch' =>
            have h2 := two_le_card_keys_of_branch (IsValidMPT.branch hr' hdeg' hch')
            omega
      rcases hleaf with ⟨s, v, hchd⟩
      have hrs : rest = s := by
        rw [hchd] at hrest
        simpa using hrest
      subst hrs
      have hlcp0 : listLcpInSet (d :: rest) (PatriciaTrie.branch ch none).keys = 0 := by
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun y hy ↦ ?_)
        rw [Finset.mem_erase, PatriciaTrie.keys_branch_none, Finset.mem_biUnion] at hy
        rcases hy with ⟨hyne, c, _, hcy⟩
        rw [Finset.mem_image] at hcy
        rcases hcy with ⟨tail, htail, rfl⟩
        by_cases hcd : c = d
        · subst hcd
          rw [hchd] at htail
          simp only [PatriciaTrie.keys_leaf, Finset.mem_singleton] at htail
          subst htail
          exact absurd rfl hyne
        · have hdc : d ≠ c := Ne.symm hcd
          simp [listLcp_cons_cons, hdc]
      rw [hlcp0, PatriciaTrie.pathLengthNat_branch_cons hpl, hchd,
        PatriciaTrie.pathLengthNat_leaf_self]

/-! ### Deterministic Kraft Inequality and Average Path Length Lower Bound -/

/-- Deterministic 16-ary Kraft inequality on branch counts for every valid MPT:
`∑_{k ∈ T} (1 / 16)^(branchCount(k, T)) ≤ 1`. -/
theorem kraft_branchCount_le_one {V : Type u} {r : ℕ} {t : PatriciaTrie V}
    (ht : IsValidMPT r t) :
    ∑ k ∈ t.keys, ((16 : ℝ)⁻¹) ^ (t.branchCountNat k) ≤ 1 := by
  induction ht with
  | null _ => simp
  | leaf _ _ =>
    simp
  | @extension r p ch hp_pos hp_le hchild ih =>
    rw [PatriciaTrie.keys_extension,
      Finset.sum_image (f := fun k ↦ ((16 : ℝ)⁻¹) ^
        (PatriciaTrie.extension p (.branch ch none)).branchCountNat k)
        (fun _ _ _ _ h ↦ List.append_right_injective p h)]
    have heq :
        ∑ rest ∈ (PatriciaTrie.branch ch none).keys,
          ((16 : ℝ)⁻¹) ^
            (PatriciaTrie.extension p (.branch ch none)).branchCountNat (p ++ rest) =
        ∑ rest ∈ (PatriciaTrie.branch ch none).keys,
          ((16 : ℝ)⁻¹) ^ (PatriciaTrie.branch ch none).branchCountNat rest := by
      refine Finset.sum_congr rfl fun rest _ ↦ ?_
      rw [PatriciaTrie.branchCountNat_extension_append]
    rw [heq]
    exact ih
  | @branch r ch hr hdeg hch ih =>
    rw [PatriciaTrie.keys_branch_none]
    have hdisj :
        Set.PairwiseDisjoint (Finset.univ : Finset Nibble)
          (fun d ↦ (ch d).keys.image (d :: ·)) := by
      intro d₁ _ d₂ _ hne
      change Disjoint ((ch d₁).keys.image (d₁ :: ·)) ((ch d₂).keys.image (d₂ :: ·))
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      rw [Finset.mem_image] at hk₁ hk₂
      rcases hk₁ with ⟨_, _, rfl⟩
      rcases hk₂ with ⟨_, _, hcons⟩
      exact hne (List.cons.inj hcons).1.symm
    rw [Finset.sum_biUnion hdisj]
    have hterm : ∀ d : Nibble,
        ∑ k ∈ (ch d).keys.image (d :: ·),
          ((16 : ℝ)⁻¹) ^ (PatriciaTrie.branch ch none).branchCountNat k =
        (16 : ℝ)⁻¹ * ∑ rest ∈ (ch d).keys, ((16 : ℝ)⁻¹) ^ (ch d).branchCountNat rest := by
      intro d
      rw [Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2), Finset.mul_sum]
      refine Finset.sum_congr rfl fun rest hrest ↦ ?_
      have hbc := (branchCount_isSome_iff_mem_keys (ch d) rest).mpr hrest
      rw [PatriciaTrie.branchCountNat_branch_cons hbc, pow_succ']
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    have hsum_le :
        ∑ d : Nibble, ∑ rest ∈ (ch d).keys, ((16 : ℝ)⁻¹) ^ (ch d).branchCountNat rest ≤ 16 := by
      calc ∑ d : Nibble, ∑ rest ∈ (ch d).keys, ((16 : ℝ)⁻¹) ^ (ch d).branchCountNat rest
          ≤ ∑ _d : Nibble, (1 : ℝ) := Finset.sum_le_sum fun d _ ↦ ih d
        _ = 16 := by
            rw [Finset.sum_const, Finset.card_univ, card_nibble]
            norm_num
    nlinarith

/-- Deterministic Jensen / Kraft lower bound on average branch count:
for every nonempty valid MPT `t`, the average number of branch nodes per key is at least
`log_16(|t.keys|)`. -/
theorem log16_le_avg_branchCount {V : Type u} {r : ℕ} {t : PatriciaTrie V}
    (ht : IsValidMPT r t) (hne : t.keys.Nonempty) :
    Real.logb 16 (t.keys.card : ℝ) ≤
      (∑ k ∈ t.keys, (t.branchCountNat k : ℝ)) / (t.keys.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (t.keys.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hlog16_pos : (0 : ℝ) < Real.log 16 := Real.log_pos (by norm_num)
  have hjensen :
      Real.exp (∑ k ∈ t.keys, ((t.keys.card : ℝ)⁻¹) *
          (-(t.branchCountNat k : ℝ) * Real.log 16)) ≤
        ∑ k ∈ t.keys, ((t.keys.card : ℝ)⁻¹) *
          Real.exp (-(t.branchCountNat k : ℝ) * Real.log 16) := by
    have h := convexOn_exp.map_sum_le (t := t.keys)
      (w := fun _ ↦ (t.keys.card : ℝ)⁻¹)
      (p := fun k ↦ -(t.branchCountNat k : ℝ) * Real.log 16)
      (fun _ _ ↦ by positivity)
      (by simp [ne_of_gt hcard_pos])
      (fun _ _ ↦ Set.mem_univ _)
    simpa [smul_eq_mul] using h
  have hexp_eq : ∀ k ∈ t.keys,
      Real.exp (-(t.branchCountNat k : ℝ) * Real.log 16) =
        ((16 : ℝ)⁻¹) ^ (t.branchCountNat k) := by
    intro k _
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), inv_pow]
  have hrhs :
      ∑ k ∈ t.keys, ((t.keys.card : ℝ)⁻¹) *
          Real.exp (-(t.branchCountNat k : ℝ) * Real.log 16) ≤
        Real.exp (-Real.log (t.keys.card : ℝ)) := by
    calc ∑ k ∈ t.keys, ((t.keys.card : ℝ)⁻¹) *
            Real.exp (-(t.branchCountNat k : ℝ) * Real.log 16)
        = (t.keys.card : ℝ)⁻¹ * ∑ k ∈ t.keys, ((16 : ℝ)⁻¹) ^ (t.branchCountNat k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk ↦ by rw [hexp_eq k hk]
      _ ≤ (t.keys.card : ℝ)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left (kraft_branchCount_le_one ht) (by positivity)
      _ = Real.exp (-Real.log (t.keys.card : ℝ)) := by
            rw [mul_one, Real.exp_neg, Real.exp_log hcard_pos]
  have hle_exp :
      Real.exp (∑ k ∈ t.keys, ((t.keys.card : ℝ)⁻¹) *
          (-(t.branchCountNat k : ℝ) * Real.log 16)) ≤
        Real.exp (-Real.log (t.keys.card : ℝ)) :=
    le_trans hjensen hrhs
  have hle_arg :
      ∑ k ∈ t.keys, ((t.keys.card : ℝ)⁻¹) *
          (-(t.branchCountNat k : ℝ) * Real.log 16) ≤
        -Real.log (t.keys.card : ℝ) :=
    Real.exp_le_exp.mp hle_exp
  have hlhs_simp :
      ∑ k ∈ t.keys, ((t.keys.card : ℝ)⁻¹) *
          (-(t.branchCountNat k : ℝ) * Real.log 16) =
        -((∑ k ∈ t.keys, (t.branchCountNat k : ℝ)) / (t.keys.card : ℝ)) * Real.log 16 := by
    rw [← Finset.mul_sum]
    have hsum_neg :
        ∑ k ∈ t.keys, (-(t.branchCountNat k : ℝ) * Real.log 16) =
          -(∑ k ∈ t.keys, (t.branchCountNat k : ℝ)) * Real.log 16 := by
      rw [← Finset.sum_mul, Finset.sum_neg_distrib]
    rw [hsum_neg]
    ring
  rw [hlhs_simp] at hle_arg
  rw [Real.logb, div_le_iff₀ hlog16_pos]
  linarith

/-- Deterministic universal lower bound on average path length: for every nonempty valid MPT `t`,
the average path length over all keys in `t` is at least `log_16(|t.keys|) + 1`. -/
theorem log16_add_one_le_avg_pathLength {V : Type u} {r : ℕ} {t : PatriciaTrie V}
    (ht : IsValidMPT r t) (hne : t.keys.Nonempty) :
    Real.logb 16 (t.keys.card : ℝ) + 1 ≤
      (∑ k ∈ t.keys, (t.pathLengthNat k : ℝ)) / (t.keys.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (t.keys.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hbase := log16_le_avg_branchCount ht hne
  have hsum_ge :
      (∑ k ∈ t.keys, (t.branchCountNat k : ℝ)) + (t.keys.card : ℝ) ≤
        ∑ k ∈ t.keys, (t.pathLengthNat k : ℝ) := by
    calc (∑ k ∈ t.keys, (t.branchCountNat k : ℝ)) + (t.keys.card : ℝ)
        = ∑ k ∈ t.keys, ((t.branchCountNat k : ℝ) + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ k ∈ t.keys, (t.pathLengthNat k : ℝ) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            exact_mod_cast branchCount_add_one_le_pathLength ht hk
  have hdiv :
      (∑ k ∈ t.keys, (t.branchCountNat k : ℝ)) / (t.keys.card : ℝ) + 1 ≤
        (∑ k ∈ t.keys, (t.pathLengthNat k : ℝ)) / (t.keys.card : ℝ) := by
    rw [div_add_one (ne_of_gt hcard_pos)]
    exact div_le_div_of_nonneg_right hsum_ge (le_of_lt hcard_pos)
  linarith

/-! ### Unconditional Non-Degenerate Witness for `IsValidMPT` -/

/-- Non-degenerate witness showing `IsValidMPT 40` is inhabited by a genuine compressed Ethereum
MPT containing both an extension node and a branch node (3 keys with shared prefix and root
divergence). -/
theorem exists_nondegenerate_eth_mpt :
    ∃ (t : PatriciaTrie ℕ) (k₁ k₂ k₃ : List Nibble),
      IsValidMPT 40 t ∧
      k₁ ≠ k₂ ∧ k₁ ≠ k₃ ∧ k₂ ≠ k₃ ∧
      t.keys = {k₁, k₂, k₃} ∧
      t.pathLength k₁ = some 2 ∧
      t.pathLength k₂ = some 4 ∧
      t.pathLength k₃ = some 4 := by
  let k₁ : List Nibble := (0 : Nibble) :: List.replicate 39 (0 : Nibble)
  let k₂ : List Nibble := (1 : Nibble) :: (2 : Nibble) :: (3 : Nibble) ::
    (0 : Nibble) :: List.replicate 36 (0 : Nibble)
  let k₃ : List Nibble := (1 : Nibble) :: (2 : Nibble) :: (3 : Nibble) ::
    (1 : Nibble) :: List.replicate 36 (0 : Nibble)
  let subBranch : PatriciaTrie ℕ :=
    .branch (fun d ↦
      if d = 0 then .leaf (List.replicate 36 0) 2
      else if d = 1 then .leaf (List.replicate 36 0) 3
      else .null) none
  let extNode : PatriciaTrie ℕ := .extension [(2 : Nibble), (3 : Nibble)] subBranch
  let root : PatriciaTrie ℕ :=
    .branch (fun d ↦
      if d = 0 then .leaf (List.replicate 39 0) 1
      else if d = 1 then extNode
      else .null) none
  have hsub : IsValidMPT 37 subBranch := by
    refine IsValidMPT.branch (by omega) ⟨0, 1, by decide, by simp, by simp⟩ (fun d ↦ ?_)
    by_cases h0 : d = 0
    · subst h0; exact IsValidMPT.leaf (by simp) 2
    · by_cases h1 : d = 1
      · subst h1; exact IsValidMPT.leaf (by simp) 3
      · simpa [h0, h1] using IsValidMPT.null 36
  have hext : IsValidMPT 39 extNode :=
    IsValidMPT.extension (by simp) (by simp) hsub
  have hroot : IsValidMPT 40 root := by
    refine IsValidMPT.branch (by omega) ⟨0, 1, by decide, by simp, by simp [extNode]⟩ (fun d ↦ ?_)
    by_cases h0 : d = 0
    · subst h0; exact IsValidMPT.leaf (by simp) 1
    · by_cases h1 : d = 1
      · subst h1; simpa [h0] using hext
      · simpa [h0, h1] using IsValidMPT.null 39
  have hkeys : root.keys = {k₁, k₂, k₃} := by
    ext k
    rw [mem_keys_iff_lookup_isSome]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      cases k with
      | nil => simp [root] at h
      | cons d rest =>
        simp only [root, PatriciaTrie.lookup_branch_cons] at h
        by_cases h0 : d = 0
        · subst h0
          simp only [↓reduceIte, PatriciaTrie.lookup_leaf] at h
          by_cases hrest : rest = List.replicate 39 0
          · subst hrest
            exact Or.inl rfl
          · simp only [hrest, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at h
        · by_cases h1 : d = 1
          · subst h1
            simp only [h0, ↓reduceIte, extNode, PatriciaTrie.lookup_extension] at h
            by_cases hpre : [(2 : Nibble), (3 : Nibble)].isPrefixOf rest = true
            · simp only [hpre, ↓reduceIte] at h
              obtain ⟨tail, rfl⟩ := List.isPrefixOf_iff_prefix.mp hpre
              have hdrop : ([(2 : Nibble), (3 : Nibble)] ++ tail).drop 2 = tail := rfl
              rw [show [(2 : Nibble), (3 : Nibble)].length = 2 from rfl, hdrop] at h
              cases tail with
              | nil => simp [subBranch] at h
              | cons c tl =>
                simp only [subBranch, PatriciaTrie.lookup_branch_cons] at h
                by_cases hc0 : c = 0
                · subst hc0
                  simp only [↓reduceIte, PatriciaTrie.lookup_leaf] at h
                  by_cases htl : tl = List.replicate 36 0
                  · subst htl
                    exact Or.inr (Or.inl rfl)
                  · simp only [htl, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at h
                · by_cases hc1 : c = 1
                  · subst hc1
                    simp only [hc0, ↓reduceIte, PatriciaTrie.lookup_leaf] at h
                    by_cases htl : tl = List.replicate 36 0
                    · subst htl
                      exact Or.inr (Or.inr rfl)
                    · simp only [htl, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at h
                  · simp [hc0, hc1] at h
            · simp [hpre] at h
          · simp [h0, h1] at h
    · rintro (rfl | rfl | rfl)
      · simp [root, k₁]
      · simp [root, extNode, subBranch, k₂, List.isPrefixOf]
      · simp [root, extNode, subBranch, k₃, List.isPrefixOf]
  refine ⟨root, k₁, k₂, k₃, hroot, by decide, by decide, by decide, hkeys, ?_, ?_, ?_⟩
  · simp [root, k₁]
  · simp [root, extNode, subBranch, k₂, List.isPrefixOf]
  · simp [root, extNode, subBranch, k₃, List.isPrefixOf]

end Papers.arxiv_2408_14217
