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

public import Papers.arxiv_2408_14217.PatriciaTrie

import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Canonical Ethereum MPT Construction and 2-Key Compression Characterization

This module constructs the canonical compressed Ethereum Modified Merkle Patricia Trie from any
finite set of fixed-length hexadecimal keys (`buildMPTAux`, `buildKeyTrie`, `buildMPT`), proves
well-formedness (`IsValidMPT`), exact key-set and lookup semantics, and proves the exact 2-key
path-length characterization (`PL ∈ {2, 3}` regardless of longest common prefix length), used in
`PathLengthProb.lean` and `Asymptotics.lean`.

## Main definitions

- `buildMPTAux`: structural bottom-up canonical MPT constructor with automatic extension merging.
- `buildKeyTrie`, `buildMPT`: `HexKey L` front-ends for `buildMPTAux`.

## Main results

- `buildMPTAux_isValid`, `keys_buildMPTAux`, `lookup_buildMPTAux`: validity and lookup semantics.
- `buildKeyTrie_isValid`, `keys_buildKeyTrie`, `lookup_buildKeyTrie`, `buildMPT_isValid`,
  `keys_buildMPT`, `lookup_buildMPT`: `HexKey L` specializations.
- `buildMPTAux_pair_pathLength`, `buildKeyTrie_pair_pathLength_le_three`: exact path length `2`
  or `3` on every 2-key compressed MPT, illustrating extension-node compression vs `LCP + 2`.
-/

public section

namespace Papers.arxiv_2408_14217

universe u

private def prependExtension {V : Type u} (d : Nibble) : PatriciaTrie V → PatriciaTrie V
  | .extension p child => .extension (d :: p) child
  | t => .extension [d] t

/-- Canonical bottom-up construction of a compressed Ethereum MPT for a finite set `S` of
`r`-nibble keys with value map `val`. Automatically merges consecutive shared nibbles into
maximal extension nodes. -/
noncomputable def buildMPTAux {V : Type u} :
    (r : ℕ) → Finset (List Nibble) → (List Nibble → V) → PatriciaTrie V
  | r, S, val =>
    if h0 : S = ∅ then .null
    else if h1 : S.card = 1 then
      let s := (Finset.card_eq_one.mp h1).choose
      .leaf s (val s)
    else
      match r with
      | 0 => .null
      | r' + 1 =>
        let _ := h0
        if hcommon : ∃ d : Nibble, ∀ k ∈ S, k.head? = some d then
          let d := hcommon.choose
          prependExtension d (buildMPTAux r' (S.image List.tail) (fun rest ↦ val (d :: rest)))
        else
          .branch (fun d ↦
            buildMPTAux r' ((S.filter fun k ↦ k.head? = some d).image List.tail)
              (fun rest ↦ val (d :: rest))) none

/-- Canonical key-only Ethereum MPT (`V = Unit`) for any finite set of fixed-length `L`-nibble
keys. -/
@[expose] noncomputable def buildKeyTrie {L : ℕ} (S : Finset (HexKey L)) : PatriciaTrie Unit :=
  buildMPTAux L (S.image List.ofFn) (fun _ ↦ ())

/-- Canonical Ethereum MPT with values for any finite set of fixed-length `L`-nibble keys. -/
@[expose] noncomputable def buildMPT {L : ℕ} {V : Type u} (S : Finset (HexKey L))
    (val : List Nibble → V) : PatriciaTrie V :=
  buildMPTAux L (S.image List.ofFn) val

private theorem tail_injOn_of_head {d : Nibble} {S : Finset (List Nibble)}
    (hS : ∀ k ∈ S, k.head? = some d) :
    Set.InjOn List.tail (S : Set (List Nibble)) := by
  intro k₁ hk₁ k₂ hk₂ htail
  have h1 := hS k₁ hk₁
  have h2 := hS k₂ hk₂
  cases k₁ with
  | nil => simp at h1
  | cons a₁ t₁ =>
    cases k₂ with
    | nil => simp at h2
    | cons a₂ t₂ =>
      simp only [List.head?_cons, Option.some.injEq] at h1 h2
      simp only [List.tail_cons] at htail
      subst h1; subst h2; subst htail
      rfl

private theorem card_ge_two_no_zero_len {S : Finset (List Nibble)}
    (hlen : ∀ k ∈ S, k.length = 0) (h2 : 2 ≤ S.card) : False := by
  have hsub : S ⊆ {[]} := by
    intro k hk
    have := List.eq_nil_of_length_eq_zero (hlen k hk)
    simpa using this
  have hc := Finset.card_le_card hsub
  simp at hc
  omega

private theorem buildMPTAux_empty {V : Type u} (r : ℕ) (val : List Nibble → V) :
    buildMPTAux r ∅ val = .null := by
  rw [buildMPTAux]
  simp only [↓reduceDIte]

private theorem buildMPTAux_card_one {V : Type u} (r : ℕ) {S : Finset (List Nibble)}
    (h0 : S ≠ ∅) (h1 : S.card = 1) (val : List Nibble → V) :
    buildMPTAux r S val =
      .leaf (Finset.card_eq_one.mp h1).choose (val (Finset.card_eq_one.mp h1).choose) := by
  rw [buildMPTAux]
  simp only [h0, h1, ↓reduceDIte]

private theorem buildMPTAux_succ_common {V : Type u} (r' : ℕ) {S : Finset (List Nibble)}
    (h0 : S ≠ ∅) (h1 : S.card ≠ 1) (hcommon : ∃ d : Nibble, ∀ k ∈ S, k.head? = some d)
    (val : List Nibble → V) :
    buildMPTAux (r' + 1) S val =
      prependExtension hcommon.choose
        (buildMPTAux r' (S.image List.tail) (fun rest ↦ val (hcommon.choose :: rest))) := by
  rw [buildMPTAux]
  simp only [h0, h1, hcommon, ↓reduceDIte]

private theorem buildMPTAux_succ_split {V : Type u} (r' : ℕ) {S : Finset (List Nibble)}
    (h0 : S ≠ ∅) (h1 : S.card ≠ 1) (hcommon : ¬ ∃ d : Nibble, ∀ k ∈ S, k.head? = some d)
    (val : List Nibble → V) :
    buildMPTAux (r' + 1) S val =
      .branch (fun d ↦
        buildMPTAux r' ((S.filter fun k ↦ k.head? = some d).image List.tail)
          (fun rest ↦ val (d :: rest))) none := by
  rw [buildMPTAux]
  simp only [h0, h1, hcommon, ↓reduceDIte]

/-- Combined structural correctness of `buildMPTAux`: well-formedness (`IsValidMPT`), exact key
set, exact lookup values, and branch/extension shape for `2 ≤ S.card`. -/
private theorem buildMPTAux_spec {V : Type u} :
    ∀ (r : ℕ) (S : Finset (List Nibble)) (val : List Nibble → V),
      (∀ k ∈ S, k.length = r) →
      IsValidMPT r (buildMPTAux r S val) ∧
      (buildMPTAux r S val).keys = S ∧
      (∀ k, (buildMPTAux r S val).lookup k = if k ∈ S then some (val k) else none) ∧
      (2 ≤ S.card →
        (∃ p ch, buildMPTAux r S val = .extension p (.branch ch none)) ∨
        (∃ ch, buildMPTAux r S val = .branch ch none))
  | r, S, val, hlen => by
    by_cases h0 : S = ∅
    · subst h0
      rw [buildMPTAux_empty]
      refine ⟨IsValidMPT.null r, PatriciaTrie.keys_null, fun _ ↦ by simp, fun h2 ↦ by simp at h2⟩
    · by_cases h1 : S.card = 1
      · have hs_spec : S = {(Finset.card_eq_one.mp h1).choose} :=
          (Finset.card_eq_one.mp h1).choose_spec
        rw [buildMPTAux_card_one r h0 h1 val]
        generalize (Finset.card_eq_one.mp h1).choose = s at hs_spec ⊢
        have hslen : s.length = r := hlen s (by rw [hs_spec]; exact Finset.mem_singleton_self s)
        refine ⟨IsValidMPT.leaf hslen (val s), ?_, fun k ↦ ?_, fun h2 ↦ by omega⟩
        · rw [PatriciaTrie.keys_leaf, ← hs_spec]
        · rw [PatriciaTrie.lookup_leaf]
          have hkS : k ∈ S ↔ k = s := by
            rw [hs_spec, Finset.mem_singleton]
          by_cases hk : k = s
          · subst hk
            simp [hkS]
          · simp [hk, hkS]
      · have h2 : 2 ≤ S.card := by
          have hpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
          omega
        cases r with
        | zero => exact False.elim (card_ge_two_no_zero_len hlen h2)
        | succ r' =>
          by_cases hcommon : ∃ d : Nibble, ∀ k ∈ S, k.head? = some d
          · rw [buildMPTAux_succ_common r' h0 h1 hcommon val]
            have hd_raw : ∀ k ∈ S, k.head? = some hcommon.choose := hcommon.choose_spec
            generalize hcommon.choose = d at hd_raw ⊢
            have hlen' : ∀ t ∈ S.image List.tail, t.length = r' := by
              intro t ht
              rw [Finset.mem_image] at ht
              rcases ht with ⟨k, hk, rfl⟩
              have hkl := hlen k hk
              cases k with
              | nil => simp at hkl
              | cons _ _ => simp only [List.length_cons, Nat.succ.injEq] at hkl; exact hkl
            have hcard' : (S.image List.tail).card = S.card :=
              Finset.card_image_of_injOn (tail_injOn_of_head hd_raw)
            have h2' : 2 ≤ (S.image List.tail).card := by omega
            obtain ⟨hval', hkeys', hlook', hshape'⟩ :=
              buildMPTAux_spec r' (S.image List.tail) (fun rest ↦ val (d :: rest)) hlen'
            have himgS : (S.image List.tail).image (d :: ·) = S := by
              ext k
              simp only [Finset.mem_image]
              constructor
              · rintro ⟨t, ⟨k', hk', rfl⟩, rfl⟩
                have hk'd := hd_raw k' hk'
                cases k' with
                | nil => simp at hk'd
                | cons a tl =>
                  simp only [List.head?_cons, Option.some.injEq] at hk'd
                  rw [← hk'd]
                  exact hk'
              · intro hk
                have hkd := hd_raw k hk
                cases k with
                | nil => simp at hkd
                | cons a tl =>
                  simp only [List.head?_cons, Option.some.injEq] at hkd
                  rw [← hkd]
                  exact ⟨tl, ⟨a :: tl, hk, rfl⟩, rfl⟩
            rcases hshape' h2' with ⟨p, ch, heq⟩ | ⟨ch, heq⟩
            · rw [heq] at hval' hkeys' hlook' ⊢
              simp only [prependExtension]
              cases hval' with
              | extension hp_pos hp_le hcb =>
                have hvalid_ext : IsValidMPT (r' + 1) (.extension (d :: p) (.branch ch none)) := by
                  refine IsValidMPT.extension (by simp) (by simp; omega) ?_
                  simpa [Nat.succ_sub_succ_eq_sub] using hcb
                refine ⟨hvalid_ext, ?_, ?_, fun _ ↦ Or.inl ⟨d :: p, ch, rfl⟩⟩
                · rw [PatriciaTrie.keys_extension]
                  have h1img : (PatriciaTrie.branch ch none).keys.image ((d :: p) ++ ·) =
                      ((PatriciaTrie.branch ch none).keys.image (p ++ ·)).image (d :: ·) := by
                    ext x
                    simp only [Finset.mem_image]
                    constructor
                    · rintro ⟨y, hy, rfl⟩
                      exact ⟨p ++ y, ⟨y, hy, rfl⟩, rfl⟩
                    · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
                      exact ⟨y, hy, rfl⟩
                  rw [h1img, ← PatriciaTrie.keys_extension, hkeys', himgS]
                · intro k
                  rw [PatriciaTrie.lookup_extension]
                  cases k with
                  | nil =>
                    have hnil : ([] : List Nibble) ∉ S := fun hn ↦ by
                      have := hlen [] hn; simp at this
                    simp [hnil]
                  | cons a rest =>
                    by_cases had : a = d
                    · subst had
                      have hpre_iff :
                          (a :: p).isPrefixOf (a :: rest) = p.isPrefixOf rest := by
                        simp [List.isPrefixOf]
                      rw [hpre_iff, List.length_cons, List.drop_succ_cons]
                      have hlook_rest := hlook' rest
                      rw [PatriciaTrie.lookup_extension] at hlook_rest
                      rw [hlook_rest]
                      have hmem_iff : rest ∈ S.image List.tail ↔ a :: rest ∈ S := by
                        conv_rhs => rw [← himgS, Finset.mem_image]
                        constructor
                        · intro h
                          exact ⟨rest, h, rfl⟩
                        · rintro ⟨t, ht, hcons⟩
                          rcases List.cons.inj hcons with ⟨_, rfl⟩
                          exact ht
                      simp [hmem_iff]
                    · have hpre_false : (d :: p).isPrefixOf (a :: rest) = false := by
                        have hda : d ≠ a := Ne.symm had
                        simp [List.isPrefixOf, hda]
                      have hnotmem : a :: rest ∉ S := fun hm ↦ by
                        have := hd_raw (a :: rest) hm
                        simp only [List.head?_cons, Option.some.injEq] at this
                        exact had this
                      rw [hpre_false]
                      simp [hnotmem]
            · rw [heq] at hval' hkeys' hlook' ⊢
              simp only [prependExtension]
              have hvalid_ext : IsValidMPT (r' + 1) (.extension [d] (.branch ch none)) := by
                refine IsValidMPT.extension (by simp) (by simp) ?_
                simpa using hval'
              refine ⟨hvalid_ext, ?_, ?_, fun _ ↦ Or.inl ⟨[d], ch, rfl⟩⟩
              · rw [PatriciaTrie.keys_extension]
                simpa [hkeys'] using himgS
              · intro k
                rw [PatriciaTrie.lookup_extension]
                cases k with
                | nil =>
                  have hnil : ([] : List Nibble) ∉ S := fun hn ↦ by
                    have := hlen [] hn; simp at this
                  simp [hnil]
                | cons a rest =>
                  by_cases had : a = d
                  · subst had
                    have hpre : ([a] : List Nibble).isPrefixOf (a :: rest) = true := by
                      simp [List.isPrefixOf]
                    simp only [hpre, ↓reduceIte, List.length_singleton, List.drop_succ_cons,
                      List.drop_zero, hlook' rest]
                    have hmem_iff : rest ∈ S.image List.tail ↔ a :: rest ∈ S := by
                      conv_rhs => rw [← himgS, Finset.mem_image]
                      constructor
                      · intro h
                        exact ⟨rest, h, rfl⟩
                      · rintro ⟨t, ht, hcons⟩
                        rcases List.cons.inj hcons with ⟨_, rfl⟩
                        exact ht
                    simp [hmem_iff]
                  · have hpre_false : ([d] : List Nibble).isPrefixOf (a :: rest) = false := by
                      have hda : d ≠ a := Ne.symm had
                      simp [List.isPrefixOf, hda]
                    have hnotmem : a :: rest ∉ S := fun hm ↦ by
                      have := hd_raw (a :: rest) hm
                      simp only [List.head?_cons, Option.some.injEq] at this
                      exact had this
                    rw [hpre_false]
                    simp [hnotmem]
          · rw [buildMPTAux_succ_split r' h0 h1 hcommon val]
            let bucket (d : Nibble) : Finset (List Nibble) :=
              (S.filter fun k ↦ k.head? = some d).image List.tail
            have hspec_d : ∀ d : Nibble,
                IsValidMPT r' (buildMPTAux r' (bucket d) (fun rest ↦ val (d :: rest))) ∧
                (buildMPTAux r' (bucket d) (fun rest ↦ val (d :: rest))).keys = bucket d ∧
                (∀ rest, (buildMPTAux r' (bucket d) (fun rest ↦ val (d :: rest))).lookup rest =
                  if rest ∈ bucket d then some (val (d :: rest)) else none) := by
              intro d
              have hlen_d : ∀ t ∈ bucket d, t.length = r' := by
                intro t ht
                rw [Finset.mem_image] at ht
                rcases ht with ⟨k, hk, rfl⟩
                have hkl := hlen k (Finset.mem_filter.mp hk).1
                cases k with
                | nil => simp at hkl
                | cons _ _ => simp only [List.length_cons, Nat.succ.injEq] at hkl; exact hkl
              obtain ⟨hv, hk, hl, _⟩ := buildMPTAux_spec r' (bucket d) _ hlen_d
              exact ⟨hv, hk, hl⟩
            have hmem_bucket : ∀ d rest, rest ∈ bucket d ↔ d :: rest ∈ S := by
              intro d rest
              simp only [bucket, Finset.mem_image, Finset.mem_filter]
              constructor
              · rintro ⟨k, ⟨hkS, hkd⟩, rfl⟩
                cases k with
                | nil => simp at hkd
                | cons a tl =>
                  simp only [List.head?_cons, Option.some.injEq] at hkd
                  subst hkd
                  simpa using hkS
              · intro h
                exact ⟨d :: rest, ⟨h, rfl⟩, rfl⟩
            have hdeg : ∃ d₁ d₂ : Nibble, d₁ ≠ d₂ ∧
                buildMPTAux r' (bucket d₁) (fun rest ↦ val (d₁ :: rest)) ≠ .null ∧
                buildMPTAux r' (bucket d₂) (fun rest ↦ val (d₂ :: rest)) ≠ .null := by
              obtain ⟨k₁, hk₁⟩ := Finset.nonempty_iff_ne_empty.mpr h0
              have hk₁len := hlen k₁ hk₁
              cases k₁ with
              | nil => simp at hk₁len
              | cons d₁ t₁ =>
                have hnotall : ¬ ∀ k ∈ S, k.head? = some d₁ := fun hall ↦ hcommon ⟨d₁, hall⟩
                push Not at hnotall
                rcases hnotall with ⟨k₂, hk₂, hk₂ne⟩
                have hk₂len := hlen k₂ hk₂
                cases k₂ with
                | nil => simp at hk₂len
                | cons d₂ t₂ =>
                  simp only [List.head?_cons] at hk₂ne
                  have hne12 : d₁ ≠ d₂ := fun h ↦ hk₂ne (congrArg some h.symm)
                  refine ⟨d₁, d₂, hne12, ?_, ?_⟩
                  · intro hnull
                    have hk := (hspec_d d₁).2.1
                    rw [hnull, PatriciaTrie.keys_null] at hk
                    have hmem : t₁ ∈ bucket d₁ := (hmem_bucket d₁ t₁).mpr hk₁
                    rw [← hk] at hmem
                    exact Finset.notMem_empty _ hmem
                  · intro hnull
                    have hk := (hspec_d d₂).2.1
                    rw [hnull, PatriciaTrie.keys_null] at hk
                    have hmem : t₂ ∈ bucket d₂ := (hmem_bucket d₂ t₂).mpr hk₂
                    rw [← hk] at hmem
                    exact Finset.notMem_empty _ hmem
            have hval_b : IsValidMPT (r' + 1)
                (.branch (fun d ↦
                  buildMPTAux r' (bucket d) (fun rest ↦ val (d :: rest))) none) := by
              refine IsValidMPT.branch (by omega) hdeg (fun d ↦ ?_)
              simpa using (hspec_d d).1
            refine ⟨hval_b, ?_, ?_, fun _ ↦ Or.inr ⟨_, rfl⟩⟩
            · ext k
              rw [PatriciaTrie.keys_branch_none, Finset.mem_biUnion]
              constructor
              · rintro ⟨d, _, hkimg⟩
                rw [Finset.mem_image] at hkimg
                rcases hkimg with ⟨rest, hrest, rfl⟩
                rw [(hspec_d d).2.1] at hrest
                exact (hmem_bucket d rest).mp hrest
              · intro hkS
                have hklen := hlen k hkS
                cases k with
                | nil => simp at hklen
                | cons d rest =>
                  refine ⟨d, Finset.mem_univ d, Finset.mem_image.mpr ⟨rest, ?_, rfl⟩⟩
                  rw [(hspec_d d).2.1]
                  exact (hmem_bucket d rest).mpr hkS
            · intro k
              cases k with
              | nil =>
                have hnil : ([] : List Nibble) ∉ S := fun hn ↦ by
                  have := hlen [] hn; simp at this
                simp [hnil]
              | cons d rest =>
                rw [PatriciaTrie.lookup_branch_cons]
                change (buildMPTAux r' (bucket d) fun t ↦ val (d :: t)).lookup rest =
                  if d :: rest ∈ S then some (val (d :: rest)) else none
                rw [(hspec_d d).2.2 rest]
                simp only [hmem_bucket]

/-- `buildMPTAux` produces a valid `r`-nibble MPT whenever all keys in `S` have length `r`. -/
theorem buildMPTAux_isValid {V : Type u} {r : ℕ} {S : Finset (List Nibble)}
    (hlen : ∀ k ∈ S, k.length = r) (val : List Nibble → V) :
    IsValidMPT r (buildMPTAux r S val) :=
  (buildMPTAux_spec r S val hlen).1

/-- The stored key set of `buildMPTAux r S val` is exactly `S`. -/
theorem keys_buildMPTAux {V : Type u} {r : ℕ} {S : Finset (List Nibble)}
    (hlen : ∀ k ∈ S, k.length = r) (val : List Nibble → V) :
    (buildMPTAux r S val).keys = S :=
  (buildMPTAux_spec r S val hlen).2.1

/-- Lookup in `buildMPTAux r S val` returns `some (val k)` iff `k ∈ S`. -/
theorem lookup_buildMPTAux {V : Type u} {r : ℕ} {S : Finset (List Nibble)}
    (hlen : ∀ k ∈ S, k.length = r) (val : List Nibble → V) (k : List Nibble) :
    (buildMPTAux r S val).lookup k = if k ∈ S then some (val k) else none :=
  (buildMPTAux_spec r S val hlen).2.2.1 k

/-- `buildKeyTrie S` is a valid `L`-nibble Ethereum MPT. -/
theorem buildKeyTrie_isValid {L : ℕ} (S : Finset (HexKey L)) :
    IsValidMPT L (buildKeyTrie S) := by
  refine buildMPTAux_isValid ?_ _
  intro k hk
  rw [Finset.mem_image] at hk
  rcases hk with ⟨x, _, rfl⟩
  simp

/-- The stored key set of `buildKeyTrie S` is `S.image List.ofFn`. -/
theorem keys_buildKeyTrie {L : ℕ} (S : Finset (HexKey L)) :
    (buildKeyTrie S).keys = S.image List.ofFn := by
  refine keys_buildMPTAux ?_ _
  intro k hk
  rw [Finset.mem_image] at hk
  rcases hk with ⟨x, _, rfl⟩
  simp

/-- Lookup in `buildKeyTrie S` succeeds on `List.ofFn x` iff `x ∈ S`. -/
theorem lookup_buildKeyTrie {L : ℕ} (S : Finset (HexKey L)) (x : HexKey L) :
    (buildKeyTrie S).lookup (List.ofFn x) = if x ∈ S then some () else none := by
  have h := lookup_buildMPTAux (r := L) (S := S.image List.ofFn) (fun k hk ↦ by
    rw [Finset.mem_image] at hk; rcases hk with ⟨a, _, rfl⟩; simp) (fun _ ↦ ()) (List.ofFn x)
  have hmem : List.ofFn x ∈ S.image List.ofFn ↔ x ∈ S := by
    simp [Finset.mem_image, List.ofFn_inj]
  simpa [buildKeyTrie, hmem] using h

/-- `buildMPT S val` is a valid `L`-nibble Ethereum MPT. -/
theorem buildMPT_isValid {L : ℕ} {V : Type u} (S : Finset (HexKey L)) (val : List Nibble → V) :
    IsValidMPT L (buildMPT S val) := by
  refine buildMPTAux_isValid ?_ val
  intro k hk
  rw [Finset.mem_image] at hk
  rcases hk with ⟨x, _, rfl⟩
  simp

/-- The stored key set of `buildMPT S val` is `S.image List.ofFn`. -/
theorem keys_buildMPT {L : ℕ} {V : Type u} (S : Finset (HexKey L)) (val : List Nibble → V) :
    (buildMPT S val).keys = S.image List.ofFn := by
  refine keys_buildMPTAux ?_ val
  intro k hk
  rw [Finset.mem_image] at hk
  rcases hk with ⟨x, _, rfl⟩
  simp

/-- Lookup in `buildMPT S val` returns `some (val (List.ofFn x))` iff `x ∈ S`. -/
theorem lookup_buildMPT {L : ℕ} {V : Type u} (S : Finset (HexKey L)) (val : List Nibble → V)
    (x : HexKey L) :
    (buildMPT S val).lookup (List.ofFn x) = if x ∈ S then some (val (List.ofFn x)) else none := by
  have h := lookup_buildMPTAux (r := L) (S := S.image List.ofFn) (fun k hk ↦ by
    rw [Finset.mem_image] at hk; rcases hk with ⟨a, _, rfl⟩; simp) val (List.ofFn x)
  have hmem : List.ofFn x ∈ S.image List.ofFn ↔ x ∈ S := by
    simp [Finset.mem_image, List.ofFn_inj]
  simpa [buildMPT, hmem] using h

/-- Exact path length on any 2-key compressed MPT:
- `PL = 2` if the two keys diverge at the first nibble (`listLcp a b = 0`);
- `PL = 3` if the two keys share a nonempty prefix (`1 ≤ listLcp a b`), regardless of how long
  their shared prefix is. -/
theorem buildMPTAux_pair_pathLength {V : Type u} {r : ℕ} {a b : List Nibble}
    (ha : a.length = r) (hb : b.length = r) (hab : a ≠ b) (val : List Nibble → V) :
    (buildMPTAux r {a, b} val).pathLength a =
      if listLcp a b = 0 then some 2 else some 3 := by
  have hlen : ∀ k ∈ ({a, b} : Finset (List Nibble)), k.length = r := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have hvalid := buildMPTAux_isValid hlen val
  have hkeys := keys_buildMPTAux hlen val
  have hcard : ({a, b} : Finset (List Nibble)).card = 2 := Finset.card_pair hab
  have hshape := (buildMPTAux_spec r {a, b} val hlen).2.2.2 (by omega)
  have hbranch_two : ∀ {r' : ℕ} {ch : Nibble → PatriciaTrie V} {u v : List Nibble},
      IsValidMPT r' (.branch ch none) →
      (PatriciaTrie.branch ch none).keys = {u, v} →
      u ≠ v →
      listLcp u v = 0 ∧ (PatriciaTrie.branch ch none).pathLength u = some 2 := by
    intro r' ch u v hvb hkb huv
    cases hvb with
    | branch hr' hdeg hch =>
      have hu : u ∈ (PatriciaTrie.branch ch none).keys := by rw [hkb]; simp
      have hv : v ∈ (PatriciaTrie.branch ch none).keys := by rw [hkb]; simp
      rw [PatriciaTrie.keys_branch_none, Finset.mem_biUnion] at hu hv
      rcases hu with ⟨du, _, hdu⟩
      rcases hv with ⟨dv, _, hdv⟩
      rw [Finset.mem_image] at hdu hdv
      rcases hdu with ⟨tu, htu, rfl⟩
      rcases hdv with ⟨tv, htv, rfl⟩
      have hne_d : du ≠ dv := by
        intro heq
        subst heq
        rcases hdeg with ⟨d₁, d₂, hd12, hd₁, hd₂⟩
        obtain ⟨x₁, hx₁⟩ := keys_nonempty_of_ne_null (hch d₁) hd₁
        obtain ⟨x₂, hx₂⟩ := keys_nonempty_of_ne_null (hch d₂) hd₂
        have hm1 : d₁ :: x₁ ∈ ({du :: tu, du :: tv} : Finset (List Nibble)) := by
          rw [← hkb, PatriciaTrie.keys_branch_none]
          exact Finset.mem_biUnion.mpr ⟨d₁, Finset.mem_univ d₁, Finset.mem_image_of_mem _ hx₁⟩
        have hm2 : d₂ :: x₂ ∈ ({du :: tu, du :: tv} : Finset (List Nibble)) := by
          rw [← hkb, PatriciaTrie.keys_branch_none]
          exact Finset.mem_biUnion.mpr ⟨d₂, Finset.mem_univ d₂, Finset.mem_image_of_mem _ hx₂⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, List.cons.injEq] at hm1 hm2
        have hd1 : d₁ = du := by rcases hm1 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
        have hd2 : d₂ = du := by rcases hm2 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
        exact hd12 (hd1.trans hd2.symm)
      have hch_du : (ch du).keys = {tu} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          have hm : du :: x ∈ ({du :: tu, dv :: tv} : Finset (List Nibble)) := by
            rw [← hkb, PatriciaTrie.keys_branch_none]
            exact Finset.mem_biUnion.mpr ⟨du, Finset.mem_univ du, Finset.mem_image_of_mem _ hx⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, List.cons.injEq] at hm
          rcases hm with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h hne_d
        · rintro rfl
          exact htu
      have hleaf : ∃ s w, ch du = .leaf s w := by
        cases hcd : ch du with
        | null =>
          rw [hcd] at htu
          simp at htu
        | leaf s w => exact ⟨s, w, rfl⟩
        | extension p child =>
          have hvd := hch du
          rw [hcd] at hvd hch_du
          cases hvd with
          | extension hp1 hp2 hcb =>
            have h2 := two_le_card_keys_of_extension (IsValidMPT.extension hp1 hp2 hcb)
            rw [hch_du] at h2
            simp at h2
        | branch ch' w =>
          have hvd := hch du
          rw [hcd] at hvd hch_du
          cases hvd with
          | branch hr1 hdeg1 hch1 =>
            have h2 := two_le_card_keys_of_branch (IsValidMPT.branch hr1 hdeg1 hch1)
            rw [hch_du] at h2
            simp at h2
      rcases hleaf with ⟨s, w, hcd⟩
      have hts : tu = s := by
        rw [hcd] at htu
        simpa using htu
      subst hts
      exact ⟨by simp [listLcp_cons_cons, hne_d],
        pathLength_eq_two_of_root_divergence ch du tu w hcd⟩
  rcases hshape with ⟨p, ch, heq⟩ | ⟨ch, heq⟩
  · rw [heq] at hvalid hkeys ⊢
    cases hvalid with
    | extension hp_pos hp_le hcb =>
      have ha_mem : a ∈ (PatriciaTrie.branch ch none).keys.image (p ++ ·) := by
        rw [← PatriciaTrie.keys_extension, hkeys]; simp
      have hb_mem : b ∈ (PatriciaTrie.branch ch none).keys.image (p ++ ·) := by
        rw [← PatriciaTrie.keys_extension, hkeys]; simp
      rw [Finset.mem_image] at ha_mem hb_mem
      rcases ha_mem with ⟨ta, hta, rfl⟩
      rcases hb_mem with ⟨tb, htb, rfl⟩
      have htab : ta ≠ tb := fun h ↦ hab (congrArg (p ++ ·) h)
      have hkb : (PatriciaTrie.branch ch none).keys = {ta, tb} := by
        apply Finset.image_injective (List.append_right_injective p)
        rw [← PatriciaTrie.keys_extension, hkeys]
        simp
      have ⟨_, hpl⟩ := hbranch_two hcb hkb htab
      have hlcp_pos : listLcp (p ++ ta) (p ++ tb) ≠ 0 := by
        rw [listLcp_append_left]
        omega
      simp only [hlcp_pos, ↓reduceIte]
      have hpre : p.isPrefixOf (p ++ ta) = true := List.isPrefixOf_iff_prefix.mpr ⟨ta, rfl⟩
      simp [hpre, hpl]
  · rw [heq] at hvalid hkeys ⊢
    have ⟨hlcp0, hpl⟩ := hbranch_two hvalid hkeys hab
    simp [hlcp0, hpl]

/-- For any two distinct fixed-length keys `a ≠ b`, the compressed MPT `buildKeyTrie {a, b}` has
path length at most `3` (strictly `2` or `3`, never `≥ 4`). -/
theorem buildKeyTrie_pair_pathLength_le_three {L : ℕ} {a b : HexKey L} (hab : a ≠ b) :
    (buildKeyTrie ({a, b} : Finset (HexKey L))).pathLengthNat (List.ofFn a) ≤ 3 := by
  have himg : ({a, b} : Finset (HexKey L)).image List.ofFn = {List.ofFn a, List.ofFn b} := by
    simp
  have hne : List.ofFn a ≠ List.ofFn b := fun h ↦ hab (List.ofFn_injective h)
  have hpl := buildMPTAux_pair_pathLength (r := L) (a := List.ofFn a) (b := List.ofFn b)
    (by simp) (by simp) hne (fun _ ↦ ())
  rw [PatriciaTrie.pathLengthNat_eq_getD]
  simp only [buildKeyTrie, himg, hpl]
  split_ifs <;> simp

end Papers.arxiv_2408_14217
