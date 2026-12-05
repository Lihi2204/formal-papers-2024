module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Panagiotis
   Charalampopoulos, Tatiana Starikovskaya, "Internal Pattern Matching in Small Space and
   Applications", arXiv:2404.17502, https://arxiv.org/abs/2404.17502, DOI:
   https://doi.org/10.4230/LIPIcs.CPM.2024.26. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.PFunctor.Free
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.Order.WithBot
public import Papers.arxiv_2404_17502.Strings

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Anchored Internal Pattern Matching via Sparse Suffix Trees and 3D Range Emptiness

Formalizes the **Anchored IPM** problem and **Lemma 3.1** from Section 3
(lines 300–330) of Gabriel Bathie, Panagiotis Charalampopoulos, and Tatiana Starikovskaya,
*Internal Pattern Matching in Small Space and Applications* (`arXiv:2404.17502`, CPM 2024):

* **Sentinel-terminated reverse prefixes and suffixes**: `revPrefixWithEnd`, `suffixWithEnd`
  over `WithBot α` (where `⊥` is the sentinel `$` strictly smaller than every letter), with
  lexicographic ranks `rankRev`, `rankFwd` and contiguous rank intervals `revRankRange`,
  `fwdRankRange`.
* **Exact 3D orthogonal range equivalence (`anchoredIPM_iff_range3D`,
  `exists_anchoredOcc_iff_range3D`)**: anchored occurrences of `P = S[p .. p') ++ a` in
  `S[t .. t')` aligned at anchor `x ∈ A` correspond bijectively to points in the 3D grid
  `Π = { (rankRev(y), rankFwd(y), y) | y ∈ A }` falling inside the orthogonal box
  `R₁ × R₂ × [t + (x - p), t' - (p' - x + |a|)]`.
* **Executable `PFunctor.FreeM` query program (`anchoredIPMProg`)**: issues at most 1 leaf
  predecessor query (`Fact 2.6`), 2 weighted ancestor + edge-label queries (`Facts 2.6, 2.7`),
  and 1 3D range emptiness query (`Fact 2.9`); verified sound and complete against the
  unconditional `concreteAnchoredOracle` (`anchoredIPMProg_spec`), with exact primitive counts
  (`anchoredIPMProg_counts`) and Lemma 3.1 complexity composition (`lemma_anchored_ipm_complexity`).
-/

public section

namespace Papers.arxiv_2404_17502

universe u

section LexPrefixInterval

variable {β : Type u}

/-- Lexicographic convexity of prefixes: if `u` is a prefix of both `z₁` and `z₃` and
`z₁ ≤ z₂ ≤ z₃` in lexicographic order, then `u` is also a prefix of `z₂`. -/
theorem prefix_of_le_of_le_lex [LinearOrder β] :
    ∀ (u z₁ z₂ z₃ : List β), u <+: z₁ → u <+: z₃ → z₁ ≤ z₂ → z₂ ≤ z₃ → u <+: z₂
  | [], _, _, _, _, _, _, _ => List.nil_prefix
  | a :: u', z₁, z₂, z₃, h₁, h₃, h12, h23 => by
    obtain ⟨r₁, rfl⟩ := h₁
    obtain ⟨r₃, rfl⟩ := h₃
    cases z₂ with
    | nil =>
      exfalso
      have hlt : ([] : List β) < a :: (u' ++ r₁) := List.Lex.nil
      exact not_lt_of_ge h12 hlt
    | cons b r₂ =>
      have hab : a ≤ b := by
        by_contra hba
        have hlt : b :: r₂ < a :: (u' ++ r₁) := List.Lex.rel (lt_of_not_ge hba)
        exact not_lt_of_ge h12 hlt
      have hba : b ≤ a := by
        by_contra hab'
        have hlt : a :: (u' ++ r₃) < b :: r₂ := List.Lex.rel (lt_of_not_ge hab')
        exact not_lt_of_ge h23 hlt
      have hba_eq : b = a := le_antisymm hba hab
      subst b
      have hr12 : u' ++ r₁ ≤ r₂ := by
        by_contra hlt
        have hlex : a :: r₂ < a :: (u' ++ r₁) := List.Lex.cons (lt_of_not_ge hlt)
        exact not_lt_of_ge h12 hlex
      have hr23 : r₂ ≤ u' ++ r₃ := by
        by_contra hlt
        have hlex : a :: (u' ++ r₃) < a :: r₂ := List.Lex.cons (lt_of_not_ge hlt)
        exact not_lt_of_ge h23 hlex
      have hpre : u' <+: r₂ :=
        prefix_of_le_of_le_lex u' (u' ++ r₁) r₂ (u' ++ r₃)
          ⟨r₁, rfl⟩ ⟨r₃, rfl⟩ hr12 hr23
      obtain ⟨t, rfl⟩ := hpre
      exact ⟨t, rfl⟩

end LexPrefixInterval

section AnchoredIPMDef

variable {α : Type u}

/-- Extended pattern `P = S[p .. p') ++ a.toList` (`main.tex` lines 298, 303). -/
@[expose] def extendedPattern (S : List α) (p p' : ℕ) (a : Option α) : List α :=
  slice S p p' ++ a.toList

theorem extendedPattern_length (S : List α) {p p' : ℕ} (hp' : p' ≤ S.length) (a : Option α) :
    (extendedPattern S p p' a).length = (p' - p) + a.toList.length := by
  rw [extendedPattern, List.length_append, slice_length S hp']

@[simp]
theorem extendedPattern_none (S : List α) (p p' : ℕ) :
    extendedPattern S p p' none = slice S p p' := by
  simp [extendedPattern]

@[simp]
theorem extendedPattern_some (S : List α) (p p' : ℕ) (c : α) :
    extendedPattern S p p' (some c) = slice S p p' ++ [c] :=
  rfl

theorem extendedPattern_eq_append (S : List α) (p p' : ℕ) (a : Option α) :
    extendedPattern S p p' a = slice S p p' ++ a.toList :=
  rfl

/-- Query for the **Anchored IPM** problem (`main.tex` lines 302–304):
0-based half-open pattern interval `[p, p')`, anchor `x ∈ A` with `p ≤ x ≤ p'`,
text interval `[t, t')`, and optional extra character `a`. -/
@[ext]
structure AnchoredIPMQuery (α : Type u) where
  /-- Pattern start (inclusive). -/
  p : ℕ
  /-- Anchor position inside `[p, p']`. -/
  x : ℕ
  /-- Pattern end (exclusive). -/
  p' : ℕ
  /-- Text start (inclusive). -/
  t : ℕ
  /-- Text end (exclusive). -/
  t' : ℕ
  /-- Optional appended letter `a ∈ Σ ∪ {ε}`. -/
  a : Option α
  deriving DecidableEq, Repr

/-- Validity predicate for an `AnchoredIPMQuery` relative to `S` and anchor set `A`. -/
@[expose] def AnchoredIPMQuery.Valid (S : List α) (A : Finset ℕ) (q : AnchoredIPMQuery α) : Prop :=
  q.p ≤ q.x ∧ q.x ≤ q.p' ∧ q.p' ≤ S.length ∧ q.t ≤ q.t' ∧ q.t' ≤ S.length ∧ q.x ∈ A

theorem AnchoredIPMQuery.valid_iff (S : List α) (A : Finset ℕ) (q : AnchoredIPMQuery α) :
    q.Valid S A ↔
      q.p ≤ q.x ∧ q.x ≤ q.p' ∧ q.p' ≤ S.length ∧ q.t ≤ q.t' ∧ q.t' ≤ S.length ∧ q.x ∈ A :=
  Iff.rfl

/-- Predicate asserting that `j` is a valid anchored occurrence of `P = S[p .. p') ++ a` in
`T = S[t .. t')` whose aligned anchor `j + (x - p)` belongs to `A` (`main.tex` line 304). -/
@[expose] def IsAnchoredOcc (S : List α) (A : Finset ℕ) (q : AnchoredIPMQuery α) (j : ℕ) : Prop :=
  q.t ≤ j ∧ j + (extendedPattern S q.p q.p' q.a).length ≤ q.t' ∧
    OccursAt (extendedPattern S q.p q.p' q.a) S j ∧ j + (q.x - q.p) ∈ A

theorem isAnchoredOcc_iff (S : List α) (A : Finset ℕ) (q : AnchoredIPMQuery α) (j : ℕ) :
    IsAnchoredOcc S A q j ↔
      q.t ≤ j ∧ j + (extendedPattern S q.p q.p' q.a).length ≤ q.t' ∧
        OccursAt (extendedPattern S q.p q.p' q.a) S j ∧ j + (q.x - q.p) ∈ A :=
  Iff.rfl

/-- `IsAnchoredOcc` is equivalent to `OccursAt P (slice S t t') (j - t)` with `j ≥ t` and
`j + (x - p) ∈ A`. -/
theorem isAnchoredOcc_iff_occursAt_slice {S : List α} {A : Finset ℕ} {q : AnchoredIPMQuery α}
    (ht : q.t ≤ q.t') (ht' : q.t' ≤ S.length) (j : ℕ) :
    IsAnchoredOcc S A q j ↔
      q.t ≤ j ∧ OccursAt (extendedPattern S q.p q.p' q.a) (slice S q.t q.t') (j - q.t) ∧
      j + (q.x - q.p) ∈ A := by
  constructor
  · rintro ⟨htj, hjt', hocc, hA⟩
    refine ⟨htj, (occursAt_slice_iff ht ht').mpr ⟨by omega, ?_⟩, hA⟩
    have : q.t + (j - q.t) = j := by omega
    rwa [this]
  · rintro ⟨htj, hocc, hA⟩
    obtain ⟨h1, h2⟩ := (occursAt_slice_iff ht ht').mp hocc
    have hadd : q.t + (j - q.t) = j := by omega
    rw [hadd] at h2
    exact ⟨htj, by omega, h2, hA⟩

/-- Sentinel-terminated reverse prefix `P_y$ = rev(S[0 .. y)) ++ [$]` (`main.tex` lines 311–312). -/
@[expose] def revPrefixWithEnd (S : List α) (y : ℕ) : List (WithBot α) :=
  (slice S 0 y).reverse.map WithBot.some ++ [⊥]

/-- Sentinel-terminated suffix `S_y$ = S[y .. n) ++ [$]` (`main.tex` lines 311–312). -/
@[expose] def suffixWithEnd (S : List α) (y : ℕ) : List (WithBot α) :=
  (slice S y S.length).map WithBot.some ++ [⊥]

theorem revPrefixWithEnd_length (S : List α) {y : ℕ} (hy : y ≤ S.length) :
    (revPrefixWithEnd S y).length = y + 1 := by
  rw [revPrefixWithEnd, List.length_append, List.length_map, List.length_reverse,
    slice_length S hy, List.length_singleton]
  omega

theorem suffixWithEnd_length (S : List α) (y : ℕ) :
    (suffixWithEnd S y).length = S.length - y + 1 := by
  simp [suffixWithEnd, slice_length S le_rfl]

theorem revPrefixWithEnd_injective (S : List α) {y₁ y₂ : ℕ}
    (h₁ : y₁ ≤ S.length) (h₂ : y₂ ≤ S.length)
    (heq : revPrefixWithEnd S y₁ = revPrefixWithEnd S y₂) : y₁ = y₂ := by
  have hlen := congrArg List.length heq
  rw [revPrefixWithEnd_length S h₁, revPrefixWithEnd_length S h₂] at hlen
  omega

theorem suffixWithEnd_injective (S : List α) {y₁ y₂ : ℕ}
    (h₁ : y₁ ≤ S.length) (h₂ : y₂ ≤ S.length)
    (heq : suffixWithEnd S y₁ = suffixWithEnd S y₂) : y₁ = y₂ := by
  have hlen := congrArg List.length heq
  rw [suffixWithEnd_length S y₁, suffixWithEnd_length S y₂] at hlen
  omega

/-- Exact characterization of `u.map WithBot.some <+: revPrefixWithEnd S y`. -/
theorem map_some_prefix_revPrefixWithEnd_iff {S : List α} {y : ℕ} {u : List α} :
    u.map WithBot.some <+: revPrefixWithEnd S y ↔ u <+: (slice S 0 y).reverse := by
  constructor
  · rintro ⟨t, ht⟩
    have hlen : u.length ≤ (slice S 0 y).reverse.length := by
      by_contra hgt
      have hidx : (slice S 0 y).reverse.length < u.length := by omega
      have hget := congrArg (fun l => l[(slice S 0 y).reverse.length]?) ht
      have hlhs : (u.map WithBot.some ++ t)[(slice S 0 y).reverse.length]? =
          some (WithBot.some (u[(slice S 0 y).reverse.length]'hidx)) := by
        rw [List.getElem?_append_left (by rw [List.length_map]; exact hidx), List.getElem?_map,
          List.getElem?_eq_getElem hidx]
        rfl
      have hrhs : (revPrefixWithEnd S y)[(slice S 0 y).reverse.length]? = some (⊥ : WithBot α) := by
        rw [revPrefixWithEnd, List.getElem?_append_right (by simp)]
        simp
      rw [hlhs, hrhs] at hget
      exact WithBot.coe_ne_bot (Option.some.inj hget)
    refine ⟨(slice S 0 y).reverse.drop u.length, ?_⟩
    apply List.ext_getElem?
    intro k
    by_cases hk : k < u.length
    · rw [List.getElem?_append_left hk]
      have hget := congrArg (fun l => l[k]?) ht
      rw [List.getElem?_append_left (by rw [List.length_map]; exact hk), List.getElem?_map] at hget
      rw [revPrefixWithEnd, List.getElem?_append_left (by rw [List.length_map]; omega),
        List.getElem?_map] at hget
      cases h1 : u[k]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp h1) (by omega)
      | some c =>
        cases h2 : (slice S 0 y).reverse[k]? with
        | none => exact absurd (List.getElem?_eq_none_iff.mp h2) (by omega)
        | some d =>
          rw [h1, h2] at hget
          simp only [Option.map_some] at hget
          exact congrArg some (WithBot.coe_injective (Option.some.inj hget))
    · rw [List.getElem?_append_right (by omega), List.getElem?_drop]
      have : u.length + (k - u.length) = k := by omega
      rw [this]
  · rintro ⟨t, ht⟩
    refine ⟨t.map WithBot.some ++ [⊥], ?_⟩
    rw [revPrefixWithEnd, ← ht, List.map_append, List.append_assoc]

/-- Exact characterization of `u.map WithBot.some <+: suffixWithEnd S y`. -/
theorem map_some_prefix_suffixWithEnd_iff {S : List α} {y : ℕ} {u : List α} :
    u.map WithBot.some <+: suffixWithEnd S y ↔ u <+: slice S y S.length := by
  constructor
  · rintro ⟨t, ht⟩
    have hlen : u.length ≤ (slice S y S.length).length := by
      by_contra hgt
      have hidx : (slice S y S.length).length < u.length := by omega
      have hget := congrArg (fun l => l[(slice S y S.length).length]?) ht
      have hlhs : (u.map WithBot.some ++ t)[(slice S y S.length).length]? =
          some (WithBot.some (u[(slice S y S.length).length]'hidx)) := by
        rw [List.getElem?_append_left (by rw [List.length_map]; exact hidx), List.getElem?_map,
          List.getElem?_eq_getElem hidx]
        rfl
      have hrhs : (suffixWithEnd S y)[(slice S y S.length).length]? = some (⊥ : WithBot α) := by
        rw [suffixWithEnd, List.getElem?_append_right (by simp)]
        simp
      rw [hlhs, hrhs] at hget
      exact WithBot.coe_ne_bot (Option.some.inj hget)
    refine ⟨(slice S y S.length).drop u.length, ?_⟩
    apply List.ext_getElem?
    intro k
    by_cases hk : k < u.length
    · rw [List.getElem?_append_left hk]
      have hget := congrArg (fun l => l[k]?) ht
      rw [List.getElem?_append_left (by rw [List.length_map]; exact hk), List.getElem?_map] at hget
      rw [suffixWithEnd, List.getElem?_append_left (by rw [List.length_map]; omega),
        List.getElem?_map] at hget
      cases h1 : u[k]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp h1) (by omega)
      | some c =>
        cases h2 : (slice S y S.length)[k]? with
        | none => exact absurd (List.getElem?_eq_none_iff.mp h2) (by omega)
        | some d =>
          rw [h1, h2] at hget
          simp only [Option.map_some] at hget
          exact congrArg some (WithBot.coe_injective (Option.some.inj hget))
    · rw [List.getElem?_append_right (by omega), List.getElem?_drop]
      have : u.length + (k - u.length) = k := by omega
      rw [this]
  · rintro ⟨t, ht⟩
    refine ⟨t.map WithBot.some ++ [⊥], ?_⟩
    rw [suffixWithEnd, ← ht, List.map_append, List.append_assoc]

/-- Lexicographic rank `rank_rev(y)` of `P_y$` among `{ P_z$ | z ∈ A }` (`main.tex` line 315). -/
@[expose] def rankRev [LinearOrder α] (S : List α) (A : Finset ℕ) (y : ℕ) : ℕ :=
  (A.filter fun z => revPrefixWithEnd S z < revPrefixWithEnd S y).card

/-- Lexicographic rank `rank(y)` of `S_y$` among `{ S_z$ | z ∈ A }` (`main.tex` line 315). -/
@[expose] def rankFwd [LinearOrder α] (S : List α) (A : Finset ℕ) (y : ℕ) : ℕ :=
  (A.filter fun z => suffixWithEnd S z < suffixWithEnd S y).card

private lemma rank_lt_iff {β : Type u} [LinearOrder β] {A : Finset ℕ} {f : ℕ → β}
    {y₁ y₂ : ℕ} (hy₁ : y₁ ∈ A) :
    (A.filter fun z => f z < f y₁).card < (A.filter fun z => f z < f y₂).card ↔
      f y₁ < f y₂ := by
  constructor
  · intro hlt
    by_contra hge
    have hsub : (A.filter fun z => f z < f y₂) ⊆ (A.filter fun z => f z < f y₁) := by
      intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, lt_of_lt_of_le hz.2 (le_of_not_gt hge)⟩
    have := Finset.card_le_card hsub
    omega
  · intro hlt
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans hlt⟩
    · intro heq
      have hmem : y₁ ∈ A.filter fun z => f z < f y₂ := Finset.mem_filter.mpr ⟨hy₁, hlt⟩
      rw [← heq, Finset.mem_filter] at hmem
      exact lt_irrefl _ hmem.2

private lemma rank_le_iff {β : Type u} [LinearOrder β] {A : Finset ℕ} {f : ℕ → β}
    {y₁ y₂ : ℕ} (hy₂ : y₂ ∈ A) :
    (A.filter fun z => f z < f y₁).card ≤ (A.filter fun z => f z < f y₂).card ↔
      f y₁ ≤ f y₂ := by
  rw [← not_lt, ← not_lt]
  exact not_congr (rank_lt_iff hy₂)

theorem rankRev_le_iff [LinearOrder α] {S : List α} {A : Finset ℕ}
    {y₁ y₂ : ℕ} (hy₂ : y₂ ∈ A) :
    rankRev S A y₁ ≤ rankRev S A y₂ ↔ revPrefixWithEnd S y₁ ≤ revPrefixWithEnd S y₂ := by
  dsimp only [rankRev]
  rw [← not_lt, ← not_lt]
  refine not_congr ⟨fun hlt => ?_, fun hlt => ?_⟩
  · by_contra hge
    have hsub : (A.filter fun z => revPrefixWithEnd S z < revPrefixWithEnd S y₁) ⊆
        (A.filter fun z => revPrefixWithEnd S z < revPrefixWithEnd S y₂) := fun z hz => by
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, lt_of_lt_of_le hz.2 (le_of_not_gt hge)⟩
    have := Finset.card_le_card hsub
    omega
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz => by
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans hlt⟩, fun heq => ?_⟩
    have hmem : y₂ ∈ A.filter fun z => revPrefixWithEnd S z < revPrefixWithEnd S y₁ :=
      Finset.mem_filter.mpr ⟨hy₂, hlt⟩
    rw [← heq, Finset.mem_filter] at hmem
    exact lt_irrefl _ hmem.2

theorem rankFwd_le_iff [LinearOrder α] {S : List α} {A : Finset ℕ}
    {y₁ y₂ : ℕ} (hy₂ : y₂ ∈ A) :
    rankFwd S A y₁ ≤ rankFwd S A y₂ ↔ suffixWithEnd S y₁ ≤ suffixWithEnd S y₂ := by
  dsimp only [rankFwd]
  rw [← not_lt, ← not_lt]
  refine not_congr ⟨fun hlt => ?_, fun hlt => ?_⟩
  · by_contra hge
    have hsub : (A.filter fun z => suffixWithEnd S z < suffixWithEnd S y₁) ⊆
        (A.filter fun z => suffixWithEnd S z < suffixWithEnd S y₂) := fun z hz => by
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, lt_of_lt_of_le hz.2 (le_of_not_gt hge)⟩
    have := Finset.card_le_card hsub
    omega
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz => by
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans hlt⟩, fun heq => ?_⟩
    have hmem : y₂ ∈ A.filter fun z => suffixWithEnd S z < suffixWithEnd S y₁ :=
      Finset.mem_filter.mpr ⟨hy₂, hlt⟩
    rw [← heq, Finset.mem_filter] at hmem
    exact lt_irrefl _ hmem.2

theorem rankRev_lt_card [LinearOrder α] {S : List α} {A : Finset ℕ} {y : ℕ} (hy : y ∈ A) :
    rankRev S A y < A.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
  have hmem : y ∈ A.filter fun z => revPrefixWithEnd S z < revPrefixWithEnd S y := by
    rwa [heq]
  exact lt_irrefl _ (Finset.mem_filter.mp hmem).2

theorem rankFwd_lt_card [LinearOrder α] {S : List α} {A : Finset ℕ} {y : ℕ} (hy : y ∈ A) :
    rankFwd S A y < A.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
  have hmem : y ∈ A.filter fun z => suffixWithEnd S z < suffixWithEnd S y := by
    rwa [heq]
  exact lt_irrefl _ (Finset.mem_filter.mp hmem).2

/-- Contiguous rank interval `R₁` in the reverse sparse suffix tree for prefix `u`
(`main.tex` line 324). -/
def revRankRange [LinearOrder α] (S : List α) (A : Finset ℕ) (u : List α) : Option (ℕ × ℕ) :=
  let M := A.filter fun y => u.map WithBot.some <+: revPrefixWithEnd S y
  if h : M.Nonempty then
    some ((M.image (rankRev S A)).min' (h.image _), (M.image (rankRev S A)).max' (h.image _))
  else none

/-- Contiguous rank interval `R₂` in the forward sparse suffix tree for prefix `v`
(`main.tex` line 325). -/
def fwdRankRange [LinearOrder α] (S : List α) (A : Finset ℕ) (v : List α) : Option (ℕ × ℕ) :=
  let M := A.filter fun y => v.map WithBot.some <+: suffixWithEnd S y
  if h : M.Nonempty then
    some ((M.image (rankFwd S A)).min' (h.image _), (M.image (rankFwd S A)).max' (h.image _))
  else none

/-- Exact rank-interval characterization for the reverse sparse suffix tree (`R₁`). -/
theorem mem_revRankRange_iff [LinearOrder α] {S : List α} {A : Finset ℕ}
    (u : List α) {y : ℕ} (hy : y ∈ A) :
    u <+: (slice S 0 y).reverse ↔
      ∃ r, revRankRange S A u = some r ∧ r.1 ≤ rankRev S A y ∧ rankRev S A y ≤ r.2 := by
  rw [← map_some_prefix_revPrefixWithEnd_iff]
  let M := A.filter fun z => u.map WithBot.some <+: revPrefixWithEnd S z
  constructor
  · intro hpre
    have hyM : y ∈ M := Finset.mem_filter.mpr ⟨hy, hpre⟩
    have hne : M.Nonempty := ⟨y, hyM⟩
    refine ⟨((M.image (rankRev S A)).min' (hne.image _),
      (M.image (rankRev S A)).max' (hne.image _)), ?_, ?_, ?_⟩
    · simp only [revRankRange, M, dite_eq_left hne]
    · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hyM)
    · exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hyM)
  · rintro ⟨r, hrange, hlo, hhi⟩
    dsimp only [revRankRange] at hrange
    split_ifs at hrange with hne
    have hr := Option.some.inj hrange
    subst hr
    obtain ⟨y₁, hy₁M, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image (rankRev S A)))
    obtain ⟨y₃, hy₃M, hmax⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hne.image (rankRev S A)))
    have hy₁ := Finset.mem_filter.mp hy₁M
    have hy₃ := Finset.mem_filter.mp hy₃M
    have h12 : revPrefixWithEnd S y₁ ≤ revPrefixWithEnd S y :=
      (rankRev_le_iff hy).mp (by rw [hmin]; exact hlo)
    have h23 : revPrefixWithEnd S y ≤ revPrefixWithEnd S y₃ :=
      (rankRev_le_iff hy₃.1).mp (by rw [hmax]; exact hhi)
    exact prefix_of_le_of_le_lex (u.map WithBot.some) _ _ _ hy₁.2 hy₃.2 h12 h23

/-- Exact rank-interval characterization for the forward sparse suffix tree (`R₂`). -/
theorem mem_fwdRankRange_iff [LinearOrder α] {S : List α} {A : Finset ℕ}
    (v : List α) {y : ℕ} (hy : y ∈ A) :
    v <+: slice S y S.length ↔
      ∃ r, fwdRankRange S A v = some r ∧ r.1 ≤ rankFwd S A y ∧ rankFwd S A y ≤ r.2 := by
  rw [← map_some_prefix_suffixWithEnd_iff]
  let M := A.filter fun z => v.map WithBot.some <+: suffixWithEnd S z
  constructor
  · intro hpre
    have hyM : y ∈ M := Finset.mem_filter.mpr ⟨hy, hpre⟩
    have hne : M.Nonempty := ⟨y, hyM⟩
    refine ⟨((M.image (rankFwd S A)).min' (hne.image _),
      (M.image (rankFwd S A)).max' (hne.image _)), ?_, ?_, ?_⟩
    · simp only [fwdRankRange, M, dite_eq_left hne]
    · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hyM)
    · exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hyM)
  · rintro ⟨r, hrange, hlo, hhi⟩
    dsimp only [fwdRankRange] at hrange
    split_ifs at hrange with hne
    have hr := Option.some.inj hrange
    subst hr
    obtain ⟨y₁, hy₁M, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image (rankFwd S A)))
    obtain ⟨y₃, hy₃M, hmax⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hne.image (rankFwd S A)))
    have hy₁ := Finset.mem_filter.mp hy₁M
    have hy₃ := Finset.mem_filter.mp hy₃M
    have h12 : suffixWithEnd S y₁ ≤ suffixWithEnd S y :=
      (rankFwd_le_iff hy).mp (by rw [hmin]; exact hlo)
    have h23 : suffixWithEnd S y ≤ suffixWithEnd S y₃ :=
      (rankFwd_le_iff hy₃.1).mp (by rw [hmax]; exact hhi)
    exact prefix_of_le_of_le_lex (v.map WithBot.some) _ _ _ hy₁.2 hy₃.2 h12 h23

/-- The 3D grid point set `Π = { (rank_rev(y), rank(y), y) | y ∈ A }` (`main.tex` line 315). -/
@[expose] def gridPoints [LinearOrder α] (S : List α) (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  A.image fun y => (rankRev S A y, rankFwd S A y, y)

/-- 3D orthogonal box membership `pt ∈ [r1.1, r1.2] × [r2.1, r2.2] × [r3.1, r3.2]`. -/
@[expose] def inBox3D (r1 r2 r3 : ℕ × ℕ) (pt : ℕ × ℕ × ℕ) : Prop :=
  r1.1 ≤ pt.1 ∧ pt.1 ≤ r1.2 ∧
  r2.1 ≤ pt.2.1 ∧ pt.2.1 ≤ r2.2 ∧
  r3.1 ≤ pt.2.2 ∧ pt.2.2 ≤ r3.2

instance (r1 r2 r3 : ℕ × ℕ) (pt : ℕ × ℕ × ℕ) : Decidable (inBox3D r1 r2 r3 pt) := by
  unfold inBox3D; infer_instance

private lemma prefix_reverse_slice_iff {S : List α} {p x y : ℕ}
    (hx : x ≤ S.length) (hy : y ≤ S.length) (hxy : x - p ≤ y) :
    (slice S p x).reverse <+: (slice S 0 y).reverse ↔
      slice S (y - (x - p)) y = slice S p x := by
  constructor
  · rintro ⟨t, ht⟩
    have hrev := congrArg List.reverse ht
    rw [List.reverse_append, List.reverse_reverse, List.reverse_reverse] at hrev
    have ht_len : t.reverse.length = y - (x - p) := by
      have hl := congrArg List.length hrev
      rw [List.length_append, slice_length S hx, slice_length S hy] at hl
      omega
    apply List.ext_getElem?
    intro k
    by_cases hk : k < x - p
    · rw [slice_getElem?, ite_eq_left (by omega), slice_getElem?, ite_eq_left (by omega)]
      have hget := congrArg (fun l => l[y - (x - p) + k]?) hrev
      rw [List.getElem?_append_right (by omega), ht_len] at hget
      have hsub : y - (x - p) + k - (y - (x - p)) = k := by omega
      rw [hsub] at hget
      rw [slice_getElem?, ite_eq_left (by omega), slice_getElem?, ite_eq_left (by omega),
        Nat.zero_add] at hget
      exact hget.symm
    · rw [slice_getElem?, ite_eq_right (by omega), slice_getElem?, ite_eq_right (by omega)]
  · intro heq
    have hsplit : slice S 0 y = slice S 0 (y - (x - p)) ++ slice S (y - (x - p)) y :=
      (slice_append_slice S (Nat.zero_le _) (by omega)).symm
    rw [hsplit, heq, List.reverse_append]
    exact ⟨(slice S 0 (y - (x - p))).reverse, rfl⟩

private lemma prefix_suffix_slice_iff {S : List α} {v : List α} {y : ℕ} (hy : y ≤ S.length) :
    v <+: slice S y S.length ↔ y + v.length ≤ S.length ∧ slice S y (y + v.length) = v := by
  constructor
  · rintro ⟨t, ht⟩
    have hlen : y + v.length ≤ S.length := by
      have hl := congrArg List.length ht
      rw [List.length_append, slice_length S le_rfl] at hl
      omega
    refine ⟨hlen, ?_⟩
    apply List.ext_getElem?
    intro k
    by_cases hk : k < v.length
    · rw [slice_getElem?, ite_eq_left (by omega)]
      have hget := congrArg (fun l => l[k]?) ht
      rw [List.getElem?_append_left hk, slice_getElem?, ite_eq_left (by omega)] at hget
      exact hget.symm
    · rw [slice_getElem?, ite_eq_right (by omega), List.getElem?_eq_none (by omega)]
  · rintro ⟨hlen, heq⟩
    have hsplit : slice S y S.length =
        slice S y (y + v.length) ++ slice S (y + v.length) S.length :=
      (slice_append_slice S (by omega) hlen).symm
    rw [hsplit, heq]
    exact ⟨slice S (y + v.length) S.length, rfl⟩

/-- **Lemma 3.1 (`\label{lem:sst3d}`, core 3D range equivalence)**:
a position `j` is an anchored occurrence of `q` if and only if the anchor `y = j + (x - p) ∈ A`
maps to a point in `Π = gridPoints S A` lying in the 3D orthogonal range
`R₁ × R₂ × [t + (x - p), t' - (p' - x + |a|)]`. -/
theorem anchoredIPM_iff_range3D [LinearOrder α] {S : List α} {A : Finset ℕ}
    (hA : ∀ y ∈ A, y ≤ S.length) {q : AnchoredIPMQuery α} (hq : q.Valid S A) (j : ℕ) :
    IsAnchoredOcc S A q j ↔
      ∃ r1 r2,
        revRankRange S A (slice S q.p q.x).reverse = some r1 ∧
        fwdRankRange S A (slice S q.x q.p' ++ q.a.toList) = some r2 ∧
        q.t + (q.x - q.p) + (q.p' - q.x + q.a.toList.length) ≤ q.t' ∧
        j + (q.x - q.p) ∈ A ∧
        inBox3D r1 r2
          (q.t + (q.x - q.p), q.t' - (q.p' - q.x + q.a.toList.length))
          (rankRev S A (j + (q.x - q.p)), rankFwd S A (j + (q.x - q.p)), j + (q.x - q.p)) := by
  obtain ⟨hpx, hxp', hp'n, htt', ht'n, _⟩ := hq
  let P := extendedPattern S q.p q.p' q.a
  have hPlen : P.length = (q.p' - q.p) + q.a.toList.length := extendedPattern_length S hp'n q.a
  let y := j + (q.x - q.p)
  let L := q.x - q.p
  let R := q.p' - q.x + q.a.toList.length
  have hy_def : y = j + L := rfl
  have hL_def : L = q.x - q.p := rfl
  have hR_def : R = q.p' - q.x + q.a.toList.length := rfl
  have hLR : L + R = P.length := by omega
  constructor
  · rintro ⟨htj, hjt', hocc, hyA⟩
    have hy_le : y ≤ S.length := hA y hyA
    have hsplitP : P = slice S q.p q.x ++ (slice S q.x q.p' ++ q.a.toList) := by
      simp only [P, extendedPattern, ← List.append_assoc, slice_append_slice S hpx hxp']
    have hocc_slice : slice S j (j + P.length) = P := hocc.2
    have hleft : slice S j y = slice S q.p q.x := by
      have h1 : slice S j y = slice (slice S j (j + P.length)) 0 L := by
        rw [slice_slice S (by omega)]; simp only [Nat.add_zero]; rfl
      rw [h1, hocc_slice, hsplitP]
      have hlen1 : (slice S q.p q.x).length = L := slice_length S (by omega)
      rw [← hlen1, slice_append_prefix]
    have hright : slice S y (y + R) = slice S q.x q.p' ++ q.a.toList := by
      have h1 : slice S y (y + R) = slice (slice S j (j + P.length)) L (L + R) := by
        rw [slice_slice S (by omega)]; congr 1; omega
      rw [h1, hocc_slice, hsplitP]
      have hlen1 : (slice S q.p q.x).length = L := slice_length S (by omega)
      have hlen2 : (slice S q.x q.p' ++ q.a.toList).length = R := by
        rw [List.length_append, slice_length S hp'n]
      rw [← hlen1, ← hlen2, slice_append_suffix]
    have hpre_rev : (slice S q.p q.x).reverse <+: (slice S 0 y).reverse :=
      (prefix_reverse_slice_iff (by omega) hy_le (by omega)).mpr (by
        have : y - L = j := by omega
        rwa [this])
    have hpre_fwd : slice S q.x q.p' ++ q.a.toList <+: slice S y S.length :=
      (prefix_suffix_slice_iff hy_le).mpr (by
        have hlen2 : (slice S q.x q.p' ++ q.a.toList).length = R := by
          rw [List.length_append, slice_length S hp'n]
        rw [hlen2]
        exact ⟨by have : j + P.length ≤ q.t' := hjt'; omega, hright⟩)
    obtain ⟨r1, hr1, hr1lo, hr1hi⟩ := (mem_revRankRange_iff _ hyA).mp hpre_rev
    obtain ⟨r2, hr2, hr2lo, hr2hi⟩ := (mem_fwdRankRange_iff _ hyA).mp hpre_fwd
    have hjt'_ex : j + P.length ≤ q.t' := hjt'
    refine ⟨r1, r2, hr1, hr2, by omega, hyA, hr1lo, hr1hi, hr2lo, hr2hi, ?_, ?_⟩
    · change q.t + L ≤ y; omega
    · change y ≤ q.t' - R; omega
  · rintro ⟨r1, r2, hr1, hr2, hfit, hyA, hr1lo, hr1hi, hr2lo, hr2hi, hy3lo, hy3hi⟩
    have hy_le : y ≤ S.length := hA y hyA
    have hy3lo' : q.t + L ≤ y := hy3lo
    have hy3hi' : y ≤ q.t' - R := hy3hi
    have hpre_rev := (mem_revRankRange_iff _ hyA).mpr ⟨r1, hr1, hr1lo, hr1hi⟩
    have hpre_fwd := (mem_fwdRankRange_iff _ hyA).mpr ⟨r2, hr2, hr2lo, hr2hi⟩
    have hleft : slice S j y = slice S q.p q.x := by
      have := (prefix_reverse_slice_iff (by omega) hy_le (by omega)).mp hpre_rev
      have heq : y - L = j := by omega
      rwa [heq] at this
    have hright : slice S y (y + R) = slice S q.x q.p' ++ q.a.toList := by
      have ⟨_, h⟩ := (prefix_suffix_slice_iff hy_le).mp hpre_fwd
      have hlen2 : (slice S q.x q.p' ++ q.a.toList).length = R := by
        rw [List.length_append, slice_length S hp'n]
      rwa [hlen2] at h
    have hjt_le : j + P.length ≤ q.t' := by omega
    have hjn_le : j + P.length ≤ S.length := by omega
    refine ⟨by omega, hjt_le, ⟨hjn_le, ?_⟩, hyA⟩
    have hcomb : slice S j (j + P.length) = slice S j y ++ slice S y (y + R) := by
      have : j + P.length = y + R := by omega
      rw [this]
      exact (slice_append_slice S (by omega) (by omega)).symm
    rw [hcomb, hleft, hright, extendedPattern, ← List.append_assoc, slice_append_slice S hpx hxp']

/-- Existential witness form of Lemma 3.1: there exists an anchored occurrence iff the 3D
orthogonal box contains a point `pt ∈ gridPoints S A`, in which case `pt.2.2 - (q.x - q.p)` is
an exact witness occurrence! -/
theorem exists_anchoredOcc_iff_range3D [LinearOrder α] {S : List α} {A : Finset ℕ}
    (hA : ∀ y ∈ A, y ≤ S.length) {q : AnchoredIPMQuery α} (hq : q.Valid S A) :
    (∃ j, IsAnchoredOcc S A q j) ↔
      ∃ r1 r2,
        revRankRange S A (slice S q.p q.x).reverse = some r1 ∧
        fwdRankRange S A (slice S q.x q.p' ++ q.a.toList) = some r2 ∧
        q.t + (q.x - q.p) + (q.p' - q.x + q.a.toList.length) ≤ q.t' ∧
        ∃ pt ∈ gridPoints S A,
          inBox3D r1 r2 (q.t + (q.x - q.p), q.t' - (q.p' - q.x + q.a.toList.length)) pt := by
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨r1, r2, hr1, hr2, hfit, hyA, hbox⟩ := (anchoredIPM_iff_range3D hA hq j).mp hj
    exact ⟨r1, r2, hr1, hr2, hfit, _, Finset.mem_image_of_mem _ hyA, hbox⟩
  · rintro ⟨r1, r2, hr1, hr2, hfit, pt, hpt, hbox⟩
    obtain ⟨y, hyA, rfl⟩ := Finset.mem_image.mp hpt
    have hylo : q.t + (q.x - q.p) ≤ y := hbox.2.2.2.2.1
    let j := y - (q.x - q.p)
    have hj_eq : j + (q.x - q.p) = y := by omega
    refine ⟨j, (anchoredIPM_iff_range3D hA hq j).mpr ⟨r1, r2, hr1, hr2, hfit, ?_, ?_⟩⟩
    · rwa [hj_eq]
    · rwa [hj_eq]

end AnchoredIPMDef

section AnchoredIPMProgram

variable {α : Type u}

/-- Primitive operations of the Lemma 3.1 data structure:
1. `predLeaf x`: static predecessor lookup (`Fact 2.6`) retrieving the leaf handle of `x ∈ A`;
2. `waqRev leaf len`: weighted ancestor query on the reverse sparse suffix tree `bd` (`Fact 2.7`)
   returning the rank interval `R₁` of the length-`len` ancestor of `leaf`;
3. `waqFwd leaf len a`: weighted ancestor + edge-label predecessor query on the forward sparse
   suffix tree `fd` (`Facts 2.7, 2.6`) returning `R₂` for the length-`len` prefix plus `a`;
4. `range3D r1 r2 r3`: 3D orthogonal range emptiness with witness (`Fact 2.9`). -/
inductive AnchoredIPMOpCmd (α : Type u) : Type u
  | predLeaf (x : ℕ)
  | waqRev (leaf len : ℕ)
  | waqFwd (leaf len : ℕ) (a : Option α)
  | range3D (r1 r2 r3 : ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Response type for each `AnchoredIPMOpCmd`. -/
abbrev AnchoredIPMOpResp : AnchoredIPMOpCmd α → Type
  | .predLeaf _ => Option ℕ
  | .waqRev _ _ => Option (ℕ × ℕ)
  | .waqFwd _ _ _ => Option (ℕ × ℕ)
  | .range3D _ _ _ => Option (ℕ × ℕ × ℕ)

/-- Polynomial functor of Lemma 3.1 primitive data-structure queries. -/
abbrev AnchoredIPMOp (α : Type u) : PFunctor.{u, 0} :=
  ⟨AnchoredIPMOpCmd α, AnchoredIPMOpResp⟩

/-- Executable `PFunctor.FreeM` query algorithm for **Lemma 3.1**:
retrieves the anchor leaf via predecessor, finds rank intervals `R₁` and `R₂` via weighted
ancestor queries on `bd` and `fd`, and queries the 3D orthogonal range structure once. -/
@[expose] def anchoredIPMProg (q : AnchoredIPMQuery α) :
    (AnchoredIPMOp α).FreeM (Option ℕ) :=
  let L := q.x - q.p
  let R := q.p' - q.x + q.a.toList.length
  if q.t + L + R ≤ q.t' then
    PFunctor.FreeM.liftBind (.predLeaf q.x) fun
      | none => .pure none
      | some leaf =>
        PFunctor.FreeM.liftBind (.waqRev leaf L) fun
          | none => .pure none
          | some r1 =>
            PFunctor.FreeM.liftBind (.waqFwd leaf (q.p' - q.x) q.a) fun
              | none => .pure none
              | some r2 =>
                PFunctor.FreeM.liftBind (.range3D r1 r2 (q.t + L, q.t' - R)) fun
                  | none => .pure none
                  | some pt => .pure (some (pt.2.2 - L))
  else
    .pure none

/-- Query-count profile `(pred, waqRev, waqFwd, range3D)` for an `AnchoredIPMOp` program. -/
@[ext]
structure AnchoredIPMCounts where
  /-- Number of static predecessor leaf lookups. -/
  pred : ℕ
  /-- Number of reverse-tree weighted ancestor queries. -/
  waqRev : ℕ
  /-- Number of forward-tree weighted ancestor + edge queries. -/
  waqFwd : ℕ
  /-- Number of 3D orthogonal range emptiness queries. -/
  range3D : ℕ
  deriving DecidableEq, Repr

/-- Count primitive queries issued along the execution of an `AnchoredIPMOp` program against an
oracle `interp`. -/
@[expose] def countAnchoredOps {β : Type}
    (interp : (c : AnchoredIPMOpCmd α) → AnchoredIPMOpResp c) :
    (AnchoredIPMOp α).FreeM β → AnchoredIPMCounts
  | .pure _ => ⟨0, 0, 0, 0⟩
  | .liftBind c cont =>
    let rest := countAnchoredOps interp (cont (interp c))
    match c with
    | .predLeaf _ => { rest with pred := rest.pred + 1 }
    | .waqRev _ _ => { rest with waqRev := rest.waqRev + 1 }
    | .waqFwd _ _ _ => { rest with waqFwd := rest.waqFwd + 1 }
    | .range3D _ _ _ => { rest with range3D := rest.range3D + 1 }

/-- Evaluate an `AnchoredIPMOp` program against a deterministic oracle `interp`. -/
@[expose] def evalAnchoredOps {β : Type}
    (interp : (c : AnchoredIPMOpCmd α) → AnchoredIPMOpResp c) :
    (AnchoredIPMOp α).FreeM β → β
  | .pure b => b
  | .liftBind c cont => evalAnchoredOps interp (cont (interp c))

/-- Exact primitive query count of `anchoredIPMProg`: at most 1 `predLeaf`, 1 `waqRev`,
1 `waqFwd`, and 1 `range3D` query on EVERY input and oracle (`main.tex` lines 317–329). -/
theorem anchoredIPMProg_counts (interp : (c : AnchoredIPMOpCmd α) → AnchoredIPMOpResp c)
    (q : AnchoredIPMQuery α) :
    let c := countAnchoredOps interp (anchoredIPMProg q)
    c.pred ≤ 1 ∧ c.waqRev ≤ 1 ∧ c.waqFwd ≤ 1 ∧ c.range3D ≤ 1 := by
  dsimp only [anchoredIPMProg]
  split_ifs
  · dsimp only [countAnchoredOps]
    cases interp (.predLeaf q.x) with
    | none => simp [countAnchoredOps]
    | some leaf =>
      dsimp only [countAnchoredOps]
      cases interp (.waqRev leaf (q.x - q.p)) with
      | none => simp [countAnchoredOps]
      | some r1 =>
        dsimp only [countAnchoredOps]
        cases interp (.waqFwd leaf (q.p' - q.x) q.a) with
        | none => simp [countAnchoredOps]
        | some r2 =>
          dsimp only [countAnchoredOps]
          cases interp (.range3D r1 r2
              (q.t + (q.x - q.p), q.t' - (q.p' - q.x + q.a.toList.length))) with
          | none => simp [countAnchoredOps]
          | some pt => simp [countAnchoredOps]
  · simp [countAnchoredOps]

/-- Unconditional concrete oracle implementing the Lemma 3.1 primitives directly from `S` and `A`
(zero axioms, zero hypotheses). -/
noncomputable def concreteAnchoredOracle [LinearOrder α] (S : List α) (A : Finset ℕ) :
    (c : AnchoredIPMOpCmd α) → AnchoredIPMOpResp c
  | .predLeaf x => if x ∈ A then some x else none
  | .waqRev leaf len => revRankRange S A (slice S (leaf - len) leaf).reverse
  | .waqFwd leaf len a => fwdRankRange S A (slice S leaf (leaf + len) ++ a.toList)
  | .range3D r1 r2 r3 =>
    let hits := (gridPoints S A).filter (inBox3D r1 r2 r3)
    if h : hits.Nonempty then some h.choose else none

/-- **Lemma 3.1 (`\label{lem:sst3d}`, unconditional correctness)**:
evaluating `anchoredIPMProg q` on `concreteAnchoredOracle S A` is sound and complete for
`IsAnchoredOcc S A q`: it returns `some j` iff an anchored occurrence exists, and any returned
`j` satisfies `IsAnchoredOcc S A q j`. -/
theorem anchoredIPMProg_spec [LinearOrder α] {S : List α} {A : Finset ℕ}
    (hA : ∀ y ∈ A, y ≤ S.length) {q : AnchoredIPMQuery α} (hq : q.Valid S A) :
    let res := evalAnchoredOps (concreteAnchoredOracle S A) (anchoredIPMProg q)
    (∀ j, res = some j → IsAnchoredOcc S A q j) ∧
    (res = none → ∀ j, ¬ IsAnchoredOcc S A q j) := by
  have hpx := hq.1
  have hxp' := hq.2.1
  have hxA := hq.2.2.2.2.2
  have hsub1 : q.x - (q.x - q.p) = q.p := by omega
  have hsub2 : q.x + (q.p' - q.x) = q.p' := by omega
  let L := q.x - q.p
  let R := q.p' - q.x + q.a.toList.length
  dsimp only [anchoredIPMProg]
  by_cases hfit : q.t + L + R ≤ q.t'
  · rw [ite_eq_left hfit]
    dsimp only [evalAnchoredOps, concreteAnchoredOracle]
    rw [ite_eq_left hxA]
    dsimp only [evalAnchoredOps, concreteAnchoredOracle]
    rw [hsub1]
    cases hr1 : revRankRange S A (slice S q.p q.x).reverse with
    | none =>
      dsimp only [evalAnchoredOps]
      refine ⟨fun _ h => absurd h (by simp), fun _ j hj => ?_⟩
      obtain ⟨r1, _, h1, _⟩ := (anchoredIPM_iff_range3D hA hq j).mp hj
      rw [hr1] at h1; cases h1
    | some r1 =>
      dsimp only [evalAnchoredOps, concreteAnchoredOracle]
      rw [hsub2]
      cases hr2 : fwdRankRange S A (slice S q.x q.p' ++ q.a.toList) with
      | none =>
        dsimp only [evalAnchoredOps]
        refine ⟨fun _ h => absurd h (by simp), fun _ j hj => ?_⟩
        obtain ⟨_, r2, _, h2, _⟩ := (anchoredIPM_iff_range3D hA hq j).mp hj
        rw [hr2] at h2; cases h2
      | some r2 =>
        dsimp only [evalAnchoredOps, concreteAnchoredOracle]
        let hits := (gridPoints S A).filter (inBox3D r1 r2 (q.t + L, q.t' - R))
        by_cases hne : hits.Nonempty
        · rw [dite_eq_left hne]
          dsimp only [evalAnchoredOps]
          refine ⟨fun j hj => ?_, fun h => absurd h (by simp)⟩
          have hmem := Finset.mem_filter.mp hne.choose_spec
          obtain ⟨y, hyA, hyeq⟩ := Finset.mem_image.mp hmem.1
          have hbox : inBox3D r1 r2 (q.t + L, q.t' - R) (rankRev S A y, rankFwd S A y, y) := by
            simpa only [← hyeq] using hmem.2
          have hjeq : y - L = j := by
            have := Option.some.inj hj
            simpa only [← hyeq] using this
          have hy_ge : q.t + L ≤ y := hbox.2.2.2.2.1
          have hjl : j + L = y := by omega
          exact (anchoredIPM_iff_range3D hA hq j).mpr
            ⟨r1, r2, hr1, hr2, hfit, by rwa [hjl], by rwa [hjl]⟩
        · rw [dite_eq_right hne]
          dsimp only [evalAnchoredOps]
          refine ⟨fun _ h => absurd h (by simp), fun _ j hj => ?_⟩
          obtain ⟨r1', r2', hr1', hr2', _, hyA, hbox⟩ := (anchoredIPM_iff_range3D hA hq j).mp hj
          rw [hr1] at hr1'; rw [hr2] at hr2'
          cases Option.some.inj hr1'
          cases Option.some.inj hr2'
          exact hne ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hyA, hbox⟩⟩
  · rw [ite_eq_right hfit]
    dsimp only [evalAnchoredOps]
    refine ⟨fun _ h => absurd h (by simp), fun _ j hj => ?_⟩
    obtain ⟨_, _, _, _, hfit', _⟩ := (anchoredIPM_iff_range3D hA hq j).mp hj
    exact hfit hfit'

/-- **Lemma 3.1 (`\label{lem:sst3d}`, complexity composition)**:
combining the preprocessing, extra space, and query times of sparse suffix trees (`Fact 2.2`),
static predecessor (`Fact 2.6`), weighted ancestor queries (`Fact 2.7`), and 3D range emptiness
(`Fact 2.9`) for `k = |A|` anchors gives:
- build time `≤ 2C * n * log_k n + 6C * k * log^4 k * log log k`,
- extra space `≤ 8C * k * log k * (log log k)^3`,
- query time `≤ 7C * (log log n)^3` (for `log log n ≥ 1` and `k ≤ n`). -/
theorem lemma_anchored_ipm_complexity
    {n k L_sst L_k LL_k LL_n : ℕ}
    (hLL_le : LL_k ≤ LL_n) (hLL_pos : 1 ≤ LL_n)
    (hL_k : 1 ≤ L_k) (hLL_k : 1 ≤ LL_k)
    {t_sst t_3d t_pred_pre t_waq_pre : ℕ}
    {s_sst s_3d s_pred s_waq : ℕ}
    {q_pred q_waq q_3d : ℕ}
    {C : ℕ}
    (ht_sst : t_sst ≤ C * (n * L_sst))
    (ht_3d : t_3d ≤ C * (k * L_k ^ 4 * LL_k))
    (ht_pred_pre : t_pred_pre ≤ C * k)
    (ht_waq_pre : t_waq_pre ≤ C * k)
    (hs_sst : s_sst ≤ C * k)
    (hs_3d : s_3d ≤ C * (k * L_k * LL_k ^ 3))
    (hs_pred : s_pred ≤ C * k)
    (hs_waq : s_waq ≤ C * k)
    (hq_pred : q_pred ≤ C * LL_n)
    (hq_waq : q_waq ≤ C * LL_k)
    (hq_3d : q_3d ≤ C * (LL_n + LL_k ^ 3)) :
    (2 * t_sst + t_3d + 3 * t_pred_pre + 2 * t_waq_pre ≤
      2 * C * (n * L_sst) + 6 * C * (k * L_k ^ 4 * LL_k)) ∧
    (2 * s_sst + s_3d + 3 * s_pred + 2 * s_waq ≤
      8 * C * (k * L_k * LL_k ^ 3)) ∧
    (3 * q_pred + 2 * q_waq + q_3d ≤
      7 * C * LL_n ^ 3) := by
  have hk_le_build : k ≤ k * L_k ^ 4 * LL_k := by
    have h1 : 1 ≤ L_k ^ 4 * LL_k := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    calc k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * (L_k ^ 4 * LL_k) := Nat.mul_le_mul_left k h1
      _ = k * L_k ^ 4 * LL_k := (Nat.mul_assoc k _ _).symm
  have hk_le_space : k ≤ k * L_k * LL_k ^ 3 := by
    have h1 : 1 ≤ L_k * LL_k ^ 3 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    calc k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * (L_k * LL_k ^ 3) := Nat.mul_le_mul_left k h1
      _ = k * L_k * LL_k ^ 3 := (Nat.mul_assoc k _ _).symm
  have hLL_le_cube : LL_n ≤ LL_n ^ 3 := by
    have hsq : LL_n ≤ LL_n * LL_n := Nat.le_mul_of_pos_right LL_n (by omega)
    have hcu : LL_n * LL_n ≤ LL_n * LL_n * LL_n := Nat.le_mul_of_pos_right _ (by omega)
    calc LL_n ≤ LL_n * LL_n * LL_n := hsq.trans hcu
      _ = LL_n ^ 3 := by ring
  have hLLk_le_cube : LL_k ^ 3 ≤ LL_n ^ 3 := Nat.pow_le_pow_left hLL_le 3
  refine ⟨?_, ?_, ?_⟩
  · calc 2 * t_sst + t_3d + 3 * t_pred_pre + 2 * t_waq_pre
        ≤ 2 * (C * (n * L_sst)) + C * (k * L_k ^ 4 * LL_k) + 3 * (C * k) + 2 * (C * k) := by
          omega
      _ ≤ 2 * (C * (n * L_sst)) + C * (k * L_k ^ 4 * LL_k) +
          5 * (C * (k * L_k ^ 4 * LL_k)) := by
          have := Nat.mul_le_mul_left C hk_le_build
          omega
      _ = 2 * C * (n * L_sst) + 6 * C * (k * L_k ^ 4 * LL_k) := by ring
  · calc 2 * s_sst + s_3d + 3 * s_pred + 2 * s_waq
        ≤ 2 * (C * k) + C * (k * L_k * LL_k ^ 3) + 3 * (C * k) + 2 * (C * k) := by omega
      _ ≤ C * (k * L_k * LL_k ^ 3) + 7 * (C * (k * L_k * LL_k ^ 3)) := by
          have := Nat.mul_le_mul_left C hk_le_space
          omega
      _ = 8 * C * (k * L_k * LL_k ^ 3) := by ring
  · calc 3 * q_pred + 2 * q_waq + q_3d
        ≤ 3 * (C * LL_n) + 2 * (C * LL_k) + C * (LL_n + LL_k ^ 3) := by omega
      _ ≤ 3 * (C * LL_n ^ 3) + 2 * (C * LL_n ^ 3) + C * (LL_n ^ 3 + LL_n ^ 3) := by
          have h1 := Nat.mul_le_mul_left C hLL_le_cube
          have h2 := Nat.mul_le_mul_left C (hLL_le.trans hLL_le_cube)
          have h3 := Nat.mul_le_mul_left C (Nat.add_le_add hLL_le_cube hLLk_le_cube)
          omega
      _ = 7 * C * LL_n ^ 3 := by ring

end AnchoredIPMProgram

end Papers.arxiv_2404_17502
