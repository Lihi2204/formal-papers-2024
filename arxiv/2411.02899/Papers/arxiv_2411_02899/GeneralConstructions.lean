module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, "Codes with restricted
   overlaps: expandability, constructions, and bounds", arXiv:2411.02899 (v1),
   https://arxiv.org/abs/2411.02899, DOI: https://doi.org/10.1007/s12190-025-02441-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Papers.arxiv_2411_02899.Preliminaries

/-!
# General Constructions of Overlap-Free and Weakly Mutually Uncorrelated Codes

This module formalizes the general constructions of weakly mutually uncorrelated block codes,
`(t₁, t₂)`-overlap-free block codes, expanded `(t₁, t₂)`-overlap-free block codes, and
simultaneously `(1, k)`- and `(n - k, n - 1)`-overlap-free block codes from the second half of
Section 4 (lines 315--373) of Lidija Stanovnik, *"Codes with restricted overlaps: expandability,
constructions, and bounds"* (`arXiv:2411.02899v1`), under standard Lean axioms.

## Main declarations

- `kWMUIndexSet`, `kWMUTerm`, `kWMUCode`, `isWeaklyMutuallyUncorrelated_kWMUCode`,
  `disjoint_kWMUTerm`, `card_kWMUCode`: Construction 3 (expanded `(k + 1)`-weakly mutually
  uncorrelated codes of length `n + k` from Fimmel--Stanovnik partition families), pairwise
  disjointness of its summands, and the exact cardinality formula.
- `t1t2Code`, `isOverlapFreeCode_t1t2Code`, `isOverlapFreeCode_t1t2Code_of_lt`,
  `isOverlapFreeCode_t1t2Code_of_le`, `card_t1t2Code`: Construction 4 (`C = X Σ^{t₁ - 1}`
  yielding `(t₁, t₂)`-overlap-free codes of length `n` from `(1, t₂)`-overlap-free or
  non-overlapping codes of length `n - t₁ + 1`).
- `expandedT1T2Term`, `expandedT1T2Code`, `isOverlapFreeCode_expandedT1T2Code`: Construction 5
  (expanded `(t₁, t₂)`-overlap-free codes indexed by compositions of `n - k - s`).
- `simultaneousTerm`, `simultaneousCode`, `isSimultaneousOverlapFreeCode_simultaneousCode`,
  `disjoint_simultaneousTerm`, `card_simultaneousCode`: Construction 6 (codes of length `n` that
  are simultaneously `(1, k)`-overlap-free and `(n - k, n - 1)`-overlap-free), unique decodability
  of composition right-factors, pairwise disjointness, and the exact cardinality formula.
- `nonempty_kWMUCode_example`, `nonempty_expandedT1T2Code_example`,
  `nonempty_simultaneousCode_example`: concrete non-vacuity witnesses on `exampleLRFamily` for
  Constructions 3, 5, and 6.

## Source correspondence

- Section 4, Construction 3 and lines 319--338: `kWMUIndexSet`, `kWMUTerm`, `kWMUCode`,
  `isWeaklyMutuallyUncorrelated_kWMUCode`, `disjoint_kWMUTerm`, `card_kWMUCode`.
- Section 4, Construction 4 and lines 341--344: `t1t2Code`, `isOverlapFreeCode_t1t2Code_of_lt`,
  `isOverlapFreeCode_t1t2Code_of_le`, `isOverlapFreeCode_t1t2Code`, `card_t1t2Code`.
- Section 4, Construction 5 and lines 349--359: `expandedT1T2Term`, `expandedT1T2Code`,
  `isOverlapFreeCode_expandedT1T2Code`.
- Section 4, Construction 6 and lines 362--373: `simultaneousTerm`, `simultaneousCode`,
  `isSimultaneousOverlapFreeCode_simultaneousCode`, `disjoint_simultaneousTerm`,
  `card_simultaneousCode`.
- Section 2 (`exampleLRFamily`, lines 127--130) & Section 4 non-vacuity witnesses:
  `nonempty_kWMUCode_example`, `nonempty_expandedT1T2Code_example`,
  `nonempty_simultaneousCode_example`.
-/

public section

namespace Papers.arxiv_2411_02899

/-! ### 1. Prefix, suffix, and factor-stripping lemmas for overlaps and partition families -/

section OverlapFactorLemmas
variable {α : Type*}

/-- If `w` is a prefix of `a ++ b` of length at most `a.length`, then `w` is a prefix of `a`. -/
lemma prefix_of_prefix_append_of_length_le {w a b : List α}
    (h : w <+: a ++ b) (hle : w.length ≤ a.length) : w <+: a := by
  rcases h with ⟨s, hs⟩
  have h1 : (a ++ b).take w.length = w := by rw [← hs, List.take_left]
  rw [List.take_append_of_le_length hle] at h1
  rw [← h1]
  exact List.take_prefix _ _

/-- If `w` is a suffix of `a ++ b` of length at most `b.length`, then `w` is a suffix of `b`. -/
lemma suffix_of_suffix_append_of_length_le {w a b : List α}
    (h : w <:+ a ++ b) (hle : w.length ≤ b.length) : w <:+ b := by
  rcases h with ⟨s, hs⟩
  have h1 : (a ++ b).drop ((a ++ b).length - w.length) = w := by
    rw [← hs, List.length_append, Nat.add_sub_cancel_right, List.drop_left]
  have hsub : (a ++ b).length - w.length = a.length + (b.length - w.length) := by
    rw [List.length_append]; omega
  rw [hsub, ← List.drop_drop, List.drop_left] at h1
  rw [← h1]
  exact List.drop_suffix _ _

/-- If `w` is a suffix of `a ++ b` of length strictly exceeding `b.length`, then
`w.take (w.length - b.length)` is both a prefix of `w` and a suffix of `a`. -/
lemma take_prefix_and_suffix_of_suffix_append {w a b : List α}
    (h : w <:+ a ++ b) (hlt : b.length < w.length) :
    w.take (w.length - b.length) <+: w ∧ w.take (w.length - b.length) <:+ a := by
  refine ⟨List.take_prefix _ _, ?_⟩
  rcases h with ⟨s, hs⟩
  have hlen : s.length + (w.length - b.length) = a.length := by
    have := congrArg List.length hs
    rw [List.length_append, List.length_append] at this; omega
  have hdrop : w.drop (w.length - b.length) = b := by
    have h1 : (s ++ w).drop (s.length + (w.length - b.length)) =
        w.drop (w.length - b.length) := by rw [← List.drop_drop, List.drop_left]
    rw [← h1, hs, hlen, List.drop_left]
  have hw : w.take (w.length - b.length) ++ b = w := by
    simpa only [hdrop] using List.take_append_drop (w.length - b.length) w
  exact ⟨s, List.append_cancel_right (by rw [List.append_assoc, hw, hs])⟩

/-- If `w` is a prefix of `a ++ b` of length strictly exceeding `a.length`, then
`w.drop a.length` is both a suffix of `w` and a prefix of `b`. -/
lemma drop_suffix_and_prefix_of_prefix_append {w a b : List α}
    (h : w <+: a ++ b) (hlt : a.length < w.length) :
    w.drop a.length <:+ w ∧ w.drop a.length <+: b := by
  refine ⟨List.drop_suffix _ _, ?_⟩
  rcases h with ⟨s, hs⟩
  have htake : w.take a.length = a := by
    have h1 : (w ++ s).take a.length = w.take a.length :=
      List.take_append_of_le_length (by omega)
    rw [← h1, hs, List.take_left]
  have hw : a ++ w.drop a.length = w := by
    simpa only [htake] using List.take_append_drop a.length w
  exact ⟨s, List.append_cancel_left (by rw [← List.append_assoc, hw, hs])⟩

/-- Stripping a right factor `v₂` of length strictly less than `t` from a directed `t`-overlap
between `u` and `v₁ ++ v₂` produces a shared factor `w` of length `t - v₂.length` that is a prefix
of `u` and a suffix of `v₁`. -/
lemma exists_prefix_suffix_of_hasDirectedOverlap_append_right {t : ℕ} {u v₁ v₂ : List α}
    (h : HasDirectedOverlap t u (v₁ ++ v₂)) (hlt : v₂.length < t) :
    ∃ w : List α, w.length = t - v₂.length ∧ w <+: u ∧ w <:+ v₁ := by
  rw [hasDirectedOverlap_iff_exists_append] at h
  rcases h with ⟨_, p, s₁, s₂, rfl, rfl, hv⟩
  have hp_suf : p <:+ v₁ ++ v₂ := ⟨s₂, hv.symm⟩
  have htake := take_prefix_and_suffix_of_suffix_append hp_suf hlt
  refine ⟨p.take (p.length - v₂.length), List.length_take_of_le (by omega),
    htake.1.trans (List.prefix_append p s₁), htake.2⟩

/-- If `u₁ ++ u₂` has a directed `t`-overlap with `v₁ ++ v₂`, where `v₂.length < t` and
`t - v₂.length ≤ u₁.length`, then `u₁` has a directed `(t - v₂.length)`-overlap with `v₁`. -/
lemma hasDirectedOverlap_of_append_of_lt {t : ℕ} {u₁ u₂ v₁ v₂ : List α}
    (h : HasDirectedOverlap t (u₁ ++ u₂) (v₁ ++ v₂)) (hlt : v₂.length < t)
    (hle : t - v₂.length ≤ u₁.length) :
    HasDirectedOverlap (t - v₂.length) u₁ v₁ := by
  obtain ⟨w, hw_len, hw_pre, hw_suf⟩ :=
    exists_prefix_suffix_of_hasDirectedOverlap_append_right h hlt
  have hw_pre₁ : w <+: u₁ := prefix_of_prefix_append_of_length_le hw_pre (hw_len ▸ hle)
  rcases hw_pre₁ with ⟨s₁, rfl⟩
  rcases hw_suf with ⟨s₂, rfl⟩
  rw [hasDirectedOverlap_iff_exists_append]
  exact ⟨by omega, w, s₁, s₂, hw_len, rfl, rfl⟩

variable [Fintype α] [DecidableEq α] {k : ℕ}

/-- Every word in `wordListProd (as.map F.L)` has length `as.sum` when all parts `a ∈ as` lie in
`[1, k]`. -/
lemma LRFamily.length_of_mem_wordListProd_map_L (F : LRFamily α k) {as : List ℕ}
    (has : ∀ a ∈ as, 1 ≤ a ∧ a ≤ k) {w : List α} (hw : w ∈ wordListProd (as.map F.L)) :
    w.length = as.sum := by
  refine length_of_mem_wordListProd ?_ hw
  rw [List.forall₂_map_left_iff]
  exact List.forall₂_same.mpr (fun a ha u hu ↦ F.length_of_mem_L (has a ha).1 (has a ha).2 hu)

/-- Every word in `wordListProd (bs.map F.R)` has length `bs.sum` when all parts `b ∈ bs` lie in
`[1, k]`. -/
lemma LRFamily.length_of_mem_wordListProd_map_R (F : LRFamily α k) {bs : List ℕ}
    (hbs : ∀ b ∈ bs, 1 ≤ b ∧ b ≤ k) {w : List α} (hw : w ∈ wordListProd (bs.map F.R)) :
    w.length = bs.sum := by
  refine length_of_mem_wordListProd ?_ hw
  rw [List.forall₂_map_left_iff]
  exact List.forall₂_same.mpr (fun b hb u hu ↦ F.length_of_mem_R (hbs b hb).1 (hbs b hb).2 hu)

/-- Any nonempty prefix `w` of a word in `wordListProd (as.map F.L)` (with all `a ∈ as` satisfying
`1 ≤ a ≤ k`) has a nonempty suffix `y <:+ w` that occurs as a prefix of some `l ∈ F.L a`
(`1 ≤ a ≤ k`). -/
lemma LRFamily.exists_suffix_isPrefix_L_of_mem_wordListProd (F : LRFamily α k)
    {as : List ℕ} (has : ∀ a ∈ as, 1 ≤ a ∧ a ≤ k)
    {u : List α} (hu : u ∈ wordListProd (as.map F.L))
    {w : List α} (hw : w ≠ []) (hpre : w <+: u) :
    ∃ y : List α, y ≠ [] ∧ y <:+ w ∧ ∃ a ∈ Finset.Icc 1 k, ∃ l ∈ F.L a, y <+: l := by
  induction as generalizing u w with
  | nil =>
    rw [List.map_nil, wordListProd_nil, Finset.mem_singleton] at hu
    subst hu
    exact False.elim (hw (List.prefix_nil.mp hpre))
  | cons a as ih =>
    rw [List.map_cons, wordListProd_cons, mem_wordSetMul] at hu
    rcases hu with ⟨l, hl, u', hu', rfl⟩
    have ha := has a List.mem_cons_self
    by_cases hle : w.length ≤ l.length
    · refine ⟨w, hw, List.suffix_rfl, a, Finset.mem_Icc.mpr ha, l, hl,
        prefix_of_prefix_append_of_length_le hpre hle⟩
    · push Not at hle
      have hdrop := drop_suffix_and_prefix_of_prefix_append hpre hle
      have hw'_ne : w.drop l.length ≠ [] :=
        List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
      obtain ⟨y, hy_ne, hy_suf, a', ha', l', hl', hy_pre⟩ :=
        ih (fun x hx ↦ has x (List.mem_cons_of_mem a hx)) hu' hw'_ne hdrop.2
      exact ⟨y, hy_ne, hy_suf.trans hdrop.1, a', ha', l', hl', hy_pre⟩

/-- Any nonempty suffix `w` of a word in `wordListProd (bs.map F.R)` (with all `b ∈ bs` satisfying
`1 ≤ b ≤ k`) has a nonempty prefix `z <+: w` that occurs as a suffix of some `r ∈ F.R b`
(`1 ≤ b ≤ k`). -/
lemma LRFamily.exists_prefix_isSuffix_R_of_mem_wordListProd (F : LRFamily α k)
    {bs : List ℕ} (hbs : ∀ b ∈ bs, 1 ≤ b ∧ b ≤ k)
    {v : List α} (hv : v ∈ wordListProd (bs.map F.R))
    {w : List α} (hw : w ≠ []) (hsuf : w <:+ v) :
    ∃ z : List α, z ≠ [] ∧ z <+: w ∧ ∃ b ∈ Finset.Icc 1 k, ∃ r ∈ F.R b, z <:+ r := by
  induction bs generalizing v w with
  | nil =>
    rw [List.map_nil, wordListProd_nil, Finset.mem_singleton] at hv
    subst hv
    exact False.elim (hw (List.suffix_nil.mp hsuf))
  | cons b bs ih =>
    rw [List.map_cons, wordListProd_cons, mem_wordSetMul] at hv
    rcases hv with ⟨r, hr, v', hv', rfl⟩
    have hb := hbs b List.mem_cons_self
    by_cases hle : w.length ≤ v'.length
    · exact ih (fun x hx ↦ hbs x (List.mem_cons_of_mem b hx))
        hv' hw (suffix_of_suffix_append_of_length_le hsuf hle)
    · push Not at hle
      have htake := take_prefix_and_suffix_of_suffix_append hsuf hle
      have hw'_ne : w.take (w.length - v'.length) ≠ [] :=
        List.ne_nil_of_length_pos (by rw [List.length_take]; omega)
      exact ⟨w.take (w.length - v'.length), hw'_ne, htake.1,
        b, Finset.mem_Icc.mpr hb, r, hr, htake.2⟩

/-- For `F : LRFamily α k`, no nonempty word `z` can simultaneously be either a prefix in `F.L a`
(`1 ≤ a ≤ k`) or a proper prefix in `F.lrExtendedSet`, and either a suffix in `F.R b` (`1 ≤ b ≤ k`)
or a proper suffix in `F.lrExtendedSet`. -/
lemma LRFamily.not_prefix_L_or_lrExtendedSet_and_suffix_R_or_lrExtendedSet (F : LRFamily α k)
    {z : List α} (hz : z ≠ [])
    (hpre : (∃ a ∈ Finset.Icc 1 k, ∃ l ∈ F.L a, z <+: l) ∨
      (∃ u ∈ F.lrExtendedSet, z <+: u ∧ z ≠ u))
    (hsuf : (∃ b ∈ Finset.Icc 1 k, ∃ r ∈ F.R b, z <:+ r) ∨
      (∃ v ∈ F.lrExtendedSet, z <:+ v ∧ z ≠ v)) :
    False := by
  have hpre' : (∃ a ∈ Finset.Icc 1 k, z ∈ F.L a) ∨
      (∃ u ∈ F.lrExtendedSet, z <+: u ∧ z ≠ u) := by
    rcases hpre with ⟨a, ha, l, hl, hzl⟩ | h₂
    · by_cases hEq : z = l
      · subst hEq; exact Or.inl ⟨a, ha, hl⟩
      · rw [Finset.mem_Icc] at ha
        exact Or.inr ⟨l, F.mem_lrExtendedSet_of_mem_L ha.1 ha.2 hl, hzl, hEq⟩
    · exact Or.inr h₂
  have hsuf' : (∃ b ∈ Finset.Icc 1 k, z ∈ F.R b) ∨
      (∃ v ∈ F.lrExtendedSet, z <:+ v ∧ z ≠ v) := by
    rcases hsuf with ⟨b, hb, r, hr, hzr⟩ | h₂
    · by_cases hEq : z = r
      · subst hEq; exact Or.inl ⟨b, hb, hr⟩
      · rw [Finset.mem_Icc] at hb
        exact Or.inr ⟨r, F.mem_lrExtendedSet_of_mem_R hb.1 hb.2 hr, hzr, hEq⟩
    · exact Or.inr h₂
  rcases hpre' with ⟨a, ha, hzL⟩ | ⟨u, hu, hzu, hne_u⟩ <;>
    rcases hsuf' with ⟨b, hb, hzR⟩ | ⟨v, hv, hzv, hne_v⟩
  · rw [Finset.mem_Icc] at ha hb
    exact F.not_prefix_and_suffix_L_R ha.1 ha.2 hb.1 hb.2 hzL hzR hz List.prefix_rfl List.suffix_rfl
  · rw [Finset.mem_Icc] at ha
    exact F.not_mem_L_isProperSuffix_lrExtendedSet ha.1 ha.2 hzL hv hzv hne_v
  · rw [Finset.mem_Icc] at hb
    exact F.not_mem_R_isProperPrefix_lrExtendedSet hb.1 hb.2 hzR hu hzu hne_u
  · exact F.not_isProperPrefix_and_isProperSuffix_lrExtendedSet hu hv hz hzu hne_u hzv hne_v

end OverlapFactorLemmas

/-! ### 2. Construction 3: Expanded `(k + 1)`-weakly mutually uncorrelated codes -/

section Construction3
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The index set $\{(i, j) \in [1, n - 1]^2 \mid n \le i + j \le n + k\}$ for the expanded
`(k + 1)`-weakly mutually uncorrelated code of length `n + k`. -/
def kWMUIndexSet (n k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (n - 1) ×ˢ Finset.Icc 1 (n - 1)).filter
    (fun p ↦ n ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ n + k)

lemma kWMUIndexSet_def (n k : ℕ) :
    kWMUIndexSet n k =
      (Finset.Icc 1 (n - 1) ×ˢ Finset.Icc 1 (n - 1)).filter
        (fun p ↦ n ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ n + k) := by rfl

@[simp, grind =] lemma mem_kWMUIndexSet {n k : ℕ} {p : ℕ × ℕ} :
    p ∈ kWMUIndexSet n k ↔
      1 ≤ p.1 ∧ p.1 ≤ n - 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ n - 1 ∧ n ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ n + k := by
  simp only [kWMUIndexSet_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  tauto

/-- The individual summand $L_i R_j \Sigma^{n + k - i - j}$ of the expanded `(k + 1)`-weakly
mutually uncorrelated code of length `n + k` associated with `p = (i, j)`. -/
def kWMUTerm (n k : ℕ) (F : LRFamily α (n - 1)) (p : ℕ × ℕ) : Finset (List α) :=
  wordListProd [F.L p.1, F.R p.2, List.wordsOfLength α (n + k - p.1 - p.2)]

lemma kWMUTerm_def (n k : ℕ) (F : LRFamily α (n - 1)) (p : ℕ × ℕ) :
    kWMUTerm n k F p =
      wordListProd [F.L p.1, F.R p.2, List.wordsOfLength α (n + k - p.1 - p.2)] := by rfl

/-- Explicit membership characterization for `kWMUTerm n k F p`. -/
lemma mem_kWMUTerm {n k : ℕ} {F : LRFamily α (n - 1)} {p : ℕ × ℕ} {w : List α} :
    w ∈ kWMUTerm n k F p ↔
      ∃ l ∈ F.L p.1, ∃ r ∈ F.R p.2, ∃ s : List α,
        s.length = n + k - p.1 - p.2 ∧ l ++ r ++ s = w := by
  simp only [kWMUTerm_def, wordListProd_cons, wordListProd_nil, wordSetMul_singleton_nil,
    ← wordSetMul_assoc, mem_wordSetMul, List.mem_wordsOfLength]
  constructor
  · rintro ⟨_, ⟨l, hl, r, hr, rfl⟩, s, hs, rfl⟩
    exact ⟨l, hl, r, hr, s, hs, rfl⟩
  · rintro ⟨l, hl, r, hr, s, hs, rfl⟩
    exact ⟨l ++ r, ⟨l, hl, r, hr, rfl⟩, s, hs, rfl⟩

/-- The expanded `(k + 1)`-weakly mutually uncorrelated code
$C = \bigcup_{n \le i + j \le n + k} L_i R_j \Sigma^{n + k - i - j}$ of block length `n + k`. -/
def kWMUCode (n k : ℕ) (F : LRFamily α (n - 1)) : Finset (List α) :=
  (kWMUIndexSet n k).biUnion (kWMUTerm n k F)

lemma kWMUCode_def (n k : ℕ) (F : LRFamily α (n - 1)) :
    kWMUCode n k F = (kWMUIndexSet n k).biUnion (kWMUTerm n k F) := by rfl

@[simp, grind =] lemma mem_kWMUCode {n k : ℕ} {F : LRFamily α (n - 1)} {w : List α} :
    w ∈ kWMUCode n k F ↔ ∃ p ∈ kWMUIndexSet n k, w ∈ kWMUTerm n k F p :=
  Finset.mem_biUnion

/-- Every word in `kWMUTerm n k F p` for `p ∈ kWMUIndexSet n k` has length `n + k`. -/
lemma length_of_mem_kWMUTerm {n k : ℕ} {F : LRFamily α (n - 1)} {p : ℕ × ℕ}
    (hp : p ∈ kWMUIndexSet n k) {w : List α} (hw : w ∈ kWMUTerm n k F p) :
    w.length = n + k := by
  rw [mem_kWMUIndexSet] at hp
  rcases mem_kWMUTerm.mp hw with ⟨l, hl, r, hr, s, hs, rfl⟩
  have hl_len := F.length_of_mem_L hp.1 hp.2.1 hl
  have hr_len := F.length_of_mem_R hp.2.2.1 hp.2.2.2.1 hr
  rw [List.length_append, List.length_append, hl_len, hr_len, hs]
  omega

/-- Every codeword in `kWMUCode n k F` has length `n + k`. -/
lemma length_of_mem_kWMUCode {n k : ℕ} {F : LRFamily α (n - 1)} {w : List α}
    (hw : w ∈ kWMUCode n k F) : w.length = n + k := by
  rcases mem_kWMUCode.mp hw with ⟨p, hp, hw_p⟩
  exact length_of_mem_kWMUTerm hp hw_p

/-- The expanded code `kWMUCode n k F` is a `(k + 1)`-weakly mutually uncorrelated block code of
length `n + k`. -/
theorem isWeaklyMutuallyUncorrelated_kWMUCode {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    (F : LRFamily α (n - 1)) :
    IsWeaklyMutuallyUncorrelated (n + k) (k + 1) (kWMUCode n k F) := by
  have hn1 : 1 ≤ n - 1 := Nat.le_sub_one_of_lt hn
  rw [isWeaklyMutuallyUncorrelated_iff, isOverlapFreeCode_iff_not_hasDirectedOverlap]
  refine ⟨fun w hw ↦ length_of_mem_kWMUCode hw, fun t ht₁ ht₂ u hu v hv hdir ↦ ?_⟩
  rcases mem_kWMUCode.mp hu with ⟨⟨p, r⟩, hpr, hu_term⟩
  rcases mem_kWMUCode.mp hv with ⟨⟨i, j⟩, hij, hv_term⟩
  rw [mem_kWMUIndexSet] at hpr hij
  rcases mem_kWMUTerm.mp hu_term with ⟨l_u, hl_u, r_u, hr_u, s_u, hs_u, rfl⟩
  rcases mem_kWMUTerm.mp hv_term with ⟨l_v, hl_v, r_v, hr_v, s_v, hs_v, rfl⟩
  have hlu_len := F.length_of_mem_L hpr.1 hpr.2.1 hl_u
  have hru_len := F.length_of_mem_R hpr.2.2.1 hpr.2.2.2.1 hr_u
  have hlv_len := F.length_of_mem_L hij.1 hij.2.1 hl_v
  have hrv_len := F.length_of_mem_R hij.2.2.1 hij.2.2.2.1 hr_v
  have hu_ext : l_u ++ r_u ∈ F.lrExtendedSet :=
    F.mem_lrExtendedSet_of_mem_wordSetMul hpr.1 hpr.2.1 hpr.2.2.1 hpr.2.2.2.1
      (mem_wordSetMul.mpr ⟨l_u, hl_u, r_u, hr_u, rfl⟩)
  have hv_ext : l_v ++ r_v ∈ F.lrExtendedSet :=
    F.mem_lrExtendedSet_of_mem_wordSetMul hij.1 hij.2.1 hij.2.2.1 hij.2.2.2.1
      (mem_wordSetMul.mpr ⟨l_v, hl_v, r_v, hr_v, rfl⟩)
  obtain ⟨w, hw_len, hw_pre, hw_suf⟩ :=
    exists_prefix_suffix_of_hasDirectedOverlap_append_right hdir (by omega)
  have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hw_ne_v : w ≠ l_v ++ r_v := by
    intro h; have := congrArg List.length h; rw [List.length_append] at this; omega
  by_cases hlt : w.length < p + r
  · have hw_pre_u : w <+: l_u ++ r_u :=
      prefix_of_prefix_append_of_length_le hw_pre (by rw [List.length_append]; omega)
    have hw_ne_u : w ≠ l_u ++ r_u := by
      intro h; have := congrArg List.length h; rw [List.length_append] at this; omega
    exact F.not_isProperPrefix_and_isProperSuffix_lrExtendedSet
      hu_ext hv_ext hw_ne hw_pre_u hw_ne_u hw_suf hw_ne_v
  · push Not at hlt
    have hrv_lt : r_v.length < w.length := by omega
    have htake := take_prefix_and_suffix_of_suffix_append hw_suf hrv_lt
    let w_hat := w.take (w.length - r_v.length)
    have hwhat_len : w_hat.length = w.length - j := by
      rw [List.length_take_of_le (by omega), hrv_len]
    have hwhat_ne : w_hat ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hwhat_pre_u : w_hat <+: l_u ++ r_u :=
      prefix_of_prefix_append_of_length_le (htake.1.trans hw_pre)
        (by rw [List.length_append]; omega)
    have hwhat_ne_u : w_hat ≠ l_u ++ r_u := by
      intro h; have := congrArg List.length h; rw [List.length_append] at this; omega
    have hwhat_ne_lv : w_hat ≠ l_v := by
      intro h; have := congrArg List.length h; omega
    exact F.not_isProperPrefix_and_isProperSuffix_lrExtendedSet
      hu_ext (F.mem_lrExtendedSet_of_mem_L hij.1 (hij.2.1.trans (le_refl (n - 1))) hl_v)
      hwhat_ne hwhat_pre_u hwhat_ne_u htake.2
      (by intro h; have := congrArg List.length h; omega)

private lemma disjoint_kWMUTerm_aux {n k : ℕ} {F : LRFamily α (n - 1)} {p q : ℕ × ℕ}
    (hp : p ∈ kWMUIndexSet n k) (hq : q ∈ kWMUIndexSet n k) {w : List α}
    (hwp : w ∈ kWMUTerm n k F p) (hwq : w ∈ kWMUTerm n k F q)
    (hcase : p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) : False := by
  rw [mem_kWMUIndexSet] at hp hq
  rcases mem_kWMUTerm.mp hwp with ⟨l₁, hl₁, r₁, hr₁, s₁, hs₁, rfl⟩
  rcases mem_kWMUTerm.mp hwq with ⟨l₂, hl₂, r₂, hr₂, s₂, hs₂, heq⟩
  have hl₁_len := F.length_of_mem_L hp.1 hp.2.1 hl₁
  have hr₁_len := F.length_of_mem_R hp.2.2.1 hp.2.2.2.1 hr₁
  have hl₂_len := F.length_of_mem_L hq.1 hq.2.1 hl₂
  have hr₂_len := F.length_of_mem_R hq.2.2.1 hq.2.2.2.1 hr₂
  rcases hcase with hlt | ⟨hEq₁, hlt₂⟩
  · have hl₂_pre : l₂ <+: l₁ ++ (r₁ ++ s₁) := ⟨r₂ ++ s₂, by simpa [List.append_assoc] using heq⟩
    have hdrop := drop_suffix_and_prefix_of_prefix_append hl₂_pre (by omega)
    let y := l₂.drop l₁.length
    have hy_len : y.length = q.1 - p.1 := by simp [y, hl₂_len, hl₁_len]
    have hy_ne : y ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hy_pre_r₁ : y <+: r₁ :=
      prefix_of_prefix_append_of_length_le hdrop.2 (by omega)
    have hy_ne_r₁ : y ≠ r₁ := by
      intro h; have := congrArg List.length h; omega
    have hy_ne_l₂ : y ≠ l₂ := by
      intro h; have := congrArg List.length h; omega
    exact F.not_isProperPrefix_and_isProperSuffix_lrExtendedSet
      (F.mem_lrExtendedSet_of_mem_R hp.2.2.1 hp.2.2.2.1 hr₁)
      (F.mem_lrExtendedSet_of_mem_L hq.1 hq.2.1 hl₂)
      hy_ne hy_pre_r₁ hy_ne_r₁ hdrop.1 hy_ne_l₂
  · have hl_eq : l₁ = l₂ := by
      have h1 : (l₁ ++ r₁ ++ s₁).take p.1 = l₁ := by
        rw [List.append_assoc, ← hl₁_len, List.take_left]
      have h2 : (l₂ ++ r₂ ++ s₂).take p.1 = l₂ := by
        rw [List.append_assoc, hEq₁, ← hl₂_len, List.take_left]
      exact h1.symm.trans ((congrArg (List.take p.1) heq.symm).trans h2)
    subst hl_eq
    have hr_eq : r₂ ++ s₂ = r₁ ++ s₁ :=
      List.append_cancel_left (by simpa only [List.append_assoc] using heq)
    have hr₁_pre : r₁ <+: r₂ ++ s₂ := ⟨s₁, hr_eq.symm⟩
    have hr₁_pre_r₂ : r₁ <+: r₂ :=
      prefix_of_prefix_append_of_length_le hr₁_pre (by omega)
    have hr₁_ne_r₂ : r₁ ≠ r₂ := by
      intro h; have := congrArg List.length h; omega
    exact F.not_mem_R_isProperPrefix_lrExtendedSet hp.2.2.1 hp.2.2.2.1 hr₁
      (F.mem_lrExtendedSet_of_mem_R hq.2.2.1 hq.2.2.2.1 hr₂) hr₁_pre_r₂ hr₁_ne_r₂

/-- For distinct index pairs `p ≠ q` in `kWMUIndexSet n k`, the summands `kWMUTerm n k F p` and
`kWMUTerm n k F q` are disjoint. -/
theorem disjoint_kWMUTerm {n k : ℕ} (F : LRFamily α (n - 1)) {p q : ℕ × ℕ}
    (hp : p ∈ kWMUIndexSet n k) (hq : q ∈ kWMUIndexSet n k) (hne : p ≠ q) :
    Disjoint (kWMUTerm n k F p) (kWMUTerm n k F q) := by
  rw [Finset.disjoint_left]
  intro w hwp hwq
  rcases lt_trichotomy p.1 q.1 with hlt | hEq₁ | hgt
  · exact disjoint_kWMUTerm_aux hp hq hwp hwq (Or.inl hlt)
  · rcases lt_trichotomy p.2 q.2 with hlt₂ | hEq₂ | hgt₂
    · exact disjoint_kWMUTerm_aux hp hq hwp hwq (Or.inr ⟨hEq₁, hlt₂⟩)
    · exact hne (Prod.ext hEq₁ hEq₂)
    · exact disjoint_kWMUTerm_aux hq hp hwq hwp (Or.inr ⟨hEq₁.symm, hgt₂⟩)
  · exact disjoint_kWMUTerm_aux hq hp hwq hwp (Or.inl hgt)

/-- Cardinality of a single summand `kWMUTerm n k F p` for `p ∈ kWMUIndexSet n k`. -/
lemma card_kWMUTerm {n k : ℕ} (F : LRFamily α (n - 1)) {p : ℕ × ℕ}
    (hp : p ∈ kWMUIndexSet n k) :
    (kWMUTerm n k F p).card =
      (F.L p.1).card * (F.R p.2).card * Fintype.card α ^ (n + k - p.1 - p.2) := by
  rw [mem_kWMUIndexSet] at hp
  rw [kWMUTerm_def,
    card_wordListProd_of_lengths (lengths := [p.1, p.2, n + k - p.1 - p.2])]
  · simp [List.card_wordsOfLength, mul_assoc]
  · refine List.Forall₂.cons (fun u hu ↦ F.length_of_mem_L hp.1 hp.2.1 hu)
      (List.Forall₂.cons (fun v hv ↦ F.length_of_mem_R hp.2.2.1 hp.2.2.2.1 hv)
        (List.Forall₂.cons (fun s hs ↦ List.mem_wordsOfLength.mp hs) List.Forall₂.nil))

/-- Exact cardinality formula for `kWMUCode n k F`:
$|C| = \sum_{n \le i + j \le n + k} |L_i| |R_j| q^{n + k - i - j}$. -/
theorem card_kWMUCode (n k : ℕ) (F : LRFamily α (n - 1)) :
    (kWMUCode n k F).card =
      ∑ p ∈ kWMUIndexSet n k,
        (F.L p.1).card * (F.R p.2).card * Fintype.card α ^ (n + k - p.1 - p.2) := by
  rw [kWMUCode_def, Finset.card_biUnion (fun p hp q hq hne ↦ disjoint_kWMUTerm F hp hq hne)]
  exact Finset.sum_congr rfl (fun p hp ↦ card_kWMUTerm F hp)

end Construction3

/-! ### 3. Construction 4: `(t₁, t₂)`-overlap-free codes via suffix padding `X Σ^{t₁ - 1}` -/

section Construction4

/-- Concatenating a block code `X` with $\Sigma^{t_1 - 1}$ to form $C = X \Sigma^{t_1 - 1}$. -/
def t1t2Code (α : Type*) [Fintype α] [DecidableEq α] (t₁ : ℕ) (X : Finset (List α)) :
    Finset (List α) :=
  wordSetMul X (List.wordsOfLength α (t₁ - 1))

lemma t1t2Code_def (α : Type*) [Fintype α] [DecidableEq α] (t₁ : ℕ) (X : Finset (List α)) :
    t1t2Code α t₁ X = wordSetMul X (List.wordsOfLength α (t₁ - 1)) := by rfl

variable {α : Type*} [Fintype α] [DecidableEq α]

@[simp, grind =] lemma mem_t1t2Code {t₁ : ℕ} {X : Finset (List α)} {w : List α} :
    w ∈ t1t2Code α t₁ X ↔ ∃ x ∈ X, ∃ s : List α, s.length = t₁ - 1 ∧ x ++ s = w := by
  simp [t1t2Code_def, List.mem_wordsOfLength]

/-- Unified correctness of `t1t2Code α t₁ X`: if `1 ≤ t₁ ≤ t₂ < n` and `X` is a
`(1, if t₁ + t₂ ≤ n then t₂ else n - t₁)`-overlap-free code of length `n - t₁ + 1`, then
`t1t2Code α t₁ X` is a `(t₁, t₂)`-overlap-free code of length `n`. -/
theorem isOverlapFreeCode_t1t2Code {n t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < n)
    {X : Finset (List α)}
    (hX : IsOverlapFreeCode (n - t₁ + 1) 1 (if t₁ + t₂ ≤ n then t₂ else n - t₁) X) :
    IsOverlapFreeCode n t₁ t₂ (t1t2Code α t₁ X) := by
  have ht₁_lt_n : t₁ < n := lt_of_le_of_lt ht₁₂ ht₂
  rw [isOverlapFreeCode_iff_not_hasDirectedOverlap] at hX ⊢
  refine ⟨fun w hw ↦ ?_, fun t ht_lo ht_hi u hu v hv hdir ↦ ?_⟩
  · rcases mem_t1t2Code.mp hw with ⟨x, hx, s, hs, rfl⟩
    rw [List.length_append, hX.1 x hx, hs]
    omega
  · rcases mem_t1t2Code.mp hu with ⟨x₁, hx₁, s₁, hs₁, rfl⟩
    rcases mem_t1t2Code.mp hv with ⟨x₂, hx₂, s₂, hs₂, rfl⟩
    have hx₁_len := hX.1 x₁ hx₁
    have hdir' : HasDirectedOverlap (t - s₂.length) x₁ x₂ :=
      hasDirectedOverlap_of_append_of_lt hdir (by omega) (by omega)
    exact hX.2 (t - s₂.length) (by omega) (by split_ifs <;> omega) x₁ hx₁ x₂ hx₂ hdir'

/-- When `t₂ < n - t₁ + 1` (i.e. `t₁ + t₂ ≤ n`) and `X` is a `(1, t₂)`-overlap-free code of
length `n - t₁ + 1`, `t1t2Code α t₁ X` is a `(t₁, t₂)`-overlap-free code of length `n`. -/
theorem isOverlapFreeCode_t1t2Code_of_lt {n t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (hlt : t₂ < n - t₁ + 1) {X : Finset (List α)}
    (hX : IsOverlapFreeCode (n - t₁ + 1) 1 t₂ X) :
    IsOverlapFreeCode n t₁ t₂ (t1t2Code α t₁ X) := by
  have hle : t₁ + t₂ ≤ n := by omega
  refine isOverlapFreeCode_t1t2Code ht₁ ht₁₂ (by omega) ?_
  rwa [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle))]

/-- When `n - t₁ + 1 ≤ t₂ < n` and `X` is a non-overlapping code of length `n - t₁ + 1`,
`t1t2Code α t₁ X` is a `(t₁, t₂)`-overlap-free code of length `n`. -/
theorem isOverlapFreeCode_t1t2Code_of_le {n t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (ht₂ : t₂ < n) (hle : n - t₁ + 1 ≤ t₂) {X : Finset (List α)}
    (hX : IsNonOverlappingCode (n - t₁ + 1) X) :
    IsOverlapFreeCode n t₁ t₂ (t1t2Code α t₁ X) := by
  rw [isNonOverlappingCode_iff, Nat.add_sub_cancel] at hX
  have hnot : ¬ t₁ + t₂ ≤ n := by omega
  refine isOverlapFreeCode_t1t2Code ht₁ ht₁₂ ht₂ ?_
  rwa [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]

/-- If every codeword in `X` has length `n - t₁ + 1`, then
`(t1t2Code α t₁ X).card = X.card * Fintype.card α ^ (t₁ - 1)`. -/
theorem card_t1t2Code {n t₁ : ℕ} {X : Finset (List α)}
    (hX : ∀ u ∈ X, u.length = n - t₁ + 1) :
    (t1t2Code α t₁ X).card = X.card * Fintype.card α ^ (t₁ - 1) := by
  rw [t1t2Code_def, card_wordSetMul_of_length hX, List.card_wordsOfLength]

end Construction4

/-! ### 4. Construction 5: Expanded `(t₁, t₂)`-overlap-free codes -/

section Construction5
variable {α : Type*} [Fintype α] [DecidableEq α] {t₂ : ℕ}

/-- Single summand
$L_{\alpha_1} \cdots L_{\alpha_i} L_j R_{s - j}
  R_{\alpha_{i + 1}} \cdots R_{\alpha_{\ell}} \Sigma^k$
of the expanded `(t₁, t₂)`-overlap-free code for a composition `c` of `n - k - s` and split index
`i`. -/
def expandedT1T2Term (n : ℕ) (F : LRFamily α t₂) (k s j : ℕ)
    (c : Composition (n - k - s)) (i : ℕ) : Finset (List α) :=
  wordSetMul
    (wordListProd (((c.blocks.take i).map F.L) ++ [F.L j, F.R (s - j)] ++
      ((c.blocks.drop i).map F.R)))
    (List.wordsOfLength α k)

lemma expandedT1T2Term_def (n : ℕ) (F : LRFamily α t₂) (k s j : ℕ)
    (c : Composition (n - k - s)) (i : ℕ) :
    expandedT1T2Term n F k s j c i =
      wordSetMul
        (wordListProd (((c.blocks.take i).map F.L) ++ [F.L j, F.R (s - j)] ++
          ((c.blocks.drop i).map F.R)))
        (List.wordsOfLength α k) := by rfl

/-- Explicit decomposition of a codeword in `expandedT1T2Term n F k s j c i` into its left
composition factor `u_L`, central pair `l₀`, `r₀`, right composition factor `u_R`, and arbitrary
suffix `z` of length `k`. -/
lemma mem_expandedT1T2Term {n : ℕ} {F : LRFamily α t₂} {k s j : ℕ}
    {c : Composition (n - k - s)} {i : ℕ} {w : List α} :
    w ∈ expandedT1T2Term n F k s j c i ↔
      ∃ u_L ∈ wordListProd ((c.blocks.take i).map F.L),
        ∃ l₀ ∈ F.L j, ∃ r₀ ∈ F.R (s - j),
          ∃ u_R ∈ wordListProd ((c.blocks.drop i).map F.R),
            ∃ z : List α, z.length = k ∧ u_L ++ l₀ ++ r₀ ++ u_R ++ z = w := by
  simp only [expandedT1T2Term_def, wordListProd_append, wordListProd_cons,
    wordListProd_nil, wordSetMul_singleton_nil, ← wordSetMul_assoc, mem_wordSetMul,
    List.mem_wordsOfLength]
  constructor
  · rintro ⟨_, ⟨_, ⟨_, ⟨u_L, hu_L, l₀, hl₀, rfl⟩, r₀, hr₀, rfl⟩, u_R, hu_R, rfl⟩, z, hz, rfl⟩
    exact ⟨u_L, hu_L, l₀, hl₀, r₀, hr₀, u_R, hu_R, z, hz, rfl⟩
  · rintro ⟨u_L, hu_L, l₀, hl₀, r₀, hr₀, u_R, hu_R, z, hz, rfl⟩
    exact ⟨u_L ++ l₀ ++ r₀ ++ u_R,
      ⟨u_L ++ l₀ ++ r₀, ⟨u_L ++ l₀, ⟨u_L, hu_L, l₀, hl₀, rfl⟩, r₀, hr₀, rfl⟩, u_R, hu_R, rfl⟩,
      z, hz, rfl⟩

/-- The expanded `(t₁, t₂)`-overlap-free code of block length `n` constructed from
`F : LRFamily α t₂`. -/
def expandedT1T2Code (n t₁ t₂ : ℕ) (F : LRFamily α t₂) : Finset (List α) :=
  (Finset.Icc 0 (t₁ - 1)).biUnion (fun k ↦
    (Finset.Icc (t₁ + t₂ - k) (n - k)).biUnion (fun s ↦
      (Finset.Icc (s - t₂) t₂).biUnion (fun j ↦
        (Finset.univ : Finset (Composition (n - k - s))).biUnion (fun c ↦
          (Finset.Icc 0 c.length).biUnion (fun i ↦
            expandedT1T2Term n F k s j c i)))))

lemma expandedT1T2Code_def (n t₁ t₂ : ℕ) (F : LRFamily α t₂) :
    expandedT1T2Code n t₁ t₂ F =
      (Finset.Icc 0 (t₁ - 1)).biUnion (fun k ↦
        (Finset.Icc (t₁ + t₂ - k) (n - k)).biUnion (fun s ↦
          (Finset.Icc (s - t₂) t₂).biUnion (fun j ↦
            (Finset.univ : Finset (Composition (n - k - s))).biUnion (fun c ↦
              (Finset.Icc 0 c.length).biUnion (fun i ↦
                expandedT1T2Term n F k s j c i))))) := by rfl

private lemma blocks_mem_Icc_of_composition {m t₂ : ℕ} (hm : m ≤ t₂) (c : Composition m)
    {a : ℕ} (ha : a ∈ c.blocks) : 1 ≤ a ∧ a ≤ t₂ :=
  ⟨c.one_le_blocks ha, (c.blocks_le ha).trans hm⟩

/-- Every word in `expandedT1T2Term n F k s j c i` has length `n` under the parameter bounds of
`expandedT1T2Code`. -/
lemma length_of_mem_expandedT1T2Term {n t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (hn : n - t₁ ≤ 2 * t₂)
    (F : LRFamily α t₂) {k s j : ℕ}
    (hk : k ∈ Finset.Icc 0 (t₁ - 1)) (hs : s ∈ Finset.Icc (t₁ + t₂ - k) (n - k))
    (hj : j ∈ Finset.Icc (s - t₂) t₂) (c : Composition (n - k - s)) (i : ℕ)
    {w : List α} (hw : w ∈ expandedT1T2Term n F k s j c i) :
    w.length = n := by
  rw [Finset.mem_Icc] at hk hs hj
  rcases mem_expandedT1T2Term.mp hw with ⟨u_L, hu_L, l₀, hl₀, r₀, hr₀, u_R, hu_R, z, hz, rfl⟩
  have hblocks : ∀ a ∈ c.blocks, 1 ≤ a ∧ a ≤ t₂ :=
    fun a ha ↦ blocks_mem_Icc_of_composition (by omega) c ha
  have huL_len := F.length_of_mem_wordListProd_map_L
    (fun a ha ↦ hblocks a (List.mem_of_mem_take ha)) hu_L
  have huR_len := F.length_of_mem_wordListProd_map_R
    (fun a ha ↦ hblocks a (List.mem_of_mem_drop ha)) hu_R
  have hl₀_len := F.length_of_mem_L (by omega) hj.2 hl₀
  have hr₀_len := F.length_of_mem_R (by omega) (by omega) hr₀
  have hsum : (c.blocks.take i).sum + (c.blocks.drop i).sum = n - k - s := by
    rw [List.sum_take_add_sum_drop, c.blocks_sum]
  simp only [List.length_append, huL_len, hl₀_len, hr₀_len, huR_len, hz]
  omega

/-- Every nonempty prefix `w'` of length at most `t₂` of a codeword `u ∈ expandedT1T2Code n t₁ t₂ F`
has a nonempty suffix `y <:+ w'` that is either a prefix in `F.L a` (`1 ≤ a ≤ t₂`) or a proper
prefix in `F.lrExtendedSet`. -/
private lemma exists_suffix_prefix_prop_of_mem_expandedT1T2Code
    {n t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (hn : n - t₁ ≤ 2 * t₂) (F : LRFamily α t₂)
    {u : List α} (hu : u ∈ expandedT1T2Code n t₁ t₂ F)
    {w' : List α} (hw'_ne : w' ≠ []) (hw'_le : w'.length ≤ t₂) (hw'_pre_u : w' <+: u) :
    ∃ y : List α, y ≠ [] ∧ y <:+ w' ∧
      ((∃ a ∈ Finset.Icc 1 t₂, ∃ l ∈ F.L a, y <+: l) ∨
        (∃ u₀ ∈ F.lrExtendedSet, y <+: u₀ ∧ y ≠ u₀)) := by
  simp only [expandedT1T2Code_def, Finset.mem_biUnion] at hu
  rcases hu with ⟨k_u, hk_u, s_u, hs_u, j_u, hj_u, c_u, _, i_u, _, hu_term⟩
  rw [Finset.mem_Icc] at hk_u hs_u hj_u
  rcases mem_expandedT1T2Term.mp hu_term with
    ⟨u_L, hu_L, l_u, hl_u, r_u, hr_u, u_R, _, z_u, _, rfl⟩
  have hblocks_u : ∀ a ∈ c_u.blocks, 1 ≤ a ∧ a ≤ t₂ :=
    fun a ha ↦ blocks_mem_Icc_of_composition (by omega) c_u ha
  have huL_len := F.length_of_mem_wordListProd_map_L
    (fun a ha ↦ hblocks_u a (List.mem_of_mem_take ha)) hu_L
  have hlu_len := F.length_of_mem_L (by omega) hj_u.2 hl_u
  have hru_len := F.length_of_mem_R (by omega) (by omega) hr_u
  have hw'_pre : w' <+: (u_L ++ l_u) ++ r_u := by
    have h1 : w' <+: ((u_L ++ l_u) ++ r_u) ++ (u_R ++ z_u) := by
      simpa only [List.append_assoc] using hw'_pre_u
    exact prefix_of_prefix_append_of_length_le h1 (by simp only [List.length_append]; omega)
  by_cases hle : w'.length ≤ (u_L ++ l_u).length
  · have hw'_pre_L : w' <+: u_L ++ l_u :=
      prefix_of_prefix_append_of_length_le hw'_pre hle
    have huL_mem : u_L ++ l_u ∈
        wordListProd (((c_u.blocks.take i_u) ++ [j_u]).map F.L) := by
      rw [List.map_append, wordListProd_append, List.map_singleton, wordListProd_singleton]
      exact mem_wordSetMul.mpr ⟨u_L, hu_L, l_u, hl_u, rfl⟩
    have has_u : ∀ a ∈ (c_u.blocks.take i_u) ++ [j_u], 1 ≤ a ∧ a ≤ t₂ := by
      intro a ha
      rcases List.mem_append.mp ha with ha₁ | ha₂
      · exact hblocks_u a (List.mem_of_mem_take ha₁)
      · rw [List.mem_singleton] at ha₂; subst ha₂; exact ⟨by omega, hj_u.2⟩
    obtain ⟨y, hy_ne, hy_suf, a, ha, l, hl, hy_pre⟩ :=
      F.exists_suffix_isPrefix_L_of_mem_wordListProd has_u huL_mem hw'_ne hw'_pre_L
    exact ⟨y, hy_ne, hy_suf, Or.inl ⟨a, ha, l, hl, hy_pre⟩⟩
  · push Not at hle
    have hdrop := drop_suffix_and_prefix_of_prefix_append hw'_pre hle
    let y := w'.drop (u_L ++ l_u).length
    have hy_len : y.length = w'.length - (u_L ++ l_u).length := List.length_drop
    have hy_ne : y ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hy_ne_ru : y ≠ r_u := by
      intro h; have := congrArg List.length h; rw [List.length_append] at hy_len; omega
    exact ⟨y, hy_ne, hdrop.1,
      Or.inr ⟨r_u, F.mem_lrExtendedSet_of_mem_R (by omega) (by omega) hr_u, hdrop.2, hy_ne_ru⟩⟩

/-- Every codeword `v ∈ expandedT1T2Code n t₁ t₂ F` decomposes as `v = v₁ ++ z_v` with
`z_v.length ≤ t₁ - 1` such that any nonempty suffix `y <:+ v₁` of length at most `t₂ - z_v.length`
has a nonempty prefix `z <+: y` that is either a suffix in `F.R b` (`1 ≤ b ≤ t₂`) or a proper
suffix in `F.lrExtendedSet`. -/
private lemma exists_prefix_suffix_prop_of_mem_expandedT1T2Code
    {n t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (hn : n - t₁ ≤ 2 * t₂) (F : LRFamily α t₂)
    {v : List α} (hv : v ∈ expandedT1T2Code n t₁ t₂ F) :
    ∃ v₁ z_v : List α, v = v₁ ++ z_v ∧ z_v.length ≤ t₁ - 1 ∧
      ∀ y : List α, y ≠ [] → y.length ≤ t₂ - z_v.length → y <:+ v₁ →
        ∃ z : List α, z ≠ [] ∧ z <+: y ∧
          ((∃ b ∈ Finset.Icc 1 t₂, ∃ r ∈ F.R b, z <:+ r) ∨
            (∃ v₀ ∈ F.lrExtendedSet, z <:+ v₀ ∧ z ≠ v₀)) := by
  simp only [expandedT1T2Code_def, Finset.mem_biUnion] at hv
  rcases hv with ⟨k_v, hk_v, s_v, hs_v, j_v, hj_v, c_v, _, i_v, _, hv_term⟩
  rw [Finset.mem_Icc] at hk_v hs_v hj_v
  rcases mem_expandedT1T2Term.mp hv_term with
    ⟨v_L, _, l_v, hl_v, r_v, hr_v, v_R, hv_R, z_v, hz_v, rfl⟩
  have hblocks_v : ∀ a ∈ c_v.blocks, 1 ≤ a ∧ a ≤ t₂ :=
    fun a ha ↦ blocks_mem_Icc_of_composition (by omega) c_v ha
  have hlv_len := F.length_of_mem_L (by omega) hj_v.2 hl_v
  have hrv_len := F.length_of_mem_R (by omega) (by omega) hr_v
  have hvR_len := F.length_of_mem_wordListProd_map_R
    (fun a ha ↦ hblocks_v a (List.mem_of_mem_drop ha)) hv_R
  refine ⟨v_L ++ l_v ++ r_v ++ v_R, z_v, rfl, by omega, fun y hy_ne hy_le hy_suf_v₁ ↦ ?_⟩
  have hy_suf : y <:+ l_v ++ (r_v ++ v_R) := by
    have h1 : y <:+ v_L ++ (l_v ++ (r_v ++ v_R)) := by
      simpa only [List.append_assoc] using hy_suf_v₁
    exact suffix_of_suffix_append_of_length_le h1 (by simp only [List.length_append]; omega)
  by_cases hle : y.length ≤ (r_v ++ v_R).length
  · have hy_suf_R : y <:+ r_v ++ v_R :=
      suffix_of_suffix_append_of_length_le hy_suf hle
    have hvR_mem : r_v ++ v_R ∈
        wordListProd (((s_v - j_v) :: c_v.blocks.drop i_v).map F.R) := by
      rw [List.map_cons, wordListProd_cons]
      exact mem_wordSetMul.mpr ⟨r_v, hr_v, v_R, hv_R, rfl⟩
    have hbs_v : ∀ b ∈ (s_v - j_v) :: c_v.blocks.drop i_v, 1 ≤ b ∧ b ≤ t₂ := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb₂
      · exact ⟨by omega, by omega⟩
      · exact hblocks_v b (List.mem_of_mem_drop hb₂)
    obtain ⟨z, hz_ne, hz_pre, b, hb, r, hr, hz_suf⟩ :=
      F.exists_prefix_isSuffix_R_of_mem_wordListProd hbs_v hvR_mem hy_ne hy_suf_R
    exact ⟨z, hz_ne, hz_pre, Or.inl ⟨b, hb, r, hr, hz_suf⟩⟩
  · push Not at hle
    have htake := take_prefix_and_suffix_of_suffix_append hy_suf hle
    let z := y.take (y.length - (r_v ++ v_R).length)
    have hz_len : z.length = y.length - (r_v ++ v_R).length :=
      List.length_take_of_le (by omega)
    have hz_ne : z ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hz_ne_lv : z ≠ l_v := by
      intro h; have := congrArg List.length h; rw [List.length_append] at hz_len; omega
    exact ⟨z, hz_ne, htake.1,
      Or.inr ⟨l_v, F.mem_lrExtendedSet_of_mem_L (by omega) hj_v.2 hl_v, htake.2, hz_ne_lv⟩⟩

/-- For `1 ≤ t₁ ≤ t₂`, `t₁ + t₂ ≤ n`, and `n - t₁ ≤ 2 * t₂` (satisfied in particular whenever
the Construction 2 code of length `n - t₁ + 1` satisfies `n - t₁ + 1 ≤ 2 * t₂`), the expanded
code `expandedT1T2Code n t₁ t₂ F` is a `(t₁, t₂)`-overlap-free block code of length `n`. -/
theorem isOverlapFreeCode_expandedT1T2Code {n t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (ht_sum : t₁ + t₂ ≤ n) (hn : n - t₁ ≤ 2 * t₂) (F : LRFamily α t₂) :
    IsOverlapFreeCode n t₁ t₂ (expandedT1T2Code n t₁ t₂ F) := by
  have ht₁_le_n : t₁ ≤ n := (Nat.le_add_right t₁ t₂).trans ht_sum
  have ht₁_le_t₂ : t₁ ≤ t₂ := ht₁₂
  rw [isOverlapFreeCode_iff_not_hasDirectedOverlap]
  refine ⟨fun w hw ↦ ?_, fun t ht_lo ht_hi u hu v hv hdir ↦ ?_⟩
  · simp only [expandedT1T2Code_def, Finset.mem_biUnion] at hw
    rcases hw with ⟨k, hk, s, hs, j, hj, c, _, i, _, hw_term⟩
    exact length_of_mem_expandedT1T2Term ht₁ hn F hk hs hj c i hw_term
  · obtain ⟨v₁, z_v, rfl, hzv_le, hv_prop⟩ :=
      exists_prefix_suffix_prop_of_mem_expandedT1T2Code ht₁ hn F hv
    obtain ⟨w', hw'_len, hw'_pre_u, hw'_suf_v₁⟩ :=
      exists_prefix_suffix_of_hasDirectedOverlap_append_right hdir (by omega)
    have hw'_ne : w' ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨y, hy_ne, hy_suf_w', hy_prop⟩ :=
      exists_suffix_prefix_prop_of_mem_expandedT1T2Code ht₁ hn F hu hw'_ne
        (by omega) hw'_pre_u
    have hy_len_le : y.length ≤ t₂ - z_v.length := by
      have := hy_suf_w'.length_le; omega
    obtain ⟨z, hz_ne, hz_pre_y, hz_suf_prop⟩ :=
      hv_prop y hy_ne hy_len_le (hy_suf_w'.trans hw'_suf_v₁)
    have hz_pre_prop : (∃ a ∈ Finset.Icc 1 t₂, ∃ l ∈ F.L a, z <+: l) ∨
        (∃ u₀ ∈ F.lrExtendedSet, z <+: u₀ ∧ z ≠ u₀) := by
      rcases hy_prop with ⟨a, ha, l, hl, hy_pre⟩ | ⟨u₀, hu₀, hy_pre, hy_ne_u₀⟩
      · exact Or.inl ⟨a, ha, l, hl, hz_pre_y.trans hy_pre⟩
      · have hz_ne_u₀ : z ≠ u₀ := by
          intro h; subst h
          exact hy_ne_u₀ (hy_pre.eq_of_length
            (le_antisymm hy_pre.length_le hz_pre_y.length_le))
        exact Or.inr ⟨u₀, hu₀, hz_pre_y.trans hy_pre, hz_ne_u₀⟩
    exact F.not_prefix_L_or_lrExtendedSet_and_suffix_R_or_lrExtendedSet
      hz_ne hz_pre_prop hz_suf_prop

end Construction5

/-! ### 5. Construction 6: Simultaneously `(1, k)`- and `(n - k, n - 1)`-overlap-free codes -/

section Construction6
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Single summand $X \Sigma^{n - 2k - 1} R_{\alpha_1} \cdots R_{\alpha_{\ell}}$ of the
simultaneous `(1, k)`- and `(n - k, n - 1)`-overlap-free code for a composition `c` of `k`, where
$X = \bigcup_{1 \le i \le k} L_i R_{k + 1 - i}$ is `fimmelCode (k + 1) F`. -/
def simultaneousTerm (n k : ℕ) (F : LRFamily α k) (c : Composition k) : Finset (List α) :=
  wordListProd ([fimmelCode (k + 1) F, List.wordsOfLength α (n - 2 * k - 1)] ++
    (c.blocks.map F.R))

lemma simultaneousTerm_def (n k : ℕ) (F : LRFamily α k) (c : Composition k) :
    simultaneousTerm n k F c =
      wordListProd ([fimmelCode (k + 1) F, List.wordsOfLength α (n - 2 * k - 1)] ++
        (c.blocks.map F.R)) := by rfl

/-- Explicit decomposition of a codeword in `simultaneousTerm n k F c` into
`x ∈ fimmelCode (k + 1) F`, `s` of length `n - 2 * k - 1`, and
`r ∈ wordListProd (c.blocks.map F.R)`. -/
lemma mem_simultaneousTerm {n k : ℕ} {F : LRFamily α k} {c : Composition k} {w : List α} :
    w ∈ simultaneousTerm n k F c ↔
      ∃ x ∈ fimmelCode (k + 1) F, ∃ s : List α, s.length = n - 2 * k - 1 ∧
        ∃ r ∈ wordListProd (c.blocks.map F.R), x ++ s ++ r = w := by
  simp only [simultaneousTerm_def, List.cons_append, List.nil_append, wordListProd_cons,
    ← wordSetMul_assoc, mem_wordSetMul, List.mem_wordsOfLength]
  constructor
  · rintro ⟨_, ⟨x, hx, s, hs, rfl⟩, r, hr, rfl⟩
    exact ⟨x, hx, s, hs, r, hr, rfl⟩
  · rintro ⟨x, hx, s, hs, r, hr, rfl⟩
    exact ⟨x ++ s, ⟨x, hx, s, hs, rfl⟩, r, hr, rfl⟩

/-- The simultaneously `(1, k)`- and `(n - k, n - 1)`-overlap-free code
$C = \bigcup_{\alpha \models k} X \Sigma^{n - 2k - 1} R_{\alpha_1} \cdots R_{\alpha_{\ell}}$
of block length `n`. -/
def simultaneousCode (n k : ℕ) (F : LRFamily α k) : Finset (List α) :=
  (Finset.univ : Finset (Composition k)).biUnion (simultaneousTerm n k F)

lemma simultaneousCode_def (n k : ℕ) (F : LRFamily α k) :
    simultaneousCode n k F =
      (Finset.univ : Finset (Composition k)).biUnion (simultaneousTerm n k F) := by rfl

@[simp, grind =] lemma mem_simultaneousCode {n k : ℕ} {F : LRFamily α k} {w : List α} :
    w ∈ simultaneousCode n k F ↔ ∃ c : Composition k, w ∈ simultaneousTerm n k F c := by
  simp [simultaneousCode_def]

/-- Every word in `simultaneousTerm n k F c` has length `n` when `2 * k < n`. -/
lemma length_of_mem_simultaneousTerm {n k : ℕ} (hn : 2 * k < n) (F : LRFamily α k)
    (c : Composition k) {w : List α} (hw : w ∈ simultaneousTerm n k F c) :
    w.length = n := by
  rcases mem_simultaneousTerm.mp hw with ⟨x, hx, s, hs, r, hr, rfl⟩
  have hx_len : x.length = k + 1 := length_of_mem_fimmelCode hx
  have hr_len : r.length = k := by
    rw [F.length_of_mem_wordListProd_map_R (fun a ha ↦ ⟨c.one_le_blocks ha, c.blocks_le ha⟩) hr,
      c.blocks_sum]
  rw [List.length_append, List.length_append, hx_len, hs, hr_len]
  omega

/-- Every codeword in `simultaneousCode n k F` has length `n` when `2 * k < n`. -/
lemma length_of_mem_simultaneousCode {n k : ℕ} (hn : 2 * k < n) {F : LRFamily α k}
    {w : List α} (hw : w ∈ simultaneousCode n k F) : w.length = n := by
  rcases mem_simultaneousCode.mp hw with ⟨c, hwc⟩
  exact length_of_mem_simultaneousTerm hn F c hwc

/-- For `1 ≤ k` and `2 * k < n`, `simultaneousCode n k F` is simultaneously `(1, k)`-overlap-free
and `(n - k, n - 1)`-overlap-free. -/
theorem isSimultaneousOverlapFreeCode_simultaneousCode {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n)
    (F : LRFamily α k) :
    IsSimultaneousOverlapFreeCode n k (simultaneousCode n k F) := by
  have hk_lt_n : k < n := lt_of_le_of_lt (Nat.le_mul_of_pos_left k (by decide)) hn
  have h1_le_n : 1 ≤ n := hk.trans (le_of_lt hk_lt_n)
  rw [isSimultaneousOverlapFreeCode_iff, isOverlapFreeCode_iff_not_hasDirectedOverlap,
    isOverlapFreeCode_iff_not_hasDirectedOverlap]
  refine ⟨⟨fun w hw ↦ length_of_mem_simultaneousCode hn hw, fun t ht₁ ht₂ u hu v hv hdir ↦ ?_⟩,
    ⟨fun w hw ↦ length_of_mem_simultaneousCode hn hw, fun t ht₁ ht₂ u hu v hv hdir ↦ ?_⟩⟩
  · rcases mem_simultaneousCode.mp hu with ⟨c_u, hu_c⟩
    rcases mem_simultaneousCode.mp hv with ⟨c_v, hv_c⟩
    rcases mem_simultaneousTerm.mp hu_c with ⟨x_u, hx_u, s_u, hs_u, r_u, hr_u, rfl⟩
    rcases mem_simultaneousTerm.mp hv_c with ⟨x_v, hx_v, s_v, hs_v, r_v, hr_v, rfl⟩
    have hxu_len : x_u.length = k + 1 := length_of_mem_fimmelCode hx_u
    have hrv_len : r_v.length = k := by
      rw [F.length_of_mem_wordListProd_map_R
        (fun a ha ↦ ⟨c_v.one_le_blocks ha, c_v.blocks_le ha⟩) hr_v, c_v.blocks_sum]
    rw [hasDirectedOverlap_iff_exists_append] at hdir
    rcases hdir with ⟨_, y, rem₁, rem₂, rfl, hy_u, hy_v⟩
    have hy_ne : y ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hy_pre_xu : y <+: x_u :=
      prefix_of_prefix_append_of_length_le ⟨rem₁, by simpa [List.append_assoc] using hy_u.symm⟩
        (by omega)
    have hy_suf_rv : y <:+ r_v :=
      suffix_of_suffix_append_of_length_le ⟨rem₂, hy_v.symm⟩ (by omega)
    obtain ⟨z, hz_ne, hz_pre_y, b, hb, r₀, hr₀, hz_suf_r₀⟩ :=
      F.exists_prefix_isSuffix_R_of_mem_wordListProd
        (fun a ha ↦ ⟨c_v.one_le_blocks ha, c_v.blocks_le ha⟩) hr_v hy_ne hy_suf_rv
    have hz_pre_xu : z <+: x_u := hz_pre_y.trans hy_pre_xu
    have hz_ne_xu : z ≠ x_u := by
      intro h; have := congrArg List.length h; have := hz_pre_y.length_le; omega
    exact F.not_prefix_L_or_lrExtendedSet_and_suffix_R_or_lrExtendedSet hz_ne
      (Or.inr ⟨x_u, fimmelCode_subset_lrExtendedSet (k + 1) F hx_u, hz_pre_xu, hz_ne_xu⟩)
      (Or.inl ⟨b, hb, r₀, hr₀, hz_suf_r₀⟩)
  · rcases mem_simultaneousCode.mp hu with ⟨c_u, hu_c⟩
    rcases mem_simultaneousCode.mp hv with ⟨c_v, hv_c⟩
    rcases mem_simultaneousTerm.mp hu_c with ⟨x_u, hx_u, s_u, hs_u, r_u, hr_u, rfl⟩
    rcases mem_simultaneousTerm.mp hv_c with ⟨x_v, hx_v, s_v, hs_v, r_v, hr_v, rfl⟩
    have hxu_len : x_u.length = k + 1 := length_of_mem_fimmelCode hx_u
    have hrv_len : r_v.length = k := by
      rw [F.length_of_mem_wordListProd_map_R
        (fun a ha ↦ ⟨c_v.one_le_blocks ha, c_v.blocks_le ha⟩) hr_v, c_v.blocks_sum]
    rw [List.append_assoc x_u s_u r_u, List.append_assoc x_v s_v r_v] at hdir
    have hsv_rv_len : (s_v ++ r_v).length = n - k - 1 := by
      rw [List.length_append, hs_v, hrv_len]; omega
    have hdir' : HasDirectedOverlap (t - (s_v ++ r_v).length) x_u x_v :=
      hasDirectedOverlap_of_append_of_lt hdir (by omega) (by omega)
    have hfimmel := isNonOverlappingCode_fimmelCode (k + 1) F
    rw [isNonOverlappingCode_iff, isOverlapFreeCode_iff_not_hasDirectedOverlap] at hfimmel
    exact hfimmel.2 (t - (s_v ++ r_v).length) (by omega) (by omega) x_u hx_u x_v hx_v hdir'

/-- Unique decodability of `R`-concatenation products: if a word `w` belongs to both
`wordListProd (as.map F.R)` and `wordListProd (bs.map F.R)` with all parts in `[1, k]`, then
`as = bs`. -/
theorem LRFamily.eq_of_mem_wordListProd_map_R {k : ℕ} (F : LRFamily α k) {as bs : List ℕ}
    (has : ∀ a ∈ as, 1 ≤ a ∧ a ≤ k) (hbs : ∀ b ∈ bs, 1 ≤ b ∧ b ≤ k)
    {w : List α} (hwa : w ∈ wordListProd (as.map F.R)) (hwb : w ∈ wordListProd (bs.map F.R)) :
    as = bs := by
  induction as generalizing bs w with
  | nil =>
    rw [List.map_nil, wordListProd_nil, Finset.mem_singleton] at hwa
    subst hwa
    rcases bs with _ | ⟨b, bs⟩
    · rfl
    · exfalso
      have hb := hbs b List.mem_cons_self
      have hlen := F.length_of_mem_wordListProd_map_R hbs hwb
      simp only [List.length_nil, List.sum_cons] at hlen
      omega
  | cons a as ih =>
    have ha := has a List.mem_cons_self
    rcases bs with _ | ⟨b, bs⟩
    · exfalso
      rw [List.map_nil, wordListProd_nil, Finset.mem_singleton] at hwb
      subst hwb
      have hlen := F.length_of_mem_wordListProd_map_R has hwa
      simp only [List.length_nil, List.sum_cons] at hlen
      omega
    · have hb := hbs b List.mem_cons_self
      rw [List.map_cons, wordListProd_cons, mem_wordSetMul] at hwa hwb
      rcases hwa with ⟨r₁, hr₁, w₁, hw₁, rfl⟩
      rcases hwb with ⟨r₂, hr₂, w₂, hw₂, heq⟩
      have hr₁_len := F.length_of_mem_R ha.1 ha.2 hr₁
      have hr₂_len := F.length_of_mem_R hb.1 hb.2 hr₂
      have hab : a = b := by
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exfalso
          have hr₁_pre : r₁ <+: r₂ :=
            prefix_of_prefix_append_of_length_le ⟨w₁, heq.symm⟩ (by omega)
          have hr₁_ne : r₁ ≠ r₂ := by intro h; have := congrArg List.length h; omega
          exact F.not_mem_R_isProperPrefix_lrExtendedSet ha.1 ha.2 hr₁
            (F.mem_lrExtendedSet_of_mem_R hb.1 hb.2 hr₂) hr₁_pre hr₁_ne
        · rfl
        · exfalso
          have hr₂_pre : r₂ <+: r₁ :=
            prefix_of_prefix_append_of_length_le ⟨w₂, heq⟩ (by omega)
          have hr₂_ne : r₂ ≠ r₁ := by intro h; have := congrArg List.length h; omega
          exact F.not_mem_R_isProperPrefix_lrExtendedSet hb.1 hb.2 hr₂
            (F.mem_lrExtendedSet_of_mem_R ha.1 ha.2 hr₁) hr₂_pre hr₂_ne
      subst hab
      have hr_eq : r₁ = r₂ := by
        have h1 : (r₁ ++ w₁).take a = r₁ := by rw [← hr₁_len, List.take_left]
        have h2 : (r₂ ++ w₂).take a = r₂ := by rw [← hr₂_len, List.take_left]
        exact h1.symm.trans ((congrArg (List.take a) heq.symm).trans h2)
      subst hr_eq
      have hw_eq : w₁ = w₂ := List.append_cancel_left heq.symm
      subst hw_eq
      rw [ih (fun x hx ↦ has x (List.mem_cons_of_mem a hx))
        (fun x hx ↦ hbs x (List.mem_cons_of_mem a hx)) hw₁ hw₂]

/-- For distinct compositions `c₁ ≠ c₂` of `k` and `2 * k < n`, the summands
`simultaneousTerm n k F c₁` and `simultaneousTerm n k F c₂` are disjoint. -/
theorem disjoint_simultaneousTerm {n k : ℕ} (hn : 2 * k < n) (F : LRFamily α k)
    {c₁ c₂ : Composition k} (hne : c₁ ≠ c₂) :
    Disjoint (simultaneousTerm n k F c₁) (simultaneousTerm n k F c₂) := by
  have hk_add : (k + 1) + (n - 2 * k - 1) = n - k := by omega
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  rcases mem_simultaneousTerm.mp hw₁ with ⟨x₁, hx₁, s₁, hs₁, r₁, hr₁, rfl⟩
  rcases mem_simultaneousTerm.mp hw₂ with ⟨x₂, hx₂, s₂, hs₂, r₂, hr₂, heq⟩
  have hx₁_len : x₁.length = k + 1 := length_of_mem_fimmelCode hx₁
  have hx₂_len : x₂.length = k + 1 := length_of_mem_fimmelCode hx₂
  have hr_eq : r₁ = r₂ := by
    have h1 : (x₁ ++ s₁ ++ r₁).drop (n - k) = r₁ := by
      rw [← hk_add, ← hs₁, ← hx₁_len, ← List.length_append, List.drop_left]
    have h2 : (x₂ ++ s₂ ++ r₂).drop (n - k) = r₂ := by
      rw [← hk_add, ← hs₂, ← hx₂_len, ← List.length_append, List.drop_left]
    exact h1.symm.trans ((congrArg (List.drop (n - k)) heq.symm).trans h2)
  subst hr_eq
  have hblocks_eq := F.eq_of_mem_wordListProd_map_R
    (fun a ha ↦ ⟨c₁.one_le_blocks ha, c₁.blocks_le ha⟩)
    (fun b hb ↦ ⟨c₂.one_le_blocks hb, c₂.blocks_le hb⟩) hr₁ hr₂
  exact hne (Composition.ext hblocks_eq)

/-- Cardinality of a single summand `simultaneousTerm n k F c`. -/
lemma card_simultaneousTerm (n k : ℕ) (F : LRFamily α k) (c : Composition k) :
    (simultaneousTerm n k F c).card =
      (fimmelCode (k + 1) F).card * Fintype.card α ^ (n - 2 * k - 1) *
        (c.blocks.map (fun a ↦ (F.R a).card)).prod := by
  rw [simultaneousTerm_def, List.cons_append, List.cons_append, List.nil_append,
    card_wordListProd_of_lengths (lengths := (k + 1) :: (n - 2 * k - 1) :: c.blocks)]
  · simp [List.card_wordsOfLength, List.map_map, Function.comp_def, mul_assoc]
  · refine List.Forall₂.cons (fun u hu ↦ length_of_mem_fimmelCode hu)
      (List.Forall₂.cons (fun s hs ↦ List.mem_wordsOfLength.mp hs) ?_)
    rw [List.forall₂_map_left_iff]
    exact List.forall₂_same.mpr
      (fun a ha u hu ↦ F.length_of_mem_R (c.one_le_blocks ha) (c.blocks_le ha) hu)

/-- Exact cardinality formula for `simultaneousCode n k F`:
$|C| = |X| q^{n - 2k - 1} \sum_{\alpha \models k} \prod_{a \in \alpha} |R_a|$. -/
theorem card_simultaneousCode {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k < n) (F : LRFamily α k) :
    (simultaneousCode n k F).card =
      (fimmelCode (k + 1) F).card * Fintype.card α ^ (n - 2 * k - 1) *
        ∑ c : Composition k, (c.blocks.map (fun a ↦ (F.R a).card)).prod := by
  have hk_lt_n : 2 ≤ n := by omega
  rw [simultaneousCode_def,
    Finset.card_biUnion (fun c₁ _ c₂ _ hne ↦
      disjoint_simultaneousTerm (lt_of_le_of_lt (by omega) hn) F hne),
    Finset.mul_sum]
  exact Finset.sum_congr rfl (fun c _ ↦ card_simultaneousTerm n k F c)

end Construction6

/-! ### 6. Concrete non-vacuity witnesses on `exampleLRFamily` -/

section NonVacuity

/-- Non-vacuity witness for Construction 3: `kWMUCode 3 1 exampleLRFamily` is a nonempty
`2`-weakly mutually uncorrelated ternary code of block length `4` (`[0, 1, 2, 0]` belongs to it). -/
theorem nonempty_kWMUCode_example :
    ([0, 1, 2, 0] : List (Fin 3)) ∈ kWMUCode 3 1 exampleLRFamily ∧
      (kWMUCode 3 1 exampleLRFamily).Nonempty ∧
      IsWeaklyMutuallyUncorrelated 4 2 (kWMUCode 3 1 exampleLRFamily) := by
  have hmem : ([0, 1, 2, 0] : List (Fin 3)) ∈ kWMUCode 3 1 exampleLRFamily := by
    rw [mem_kWMUCode]
    refine ⟨(1, 2), mem_kWMUIndexSet.mpr ⟨by omega, by omega, by omega, by omega, by omega,
      by omega⟩, mem_kWMUTerm.mpr ⟨[0], ?_, [1, 2], ?_, [0], rfl, rfl⟩⟩
    · decide
    · decide
  exact ⟨hmem, ⟨_, hmem⟩,
    isWeaklyMutuallyUncorrelated_kWMUCode (n := 3) (by omega) 1 exampleLRFamily⟩

/-- Non-vacuity witness for Construction 5: `expandedT1T2Code 5 2 2 exampleLRFamily` is a
nonempty `(2, 2)`-overlap-free ternary code of block length `5` (`[0, 2, 1, 2, 0]` belongs to
it). -/
theorem nonempty_expandedT1T2Code_example :
    ([0, 2, 1, 2, 0] : List (Fin 3)) ∈ expandedT1T2Code 5 2 2 exampleLRFamily ∧
      (expandedT1T2Code 5 2 2 exampleLRFamily).Nonempty ∧
      IsOverlapFreeCode 5 2 2 (expandedT1T2Code 5 2 2 exampleLRFamily) := by
  have hmem : ([0, 2, 1, 2, 0] : List (Fin 3)) ∈ expandedT1T2Code 5 2 2 exampleLRFamily := by
    rw [expandedT1T2Code_def]
    refine Finset.mem_biUnion.mpr ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_biUnion.mpr ⟨4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_biUnion.mpr ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_biUnion.mpr ⟨Composition.ones 0, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨0, Finset.mem_Icc.mpr ⟨by omega, by simp⟩,
      mem_expandedT1T2Term.mpr ⟨[], ?_, [0, 2], ?_, [1, 2], ?_, [], ?_, [0], rfl, rfl⟩⟩⟩⟩⟩⟩
    · simp
    · decide
    · decide
    · simp
  exact ⟨hmem, ⟨_, hmem⟩,
    isOverlapFreeCode_expandedT1T2Code (by omega) (by omega) (by omega) (by omega) exampleLRFamily⟩

/-- Non-vacuity witness for Construction 6: `simultaneousCode 6 2 exampleLRFamily` is a nonempty
simultaneously `(1, 2)`- and `(4, 5)`-overlap-free ternary code of block length `6`
(`[0, 1, 2, 0, 2, 2]` belongs to it). -/
theorem nonempty_simultaneousCode_example :
    ([0, 1, 2, 0, 2, 2] : List (Fin 3)) ∈ simultaneousCode 6 2 exampleLRFamily ∧
      (simultaneousCode 6 2 exampleLRFamily).Nonempty ∧
      IsSimultaneousOverlapFreeCode 6 2 (simultaneousCode 6 2 exampleLRFamily) := by
  have hmem : ([0, 1, 2, 0, 2, 2] : List (Fin 3)) ∈ simultaneousCode 6 2 exampleLRFamily := by
    rw [mem_simultaneousCode]
    refine ⟨Composition.ones 2, mem_simultaneousTerm.mpr ⟨[0, 1, 2], ?_, [0], rfl, [2, 2], ?_,
      rfl⟩⟩
    · rw [fimmelCode_def]
      refine Finset.mem_biUnion.mpr ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        mem_wordSetMul.mpr ⟨[0], by decide, [1, 2], by decide, rfl⟩⟩
    · simp only [Composition.ones_blocks, List.replicate_succ, List.replicate_zero,
        List.map_cons, List.map_nil, wordListProd_cons, wordListProd_nil, wordSetMul_singleton_nil]
      exact mem_wordSetMul.mpr ⟨[2], by decide, [2], by decide, rfl⟩
  exact ⟨hmem, ⟨_, hmem⟩,
    isSimultaneousOverlapFreeCode_simultaneousCode (by omega) (by omega) exampleLRFamily⟩

end NonVacuity

end Papers.arxiv_2411_02899
