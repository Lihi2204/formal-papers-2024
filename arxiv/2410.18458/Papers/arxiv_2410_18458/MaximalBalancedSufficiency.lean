module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, Miha Moškon, Miha Mraz,
   "On maximal almost balanced non-overlapping codes and non-overlapping codes with restricted
   run-lengths", arXiv:2410.18458 (v1), https://arxiv.org/abs/2410.18458v1, DOI:
   https://doi.org/10.1007/s40314-024-03055-0. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18458.MaximalBalanced

import PaperLib.Combinatorics.Words.Period
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Maximal Almost Balanced Non-Overlapping Codes: Sufficiency (`⇐`) and Helpers

Shared block-chain and prefix/suffix lemmas on `FimmelPartition`, together with the sufficiency
direction `(⇐)` of Proposition 10 (`\label{proposition:maximal_epsilon_balanced}`, L360–L390)
of Lidija Stanovnik, Miha Moškon, and Miha Mraz, *"On maximal almost balanced non-overlapping
codes and non-overlapping codes with restricted run-lengths"* (`arXiv:2410.18458v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_18458.FimmelPartition.maximal_epsBalancedCode_of_conds`:
  sufficiency `(⇐)` proving `P.MaximalLeftCond posSet ε → P.MaximalRightCond posSet ε →
  IsMaximalIn (· ∈ epsBalancedNonOverlappingCodes α posSet n ε) (P.epsBalancedCode posSet ε)`.
- `Papers.arxiv_2410_18458.FimmelPartition.suffix_flatten_prefix_allWords`,
  `Papers.arxiv_2410_18458.FimmelPartition.not_rightBlock_prefix_leftBlocks`:
  shared block-flattening prefix/suffix incompatibility lemmas reused by the necessity proofs.

## Source correspondence

Corresponds to `main.tex` (`\label{section:balanced}`, L357–L390):
- `\label{proposition:maximal_epsilon_balanced}` (`(⇐)` direction, L377–L390) —
  `FimmelPartition.maximal_epsBalancedCode_of_conds`.
-/

public section

namespace Papers.arxiv_2410_18458

open Finset

/-! ### Shared block-chain, suffix, and reversal helpers -/

section MaximalHelpers

namespace FimmelPartition

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (P : FimmelPartition α n)

/-- Appending a left block `u ∈ P.left a` and right block `v ∈ P.right b` lies in
`P.left (a + b) ∪ P.right (a + b)` when `a + b < n`, and in `P.code` when `a + b = n`. -/
lemma mem_levelUnion_or_code_append {a b : ℕ} {u v : List α}
    (hu : u ∈ P.left a) (hv : v ∈ P.right b) :
    (a + b < n → u ++ v ∈ P.left (a + b) ∪ P.right (a + b)) ∧
      (a + b = n → u ++ v ∈ P.code) := by
  have ha := P.left_pos_of_mem hu
  have hb := P.right_pos_of_mem hv
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_⟩
  · rw [P.union_step (by omega) hlt, Finset.mem_biUnion]
    refine ⟨a, Finset.mem_Icc.mpr ⟨ha.1, by omega⟩, mem_wordMul.mpr ⟨u, hu, v, ?_, rfl⟩⟩
    simpa [Nat.add_sub_cancel_left] using hv
  · rw [P.mem_code_iff]
    refine ⟨a, Finset.mem_Icc.mpr ⟨ha.1, by omega⟩, mem_wordMul.mpr ⟨u, hu, v, ?_, rfl⟩⟩
    simpa [← heq] using hv

omit [Fintype α] [DecidableEq α] in
private lemma list_sum_len_posCount [DecidableEq α] (posSet : Finset α) :
    ∀ L : List (List α),
      L.flatten.length = (L.map List.length).sum ∧
      posCount posSet L.flatten = (L.map (posCount posSet)).sum
  | [] => by simp
  | x :: xs => by
    obtain ⟨ih1, ih2⟩ := list_sum_len_posCount posSet xs
    simp [List.flatten_cons, List.length_append, posCount_append, ih1, ih2]

omit [Fintype α] [DecidableEq α] in
/-- Permuting a list of blocks preserves total flattened length and positive-letter count. -/
lemma list_flatten_perm_len_posCount [DecidableEq α] {posSet : Finset α}
    {L₁ L₂ : List (List α)} (hperm : L₁.Perm L₂) :
    L₁.flatten.length = L₂.flatten.length ∧
      posCount posSet L₁.flatten = posCount posSet L₂.flatten := by
  have h1 := list_sum_len_posCount posSet L₁
  have h2 := list_sum_len_posCount posSet L₂
  rw [h1.1, h2.1, h1.2, h2.2]
  exact ⟨(hperm.map List.length).sum_eq, (hperm.map (posCount posSet)).sum_eq⟩

omit [Fintype α] [DecidableEq α] in
/-- Any prefix of a code-prefix is itself a code-prefix. -/
lemma isCodePrefix_of_prefix {C : Finset (List α)} {u m : List α}
    (hum : u <+: m) (hm : IsCodePrefix C m) : IsCodePrefix C u := by
  rcases isCodePrefix_iff.mp hm with ⟨w, hw, hmw⟩
  exact isCodePrefix_iff.mpr ⟨w, hw, hum.trans hmw⟩

omit [Fintype α] [DecidableEq α] in
/-- Any suffix of a code-suffix is itself a code-suffix. -/
lemma isCodeSuffix_of_suffix {C : Finset (List α)} {v m : List α}
    (hvm : v <:+ m) (hm : IsCodeSuffix C m) : IsCodeSuffix C v := by
  rcases isCodeSuffix_iff.mp hm with ⟨w, hw, hmw⟩
  exact isCodeSuffix_iff.mpr ⟨w, hw, hvm.trans hmw⟩

include P in
/-- Every `FimmelPartition α n` has block length `2 ≤ n`. -/
lemma two_le_n : 2 ≤ n := by
  obtain ⟨u, hu⟩ := P.left_one_nonempty
  have h1 := P.left_pos_of_mem hu
  omega

/-- A nonempty suffix `s` of a concatenation of left blocks `M.flatten` that is a proper prefix
of `v ∈ P.allWords` must equal a tail concatenation `(M.drop c).flatten`. -/
lemma suffix_flatten_prefix_allWords {M : List (List α)} {v s : List α}
    (hM : ∀ x ∈ M, P.IsLeftBlock x) (hv : v ∈ P.allWords) (hs_ne : s ≠ [])
    (hs_suff : s <:+ M.flatten) (hs_pref : s <+: v) (hs_lt : s.length < v.length) :
    ∃ c : ℕ, c < M.length ∧ s = (M.drop c).flatten := by
  suffices h : ∀ (K : List (List α)) (k : ℕ), K = M.take k → k ≤ M.length →
      ∀ s : List α, s ≠ [] → s <:+ K.flatten → s <+: v → s.length < v.length →
      ∃ c : ℕ, c < k ∧ s = ((M.take k).drop c).flatten by
    obtain ⟨c, hc, hseq⟩ := h M M.length (by simp) le_rfl s hs_ne hs_suff hs_pref hs_lt
    refine ⟨c, hc, ?_⟩
    simpa using hseq
  intro K k hK hk
  induction K using List.reverseRecOn generalizing k with
  | nil =>
    intro s hs_ne hs_suff _ _
    rw [List.flatten_nil, List.suffix_nil] at hs_suff
    exact absurd hs_suff hs_ne
  | append_singleton K' last ih =>
    intro s hs_ne hs_suff hs_pref hs_lt
    have hk_pos : 1 ≤ k := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp at hK
      · omega
    have hK_len : K'.length + 1 = k := by
      have := congrArg List.length hK
      simp [List.length_take, Nat.min_eq_left hk] at this
      omega
    have hlast_mem : last ∈ M := by
      have hmem : last ∈ M.take k := hK ▸ List.mem_append_right K' List.mem_cons_self
      exact List.mem_of_mem_take hmem
    have hlast_L : P.IsLeftBlock last := hM last hlast_mem
    have hK'_eq : K' = M.take (k - 1) := by
      have h1 := congrArg List.dropLast hK
      rw [List.dropLast_concat] at h1
      rw [h1]
      refine List.ext_getElem (by simp [List.length_take]; omega) fun i hi₁ hi₂ ↦ ?_
      simp [List.getElem_take]
    simp only [List.flatten_append, List.flatten_singleton] at hs_suff
    rcases lt_trichotomy s.length last.length with hlt | heq | hgt
    · have hs_last : s <:+ last := by
        rcases hs_suff with ⟨l, hl⟩
        have hl_len : l.length = K'.flatten.length + (last.length - s.length) := by
          have := congrArg List.length hl; simp only [List.length_append] at this; omega
        have h1 : (K'.flatten ++ last).drop l.length = s := by rw [← hl, List.drop_left]
        rw [hl_len, ← List.drop_drop, List.drop_left] at h1
        exact h1 ▸ List.drop_suffix (last.length - s.length) last
      exact False.elim (P.no_proper_prefix_eq_proper_suffix s v last
        hv (P.isLeftBlock_allWords hlast_L) hs_ne hs_lt hlt hs_pref hs_last)
    · have hs_eq : s = last := by
        rcases hs_suff with ⟨l, hl⟩
        have hl_len : l.length = K'.flatten.length := by
          have := congrArg List.length hl; simp only [List.length_append] at this; omega
        have h1 : (K'.flatten ++ last).drop l.length = s := by rw [← hl, List.drop_left]
        rw [hl_len, List.drop_left] at h1
        exact h1.symm
      refine ⟨k - 1, by omega, ?_⟩
      have hdrop_eq : (M.take k).drop (k - 1) = [last] := by
        rw [← hK, show k - 1 = K'.length by omega, List.drop_left]
      rw [hdrop_eq]
      simp [hs_eq]
    · let s' := s.take (s.length - last.length)
      have hs'_len : s'.length = s.length - last.length := List.length_take_of_le (by omega)
      have hs'_pos : 0 < s'.length := by omega
      have hs'_eq : s' ++ last = s := by
        rcases hs_suff with ⟨l, hl⟩
        have hlen_sum : l.length + s.length = K'.flatten.length + last.length := by
          simpa [List.length_append] using congrArg List.length hl
        have hl_len : l.length = K'.flatten.length + last.length - s.length := by omega
        have hs_le : s.length ≤ K'.flatten.length + last.length := by omega
        have h1 : s.drop (s.length - last.length) = last := by
          have h2 : (K'.flatten ++ last).drop (K'.flatten.length + last.length - s.length) =
              s := by rw [← hl, ← hl_len, List.drop_left]
          have h3 := congrArg (List.drop (s.length - last.length)) h2
          rw [List.drop_drop,
            show K'.flatten.length + last.length - s.length + (s.length - last.length) =
              K'.flatten.length by omega, List.drop_left] at h3
          exact h3.symm
        simpa [s', h1] using List.take_append_drop (s.length - last.length) s
      have hs'_suff : s' <:+ K'.flatten := by
        rcases hs_suff with ⟨l, hl⟩
        exact ⟨l, List.append_cancel_right (by rw [List.append_assoc, hs'_eq, hl])⟩
      have hs'_pref : s' <+: v := (List.take_prefix _ s).trans hs_pref
      obtain ⟨c, hck, hs'_drop⟩ := ih (k - 1) hK'_eq (by omega) s'
        (List.ne_nil_of_length_pos hs'_pos) hs'_suff hs'_pref (by omega)
      refine ⟨c, by omega, ?_⟩
      have htake_split : M.take k = M.take (k - 1) ++ [last] := by rw [← hK, hK'_eq]
      rw [htake_split, List.drop_append_of_le_length (by simp [List.length_take]; omega),
        List.flatten_append, List.flatten_singleton, ← hs'_drop, hs'_eq]

/-- If left block `x` is a proper prefix of left block `y`, then `y.drop x.length` begins with
a right block. -/
lemma drop_prefix_of_leftBlock {x y : List α} (hx : P.IsLeftBlock x)
    (hy : P.IsLeftBlock y) (hpref : x <+: y) (hlt : x.length < y.length) :
    ∃ r : List α, P.IsRightBlock r ∧ r <+: y.drop x.length := by
  suffices h : ∀ m : ℕ, ∀ y : List α, y.length = m → P.IsLeftBlock y →
      x <+: y → x.length < y.length →
      ∃ r : List α, P.IsRightBlock r ∧ r <+: y.drop x.length from
    h y.length y rfl hy hpref hlt
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro y rfl hy hpref hlt
    have hy2 : 2 ≤ y.length := by have := P.isLeftBlock_pos hx; omega
    obtain ⟨a, b, v₁, v₂, _, _, hv₁, hv₂, hy_eq⟩ :=
      P.mem_levelUnion_decomp (P.isLeftBlock_allWords hy) hy2
    rw [← hy_eq] at hpref hlt ⊢
    rcases lt_trichotomy x.length v₁.length with hlt1 | heq1 | hgt1
    · have hpref1 : x <+: v₁ := by
        rcases hpref with ⟨t, ht⟩
        have h1 := congrArg (List.take x.length) ht
        rw [List.take_left, List.take_append_of_le_length hlt1.le] at h1
        exact h1 ▸ List.take_prefix x.length v₁
      have hv₁_len_lt : v₁.length < y.length := by
        have := P.right_pos_of_mem hv₂
        rw [← hy_eq, List.length_append, P.length_of_mem_right hv₂]
        omega
      obtain ⟨r, hr, hr_pref⟩ :=
        ih v₁.length hv₁_len_lt v₁ rfl (P.isLeftBlock_iff.mpr ⟨a, hv₁⟩) hpref1 hlt1
      exact ⟨r, hr, hr_pref.trans (by
        rw [List.drop_append_of_le_length hlt1.le]
        exact List.prefix_append _ _)⟩
    · have heq_v1 : x = v₁ := by
        rcases hpref with ⟨t, ht⟩
        have h1 := congrArg (List.take x.length) ht
        rw [List.take_left, heq1, List.take_left] at h1
        exact h1
      subst heq_v1
      exact ⟨v₂, P.isRightBlock_iff.mpr ⟨b, hv₂⟩, by rw [List.drop_left]⟩
    · have hv1_pref : v₁ <+: x := by
        rcases hpref with ⟨t, ht⟩
        have h1 := congrArg (List.take v₁.length) ht
        rw [List.take_left, List.take_append_of_le_length hgt1.le] at h1
        exact h1.symm ▸ List.take_prefix v₁.length x
      have hx_drop : x.drop v₁.length <+: v₂ := by
        rcases hpref with ⟨t, ht⟩
        have h1 := congrArg (List.drop v₁.length) ht
        rw [List.drop_left, List.drop_append_of_le_length hgt1.le] at h1
        exact ⟨t, h1⟩
      have hv1_pos : 0 < v₁.length := by
        rw [P.length_of_mem_left hv₁]; exact (P.left_pos_of_mem hv₁).1
      have hlen_app : (v₁ ++ v₂).length = v₁.length + v₂.length := List.length_append
      have hdrop_pos : 0 < (x.drop v₁.length).length := by simp; omega
      have hdrop_lt_v2 : (x.drop v₁.length).length < v₂.length := by simp; omega
      have hdrop_lt_x : (x.drop v₁.length).length < x.length := by simp; omega
      exact False.elim (P.no_proper_prefix_eq_proper_suffix (x.drop v₁.length) v₂ x
        (P.right_mem_allWords' hv₂) (P.isLeftBlock_allWords hx)
        (List.ne_nil_of_length_pos hdrop_pos) hdrop_lt_v2 hdrop_lt_x
        hx_drop (List.drop_suffix v₁.length x))

/-- No right block can occur as a prefix of a concatenation of left blocks. -/
lemma not_rightBlock_prefix_leftBlocks {y : List α} {xs : List (List α)}
    (hy : P.IsRightBlock y) (hxs : ∀ x ∈ xs, P.IsLeftBlock x) :
    ¬ (y <+: xs.flatten) := by
  suffices h : ∀ m : ℕ, ∀ y : List α, y.length = m → P.IsRightBlock y →
      ∀ xs : List (List α), (∀ x ∈ xs, P.IsLeftBlock x) → ¬ (y <+: xs.flatten) from
    h y.length y rfl hy xs hxs
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro y rfl hy xs hxs hpref
    cases xs with
    | nil =>
      simp only [List.flatten_nil, List.prefix_nil] at hpref
      have := P.isRightBlock_pos hy
      simp [hpref] at this
    | cons x xs' =>
      simp only [List.flatten_cons] at hpref
      have hx : P.IsLeftBlock x := hxs x List.mem_cons_self
      rcases lt_trichotomy y.length x.length with hlt | heq | hgt
      · have hyx : y <+: x := by
          rcases hpref with ⟨t, ht⟩
          have h1 := congrArg (List.take y.length) ht
          rw [List.take_left, List.take_append_of_le_length hlt.le] at h1
          exact h1 ▸ List.take_prefix y.length x
        rcases P.isRightBlock_iff.mp hy with ⟨iy, hiy⟩
        exact P.right_not_proper_prefix_allWords hiy (P.isLeftBlock_allWords hx) hlt hyx
      · have hyx : y = x := by
          rcases hpref with ⟨t, ht⟩
          have h1 := congrArg (List.take x.length) ht
          rw [← heq, List.take_left, heq, List.take_left] at h1
          exact h1
        rcases P.isRightBlock_iff.mp hy with ⟨iy, hiy⟩
        rcases P.isLeftBlock_iff.mp hx with ⟨ix, hix⟩
        exact P.not_mem_left_and_right hix (hyx ▸ hiy)
      · have hxy : x <+: y := by
          rcases hpref with ⟨t, ht⟩
          have h1 := congrArg (List.take x.length) ht
          rw [List.take_left, List.take_append_of_le_length hgt.le] at h1
          exact h1.symm ▸ List.take_prefix x.length y
        have hdrop_pref : y.drop x.length <+: xs'.flatten := by
          rcases hpref with ⟨t, ht⟩
          have h1 := congrArg (List.drop x.length) ht
          rw [List.drop_left, List.drop_append_of_le_length hgt.le] at h1
          exact ⟨t, h1⟩
        rcases P.isRightBlock_iff.mp hy with ⟨iy, hiy⟩
        have hx_pos := P.isLeftBlock_pos hx
        have hdrop_len : (y.drop x.length).length < y.length := by simp; omega
        rcases P.mem_levelUnion_decomp (P.right_mem_allWords' hiy) (by omega) with
          ⟨a, b, v₁, v₂, _, _, hv₁, hv₂, hy_eq⟩
        rcases lt_trichotomy x.length v₁.length with hlt1 | heq1 | hgt1
        · have hxv1 : x <+: v₁ := by
            have h1 : x <+: v₁ ++ v₂ := hy_eq ▸ hxy
            rcases h1 with ⟨t, ht⟩
            have h2 := congrArg (List.take x.length) ht
            rw [List.take_left, List.take_append_of_le_length hlt1.le] at h2
            exact h2 ▸ List.take_prefix x.length v₁
          obtain ⟨r, hr, hr_pref⟩ :=
            P.drop_prefix_of_leftBlock hx (P.isLeftBlock_iff.mpr ⟨a, hv₁⟩) hxv1 hlt1
          have hr_drop : r <+: y.drop x.length := by
            rw [← hy_eq, List.drop_append_of_le_length hlt1.le]
            exact hr_pref.trans (List.prefix_append _ _)
          exact ih r.length (by
            have h1 := List.IsPrefix.length_le hr_drop
            omega) r rfl hr xs' (fun z hz ↦ hxs z (List.mem_cons_of_mem x hz))
            (hr_drop.trans hdrop_pref)
        · have hxv1 : x = v₁ := by
            have h1 : x <+: v₁ ++ v₂ := hy_eq ▸ hxy
            rcases h1 with ⟨t, ht⟩
            have h2 := congrArg (List.take x.length) ht
            rw [List.take_left, heq1, List.take_left] at h2
            exact h2
          have hy_drop_eq : y.drop x.length = v₂ := by
            rw [← hy_eq, hxv1, List.drop_left]
          exact ih v₂.length (by
              rw [← hy_eq, List.length_append, P.length_of_mem_left hv₁]
              have := (P.left_pos_of_mem hv₁).1
              omega)
            v₂ rfl (P.isRightBlock_iff.mpr ⟨b, hv₂⟩) xs'
            (fun z hz ↦ hxs z (List.mem_cons_of_mem x hz)) (hy_drop_eq ▸ hdrop_pref)
        · have hv1x : v₁ <+: x := by
            have h1 : x <+: v₁ ++ v₂ := hy_eq ▸ hxy
            rcases h1 with ⟨t, ht⟩
            have h2 := congrArg (List.take v₁.length) ht
            rw [List.take_left, List.take_append_of_le_length hgt1.le] at h2
            exact h2.symm ▸ List.take_prefix v₁.length x
          have hxv2 : x.drop v₁.length <+: v₂ := by
            have h1 : x <+: v₁ ++ v₂ := hy_eq ▸ hxy
            rcases h1 with ⟨t, ht⟩
            have h2 := congrArg (List.drop v₁.length) ht
            rw [List.drop_left, List.drop_append_of_le_length hgt1.le] at h2
            exact ⟨t, h2⟩
          have hv1_pos : 0 < v₁.length := by
            rw [P.length_of_mem_left hv₁]; exact (P.left_pos_of_mem hv₁).1
          have hpos : 0 < (x.drop v₁.length).length := by simp; omega
          have hdrop_lt_v2 : (x.drop v₁.length).length < v₂.length := by
            have hlen_y : v₁.length + v₂.length = y.length := by
              rw [← hy_eq, List.length_append]
            simp; omega
          have hdrop_lt_x : (x.drop v₁.length).length < x.length := by simp; omega
          exact P.no_proper_prefix_eq_proper_suffix (x.drop v₁.length) v₂ x
            (P.right_mem_allWords' hv₂) (P.isLeftBlock_allWords hx)
            (List.ne_nil_of_length_pos hpos) hdrop_lt_v2 hdrop_lt_x
            hxv2 (List.drop_suffix v₁.length x)

end FimmelPartition

end MaximalHelpers

/-! ### Sufficiency of `MaximalLeftCond ∧ MaximalRightCond` (`⇐`) -/

section MaximalSufficiency

namespace FimmelPartition

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (P : FimmelPartition α n)

private lemma isLeftBlock_not_code_prefix_chain {posSet : Finset α} {ε : ℝ}
    {B : List (List α)} (hB_len : 2 ≤ B.length)
    (hB_L : ∀ x ∈ B, P.IsLeftBlock x) (hflat_len : B.flatten.length = n)
    (hp_min : epsMinPos n ε ≤ posCount posSet B.flatten)
    (hp_max : posCount posSet B.flatten ≤ epsMaxPos n ε)
    (hnp : ∀ c : ℕ, 1 ≤ c → c < B.length →
      ¬ IsCodePrefix (P.epsBalancedCode posSet ε) (B.drop c).flatten)
    (hmaxL : P.MaximalLeftCond posSet ε) :
    ∃ h : List α, h.length = B.flatten.length / 2 ∧ 0 < h.length ∧ B.flatten = h ++ h := by
  let C := P.epsBalancedCode posSet ε
  let R := B.reverse
  have hR_eq : R.length = B.length := List.length_reverse
  have hR_len : 2 ≤ R.length := by rw [hR_eq]; exact hB_len
  have hR_L : ∀ x ∈ R, P.IsLeftBlock x := fun x hx ↦ hB_L x (List.mem_reverse.mp hx)
  let k := R.length - 2
  have hk_eq : R.length = k + 2 := by omega
  have hB_eq : B.length = k + 2 := by omega
  let x0 := R[0]'(by omega)
  obtain ⟨i₀, hi₀⟩ := P.isLeftBlock_iff.mp (hR_L x0 (List.getElem_mem (by omega)))
  have hx0_bal : x0 ∈ P.leftBal posSet i₀ (posCount posSet x0) :=
    P.mem_leftBal_iff.mpr ⟨hi₀, rfl⟩
  have hlen_x0 : x0.length = i₀ := P.length_of_mem_left hi₀
  have hx0_np : ¬ IsCodePrefix C x0 := by
    have hdrop1 : (B.drop (B.length - 1)).flatten = x0 := by
      have h1 : B.drop (B.length - 1) = [x0] := by
        have hb_ne : B ≠ [] := by intro h; simp [h] at hB_len
        have hx0_last : x0 = B.getLast hb_ne := by
          simp [x0, R, List.getLast_eq_getElem]
        have hb0 : B = B.dropLast ++ [x0] := hx0_last ▸ (List.dropLast_append_getLast hb_ne).symm
        conv_lhs => rw [hb0]
        rw [List.drop_append_of_le_length (by simp)]
        simp [List.length_dropLast]
      rw [h1, List.flatten_singleton]
    rw [← hdrop1]
    exact hnp (B.length - 1) (by omega) (by omega)
  let iSeq : Fin k → ℕ := fun l ↦ (R[l.1 + 1]'(by omega)).length
  let jSeq : Fin k → ℕ := fun l ↦ posCount posSet (R[l.1 + 1]'(by omega))
  let xSeq : Fin (k + 1) → List α := fun m ↦ (B.drop (B.length - 1 - m.1)).flatten
  have hxSeq0 : xSeq 0 = x0 := by
    have h1 : B.drop (B.length - 1) = [x0] := by
      have hb_ne : B ≠ [] := by intro h; simp [h] at hB_len
      have hb0 : B = B.dropLast ++ [x0] := by
        simpa [x0, R, List.getLast_eq_getElem] using (List.dropLast_append_getLast hb_ne).symm
      conv_lhs => rw [hb0]
      rw [List.drop_append_of_le_length (by simp)]
      simp
    simp [xSeq, h1]
  have hxSeq_step : ∀ m : Fin k, xSeq m.succ = R[m.1 + 1]'(by omega) ++ xSeq m.castSucc := by
    intro m
    have hm_lt : m.1 < R.length - 2 := m.2
    have hB_len_eq : B.length = R.length := hR_eq.symm
    simp only [xSeq, Fin.val_succ, Fin.val_castSucc]
    have hidx : B.length - 1 - (m.1 + 1) < B.length := by omega
    have hsplit := List.drop_eq_getElem_cons hidx
    have heq_elem : B[B.length - 1 - (m.1 + 1)]'hidx = R[m.1 + 1]'(by omega) := by
      simp [R, List.getElem_reverse]
    rw [hsplit, List.flatten_cons, heq_elem,
      show B.length - 1 - (m.1 + 1) + 1 = B.length - 1 - m.1 by omega]
  have hsum_R : ∀ (m : ℕ) (hm : m ≤ R.length),
      (B.drop (B.length - m)).flatten.length =
        ∑ t : Fin m, (R[t.1]'(lt_of_lt_of_le t.2 hm)).length ∧
      posCount posSet (B.drop (B.length - m)).flatten =
        ∑ t : Fin m, posCount posSet (R[t.1]'(lt_of_lt_of_le t.2 hm)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hidx : B.length - (m + 1) < B.length := by omega
      have hsplit := List.drop_eq_getElem_cons hidx
      have heq_elem : B[B.length - (m + 1)]'hidx = R[m]'(by omega) := by
        have hidx_eq : B.length - 1 - m = B.length - (m + 1) := by omega
        simp only [R, List.getElem_reverse, hidx_eq]
      refine ⟨?_, ?_⟩
      · rw [hsplit, List.flatten_cons, heq_elem,
          show B.length - (m + 1) + 1 = B.length - m by omega,
          List.length_append, ih1, Fin.sum_univ_castSucc]
        exact Nat.add_comm _ _
      · rw [hsplit, List.flatten_cons, heq_elem,
          show B.length - (m + 1) + 1 = B.length - m by omega,
          posCount_append, ih2, Fin.sum_univ_castSucc]
        exact Nat.add_comm _ _
  have hsum_all := hsum_R R.length le_rfl
  rw [show B.length - R.length = 0 by simp [R], List.drop_zero] at hsum_all
  have hlen_sub : B.flatten.length =
      (i₀ + ∑ l : Fin k, iSeq l) + (R[k + 1]'(by omega)).length ∧
      posCount posSet B.flatten =
      (posCount posSet x0 + ∑ l : Fin k, jSeq l) +
        posCount posSet (R[k + 1]'(by omega)) := by
    have hs_split : ∀ (f : Fin R.length → ℕ),
        (∑ t : Fin R.length, f t) =
          (f ⟨0, by omega⟩ + ∑ l : Fin k, f ⟨l.1 + 1, by omega⟩) +
            f ⟨k + 1, by omega⟩ := by
      intro f
      let g : Fin ((k + 1) + 1) → ℕ := fun t ↦ f ⟨t.1, by omega⟩
      have hbij : (∑ t : Fin R.length, f t) = ∑ t : Fin ((k + 1) + 1), g t :=
        Finset.sum_bij (fun t _ ↦ ⟨t.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun a b _ _ h ↦ Fin.ext (by simpa using Fin.mk.inj h))
          (fun b _ ↦ ⟨⟨b.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      rw [hbij, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      simp [g, add_assoc]
    refine ⟨?_, ?_⟩
    · rw [hsum_all.1, hs_split (fun t ↦ (R[t.1]'t.2).length), ← hlen_x0]
    · rw [hsum_all.2, hs_split (fun t ↦ posCount posSet (R[t.1]'t.2))]
  obtain ⟨ilast, hilast⟩ :=
    P.isLeftBlock_iff.mp (hR_L _ (List.getElem_mem (by omega : k + 1 < R.length)))
  have hlen_last : (R[k + 1]'(by omega)).length = ilast := P.length_of_mem_left hilast
  have hilast_pos : 1 ≤ ilast ∧ ilast < n := P.left_pos_of_mem hilast
  have hi_lt : i₀ + ∑ l : Fin k, iSeq l < n := by omega
  have hj_le : posCount posSet x0 + ∑ l : Fin k, jSeq l ≤ posCount posSet B.flatten := by omega
  have hchain : ∃ xSeq' : Fin (k + 1) → List α,
      xSeq' 0 = x0 ∧
      ∀ l : Fin k, ¬ IsCodePrefix C (xSeq' l.succ) ∧
        xSeq' l.succ ∈ wordMul (P.leftBal posSet (iSeq l) (jSeq l)) {xSeq' l.castSucc} := by
    refine ⟨xSeq, hxSeq0, fun l ↦ ⟨?_, ?_⟩⟩
    · simp only [xSeq, Fin.val_succ]
      exact hnp (B.length - 1 - (l.1 + 1)) (by omega) (by omega)
    · obtain ⟨il, hil⟩ :=
        P.isLeftBlock_iff.mp (hR_L _ (List.getElem_mem (by omega : l.1 + 1 < R.length)))
      have hil_len : (R[l.1 + 1]'(by omega)).length = il := P.length_of_mem_left hil
      rw [mem_wordMul]
      refine ⟨R[l.1 + 1]'(by omega),
        P.mem_leftBal_iff.mpr
          ⟨show R[l.1 + 1]'(by omega) ∈ P.left (iSeq l) from hil_len ▸ hil, rfl⟩,
        xSeq l.castSucc, Finset.mem_singleton_self _, (hxSeq_step l).symm⟩
  rw [maximalLeftCond_def] at hmaxL
  dsimp only at hmaxL
  rcases hmaxL i₀ (posCount posSet x0) x0 hx0_bal hx0_np k iSeq jSeq (posCount posSet B.flatten)
      hi_lt hj_le hp_min hp_max hchain with hmt | ⟨hk0, hi2, hj2, hsing⟩
  · have hmem : R[k + 1]'(by omega) ∈
        P.rightBal posSet (n - (i₀ + ∑ l : Fin k, iSeq l))
          (posCount posSet B.flatten - (posCount posSet x0 + ∑ l : Fin k, jSeq l)) ∪
        P.leftBal posSet (n - (i₀ + ∑ l : Fin k, iSeq l))
          (posCount posSet B.flatten - (posCount posSet x0 + ∑ l : Fin k, jSeq l)) := by
      refine Finset.mem_union_right _ (P.mem_leftBal_iff.mpr ⟨?_, by omega⟩)
      have heq_i : n - (i₀ + ∑ l : Fin k, iSeq l) = ilast := by omega
      rwa [heq_i]
    rw [hmt] at hmem
    simp at hmem
  · have hB2 : B.length = 2 := by omega
    have hsum_i0 : (∑ l : Fin k, iSeq l) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ False.elim (by have := l.2; omega)
    have hsum_j0 : (∑ l : Fin k, jSeq l) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ False.elim (by have := l.2; omega)
    rcases B with _ | ⟨u1, _ | ⟨u0, _ | _⟩⟩ <;> simp at hB2
    have hx0_u0 : x0 = u0 := by simp [x0, R]
    have hu1_mem : u1 ∈ P.leftBal posSet i₀ (posCount posSet x0) := by
      have hru : R[k + 1]'(by omega) = u1 := by simp [R, hk0]
      rw [← hru]
      refine P.mem_leftBal_iff.mpr ⟨?_, by omega⟩
      have heq_i : ilast = i₀ := by omega
      rwa [← heq_i]
    have hu1_eq : u1 = x0 := by
      have h1 := Finset.ext_iff.mp hsing u1
      simpa [Finset.mem_union, hu1_mem] using h1
    refine ⟨u0, ?_, ?_, ?_⟩
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]
      rw [← hx0_u0, hu1_eq, hlen_x0]; omega
    · rw [← hx0_u0, hlen_x0]; exact (P.left_pos_of_mem hi₀).1
    · simp [hu1_eq, hx0_u0]

omit [Fintype α] [DecidableEq α] in
private lemma flatten_reverse_map_reverse (L : List (List α)) :
    (L.map List.reverse).reverse.flatten = L.flatten.reverse := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma isRightBlock_not_code_suffix_chain {posSet : Finset α} {ε : ℝ}
    {B : List (List α)} (hB_len : 2 ≤ B.length)
    (hB_R : ∀ x ∈ B, P.IsRightBlock x) (hflat_len : B.flatten.length = n)
    (hp_min : epsMinPos n ε ≤ posCount posSet B.flatten)
    (hp_max : posCount posSet B.flatten ≤ epsMaxPos n ε)
    (hns : ∀ c : ℕ, 1 ≤ c → c < B.length →
      ¬ IsCodeSuffix (P.epsBalancedCode posSet ε) (B.take c).flatten)
    (hmaxR : P.MaximalRightCond posSet ε) :
    ∃ h : List α, h.length = B.flatten.length / 2 ∧ 0 < h.length ∧ B.flatten = h ++ h := by
  let B' := (B.map List.reverse).reverse
  have hB'_len : 2 ≤ B'.length := by simpa [B'] using hB_len
  have hB'_L : ∀ x ∈ B', P.symm.IsLeftBlock x := by
    intro x hx
    simp only [B', List.mem_reverse, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    rcases P.isRightBlock_iff.mp (hB_R y hy) with ⟨i, hi⟩
    exact P.symm.isLeftBlock_iff.mpr
      ⟨i, by rw [P.symm_left]; exact Finset.mem_image.mpr ⟨y, hi, rfl⟩⟩
  have hB'_flat : B'.flatten = B.flatten.reverse := flatten_reverse_map_reverse B
  have hB'_pos : posCount posSet B'.flatten = posCount posSet B.flatten := by
    rw [hB'_flat]; simp [posCount_def, List.countP_reverse]
  have hnp : ∀ c : ℕ, 1 ≤ c → c < B'.length →
      ¬ IsCodePrefix (P.symm.epsBalancedCode posSet ε) (B'.drop c).flatten := by
    intro c hc1 hclt hpref
    have hdrop_eq : (B'.drop c).flatten = ((B.take (B.length - c)).flatten).reverse := by
      have h1 : B'.drop c = ((B.take (B.length - c)).map List.reverse).reverse := by
        simp only [B']
        rw [List.drop_reverse, List.length_map, List.map_take]
      rw [h1, flatten_reverse_map_reverse]
    rw [hdrop_eq, P.isCodePrefix_symm_iff] at hpref
    have hclt' : c < B.length := by simpa [B'] using hclt
    exact hns (B.length - c) (by omega) (by omega) hpref
  have hmaxL : P.symm.MaximalLeftCond posSet ε := (P.symm_maximalLeftCond_iff posSet ε).mpr hmaxR
  obtain ⟨h, hlen, hpos, heq⟩ := P.symm.isLeftBlock_not_code_prefix_chain hB'_len hB'_L
    (by rw [hB'_flat, List.length_reverse, hflat_len]) (by rwa [hB'_pos]) (by rwa [hB'_pos])
    hnp hmaxL
  refine ⟨h.reverse, by simpa [hB'_flat] using hlen, by simpa using hpos, ?_⟩
  have h1 := congrArg List.reverse heq
  rw [hB'_flat, List.reverse_reverse, List.reverse_append] at h1
  exact h1

omit [Fintype α] [DecidableEq α] in
private lemma no_double_prefix_of_nonOverlapping {D : Finset (List α)}
    (hD_no : IsNonOverlapping n D) {w h U V : List α} (hwD : w ∈ D) (hUV : w = V ++ U)
    (hsplit : U ++ V = h ++ h) (hlen : h.length = n / 2) (hpos : 0 < h.length) : False := by
  have hw_len : w.length = n := hD_no.length_eq hwD
  have hUV_w : (U ++ V).length = w.length := by rw [hUV]; simp [Nat.add_comm]
  have hn_eq : h.length + h.length = n := by
    have h1 := congrArg List.length hsplit
    rw [hUV_w, hw_len, List.length_append] at h1
    omega
  have hlt_n : h.length < n := by omega
  obtain ⟨h', h'_len, h'_eq⟩ : ∃ h' : List α, h'.length = h.length ∧ w = h' ++ h' := by
    by_cases hUh : U.length ≤ h.length
    · have hU_pref : U <+: h := by
        have h1 := congrArg (List.take U.length) hsplit
        rw [List.take_left, List.take_append_of_le_length hUh] at h1
        exact h1 ▸ List.take_prefix U.length h
      rcases hU_pref with ⟨s, hs⟩
      have hV_eq : V = s ++ U ++ s := by
        have h2 := congrArg (List.drop U.length) hsplit
        rw [List.drop_left] at h2
        rw [← hs, List.append_assoc, List.drop_left] at h2
        simpa [List.append_assoc] using h2
      refine ⟨s ++ U, by simp [← hs]; omega, ?_⟩
      rw [hUV, hV_eq, List.append_assoc, List.append_assoc]
    · have hh_lt : h.length < U.length := by omega
      have hh_pref : h <+: U := by
        have h1 := congrArg (List.take h.length) hsplit
        rw [List.take_left, List.take_append_of_le_length hh_lt.le] at h1
        exact h1.symm ▸ List.take_prefix h.length U
      rcases hh_pref with ⟨t, ht⟩
      have h_eq_tV : h = t ++ V := by
        have h2 := congrArg (List.drop h.length) hsplit
        rw [← ht, List.append_assoc, List.drop_left, List.drop_left] at h2
        exact h2.symm
      refine ⟨V ++ t, by rw [h_eq_tV]; simp [Nat.add_comm], ?_⟩
      rw [hUV, ← ht, h_eq_tV]
      simp [List.append_assoc]
  exact (isNonOverlapping_iff.mp hD_no).2 w hwD w hwD h'
    (List.ne_nil_of_length_pos (by omega)) (by rw [hw_len]; omega)
    (h'_eq ▸ List.prefix_append _ _) (h'_eq ▸ List.suffix_append _ _)

private lemma single_boundary_merge {posSet : Finset α} {ε : ℝ}
    (hmaxL : P.MaximalLeftCond posSet ε) (hmaxR : P.MaximalRightCond posSet ε)
    {D : Finset (List α)} (hCD : P.epsBalancedCode posSet ε ⊆ D)
    (hD_no : IsNonOverlapping n D)
    {w : List α} (hwD : w ∈ D) (hw_bal : IsEpsBalanced posSet ε w)
    {U V : List α} (hUV : w = V ++ U) :
    ∀ m : ℕ, ∀ L_bs R_bs : List (List α), L_bs.length + R_bs.length = m →
      1 ≤ L_bs.length → 1 ≤ R_bs.length →
      (∀ b ∈ L_bs, P.IsLeftBlock b) → (∀ b ∈ R_bs, P.IsRightBlock b) →
      L_bs.flatten ++ R_bs.flatten = U ++ V →
      L_bs.dropLast.flatten.length < U.length →
      R_bs.tail.flatten.length < V.length →
      False := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro L_bs R_bs hm hL1 hR1 hL hR hUV_flat hL_inv hR_inv
    have hw_len : w.length = n := hD_no.length_eq hwD
    have hUV_len : (U ++ V).length = n := by
      simp only [List.length_append] at hw_len ⊢; rw [hUV, List.length_append] at hw_len; omega
    have hpos_UV : posCount posSet (U ++ V) = posCount posSet w := by
      rw [hUV, posCount_append, posCount_append]; ring
    have hp_bal : epsMinPos n ε ≤ posCount posSet (U ++ V) ∧
        posCount posSet (U ++ V) ≤ epsMaxPos n ε := by
      rw [hpos_UV]; rw [isEpsBalanced_def, hw_len] at hw_bal; exact hw_bal
    have hU_pos : 0 < U.length := by omega
    have hV_pos : 0 < V.length := by omega
    rcases Nat.eq_or_lt_of_le (show 2 ≤ L_bs.length + R_bs.length by omega) with h2 | hgt2
    · have hL_len1 : L_bs.length = 1 := by omega
      have hR_len1 : R_bs.length = 1 := by omega
      rcases L_bs with _ | ⟨u, _ | _⟩ <;> simp at hL_len1
      rcases R_bs with _ | ⟨v, _ | _⟩ <;> simp at hR_len1
      obtain ⟨iu, hiu⟩ := P.isLeftBlock_iff.mp (hL u List.mem_cons_self)
      obtain ⟨iv, hiv⟩ := P.isRightBlock_iff.mp (hR v List.mem_cons_self)
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hUV_flat
      have hlen_sum : iu + iv = n := by
        have hlen := congrArg List.length hUV_flat
        rw [List.length_append, P.length_of_mem_left hiu, P.length_of_mem_right hiv,
          hUV_len] at hlen
        exact hlen
      have huv_code : u ++ v ∈ P.code := (P.mem_levelUnion_or_code_append hiu hiv).2 hlen_sum
      have huv_C : u ++ v ∈ P.epsBalancedCode posSet ε := by
        rw [P.epsBalancedCode_eq_filter, Finset.mem_filter, isEpsBalanced_def]
        have hlen_uv : (u ++ v).length = n := by
          rw [List.length_append, P.length_of_mem_left hiu, P.length_of_mem_right hiv, hlen_sum]
        have hpos_uv : posCount posSet (u ++ v) = posCount posSet (U ++ V) := by
          simpa using congrArg (posCount posSet) hUV_flat
        exact ⟨huv_code, by rwa [hlen_uv, hpos_uv]⟩
      rw [hUV_flat] at huv_C
      exact (isNonOverlapping_iff.mp hD_no).2 (U ++ V) (hCD huv_C) w hwD U
        (List.ne_nil_of_length_pos hU_pos) (by simp only [List.length_append]; omega)
        (List.prefix_append U V) (hUV ▸ List.suffix_append V U)
    · have hL_ne : L_bs ≠ [] := List.ne_nil_of_length_pos hL1
      have hR_ne : R_bs ≠ [] := List.ne_nil_of_length_pos hR1
      let u_last := L_bs.getLast hL_ne
      let v_head := R_bs.head hR_ne
      have hu_mem : u_last ∈ L_bs := List.getLast_mem hL_ne
      have hv_mem : v_head ∈ R_bs := List.head_mem hR_ne
      obtain ⟨iu, hiu⟩ := P.isLeftBlock_iff.mp (hL u_last hu_mem)
      obtain ⟨iv, hiv⟩ := P.isRightBlock_iff.mp (hR v_head hv_mem)
      have hsplitL : L_bs = L_bs.dropLast ++ [u_last] := (List.dropLast_append_getLast hL_ne).symm
      have hsplitR : R_bs = v_head :: R_bs.tail := (List.cons_head_tail hR_ne).symm
      have hsum_blocks : (L_bs.dropLast.flatten).length + (u_last.length + v_head.length) +
          (R_bs.tail.flatten).length = n := by
        have h1 := congrArg List.length hUV_flat
        conv_lhs at h1 => rw [hsplitL, hsplitR, List.flatten_append, List.flatten_singleton,
          List.flatten_cons]
        simp only [List.length_append, hUV_len] at h1
        omega
      have hrem_pos : 1 ≤ L_bs.dropLast.length + R_bs.tail.length := by
        have : L_bs.dropLast.length = L_bs.length - 1 := List.length_dropLast
        have : R_bs.tail.length = R_bs.length - 1 := List.length_tail
        omega
      have hiuv_lt : iu + iv < n := by
        have hlen_u : u_last.length = iu := P.length_of_mem_left hiu
        have hlen_v : v_head.length = iv := P.length_of_mem_right hiv
        have hrem_len_pos : 0 < L_bs.dropLast.flatten.length + R_bs.tail.flatten.length := by
          rcases Nat.lt_or_ge 0 L_bs.dropLast.length with hdl | hdl
          · have hdl_ne : L_bs.dropLast ≠ [] := List.ne_nil_of_length_pos hdl
            have hpos := P.isLeftBlock_pos
              (hL (L_bs.dropLast.head hdl_ne) (List.dropLast_subset _ (List.head_mem hdl_ne)))
            have hne_fl : L_bs.dropLast.flatten ≠ [] := by
              rw [← List.cons_head_tail hdl_ne, List.flatten_cons]
              intro h
              have h1 := congrArg List.length h
              simp only [List.length_append, List.length_nil] at h1
              omega
            have := List.length_pos_of_ne_nil hne_fl; omega
          · have htl : 0 < R_bs.tail.length := by omega
            have htl_ne : R_bs.tail ≠ [] := List.ne_nil_of_length_pos htl
            have hpos := P.isRightBlock_pos
              (hR (R_bs.tail.head htl_ne) (List.mem_of_mem_tail (List.head_mem htl_ne)))
            have hne_fl : R_bs.tail.flatten ≠ [] := by
              rw [← List.cons_head_tail htl_ne, List.flatten_cons]
              intro h
              have h1 := congrArg List.length h
              simp only [List.length_append, List.length_nil] at h1
              omega
            have := List.length_pos_of_ne_nil hne_fl; omega
        omega
      have huv_lr := (P.mem_levelUnion_or_code_append hiu hiv).1 hiuv_lt
      let M := u_last ++ v_head
      have hflat_M : L_bs.dropLast.flatten ++ M ++ R_bs.tail.flatten = U ++ V := by
        rw [← hUV_flat, hsplitL, hsplitR, List.flatten_append, List.flatten_singleton,
          List.flatten_cons]
        simp [M, List.append_assoc]
      rcases Finset.mem_union.mp huv_lr with hM_L | hM_R
      · let L' := L_bs.dropLast ++ [M]
        let R' := R_bs.tail
        have hL'_len : L'.length = L_bs.length := by simp [L', List.length_dropLast]; omega
        have hL'_L : ∀ b ∈ L', P.IsLeftBlock b := by
          intro b hb
          rcases List.mem_append.mp hb with hb1 | hb2
          · exact hL b (List.dropLast_subset _ hb1)
          · rw [List.mem_singleton] at hb2; exact P.isLeftBlock_iff.mpr ⟨iu + iv, hb2 ▸ hM_L⟩
        have hL'_flat : L'.flatten ++ R'.flatten = U ++ V := by
          simpa [L', R', List.flatten_append, List.flatten_singleton, List.append_assoc] using
            hflat_M
        have hL'_inv : L'.dropLast.flatten.length < U.length := by
          simpa [L', List.dropLast_concat] using hL_inv
        by_cases hR'_nil : R' = []
        · have hR'_fl : R'.flatten = [] := by simp [hR'_nil]
          have hL'_fl : L'.flatten = U ++ V := by simpa [hR'_fl] using hL'_flat
          have hL'_len2 : 2 ≤ L'.length := by
            have : R'.length = R_bs.length - 1 := List.length_tail
            have : R'.length = 0 := by simp [hR'_nil]
            omega
          have hnp : ∀ c : ℕ, 1 ≤ c → c < L'.length →
              ¬ IsCodePrefix (P.epsBalancedCode posSet ε) (L'.drop c).flatten := by
            intro c hc1 hclt hpre
            rcases isCodePrefix_iff.mp hpre with ⟨v, hv, hpref⟩
            have hL'_ne : L' ≠ [] := List.ne_nil_of_length_pos (by omega)
            have htake_sub : L'.take c = L'.dropLast.take c := by
              conv_lhs => rw [← List.dropLast_append_getLast hL'_ne]
              exact List.take_append_of_le_length (by simp [List.length_dropLast]; omega)
            have htake_le : (L'.take c).flatten.length < U.length := by
              have hsp := List.take_append_drop c L'.dropLast
              have hle : (L'.dropLast.take c).flatten.length ≤ L'.dropLast.flatten.length := by
                have h1 := congrArg (fun x ↦ (List.flatten x).length) hsp
                simp only [List.flatten_append, List.length_append] at h1
                omega
              rw [htake_sub]
              exact lt_of_le_of_lt hle hL'_inv
            have hsplit_fl : (L'.take c).flatten ++ (L'.drop c).flatten = U ++ V := by
              rw [← List.flatten_append, List.take_append_drop, hL'_fl]
            have htake_pos : 0 < (L'.take c).flatten.length := by
              have htc_ne : L'.take c ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
              have hpos := P.isLeftBlock_pos
                (hL'_L _ (List.mem_of_mem_take (List.head_mem htc_ne)))
              rw [← List.cons_head_tail htc_ne, List.flatten_cons, List.length_append]
              omega
            have hlen_split : (L'.take c).flatten.length + (L'.drop c).flatten.length =
                U.length + V.length := by
              simpa [List.length_append] using congrArg List.length hsplit_fl
            let s := (L'.drop c).flatten
            have hs_len_eq : s.length = (L'.drop c).flatten.length := rfl
            have hUV_n : U.length + V.length = n := by rw [← List.length_append, hUV_len]
            have hs_gt_V : V.length < s.length := by omega
            have hs_lt_n : s.length < n := by omega
            have hs_suff : s <:+ U ++ V := ⟨(L'.take c).flatten, hsplit_fl⟩
            rcases hs_suff with ⟨l, hl⟩
            have hl_len : l.length + s.length = U.length + V.length := by
              simpa [List.length_append] using congrArg List.length hl
            have hs_drop : s.drop (s.length - V.length) = V := by
              have h1 := congrArg (List.drop (s.length - V.length))
                (congrArg (List.drop l.length) hl)
              rw [List.drop_left, List.drop_drop,
                show l.length + (s.length - V.length) = U.length by omega,
                List.drop_append, List.drop_eq_nil_of_le le_rfl, List.nil_append,
                Nat.sub_self, List.drop_zero] at h1
              exact h1
            let u' := s.take (s.length - V.length)
            have hu'_eq : u' ++ V = s := by
              simpa [u', hs_drop] using List.take_append_drop (s.length - V.length) s
            have hu'_pos : 0 < u'.length := by simp [u', List.length_take]; omega
            have hu'_suff_U : u' <:+ U := ⟨l, List.append_cancel_right (by
              rw [List.append_assoc, hu'_eq, hl])⟩
            have hu'_suff_w : u' <:+ w :=
              hu'_suff_U.trans (hUV ▸ List.suffix_append V U)
            have hu'_pref_v : u' <+: v := (List.take_prefix _ s).trans hpref
            have hv_len : v.length = n := hD_no.length_eq (hCD hv)
            exact (isNonOverlapping_iff.mp hD_no).2 v (hCD hv) w hwD u'
              (List.ne_nil_of_length_pos hu'_pos) (by simp [u', List.length_take]; omega)
              hu'_pref_v hu'_suff_w
          obtain ⟨h, hlen, hpos, hhh⟩ := P.isLeftBlock_not_code_prefix_chain hL'_len2 hL'_L
            (by rw [hL'_fl, hUV_len]) (by rw [hL'_fl]; exact hp_bal.1)
            (by rw [hL'_fl]; exact hp_bal.2) hnp hmaxL
          exact no_double_prefix_of_nonOverlapping hD_no hwD hUV (hL'_fl ▸ hhh)
            (by rw [hL'_fl, hUV_len] at hlen; exact hlen) hpos
        · have hR'_len1 : 1 ≤ R'.length := List.length_pos_of_ne_nil hR'_nil
          have hm' : L'.length + R'.length < m := by
            have : R'.length = R_bs.length - 1 := List.length_tail; omega
          have hR'_inv : R'.tail.flatten.length < V.length := by
            have hR'_ne : R' ≠ [] := hR'_nil
            have hle : R'.tail.flatten.length ≤ R'.flatten.length := by
              have h1 := congrArg (fun x ↦ (List.flatten x).length) (List.cons_head_tail hR'_ne)
              simp only [List.flatten_cons, List.length_append] at h1
              omega
            exact lt_of_le_of_lt hle hR_inv
          exact ih (L'.length + R'.length) hm' L' R' rfl (by omega) hR'_len1 hL'_L
            (fun b hb ↦ hR b (List.mem_of_mem_tail hb)) hL'_flat hL'_inv hR'_inv
      · let L' := L_bs.dropLast
        let R' := M :: R_bs.tail
        have hR'_len : R'.length = R_bs.length := by simp [R', List.length_tail]; omega
        have hR'_R : ∀ b ∈ R', P.IsRightBlock b := by
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb2
          · exact P.isRightBlock_iff.mpr ⟨iu + iv, hM_R⟩
          · exact hR b (List.mem_of_mem_tail hb2)
        have hR'_flat : L'.flatten ++ R'.flatten = U ++ V := by
          simpa [L', R', List.flatten_cons, List.append_assoc] using hflat_M
        have hR'_inv : R'.tail.flatten.length < V.length := by simpa [R'] using hR_inv
        by_cases hL'_nil : L' = []
        · have hL'_fl : L'.flatten = [] := by simp [hL'_nil]
          have hR'_fl : R'.flatten = U ++ V := by simpa [hL'_fl] using hR'_flat
          have hR'_len2 : 2 ≤ R'.length := by
            have : L'.length = L_bs.length - 1 := List.length_dropLast
            have : L'.length = 0 := by simp [hL'_nil]
            omega
          have hns : ∀ c : ℕ, 1 ≤ c → c < R'.length →
              ¬ IsCodeSuffix (P.epsBalancedCode posSet ε) (R'.take c).flatten := by
            intro c hc1 hclt hsuf
            rcases isCodeSuffix_iff.mp hsuf with ⟨v, hv, hsuff⟩
            have hdrop_sub : R'.drop c = R'.tail.drop (c - 1) := by
              rcases Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0) with ⟨c', rfl⟩
              rfl
            have hdrop_le : (R'.drop c).flatten.length < V.length := by
              have hsp := List.take_append_drop (c - 1) R'.tail
              have hle : (R'.tail.drop (c - 1)).flatten.length ≤ R'.tail.flatten.length := by
                have h1 := congrArg (fun x ↦ (List.flatten x).length) hsp
                simp only [List.flatten_append, List.length_append] at h1
                omega
              rw [hdrop_sub]
              exact lt_of_le_of_lt hle hR'_inv
            have hsplit_fl : (R'.take c).flatten ++ (R'.drop c).flatten = U ++ V := by
              rw [← List.flatten_append, List.take_append_drop, hR'_fl]
            have hdrop_pos : 0 < (R'.drop c).flatten.length := by
              have hdc_ne : R'.drop c ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
              have hpos := P.isRightBlock_pos
                (hR'_R _ (List.mem_of_mem_drop (List.head_mem hdc_ne)))
              rw [← List.cons_head_tail hdc_ne, List.flatten_cons, List.length_append]
              omega
            have hlen_split : (R'.take c).flatten.length + (R'.drop c).flatten.length =
                U.length + V.length := by
              simpa [List.length_append] using congrArg List.length hsplit_fl
            let s := (R'.take c).flatten
            have hs_len_eq : s.length = (R'.take c).flatten.length := rfl
            have hUV_n : U.length + V.length = n := by rw [← List.length_append, hUV_len]
            have hs_gt_U : U.length < s.length := by omega
            have hs_lt_n : s.length < n := by omega
            have hs_pref : s <+: U ++ V := ⟨(R'.drop c).flatten, hsplit_fl⟩
            rcases hs_pref with ⟨r, hr⟩
            have hU_eq : s.take U.length = U := by
              have h1 := congrArg (List.take U.length) hr
              rw [List.take_append_of_le_length hs_gt_U.le,
                List.take_append_of_le_length le_rfl, List.take_length] at h1
              exact h1
            let v' := s.drop U.length
            have hv'_eq : U ++ v' = s := by
              simpa [v', hU_eq] using List.take_append_drop U.length s
            have hv'_pos : 0 < v'.length := by simp [v']; omega
            have hv'_pref_V : v' <+: V := ⟨r, List.append_cancel_left (by
              rw [← List.append_assoc, hv'_eq, hr])⟩
            have hv'_pref_w : v' <+: w :=
              hv'_pref_V.trans (hUV ▸ List.prefix_append V U)
            have hv'_suff_v : v' <:+ v := List.IsSuffix.trans ⟨U, hv'_eq⟩ hsuff
            have hw_len_n : w.length = n := hw_len
            exact (isNonOverlapping_iff.mp hD_no).2 w hwD v (hCD hv) v'
              (List.ne_nil_of_length_pos hv'_pos) (by rw [hw_len_n]; simp [v']; omega)
              hv'_pref_w hv'_suff_v
          obtain ⟨h, hlen, hpos, hhh⟩ := P.isRightBlock_not_code_suffix_chain hR'_len2 hR'_R
            (by rw [hR'_fl, hUV_len]) (by rw [hR'_fl]; exact hp_bal.1)
            (by rw [hR'_fl]; exact hp_bal.2) hns hmaxR
          exact no_double_prefix_of_nonOverlapping hD_no hwD hUV (hR'_fl ▸ hhh)
            (by rw [hR'_fl, hUV_len] at hlen; exact hlen) hpos
        · have hL'_len1 : 1 ≤ L'.length := List.length_pos_of_ne_nil hL'_nil
          have hm' : L'.length + R'.length < m := by
            have : L'.length = L_bs.length - 1 := List.length_dropLast; omega
          have hL'_inv : L'.dropLast.flatten.length < U.length := by
            have hL'_ne : L' ≠ [] := hL'_nil
            have hle : L'.dropLast.flatten.length ≤ L'.flatten.length := by
              have h1 := congrArg (fun x ↦ (List.flatten x).length)
                (List.dropLast_append_getLast hL'_ne)
              simp only [List.flatten_append, List.length_append] at h1
              omega
            exact lt_of_le_of_lt hle hL_inv
          exact ih (L'.length + R'.length) hm' L' R' rfl hL'_len1 (by omega)
            (fun b hb ↦ hL b (List.dropLast_subset _ hb)) hR'_R hR'_flat hL'_inv hR'_inv

/-- Sufficiency `(⇐)` of Proposition 10:
`P.MaximalLeftCond posSet ε` and `P.MaximalRightCond posSet ε` imply maximality of
`P.epsBalancedCode posSet ε` among `ε`-balanced non-overlapping codes of length `n`. -/
lemma maximal_epsBalancedCode_of_conds {posSet : Finset α} {ε : ℝ}
    (hmaxL : P.MaximalLeftCond posSet ε) (hmaxR : P.MaximalRightCond posSet ε) :
    IsMaximalIn (· ∈ epsBalancedNonOverlappingCodes α posSet n ε) (P.epsBalancedCode posSet ε) := by
  rw [isMaximalIn_iff_not_insert fun {_ _} hsub hD ↦ by
    rw [mem_epsBalancedNonOverlappingCodes_iff] at hD ⊢
    exact ⟨hD.1.subset hsub, fun w hw ↦ hD.2 w (hsub hw)⟩]
  refine ⟨mem_epsBalancedNonOverlappingCodes_iff.mpr
      ⟨P.epsBalancedCode_isNonOverlapping posSet ε, P.epsBalancedCode_isEpsBalanced posSet ε⟩,
    fun w hw_not hins ↦ ?_⟩
  have hins' := mem_epsBalancedNonOverlappingCodes_iff.mp hins
  have hD_no : IsNonOverlapping n (insert w (P.epsBalancedCode posSet ε)) := hins'.1
  have hw_bal : IsEpsBalanced posSet ε w := hins'.2 w (Finset.mem_insert_self _ _)
  have hw_len : w.length = n := hD_no.length_eq (Finset.mem_insert_self _ _)
  have hn2 : 2 ≤ n := P.two_le_n
  have hCD : P.epsBalancedCode posSet ε ⊆ insert w (P.epsBalancedCode posSet ε) :=
    Finset.subset_insert _ _
  let GoodB (m : ℕ) : Prop :=
    ∃ B : List (List α), B.length = m ∧
      (∀ b ∈ B, P.IsLeftBlock b ∨ P.IsRightBlock b) ∧ B.flatten = w
  have hex_init : GoodB n := by
    have hmap_flat : ∀ l : List α, (l.map ([·])).flatten = l := fun l ↦ by
      induction l with
      | nil => simp
      | cons a as ih => simp [ih]
    refine ⟨w.map ([·]), by simp [hw_len], fun b hb ↦ ?_, hmap_flat w⟩
    rw [List.mem_map] at hb
    rcases hb with ⟨a, _, rfl⟩
    have ha1 : [a] ∈ P.left 1 ∪ P.right 1 := by
      rw [P.union_one, List.mem_wordsOfLength]; rfl
    rcases Finset.mem_union.mp ha1 with hl | hr
    · exact Or.inl (P.isLeftBlock_iff.mpr ⟨1, hl⟩)
    · exact Or.inr (P.isRightBlock_iff.mpr ⟨1, hr⟩)
  classical
  let m₀ := Nat.find ⟨n, hex_init⟩
  obtain ⟨B, hB_len, hB_lr, hB_flat⟩ := Nat.find_spec ⟨n, hex_init⟩
  have hB_min : ∀ B' : List (List α), (∀ b ∈ B', P.IsLeftBlock b ∨ P.IsRightBlock b) →
      B'.flatten = w → B.length ≤ B'.length := fun B' h1 h2 ↦
    hB_len ▸ Nat.find_min' ⟨n, hex_init⟩ ⟨B', rfl, h1, h2⟩
  have hB_len2 : 2 ≤ B.length := by
    rcases B with _ | ⟨b, _ | bs⟩
    · simp only [List.flatten_nil] at hB_flat; rw [← hB_flat] at hw_len; omega
    · simp only [List.flatten_singleton] at hB_flat
      rcases hB_lr b List.mem_cons_self with hbL | hbR
      · rcases P.isLeftBlock_iff.mp hbL with ⟨i, hi⟩
        have := (P.left_pos_of_mem hi).2; have := P.length_of_mem_left hi
        rw [← hB_flat] at hw_len; omega
      · rcases P.isRightBlock_iff.mp hbR with ⟨i, hi⟩
        have := (P.right_pos_of_mem hi).2; have := P.length_of_mem_right hi
        rw [← hB_flat] at hw_len; omega
    · simp
  have hno_LR : ∀ i (hi : i + 1 < B.length),
      ¬ (P.IsLeftBlock (B[i]'(by omega)) ∧ P.IsRightBlock (B[i + 1]'hi)) := by
    rintro i hi ⟨hbL, hbR⟩
    obtain ⟨a, ha⟩ := P.isLeftBlock_iff.mp hbL
    obtain ⟨b, hb⟩ := P.isRightBlock_iff.mp hbR
    have hsplit : B = B.take i ++ [B[i]'(by omega), B[i + 1]'hi] ++ B.drop (i + 2) := by
      conv_lhs => rw [← List.take_append_drop i B, List.drop_eq_getElem_cons (by omega),
        List.drop_eq_getElem_cons hi]
      simp [List.append_assoc]
    have hflat_split : (B.take i).flatten ++ (B[i] ++ B[i + 1]) ++
        (B.drop (i + 2)).flatten = w := by
      have h1 := congrArg List.flatten hsplit
      rw [List.flatten_append, List.flatten_append, List.flatten_cons, List.flatten_cons,
        List.flatten_nil, List.append_nil] at h1
      rw [← h1, hB_flat]
    have hrem_zero_or : a + b = n ∨ a + b < n := by
      have hlen_all := congrArg List.length hflat_split
      simp only [List.length_append, P.length_of_mem_left ha, P.length_of_mem_right hb,
        hw_len] at hlen_all
      omega
    rcases hrem_zero_or with hab_n | hab_lt
    · have hw_code : B[i] ++ B[i + 1] ∈ P.code :=
        (P.mem_levelUnion_or_code_append ha hb).2 hab_n
      have hsub_len : (B.take i).flatten.length = 0 ∧ (B.drop (i + 2)).flatten.length = 0 := by
        have hlen_all := congrArg List.length hflat_split
        simp only [List.length_append, P.length_of_mem_left ha, P.length_of_mem_right hb,
          hw_len] at hlen_all
        omega
      have hnil1 : (B.take i).flatten = [] := List.eq_nil_of_length_eq_zero hsub_len.1
      have hnil2 : (B.drop (i + 2)).flatten = [] := List.eq_nil_of_length_eq_zero hsub_len.2
      rw [hnil1, hnil2, List.nil_append, List.append_nil] at hflat_split
      exact hw_not (P.epsBalancedCode_eq_filter posSet ε ▸ Finset.mem_filter.mpr
        ⟨hflat_split ▸ hw_code, hw_bal⟩)
    · have hm_lr := (P.mem_levelUnion_or_code_append ha hb).1 hab_lt
      let B' := B.take i ++ [B[i] ++ B[i + 1]] ++ B.drop (i + 2)
      have hB'_len : B'.length = B.length - 1 := by
        simp [B', List.length_take, List.length_drop]; omega
      have hB'_lr : ∀ x ∈ B', P.IsLeftBlock x ∨ P.IsRightBlock x := by
        intro x hx
        simp only [B', List.mem_append, List.mem_singleton] at hx
        rcases hx with (hx1 | rfl) | hx2
        · exact hB_lr x (List.mem_of_mem_take hx1)
        · exact Finset.mem_union.mp hm_lr |>.elim
            (fun h ↦ Or.inl (P.isLeftBlock_iff.mpr ⟨a + b, h⟩))
            (fun h ↦ Or.inr (P.isRightBlock_iff.mpr ⟨a + b, h⟩))
        · exact hB_lr x (List.mem_of_mem_drop hx2)
      have hB'_flat : B'.flatten = w := by
        simpa [B', List.flatten_append, List.append_assoc] using hflat_split
      have hle := hB_min B' hB'_lr hB'_flat
      omega
  have hp_w : epsMinPos n ε ≤ posCount posSet w ∧ posCount posSet w ≤ epsMaxPos n ε := by
    rw [isEpsBalanced_def, hw_len] at hw_bal; exact hw_bal
  by_cases h_allL : ∀ x ∈ B, P.IsLeftBlock x
  · have hnp : ∀ c : ℕ, 1 ≤ c → c < B.length →
        ¬ IsCodePrefix (P.epsBalancedCode posSet ε) (B.drop c).flatten := by
      intro c hc1 hclt hpre
      rcases isCodePrefix_iff.mp hpre with ⟨v, hv, hpref⟩
      have hq_ne : (B.drop c).flatten ≠ [] := by
        have hdrop_ne : B.drop c ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
        have hpos := P.isLeftBlock_pos (h_allL _ (List.mem_of_mem_drop (List.head_mem hdrop_ne)))
        rw [← List.cons_head_tail hdrop_ne, List.flatten_cons]
        intro h
        have h1 := congrArg List.length h
        simp only [List.length_append, List.length_nil] at h1
        omega
      have hq_suff : (B.drop c).flatten <:+ w := by
        conv_rhs => rw [← hB_flat, ← List.take_append_drop c B, List.flatten_append]
        exact List.suffix_append _ _
      have hq_lt : (B.drop c).flatten.length < v.length := by
        have hv_len : v.length = n := hD_no.length_eq (hCD hv)
        have hpre_ne : (B.take c).flatten ≠ [] := by
          have htake_ne : B.take c ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
          have hpos := P.isLeftBlock_pos (h_allL _ (List.mem_of_mem_take (List.head_mem htake_ne)))
          rw [← List.cons_head_tail htake_ne, List.flatten_cons]
          intro h
          have h1 := congrArg List.length h
          simp only [List.length_append, List.length_nil] at h1
          omega
        have hsp_len : (B.take c).flatten.length + (B.drop c).flatten.length = n := by
          rw [← List.length_append, ← List.flatten_append, List.take_append_drop, hB_flat, hw_len]
        have := List.length_pos_of_ne_nil hpre_ne
        omega
      exact (isNonOverlapping_iff.mp hD_no).2 v (hCD hv) w (Finset.mem_insert_self _ _)
        (B.drop c).flatten hq_ne hq_lt hpref hq_suff
    obtain ⟨h, hlen, hpos, hhh⟩ := P.isLeftBlock_not_code_prefix_chain hB_len2 h_allL
      (hB_flat.symm ▸ hw_len) (hB_flat.symm ▸ hp_w.1) (hB_flat.symm ▸ hp_w.2) hnp hmaxL
    rw [hB_flat, hw_len] at hlen
    exact (isNonOverlapping_iff.mp hD_no).2 w (Finset.mem_insert_self _ _) w
      (Finset.mem_insert_self _ _) h (List.ne_nil_of_length_pos hpos)
      (by rw [hw_len]; omega)
      (hB_flat ▸ hhh ▸ List.prefix_append _ _) (hB_flat ▸ hhh ▸ List.suffix_append _ _)
  · by_cases h_allR : ∀ x ∈ B, P.IsRightBlock x
    · have hns : ∀ c : ℕ, 1 ≤ c → c < B.length →
          ¬ IsCodeSuffix (P.epsBalancedCode posSet ε) (B.take c).flatten := by
        intro c hc1 hclt hsuf
        rcases isCodeSuffix_iff.mp hsuf with ⟨v, hv, hsuff⟩
        have hq_ne : (B.take c).flatten ≠ [] := by
          have htake_ne : B.take c ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
          have hpos := P.isRightBlock_pos (h_allR _ (List.mem_of_mem_take (List.head_mem htake_ne)))
          rw [← List.cons_head_tail htake_ne, List.flatten_cons]
          intro h
          have h1 := congrArg List.length h
          simp only [List.length_append, List.length_nil] at h1
          omega
        have hq_pref : (B.take c).flatten <+: w := by
          conv_rhs => rw [← hB_flat, ← List.take_append_drop c B, List.flatten_append]
          exact List.prefix_append _ _
        have hq_lt : (B.take c).flatten.length < w.length := by
          have hsuf_ne : (B.drop c).flatten ≠ [] := by
            have hdrop_ne : B.drop c ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
            have hpos := P.isRightBlock_pos
              (h_allR _ (List.mem_of_mem_drop (List.head_mem hdrop_ne)))
            rw [← List.cons_head_tail hdrop_ne, List.flatten_cons]
            intro h
            have h1 := congrArg List.length h
            simp only [List.length_append, List.length_nil] at h1
            omega
          have hsp_len : (B.take c).flatten.length + (B.drop c).flatten.length = w.length := by
            rw [← List.length_append, ← List.flatten_append, List.take_append_drop, hB_flat]
          have := List.length_pos_of_ne_nil hsuf_ne
          omega
        exact (isNonOverlapping_iff.mp hD_no).2 w (Finset.mem_insert_self _ _) v (hCD hv)
          (B.take c).flatten hq_ne hq_lt hq_pref hsuff
      obtain ⟨h, hlen, hpos, hhh⟩ := P.isRightBlock_not_code_suffix_chain hB_len2 h_allR
        (hB_flat.symm ▸ hw_len) (hB_flat.symm ▸ hp_w.1) (hB_flat.symm ▸ hp_w.2) hns hmaxR
      rw [hB_flat, hw_len] at hlen
      exact (isNonOverlapping_iff.mp hD_no).2 w (Finset.mem_insert_self _ _) w
        (Finset.mem_insert_self _ _) h (List.ne_nil_of_length_pos hpos)
        (by rw [hw_len]; omega)
        (hB_flat ▸ hhh ▸ List.prefix_append _ _) (hB_flat ▸ hhh ▸ List.suffix_append _ _)
    · push Not at h_allL h_allR
      obtain ⟨xR, hxR_mem, hxR_notL⟩ := h_allL
      obtain ⟨xL, hxL_mem, hxL_notR⟩ := h_allR
      let S_R : Finset ℕ := (Finset.range B.length).filter fun i ↦
        ∃ hi : i < B.length, P.IsRightBlock (B[i]'hi)
      obtain ⟨iR, hiR_lt, hiR_eq⟩ := List.mem_iff_getElem.mp hxR_mem
      have hiR_mem : iR ∈ S_R :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiR_lt, hiR_lt, by
          rcases hB_lr xR hxR_mem with hL | hR
          · exact absurd hL hxR_notL
          · rwa [hiR_eq]⟩
      let rmax := S_R.max' ⟨iR, hiR_mem⟩
      have hrmax_mem : rmax ∈ S_R := Finset.max'_mem S_R ⟨iR, hiR_mem⟩
      have hrmax_lt : rmax < B.length := Finset.mem_range.mp (Finset.mem_filter.mp hrmax_mem).1
      let L_bs := B.drop (rmax + 1)
      let R_bs := B.take (rmax + 1)
      have hB_split : B = R_bs ++ L_bs := (List.take_append_drop (rmax + 1) B).symm
      have hL_bs_L : ∀ b ∈ L_bs, P.IsLeftBlock b := by
        intro b hb
        obtain ⟨j, hj, hbj⟩ := List.mem_iff_getElem.mp hb
        have hlt_B : rmax + 1 + j < B.length := by simp [L_bs] at hj; omega
        have hmem_B : B[rmax + 1 + j] ∈ B := List.getElem_mem hlt_B
        rcases hB_lr B[rmax + 1 + j] hmem_B with hL | hR
        · rw [← hbj]; simp only [L_bs, List.getElem_drop]; exact hL
        · exfalso
          have hmemS : rmax + 1 + j ∈ S_R :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_B, hlt_B, hR⟩
          have hle := Finset.le_max' S_R (rmax + 1 + j) hmemS
          omega
      have hR_bs_R : ∀ b ∈ R_bs, P.IsRightBlock b := by
        intro b hb
        obtain ⟨j, hj, hbj⟩ := List.mem_iff_getElem.mp hb
        have hlt_B : j < B.length := by simp [R_bs] at hj; omega
        have hle_rmax : j ≤ rmax := by simp [R_bs] at hj; omega
        have hj_eq : b = B[j] := by rw [← hbj]; simp [R_bs, List.getElem_take]
        suffices ∀ k ≤ rmax, ∀ hk : k < B.length, P.IsRightBlock B[k] from
          hj_eq ▸ this j hle_rmax hlt_B
        intro k hk hk_lt
        have hdiff : ∀ d, rmax - d < B.length → P.IsRightBlock B[rmax - d] := by
          intro d hd
          induction d with
          | zero => exact (Finset.mem_filter.mp hrmax_mem).2.2
          | succ d ih =>
            have hlt1 : rmax - d < B.length := by omega
            have ih_r := ih hlt1
            by_cases hzero : rmax - d = 0
            · have heq0 : rmax - (d + 1) = rmax - d := by omega
              simp only [heq0]; exact ih_r
            · have hsucc_lt : (rmax - (d + 1)) + 1 < B.length := by omega
              rcases hB_lr B[rmax - (d + 1)] (List.getElem_mem (by omega)) with hL | hR
              · exfalso
                refine hno_LR (rmax - (d + 1)) hsucc_lt ⟨hL, ?_⟩
                have heq1 : rmax - (d + 1) + 1 = rmax - d := by omega
                simp only [heq1]; exact ih_r
              · exact hR
        have heqk : rmax - (rmax - k) = k := by omega
        have hd0 := hdiff (rmax - k) (by omega)
        simp only [heqk] at hd0
        exact hd0
      have hR_bs_len : 1 ≤ R_bs.length := by simp [R_bs]; omega
      have hL_bs_len : 1 ≤ L_bs.length := by
        by_contra h0
        have hL0 : L_bs = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hB_eq_R : B = R_bs := by rw [hB_split, hL0, List.append_nil]
        exact hxL_notR (hR_bs_R xL (hB_eq_R ▸ hxL_mem))
      let U := L_bs.flatten
      let V := R_bs.flatten
      have hUV : w = V ++ U := by
        rw [← hB_flat]; conv_lhs => rw [hB_split, List.flatten_append]
      have hL_inv : L_bs.dropLast.flatten.length < U.length := by
        have hL_ne : L_bs ≠ [] := List.ne_nil_of_length_pos hL_bs_len
        have hpos := P.isLeftBlock_pos (hL_bs_L _ (List.getLast_mem hL_ne))
        have hsp : U = L_bs.dropLast.flatten ++ L_bs.getLast hL_ne := by
          conv_lhs => simp only [U]; rw [← List.dropLast_append_getLast hL_ne]
          simp [List.flatten_append]
        rw [hsp, List.length_append]
        omega
      have hR_inv : R_bs.tail.flatten.length < V.length := by
        have hR_ne : R_bs ≠ [] := List.ne_nil_of_length_pos hR_bs_len
        have hpos := P.isRightBlock_pos (hR_bs_R _ (List.head_mem hR_ne))
        have hsp : V = R_bs.head hR_ne ++ R_bs.tail.flatten := by
          conv_lhs => simp only [V]; rw [← List.cons_head_tail hR_ne, List.flatten_cons]
        rw [hsp, List.length_append]
        omega
      exact P.single_boundary_merge hmaxL hmaxR hCD hD_no (Finset.mem_insert_self _ _)
        hw_bal hUV (L_bs.length + R_bs.length) L_bs R_bs rfl hL_bs_len hR_bs_len hL_bs_L hR_bs_R
        rfl hL_inv hR_inv

end FimmelPartition

end MaximalSufficiency

end Papers.arxiv_2410_18458
