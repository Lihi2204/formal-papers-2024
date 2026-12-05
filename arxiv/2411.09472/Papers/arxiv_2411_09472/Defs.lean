module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rao Li, "An Algorithm for the Longest
   Common Subsequence and Substring Problem for Multiple Strings", arXiv:2411.09472,
   https://arxiv.org/abs/2411.09472. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Bounds.Defs
import CslibFrontier.Foundations.Data.List.Extract
import Mathlib.Data.List.Infix
import Mathlib.Order.Lattice.Nat

/-!
# Definitions for the Multiple-String Longest Common Subsequence and Substring Problem

This module formalizes the core definitions from Sections 1–2 of Rao Li, *An Algorithm for the
Longest Common Subsequence and Substring Problem for Multiple Strings* (`arXiv:2411.09472`):

- common subsequences of `X₁, ..., Xₛ` that are common substrings (infixes) of `Y₁, ..., Yₜ`
  (`IsCommonSubseqSubstr`) and longest such strings (`IsLongestCommonSubseqSubstr`),
- the prefix-subsequence / prefix-suffix admissibility conditions `(1.1)`–`(1.s)`,
  `(2.1)`–`(2.t)`, and maximality condition `(3.1)` (`IsPrefixSubseqSuffix`,
  `IsOptimalSuffixLcss`),
- existence and uniqueness of the optimal string `Z[i₁, ..., iₛ; j₁, ..., jₜ]` (`suffixLcss`),
- existence of an optimal solution and the optimal length `lcssLength`, and
- the dynamic-programming table index types `TableIdx` and `PosIdx`.

All definitions and results hold over an arbitrary alphabet `α : Type*` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2411_09472

section CoreDefs

variable {α : Type*} {s t : ℕ}

/-- A string `H` is admissible for the `(s, t)`-longest common subsequence and substring problem
on `(X, Y)` if it is a subsequence of every `X u` (`u : Fin s`) and a substring (infix) of every
`Y v` (`v : Fin t`). -/
structure IsCommonSubseqSubstr (X : Fin s → List α) (Y : Fin t → List α) (H : List α) : Prop where
  /-- `H` is a subsequence of every `X u`. -/
  sublist : ∀ u : Fin s, H.Sublist (X u)
  /-- `H` is a substring (infix) of every `Y v`. -/
  is_infix : ∀ v : Fin t, H <:+: Y v

/-- `H` is a longest string that is a subsequence of `X₁, ..., Xₛ` and a substring of
`Y₁, ..., Yₜ` (Section 1 of `main.tex`). -/
structure IsLongestCommonSubseqSubstr (X : Fin s → List α) (Y : Fin t → List α)
    (H : List α) : Prop where
  /-- `H` is a common subsequence of `X` and common substring of `Y`. -/
  admissible : IsCommonSubseqSubstr X Y H
  /-- No admissible string is strictly longer than `H`. -/
  maximal : ∀ H' : List α, IsCommonSubseqSubstr X Y H' → H'.length ≤ H.length

/-- A string `H` satisfies conditions `(1.1)`–`(1.s)` and `(2.1)`–`(2.t)` at prefix lengths
`(i, j)` if `H` is a subsequence of every prefix `X_u[i_u] = (X u).take (i u)` and a suffix of
every prefix `Y_v[j_v] = (Y v).take (j v)` (Section 2 of `main.tex`). -/
structure IsPrefixSubseqSuffix (X : Fin s → List α) (Y : Fin t → List α)
    (i : Fin s → ℕ) (j : Fin t → ℕ) (H : List α) : Prop where
  /-- Conditions `(1.1)`–`(1.s)`: `H` is a subsequence of `X_u[i_u]` for every `u`. -/
  sublist_take : ∀ u : Fin s, H.Sublist ((X u).take (i u))
  /-- Conditions `(2.1)`–`(2.t)`: `H` is a suffix of `Y_v[j_v]` for every `v`. -/
  is_suffix_take : ∀ v : Fin t, H <:+ (Y v).take (j v)

/-- `H` satisfies conditions `(1.1)`–`(1.s)`, `(2.1)`–`(2.t)`, and `(3.1)` at prefix lengths
`(i, j)`: it is a longest string which is a subsequence of every `X_u[i_u]` and a suffix of
every `Y_v[j_v]`. -/
structure IsOptimalSuffixLcss (X : Fin s → List α) (Y : Fin t → List α)
    (i : Fin s → ℕ) (j : Fin t → ℕ) (H : List α) : Prop where
  /-- `H` satisfies `(1.1)`–`(1.s)` and `(2.1)`–`(2.t)`. -/
  admissible : IsPrefixSubseqSuffix X Y i j H
  /-- Condition `(3.1)`: `H` has maximum length among strings satisfying `(1.1)`–`(2.t)`. -/
  maximal : ∀ H' : List α, IsPrefixSubseqSuffix X Y i j H' → H'.length ≤ H.length

/-- The empty string is a subsequence of every `X u` and a substring of every `Y v`. -/
theorem isCommonSubseqSubstr_nil (X : Fin s → List α) (Y : Fin t → List α) :
    IsCommonSubseqSubstr X Y [] :=
  ⟨fun _ ↦ List.nil_sublist _, fun _ ↦ List.nil_infix⟩

/-- The empty string satisfies conditions `(1.1)`–`(2.t)` at every `(i, j)`. -/
theorem isPrefixSubseqSuffix_nil (X : Fin s → List α) (Y : Fin t → List α)
    (i : Fin s → ℕ) (j : Fin t → ℕ) :
    IsPrefixSubseqSuffix X Y i j [] :=
  ⟨fun _ ↦ List.nil_sublist _, fun _ ↦ List.nil_suffix⟩

/-- Every string admissible at prefix lengths `(i, j)` is a common subsequence of `X` and a
common substring of `Y`. -/
theorem IsPrefixSubseqSuffix.isCommonSubseqSubstr {X : Fin s → List α} {Y : Fin t → List α}
    {i : Fin s → ℕ} {j : Fin t → ℕ} {H : List α} (hH : IsPrefixSubseqSuffix X Y i j H) :
    IsCommonSubseqSubstr X Y H :=
  ⟨fun u ↦ (hH.sublist_take u).trans (List.take_sublist _ _),
    fun v ↦ (hH.is_suffix_take v).isInfix.trans (List.take_prefix _ _).isInfix⟩

/-- The length of any common subsequence-substring is bounded by the length of each `Y v`. -/
theorem IsCommonSubseqSubstr.length_le_right {X : Fin s → List α} {Y : Fin t → List α}
    {H : List α} (hH : IsCommonSubseqSubstr X Y H) (v : Fin t) :
    H.length ≤ (Y v).length :=
  (hH.is_infix v).length_le

/-- The length of any prefix-admissible string at `(i, j)` is bounded by `((Y v).take (j v)).length`
for each `v : Fin t`. -/
theorem IsPrefixSubseqSuffix.length_le_take_right {X : Fin s → List α} {Y : Fin t → List α}
    {i : Fin s → ℕ} {j : Fin t → ℕ} {H : List α} (hH : IsPrefixSubseqSuffix X Y i j H)
    (v : Fin t) :
    H.length ≤ ((Y v).take (j v)).length :=
  (hH.is_suffix_take v).length_le

/-- Two suffixes of the same list having equal lengths are identical. -/
theorem eq_of_isSuffix_of_length_eq {l₁ l₂ l : List α}
    (h₁ : l₁ <:+ l) (h₂ : l₂ <:+ l) (hlen : l₁.length = l₂.length) : l₁ = l₂ := by
  rcases h₁ with ⟨p₁, hp₁⟩
  rcases h₂ with ⟨p₂, hp₂⟩
  have hplen : p₁.length = p₂.length := by
    have h1 := congrArg List.length hp₁
    have h2 := congrArg List.length hp₂
    simp only [List.length_append] at h1 h2
    omega
  exact (List.append_inj (hp₁.trans hp₂.symm) hplen).2

/-- A suffix `H` of `l.take j` (with `j ≤ l.length`) equals the slice
`l.extract (j - H.length) j`. -/
theorem eq_extract_of_isSuffix_take {l H : List α} {j : ℕ}
    (hj : j ≤ l.length) (hH : H <:+ l.take j) :
    H = l.extract (j - H.length) j := by
  have hlen : H.length ≤ j := by
    have h := hH.length_le
    rw [List.length_take, Nat.min_eq_left hj] at h
    exact h
  have hsuf : l.extract (j - H.length) j <:+ l.take j := by
    refine ⟨l.take (j - H.length), ?_⟩
    exact (List.take_eq_take_append_extract l (Nat.sub_le j H.length)).symm
  have hexlen : (l.extract (j - H.length) j).length = H.length := by
    rw [List.extract_eq_take_drop, List.length_take, List.length_drop]
    omega
  exact eq_of_isSuffix_of_length_eq hH hsuf hexlen.symm

/-- For `t > 0`, the optimal string `Z[i₁, ..., iₛ; j₁, ..., jₜ]` at `(i, j)` is unique. -/
theorem IsOptimalSuffixLcss.unique {X : Fin s → List α} {Y : Fin t → List α} (ht : 0 < t)
    {i : Fin s → ℕ} {j : Fin t → ℕ} {H₁ H₂ : List α}
    (h₁ : IsOptimalSuffixLcss X Y i j H₁) (h₂ : IsOptimalSuffixLcss X Y i j H₂) :
    H₁ = H₂ :=
  eq_of_isSuffix_of_length_eq (h₁.admissible.is_suffix_take ⟨0, ht⟩)
    (h₂.admissible.is_suffix_take ⟨0, ht⟩)
    (le_antisymm (h₂.maximal H₁ h₁.admissible) (h₁.maximal H₂ h₂.admissible))

private theorem exists_longest_of_bounded {P : List α → Prop} {B : ℕ}
    (h0 : P []) (hbdd : ∀ H, P H → H.length ≤ B) :
    ∃ H : List α, P H ∧ ∀ H', P H' → H'.length ≤ H.length := by
  classical
  let S : Set ℕ := {k | ∃ H : List α, P H ∧ H.length = k}
  have hne : S.Nonempty := ⟨0, [], h0, rfl⟩
  have hbdd' : BddAbove S := ⟨B, fun k hk ↦ by rcases hk with ⟨H, hPH, rfl⟩; exact hbdd H hPH⟩
  have hmem : sSup S ∈ S := Nat.sSup_mem hne hbdd'
  rcases hmem with ⟨H, hPH, hHlen⟩
  refine ⟨H, hPH, fun H' hPH' ↦ ?_⟩
  rw [hHlen]
  exact le_csSup hbdd' ⟨H', hPH', rfl⟩

/-- For `t > 0`, there exists a (unique) optimal string satisfying conditions `(1.1)`–`(3.1)`
at any prefix lengths `(i, j)`. -/
theorem exists_isOptimalSuffixLcss (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (i : Fin s → ℕ) (j : Fin t → ℕ) :
    ∃ H : List α, IsOptimalSuffixLcss X Y i j H := by
  obtain ⟨H, h1, h2⟩ := exists_longest_of_bounded (isPrefixSubseqSuffix_nil X Y i j)
    fun _ hH ↦ hH.length_le_take_right ⟨0, ht⟩
  exact ⟨H, ⟨h1, h2⟩⟩

/-- For `t > 0`, there exists a longest common subsequence of `X₁, ..., Xₛ` and substring of
`Y₁, ..., Yₜ`. -/
theorem exists_isLongestCommonSubseqSubstr (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t) :
    ∃ H : List α, IsLongestCommonSubseqSubstr X Y H := by
  obtain ⟨H, h1, h2⟩ := exists_longest_of_bounded (isCommonSubseqSubstr_nil X Y)
    fun _ hH ↦ hH.length_le_right ⟨0, ht⟩
  exact ⟨H, ⟨h1, h2⟩⟩

/-- The unique string `Z[i₁, ..., iₛ; j₁, ..., jₜ]` satisfying conditions `(1.1)`–`(3.1)`
at prefix lengths `(i, j)` (Section 2 of `main.tex`). -/
noncomputable def suffixLcss (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (i : Fin s → ℕ) (j : Fin t → ℕ) : List α :=
  Classical.choose (exists_isOptimalSuffixLcss X Y ht i j)

/-- Specification of `suffixLcss`: it satisfies conditions `(1.1)`–`(3.1)`. -/
theorem suffixLcss_spec (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (i : Fin s → ℕ) (j : Fin t → ℕ) :
    IsOptimalSuffixLcss X Y i j (suffixLcss X Y ht i j) :=
  Classical.choose_spec (exists_isOptimalSuffixLcss X Y ht i j)

/-- Any string satisfying `IsOptimalSuffixLcss X Y i j H` equals `suffixLcss X Y ht i j`. -/
theorem eq_suffixLcss_of_isOptimal {X : Fin s → List α} {Y : Fin t → List α} (ht : 0 < t)
    {i : Fin s → ℕ} {j : Fin t → ℕ} {H : List α} (hH : IsOptimalSuffixLcss X Y i j H) :
    H = suffixLcss X Y ht i j :=
  hH.unique ht (suffixLcss_spec X Y ht i j)

/-- Any string admissible at `(i, j)` has length at most `(suffixLcss X Y ht i j).length`. -/
theorem length_le_suffixLcss {X : Fin s → List α} {Y : Fin t → List α} (ht : 0 < t)
    {i : Fin s → ℕ} {j : Fin t → ℕ} {H : List α} (hH : IsPrefixSubseqSuffix X Y i j H) :
    H.length ≤ (suffixLcss X Y ht i j).length :=
  (suffixLcss_spec X Y ht i j).maximal H hH

/-- If any `i u = 0`, then `Z[i₁, ..., iₛ; j₁, ..., jₜ]` is the empty string. -/
theorem suffixLcss_eq_nil_of_zero_left {X : Fin s → List α} {Y : Fin t → List α} (ht : 0 < t)
    {i : Fin s → ℕ} {j : Fin t → ℕ} {u : Fin s} (hu : i u = 0) :
    suffixLcss X Y ht i j = [] := by
  have hsub := (suffixLcss_spec X Y ht i j).admissible.sublist_take u
  rw [hu, List.take_zero] at hsub
  exact List.sublist_nil.mp hsub

/-- If any `j v = 0`, then `Z[i₁, ..., iₛ; j₁, ..., jₜ]` is the empty string. -/
theorem suffixLcss_eq_nil_of_zero_right {X : Fin s → List α} {Y : Fin t → List α} (ht : 0 < t)
    {i : Fin s → ℕ} {j : Fin t → ℕ} {v : Fin t} (hv : j v = 0) :
    suffixLcss X Y ht i j = [] := by
  have hsuf := (suffixLcss_spec X Y ht i j).admissible.is_suffix_take v
  rw [hv, List.take_zero] at hsuf
  exact List.suffix_nil.mp hsuf

/-- `Z[i₁, ..., iₛ; j₁, ..., jₜ]` equals the slice of `Y v` ending at `j v` of length
`|Z[i; j]|` whenever `j v ≤ (Y v).length`. -/
theorem suffixLcss_eq_extract {X : Fin s → List α} {Y : Fin t → List α} (ht : 0 < t)
    {i : Fin s → ℕ} {j : Fin t → ℕ} (v : Fin t) (hj : j v ≤ (Y v).length) :
    suffixLcss X Y ht i j =
      (Y v).extract (j v - (suffixLcss X Y ht i j).length) (j v) :=
  eq_extract_of_isSuffix_take hj ((suffixLcss_spec X Y ht i j).admissible.is_suffix_take v)

/-- The optimal length of a common subsequence of `X₁, ..., Xₛ` and substring of `Y₁, ..., Yₜ`. -/
noncomputable def lcssLength (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t) : ℕ :=
  (Classical.choose (exists_isLongestCommonSubseqSubstr X Y ht)).length

/-- Every longest common subsequence-substring has length equal to `lcssLength X Y ht`. -/
theorem IsLongestCommonSubseqSubstr.length_eq {X : Fin s → List α} {Y : Fin t → List α}
    (ht : 0 < t) {H : List α} (hH : IsLongestCommonSubseqSubstr X Y H) :
    H.length = lcssLength X Y ht := by
  have hspec := Classical.choose_spec (exists_isLongestCommonSubseqSubstr X Y ht)
  exact le_antisymm (hspec.maximal H hH.admissible) (hH.maximal _ hspec.admissible)

/-- `lcssLength X Y ht` is the greatest length attained by a common subsequence of `X` and
common substring of `Y`. -/
theorem isGreatest_lcssLength (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t) :
    IsGreatest {k : ℕ | ∃ H : List α, IsCommonSubseqSubstr X Y H ∧ H.length = k}
      (lcssLength X Y ht) := by
  have hspec := Classical.choose_spec (exists_isLongestCommonSubseqSubstr X Y ht)
  refine ⟨⟨_, hspec.admissible, rfl⟩, fun k hk ↦ ?_⟩
  rcases hk with ⟨H, hH, rfl⟩
  exact hspec.maximal H hH

/-- Every common subsequence of `X` and substring of `Y` has length at most `lcssLength X Y ht`. -/
theorem length_le_lcssLength {X : Fin s → List α} {Y : Fin t → List α} (ht : 0 < t)
    {H : List α} (hH : IsCommonSubseqSubstr X Y H) :
    H.length ≤ lcssLength X Y ht :=
  (isGreatest_lcssLength X Y ht).2 ⟨H, hH, rfl⟩

/-- Index domain `(0..m₁) × ... × (0..mₛ) × (0..n₁) × ... × (0..nₜ)` of the dynamic-programming
table `W` in Algorithm A. -/
abbrev TableIdx (X : Fin s → List α) (Y : Fin t → List α) : Type :=
  ((u : Fin s) → Fin ((X u).length + 1)) × ((v : Fin t) → Fin ((Y v).length + 1))

/-- Interior (positive) index domain `(1..m₁) × ... × (1..mₛ) × (1..n₁) × ... × (1..nₜ)` of the
nested loops in Algorithm A, represented in 0-based `Fin` coordinates (where `p` represents
1-based index `p.val + 1`). -/
abbrev PosIdx (X : Fin s → List α) (Y : Fin t → List α) : Type :=
  ((u : Fin s) → Fin (X u).length) × ((v : Fin t) → Fin (Y v).length)

end CoreDefs

end Papers.arxiv_2411_09472
