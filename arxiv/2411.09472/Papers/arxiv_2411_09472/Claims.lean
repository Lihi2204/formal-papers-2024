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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2411_09472.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Sum

/-!
# Section 2 Claims and Remarks

This module formalizes all claims and remarks from Section 2 of Rao Li, *An Algorithm for the
Longest Common Subsequence and Substring Problem for Multiple Strings* (`arXiv:2411.09472`,
`main.tex`:60–379):

- **Claim 1** (`claim1`, `claim1_length`, `main.tex`:94–102): when `y[1, j₁], ..., y[t, jₜ]` are
  not all equal, `Z[i₁, ..., iₛ; j₁, ..., jₜ]` is the empty string.
- **Claim 2** (`suffixLcss_match_all`, `claim2`, `main.tex`:104–173): when all `y[v, jᵥ]` and
  `x[u, iᵤ]` share a common element `u₁`,
  `|Z[i₁, ..., iₛ; j₁, ..., jₜ]| = |Z[i₁ - 1, ..., iₛ - 1; j₁ - 1, ..., jₜ - 1]| + 1`.
- **Claim 3** (`claim3`, `main.tex`:175–246): when all `y[v, jᵥ]` equal `v₁` and every
  `x[u, iᵤ] ≠ v₁`, `|Z[i; j]| = |Z[i - 1; j]|`.
- **Claim 4 & Remark 1 / Claim 4'** (`suffixLcss_eq_of_mismatch`, `claim4`, `claim4_prime`,
  `main.tex`:248–348): when all `y[v, jᵥ]` equal `w₁`, decrementing any subset of coordinates `u`
  with `x[u, iᵤ] ≠ w₁` leaves `Z[i; j]` unchanged (and hence preserves its length).
- **Remark 2** (`remark2_sum_choose`, `remark2_formats_card`, `main.tex`:349–353): the total number
  of mismatch-subset formats is `∑ a ∈ Finset.range (s + 1), s.choose a = 2 ^ s`.
- **Claim 5** (`claim5`, `claim5_isGreatest`, `main.tex`:355–379): the length `b` of any longest
  common subsequence of `X₁, ..., Xₛ` and substring of `Y₁, ..., Yₜ` equals the maximum of
  `|Z[i; j]|` over all `1 ≤ iᵤ ≤ mᵤ` and `1 ≤ jᵥ ≤ nᵥ`.

All results hold over an arbitrary alphabet `α : Type*` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2411_09472

section ListHelpers

variable {α : Type*}

private theorem take_succ_eq_append (l : List α) (k : Fin l.length) :
    l.take (k.val + 1) = l.take k.val ++ [l[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem k.isLt, Option.toList_some]
  rfl

private theorem append_singleton_suffix_append_singleton_iff {H l : List α} {a b : α} :
    (H ++ [a]) <:+ (l ++ [b]) ↔ a = b ∧ H <:+ l := by
  constructor
  · rintro ⟨p, hp⟩
    rw [← List.append_assoc] at hp
    have hlen : (p ++ H).length = l.length := by
      have h := congrArg List.length hp
      simp only [List.length_append, List.length_singleton] at h ⊢
      omega
    obtain ⟨hpl, hab⟩ := List.append_inj hp hlen
    exact ⟨List.singleton_injective hab, p, hpl⟩
  · rintro ⟨rfl, p, rfl⟩
    exact ⟨p, by rw [List.append_assoc]⟩

private theorem sublist_append_singleton_of_ne {H l : List α} {a b : α}
    (hsub : (H ++ [a]).Sublist (l ++ [b])) (hne : a ≠ b) :
    (H ++ [a]).Sublist l := by
  have hrev : (a :: H.reverse).Sublist (b :: l.reverse) := by
    simpa [List.reverse_append] using hsub.reverse
  cases hrev with
  | cons _ h =>
    simpa [List.reverse_append] using h.reverse
  | cons_cons _ _ =>
    exact (hne rfl).elim

private theorem append_singleton_sublist_append_singleton_iff {H l : List α} {a : α} :
    (H ++ [a]).Sublist (l ++ [a]) ↔ H.Sublist l := by
  constructor
  · intro hsub
    have hrev : (a :: H.reverse).Sublist (a :: l.reverse) := by
      simpa [List.reverse_append] using hsub.reverse
    have hrev' : H.reverse.Sublist l.reverse := by
      cases hrev with
      | cons _ h => exact (List.sublist_cons_self a H.reverse).trans h
      | cons_cons _ h => exact h
    simpa using hrev'.reverse
  · intro hsub
    exact hsub.append (List.Sublist.refl [a])

private theorem exists_prefix_take_of_nonempty_sublist {H l : List α}
    (hne : H ≠ []) (hsub : H.Sublist l) :
    ∃ k : Fin l.length, H.Sublist (l.take (k.val + 1)) ∧ l[k] = H.getLast hne := by
  induction l using List.reverseRecOn with
  | nil =>
    exact (hne (List.sublist_nil.mp hsub)).elim
  | append_singleton xs x ih =>
    cases H using List.reverseRecOn with
    | nil => exact (hne rfl).elim
    | append_singleton H' a =>
      by_cases hax : a = x
      · subst hax
        refine ⟨⟨xs.length, by simp⟩, ?_, by simp⟩
        rw [show xs.length + 1 = (xs ++ [a]).length by simp, List.take_length]
        exact hsub
      · have hsub' : (H' ++ [a]).Sublist xs := sublist_append_singleton_of_ne hsub hax
        obtain ⟨k, hksub, hklast⟩ := ih hsub'
        refine ⟨⟨k.val, by simp [Nat.lt_succ_of_lt k.isLt]⟩, ?_, ?_⟩
        · rwa [List.take_append_of_le_length (Nat.succ_le_of_lt k.isLt)]
        · simpa [List.getElem_append_left k.isLt] using hklast

private theorem exists_prefix_take_of_nonempty_infix {H l : List α}
    (hne : H ≠ []) (hinf : H <:+: l) :
    ∃ k : Fin l.length, H <:+ l.take (k.val + 1) ∧ l[k] = H.getLast hne := by
  rcases hinf with ⟨p, q, hpq⟩
  have hlen : 0 < H.length := List.length_pos_of_ne_nil hne
  have hlt : p.length + H.length - 1 < l.length := by
    have := congrArg List.length hpq
    simp only [List.length_append] at this
    omega
  refine ⟨⟨p.length + H.length - 1, hlt⟩, ?_, ?_⟩
  · have hsucc : p.length + H.length - 1 + 1 = (p ++ H).length := by
      simp only [List.length_append]
      omega
    rw [hsucc, ← hpq, List.take_left]
    exact List.suffix_append p H
  · cases H using List.reverseRecOn with
    | nil => exact (hne rfl).elim
    | append_singleton H' a =>
      have hl : l = (p ++ H') ++ (a :: q) := by
        rw [← hpq]
        simp [List.append_assoc]
      simp only [List.getLast_concat]
      simp [hl]

end ListHelpers

section Section2Claims

variable {α : Type*} {s t : ℕ}

/-- **Claim 1** (`main.tex`:94–102): If `y[1, j₁], ..., y[t, jₜ]` are not all equal, then
`Z[i₁, ..., iₛ; j₁, ..., jₜ]` is the empty string. -/
theorem claim1 (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (i : (u : Fin s) → Fin (X u).length) (j : (v : Fin t) → Fin (Y v).length)
    (hneq : ∃ v₁ v₂ : Fin t, (Y v₁)[j v₁] ≠ (Y v₂)[j v₂]) :
    suffixLcss X Y ht (fun u ↦ (i u).val + 1) (fun v ↦ (j v).val + 1) = [] := by
  set Z := suffixLcss X Y ht (fun u ↦ (i u).val + 1) (fun v ↦ (j v).val + 1)
  have hspec : ∀ v : Fin t, Z <:+ (Y v).take ((j v).val + 1) :=
    (suffixLcss_spec X Y ht
      (fun u ↦ (i u).val + 1) (fun v ↦ (j v).val + 1)).admissible.is_suffix_take
  cases hZ : Z using List.reverseRecOn with
  | nil => rfl
  | append_singleton H' c =>
    rcases hneq with ⟨v₁, v₂, hv⟩
    have h1 := hspec v₁
    have h2 := hspec v₂
    rw [hZ, take_succ_eq_append] at h1 h2
    have hc1 : c = (Y v₁)[j v₁] := (append_singleton_suffix_append_singleton_iff.mp h1).1
    have hc2 : c = (Y v₂)[j v₂] := (append_singleton_suffix_append_singleton_iff.mp h2).1
    exact (hv (hc1.symm.trans hc2)).elim

/-- Length form of **Claim 1**: when `y[1, j₁], ..., y[t, jₜ]` are not all equal,
`|Z[i₁, ..., iₛ; j₁, ..., jₜ]| = 0`. -/
theorem claim1_length (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (i : (u : Fin s) → Fin (X u).length) (j : (v : Fin t) → Fin (Y v).length)
    (hneq : ∃ v₁ v₂ : Fin t, (Y v₁)[j v₁] ≠ (Y v₂)[j v₂]) :
    (suffixLcss X Y ht (fun u ↦ (i u).val + 1) (fun v ↦ (j v).val + 1)).length = 0 := by
  rw [claim1 X Y ht i j hneq, List.length_nil]

/-- String-level form of **Claim 2**: when all `y[v, jᵥ]` and all `x[u, iᵤ]` equal `u₁`,
`Z[i₁, ..., iₛ; j₁, ..., jₜ] = Z[i₁ - 1, ..., iₛ - 1; j₁ - 1, ..., jₜ - 1] ++ [u₁]`. -/
theorem suffixLcss_match_all (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (i : (u : Fin s) → Fin (X u).length) (j : (v : Fin t) → Fin (Y v).length)
    (u₁ : α)
    (hy : ∀ v : Fin t, (Y v)[j v] = u₁)
    (hx : ∀ u : Fin s, (X u)[i u] = u₁) :
    suffixLcss X Y ht (fun u ↦ (i u).val + 1) (fun v ↦ (j v).val + 1) =
      suffixLcss X Y ht (fun u ↦ (i u).val) (fun v ↦ (j v).val) ++ [u₁] := by
  symm
  apply eq_suffixLcss_of_isOptimal
  set Zα := suffixLcss X Y ht (fun u ↦ (i u).val) (fun v ↦ (j v).val)
  have hZα : IsOptimalSuffixLcss X Y (fun u ↦ (i u).val) (fun v ↦ (j v).val) Zα :=
    suffixLcss_spec X Y ht (fun u ↦ (i u).val) (fun v ↦ (j v).val)
  refine ⟨⟨fun u ↦ ?_, fun v ↦ ?_⟩, fun H hH ↦ ?_⟩
  · rw [take_succ_eq_append, hx u]
    exact (hZα.admissible.sublist_take u).append (List.Sublist.refl [u₁])
  · rw [take_succ_eq_append, hy v]
    exact append_singleton_suffix_append_singleton_iff.mpr ⟨rfl, hZα.admissible.is_suffix_take v⟩
  · cases H using List.reverseRecOn with
    | nil =>
      simp
    | append_singleton H' u₂ =>
      have hv0 := hH.is_suffix_take ⟨0, ht⟩
      rw [take_succ_eq_append, hy ⟨0, ht⟩] at hv0
      obtain ⟨hu₂, _⟩ := append_singleton_suffix_append_singleton_iff.mp hv0
      subst hu₂
      have hH' : IsPrefixSubseqSuffix X Y (fun u ↦ (i u).val) (fun v ↦ (j v).val) H' := by
        refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
        · have hu := hH.sublist_take u
          rw [take_succ_eq_append, hx u] at hu
          exact append_singleton_sublist_append_singleton_iff.mp hu
        · have hv := hH.is_suffix_take v
          rw [take_succ_eq_append, hy v] at hv
          exact (append_singleton_suffix_append_singleton_iff.mp hv).2
      have hle := hZα.maximal H' hH'
      simp only [List.length_append, List.length_singleton]
      omega

/-- **Claim 2** (`main.tex`:104–173): Suppose `u₁ = y[1, j₁] = ... = y[t, jₜ]` and
`u₁ = x[1, i₁] = ... = x[s, iₛ]`. Then
`|Z[i₁, ..., iₛ; j₁, ..., jₜ]| = |Z[i₁ - 1, ..., iₛ - 1; j₁ - 1, ..., jₜ - 1]| + 1`. -/
theorem claim2 (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (i : (u : Fin s) → Fin (X u).length) (j : (v : Fin t) → Fin (Y v).length)
    (u₁ : α)
    (hy : ∀ v : Fin t, (Y v)[j v] = u₁)
    (hx : ∀ u : Fin s, (X u)[i u] = u₁) :
    (suffixLcss X Y ht (fun u ↦ (i u).val + 1) (fun v ↦ (j v).val + 1)).length =
      (suffixLcss X Y ht (fun u ↦ (i u).val) (fun v ↦ (j v).val)).length + 1 := by
  rw [suffixLcss_match_all X Y ht i j u₁ hy hx, List.length_append, List.length_singleton]

/-- Unified mismatch invariance underlying **Claims 3, 4, and 4'**: when `y[1, j₁] = ... = y[t, jₜ]`
equals `w₁`, decrementing any collection of coordinates `u` where `x[u, iᵤ] ≠ w₁` leaves
`Z[i; j]` unchanged. -/
theorem suffixLcss_eq_of_mismatch (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (i : (u : Fin s) → Fin (X u).length) (j : (v : Fin t) → Fin (Y v).length)
    (w₁ : α) (hy : ∀ v : Fin t, (Y v)[j v] = w₁)
    (i' : Fin s → ℕ)
    (hi' : ∀ u : Fin s,
      i' u = (i u).val + 1 ∨ (i' u = (i u).val ∧ (X u)[i u] ≠ w₁)) :
    suffixLcss X Y ht (fun u ↦ (i u).val + 1) (fun v ↦ (j v).val + 1) =
      suffixLcss X Y ht i' (fun v ↦ (j v).val + 1) := by
  have hadm : ∀ H : List α,
      IsPrefixSubseqSuffix X Y (fun u ↦ (i u).val + 1) (fun v ↦ (j v).val + 1) H ↔
        IsPrefixSubseqSuffix X Y i' (fun v ↦ (j v).val + 1) H := by
    intro H
    constructor
    · intro hH
      refine ⟨fun u ↦ ?_, hH.is_suffix_take⟩
      rcases hi' u with hsame | ⟨hdec, hne⟩
      · rw [hsame]
        exact hH.sublist_take u
      · rw [hdec]
        cases H using List.reverseRecOn with
        | nil =>
          exact List.nil_sublist _
        | append_singleton H' c =>
          have hv0 := hH.is_suffix_take ⟨0, ht⟩
          rw [take_succ_eq_append, hy ⟨0, ht⟩] at hv0
          obtain ⟨rfl, _⟩ := append_singleton_suffix_append_singleton_iff.mp hv0
          have hu := hH.sublist_take u
          rw [take_succ_eq_append] at hu
          exact sublist_append_singleton_of_ne hu hne.symm
    · intro hH
      refine ⟨fun u ↦ ?_, hH.is_suffix_take⟩
      rcases hi' u with hsame | ⟨hdec, _⟩
      · rw [← hsame]
        exact hH.sublist_take u
      · rw [take_succ_eq_append]
        have hu := hH.sublist_take u
        rw [hdec] at hu
        exact hu.trans (List.sublist_append_left _ _)
  symm
  apply eq_suffixLcss_of_isOptimal
  have hspec := suffixLcss_spec X Y ht i' (fun v ↦ (j v).val + 1)
  exact ⟨(hadm _).mpr hspec.admissible, fun H hH ↦ hspec.maximal H ((hadm H).mp hH)⟩

/-- **Claim 3** (`main.tex`:175–246): Suppose `v₁ = y[1, j₁] = ... = y[t, jₜ]` and
`v₁ ≠ x[u, iᵤ]` for every `u`. Then
`|Z[i₁, ..., iₛ; j₁, ..., jₜ]| = |Z[i₁ - 1, ..., iₛ - 1; j₁, ..., jₜ]|`. -/
theorem claim3 (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (i : (u : Fin s) → Fin (X u).length) (j : (v : Fin t) → Fin (Y v).length)
    (v₁ : α)
    (hy : ∀ v : Fin t, (Y v)[j v] = v₁)
    (hx : ∀ u : Fin s, (X u)[i u] ≠ v₁) :
    (suffixLcss X Y ht (fun u ↦ (i u).val + 1) (fun v ↦ (j v).val + 1)).length =
      (suffixLcss X Y ht (fun u ↦ (i u).val) (fun v ↦ (j v).val + 1)).length := by
  rw [suffixLcss_eq_of_mismatch X Y ht i j v₁ hy (fun u ↦ (i u).val) fun u ↦
    Or.inr ⟨rfl, hx u⟩]

/-- **Claim 4** (`main.tex`:248–338, generalized to arbitrary prefix count `r : ℕ`):
Suppose `w₁ = y[1, j₁] = ... = y[t, jₜ]` and `w₁ ≠ x[u, iᵤ]` for the first `r` strings
(`u.val < r`). Then decrementing `i₁, ..., iᵣ` by `1` while keeping `i_{r+1}, ..., iₛ` unchanged
preserves `|Z[i; j]|`. -/
theorem claim4 (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (i : (u : Fin s) → Fin (X u).length) (j : (v : Fin t) → Fin (Y v).length)
    (w₁ : α) (r : ℕ)
    (hy : ∀ v : Fin t, (Y v)[j v] = w₁)
    (hx_ne : ∀ u : Fin s, u.val < r → (X u)[i u] ≠ w₁) :
    (suffixLcss X Y ht (fun u ↦ (i u).val + 1) (fun v ↦ (j v).val + 1)).length =
      (suffixLcss X Y ht
        (fun u ↦ if u.val < r then (i u).val else (i u).val + 1)
        (fun v ↦ (j v).val + 1)).length := by
  rw [suffixLcss_eq_of_mismatch X Y ht i j w₁ hy
    (fun u ↦ if u.val < r then (i u).val else (i u).val + 1)]
  intro u
  by_cases hu : u.val < r
  · exact Or.inr ⟨by simp [hu], hx_ne u hu⟩
  · exact Or.inl (by simp [hu])

/-- **Remark 1 / Claim 4'** (`main.tex`:341–348, generalized to any index family
`π : Fin r → Fin s`): Suppose `w₁ = y[1, j₁] = ... = y[t, jₜ]` and `w₁ ≠ x[π(k), i_{π(k)}]` for
every `k : Fin r`. Then decrementing `i_u` by `1` at every `u` in the image of `π` preserves
`|Z[i; j]|`. -/
theorem claim4_prime (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (i : (u : Fin s) → Fin (X u).length) (j : (v : Fin t) → Fin (Y v).length)
    (w₁ : α) {r : ℕ} (π : Fin r → Fin s)
    (hy : ∀ v : Fin t, (Y v)[j v] = w₁)
    (hx_ne : ∀ k : Fin r, (X (π k))[i (π k)] ≠ w₁) :
    (suffixLcss X Y ht (fun u ↦ (i u).val + 1) (fun v ↦ (j v).val + 1)).length =
      (suffixLcss X Y ht
        (fun u ↦ if u ∈ Finset.univ.image π then (i u).val else (i u).val + 1)
        (fun v ↦ (j v).val + 1)).length := by
  rw [suffixLcss_eq_of_mismatch X Y ht i j w₁ hy
    (fun u ↦ if u ∈ Finset.univ.image π then (i u).val else (i u).val + 1)]
  intro u
  by_cases hu : u ∈ Finset.univ.image π
  · rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
    exact Or.inr ⟨by simp [hu], hx_ne k⟩
  · exact Or.inl (by simp [hu])

/-- **Remark 2** (`main.tex`:349–353, binomial identity):
`C(s, 0) + C(s, 1) + ... + C(s, s) = 2 ^ s`. -/
theorem remark2_sum_choose (s : ℕ) :
    (∑ a ∈ Finset.range (s + 1), s.choose a) = 2 ^ s :=
  Nat.sum_range_choose s

/-- **Remark 2** (`main.tex`:349–353, subset-count form): the number of mismatch-subset formats
over `s` strings equals `∑ a ∈ range (s + 1), #{S ⊆ Fin s | #S = a} = 2 ^ s`. -/
theorem remark2_formats_card (s : ℕ) :
    (∑ a ∈ Finset.range (s + 1),
      (Finset.powersetCard a (Finset.univ : Finset (Fin s))).card) = 2 ^ s ∧
      Fintype.card (Finset (Fin s)) = 2 ^ s := by
  constructor
  · simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.sum_range_choose s
  · simp

/-- **Claim 5** (`main.tex`:355–379): Let `H` be a longest string which is a subsequence of
`X₁, ..., Xₛ` and a substring of `Y₁, ..., Yₜ`. Then `|H|` equals the maximum of
`|Z[i₁, ..., iₛ; j₁, ..., jₜ]|` over all `1 ≤ iᵤ ≤ mᵤ` and `1 ≤ jᵥ ≤ nᵥ`. -/
theorem claim5 (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    {H : List α} (hH : IsLongestCommonSubseqSubstr X Y H) :
    H.length = Finset.univ.sup fun p : PosIdx X Y ↦
      (suffixLcss X Y ht (fun u ↦ (p.1 u).val + 1) (fun v ↦ (p.2 v).val + 1)).length := by
  apply le_antisymm
  · by_cases hne : H = []
    · simp [hne]
    · have hexX : ∀ u : Fin s, ∃ k : Fin (X u).length,
          H.Sublist ((X u).take (k.val + 1)) ∧ (X u)[k] = H.getLast hne :=
        fun u ↦ exists_prefix_take_of_nonempty_sublist hne (hH.admissible.sublist u)
      have hexY : ∀ v : Fin t, ∃ k : Fin (Y v).length,
          H <:+ (Y v).take (k.val + 1) ∧ (Y v)[k] = H.getLast hne :=
        fun v ↦ exists_prefix_take_of_nonempty_infix hne (hH.admissible.is_infix v)
      let p : PosIdx X Y := (fun u ↦ Classical.choose (hexX u), fun v ↦ Classical.choose (hexY v))
      have hp : IsPrefixSubseqSuffix X Y
          (fun u ↦ (p.1 u).val + 1) (fun v ↦ (p.2 v).val + 1) H :=
        ⟨fun u ↦ (Classical.choose_spec (hexX u)).1, fun v ↦ (Classical.choose_spec (hexY v)).1⟩
      have hle : H.length ≤
          (suffixLcss X Y ht (fun u ↦ (p.1 u).val + 1) (fun v ↦ (p.2 v).val + 1)).length :=
        length_le_suffixLcss ht hp
      exact hle.trans (Finset.le_sup (f := fun q : PosIdx X Y ↦
        (suffixLcss X Y ht (fun u ↦ (q.1 u).val + 1) (fun v ↦ (q.2 v).val + 1)).length)
        (Finset.mem_univ p))
  · refine Finset.sup_le fun p _ ↦ ?_
    exact hH.maximal _ (suffixLcss_spec X Y ht
      (fun u ↦ (p.1 u).val + 1) (fun v ↦ (p.2 v).val + 1)).admissible.isCommonSubseqSubstr

/-- `IsGreatest` form of **Claim 5** (`main.tex`:355–379) when all input strings are nonempty
(`1 ≤ mᵤ` and `1 ≤ nᵥ`), confirming that the maximum over the positive index grid is attained. -/
theorem claim5_isGreatest (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (hX : ∀ u : Fin s, 0 < (X u).length) (hY : ∀ v : Fin t, 0 < (Y v).length)
    {H : List α} (hH : IsLongestCommonSubseqSubstr X Y H) :
    IsGreatest
      {k : ℕ | ∃ p : PosIdx X Y,
        (suffixLcss X Y ht
          (fun u ↦ (p.1 u).val + 1) (fun v ↦ (p.2 v).val + 1)).length = k}
      H.length := by
  have hnePos : (Finset.univ : Finset (PosIdx X Y)).Nonempty :=
    ⟨(fun u ↦ ⟨0, hX u⟩, fun v ↦ ⟨0, hY v⟩), Finset.mem_univ _⟩
  have hsup := claim5 X Y ht hH
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup Finset.univ hnePos
    (fun q : PosIdx X Y ↦
      (suffixLcss X Y ht (fun u ↦ (q.1 u).val + 1) (fun v ↦ (q.2 v).val + 1)).length)
  refine ⟨⟨p, hp.symm.trans hsup.symm⟩, fun k hk ↦ ?_⟩
  rcases hk with ⟨q, rfl⟩
  exact hH.maximal _ (suffixLcss_spec X Y ht
    (fun u ↦ (q.1 u).val + 1) (fun v ↦ (q.2 v).val + 1)).admissible.isCommonSubseqSubstr

/-- Corollary of **Claim 5**: `lcssLength X Y ht` equals the supremum of `|Z[i; j]|` over
`PosIdx X Y`. -/
theorem lcssLength_eq_sup_posIdx (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t) :
    lcssLength X Y ht = Finset.univ.sup fun p : PosIdx X Y ↦
      (suffixLcss X Y ht (fun u ↦ (p.1 u).val + 1) (fun v ↦ (p.2 v).val + 1)).length := by
  obtain ⟨H, hH⟩ := exists_isLongestCommonSubseqSubstr X Y ht
  rw [← hH.length_eq ht]
  exact claim5 X Y ht hH

end Section2Claims

end Papers.arxiv_2411_09472
