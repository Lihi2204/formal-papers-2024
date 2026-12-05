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

public import Papers.arxiv_2404_17502.ExtendedIPM
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6: Longest Common Substring and Circular Pattern Matching in Asymmetric Streaming

Formalization of Section 6 (`LCS and CPM in the Asymmetric Streaming Setting`, `main.tex`
lines 580–642) of Bathie, Charalampopoulos, and Starikovskaya (`arXiv:2404.17502`, CPM 2024).

## Main definitions

* `IsTMaximalCommonSubstring`: nonempty fragment `T[l .. r)` occurring in `S` that cannot be
  extended by one symbol to the left or right inside `T` while still occurring in `S`.
* `lcSufLen`: `LCSu(A, B)`, length of the longest suffix of `A` occurring as a substring of `B`.
* `twoPointerScan`: Claim 6.2 two-pointer traversal computing all `B`-maximal common substrings
  and `LCSu(A, B)` (with suffix-link propagation) in at most `2 * |B|` iterations.
* `longestSuffixStart`: starting index of the longest suffix of `T[0 .. j)` occurring in `S`.
* `binSearchSuffixExt`: binary search via Theorem 3.7 (`extendedIPMQuery`) updating the longest
  suffix of `T[0 .. j)` occurring in `S` upon arrival of `T[j]`.
* `asymmetricStreamingMaximal`, `asymmetricStreamingLCS`, `asymmetricStreamingCPM`: end-to-end
  asymmetric streaming algorithms for Theorem 6.1, Corollary 6.4, and Corollary 6.5.

## Main results

* `twoPointerScan_spec`: **Claim 6.2**, exactness and `≤ 2 |B|`
  iteration bound.
* `longestSuffixStart_mono`: **Observation 6.3** (`main.tex` lines 612–614).
* `asymmetricStreamingMaximal_spec`, `thm_lcs_aux_complexity`: **Theorem 6.1**.
* `cor_lcs_spec`, `cor_lcs_complexity`: **Corollary 6.4**.
* `cor_cpm_spec`, `cor_cpm_complexity`: **Corollary 6.5**.
-/

public section

namespace Papers.arxiv_2404_17502

universe u

section MaximalAndLCSuf

variable {α : Type u}

/-- A nonempty fragment `T[l .. r)` is a **`T`-maximal common substring** of `S` and `T`
(`main.tex` line 583) if it occurs in `S` and neither `T[l - 1 .. r)` (when `0 < l`) nor
`T[l .. r + 1)` (when `r < |T|`) occurs in `S`. -/
@[expose] def IsTMaximalCommonSubstring (S T : List α) (l r : ℕ) : Prop :=
  l < r ∧ r ≤ T.length ∧
  slice T l r <:+: S ∧
  (0 < l → ¬ (slice T (l - 1) r <:+: S)) ∧
  (r < T.length → ¬ (slice T l (r + 1) <:+: S))

/-- Length `LCSu(A, B)` of the longest suffix of `A` that occurs as a contiguous substring of `B`
(`main.tex` line 596). -/
@[expose] def lcSufLen [DecidableEq α] (A B : List α) : ℕ :=
  ((Finset.range (A.length + 1)).filter fun k => slice A (A.length - k) A.length <:+: B).max'
    (by
      refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩⟩
      simp)

theorem lcSufLen_le [DecidableEq α] (A B : List α) : lcSufLen A B ≤ A.length := by
  have hmem := Finset.max'_mem
    ((Finset.range (A.length + 1)).filter fun k => slice A (A.length - k) A.length <:+: B)
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp⟩⟩
  have hlt : lcSufLen A B < A.length + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
  omega

theorem lcSufLen_isInfix [DecidableEq α] (A B : List α) :
    slice A (A.length - lcSufLen A B) A.length <:+: B := by
  have hmem := Finset.max'_mem
    ((Finset.range (A.length + 1)).filter fun k => slice A (A.length - k) A.length <:+: B)
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp⟩⟩
  exact (Finset.mem_filter.mp hmem).2

theorem le_lcSufLen_of_isInfix [DecidableEq α] {A B : List α} {k : ℕ}
    (hk : k ≤ A.length) (hinf : slice A (A.length - k) A.length <:+: B) :
    k ≤ lcSufLen A B :=
  Finset.le_max'
    ((Finset.range (A.length + 1)).filter fun m => slice A (A.length - m) A.length <:+: B)
    k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hinf⟩)

/-- Length of the longest suffix of `A` that is also a suffix of `w` (corresponds to precomputing
the deepest suffix-of-`A` ancestor along the suffix-link tree of `A`'s suffix tree in `O(|A|)`
preprocessing time). -/
@[expose] def maxCommonSuffixOfA [DecidableEq α] (A w : List α) : ℕ :=
  ((Finset.range (min A.length w.length + 1)).filter fun k =>
    slice A (A.length - k) A.length = slice w (w.length - k) w.length).max'
    (by
      refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩⟩
      simp)

theorem maxCommonSuffixOfA_spec [DecidableEq α] (A w : List α) :
    maxCommonSuffixOfA A w ≤ A.length ∧
    maxCommonSuffixOfA A w ≤ w.length ∧
    slice A (A.length - maxCommonSuffixOfA A w) A.length =
      slice w (w.length - maxCommonSuffixOfA A w) w.length := by
  have hmem := Finset.max'_mem
    ((Finset.range (min A.length w.length + 1)).filter fun k =>
      slice A (A.length - k) A.length = slice w (w.length - k) w.length)
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp⟩⟩
  have h1 : maxCommonSuffixOfA A w < min A.length w.length + 1 :=
    Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
  exact ⟨by omega, by omega, (Finset.mem_filter.mp hmem).2⟩

theorem le_maxCommonSuffixOfA [DecidableEq α] {A w : List α} {k : ℕ}
    (hkA : k ≤ A.length) (hkw : k ≤ w.length)
    (heq : slice A (A.length - k) A.length = slice w (w.length - k) w.length) :
    k ≤ maxCommonSuffixOfA A w :=
  Finset.le_max'
    ((Finset.range (min A.length w.length + 1)).filter fun m =>
      slice A (A.length - m) A.length = slice w (w.length - m) w.length)
    k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩)

private lemma isInfix_slice_mono_left {B A : List α} {i₁ i₂ j : ℕ}
    (hle : i₁ ≤ i₂) (_ : j ≤ B.length) (hinf : slice B i₁ j <:+: A) :
    slice B i₂ j <:+: A := by
  by_cases h2j : i₂ ≤ j
  · have hsub : slice B i₂ j = slice (slice B i₁ j) (i₂ - i₁) (j - i₁) := by
      rw [slice_slice B (by omega)]; congr 1 <;> omega
    rw [hsub]
    exact (slice_isInfix _ _ _).trans hinf
  · rw [slice_eq_nil_of_le B (by omega)]
    exact List.nil_infix

private lemma isInfix_slice_mono_right {B A : List α} {i j₁ j₂ : ℕ}
    (hle : j₁ ≤ j₂) (_ : j₂ ≤ B.length) (hinf : slice B i j₂ <:+: A) :
    slice B i j₁ <:+: A := by
  by_cases hij : i ≤ j₁
  · have hsub : slice B i j₁ = slice (slice B i j₂) 0 (j₁ - i) := by
      rw [slice_slice B (by omega)]; congr 1; omega
    rw [hsub]
    exact (slice_isInfix _ _ _).trans hinf
  · rw [slice_eq_nil_of_le B (by omega)]
    exact List.nil_infix

end MaximalAndLCSuf

section Claim62

variable {α : Type u}

/-- Output record of Claim 6.2's two-pointer traversal over `B` against the suffix tree of `A`
(`main.tex` lines 593–603). -/
@[ext]
structure TwoPointerResult where
  /-- List of all `B`-maximal common substrings `(l, r)` of `A` and `B`. -/
  maximals : List (ℕ × ℕ)
  /-- Computed length `LCSu(A, B)` of the longest suffix of `A` occurring in `B`. -/
  bestSufLen : ℕ
  /-- Starting position in `B` of an occurrence of the length-`bestSufLen` suffix of `A`. -/
  bestSufPos : ℕ
  /-- Exact number of two-pointer iterations executed (`≤ 2 * |B|`). -/
  steps : ℕ
  deriving DecidableEq, Repr

/-- Recursive two-pointer loop for **Claim 6.2**:
maintains `0 ≤ i ≤ j ≤ B.length` with `slice B i j <:+: A`, advancing `j` when
`slice B i (j + 1) <:+: A` (edge traversal) and otherwise emitting `(i, j)` if `lastExt` and
advancing `i` (weighted ancestor jump) or advancing both `i` and `j` at the root (`i = j`). -/
@[expose] def twoPointerLoop [DecidableEq α] (A B : List α)
    (i j : ℕ) (lastExt : Bool) (acc : List (ℕ × ℕ)) (bestLen bestPos steps : ℕ) :
    TwoPointerResult :=
  if i ≤ j ∧ j ≤ B.length then
    if j < B.length ∧ slice B i (j + 1) <:+: A then
      let j' := j + 1
      let cand := maxCommonSuffixOfA A (slice B i j')
      let (bLen, bPos) := if bestLen < cand then (cand, j' - cand) else (bestLen, bestPos)
      twoPointerLoop A B i j' true acc bLen bPos (steps + 1)
    else if i < j then
      let acc' := if lastExt then (i, j) :: acc else acc
      twoPointerLoop A B (i + 1) j false acc' bestLen bestPos (steps + 1)
    else if j < B.length then
      twoPointerLoop A B (i + 1) (j + 1) false acc bestLen bestPos (steps + 1)
    else
      ⟨acc, bestLen, bestPos, steps⟩
  else
    ⟨acc, bestLen, bestPos, steps⟩
termination_by 2 * B.length - (i + j)
decreasing_by
  all_goals omega

/-- **Claim 6.2 two-pointer algorithm (`main.tex` lines 598–603)**:
starts at `(i, j) = (0, 0)` (root of the suffix tree of `A`) and runs `twoPointerLoop`. -/
@[expose] def twoPointerScan [DecidableEq α] (A B : List α) : TwoPointerResult :=
  twoPointerLoop A B 0 0 false [] 0 0 0

private theorem twoPointerLoop_inv [DecidableEq α] (A B : List α) :
    ∀ i j (lastExt : Bool) (acc : List (ℕ × ℕ)) (bestLen bestPos steps : ℕ),
      i ≤ j → j ≤ B.length →
      slice B i j <:+: A →
      (∀ l < i, ∀ r, j < r → r ≤ B.length → ¬ (slice B l r <:+: A)) →
      (lastExt = true → i < j ∧ (0 < i → ¬ (slice B (i - 1) j <:+: A))) →
      (lastExt = false → i < j → 0 < i ∧ slice B (i - 1) j <:+: A) →
      (∀ p ∈ acc, IsTMaximalCommonSubstring A B p.1 p.2) →
      (∀ l r, IsTMaximalCommonSubstring A B l r →
        (r < j ∨ (r = j ∧ l < i)) → (l, r) ∈ acc) →
      bestLen ≤ A.length ∧
      OccursAt (slice A (A.length - bestLen) A.length) B bestPos ∧
      (∀ l r, l < r → r ≤ j → slice A (A.length - (r - l)) A.length = slice B l r →
        r - l ≤ A.length → r - l ≤ bestLen) →
      let res := twoPointerLoop A B i j lastExt acc bestLen bestPos steps
      (∀ p, p ∈ res.maximals ↔ IsTMaximalCommonSubstring A B p.1 p.2) ∧
      res.bestSufLen = lcSufLen A B ∧
      OccursAt (slice A (A.length - res.bestSufLen) A.length) B res.bestSufPos ∧
      res.steps ≤ steps + (2 * B.length - (i + j)) := by
  intro i j
  induction hfuel : 2 * B.length - (i + j) using Nat.strong_induction_on generalizing i j with
  | ind fuel ih =>
    intro lastExt acc bestLen bestPos steps hij hjB hinf hleft_fail hlast_t hlast_f
      hacc_ok hacc_cov ⟨hb_le, hb_occ, hb_cov⟩
    unfold twoPointerLoop
    rw [ite_eq_left (And.intro hij hjB)]
    by_cases hext : j < B.length ∧ slice B i (j + 1) <:+: A
    · -- Branch 1: extend right (j → j + 1)
      rw [ite_eq_left hext]
      set j' := j + 1
      set cand := maxCommonSuffixOfA A (slice B i j')
      obtain ⟨hcA, hcw, hceq⟩ := maxCommonSuffixOfA_spec A (slice B i j')
      rw [slice_length B (by omega)] at hcw hceq
      have hcand_occ : OccursAt (slice A (A.length - cand) A.length) B (j' - cand) := by
        refine ⟨by rw [slice_length A le_rfl]; omega, ?_⟩
        rw [slice_length A le_rfl, Nat.sub_sub_self hcA, Nat.sub_add_cancel (by omega), hceq,
          slice_slice B (by omega)]
        congr 1 <;> omega
      have hb_next :
          let p := if bestLen < cand then (cand, j' - cand) else (bestLen, bestPos)
          p.1 ≤ A.length ∧
          OccursAt (slice A (A.length - p.1) A.length) B p.2 ∧
          (∀ l r, l < r → r ≤ j' → slice A (A.length - (r - l)) A.length = slice B l r →
            r - l ≤ A.length → r - l ≤ p.1) := by
        dsimp only
        have hcov_next : ∀ l r, l < r → r ≤ j' →
            slice A (A.length - (r - l)) A.length = slice B l r → r - l ≤ A.length →
            r - l ≤ max bestLen cand := by
          intro l r hlr hrj' hEq hrlen
          rcases Nat.lt_or_eq_of_le hrj' with hlt | rfl
          · exact (hb_cov l r hlr (by omega) hEq hrlen).trans (le_max_left _ _)
          · have hil : i ≤ l := by
              by_contra hlt
              have hsub_lr : slice B l j' <:+: A := by rw [← hEq]; exact slice_isInfix A _ _
              exact hleft_fail l (by omega) j' (by omega) (by omega) hsub_lr
            have hEq_sub : slice A (A.length - (j' - l)) A.length =
                slice (slice B i j') ((slice B i j').length - (j' - l)) (slice B i j').length := by
              rw [hEq, slice_length B (by omega), slice_slice B (by omega)]
              congr 1 <;> omega
            have hle_c : j' - l ≤ cand :=
              le_maxCommonSuffixOfA hrlen (by rw [slice_length B (by omega)]; omega) hEq_sub
            exact hle_c.trans (le_max_right _ _)
        split_ifs with hlt
        · refine ⟨hcA, hcand_occ, fun l r hlr hrj' hEq hrlen => ?_⟩
          have := hcov_next l r hlr hrj' hEq hrlen; omega
        · refine ⟨hb_le, hb_occ, fun l r hlr hrj' hEq hrlen => ?_⟩
          have := hcov_next l r hlr hrj' hEq hrlen; omega
      have hleft_next : ∀ l < i, ∀ r, j' < r → r ≤ B.length → ¬ (slice B l r <:+: A) :=
        fun l hl r hr hrB => hleft_fail l hl r (by omega) hrB
      have hlast_t_next : true = true → i < j' ∧ (0 < i → ¬ (slice B (i - 1) j' <:+: A)) :=
        fun _ => ⟨by omega, fun hi => hleft_fail (i - 1) (by omega) j' (by omega) (by omega)⟩
      have hacc_cov_next : ∀ l r, IsTMaximalCommonSubstring A B l r →
          (r < j' ∨ (r = j' ∧ l < i)) → (l, r) ∈ acc := by
        intro l r hmax hcond
        rcases hcond with hlt | ⟨hreq, hli⟩
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | hreq
          · exact hacc_cov l r hmax (Or.inl hlt')
          · rw [hreq] at hmax ⊢
            by_cases hli : l < i
            · exact hacc_cov l j hmax (Or.inr ⟨rfl, hli⟩)
            · exfalso
              have hsub : slice B l (j + 1) <:+: A :=
                isInfix_slice_mono_left (by omega) (by omega) hext.2
              exact hmax.2.2.2.2 hext.1 hsub
        · rw [hreq] at hmax
          exact absurd hmax.2.2.1 (hleft_fail l hli j' (by omega) (by omega))
      have hrec := ih (2 * B.length - (i + j')) (by omega) i j' rfl true acc
        (if bestLen < cand then (cand, j' - cand) else (bestLen, bestPos)).1
        (if bestLen < cand then (cand, j' - cand) else (bestLen, bestPos)).2
        (steps + 1) (by omega) (by omega) hext.2 hleft_next hlast_t_next
        (fun h => absurd h (by decide)) hacc_ok hacc_cov_next hb_next
      dsimp only [cand] at hrec ⊢
      exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, by have := hrec.2.2.2; omega⟩
    · rw [ite_eq_right hext]
      have hno_ext : j < B.length → ¬ (slice B i (j + 1) <:+: A) := fun hj h => hext ⟨hj, h⟩
      by_cases hij_lt : i < j
      · -- Branch 2: shrink left (i → i + 1) via WAQ, emitting (i, j) iff lastExt = true
        rw [ite_eq_left hij_lt]
        have hinf_next : slice B (i + 1) j <:+: A := isInfix_slice_mono_left (by omega) hjB hinf
        have hleft_next : ∀ l < i + 1, ∀ r, j < r → r ≤ B.length → ¬ (slice B l r <:+: A) := by
          intro l hl r hr hrB hsub
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hl) with hlt | rfl
          · exact hleft_fail l hlt r hr hrB hsub
          · exact hno_ext (by omega) (isInfix_slice_mono_right (by omega) hrB hsub)
        have hlast_f_next : false = false → i + 1 < j →
            0 < i + 1 ∧ slice B (i + 1 - 1) j <:+: A := fun _ _ => ⟨by omega, by simpa using hinf⟩
        set acc' := if lastExt then (i, j) :: acc else acc
        have hacc_ok_next : ∀ p ∈ acc', IsTMaximalCommonSubstring A B p.1 p.2 := by
          intro p hp
          dsimp only [acc'] at hp
          cases hle_b : lastExt
          · rw [hle_b] at hp; exact hacc_ok p hp
          · rw [hle_b] at hp
            rcases List.mem_cons.mp hp with rfl | hmem
            · obtain ⟨_, hlt_left⟩ := hlast_t hle_b
              exact ⟨hij_lt, hjB, hinf, hlt_left, hno_ext⟩
            · exact hacc_ok p hmem
        have hacc_cov_next : ∀ l r, IsTMaximalCommonSubstring A B l r →
            (r < j ∨ (r = j ∧ l < i + 1)) → (l, r) ∈ acc' := by
          intro l r hmax hcond
          have hsub_acc : ∀ x ∈ acc, x ∈ acc' := by
            intro x hx; dsimp only [acc']; cases lastExt <;> simp [hx]
          rcases hcond with hlt | ⟨hreq, hli⟩
          · exact hsub_acc _ (hacc_cov l r hmax (Or.inl hlt))
          · rw [hreq] at hmax ⊢
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hli) with hlt | hleq
            · exact hsub_acc _ (hacc_cov l j hmax (Or.inr ⟨rfl, hlt⟩))
            · rw [hleq] at hmax ⊢
              cases hle_b : lastExt
              · exfalso
                obtain ⟨hi_pos, hprev⟩ := hlast_f hle_b hij_lt
                exact hmax.2.2.2.1 hi_pos hprev
              · dsimp only [acc']; rw [hle_b]; exact List.mem_cons_self
        have hrec := ih (2 * B.length - (i + 1 + j)) (by omega) (i + 1) j rfl false acc'
          bestLen bestPos (steps + 1) (by omega) hjB hinf_next hleft_next
          (fun h => absurd h (by decide)) hlast_f_next hacc_ok_next hacc_cov_next
          ⟨hb_le, hb_occ, hb_cov⟩
        dsimp only
        exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, by have := hrec.2.2.2; omega⟩
      · rw [ite_eq_right hij_lt]
        have hij_eq : i = j := by omega
        by_cases hj_lt : j < B.length
        · -- Branch 3: at root (i = j < |B|), skip B[j] -> (i + 1, j + 1)
          rw [ite_eq_left hj_lt]
          have hinf_next : slice B (i + 1) (j + 1) <:+: A := by
            rw [hij_eq, slice_self]; exact List.nil_infix
          have hleft_next : ∀ l < i + 1, ∀ r, j + 1 < r → r ≤ B.length →
              ¬ (slice B l r <:+: A) := by
            intro l hl r hr hrB hsub
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hl) with hlt | hleq
            · exact hleft_fail l hlt r (by omega) hrB hsub
            · rw [hleq] at hsub
              exact hno_ext hj_lt (isInfix_slice_mono_right (by omega) hrB hsub)
          have hacc_cov_next : ∀ l r, IsTMaximalCommonSubstring A B l r →
              (r < j + 1 ∨ (r = j + 1 ∧ l < i + 1)) → (l, r) ∈ acc := by
            intro l r hmax hcond
            rcases hcond with hlt | ⟨hreq, hli⟩
            · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | hreq
              · exact hacc_cov l r hmax (Or.inl hlt')
              · rw [hreq] at hmax ⊢
                exact hacc_cov l j hmax (Or.inr ⟨rfl, by have := hmax.1; omega⟩)
            · rw [hreq] at hmax
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hli) with hlt' | hleq
              · exact absurd hmax.2.2.1 (hleft_fail l hlt' (j + 1) (by omega) (by omega))
              · rw [hleq] at hmax
                exact absurd hmax.2.2.1 (hno_ext hj_lt)
          have hb_cov_next : ∀ l r, l < r → r ≤ j + 1 →
              slice A (A.length - (r - l)) A.length = slice B l r →
              r - l ≤ A.length → r - l ≤ bestLen := by
            intro l r hlr hrj1 hEq hrlen
            rcases Nat.lt_or_eq_of_le hrj1 with hlt | hreq
            · exact hb_cov l r hlr (by omega) hEq hrlen
            · rw [hreq] at hEq
              exfalso
              have hsub : slice B l (j + 1) <:+: A := by rw [← hEq]; exact slice_isInfix A _ _
              rcases Nat.lt_or_eq_of_le (show l ≤ i by omega) with hlt | hleq
              · exact hleft_fail l hlt (j + 1) (by omega) (by omega) hsub
              · rw [hleq] at hsub
                exact hno_ext hj_lt hsub
          have hrec := ih (2 * B.length - (i + 1 + (j + 1))) (by omega) (i + 1) (j + 1) rfl false
            acc bestLen bestPos (steps + 1) (by omega) (by omega) hinf_next hleft_next
            (fun h => absurd h (by decide)) (fun _ h => absurd h (by omega)) hacc_ok hacc_cov_next
            ⟨hb_le, hb_occ, hb_cov_next⟩
          dsimp only
          exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, by have := hrec.2.2.2; omega⟩
        · -- Branch 4: i = j = |B| -> terminate!
          rw [ite_eq_right hj_lt]
          have hjeq : j = B.length := by omega
          have hieq : i = B.length := by omega
          have hmax_iff : ∀ p, p ∈ acc ↔ IsTMaximalCommonSubstring A B p.1 p.2 := by
            intro p
            constructor
            · exact hacc_ok p
            · intro hmax
              rcases Nat.lt_or_eq_of_le hmax.2.1 with hlt | heq
              · exact hacc_cov p.1 p.2 hmax (Or.inl (by omega))
              · exact hacc_cov p.1 p.2 hmax (Or.inr ⟨by omega, by have := hmax.1; omega⟩)
          have hbest_eq : bestLen = lcSufLen A B := by
            apply le_antisymm
            · exact le_lcSufLen_of_isInfix hb_le (isInfix_iff_exists_occursAt.mpr ⟨bestPos, hb_occ⟩)
            · set k := lcSufLen A B
              rcases Nat.eq_zero_or_pos k with hk0 | hkpos
              · omega
              · have hk_le : k ≤ A.length := lcSufLen_le A B
                obtain ⟨l, hl⟩ := isInfix_iff_exists_occursAt.mp (lcSufLen_isInfix A B)
                have hsl_len : (slice A (A.length - k) A.length).length = k := by
                  rw [slice_length A le_rfl]; omega
                have hfit : l + k ≤ B.length := by have := hl.1; rwa [hsl_len] at this
                have heq_sl : slice A (A.length - (l + k - l)) A.length = slice B l (l + k) := by
                  rw [Nat.add_sub_cancel_left]
                  have h2 := hl.2
                  rw [hsl_len] at h2
                  exact h2.symm
                have hle' := hb_cov l (l + k) (by omega) (by omega) heq_sl (by omega)
                omega
          dsimp only
          exact ⟨hmax_iff, hbest_eq, by simpa only [← hbest_eq] using hb_occ, by omega⟩

/-- **Claim 6.2 (`\label{claim:lcs-lcsuff}`, unconditional soundness, completeness, and
`O(|B|)` step bound)**:
`twoPointerScan A B` computes all `B`-maximal common substrings of `A` and `B`, computes
`LCSu(A, B)` together with a witness position in `B`, and executes at most `2 * B.length`
iterations. -/
theorem twoPointerScan_spec [DecidableEq α] (A B : List α) :
    let res := twoPointerScan A B
    (∀ p, p ∈ res.maximals ↔ IsTMaximalCommonSubstring A B p.1 p.2) ∧
    res.bestSufLen = lcSufLen A B ∧
    OccursAt (slice A (A.length - res.bestSufLen) A.length) B res.bestSufPos ∧
    res.steps ≤ 2 * B.length := by
  have hinv := twoPointerLoop_inv A B 0 0 false [] 0 0 0 le_rfl (Nat.zero_le _)
    (by simp) (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun h => absurd h (by decide)) (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun _ h => absurd h List.not_mem_nil)
    (fun _ _ _ h => by rcases h with h | ⟨_, h⟩ <;> exact absurd h (Nat.not_lt_zero _))
    ⟨Nat.zero_le _, (occursAt_iff _ _ _).mpr (by simp [slice_self]), fun _ _ hlr hr0 => by omega⟩
  simpa only [twoPointerScan, Nat.add_zero, Nat.sub_zero, Nat.zero_add] using hinv

end Claim62

section Observation63

variable {α : Type u}

/-- Starting index `i ≤ j` of the longest suffix `T[i .. j)` of `T[0 .. j)` that occurs as a
substring of `S` (`main.tex` line 613). -/
@[expose] def longestSuffixStart [DecidableEq α] (S T : List α) (j : ℕ) : ℕ :=
  ((Finset.range (j + 1)).filter fun i => slice T i j <:+: S).min'
    (by
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self j), ?_⟩⟩
      simp)

theorem longestSuffixStart_le [DecidableEq α] (S T : List α) (j : ℕ) :
    longestSuffixStart S T j ≤ j := by
  have hmem := Finset.min'_mem
    ((Finset.range (j + 1)).filter fun i => slice T i j <:+: S)
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self j), by simp⟩⟩
  have hlt : longestSuffixStart S T j < j + 1 :=
    Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
  omega

theorem longestSuffixStart_isInfix [DecidableEq α] (S T : List α) (j : ℕ) :
    slice T (longestSuffixStart S T j) j <:+: S := by
  have hmem := Finset.min'_mem
    ((Finset.range (j + 1)).filter fun i => slice T i j <:+: S)
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self j), by simp⟩⟩
  exact (Finset.mem_filter.mp hmem).2

theorem longestSuffixStart_le_of_isInfix [DecidableEq α] {S T : List α} {i j : ℕ}
    (hij : i ≤ j) (hinf : slice T i j <:+: S) :
    longestSuffixStart S T j ≤ i :=
  Finset.min'_le
    ((Finset.range (j + 1)).filter fun k => slice T k j <:+: S)
    i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hinf⟩)

/-- **Observation 6.3 (`main.tex` lines 612–614)**:
if `T[i .. j)` is the longest suffix of `T[0 .. j)` occurring in `S` and `T[i' .. j + 1)` is the
longest suffix of `T[0 .. j + 1)` occurring in `S`, then `i ≤ i'`. -/
theorem longestSuffixStart_mono [DecidableEq α] {S T : List α} {j : ℕ} (hj : j < T.length) :
    longestSuffixStart S T j ≤ longestSuffixStart S T (j + 1) := by
  set i' := longestSuffixStart S T (j + 1)
  by_cases hle : i' ≤ j
  · have hinf : slice T i' j <:+: S :=
      isInfix_slice_mono_right (Nat.le_succ j) (by omega) (longestSuffixStart_isInfix S T (j + 1))
    exact longestSuffixStart_le_of_isInfix hle hinf
  · have := longestSuffixStart_le S T j
    omega

/-- Exact characterization of `T`-maximal common substrings via `longestSuffixStart`:
for `0 < r ≤ T.length` and `l < r`, `IsTMaximalCommonSubstring S T l r` holds iff
`l = longestSuffixStart S T r` and either `r = T.length` or
`l < longestSuffixStart S T (r + 1)`. -/
theorem isTMaximal_iff_longestSuffixStart [DecidableEq α] {S T : List α} {l r : ℕ}
    (hlr : l < r) (hr : r ≤ T.length) :
    IsTMaximalCommonSubstring S T l r ↔
      l = longestSuffixStart S T r ∧ (r = T.length ∨ l < longestSuffixStart S T (r + 1)) := by
  constructor
  · rintro ⟨_, _, hinf, hleft, hright⟩
    have hle : longestSuffixStart S T r ≤ l := longestSuffixStart_le_of_isInfix (by omega) hinf
    have heq : l = longestSuffixStart S T r := by
      by_contra hne
      have hsub : slice T (l - 1) r <:+: S :=
        isInfix_slice_mono_left (by omega) hr (longestSuffixStart_isInfix S T r)
      exact hleft (by omega) hsub
    refine ⟨heq, ?_⟩
    rcases eq_or_lt_of_le hr with rfl | hlt
    · exact Or.inl rfl
    · right
      have hmono := longestSuffixStart_mono (S := S) hlt
      by_contra hnot
      have hle' : longestSuffixStart S T (r + 1) ≤ l := by omega
      have hsub : slice T l (r + 1) <:+: S :=
        isInfix_slice_mono_left hle' (by omega) (longestSuffixStart_isInfix S T (r + 1))
      exact hright hlt hsub
  · rintro ⟨rfl, hend⟩
    refine ⟨hlr, hr, longestSuffixStart_isInfix S T r, fun hl hsub => ?_, fun hrlt hsub => ?_⟩
    · have := longestSuffixStart_le_of_isInfix (i := longestSuffixStart S T r - 1) (by omega) hsub
      omega
    · rcases hend with rfl | hlt
      · omega
      · have := longestSuffixStart_le_of_isInfix (j := r + 1) (by omega) hsub
        omega

end Observation63

section Theorem61

variable {α : Type u}

/-- Monotone binary search for the smallest `i' ∈ [lo, hi]` such that `probe i' = some x'`,
assuming `probe hi = some xHi` and monotonicity (`probe i' = some _ → probe i'' = some _` for
`i' ≤ i''`). Returns `(iMin, xMin, calls)` with `calls ≤ Nat.log 2 (hi - lo) + 1`. -/
@[expose] def binSearchMonoMin (probe : ℕ → Option ℕ) (lo hi xHi : ℕ) : ℕ × ℕ × ℕ :=
  if lo < hi then
    let mid := (lo + hi) / 2
    match probe mid with
    | some xMid =>
      let r := binSearchMonoMin probe lo mid xMid
      (r.1, r.2.1, r.2.2 + 1)
    | none =>
      let r := binSearchMonoMin probe (mid + 1) hi xHi
      (r.1, r.2.1, r.2.2 + 1)
  else
    (hi, xHi, 0)
termination_by hi - lo
decreasing_by
  all_goals omega

private lemma log2_step_mono {d d' : ℕ} (hd : 1 ≤ d) (hd' : d' ≤ d / 2) :
    (if d' = 0 then 0 else Nat.log 2 d' + 1) + 1 ≤ Nat.log 2 d + 1 := by
  split_ifs with h0
  · omega
  · have h2 : 2 ≤ d := by omega
    have hlog_mono : Nat.log 2 d' ≤ Nat.log 2 (d / 2) := Nat.log_mono_right hd'
    have hlog_div : Nat.log 2 (d / 2) + 1 = Nat.log 2 d := by
      have := Nat.log_of_one_lt_of_le (b := 2) (n := d) (by omega) h2
      omega
    omega

theorem binSearchMonoMin_spec {P : ℕ → ℕ → Prop} {probe : ℕ → Option ℕ} {lo₀ hi₀ : ℕ}
    (hprobe : ∀ i, lo₀ ≤ i → i ≤ hi₀ →
      (∀ x, probe i = some x → P i x) ∧ (probe i = none → ∀ x, ¬ P i x))
    (hmono : ∀ i₁ i₂, lo₀ ≤ i₁ → i₁ ≤ i₂ → i₂ ≤ hi₀ → (∃ x, P i₁ x) → ∃ x, P i₂ x) :
    ∀ lo hi xHi, lo₀ ≤ lo → lo ≤ hi → hi ≤ hi₀ → P hi xHi →
      let r := binSearchMonoMin probe lo hi xHi
      lo ≤ r.1 ∧ r.1 ≤ hi ∧ P r.1 r.2.1 ∧
      (∀ k, lo ≤ k → k < r.1 → ∀ x, ¬ P k x) ∧
      r.2.2 ≤ if lo < hi then Nat.log 2 (hi - lo) + 1 else 0 := by
  intro lo hi
  induction hspan : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    intro xHi hlo₀ hlohi hhi₀ hPhi
    unfold binSearchMonoMin
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte, ← hspan]
      set mid := (lo + hi) / 2
      have hsp := hprobe mid (by omega) (by omega)
      cases hq : probe mid with
      | some xMid =>
        dsimp only
        have hxMid : P mid xMid := hsp.1 xMid hq
        obtain ⟨hr1, hr2, hrP, hrnone, hrc⟩ :=
          ih (mid - lo) (by omega) lo mid rfl xMid hlo₀ (by omega) (by omega) hxMid
        refine ⟨hr1, by omega, hrP, hrnone, ?_⟩
        have hbound := log2_step_mono (d := hi - lo) (d' := mid - lo) (by omega) (by omega)
        by_cases hlm : lo < mid
        · rw [ite_eq_left hlm] at hrc
          rw [ite_eq_right (by omega : mid - lo ≠ 0)] at hbound
          omega
        · rw [ite_eq_right hlm] at hrc
          rw [ite_eq_left (by omega : mid - lo = 0)] at hbound
          omega
      | none =>
        dsimp only
        have hnone := hsp.2 hq
        obtain ⟨hr1, hr2, hrP, hrnone, hrc⟩ :=
          ih (hi - (mid + 1)) (by omega) (mid + 1) hi rfl xHi (by omega) (by omega) hhi₀ hPhi
        refine ⟨by omega, hr2, hrP, fun k hk1 hk2 x hkx => ?_, ?_⟩
        · by_cases hkm : k ≤ mid
          · obtain ⟨x', hx'⟩ := hmono k mid (by omega) hkm (by omega) ⟨x, hkx⟩
            exact hnone x' hx'
          · exact hrnone k (by omega) hk2 x hkx
        · have hbound := log2_step_mono (d := hi - lo) (d' := hi - (mid + 1)) (by omega) (by omega)
          by_cases hmh : mid + 1 < hi
          · rw [ite_eq_left hmh] at hrc
            rw [ite_eq_right (by omega : hi - (mid + 1) ≠ 0)] at hbound
            omega
          · rw [ite_eq_right hmh] at hrc
            rw [ite_eq_left (by omega : hi - (mid + 1) = 0)] at hbound
            omega
    · simp only [hlt, ↓reduceIte]
      exact ⟨hlohi, le_rfl, hPhi, fun k hk1 hk2 => by omega, le_rfl⟩

/-- **Theorem 6.1 per-letter binary-search update (`main.tex` lines 616–620)**:
given `(i, x)` where `T[i .. j)` occurs in `S` at `x` (length `j - i ≥ τ`), and arriving symbol
`c = T[j]`, uses `extendedIPMQuery` with `τ' = (τ - 1) / 5` (`5 * τ' < τ`) to find the smallest
`i' ∈ [i, j + 1 - τ]` such that `T[i' .. j) ++ [c]` occurs in `S` together with a witness `x'`,
or returns `none` if no such `i'` exists (meaning `longestSuffixStart S T (j + 1) > j + 1 - τ`).
Makes at most `Nat.log 2 (j + 1 - τ - i) + 2 ≤ Nat.log 2 S.length + 2` Extended-IPM queries. -/
noncomputable def binSearchSuffixExt [LinearOrder α] (S : List α) (τ : ℕ) (P_set : Finset ℕ)
    (i j x : ℕ) (c : α) : Option (ℕ × ℕ) × ℕ :=
  let τ' := (τ - 1) / 5
  let hi := j + 1 - τ
  if i ≤ hi then
    let probe : ℕ → Option ℕ := fun i' =>
      extendedIPMQuery S τ' P_set (x + (i' - i)) (x + (j - i)) 0 S.length (some c)
    match probe hi with
    | none => (none, 1)
    | some xHi =>
      let r := binSearchMonoMin probe i hi xHi
      (some (r.1, r.2.1), r.2.2 + 1)
  else
    (none, 0)

theorem binSearchSuffixExt_spec [LinearOrder α] {S T : List α} {τ : ℕ} {P_set : Finset ℕ}
    (hτ : 21 ≤ τ)
    (hP : IsTauPartitioningSet S ((τ - 1) / 5) P_set)
    (havoid : HasPeriodicAvoidance S ((τ - 1) / 5) P_set)
    {i j x : ℕ} (hj : j < T.length) (hmin_i : i = longestSuffixStart S T j)
    (hocc : OccursAt (slice T i j) S x) (hlong : τ ≤ j - i) :
    let res := binSearchSuffixExt S τ P_set i j x (T[j]'hj)
    (∀ i' x', res.1 = some (i', x') →
      i' = longestSuffixStart S T (j + 1) ∧ τ ≤ j + 1 - i' ∧
      OccursAt (slice T i' (j + 1)) S x') ∧
    (res.1 = none → j + 1 - longestSuffixStart S T (j + 1) < τ) ∧
    res.2 ≤ Nat.log 2 S.length + 2 := by
  set τ' := (τ - 1) / 5
  set c := T[j]'hj
  set hi := j + 1 - τ
  have hi_le_j : i ≤ j := by rw [hmin_i]; exact longestSuffixStart_le S T j
  have hfit_i : i ≤ hi := by omega
  have hx_fit : x + (j - i) ≤ S.length := by
    have := hocc.1; rwa [slice_length T (by omega)] at this
  have hpat_eq : ∀ i', i ≤ i' → i' ≤ hi →
      extendedPattern S (x + (i' - i)) (x + (j - i)) (some c) = slice T i' (j + 1) := by
    intro i' hi'1 hi'2
    rw [extendedPattern_some]
    have hsl : slice S (x + (i' - i)) (x + (j - i)) = slice T i' j := by
      have h1 : slice S (x + (i' - i)) (x + (j - i)) =
          slice (slice S x (x + (j - i))) (i' - i) (j - i) := by
        rw [slice_slice S (by omega)]
      have h2 : slice T i' j = slice (slice T i j) (i' - i) (j - i) := by
        rw [slice_slice T (by omega)]; congr 1 <;> omega
      rw [h1, h2]
      have hocc2 := hocc.2
      rw [slice_length T (by omega)] at hocc2
      rw [hocc2]
    rw [hsl]
    have hlast : slice T j (j + 1) = [c] := by
      apply List.ext_getElem?
      intro k
      rw [slice_getElem?]
      cases k with
      | zero => simp [c, List.getElem?_eq_getElem hj]
      | succ k => simp
    rw [← hlast, slice_append_slice T (by omega) (Nat.le_succ j)]
  set probe : ℕ → Option ℕ := fun i' =>
    extendedIPMQuery S τ' P_set (x + (i' - i)) (x + (j - i)) 0 S.length (some c)
  have hprobe_spec : ∀ i', i ≤ i' → i' ≤ hi →
      (∀ x', probe i' = some x' → OccursAt (slice T i' (j + 1)) S x') ∧
      (probe i' = none → ∀ x', ¬ OccursAt (slice T i' (j + 1)) S x') := by
    intro i' hi'1 hi'2
    have hlen_ext : 5 * τ' < (extendedPattern S (x + (i' - i)) (x + (j - i)) (some c)).length := by
      rw [hpat_eq i' hi'1 hi'2, slice_length T (by omega)]; omega
    have hsp := extendedIPMQuery_spec hP havoid (p := x + (i' - i)) (p' := x + (j - i))
      (t := 0) (t' := S.length) (a := some c) (by omega) hx_fit (Nat.zero_le _) le_rfl hlen_ext
    rw [hpat_eq i' hi'1 hi'2] at hsp
    refine ⟨fun x' hx' => (hsp.1 x' hx').2.2, fun hnone x' hx' => ?_⟩
    exact hsp.2 hnone x' (Nat.zero_le _) (by have := hx'.1; exact this) hx'
  have hmono : ∀ i₁ i₂, i ≤ i₁ → i₁ ≤ i₂ → i₂ ≤ hi →
      (∃ x', OccursAt (slice T i₁ (j + 1)) S x') → ∃ x', OccursAt (slice T i₂ (j + 1)) S x' := by
    intro i₁ i₂ _ h12 _ ⟨x', hx'⟩
    exact isInfix_iff_exists_occursAt.mp
      (isInfix_slice_mono_left h12 (by omega) (isInfix_iff_exists_occursAt.mpr ⟨x', hx'⟩))
  have hmono_i : i ≤ longestSuffixStart S T (j + 1) := by
    rw [hmin_i]; exact longestSuffixStart_mono hj
  dsimp only [binSearchSuffixExt]
  rw [ite_eq_left hfit_i]
  cases hq : probe hi with
  | none =>
    have hq' : extendedIPMQuery S τ' P_set (x + (hi - i)) (x + (j - i)) 0 S.length (some c) =
        none := hq
    rw [hq']
    dsimp only
    refine ⟨fun _ _ h => (by cases h), fun _ => ?_, by omega⟩
    by_contra hge
    have hle_hi : longestSuffixStart S T (j + 1) ≤ hi := by omega
    obtain ⟨x', hx'⟩ := isInfix_iff_exists_occursAt.mp (longestSuffixStart_isInfix S T (j + 1))
    obtain ⟨x2, hx2⟩ := hmono _ hi hmono_i hle_hi le_rfl ⟨x', hx'⟩
    exact (hprobe_spec hi hfit_i le_rfl).2 hq x2 hx2
  | some xHi =>
    have hq' : extendedIPMQuery S τ' P_set (x + (hi - i)) (x + (j - i)) 0 S.length (some c) =
        some xHi := hq
    rw [hq']
    dsimp only
    have hxHi : OccursAt (slice T hi (j + 1)) S xHi := (hprobe_spec hi hfit_i le_rfl).1 xHi hq
    obtain ⟨hr1, hr2, hrP, hrnone, hrc⟩ :=
      binSearchMonoMin_spec hprobe_spec hmono i hi xHi le_rfl hfit_i le_rfl hxHi
    set r := binSearchMonoMin probe i hi xHi
    refine ⟨fun i' x' hEq => ?_, fun h => (by cases h), ?_⟩
    · have hpair := Option.some.inj hEq
      have hi'_eq : i' = r.1 := (Prod.mk.inj hpair).1.symm
      have hx'_eq : x' = r.2.1 := (Prod.mk.inj hpair).2.symm
      subst hi'_eq; subst hx'_eq
      have hmin_eq : r.1 = longestSuffixStart S T (j + 1) := by
        apply le_antisymm
        · by_contra hgt
          have hlt' : longestSuffixStart S T (j + 1) < r.1 := by omega
          obtain ⟨x0, hx0⟩ :=
            isInfix_iff_exists_occursAt.mp (longestSuffixStart_isInfix S T (j + 1))
          exact hrnone _ hmono_i hlt' x0 hx0
        · exact longestSuffixStart_le_of_isInfix (by omega)
            (isInfix_iff_exists_occursAt.mpr ⟨r.2.1, hrP⟩)
      exact ⟨hmin_eq, by omega, hrP⟩
    · have hspan_le : hi - i ≤ S.length := by omega
      have hlog : Nat.log 2 (hi - i) ≤ Nat.log 2 S.length := Nat.log_mono_right hspan_le
      split_ifs at hrc <;> omega

/-- Half-2 boundary-crossing tracker starting from position `j` with state `some (i, x)` (where
`i = longestSuffixStart S T j`, `j - i ≥ τ`, `OccursAt T[i..j) S x`): advances `j` one symbol
at a time via `binSearchSuffixExt`, emitting `(i, j)` whenever `i < i'` (or `j = |T|`), and
stops as soon as `binSearchSuffixExt` returns `none` (length drops below `τ`).
Returns `(reported, maxCallsPerStep)`. -/
noncomputable def trackLongSuffix [LinearOrder α] (S T : List α) (τ : ℕ) (P_set : Finset ℕ)
    (i j x : ℕ) : List (ℕ × ℕ) × ℕ :=
  if hj : j < T.length then
    let step := binSearchSuffixExt S τ P_set i j x (T[j]'hj)
    match step.1 with
    | none => ([(i, j)], step.2)
    | some (i', x') =>
      let rest := trackLongSuffix S T τ P_set i' (j + 1) x'
      let emit := if i < i' then (i, j) :: rest.1 else rest.1
      (emit, max step.2 rest.2)
  else
    ([(i, j)], 0)
termination_by T.length - j
decreasing_by
  omega

private theorem trackLongSuffix_spec [LinearOrder α] {S T : List α} {τ : ℕ} {P_set : Finset ℕ}
    (hτ : 21 ≤ τ)
    (hP : IsTauPartitioningSet S ((τ - 1) / 5) P_set)
    (havoid : HasPeriodicAvoidance S ((τ - 1) / 5) P_set) :
    ∀ j i x, j ≤ T.length → i = longestSuffixStart S T j → τ ≤ j - i →
      OccursAt (slice T i j) S x →
      let res := trackLongSuffix S T τ P_set i j x
      (∀ p ∈ res.1, IsTMaximalCommonSubstring S T p.1 p.2) ∧
      (∀ l r, IsTMaximalCommonSubstring S T l r → j ≤ r →
        (∀ j', j ≤ j' → j' ≤ r → τ ≤ j' - longestSuffixStart S T j') →
        (l, r) ∈ res.1) ∧
      res.2 ≤ Nat.log 2 S.length + 2 := by
  intro j
  induction hrem : T.length - j using Nat.strong_induction_on generalizing j with
  | ind rem ih =>
    intro i x hj hmin hlong hocc
    unfold trackLongSuffix
    by_cases hjlt : j < T.length
    · rw [dite_eq_left hjlt]
      set step := binSearchSuffixExt S τ P_set i j x (T[j]'hjlt)
      have hsp := binSearchSuffixExt_spec hτ hP havoid hjlt hmin hocc hlong
      change (∀ i' x', step.1 = some (i', x') → _) ∧ (step.1 = none → _) ∧ _ at hsp
      cases hst : step.1 with
      | none =>
        dsimp only
        rw [hst]
        dsimp only
        have hdrop : j + 1 - longestSuffixStart S T (j + 1) < τ := hsp.2.1 hst
        have hi_lt : i < longestSuffixStart S T (j + 1) := by omega
        have hmax_ij : IsTMaximalCommonSubstring S T i j :=
          (isTMaximal_iff_longestSuffixStart (by omega) hj).mpr ⟨hmin, Or.inr hi_lt⟩
        refine ⟨fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact hmax_ij,
          fun l r hmax hjr hstay => ?_, hsp.2.2⟩
        rcases eq_or_lt_of_le hjr with rfl | hgt
        · have hl_eq : l = i := by
            rw [hmin]
            exact ((isTMaximal_iff_longestSuffixStart hmax.1 hmax.2.1).mp hmax).1
          subst hl_eq; exact List.mem_singleton_self _
        · exfalso
          have := hstay (j + 1) (Nat.le_succ j) (by omega)
          omega
      | some p' =>
        rcases p' with ⟨i', x'⟩
        dsimp only
        rw [hst]
        dsimp only
        obtain ⟨hmin', hlong', hocc'⟩ := hsp.1 i' x' hst
        obtain ⟨hrec_ok, hrec_cov, hrec_c⟩ :=
          ih (T.length - (j + 1)) (by omega) (j + 1) rfl i' x' (by omega) hmin' hlong' hocc'
        refine ⟨fun p hp => ?_, fun l r hmax hjr hstay => ?_, max_le hsp.2.2 hrec_c⟩
        · by_cases hilt : i < i'
          · rw [ite_eq_left hilt] at hp
            rcases List.mem_cons.mp hp with rfl | hmem
            · exact (isTMaximal_iff_longestSuffixStart (by omega) hj).mpr
                ⟨hmin, Or.inr (by omega)⟩
            · exact hrec_ok p hmem
          · rw [ite_eq_right hilt] at hp; exact hrec_ok p hp
        · rcases eq_or_lt_of_le hjr with rfl | hgt
          · obtain ⟨hl_eq, hend⟩ := (isTMaximal_iff_longestSuffixStart hmax.1 hmax.2.1).mp hmax
            have hi_lt' : i < i' := by
              rcases hend with hEq | hlt
              · omega
              · omega
            rw [ite_eq_left hi_lt', show l = i by omega]
            exact List.mem_cons_self
          · have hmem := hrec_cov l r hmax (by omega) (fun j' h1 h2 => hstay j' (by omega) h2)
            split_ifs
            · exact List.mem_cons_of_mem _ hmem
            · exact hmem
    · rw [dite_eq_right hjlt]
      have hjeq : j = T.length := by omega
      have hmax_ij : IsTMaximalCommonSubstring S T i j :=
        (isTMaximal_iff_longestSuffixStart (by omega) hj).mpr ⟨hmin, Or.inl hjeq⟩
      refine ⟨fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact hmax_ij,
        fun l r hmax hjr _ => ?_, by omega⟩
      have hreq : r = j := by have := hmax.2.1; omega
      subst hreq
      have hl_eq : l = i := by
        rw [hmin]
        exact ((isTMaximal_iff_longestSuffixStart hmax.1 hmax.2.1).mp hmax).1
      subst hl_eq
      exact List.mem_singleton_self _

/-- **Theorem 6.1 asymmetric streaming algorithm (`\label{thm:lcs-aux}`, `main.tex`
lines 586–623)**: covers `T` with `numWins = T.length / τ + 1` overlapping `2τ`-windows
`W_k = T[kτ .. min((k+2)τ, |T|))` and runs:
1. **Sliding-window Claim 6.2** (`twoPointerScan W_k S` for each window `W_k`), emitting every
   interior `W_k`-maximal common substring `(L_k + l, L_k + r)` (all `T`-maximal common
   substrings of length `< τ`, plus any interior ones of length `≥ τ`);
2. **Parallel boundary-crossing tracking** (`trackLongSuffix` powered by Theorem 3.7
   `extendedIPMQuery`), seeded at the right endpoint `R_k` of each window `W_k` whose
   `LCSu(W_k, S) ≥ τ` and `R_k - i(R_k) ≥ τ` (all boundary-crossing `T`-maximal common
   substrings of length `≥ τ`). -/
noncomputable def asymmetricStreamingMaximal [LinearOrder α] (S T : List α) (τ : ℕ)
    (P_set : Finset ℕ) : List (ℕ × ℕ) × ℕ :=
  let numWins := T.length / τ + 1
  let perWin : List (List (ℕ × ℕ) × ℕ) := (List.range numWins).map fun k =>
    let L := k * τ
    let R := min (L + 2 * τ) T.length
    let W := slice T L R
    -- Half 1: Claim 6.2 on (A = S, B = W) finds all W-maximal common substrings, and
    -- on (A = W, B = S) finds LCSu(W, S) + witness position in S!
    let resMax := twoPointerScan S W
    let interior := (resMax.maximals.filter fun p =>
      decide ((L = 0 ∨ 0 < p.1) ∧ (R = T.length ∨ p.2 < R - L))).map fun p =>
      (L + p.1, L + p.2)
    -- Half 2: if LCSu(W, S) ≥ τ (and longest suffix at R has length ≥ τ), seed tracker at R
    let resSuf := twoPointerScan W S
    if resSuf.bestSufLen ≥ τ ∧ R - longestSuffixStart S T R ≥ τ then
      -- Note: if resSuf.bestSufLen = R - longestSuffixStart S T R, resSuf.bestSufPos is the
      -- witness in S; when longestSuffixStart S T R < L, the suffix of T[0..R) starts before L
      -- (so an earlier window's tracker already carries it continuously through R!).
      if longestSuffixStart S T R = R - resSuf.bestSufLen then
        let tr := trackLongSuffix S T τ P_set (R - resSuf.bestSufLen) R resSuf.bestSufPos
        (interior ++ tr.1, tr.2)
      else
        (interior, 0)
    else
      (interior, 0)
  ((perWin.map Prod.fst).flatten, (perWin.map Prod.snd).foldl max 0)

private lemma foldl_max_le_bound {l : List ℕ} {a B : ℕ} (ha : a ≤ B) (hl : ∀ x ∈ l, x ≤ B) :
    l.foldl max a ≤ B := by
  induction l generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (max_le ha (hl x List.mem_cons_self)) (fun y hy => hl y (List.mem_cons_of_mem x hy))

/-- **Theorem 6.1 (`\label{thm:lcs-aux}`, unconditional soundness, completeness, and query count)**:
for `τ ≥ 21`, `τ' = (τ - 1) / 5`, and any `τ'`-partitioning set `P_set` with periodic avoidance:
1. `asymmetricStreamingMaximal S T τ P_set` reports a pair `(l, r)` iff
   `IsTMaximalCommonSubstring S T l r`, and
2. every binary-search update uses at most `Nat.log 2 S.length + 2` Extended-IPM queries. -/
theorem asymmetricStreamingMaximal_spec [LinearOrder α] {S T : List α} {τ : ℕ}
    {P_set : Finset ℕ} (hτ : 21 ≤ τ)
    (hP : IsTauPartitioningSet S ((τ - 1) / 5) P_set)
    (havoid : HasPeriodicAvoidance S ((τ - 1) / 5) P_set) :
    let res := asymmetricStreamingMaximal S T τ P_set
    (∀ p, p ∈ res.1 ↔ IsTMaximalCommonSubstring S T p.1 p.2) ∧
    res.2 ≤ Nat.log 2 S.length + 2 := by
  dsimp only [asymmetricStreamingMaximal]
  set numWins := T.length / τ + 1
  -- Per-window soundness and call bound
  have hwin_sound : ∀ k < numWins,
      let L := k * τ
      let R := min (L + 2 * τ) T.length
      let W := slice T L R
      let resMax := twoPointerScan S W
      let interior := (resMax.maximals.filter fun p =>
        decide ((L = 0 ∨ 0 < p.1) ∧ (R = T.length ∨ p.2 < R - L))).map fun p =>
        (L + p.1, L + p.2)
      let resSuf := twoPointerScan W S
      let out :=
        if resSuf.bestSufLen ≥ τ ∧ R - longestSuffixStart S T R ≥ τ then
          if longestSuffixStart S T R = R - resSuf.bestSufLen then
            let tr := trackLongSuffix S T τ P_set (R - resSuf.bestSufLen) R resSuf.bestSufPos
            (interior ++ tr.1, tr.2)
          else (interior, 0)
        else (interior, 0)
      (∀ p ∈ out.1, IsTMaximalCommonSubstring S T p.1 p.2) ∧
      out.2 ≤ Nat.log 2 S.length + 2 := by
    intro k hk
    set L := k * τ
    set R := min (L + 2 * τ) T.length
    have hL_le_R : L ≤ R := by
      have h1 : k ≤ T.length / τ := by omega
      have h2 : k * τ ≤ T.length :=
        (Nat.mul_le_mul_right τ h1).trans (Nat.div_mul_le_self T.length τ)
      omega
    have hR_le : R ≤ T.length := min_le_right _ _
    set W := slice T L R
    have hWlen : W.length = R - L := slice_length T hR_le
    have hscanMax := twoPointerScan_spec S W
    have hscanSuf := twoPointerScan_spec W S
    have hint_ok : ∀ p ∈ ((twoPointerScan S W).maximals.filter fun p =>
        decide ((L = 0 ∨ 0 < p.1) ∧ (R = T.length ∨ p.2 < R - L))).map
          (fun p => (L + p.1, L + p.2)),
        IsTMaximalCommonSubstring S T p.1 p.2 := by
      intro p hp
      rw [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      rw [List.mem_filter, decide_eq_true_eq] at hq
      obtain ⟨hq_max, hq_L, hq_R⟩ := hq
      have hmaxW := (hscanMax.1 q).mp hq_max
      have hq_r : q.2 ≤ R - L := by have := hmaxW.2.1; rwa [hWlen] at this
      have hsl_eq : slice T (L + q.1) (L + q.2) = slice W q.1 q.2 := by
        dsimp only [W]; rw [slice_slice T (by omega)]
      refine ⟨by have := hmaxW.1; omega, by omega, by rw [hsl_eq]; exact hmaxW.2.2.1,
        fun hpos hsub => ?_, fun hlt hsub => ?_⟩
      · have hq1_pos : 0 < q.1 := by
          rcases hq_L with hL0 | h
          · omega
          · exact h
        have hsl_l : slice W (q.1 - 1) q.2 = slice T (L + q.1 - 1) (L + q.2) := by
          dsimp only [W]; rw [slice_slice T (by omega)]; congr 1; omega
        exact hmaxW.2.2.2.1 hq1_pos (by rwa [hsl_l])
      · have hq2_lt : q.2 < W.length := by
          rw [hWlen]
          rcases hq_R with hRT | h
          · omega
          · exact h
        have hsl_r : slice W q.1 (q.2 + 1) = slice T (L + q.1) (L + q.2 + 1) := by
          dsimp only [W]; rw [slice_slice T (by omega)]; congr 1
        exact hmaxW.2.2.2.2 hq2_lt (by rwa [hsl_r])
    dsimp only
    by_cases hcond1 : (twoPointerScan W S).bestSufLen ≥ τ ∧ R - longestSuffixStart S T R ≥ τ
    · rw [ite_eq_left hcond1]
      by_cases hcond2 : longestSuffixStart S T R = R - (twoPointerScan W S).bestSufLen
      · rw [ite_eq_left hcond2]
        have hlen_le_W : (twoPointerScan W S).bestSufLen ≤ R - L := by
          rw [hscanSuf.2.1, ← hWlen]; exact lcSufLen_le W S
        have hsl_suf : slice W (W.length - (twoPointerScan W S).bestSufLen) W.length =
            slice T (R - (twoPointerScan W S).bestSufLen) R := by
          have hlen' : (twoPointerScan (slice T L R) S).bestSufLen ≤ R - L := hlen_le_W
          dsimp only [W]
          rw [hWlen, slice_slice T (by omega)]
          congr 1
          · omega
          · omega
        have hoccT : OccursAt (slice T (R - (twoPointerScan W S).bestSufLen) R) S
            (twoPointerScan W S).bestSufPos := by
          rw [← hsl_suf]; exact hscanSuf.2.2.1
        have htr := trackLongSuffix_spec hτ hP havoid R (R - (twoPointerScan W S).bestSufLen)
          (twoPointerScan W S).bestSufPos hR_le hcond2.symm (by omega) hoccT
        refine ⟨fun p hp => ?_, htr.2.2⟩
        rcases List.mem_append.mp hp with h1 | h2
        · exact hint_ok p h1
        · exact htr.1 p h2
      · rw [ite_eq_right hcond2]
        exact ⟨hint_ok, by omega⟩
    · rw [ite_eq_right hcond1]
      exact ⟨hint_ok, by omega⟩
  -- Completeness: every T-maximal common substring (l, r) is reported in some window k < numWins!
  have hcomplete : ∀ l r, IsTMaximalCommonSubstring S T l r →
      ∃ k < numWins,
        let L := k * τ
        let R := min (L + 2 * τ) T.length
        let W := slice T L R
        let resMax := twoPointerScan S W
        let interior := (resMax.maximals.filter fun p =>
          decide ((L = 0 ∨ 0 < p.1) ∧ (R = T.length ∨ p.2 < R - L))).map fun p =>
          (L + p.1, L + p.2)
        let resSuf := twoPointerScan W S
        (l, r) ∈
          (if resSuf.bestSufLen ≥ τ ∧ R - longestSuffixStart S T R ≥ τ then
            if longestSuffixStart S T R = R - resSuf.bestSufLen then
              interior ++ (trackLongSuffix S T τ P_set (R - resSuf.bestSufLen) R
                resSuf.bestSufPos).1
            else interior
          else interior) := by
    intro l r hmax
    have hlr : l < r := hmax.1
    have hrT : r ≤ T.length := hmax.2.1
    -- Helper: if (l, r) is strictly interior to window k, it is in `interior`!
    have hin_interior : ∀ k < numWins,
        let L := k * τ; let R := min (L + 2 * τ) T.length
        L ≤ l → r ≤ R → (L = 0 ∨ L < l) → (R = T.length ∨ r < R) →
        (l, r) ∈ (((twoPointerScan S (slice T L R)).maximals.filter fun p =>
          decide ((L = 0 ∨ 0 < p.1) ∧ (R = T.length ∨ p.2 < R - L))).map fun p =>
          (L + p.1, L + p.2)) := by
      intro k _ L R hLl hrR hstrictL hstrictR
      have hR_le : R ≤ T.length := min_le_right _ _
      set W := slice T L R
      have hWlen : W.length = R - L := slice_length T hR_le
      have hscanMax := twoPointerScan_spec S W
      have hmaxW : IsTMaximalCommonSubstring S W (l - L) (r - L) := by
        have hsl_eq : slice W (l - L) (r - L) = slice T l r := by
          dsimp only [W]; rw [slice_slice T (by omega)]; congr 1 <;> omega
        refine ⟨by omega, by rw [hWlen]; omega, by rw [hsl_eq]; exact hmax.2.2.1,
          fun hpos hsub => ?_, fun hlt hsub => ?_⟩
        · have hsl_l : slice W (l - L - 1) (r - L) = slice T (l - 1) r := by
            dsimp only [W]; rw [slice_slice T (by omega)]; congr 1 <;> omega
          rw [hsl_l] at hsub
          exact hmax.2.2.2.1 (by omega) hsub
        · have hsl_r : slice W (l - L) (r - L + 1) = slice T l (r + 1) := by
            dsimp only [W]; rw [slice_slice T (by omega)]; congr 1 <;> omega
          rw [hsl_r] at hsub
          exact hmax.2.2.2.2 (by rw [hWlen] at hlt; omega) hsub
      rw [List.mem_map]
      refine ⟨(l - L, r - L), List.mem_filter.mpr ⟨(hscanMax.1 _).mpr hmaxW,
        decide_eq_true ⟨?_, ?_⟩⟩, ?_⟩
      · rcases hstrictL with h0 | hlt
        · exact Or.inl h0
        · exact Or.inr (by omega)
      · rcases hstrictR with hRT | hlt
        · exact Or.inl hRT
        · exact Or.inr (by omega)
      · ext <;> dsimp only <;> omega
    -- Helper: if window k has interior hitting (l, r), it's in the window's output!
    have hfrom_int : ∀ k < numWins,
        let L := k * τ; let R := min (L + 2 * τ) T.length
        L ≤ l → r ≤ R → (L = 0 ∨ L < l) → (R = T.length ∨ r < R) →
        ∃ k' < numWins,
          let L' := k' * τ; let R' := min (L' + 2 * τ) T.length; let W' := slice T L' R'
          let int' := ((twoPointerScan S W').maximals.filter fun p =>
            decide ((L' = 0 ∨ 0 < p.1) ∧ (R' = T.length ∨ p.2 < R' - L'))).map fun p =>
            (L' + p.1, L' + p.2)
          (l, r) ∈ (if (twoPointerScan W' S).bestSufLen ≥ τ ∧
              R' - longestSuffixStart S T R' ≥ τ then
            if longestSuffixStart S T R' = R' - (twoPointerScan W' S).bestSufLen then
              int' ++ (trackLongSuffix S T τ P_set (R' - (twoPointerScan W' S).bestSufLen) R'
                (twoPointerScan W' S).bestSufPos).1
            else int' else int') := by
      intro k hk L R hLl hrR hsL hsR
      refine ⟨k, hk, ?_⟩
      dsimp only
      have hi := hin_interior k hk hLl hrR hsL hsR
      split_ifs
      · exact List.mem_append_left _ hi
      · exact hi
      · exact hi
    by_cases hshort : r - l < τ
    · -- Case 1: length < τ -> strictly interior to window k = (if l = 0 then 0 else (l - 1) / τ)!
      by_cases hl0 : l = 0
      · subst hl0
        exact hfrom_int 0 (Nat.zero_lt_succ _) (by omega) (by omega)
          (Or.inl (Nat.zero_mul τ)) (by omega)
      · set k := (l - 1) / τ
        have hk_lt : k < numWins := by
          have : k ≤ T.length / τ := Nat.div_le_div_right (by omega)
          omega
        have hdm : k * τ + (l - 1) % τ = l - 1 := by
          have h := Nat.div_add_mod (l - 1) τ; rw [Nat.mul_comm] at h; exact h
        have hml : (l - 1) % τ < τ := Nat.mod_lt (l - 1) (by omega : 0 < τ)
        exact hfrom_int k hk_lt (by omega) (by omega) (Or.inr (by omega)) (by omega)
    · -- Case 2: length ≥ τ! Find the leftmost j₀ ≤ r such that ∀ j' ∈ [j₀, r], j' - i(j') ≥ τ!
      have hlong_lr : τ ≤ r - l := by omega
      have hmin_r : l = longestSuffixStart S T r :=
        ((isTMaximal_iff_longestSuffixStart hlr hrT).mp hmax).1
      -- Define j₀ = smallest j ≤ r such that ∀ j' ∈ [j, r], j' - longestSuffixStart S T j' ≥ τ.
      have hex_j0 : ∃ j0 ≤ r, ∀ j', j0 ≤ j' → j' ≤ r → τ ≤ j' - longestSuffixStart S T j' :=
        ⟨r, le_rfl, fun j' h1 h2 => by rw [show j' = r by omega]; omega⟩
      set j0 := Nat.find hex_j0
      obtain ⟨hj0_le, hj0_stay⟩ := Nat.find_spec hex_j0
      have hj0_min : ∀ j' < j0, ¬ (j' ≤ r ∧
          ∀ j'', j' ≤ j'' → j'' ≤ r → τ ≤ j'' - longestSuffixStart S T j'') :=
        fun j' hlt => Nat.find_min hex_j0 hlt
      set i0 := longestSuffixStart S T j0
      have hi0_long : τ ≤ j0 - i0 := hj0_stay j0 le_rfl hj0_le
      have hj0_exact : j0 - i0 = τ := by
        by_contra hne
        have hgt : τ < j0 - i0 := by omega
        have hj0_pos : 0 < j0 := by omega
        have hprev_mono : longestSuffixStart S T (j0 - 1) ≤ i0 := by
          have := longestSuffixStart_mono (S := S) (T := T) (j := j0 - 1) (by omega)
          rwa [Nat.sub_add_cancel hj0_pos] at this
        have hprev_long : τ ≤ (j0 - 1) - longestSuffixStart S T (j0 - 1) := by omega
        apply hj0_min (j0 - 1) (by omega)
        refine ⟨by omega, fun j'' h1 h2 => ?_⟩
        rcases eq_or_lt_of_le h1 with rfl | hgt''
        · exact hprev_long
        · exact hj0_stay j'' (by omega) h2
      set k := i0 / τ
      have hk_lt : k < numWins := by
        have : k ≤ T.length / τ := Nat.div_le_div_right (by omega)
        omega
      set L := k * τ
      set R := min (L + 2 * τ) T.length
      have hdm : L + i0 % τ = i0 := by
        have h := Nat.div_add_mod i0 τ; rw [Nat.mul_comm] at h; exact h
      have hml : i0 % τ < τ := Nat.mod_lt i0 (by omega : 0 < τ)
      have hL_le_i0 : L ≤ i0 := by omega
      have hj0_lt_R2 : j0 < L + 2 * τ := by omega
      have hj0_le_R : j0 ≤ R := by omega
      have hmono_chain : ∀ a b, a ≤ b → b ≤ T.length →
          longestSuffixStart S T a ≤ longestSuffixStart S T b := by
        intro a b hab hb
        induction b with
        | zero => rw [show a = 0 by omega]
        | succ b ihb =>
          rcases Nat.lt_or_eq_of_le hab with hlt | rfl
          · exact (ihb (by omega) (by omega)).trans (longestSuffixStart_mono (by omega))
          · exact le_rfl
      by_cases hR_le_r : R ≤ r
      · have hiR_ge_i0 : i0 ≤ longestSuffixStart S T R :=
          hmono_chain j0 R hj0_le_R (min_le_right _ _)
        have hlong_R : τ ≤ R - longestSuffixStart S T R := hj0_stay R hj0_le_R hR_le_r
        set W := slice T L R
        have hR_le : R ≤ T.length := min_le_right _ _
        have hWlen : W.length = R - L := slice_length T hR_le
        have hscanSuf := twoPointerScan_spec W S
        have hlcSuf_eq : lcSufLen W S = R - longestSuffixStart S T R := by
          apply le_antisymm
          · have hleW : lcSufLen W S ≤ R - L := by rw [← hWlen]; exact lcSufLen_le W S
            have hinfW := lcSufLen_isInfix W S
            have hsl : slice W (W.length - lcSufLen W S) W.length =
                slice T (R - lcSufLen W S) R := by
              have hleW' : lcSufLen (slice T L R) S ≤ R - L := hleW
              dsimp only [W]; rw [hWlen, slice_slice T (by omega)]; congr 1 <;> omega
            rw [hsl] at hinfW
            have := longestSuffixStart_le_of_isInfix (by omega) hinfW
            omega
          · apply le_lcSufLen_of_isInfix (by rw [hWlen]; omega)
            have hsl : slice W (W.length - (R - longestSuffixStart S T R)) W.length =
                slice T (longestSuffixStart S T R) R := by
              dsimp only [W]; rw [hWlen, slice_slice T (by omega)]; congr 1 <;> omega
            rw [hsl]
            exact longestSuffixStart_isInfix S T R
        have hbest_eq : (twoPointerScan W S).bestSufLen = R - longestSuffixStart S T R :=
          hscanSuf.2.1.trans hlcSuf_eq
        have hcond1 : (twoPointerScan W S).bestSufLen ≥ τ ∧ R - longestSuffixStart S T R ≥ τ :=
          ⟨by omega, hlong_R⟩
        have hcond2 : longestSuffixStart S T R = R - (twoPointerScan W S).bestSufLen := by
          have := longestSuffixStart_le S T R; omega
        refine ⟨k, hk_lt, ?_⟩
        dsimp only
        change (l, r) ∈ (if (twoPointerScan W S).bestSufLen ≥ τ ∧ R - longestSuffixStart S T R ≥ τ
          then if longestSuffixStart S T R = R - (twoPointerScan W S).bestSufLen then _ else _
          else _)
        rw [ite_eq_left hcond1, ite_eq_left hcond2]
        apply List.mem_append_right
        have hsl_suf : slice W (W.length - (twoPointerScan W S).bestSufLen) W.length =
            slice T (R - (twoPointerScan W S).bestSufLen) R := by
          have hbe' : (twoPointerScan (slice T L R) S).bestSufLen =
              R - longestSuffixStart S T R := hbest_eq
          dsimp only [W]; rw [hWlen, slice_slice T (by omega)]; congr 1 <;> omega
        have hoccT : OccursAt (slice T (R - (twoPointerScan W S).bestSufLen) R) S
            (twoPointerScan W S).bestSufPos := by
          rw [← hsl_suf]; exact hscanSuf.2.2.1
        have htr := trackLongSuffix_spec hτ hP havoid R (R - (twoPointerScan W S).bestSufLen)
          (twoPointerScan W S).bestSufPos hR_le hcond2.symm (by omega) hoccT
        exact htr.2.1 l r hmax hR_le_r (fun j' h1 h2 => hj0_stay j' (by omega) h2)
      · have hr_lt_R : r < R := by omega
        have hi0_le_l : i0 ≤ l := by rw [hmin_r]; exact hmono_chain j0 r hj0_le hrT
        by_cases hLl_strict : L = 0 ∨ L < l
        · exact hfrom_int k hk_lt (by omega) (by omega) hLl_strict (Or.inr hr_lt_R)
        · have hk1 : 1 ≤ k := by
            by_contra h0
            have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
            exact hLl_strict (Or.inl (by simp [L, hk0]))
          have hl_eq_L : l = L := by omega
          have hi0_eq_L : i0 = L := by omega
          set k' := k - 1
          set L' := k' * τ
          set R' := min (L' + 2 * τ) T.length
          have hL'_add : L' + τ = L := by
            have hsm : L' = L - τ := by
              dsimp only [L', k', L]; rw [Nat.sub_mul, Nat.one_mul]
            have hτ_le : τ ≤ L := by
              dsimp only [L]; have := Nat.mul_le_mul_right τ hk1; simpa using this
            omega
          have hR'_eq_j0 : R' = j0 := by omega
          set W' := slice T L' R'
          have hR'_le : R' ≤ T.length := min_le_right _ _
          have hW'len : W'.length = R' - L' := slice_length T hR'_le
          have hscanSuf := twoPointerScan_spec W' S
          have hiR'_eq : longestSuffixStart S T R' = i0 := by rw [hR'_eq_j0]
          have hlcSuf_eq : lcSufLen W' S = R' - longestSuffixStart S T R' := by
            apply le_antisymm
            · have hleW : lcSufLen W' S ≤ R' - L' := by rw [← hW'len]; exact lcSufLen_le W' S
              have hinfW := lcSufLen_isInfix W' S
              have hsl : slice W' (W'.length - lcSufLen W' S) W'.length =
                  slice T (R' - lcSufLen W' S) R' := by
                have hleW' : lcSufLen (slice T L' R') S ≤ R' - L' := hleW
                dsimp only [W']; rw [hW'len, slice_slice T (by omega)]; congr 1 <;> omega
              rw [hsl] at hinfW
              have := longestSuffixStart_le_of_isInfix (by omega) hinfW
              omega
            · apply le_lcSufLen_of_isInfix (by rw [hW'len, hiR'_eq]; omega)
              have hsl : slice W' (W'.length - (R' - longestSuffixStart S T R')) W'.length =
                  slice T (longestSuffixStart S T R') R' := by
                dsimp only [W']; rw [hW'len, slice_slice T (by omega)]
                congr 1 <;> omega
              rw [hsl]
              exact longestSuffixStart_isInfix S T R'
          have hbest_eq : (twoPointerScan W' S).bestSufLen = R' - longestSuffixStart S T R' :=
            hscanSuf.2.1.trans hlcSuf_eq
          have hcond1 : (twoPointerScan W' S).bestSufLen ≥ τ ∧
              R' - longestSuffixStart S T R' ≥ τ := ⟨by omega, by omega⟩
          have hcond2 : longestSuffixStart S T R' = R' - (twoPointerScan W' S).bestSufLen := by
            have := longestSuffixStart_le S T R'; omega
          refine ⟨k', by omega, ?_⟩
          dsimp only
          change (l, r) ∈ (if (twoPointerScan W' S).bestSufLen ≥ τ ∧
              R' - longestSuffixStart S T R' ≥ τ then
            if longestSuffixStart S T R' = R' - (twoPointerScan W' S).bestSufLen then _ else _
            else _)
          rw [ite_eq_left hcond1, ite_eq_left hcond2]
          apply List.mem_append_right
          have hsl_suf : slice W' (W'.length - (twoPointerScan W' S).bestSufLen) W'.length =
              slice T (R' - (twoPointerScan W' S).bestSufLen) R' := by
            have hbe' : (twoPointerScan (slice T L' R') S).bestSufLen =
                R' - longestSuffixStart S T R' := hbest_eq
            dsimp only [W']; rw [hW'len, slice_slice T (by omega)]; congr 1 <;> omega
          have hoccT : OccursAt (slice T (R' - (twoPointerScan W' S).bestSufLen) R') S
              (twoPointerScan W' S).bestSufPos := by
            rw [← hsl_suf]; exact hscanSuf.2.2.1
          have htr := trackLongSuffix_spec hτ hP havoid R' (R' - (twoPointerScan W' S).bestSufLen)
            (twoPointerScan W' S).bestSufPos hR'_le hcond2.symm (by omega) hoccT
          exact htr.2.1 l r hmax (by omega) (fun j' h1 h2 => hj0_stay j' (by omega) h2)
  refine ⟨fun p => ⟨fun hp => ?_, fun hmax => ?_⟩, ?_⟩
  · rw [List.mem_flatten] at hp
    obtain ⟨lst, hlst, hp_in⟩ := hp
    rw [List.mem_map] at hlst
    obtain ⟨pair, hpair, rfl⟩ := hlst
    rw [List.mem_map] at hpair
    obtain ⟨k, hk, rfl⟩ := hpair
    exact (hwin_sound k (List.mem_range.mp hk)).1 p hp_in
  · obtain ⟨k, hk, hmem⟩ := hcomplete p.1 p.2 hmax
    rw [List.mem_flatten]
    refine ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, rfl⟩, ?_⟩
    dsimp only at hmem ⊢
    split_ifs at hmem ⊢ <;> exact hmem
  · apply foldl_max_le_bound (Nat.zero_le _)
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨pair, hpair, rfl⟩ := hx
    rw [List.mem_map] at hpair
    obtain ⟨k, hk, rfl⟩ := hpair
    exact (hwin_sound k (List.mem_range.mp hk)).2

/-- **Theorem 6.1 (`\label{thm:lcs-aux}`, end-to-end existence and space/query trade-off)**:
for any strings `S, T` and `τ ≥ 21` with `2 * ((τ - 1) / 5) ≤ S.length`, there exists a
partitioning set `P_set` with `|extendedIPMAnchors S τ' P_set| ≤ 31 * |S| / τ' + 3` (`O(|S| / τ)`
extra space) such that `asymmetricStreamingMaximal S T τ P_set` reports all `T`-maximal common
substrings of `S` and `T` with at most `Nat.log 2 |S| + 2` Extended-IPM queries per letter. -/
theorem thm_lcs_aux_complexity [LinearOrder α] (S T : List α) {τ : ℕ}
    (hτ : 21 ≤ τ) (h2τ : 2 * ((τ - 1) / 5) ≤ S.length) :
    let τ' := (τ - 1) / 5
    ∃ P_set : Finset ℕ,
      IsTauPartitioningSet S τ' P_set ∧
      HasPeriodicAvoidance S τ' P_set ∧
      (extendedIPMAnchors S τ' P_set).card ≤ 31 * S.length / τ' + 3 ∧
      let res := asymmetricStreamingMaximal S T τ P_set
      (∀ p, p ∈ res.1 ↔ IsTMaximalCommonSubstring S T p.1 p.2) ∧
      res.2 ≤ Nat.log 2 S.length + 2 := by
  obtain ⟨P_set, hP, havoid, hcard, _⟩ := thm_long_ipm_complexity S (ℓ := τ - 1) (by omega) h2τ
  exact ⟨P_set, hP, havoid, hcard, asymmetricStreamingMaximal_spec hτ hP havoid⟩

end Theorem61

section Corollaries64And65

variable {α : Type u}

/-- **Corollary 6.4 algorithm**: maximizes `p.2 - p.1` over all `T`-maximal
common substrings reported by `asymmetricStreamingMaximal`. -/
noncomputable def asymmetricStreamingLCS [LinearOrder α] (S T : List α) (τ : ℕ)
    (P_set : Finset ℕ) : ℕ :=
  ((asymmetricStreamingMaximal S T τ P_set).1.map fun p => p.2 - p.1).foldl max 0

private lemma le_foldl_max_of_mem {l : List ℕ} {a x : ℕ} (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hle : ∀ (m : List ℕ) (b : ℕ), b ≤ m.foldl max b := by
        intro m
        induction m with
        | nil => intro b; exact le_rfl
        | cons z zs ihz =>
          intro b; simp only [List.foldl_cons]; exact (le_max_left b z).trans (ihz _)
      exact (le_max_right a x).trans (hle ys (max a x))
    · exact ih hmem

/-- **Corollary 6.4 (`\label{cor:lcs}`, unconditional soundness)**:
`asymmetricStreamingLCS S T τ P_set` computes `lcsLen S T` exactly. -/
theorem cor_lcs_spec [LinearOrder α] {S T : List α} {τ : ℕ} {P_set : Finset ℕ}
    (hτ : 21 ≤ τ)
    (hP : IsTauPartitioningSet S ((τ - 1) / 5) P_set)
    (havoid : HasPeriodicAvoidance S ((τ - 1) / 5) P_set) :
    asymmetricStreamingLCS S T τ P_set = lcsLen S T := by
  have hsp := (asymmetricStreamingMaximal_spec (T := T) hτ hP havoid).1
  dsimp only [asymmetricStreamingLCS]
  apply le_antisymm
  · apply foldl_max_le_bound (Nat.zero_le _)
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    have hmax := (hsp p).mp hp
    apply le_lcsLen_of_hasCommonSubstring
    exact ⟨slice T p.1 p.2, slice_length T hmax.2.1, hmax.2.2.1, slice_isInfix T p.1 p.2⟩
  · rcases Nat.eq_zero_or_pos (lcsLen S T) with h0 | hpos
    · omega
    · obtain ⟨u, hulen, huS, huT⟩ := hasCommonSubstring_lcsLen S T
      obtain ⟨l, hl⟩ := isInfix_iff_exists_occursAt.mp huT
      have hr : l + u.length ≤ T.length := hl.1
      have hmax : IsTMaximalCommonSubstring S T l (l + u.length) := by
        refine ⟨by omega, hr, by rw [hl.2]; exact huS, fun hl_pos hsub => ?_, fun hr_lt hsub => ?_⟩
        · have hle := le_lcsLen_of_hasCommonSubstring
            ⟨slice T (l - 1) (l + u.length), slice_length T hr, hsub, slice_isInfix T _ _⟩
          omega
        · have hle := le_lcsLen_of_hasCommonSubstring
            ⟨slice T l (l + u.length + 1), slice_length T (by omega), hsub, slice_isInfix T _ _⟩
          omega
      have hmem : (l, l + u.length) ∈ (asymmetricStreamingMaximal S T τ P_set).1 :=
        (hsp (l, l + u.length)).mpr hmax
      have hmem_len : u.length ∈
          (asymmetricStreamingMaximal S T τ P_set).1.map fun p => p.2 - p.1 :=
        List.mem_map.mpr ⟨(l, l + u.length), hmem, by omega⟩
      rw [← hulen]
      exact le_foldl_max_of_mem hmem_len

/-- **Corollary 6.4 (`\label{cor:lcs}`, end-to-end existence and space/query trade-off)**. -/
theorem cor_lcs_complexity [LinearOrder α] (S T : List α) {τ : ℕ}
    (hτ : 21 ≤ τ) (h2τ : 2 * ((τ - 1) / 5) ≤ S.length) :
    let τ' := (τ - 1) / 5
    ∃ P_set : Finset ℕ,
      IsTauPartitioningSet S τ' P_set ∧
      HasPeriodicAvoidance S τ' P_set ∧
      (extendedIPMAnchors S τ' P_set).card ≤ 31 * S.length / τ' + 3 ∧
      asymmetricStreamingLCS S T τ P_set = lcsLen S T ∧
      (asymmetricStreamingMaximal S T τ P_set).2 ≤ Nat.log 2 S.length + 2 := by
  obtain ⟨P_set, hP, havoid, hcard, _, hcalls⟩ := thm_lcs_aux_complexity S T hτ h2τ
  exact ⟨P_set, hP, havoid, hcard, cor_lcs_spec hτ hP havoid, hcalls⟩

/-- **Corollary 6.5 algorithm (`main.tex` lines 635–641)**:
applies `asymmetricStreamingMaximal` to `S = P ++ P` and `T`; a position `pos` is reported iff
some `T`-maximal common substring `(l, r)` of `P ++ P` and `T` contains `[pos, pos + |P|)`. -/
noncomputable def asymmetricStreamingCPM [LinearOrder α] (P T : List α) (τ : ℕ)
    (P_set : Finset ℕ) (pos : ℕ) : Prop :=
  ∃ p ∈ (asymmetricStreamingMaximal (P ++ P) T τ P_set).1, p.1 ≤ pos ∧ pos + P.length ≤ p.2

/-- **Corollary 6.5 (`\label{cor:cpm}`, unconditional soundness and completeness)**:
for any nonempty pattern `P`, `asymmetricStreamingCPM P T τ P_set pos ↔ IsRotationOcc P T pos`. -/
theorem cor_cpm_spec [LinearOrder α] {P T : List α} (hP_ne : P ≠ []) {τ : ℕ} {P_set : Finset ℕ}
    (hτ : 21 ≤ τ)
    (hP : IsTauPartitioningSet (P ++ P) ((τ - 1) / 5) P_set)
    (havoid : HasPeriodicAvoidance (P ++ P) ((τ - 1) / 5) P_set) (pos : ℕ) :
    asymmetricStreamingCPM P T τ P_set pos ↔ IsRotationOcc P T pos := by
  have hsp := (asymmetricStreamingMaximal_spec (S := P ++ P) (T := T) hτ hP havoid).1
  have hPpos : 0 < P.length := List.length_pos_iff.mpr hP_ne
  rw [asymmetricStreamingCPM, isRotationOcc_iff_occursAt_append hP_ne]
  constructor
  · rintro ⟨⟨l, r⟩, hmem, hl, hr⟩
    have hmax := (hsp (l, r)).mp hmem
    have hsub : slice T pos (pos + P.length) <:+: P ++ P :=
      isInfix_slice_mono_right hr hmax.2.1 (isInfix_slice_mono_left hl hmax.2.1 hmax.2.2.1)
    obtain ⟨Δ, hΔ⟩ := isInfix_iff_exists_occursAt.mp hsub
    have hpos_fit : pos + P.length ≤ T.length := by have := hmax.2.1; omega
    have hΔ_len : Δ + P.length ≤ (P ++ P).length := by
      have := hΔ.1; rwa [slice_length T hpos_fit, Nat.add_sub_cancel_left] at this
    rw [List.length_append] at hΔ_len
    refine ⟨hpos_fit, Δ % P.length, Nat.mod_lt Δ hPpos, ?_⟩
    have hΔ_eq : slice T pos (pos + P.length) = slice (P ++ P) Δ (Δ + P.length) := by
      have h2 := hΔ.2; rw [slice_length T hpos_fit, Nat.add_sub_cancel_left] at h2
      exact h2.symm
    rw [hΔ_eq]
    by_cases hlt : Δ < P.length
    · rw [Nat.mod_eq_of_lt hlt]
    · have hΔ_eqP : Δ = P.length := by omega
      subst hΔ_eqP
      rw [Nat.mod_self, Nat.zero_add]
      apply slice_eq_of_getElem? (by omega)
      intro k hk
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by omega)]
      simp
  · rintro ⟨hfit, Δ, hΔ, hslice⟩
    have hinf0 : slice T pos (pos + P.length) <:+: P ++ P := by
      rw [hslice]; exact slice_isInfix (P ++ P) Δ (Δ + P.length)
    -- Extend `[pos, pos + P.length)` maximally to the left and right inside `T`!
    set lSet := (Finset.range (pos + 1)).filter fun l' =>
      slice T l' (pos + P.length) <:+: P ++ P
    have hlNe : lSet.Nonempty :=
      ⟨pos, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), hinf0⟩⟩
    set l := lSet.min' hlNe
    have hl_mem := Finset.mem_filter.mp (Finset.min'_mem lSet hlNe)
    have hl_le : l ≤ pos := by
      have hlt : l < pos + 1 := Finset.mem_range.mp hl_mem.1
      omega
    have hl_inf : slice T l (pos + P.length) <:+: P ++ P := hl_mem.2
    have hl_min : 0 < l → ¬ (slice T (l - 1) (pos + P.length) <:+: P ++ P) := by
      intro hl_pos hsub
      have := Finset.min'_le lSet (l - 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsub⟩)
      omega
    set rSet := (Finset.range (T.length + 1)).filter fun r' =>
      pos + P.length ≤ r' ∧ slice T l r' <:+: P ++ P
    have hrNe : rSet.Nonempty :=
      ⟨pos + P.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl, hl_inf⟩⟩
    set r := rSet.max' hrNe
    have hr_mem := Finset.mem_filter.mp (Finset.max'_mem rSet hrNe)
    have hr_T : r ≤ T.length := by
      have hlt : r < T.length + 1 := Finset.mem_range.mp hr_mem.1
      omega
    have hr_ge : pos + P.length ≤ r := hr_mem.2.1
    have hr_inf : slice T l r <:+: P ++ P := hr_mem.2.2
    have hmax : IsTMaximalCommonSubstring (P ++ P) T l r := by
      refine ⟨by omega, hr_T, hr_inf, fun hl_pos hsub => ?_, fun hr_lt hsub => ?_⟩
      · exact hl_min hl_pos (isInfix_slice_mono_right hr_ge hr_T hsub)
      · have := Finset.le_max' rSet (r + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hsub⟩)
        omega
    exact ⟨(l, r), (hsp (l, r)).mpr hmax, hl_le, hr_ge⟩

/-- **Corollary 6.5 (`\label{cor:cpm}`, end-to-end existence and space/query trade-off)**:
for any nonempty pattern `P` (length `m`), text `T`, and `τ ≥ 21` with `2 * ((τ - 1) / 5) ≤ 2m`,
there exists a partitioning set `P_set` on `P ++ P` with `O(m / τ)` anchors solving CPM in
asymmetric streaming with at most `Nat.log 2 (2 * m) + 2` Extended-IPM queries per letter. -/
theorem cor_cpm_complexity [LinearOrder α] {P : List α} (hP_ne : P ≠ []) (T : List α) {τ : ℕ}
    (hτ : 21 ≤ τ) (h2τ : 2 * ((τ - 1) / 5) ≤ 2 * P.length) :
    let τ' := (τ - 1) / 5
    ∃ P_set : Finset ℕ,
      IsTauPartitioningSet (P ++ P) τ' P_set ∧
      HasPeriodicAvoidance (P ++ P) τ' P_set ∧
      (extendedIPMAnchors (P ++ P) τ' P_set).card ≤ 62 * P.length / τ' + 3 ∧
      (∀ pos, asymmetricStreamingCPM P T τ P_set pos ↔ IsRotationOcc P T pos) ∧
      (asymmetricStreamingMaximal (P ++ P) T τ P_set).2 ≤ Nat.log 2 (2 * P.length) + 2 := by
  have hlen : (P ++ P).length = 2 * P.length := by rw [List.length_append]; omega
  obtain ⟨P_set, hP, havoid, hcard, _, hcalls⟩ :=
    thm_lcs_aux_complexity (P ++ P) T hτ (by omega)
  rw [hlen] at hcard hcalls
  refine ⟨P_set, hP, havoid, by simpa only [show 31 * (2 * P.length) = 62 * P.length by ring] using
    hcard, fun pos => cor_cpm_spec hP_ne hτ hP havoid pos, hcalls⟩

end Corollaries64And65

end Papers.arxiv_2404_17502
