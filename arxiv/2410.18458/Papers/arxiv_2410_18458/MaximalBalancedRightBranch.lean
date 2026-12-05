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

public import Papers.arxiv_2410_18458.MaximalBalancedSufficiency

import PaperLib.Combinatorics.Words.Period
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Maximal Almost Balanced Non-Overlapping Codes: Right-Block Necessity Branch

Formalizes the right-block branch (`y ∈ R`) of the necessity direction `(⇒)` of Proposition 10
(`\label{proposition:maximal_epsilon_balanced}`, L391–L396) of Lidija Stanovnik, Miha Moškon,
and Miha Mraz, *"On maximal almost balanced non-overlapping codes and non-overlapping codes with
restricted run-lengths"* (`arXiv:2410.18458v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_18458.FimmelPartition.maximal_epsBalancedCode_right_branch`:
  given a non-empty chain `B_x` of left blocks whose tail flattenings are not code prefixes of
  `P.epsBalancedCode posSet ε`, no right block `y` can complete `B_x.flatten ++ y` into an
  `ε`-balanced word of length `n` when `P.epsBalancedCode posSet ε` is maximal.

## Source correspondence

Corresponds to `main.tex` (`\label{section:balanced}`, L391–L396):
- `\label{proposition:maximal_epsilon_balanced}` (`(⇒)`, case `y ∈ R`, L391–L396) —
  `FimmelPartition.maximal_epsBalancedCode_right_branch`.
-/

public section

namespace Papers.arxiv_2410_18458

open Finset

/-! ### Necessity (`⇒`): right-block branch (`y ∈ R`) -/

section MaximalNecessityRight

namespace FimmelPartition

private def IsGoodRightPrefixPerm {α : Type*} (Q₀ Q : List (List α)) : Prop :=
  Q.Perm Q₀ ∧ ∀ s < Q.length, ∃ j < Q₀.length, (Q₀.drop j).flatten <+: (Q.drop s).flatten

private lemma isGoodRightPrefixPerm_refl {α : Type*} (Q₀ : List (List α)) :
    IsGoodRightPrefixPerm Q₀ Q₀ :=
  ⟨List.Perm.refl _, fun s hs ↦ ⟨s, hs, List.prefix_rfl⟩⟩

private lemma isGoodRightPrefixPerm_trans {α : Type*} {Q₀ Q₁ Q₂ : List (List α)}
    (h01 : IsGoodRightPrefixPerm Q₀ Q₁) (h12 : IsGoodRightPrefixPerm Q₁ Q₂) :
    IsGoodRightPrefixPerm Q₀ Q₂ := by
  refine ⟨h12.1.trans h01.1, fun s hs ↦ ?_⟩
  obtain ⟨s₁, hs₁, hpref1⟩ := h12.2 s hs
  obtain ⟨j, hj, hpref0⟩ := h01.2 s₁ hs₁
  exact ⟨j, hj, hpref0.trans hpref1⟩

private lemma goodRight_swap_isGood {α : Type*} {Q : List (List α)} {t c : ℕ}
    (ht : t ≤ Q.length) (hc1 : 1 ≤ c) (hct : c + t < Q.length)
    (hpref_eq : Q.take t = (Q.drop c).take t)
    (hS_pref_u : ((Q.drop (c + t)).flatten) <+: Q[t]'(by omega)) :
    let A := Q.take t
    let u := Q[t]'(by omega)
    let M := (Q.take (c + t)).drop (t + 1)
    let S := Q.drop (c + t)
    let Q' := A ++ S ++ M ++ [u]
    IsGoodRightPrefixPerm Q Q' ∧ Q'.length = Q.length ∧ Q'[Q.length - 1]? = some u := by
  intro A u M S Q'
  have hQ_decomp : Q = A ++ [u] ++ M ++ S := by
    have h1 : Q = A ++ Q.drop t := (List.take_append_drop t Q).symm
    have h2 : Q.drop t = [u] ++ (Q.drop (t + 1)) := by
      rw [List.drop_eq_getElem_cons (by omega)]; rfl
    have h3 : Q.drop (t + 1) = M ++ S := by
      have hsp := List.take_append_drop (c + t) Q
      have h4 : Q.drop (t + 1) = (Q.take (c + t) ++ S).drop (t + 1) := by rw [hsp]
      rw [h4, List.drop_append_of_le_length (by simp [List.length_take]; omega)]
    rw [h1, h2, h3]
    simp [List.append_assoc]
  have hperm : Q'.Perm Q := by
    have hp1 : (S ++ M ++ [u]).Perm ([u] ++ M ++ S) := by
      have h1 : (S ++ (M ++ [u])).Perm ((M ++ [u]) ++ S) := List.perm_append_comm
      have h2 : ([u] ++ M).Perm (M ++ [u]) := List.perm_append_comm
      have h1' : (S ++ M ++ [u]).Perm (M ++ [u] ++ S) := by
        simpa [List.append_assoc] using h1
      exact h1'.trans (h2.symm.append_right S)
    rw [hQ_decomp]
    simpa [Q', List.append_assoc] using hp1.append_left A
  have hlen : Q'.length = Q.length := hperm.length_eq
  have hA_len : A.length = t := List.length_take_of_le ht
  have hS_len : S.length = Q.length - (c + t) := List.length_drop
  have hS_pos : 1 ≤ S.length := by omega
  have hM_len : M.length = c - 1 := by simp [M, List.length_drop, List.length_take]; omega
  have hlast : Q'[Q.length - 1]? = some u := by
    have hlen_sub : (A ++ S ++ M).length = Q.length - 1 := by
      have := congrArg List.length hQ_decomp
      simp only [List.length_append, List.length_singleton] at this ⊢
      omega
    have hQ'_eq : Q' = (A ++ S ++ M) ++ [u] := by simp [Q', List.append_assoc]
    rw [hQ'_eq, ← hlen_sub, List.getElem?_append_right le_rfl]
    simp
  refine ⟨⟨hperm, fun s hs ↦ ?_⟩, hlen, hlast⟩
  by_cases hs1 : s < t
  · refine ⟨c + s, by omega, ?_⟩
    have hQ'_drop : Q'.drop s = A.drop s ++ S ++ M ++ [u] := by
      simp only [Q', List.append_assoc]
      rw [List.drop_append_of_le_length (by omega)]
    have hQ_drop : Q.drop (c + s) = A.drop s ++ S := by
      have hc_eq : Q.drop c = A ++ S := by
        have hsp := List.take_append_drop t (Q.drop c)
        rw [← hpref_eq, List.drop_drop, show c + t = c + t by rfl] at hsp
        exact hsp.symm
      rw [← List.drop_drop, hc_eq, List.drop_append_of_le_length (by omega)]
    rw [hQ'_drop, hQ_drop, List.flatten_append, List.flatten_append, List.flatten_append,
      List.flatten_append]
    exact ⟨(M ++ [u]).flatten, by simp [List.flatten_append, List.append_assoc]⟩
  · by_cases hs2 : s < t + S.length
    · refine ⟨c + s, by omega, ?_⟩
      have hQ'_drop : Q'.drop s = S.drop (s - t) ++ M ++ [u] := by
        have h1 : Q' = A ++ (S ++ (M ++ [u])) := by simp [Q', List.append_assoc]
        have hlenA : A.length ≤ s := by rw [hA_len]; omega
        rw [h1, List.drop_append, List.drop_eq_nil_of_le hlenA, List.nil_append,
          List.drop_append_of_le_length (by rw [hA_len]; omega), hA_len, List.append_assoc]
      have hQ_drop : Q.drop (c + s) = S.drop (s - t) := by
        simp only [S]
        rw [List.drop_drop]
        congr 1
        omega
      rw [hQ'_drop, hQ_drop, List.flatten_append, List.flatten_append]
      exact ⟨(M ++ [u]).flatten, by simp [List.flatten_append, List.append_assoc]⟩
    · by_cases hs3 : s < t + S.length + M.length
      · let r := s - t - S.length
        refine ⟨t + 1 + r, by omega, ?_⟩
        have hQ'_drop : Q'.drop s = M.drop r ++ [u] := by
          have h1 : Q' = (A ++ S) ++ (M ++ [u]) := by simp [Q', List.append_assoc]
          have hlenAS : (A ++ S).length ≤ s := by
            simp only [List.length_append, hA_len, hS_len]; omega
          have hlen_rem : (M ++ [u]).drop (s - (A ++ S).length) =
              M.drop (s - (A ++ S).length) ++ [u] :=
            List.drop_append_of_le_length (by
              simp only [List.length_append, hA_len, hS_len]; omega)
          rw [h1, List.drop_append, List.drop_eq_nil_of_le hlenAS, List.nil_append, hlen_rem]
          have hr_eq : s - (A ++ S).length = r := by
            simp only [r, List.length_append, hA_len, hS_len]; omega
          rw [hr_eq]
        have hQ_drop : Q.drop (t + 1 + r) = M.drop r ++ S := by
          have h1 : Q.drop (t + 1) = M ++ S := by
            have hsp := List.take_append_drop (c + t) Q
            have h4 : Q.drop (t + 1) = (Q.take (c + t) ++ S).drop (t + 1) := by rw [hsp]
            rw [h4, List.drop_append_of_le_length (by simp [List.length_take]; omega)]
          rw [← List.drop_drop, h1, List.drop_append_of_le_length (by omega)]
        rw [hQ'_drop, hQ_drop, List.flatten_append, List.flatten_append, List.flatten_singleton]
        rcases hS_pref_u with ⟨t', ht'⟩
        change S.flatten ++ t' = u at ht'
        exact ⟨t', by rw [← ht', List.append_assoc]⟩
      · have hs_eq : s = Q.length - 1 := by omega
        refine ⟨c + t, by omega, ?_⟩
        have hQ'_drop : Q'.drop s = [u] := by
          have hlenASM : (A ++ S ++ M).length = Q.length - 1 := by
            have := congrArg List.length hQ_decomp
            simp only [List.length_append, List.length_singleton] at this ⊢
            omega
          have h1 : Q' = (A ++ S ++ M) ++ [u] := by simp [Q', List.append_assoc]
          rw [h1, hs_eq, ← hlenASM, List.drop_left]
        rw [hQ'_drop, List.flatten_singleton]
        exact hS_pref_u

private lemma getLastD_eq_getLast {α : Type*} {l : List α} (hl : l ≠ []) (d : α) :
    l.getLastD d = l.getLast hl := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    induction t generalizing a with
    | nil => rfl
    | cons b t ih => exact ih b (List.cons_ne_nil b t)

/-- Right-block branch of Proposition 10 (`(⇒)`): if `P.epsBalancedCode posSet ε` is maximal
and `B_x` is a non-empty chain of left blocks whose tail flattenings are not code prefixes,
then no right block `y` can complete `B_x.flatten ++ y` into an `ε`-balanced word of length `n`.
-/
lemma maximal_epsBalancedCode_right_branch {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (P : FimmelPartition α n) {posSet : Finset α} {ε : ℝ}
    (hmax : IsMaximalIn (· ∈ epsBalancedNonOverlappingCodes α posSet n ε)
      (P.epsBalancedCode posSet ε))
    {B_x : List (List α)} (hB_ne : B_x ≠ [])
    (hB_L : ∀ x ∈ B_x, P.IsLeftBlock x)
    (hB_np : ∀ j < B_x.length, ¬ IsCodePrefix (P.epsBalancedCode posSet ε) (B_x.drop j).flatten)
    {y : List α} (hy_R : P.IsRightBlock y)
    (hflat_len : B_x.flatten.length + y.length = n)
    (hbal_w : IsEpsBalanced posSet ε (B_x.flatten ++ y)) : False := by
  classical
  let C := P.epsBalancedCode posSet ε
  let perms := B_x.permutations.toFinset.filter fun Q ↦ IsGoodRightPrefixPerm B_x Q
  have hB_mem : B_x ∈ perms := Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr (List.Perm.refl _)),
      isGoodRightPrefixPerm_refl B_x⟩
  obtain ⟨Q, hQ_mem, hQ_max⟩ := Finset.exists_max_image perms
    (fun Q ↦ (Q.getLastD []).length) ⟨B_x, hB_mem⟩
  rcases Finset.mem_filter.mp hQ_mem with ⟨hQ_perm', hQ_good⟩
  have hQ_perm : Q.Perm B_x := List.mem_permutations.mp (List.mem_toFinset.mp hQ_perm')
  have hQ_len : Q.length = B_x.length := hQ_perm.length_eq
  have hQ_pos : 1 ≤ Q.length := by rw [hQ_len]; exact List.length_pos_of_ne_nil hB_ne
  have hQ_ne : Q ≠ [] := List.ne_nil_of_length_pos hQ_pos
  have hQ_L : ∀ x ∈ Q, P.IsLeftBlock x := fun x hx ↦ hB_L x (hQ_perm.mem_iff.mp hx)
  let w := Q.flatten ++ y
  have hperm_stats := list_flatten_perm_len_posCount (posSet := posSet) hQ_perm
  have hw_len : w.length = n := by
    dsimp only [w]; rw [List.length_append, hperm_stats.1, hflat_len]
  have hQy_len : Q.flatten.length + y.length = n := by
    rw [← hw_len]; dsimp only [w]; rw [List.length_append]
  have hw_bal : IsEpsBalanced posSet ε w := by
    rw [isEpsBalanced_def, hw_len]
    rw [isEpsBalanced_def, List.length_append, hflat_len] at hbal_w
    simpa [w, posCount_append, hperm_stats.2] using hbal_w
  have hw_not_C : w ∉ C := by
    intro hwC
    obtain ⟨j, hj, hpref_j⟩ := hQ_good.2 0 hQ_pos
    rw [List.drop_zero] at hpref_j
    exact hB_np j hj (isCodePrefix_iff.mpr ⟨w, hwC, hpref_j.trans (List.prefix_append _ _)⟩)
  have hC_no : IsNonOverlapping n C := P.epsBalancedCode_isNonOverlapping posSet ε
  have hC_sub : C ⊆ P.code := by
    change P.epsBalancedCode posSet ε ⊆ P.code
    rw [P.epsBalancedCode_eq_filter posSet ε]
    exact Finset.filter_subset _ _
  have hno_pref_suff : ∀ q : List α, q ≠ [] → q.length < n →
      ∀ v ∈ C, q <+: w → q <:+ v → False := by
    intro q hq_ne hq_lt v hv hpref hsuff
    have hv_all : v ∈ P.allWords := P.code_subset_allWords (hC_sub hv)
    have hv_len : v.length = n := P.length_of_mem_code (hC_sub hv)
    rcases le_or_gt q.length Q.flatten.length with hle | hgt
    · have hq_pref_Q : q <+: Q.flatten := by
        rcases hpref with ⟨t, ht⟩
        have h1 := congrArg (List.take q.length) ht
        rw [List.take_left, List.take_append_of_le_length hle] at h1
        exact h1 ▸ List.take_prefix q.length Q.flatten
      exact P.isLeftBlock_prefix_flatten_not_proper_suffix hv_all hQ_L hq_ne
        hq_pref_Q hsuff (by omega)
    · let y₀ := y.take (q.length - Q.flatten.length)
      have hy0_len : y₀.length = q.length - Q.flatten.length := by
        rw [List.length_take_of_le (by omega)]
      have hy0_pos : 0 < y₀.length := by omega
      have hy0_lt_y : y₀.length < y.length := by omega
      have hy0_eq : Q.flatten ++ y₀ = q := by
        rcases hpref with ⟨t, ht⟩
        have h1 := congrArg (List.take q.length) ht
        rw [List.take_left, List.take_append] at h1
        rw [List.take_of_length_le hgt.le] at h1
        exact h1.symm
      have hy0_suff_v : y₀ <:+ v := (hy0_eq ▸ List.suffix_append Q.flatten y₀).trans hsuff
      exact P.no_proper_prefix_eq_proper_suffix y₀ y v (P.isRightBlock_allWords hy_R) hv_all
        (List.ne_nil_of_length_pos hy0_pos) hy0_lt_y (by omega)
        (List.take_prefix _ y) hy0_suff_v
  have hno_suff_pref : ∀ q : List α, q ≠ [] → q.length < n →
      ∀ v ∈ C, q <:+ w → q <+: v → False := by
    intro q hq_ne hq_lt v hv hsuff hpref
    have hv_all : v ∈ P.allWords := P.code_subset_allWords (hC_sub hv)
    have hv_len : v.length = n := P.length_of_mem_code (hC_sub hv)
    rcases lt_trichotomy q.length y.length with hlt | heq | hgt
    · have hq_suff_y : q <:+ y := by
        rcases hsuff with ⟨l, hl⟩
        dsimp only [w] at hl
        have hl_len : l.length = Q.flatten.length + (y.length - q.length) := by
          have := congrArg List.length hl; simp only [List.length_append] at this; omega
        have h1 : (Q.flatten ++ y).drop l.length = q := by rw [← hl, List.drop_left]
        rw [hl_len, ← List.drop_drop, List.drop_left] at h1
        exact h1 ▸ List.drop_suffix (y.length - q.length) y
      exact P.no_proper_prefix_eq_proper_suffix q v y hv_all (P.isRightBlock_allWords hy_R)
        hq_ne (by omega) hlt hpref hq_suff_y
    · have hq_eq_y : q = y := by
        rcases hsuff with ⟨l, hl⟩
        dsimp only [w] at hl
        have hl_len : l.length = Q.flatten.length := by
          have := congrArg List.length hl; simp only [List.length_append] at this; omega
        have h1 : (Q.flatten ++ y).drop l.length = q := by rw [← hl, List.drop_left]
        rw [hl_len, List.drop_left] at h1
        exact h1.symm
      rcases P.isRightBlock_iff.mp hy_R with ⟨iy, hiy⟩
      exact P.right_not_proper_prefix_allWords hiy hv_all (by omega) (hq_eq_y ▸ hpref)
    · let s := q.take (q.length - y.length)
      have hs_len : s.length = q.length - y.length := List.length_take_of_le (by omega)
      have hs_pos : 0 < s.length := by omega
      have hs_eq : s ++ y = q := by
        rcases hsuff with ⟨l, hl⟩
        dsimp only [w] at hl
        have hlen_sum : l.length + q.length = Q.flatten.length + y.length := by
          simpa [List.length_append] using congrArg List.length hl
        have hl_len : l.length = Q.flatten.length + y.length - q.length := by omega
        have h1 : q.drop (q.length - y.length) = y := by
          have h2 : (Q.flatten ++ y).drop (Q.flatten.length + y.length - q.length) = q := by
            rw [← hl, ← hl_len, List.drop_left]
          have h3 := congrArg (List.drop (q.length - y.length)) h2
          rw [List.drop_drop,
            show Q.flatten.length + y.length - q.length + (q.length - y.length) =
              Q.flatten.length by omega, List.drop_left] at h3
          exact h3.symm
        simpa [s, h1] using List.take_append_drop (q.length - y.length) q
      have hs_suff : s <:+ Q.flatten := by
        rcases hsuff with ⟨l, hl⟩
        dsimp only [w] at hl
        exact ⟨l, List.append_cancel_right (by rw [List.append_assoc, hs_eq, hl])⟩
      have hs_pref : s <+: v := (List.take_prefix _ q).trans hpref
      obtain ⟨c, hc, hs_drop⟩ := P.suffix_flatten_prefix_allWords hQ_L hv_all
        (List.ne_nil_of_length_pos hs_pos) hs_suff hs_pref (by omega)
      obtain ⟨j, hj, hpref_j⟩ := hQ_good.2 c hc
      exact hB_np j hj (isCodePrefix_iff.mpr ⟨v, hv, hpref_j.trans (hs_drop ▸ hs_pref)⟩)
  have hins_mem : insert w C ∉ epsBalancedNonOverlappingCodes α posSet n ε := by
    intro hins
    have heq := ((isMaximalIn_def _ _).mp hmax).2 (insert w C) hins (Finset.subset_insert _ _)
    change insert w C = C at heq
    exact hw_not_C (heq ▸ Finset.mem_insert_self w C)
  rw [mem_epsBalancedNonOverlappingCodes_iff, not_and] at hins_mem
  have hno_false : ¬ IsNonOverlapping n (insert w C) :=
    fun hno ↦ hins_mem hno fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hxC
      · exact hw_bal
      · exact P.epsBalancedCode_isEpsBalanced posSet ε x hxC
  rw [isNonOverlapping_iff, not_and] at hno_false
  have hlen_all : ∀ u ∈ insert w C, u.length = n := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huC
    · exact hw_len
    · exact hC_no.length_eq huC
  have hex_ov : ∃ u₁ ∈ insert w C, ∃ u₂ ∈ insert w C, ∃ q : List α,
      q ≠ [] ∧ q.length < u₁.length ∧ q <+: u₁ ∧ q <:+ u₂ := by
    by_contra hnone
    apply hno_false hlen_all
    intro u₁ hu₁ u₂ hu₂ q hq_ne hq_lt hq_pref hq_suff
    exact hnone ⟨u₁, hu₁, u₂, hu₂, q, hq_ne, hq_lt, hq_pref, hq_suff⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, q, hq_ne, hq_lt, hq_pref, hq_suff⟩ := hex_ov
  have hq_ltn : q.length < n := by rwa [hlen_all u₁ hu₁] at hq_lt
  rcases Finset.mem_insert.mp hu₁ with rfl | hu₁C <;>
    rcases Finset.mem_insert.mp hu₂ with rfl | hu₂C
  · rcases lt_trichotomy q.length y.length with hlt | heq | hgt
    · rcases le_or_gt q.length Q.flatten.length with hle | hgtQ
      · have hq_prefQ : q <+: Q.flatten := by
          rcases hq_pref with ⟨t, ht⟩
          dsimp only [w] at ht
          have h1 := congrArg (List.take q.length) ht
          rw [List.take_left, List.take_append_of_le_length hle] at h1
          exact h1 ▸ List.take_prefix q.length Q.flatten
        have hq_suffy : q <:+ y := by
          rcases hq_suff with ⟨l, hl⟩
          dsimp only [w] at hl
          have hl_len : l.length = Q.flatten.length + (y.length - q.length) := by
            have := congrArg List.length hl; simp only [List.length_append] at this; omega
          have h1 : (Q.flatten ++ y).drop l.length = q := by rw [← hl, List.drop_left]
          rw [hl_len, ← List.drop_drop, List.drop_left] at h1
          exact h1 ▸ List.drop_suffix (y.length - q.length) y
        exact P.isLeftBlock_prefix_flatten_not_proper_suffix (P.isRightBlock_allWords hy_R)
          hQ_L hq_ne hq_prefQ hq_suffy hlt
      · let y₀ := y.take (q.length - Q.flatten.length)
        have hy0_pos : 0 < y₀.length := by
          rw [List.length_take_of_le (by omega)]; omega
        have hy0_lt : y₀.length < y.length := by
          rw [List.length_take_of_le (by omega)]; omega
        have hy0_eq : Q.flatten ++ y₀ = q := by
          rcases hq_pref with ⟨t, ht⟩
          dsimp only [w] at ht
          have h1 := congrArg (List.take q.length) ht
          rw [List.take_left, List.take_append] at h1
          rw [List.take_of_length_le hgtQ.le] at h1
          exact h1.symm
        have hq_suffy : q <:+ y := by
          rcases hq_suff with ⟨l, hl⟩
          dsimp only [w] at hl
          have hl_len : l.length = Q.flatten.length + (y.length - q.length) := by
            have := congrArg List.length hl; simp only [List.length_append] at this; omega
          have h1 : (Q.flatten ++ y).drop l.length = q := by rw [← hl, List.drop_left]
          rw [hl_len, ← List.drop_drop, List.drop_left] at h1
          exact h1 ▸ List.drop_suffix (y.length - q.length) y
        have hy0_suffy : y₀ <:+ y := (hy0_eq ▸ List.suffix_append Q.flatten y₀).trans hq_suffy
        exact P.no_proper_prefix_eq_proper_suffix y₀ y y (P.isRightBlock_allWords hy_R)
          (P.isRightBlock_allWords hy_R) (List.ne_nil_of_length_pos hy0_pos) hy0_lt hy0_lt
          (List.take_prefix _ y) hy0_suffy
    · have hq_eq_y : q = y := by
        rcases hq_suff with ⟨l, hl⟩
        dsimp only [w] at hl
        have hl_len : l.length = Q.flatten.length := by
          have := congrArg List.length hl; simp only [List.length_append] at this; omega
        have h1 : (Q.flatten ++ y).drop l.length = q := by rw [← hl, List.drop_left]
        rw [hl_len, List.drop_left] at h1
        exact h1.symm
      rw [hq_eq_y] at hq_pref
      rcases le_or_gt y.length Q.flatten.length with hle | hgtQ
      · have hy_prefQ : y <+: Q.flatten := by
          rcases hq_pref with ⟨t, ht⟩
          dsimp only [w] at ht
          have h1 := congrArg (List.take y.length) ht
          rw [List.take_left, List.take_append_of_le_length hle] at h1
          exact h1 ▸ List.take_prefix y.length Q.flatten
        exact P.not_rightBlock_prefix_leftBlocks hy_R hQ_L hy_prefQ
      · rcases hq_pref with ⟨t, ht⟩
        dsimp only [w] at ht
        have hy0_pos : 0 < (y.drop Q.flatten.length).length := by
          rw [List.length_drop]; omega
        have hy0_lt : (y.drop Q.flatten.length).length < y.length := by
          have hQ_pos_len : 0 < Q.flatten.length := by
            have h1 := P.isLeftBlock_pos (hQ_L _ (List.head_mem hQ_ne))
            rw [← List.cons_head_tail hQ_ne, List.flatten_cons, List.length_append]; omega
          rw [List.length_drop]; omega
        have hy0_pref : y.drop Q.flatten.length <+: y := by
          have h1 := congrArg (List.drop Q.flatten.length) ht
          rw [List.drop_left, List.drop_append_of_le_length hgtQ.le] at h1
          exact ⟨t, h1⟩
        exact P.no_proper_prefix_eq_proper_suffix (y.drop Q.flatten.length) y y
          (P.isRightBlock_allWords hy_R) (P.isRightBlock_allWords hy_R)
          (List.ne_nil_of_length_pos hy0_pos) hy0_lt hy0_lt hy0_pref
          (List.drop_suffix Q.flatten.length y)
    · let s := q.take (q.length - y.length)
      have hs_len : s.length = q.length - y.length := List.length_take_of_le (by omega)
      have hs_pos : 0 < s.length := by omega
      have hs_lt_Q : s.length < Q.flatten.length := by
        dsimp only [w] at hq_lt; rw [List.length_append] at hq_lt; omega
      have hs_eq : s ++ y = q := by
        rcases hq_suff with ⟨l, hl⟩
        dsimp only [w] at hl
        have hlen_sum : l.length + q.length = Q.flatten.length + y.length := by
          simpa [List.length_append] using congrArg List.length hl
        have hl_len : l.length = Q.flatten.length + y.length - q.length := by omega
        have h1 : q.drop (q.length - y.length) = y := by
          have h2 : (Q.flatten ++ y).drop (Q.flatten.length + y.length - q.length) = q := by
            rw [← hl, ← hl_len, List.drop_left]
          have h3 := congrArg (List.drop (q.length - y.length)) h2
          rw [List.drop_drop,
            show Q.flatten.length + y.length - q.length + (q.length - y.length) =
              Q.flatten.length by omega, List.drop_left] at h3
          exact h3.symm
        simpa [s, h1] using List.take_append_drop (q.length - y.length) q
      have hs_suff : s <:+ Q.flatten := by
        rcases hq_suff with ⟨l, hl⟩
        dsimp only [w] at hl
        exact ⟨l, List.append_cancel_right (by rw [List.append_assoc, hs_eq, hl])⟩
      have hs_pref : s <+: Q.flatten := by
        have h1 : s <+: w := (List.take_prefix (q.length - y.length) q).trans hq_pref
        rcases h1 with ⟨t, ht⟩
        dsimp only [w] at ht
        have h2 := congrArg (List.take s.length) ht
        rw [List.take_left, List.take_append_of_le_length hs_lt_Q.le] at h2
        exact h2 ▸ List.take_prefix s.length Q.flatten
      obtain ⟨c, hc1, hc_lt, hs_drop⟩ := P.isProperBifix_flatten_isLeftBlock hQ_L
        ⟨List.ne_nil_of_length_pos hs_pos, hs_lt_Q, hs_pref, hs_suff⟩
      have hcy_pref : (Q.drop c).flatten ++ y <+: Q.flatten ++ y := by
        rw [← hs_drop, hs_eq]; exact hq_pref
      let MSet : Finset ℕ := (Finset.Icc 0 (Q.length - 1 - c)).filter fun t ↦
        t = Q.length - 1 - c ∨ Q[c + t]? ≠ Q[t]?
      have hmax_mem : Q.length - 1 - c ∈ MSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, Or.inl rfl⟩
      let t := MSet.min' ⟨Q.length - 1 - c, hmax_mem⟩
      have ht_mem := MSet.min'_mem ⟨Q.length - 1 - c, hmax_mem⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at ht_mem
      have ht_le : t ≤ Q.length - 1 - c := ht_mem.1.2
      have hct_lt : c + t < Q.length := by omega
      have ht_lt : t < Q.length := by omega
      have hpref_eq : Q.take t = (Q.drop c).take t := by
        refine List.ext_getElem (by simp [List.length_take]; omega) fun i hi₁ hi₂ ↦ ?_
        have hi_lt : i < t := by simp [List.length_take] at hi₁; omega
        have hi_not : i ∉ MSet := fun hm ↦ by have := Finset.min'_le MSet i hm; omega
        have hneq : ¬ (i = Q.length - 1 - c ∨ Q[c + i]? ≠ Q[i]?) := fun hor ↦
          hi_not (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, hor⟩)
        have hopt_eq : Q[c + i]? = Q[i]? := by_contra fun hne ↦ hneq (Or.inr hne)
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
          Option.some.injEq] at hopt_eq
        rw [List.getElem_take, List.getElem_take, List.getElem_drop]
        exact hopt_eq.symm
      have hdrop_pref : (Q.drop (c + t)).flatten ++ y <+: (Q.drop t).flatten ++ y := by
        have hL_drop : (Q.drop c).flatten = (Q.take t).flatten ++ (Q.drop (c + t)).flatten := by
          rw [hpref_eq, ← List.drop_drop, ← List.flatten_append, List.take_append_drop]
        have hR_drop : Q.flatten = (Q.take t).flatten ++ (Q.drop t).flatten := by
          rw [← List.flatten_append, List.take_append_drop]
        rw [hL_drop, hR_drop, List.append_assoc, List.append_assoc] at hcy_pref
        exact List.prefix_append_right_inj _ |>.mp hcy_pref
      let u := Q[t]
      let v := Q[c + t]
      let M_mid := (Q.take (c + t)).drop (t + 1)
      let S := Q.drop (c + t)
      have hu_L : P.IsLeftBlock u := hQ_L u (List.getElem_mem ht_lt)
      have hv_L : P.IsLeftBlock v := hQ_L v (List.getElem_mem hct_lt)
      have hQ_drop_t : (Q.drop t).flatten = u ++ M_mid.flatten ++ S.flatten := by
        have h1 : Q.drop t = [u] ++ M_mid ++ S := by
          have h2 : Q.drop (t + 1) = M_mid ++ S := by
            have hsp := List.take_append_drop (c + t) Q
            have h4 : Q.drop (t + 1) = (Q.take (c + t) ++ S).drop (t + 1) := by rw [hsp]
            rw [h4, List.drop_append_of_le_length (by simp [List.length_take]; omega)]
          rw [List.drop_eq_getElem_cons ht_lt, h2, List.append_assoc, List.singleton_append]
        rw [h1, List.flatten_append, List.flatten_append, List.flatten_singleton]
      have hS_head : S = [v] ++ S.tail := by
        dsimp only [S, v]; rw [List.drop_eq_getElem_cons hct_lt]; rfl
      have hS_ne : S ≠ [] := by rw [hS_head]; simp
      have hswap_cont : S.flatten ++ y <+: u → False := fun hS_pref ↦ by
        have hS_pref_u : S.flatten <+: u := (List.prefix_append S.flatten y).trans hS_pref
        obtain ⟨hgood', hlen', hlast'⟩ :=
          goodRight_swap_isGood (by omega) hc1 hct_lt hpref_eq hS_pref_u
        let Q' := Q.take t ++ S ++ M_mid ++ [u]
        have hQ'_mem : Q' ∈ perms := Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr (hgood'.1.trans hQ_perm)),
            isGoodRightPrefixPerm_trans hQ_good hgood'⟩
        change Q'.length = Q.length at hlen'
        have hQ'_last : Q'.getLastD [] = u := by
          have hQ'_ne : Q' ≠ [] := by simp [Q']
          have h1 : Q'.getLast hQ'_ne = Q'[Q'.length - 1] := List.getLast_eq_getElem hQ'_ne
          have h2 : Q'[Q'.length - 1]? = some (Q'.getLast hQ'_ne) := by
            rw [h1]; exact List.getElem?_eq_getElem (by omega)
          have hlen_sub : Q'.length - 1 = Q.length - 1 := by omega
          rw [hlen_sub, hlast', Option.some.injEq] at h2
          rw [getLastD_eq_getLast hQ'_ne, ← h2]
        have hQ_last : Q.getLastD [] = Q[Q.length - 1] := by
          rw [getLastD_eq_getLast hQ_ne, List.getLast_eq_getElem hQ_ne]
        have hle_last := hQ_max Q' hQ'_mem
        rw [hQ'_last, hQ_last] at hle_last
        have hlast_in_S : Q[Q.length - 1] ∈ S := by
          have : Q[Q.length - 1] = S[Q.length - 1 - (c + t)]'(by simp [S]; omega) := by
            simp [S, List.getElem_drop]; congr 1; omega
          rw [this]; exact List.getElem_mem _
        have hlast_le_S : Q[Q.length - 1].length ≤ S.flatten.length := by
          obtain ⟨idx, hidx, heq_el⟩ := List.mem_iff_getElem.mp hlast_in_S
          have hsp := List.take_append_drop idx S
          have h1 : S.flatten = (S.take idx).flatten ++ S[idx] ++ (S.drop (idx + 1)).flatten := by
            conv_lhs => rw [← hsp, List.drop_eq_getElem_cons hidx]
            rw [List.flatten_append, List.flatten_cons, List.append_assoc]
          rw [h1, heq_el, List.length_append, List.length_append]
          omega
        have hy_pos : 0 < y.length := P.isRightBlock_pos hy_R
        have hS_len_le : S.flatten.length + y.length ≤ u.length := by
          simpa [List.length_append] using List.IsPrefix.length_le hS_pref
        omega
      by_cases ht_last : t = Q.length - 1 - c
      · have hS_eq : S = [v] := by
          have hS_len1 : S.length = 1 := by simp only [S, List.length_drop]; omega
          have hS_tail0 : S.tail = [] :=
            List.eq_nil_of_length_eq_zero (by rw [List.length_tail, hS_len1])
          rw [hS_head, hS_tail0, List.append_nil]
        change S.flatten ++ y <+: (Q.drop t).flatten ++ y at hdrop_pref
        rw [hQ_drop_t, hS_eq, List.flatten_singleton,
          List.append_assoc (u ++ M_mid.flatten) v y,
          List.append_assoc u M_mid.flatten (v ++ y)] at hdrop_pref
        rcases lt_trichotomy u.length (v.length + y.length) with hlt | heq | hgt
        · rcases lt_trichotomy u.length v.length with hlt_v | heq_v | hgt_v
          · have hu_pref_v : u <+: v := by
              rcases hdrop_pref with ⟨r, hr⟩
              have h1 := congrArg (List.take u.length) hr
              rw [List.take_left,
                List.take_append_of_le_length (by rw [List.length_append]; omega),
                List.take_append_of_le_length hlt_v.le] at h1
              exact h1 ▸ List.take_prefix u.length v
            have hv_drop : v.drop u.length <+: M_mid.flatten ++ (v ++ y) := by
              rcases hdrop_pref with ⟨r, hr⟩
              have h1 := congrArg (List.drop u.length) hr
              rw [List.drop_left,
                List.drop_append_of_le_length (by rw [List.length_append]; omega),
                List.drop_append_of_le_length hlt_v.le, List.append_assoc] at h1
              exact ⟨y ++ r, h1⟩
            have hv_drop_L : v.drop u.length <+: (M_mid ++ [v]).flatten := by
              rcases hv_drop with ⟨r', hr'⟩
              have h1 := congrArg (List.take (v.drop u.length).length) hr'
              rw [List.take_left, ← List.append_assoc M_mid.flatten v y,
                List.take_append_of_le_length
                  (by simp only [List.length_append, List.length_drop]; omega)] at h1
              rw [List.flatten_append, List.flatten_singleton]
              exact h1 ▸ List.take_prefix (v.drop u.length).length (M_mid.flatten ++ v)
            exact P.drop_isLeftBlock_prefix_flatten_false hv_L (P.isLeftBlock_pos hu_L) hlt_v
              (fun b hb ↦ by
                rcases List.mem_append.mp hb with hm | hv_s
                · exact hQ_L b (List.mem_of_mem_take (List.mem_of_mem_drop hm))
                · rw [List.mem_singleton] at hv_s; exact hv_s ▸ hv_L) hv_drop_L
          · have hu_eq_v : u = v := by
              rcases hdrop_pref with ⟨r, hr⟩
              have h1 := congrArg (List.take u.length) hr
              rw [List.take_left,
                List.take_append_of_le_length (by rw [List.length_append]; omega),
                heq_v, List.take_append_of_le_length le_rfl, List.take_length] at h1
              exact h1.symm
            have hy_pref : y <+: M_mid.flatten ++ (v ++ y) := by
              rcases hdrop_pref with ⟨r, hr⟩
              rw [hu_eq_v, List.append_assoc v y r] at hr
              exact ⟨r, List.append_cancel_left hr⟩
            let L_rem := M_mid ++ [v]
            have hL_rem_L : ∀ b ∈ L_rem, P.IsLeftBlock b := fun b hb ↦ by
              rcases List.mem_append.mp hb with hm | hv_s
              · exact hQ_L b (List.mem_of_mem_take (List.mem_of_mem_drop hm))
              · rw [List.mem_singleton] at hv_s; exact hv_s ▸ hv_L
            have hL_rem_fl : L_rem.flatten = M_mid.flatten ++ v := by simp [L_rem]
            rcases le_or_gt y.length L_rem.flatten.length with hle_y | hgt_y
            · have hy_prefL : y <+: L_rem.flatten := by
                rcases hy_pref with ⟨r, hr⟩
                have h1 := congrArg (List.take y.length) hr
                rw [List.take_left, ← List.append_assoc M_mid.flatten v y, ← hL_rem_fl,
                  List.take_append_of_le_length hle_y] at h1
                exact h1 ▸ List.take_prefix y.length L_rem.flatten
              exact P.not_rightBlock_prefix_leftBlocks hy_R hL_rem_L hy_prefL
            · have hy_drop_pref : y.drop L_rem.flatten.length <+: y := by
                rcases hy_pref with ⟨r, hr⟩
                have h1 := congrArg (List.drop L_rem.flatten.length) hr
                rw [← List.append_assoc M_mid.flatten v y, ← hL_rem_fl, List.drop_left,
                  List.drop_append_of_le_length hgt_y.le] at h1
                exact ⟨r, h1⟩
              have hpos_d : 0 < (y.drop L_rem.flatten.length).length := by
                rw [List.length_drop]; omega
              have hlt_d : (y.drop L_rem.flatten.length).length < y.length := by
                have := P.isLeftBlock_pos hv_L
                rw [List.length_drop, hL_rem_fl, List.length_append]
                omega
              exact P.no_proper_prefix_eq_proper_suffix (y.drop L_rem.flatten.length) y y
                (P.isRightBlock_allWords hy_R) (P.isRightBlock_allWords hy_R)
                (List.ne_nil_of_length_pos hpos_d) hlt_d hlt_d hy_drop_pref
                (List.drop_suffix _ y)
          · have hu_pref_vy : u <+: v ++ y := by
              rcases hdrop_pref with ⟨r, hr⟩
              have h1 := congrArg (List.take u.length) hr
              rw [List.take_left,
                List.take_append_of_le_length (by rw [List.length_append]; omega)] at h1
              exact h1 ▸ List.take_prefix u.length (v ++ y)
            have hudrop_pref : u.drop v.length <+: y := by
              rcases hu_pref_vy with ⟨r, hr⟩
              have h1 := congrArg (List.drop v.length) hr
              rw [List.drop_left, List.drop_append_of_le_length hgt_v.le] at h1
              exact ⟨r, h1⟩
            have hpos_d : 0 < (u.drop v.length).length := by rw [List.length_drop]; omega
            have hlt_y : (u.drop v.length).length < y.length := by rw [List.length_drop]; omega
            have hlt_u : (u.drop v.length).length < u.length := by
              have := P.isLeftBlock_pos hv_L; rw [List.length_drop]; omega
            exact P.no_proper_prefix_eq_proper_suffix (u.drop v.length) y u
              (P.isRightBlock_allWords hy_R) (P.isLeftBlock_allWords hu_L)
              (List.ne_nil_of_length_pos hpos_d) hlt_y hlt_u hudrop_pref (List.drop_suffix _ u)
        · have hvy_pref : v ++ y <+: u := by
            rcases hdrop_pref with ⟨r, hr⟩
            have h1 := congrArg (List.take u.length) hr
            rw [List.take_left, heq,
              show v.length + y.length = (v ++ y).length by rw [List.length_append],
              List.take_append_of_le_length le_rfl, List.take_length] at h1
            exact h1 ▸ List.prefix_rfl
          exact hswap_cont (by rw [hS_eq, List.flatten_singleton]; exact hvy_pref)
        · have hvy_pref : v ++ y <+: u := by
            rcases hdrop_pref with ⟨r, hr⟩
            have h1 := congrArg (List.take (v ++ y).length) hr
            rw [List.take_append_of_le_length le_rfl, List.take_length,
              List.take_append_of_le_length (by rw [List.length_append]; omega)] at h1
            exact h1 ▸ List.take_prefix (v ++ y).length u
          exact hswap_cont (by rw [hS_eq, List.flatten_singleton]; exact hvy_pref)
      · have hv_ne_u : Q[c + t] ≠ Q[t] := by
          have hopt := (ht_mem.2).resolve_left ht_last
          intro heq_el
          apply hopt
          rw [List.getElem?_eq_getElem hct_lt, List.getElem?_eq_getElem ht_lt, heq_el]
        have hS_len2 : 2 ≤ S.length := by simp only [S, List.length_drop]; omega
        change S.flatten ++ y <+: (Q.drop t).flatten ++ y at hdrop_pref
        rw [hQ_drop_t, List.append_assoc (u ++ M_mid.flatten) S.flatten y,
          List.append_assoc u M_mid.flatten (S.flatten ++ y)] at hdrop_pref
        rcases le_or_gt (S.flatten.length + y.length) u.length with hle_vy | hgt_vy
        · have hSy_pref : S.flatten ++ y <+: u := by
            rcases hdrop_pref with ⟨r, hr⟩
            have h1 := congrArg (List.take (S.flatten ++ y).length) hr
            rw [List.take_append_of_le_length le_rfl, List.take_length,
              List.take_append_of_le_length (by rw [List.length_append]; exact hle_vy)] at h1
            exact h1 ▸ List.take_prefix (S.flatten ++ y).length u
          exact hswap_cont hSy_pref
        · have hS_fl_eq : S.flatten = v ++ S.tail.flatten := by
            conv_lhs => rw [hS_head]
            rw [List.flatten_append, List.flatten_singleton]
          have hS_tail_ne : S.tail ≠ [] := by
            have htl_len : S.tail.length = S.length - 1 := List.length_tail
            exact List.ne_nil_of_length_pos (by omega)
          have hS_tail_pos : 0 < S.tail.flatten.length := by
            have h1 := P.isLeftBlock_pos (hQ_L _ (List.mem_of_mem_drop
              (List.mem_of_mem_tail (List.head_mem hS_tail_ne))))
            rw [← List.cons_head_tail hS_tail_ne, List.flatten_cons, List.length_append]
            omega
          rcases lt_trichotomy u.length S.flatten.length with hlt_S | heq_S | hgt_S
          · rcases lt_trichotomy u.length v.length with hlt_v | heq_v | hgt_v
            · have hv_drop : v.drop u.length <+: (M_mid ++ S).flatten := by
                rcases hdrop_pref with ⟨r, hr⟩
                have h1 := congrArg (List.drop u.length) hr
                have h2 : ((S.flatten ++ y) ++ r).drop u.length =
                    v.drop u.length ++ (S.tail.flatten ++ y ++ r) := by
                  rw [hS_fl_eq, List.append_assoc v S.tail.flatten y,
                    List.append_assoc v (S.tail.flatten ++ y) r,
                    List.drop_append_of_le_length hlt_v.le]
                rw [List.drop_left, h2] at h1
                have h3 := congrArg (List.take (v.drop u.length).length) h1
                rw [List.take_left, ← List.append_assoc M_mid.flatten S.flatten y,
                  List.take_append_of_le_length
                    (by rw [List.length_append, List.length_drop, hS_fl_eq, List.length_append]
                        omega),
                  ← List.flatten_append] at h3
                exact h3 ▸ List.take_prefix _ (M_mid ++ S).flatten
              exact P.drop_isLeftBlock_prefix_flatten_false hv_L (P.isLeftBlock_pos hu_L) hlt_v
                (fun b hb ↦ by
                  rcases List.mem_append.mp hb with hm | hs
                  · exact hQ_L b (List.mem_of_mem_take (List.mem_of_mem_drop hm))
                  · exact hQ_L b (List.mem_of_mem_drop hs)) hv_drop
            · have hu_eq_v : u = v := by
                rcases hdrop_pref with ⟨r, hr⟩
                have h1 := congrArg (List.take u.length) hr
                rw [List.take_left,
                  List.take_append_of_le_length (by rw [List.length_append]; omega),
                  List.take_append_of_le_length hlt_S.le,
                  hS_fl_eq, heq_v, List.take_append_of_le_length le_rfl, List.take_length] at h1
                exact h1.symm
              exact hv_ne_u hu_eq_v.symm
            · have hudrop_pref : u.drop v.length <+: S.tail.flatten := by
                rcases hdrop_pref with ⟨r, hr⟩
                have hu_pref_S : u <+: S.flatten := by
                  have h1 := congrArg (List.take u.length) hr
                  rw [List.take_left,
                    List.take_append_of_le_length (by rw [List.length_append]; omega),
                    List.take_append_of_le_length hlt_S.le] at h1
                  exact h1 ▸ List.take_prefix u.length S.flatten
                rcases hu_pref_S with ⟨r', hr'⟩
                rw [hS_fl_eq] at hr'
                have h1 := congrArg (List.drop v.length) hr'
                rw [List.drop_left, List.drop_append_of_le_length hgt_v.le] at h1
                exact ⟨r', h1⟩
              exact P.drop_isLeftBlock_prefix_flatten_false hu_L (P.isLeftBlock_pos hv_L) hgt_v
                (fun b hb ↦ hQ_L b (List.mem_of_mem_drop (List.mem_of_mem_tail hb))) hudrop_pref
          · have hu_eq_S : u = S.flatten := by
              rcases hdrop_pref with ⟨r, hr⟩
              have h1 := congrArg (List.take u.length) hr
              rw [List.take_left,
                List.take_append_of_le_length (by rw [List.length_append]; omega),
                heq_S, List.take_append_of_le_length le_rfl, List.take_length] at h1
              exact h1.symm
            have hv_lt_u : v.length < u.length := by
              rw [hu_eq_S, hS_fl_eq, List.length_append]; omega
            have hudrop_pref : u.drop v.length <+: S.tail.flatten := by
              rw [hu_eq_S, hS_fl_eq, List.drop_left]
            exact P.drop_isLeftBlock_prefix_flatten_false hu_L (P.isLeftBlock_pos hv_L) hv_lt_u
              (fun b hb ↦ hQ_L b (List.mem_of_mem_drop (List.mem_of_mem_tail hb))) hudrop_pref
          · have hudrop_pref : u.drop S.flatten.length <+: y := by
              rcases hdrop_pref with ⟨r, hr⟩
              have hu_pref_Sy : u <+: S.flatten ++ y := by
                have h1 := congrArg (List.take u.length) hr
                rw [List.take_left,
                  List.take_append_of_le_length (by rw [List.length_append]; omega)] at h1
                exact h1 ▸ List.take_prefix u.length (S.flatten ++ y)
              rcases hu_pref_Sy with ⟨r', hr'⟩
              have h1 := congrArg (List.drop S.flatten.length) hr'
              rw [List.drop_left, List.drop_append_of_le_length hgt_S.le] at h1
              exact ⟨r', h1⟩
            have hpos_d : 0 < (u.drop S.flatten.length).length := by
              rw [List.length_drop]; omega
            have hlt_y : (u.drop S.flatten.length).length < y.length := by
              rw [List.length_drop]; omega
            have hS_pos_len : 0 < S.flatten.length := by
              have := P.isLeftBlock_pos hv_L
              rw [hS_fl_eq, List.length_append]
              omega
            have hlt_u : (u.drop S.flatten.length).length < u.length := by
              rw [List.length_drop]; omega
            exact P.no_proper_prefix_eq_proper_suffix (u.drop S.flatten.length) y u
              (P.isRightBlock_allWords hy_R) (P.isLeftBlock_allWords hu_L)
              (List.ne_nil_of_length_pos hpos_d) hlt_y hlt_u hudrop_pref
              (List.drop_suffix S.flatten.length u)
  · exact hno_pref_suff q hq_ne hq_ltn u₂ hu₂C hq_pref hq_suff
  · exact hno_suff_pref q hq_ne hq_ltn u₁ hu₁C hq_suff hq_pref
  · exact (isNonOverlapping_iff.mp hC_no).2 u₁ hu₁C u₂ hu₂C q hq_ne hq_lt hq_pref hq_suff

end FimmelPartition

end MaximalNecessityRight

end Papers.arxiv_2410_18458
