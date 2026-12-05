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

public import Papers.arxiv_2410_18458.MaximalBalancedRightBranch

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximal Almost Balanced Non-Overlapping Codes: Left-Block Chain Lemma

Formalizes the non-constant left-block chain contradiction (`leftChain_nonconst_contradiction`)
used in the left-block necessity branch (`y ∈ L`) of Proposition 10
(`\label{proposition:maximal_epsilon_balanced}`, L397–L398) of Lidija Stanovnik, Miha Moškon, and
Miha Mraz, *"On maximal almost balanced non-overlapping codes and non-overlapping codes with
restricted run-lengths"* (`arXiv:2410.18458v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_18458.FimmelPartition.leftChain_nonconst_contradiction`:
  shows that when `P.epsBalancedCode posSet ε` is maximal, no `ε`-balanced concatenation of at
  least two non-constant left blocks can avoid having every nontrivial suffix as a code-prefix.

## Source correspondence

Corresponds to `main.tex` (`\label{section:balanced}`, L397–L398):
- `\label{proposition:maximal_epsilon_balanced}` (`(⇒)`, case `y ∈ L`, L397–L398) —
  `FimmelPartition.leftChain_nonconst_contradiction`.
-/

public section

namespace Papers.arxiv_2410_18458

open Finset

/-! ### Position-sum score and periodic permutation helpers -/

section LeftChainHelpers

private def sumPos {β : Type*} [DecidableEq β] (x : β) (L : List β) : ℕ :=
  ∑ i ∈ Finset.range L.length, if L[i]? = some x then i else 0

private lemma sumPos_le {β : Type*} [DecidableEq β] (x : β) (L : List β) :
    sumPos x L ≤ L.length * (L.length - 1) := by
  calc sumPos x L
      ≤ ∑ _i ∈ Finset.range L.length, (L.length - 1) := Finset.sum_le_sum fun i hi ↦ by
          rw [Finset.mem_range] at hi
          split_ifs <;> omega
    _ = L.length * (L.length - 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private lemma count_eq_sum_range {β : Type*} [DecidableEq β] [BEq β] [LawfulBEq β]
    (x : β) (L : List β) :
    L.count x = ∑ i ∈ Finset.range L.length, if L[i]? = some x then 1 else 0 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Nat.add_comm t.length 1, Finset.sum_range_add, Finset.sum_range_one]
    simp only [List.count_cons, List.getElem?_cons_zero, Option.some.injEq]
    have hshift :
        (∑ i ∈ Finset.range t.length, if (a :: t)[1 + i]? = some x then 1 else 0) =
          ∑ i ∈ Finset.range t.length, if t[i]? = some x then 1 else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm 1 i]; simp
    rw [hshift, ← ih]
    by_cases hax : a = x
    · subst hax; simp [Nat.add_comm]
    · have hbeq : (a == x) = false := beq_false_of_ne hax
      simp [hax, hbeq]

private lemma sumPos_append {β : Type*} [DecidableEq β] [BEq β] [LawfulBEq β]
    (x : β) (A B : List β) :
    sumPos x (A ++ B) = sumPos x A + B.count x * A.length + sumPos x B := by
  simp only [sumPos, List.length_append, Finset.sum_range_add]
  have hleft :
      (∑ i ∈ Finset.range A.length, if (A ++ B)[i]? = some x then i else 0) =
        ∑ i ∈ Finset.range A.length, if A[i]? = some x then i else 0 :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_range] at hi
      rw [List.getElem?_append_left hi]
  have hright :
      (∑ i ∈ Finset.range B.length, if (A ++ B)[A.length + i]? = some x then A.length + i else 0) =
        B.count x * A.length + ∑ i ∈ Finset.range B.length, if B[i]? = some x then i else 0 := by
    have h1 :
        (∑ i ∈ Finset.range B.length,
            if (A ++ B)[A.length + i]? = some x then A.length + i else 0) =
          ∑ i ∈ Finset.range B.length,
            ((if B[i]? = some x then A.length else 0) + (if B[i]? = some x then i else 0)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [List.getElem?_append_right (Nat.le_add_right A.length i), Nat.add_sub_cancel_left]
      split_ifs <;> omega
    rw [h1, Finset.sum_add_distrib, count_eq_sum_range, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [hleft, hright, add_assoc]

private lemma sumPos_swap_lt {β : Type*} [DecidableEq β] [BEq β] [LawfulBEq β]
    {x : β} {U B W Z : List β}
    (h : W.count x * B.length < B.count x * W.length) :
    sumPos x (U ++ B ++ W ++ Z) < sumPos x (U ++ W ++ B ++ Z) := by
  have heq :
      sumPos x (U ++ B ++ W ++ Z) + B.count x * W.length =
        sumPos x (U ++ W ++ B ++ Z) + W.count x * B.length := by
    simp only [sumPos_append, List.length_append]
    ring
  omega

private def IsGoodLeftPerm {β : Type*} (L₀ Q : List (List β)) : Prop :=
  Q.Perm L₀ ∧ ∀ s, 1 ≤ s → s < Q.length →
    ∃ j, 1 ≤ j ∧ j < L₀.length ∧ (L₀.drop j).flatten <+: (Q.drop s).flatten

private lemma isGoodLeftPerm_refl {β : Type*} (L₀ : List (List β)) : IsGoodLeftPerm L₀ L₀ :=
  ⟨List.Perm.refl _, fun s hs1 hslt ↦ ⟨s, hs1, hslt, List.prefix_rfl⟩⟩

private lemma isGoodLeftPerm_trans {β : Type*} {L₀ L₁ L₂ : List (List β)}
    (h01 : IsGoodLeftPerm L₀ L₁) (h12 : IsGoodLeftPerm L₁ L₂) : IsGoodLeftPerm L₀ L₂ := by
  refine ⟨h12.1.trans h01.1, fun s hs1 hslt ↦ ?_⟩
  obtain ⟨s₁, hs₁1, hs₁lt, hpref1⟩ := h12.2 s hs1 hslt
  obtain ⟨j, hj1, hjlt, hpref0⟩ := h01.2 s₁ hs₁1 hs₁lt
  exact ⟨j, hj1, hjlt, hpref0.trans hpref1⟩

private lemma getLastD_eq_getLast' {β : Type*} {l : List β} (hl : l ≠ []) (d : β) :
    l.getLastD d = l.getLast hl := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    induction t generalizing a with
    | nil => rfl
    | cons b t ih => exact ih b (List.cons_ne_nil b t)

private lemma getLastD_append_singleton {β : Type*} (pref : List β) (x d : β) :
    (pref ++ [x]).getLastD d = x := by
  have hne : pref ++ [x] ≠ [] := by simp
  rw [getLastD_eq_getLast' hne, List.getLast_concat]

private lemma sumPos_move_to_end_lt {β : Type*} [DecidableEq β] [BEq β] [LawfulBEq β]
    {x b : β} {U T : List β} (hb : b ∈ T) (hbx : b ≠ x) :
    sumPos x (U ++ [x] ++ T) < sumPos x (U ++ T ++ [x]) := by
  have hcnt_lt : T.count x < T.length := by
    by_contra hge
    have hle_cnt : T.count x ≤ T.length := List.count_le_length
    have heq_cnt : T.count x = T.length := by omega
    exact hbx (List.count_eq_length.mp heq_cnt b hb).symm
  have h1 : U ++ [x] ++ T = U ++ [x] ++ T ++ [] := by simp
  have h2 : U ++ T ++ [x] = U ++ T ++ [x] ++ [] := by simp
  rw [h1, h2]
  refine sumPos_swap_lt ?_
  have hcntx : ([x] : List β).count x = 1 := by simp
  rw [hcntx, List.length_singleton, Nat.mul_one, Nat.one_mul]
  exact hcnt_lt

private lemma goodLeft_swap_isGood {β : Type*} {Q : List (List β)} {t c : ℕ}
    (hc1 : 1 ≤ c) (hct : c + t < Q.length)
    (hpref_eq : Q.take t = (Q.drop c).take t)
    (hS_pref_u : (Q.drop (c + t)).flatten <+: Q[t]'(by omega)) :
    let A := Q.take t
    let u := Q[t]'(by omega)
    let M := (Q.take (c + t)).drop (t + 1)
    let S := Q.drop (c + t)
    let Q' := A ++ S ++ M ++ [u]
    IsGoodLeftPerm Q Q' ∧ Q'.length = Q.length ∧ Q'[Q.length - 1]? = some u := by
  intro A u M S Q'
  have ht : t ≤ Q.length := by omega
  have hQ_decomp : Q = A ++ [u] ++ M ++ S := by
    have h1 : Q = A ++ Q.drop t := (List.take_append_drop t Q).symm
    have h2 : Q.drop t = [u] ++ Q.drop (t + 1) := by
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
  refine ⟨⟨hperm, fun s hs1 hslt ↦ ?_⟩, hlen, hlast⟩
  by_cases hs1' : s < t
  · refine ⟨c + s, by omega, by omega, ?_⟩
    have hQ'_drop : Q'.drop s = A.drop s ++ S ++ M ++ [u] := by
      simp only [Q', List.append_assoc]
      rw [List.drop_append_of_le_length (by omega)]
    have hQ_drop : Q.drop (c + s) = A.drop s ++ S := by
      have hc_eq : Q.drop c = A ++ S := by
        have hsp := List.take_append_drop t (Q.drop c)
        rw [← hpref_eq, List.drop_drop] at hsp
        exact hsp.symm
      rw [← List.drop_drop, hc_eq, List.drop_append_of_le_length (by omega)]
    rw [hQ'_drop, hQ_drop, List.flatten_append, List.flatten_append, List.flatten_append,
      List.flatten_append]
    exact ⟨(M ++ [u]).flatten, by simp [List.flatten_append, List.append_assoc]⟩
  · by_cases hs2 : s < t + S.length
    · refine ⟨c + s, by omega, by omega, ?_⟩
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
        refine ⟨t + 1 + r, by omega, by omega, ?_⟩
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
        refine ⟨c + t, by omega, by omega, ?_⟩
        have hQ'_drop : Q'.drop s = [u] := by
          have hlenASM : (A ++ S ++ M).length = Q.length - 1 := by
            have := congrArg List.length hQ_decomp
            simp only [List.length_append, List.length_singleton] at this ⊢
            omega
          have h1 : Q' = (A ++ S ++ M) ++ [u] := by simp [Q', List.append_assoc]
          rw [h1, hs_eq, ← hlenASM, List.drop_left]
        rw [hQ'_drop, List.flatten_singleton]
        exact hS_pref_u

private lemma getElem_periodic_of_shift_eq {β : Type*} {Q : List β} {c : ℕ}
    (hc1 : 1 ≤ c) (hclt : c < Q.length) (hper : ∀ i, i < Q.length - c → Q[c + i]? = Q[i]?) :
    ∀ i (hi : i < Q.length), Q[i] = Q[i % c]'(Nat.lt_of_lt_of_le (Nat.mod_lt i hc1) hclt.le) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hic : i < c
    · simp only [Nat.mod_eq_of_lt hic]
    · have hsub : i - c < Q.length - c := by omega
      have h1 := hper (i - c) hsub
      rw [show c + (i - c) = i by omega, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem (by omega), Option.some.injEq] at h1
      have hmod : (i - c) % c = i % c := by
        have h2 := (Nat.add_mod_left c (i - c)).symm
        rwa [show c + (i - c) = i by omega] at h2
      have ih_val := ih (i - c) (by omega) (by omega)
      simp only [hmod] at ih_val
      exact h1.trans ih_val

private lemma drop_sub_mod_eq_take_mod {β : Type*} {Q : List β} {c : ℕ}
    (hc1 : 1 ≤ c) (hclt : c < Q.length)
    (hper : ∀ i, i < Q.length - c → Q[c + i]? = Q[i]?) :
    Q.drop (Q.length - Q.length % c) = Q.take (Q.length % c) := by
  let r := Q.length % c
  have hr_lt : r < c := Nat.mod_lt Q.length hc1
  have hdiv_pos : 1 ≤ Q.length / c := Nat.div_pos hclt.le hc1
  have hQ_eq : Q.length = c * (Q.length / c) + r := (Nat.div_add_mod Q.length c).symm
  have hper' := getElem_periodic_of_shift_eq hc1 hclt hper
  refine List.ext_getElem (by simp [List.length_drop, List.length_take]; omega)
      fun k hk₁ hk₂ ↦ ?_
  have hk_r : k < r := by simp [List.length_take] at hk₂; omega
  rw [List.getElem_drop, List.getElem_take]
  have hmod1 : (Q.length - r + k) % c = k := by
    have heq_mul : Q.length - r + k = c * (Q.length / c) + k := by omega
    rw [heq_mul, Nat.mul_add_mod, Nat.mod_eq_of_lt (hk_r.trans hr_lt)]
  have h1 := hper' (Q.length - r + k) (by omega)
  simp only [hmod1] at h1
  exact h1

end LeftChainHelpers

/-! ### Left-chain contradiction in `FimmelPartition` -/

section MaximalLeftChain

namespace FimmelPartition

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (P : FimmelPartition α n)

private lemma leftBlocks_flatten_not_mem_code {Q : List (List α)} (hQ2 : 2 ≤ Q.length)
    (hQ_L : ∀ x ∈ Q, P.IsLeftBlock x) (hQ_len : Q.flatten.length = n) :
    Q.flatten ∉ P.code := by
  intro hmem
  rcases P.mem_code_iff.mp hmem with ⟨a, ha, hmul⟩
  rcases mem_wordMul.mp hmul with ⟨l, hl, r, hr, hlr⟩
  have hQ_ne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hQ_tail_ne : Q.tail ≠ [] := by
    have : Q.tail.length = Q.length - 1 := List.length_tail
    exact List.ne_nil_of_length_pos (by omega)
  let h := Q.head hQ_ne
  have hh_L : P.IsLeftBlock h := hQ_L h (List.head_mem hQ_ne)
  have htail_L : ∀ x ∈ Q.tail, P.IsLeftBlock x := fun x hx ↦ hQ_L x (List.mem_of_mem_tail hx)
  have hQ_split : Q.flatten = h ++ Q.tail.flatten := by
    conv_lhs => rw [← List.cons_head_tail hQ_ne, List.flatten_cons]
  have hlr_eq : h ++ Q.tail.flatten = l ++ r := hQ_split ▸ hlr.symm
  have htail_pos : 0 < Q.tail.flatten.length := by
    have hp := P.isLeftBlock_pos (htail_L _ (List.head_mem hQ_tail_ne))
    rw [← List.cons_head_tail hQ_tail_ne, List.flatten_cons, List.length_append]
    omega
  have hl_pos : 0 < l.length := P.isLeftBlock_pos (P.isLeftBlock_iff.mpr ⟨a, hl⟩)
  have hr_pos : 0 < r.length := P.isRightBlock_pos (P.isRightBlock_iff.mpr ⟨n - a, hr⟩)
  have hlr_len : l.length + r.length = n := by
    have h1 := congrArg List.length hlr
    rw [List.length_append] at h1
    omega
  have hQ_len_sum : h.length + Q.tail.flatten.length = n := by
    have h1 := congrArg List.length hQ_split
    rw [List.length_append] at h1
    omega
  rcases lt_trichotomy h.length l.length with hlt | heq | hgt
  · have hpref : h <+: l := by
      have h1 := congrArg (List.take h.length) hlr_eq
      rw [List.take_left, List.take_append_of_le_length hlt.le] at h1
      exact h1 ▸ List.take_prefix h.length l
    obtain ⟨r₀, hr₀, hr₀_pref⟩ :=
      P.drop_prefix_of_leftBlock hh_L (P.isLeftBlock_iff.mpr ⟨a, hl⟩) hpref hlt
    have hdrop_eq : l.drop h.length ++ r = Q.tail.flatten := by
      have h1 := congrArg (List.drop h.length) hlr_eq
      rw [List.drop_left, List.drop_append_of_le_length hlt.le] at h1
      exact h1.symm
    have hr₀_tail : r₀ <+: Q.tail.flatten :=
      hr₀_pref.trans ⟨r, hdrop_eq⟩
    exact P.not_rightBlock_prefix_leftBlocks hr₀ htail_L hr₀_tail
  · have htail_r : Q.tail.flatten = r := by
      have h1 := congrArg (List.drop h.length) hlr_eq
      rw [List.drop_left, heq, List.drop_left] at h1
      exact h1
    exact P.not_rightBlock_prefix_leftBlocks (P.isRightBlock_iff.mpr ⟨n - a, hr⟩) htail_L
      (htail_r ▸ List.prefix_rfl)
  · have hdrop_pref : h.drop l.length <+: r := by
      have h1 := congrArg (List.drop l.length) hlr_eq.symm
      rw [List.drop_left, List.drop_append_of_le_length hgt.le] at h1
      have h2 := congrArg (List.take (h.drop l.length).length) h1
      rw [List.take_left] at h2
      exact h2 ▸ List.take_prefix (h.drop l.length).length r
    have hpos_d : 0 < (h.drop l.length).length := by rw [List.length_drop]; omega
    have hlt_r : (h.drop l.length).length < r.length := by rw [List.length_drop]; omega
    have hlt_h : (h.drop l.length).length < h.length := by rw [List.length_drop]; omega
    exact P.no_proper_prefix_eq_proper_suffix (h.drop l.length) r h
      (P.right_mem_allWords' hr) (P.isLeftBlock_allWords hh_L)
      (List.ne_nil_of_length_pos hpos_d) hlt_r hlt_h hdrop_pref (List.drop_suffix l.length h)

private lemma leftChain_isPeriodic_of_max {L₀ Q : List (List α)}
    (hQ_perm : Q.Perm L₀) (hQ_good : IsGoodLeftPerm L₀ Q)
    (hQ_L : ∀ x ∈ Q, P.IsLeftBlock x)
    (hlast_max : ∀ Q' : List (List α), Q'.Perm L₀ → IsGoodLeftPerm L₀ Q' →
      (Q'.getLastD []).length ≤ (Q.getLastD []).length)
    {c : ℕ} (hc1 : 1 ≤ c) (hc_lt : c < Q.length)
    (hc_pref : (Q.drop c).flatten <+: Q.flatten) :
    ∀ i, i < Q.length - c → Q[c + i]? = Q[i]? := by
  have hQ_ne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  by_contra hnot
  push Not at hnot
  let MSet : Finset ℕ := (Finset.range (Q.length - c)).filter fun t ↦ Q[c + t]? ≠ Q[t]?
  have hM_ne : MSet.Nonempty := by
    rcases hnot with ⟨t₀, ht₀_lt, ht₀_ne⟩
    exact ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht₀_lt, ht₀_ne⟩⟩
  let t := MSet.min' hM_ne
  have ht_mem := MSet.min'_mem hM_ne
  rw [Finset.mem_filter, Finset.mem_range] at ht_mem
  have ht_lt' : t < Q.length - c := ht_mem.1
  have ht_ne : Q[c + t]? ≠ Q[t]? := ht_mem.2
  have hct_lt : c + t < Q.length := by omega
  have ht_lt : t < Q.length := by omega
  have hpref_eq : Q.take t = (Q.drop c).take t := by
    refine List.ext_getElem (by simp [List.length_take]; omega) fun i hi₁ hi₂ ↦ ?_
    have hi_lt : i < t := by simp [List.length_take] at hi₁; omega
    have hi_not : i ∉ MSet := fun hm ↦ by have := Finset.min'_le MSet i hm; omega
    rw [Finset.mem_filter, Finset.mem_range] at hi_not
    have heq_opt : Q[c + i]? = Q[i]? := by_contra fun hne ↦ hi_not ⟨by omega, hne⟩
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      Option.some.injEq] at heq_opt
    rw [List.getElem_take, List.getElem_take, List.getElem_drop]
    exact heq_opt.symm
  have hdrop_pref : (Q.drop (c + t)).flatten <+: (Q.drop t).flatten := by
    have hL_drop : (Q.drop c).flatten = (Q.take t).flatten ++ (Q.drop (c + t)).flatten := by
      rw [hpref_eq, ← List.drop_drop, ← List.flatten_append, List.take_append_drop]
    have hR_drop : Q.flatten = (Q.take t).flatten ++ (Q.drop t).flatten := by
      rw [← List.flatten_append, List.take_append_drop]
    rw [hL_drop, hR_drop] at hc_pref
    exact (List.prefix_append_right_inj _).mp hc_pref
  let u := Q[t]
  let v := Q[c + t]
  let M_mid := (Q.take (c + t)).drop (t + 1)
  let S := Q.drop (c + t)
  have hu_L : P.IsLeftBlock u := hQ_L u (List.getElem_mem ht_lt)
  have hv_L : P.IsLeftBlock v := hQ_L v (List.getElem_mem hct_lt)
  have hv_ne_u : v ≠ u := fun heq ↦ ht_ne (by
    rw [List.getElem?_eq_getElem hct_lt, List.getElem?_eq_getElem ht_lt]; exact congrArg some heq)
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
  change S.flatten <+: (Q.drop t).flatten at hdrop_pref
  rw [hQ_drop_t, List.append_assoc u M_mid.flatten S.flatten] at hdrop_pref
  rcases le_or_gt S.flatten.length u.length with hle_Su | hgt_Su
  · have hS_pref_u : S.flatten <+: u := by
      rcases hdrop_pref with ⟨r, hr⟩
      have h1 := congrArg (List.take S.flatten.length) hr
      rw [List.take_left, List.take_append_of_le_length hle_Su] at h1
      exact h1 ▸ List.take_prefix S.flatten.length u
    obtain ⟨hgood', hlen', hlast'⟩ := goodLeft_swap_isGood hc1 hct_lt hpref_eq hS_pref_u
    let Q' := Q.take t ++ S ++ M_mid ++ [u]
    change Q'.length = Q.length at hlen'
    have hQ'_last : Q'.getLastD [] = u := by
      have hQ'_ne : Q' ≠ [] := by simp [Q']
      have h1 : Q'.getLast hQ'_ne = Q'[Q'.length - 1] := List.getLast_eq_getElem hQ'_ne
      have h2 : Q'[Q'.length - 1]? = some (Q'.getLast hQ'_ne) := by
        rw [h1]; exact List.getElem?_eq_getElem (by omega)
      have hlen_sub : Q'.length - 1 = Q.length - 1 := by omega
      rw [hlen_sub, hlast', Option.some.injEq] at h2
      rw [getLastD_eq_getLast' hQ'_ne, ← h2]
    have hQ_last : Q.getLastD [] = Q[Q.length - 1] := by
      rw [getLastD_eq_getLast' hQ_ne, List.getLast_eq_getElem hQ_ne]
    have hle_last := hlast_max Q' (hgood'.1.trans hQ_perm) (isGoodLeftPerm_trans hQ_good hgood')
    rw [hQ'_last, hQ_last] at hle_last
    have hlast_in_S : Q[Q.length - 1] ∈ S := by
      have : Q[Q.length - 1] = S[Q.length - 1 - (c + t)]'(by simp [S]; omega) := by
        simp [S, List.getElem_drop]; congr 1; omega
      rw [this]; exact List.getElem_mem _
    rcases eq_or_lt_of_le (show 1 ≤ S.length by simp [S]; omega) with hS1 | hS2
    · have hS_eq : S = [v] := by
        have htl : S.tail = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_tail, ← hS1])
        rw [hS_head, htl, List.append_nil]
      have hct_last : c + t = Q.length - 1 := by simp only [S, List.length_drop] at hS1; omega
      have hlast_eq_v : Q[Q.length - 1] = v := by
        dsimp only [v]; congr 1; exact hct_last.symm
      have hv_pref_u : v <+: u := by rwa [hS_eq, List.flatten_singleton] at hS_pref_u
      have hv_eq_u : v = u := List.IsPrefix.eq_of_length hv_pref_u
        (le_antisymm (List.IsPrefix.length_le hv_pref_u) (hlast_eq_v ▸ hle_last))
      exact hv_ne_u hv_eq_u
    · have hlast_lt_S : Q[Q.length - 1].length < S.flatten.length := by
        obtain ⟨idx, hidx, heq_el⟩ := List.mem_iff_getElem.mp hlast_in_S
        have hsp := List.take_append_drop idx S
        have h1 : S.flatten = (S.take idx).flatten ++ S[idx] ++ (S.drop (idx + 1)).flatten := by
          conv_lhs => rw [← hsp, List.drop_eq_getElem_cons hidx]
          rw [List.flatten_append, List.flatten_cons, List.append_assoc]
        have hother_pos :
            0 < (S.take idx).flatten.length + (S.drop (idx + 1)).flatten.length := by
          by_cases hidx0 : idx = 0
          · have hd_ne : S.drop 1 ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
            have hpos := P.isLeftBlock_pos (hQ_L _ (List.mem_of_mem_drop
              (List.mem_of_mem_drop (List.head_mem hd_ne))))
            rw [hidx0, ← List.cons_head_tail hd_ne, List.flatten_cons, List.length_append]
            omega
          · have ht_ne : S.take idx ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
            have hpos := P.isLeftBlock_pos (hQ_L _ (List.mem_of_mem_drop
              (List.mem_of_mem_take (List.head_mem ht_ne))))
            rw [← List.cons_head_tail ht_ne, List.flatten_cons, List.length_append]
            omega
        rw [h1, heq_el, List.length_append, List.length_append]
        omega
      have hS_len_u : S.flatten.length ≤ u.length := List.IsPrefix.length_le hS_pref_u
      omega
  · have hS_fl_eq : S.flatten = v ++ S.tail.flatten := by
      conv_lhs => rw [hS_head]
      rw [List.flatten_append, List.flatten_singleton]
    rcases lt_trichotomy u.length v.length with hlt_v | heq_v | hgt_v
    · have hv_drop : v.drop u.length <+: (M_mid ++ S).flatten := by
        rcases hdrop_pref with ⟨r, hr⟩
        have h1 := congrArg (List.drop u.length) hr
        rw [List.drop_left, hS_fl_eq, List.append_assoc v S.tail.flatten r,
          List.drop_append_of_le_length hlt_v.le] at h1
        have h3 := congrArg (List.take (v.drop u.length).length) h1
        rw [List.take_left, ← hS_fl_eq, ← List.flatten_append] at h3
        exact h3 ▸ List.take_prefix _ (M_mid ++ S).flatten
      exact P.drop_isLeftBlock_prefix_flatten_false hv_L (P.isLeftBlock_pos hu_L) hlt_v
        (fun b hb ↦ by
          rcases List.mem_append.mp hb with hm | hs
          · exact hQ_L b (List.mem_of_mem_take (List.mem_of_mem_drop hm))
          · exact hQ_L b (List.mem_of_mem_drop hs)) hv_drop
    · have hu_eq_v : u = v := by
        rcases hdrop_pref with ⟨r, hr⟩
        have h1 := congrArg (List.take u.length) hr
        rw [List.take_left, List.take_append_of_le_length hgt_Su.le,
          hS_fl_eq, heq_v, List.take_append_of_le_length le_rfl, List.take_length] at h1
        exact h1.symm
      exact hv_ne_u hu_eq_v.symm
    · have hudrop_pref : u.drop v.length <+: S.tail.flatten := by
        rcases hdrop_pref with ⟨r, hr⟩
        have hu_pref_S : u <+: S.flatten := by
          have h1 := congrArg (List.take u.length) hr
          rw [List.take_left, List.take_append_of_le_length hgt_Su.le] at h1
          exact h1 ▸ List.take_prefix u.length S.flatten
        rcases hu_pref_S with ⟨r', hr'⟩
        rw [hS_fl_eq] at hr'
        have h1 := congrArg (List.drop v.length) hr'
        rw [List.drop_left, List.drop_append_of_le_length hgt_v.le] at h1
        exact ⟨r', h1⟩
      exact P.drop_isLeftBlock_prefix_flatten_false hu_L (P.isLeftBlock_pos hv_L) hgt_v
        (fun b hb ↦ hQ_L b (List.mem_of_mem_drop (List.mem_of_mem_tail hb))) hudrop_pref

omit [Fintype α] in
private lemma leftChain_periodic_q0_absurd {L₀ Q : List (List α)}
    (hQ_perm : Q.Perm L₀) (hQ_good : IsGoodLeftPerm L₀ Q) (hQ_len2 : 2 ≤ Q.length)
    (hsum_max : ∀ Q' : List (List α), Q'.Perm L₀ → IsGoodLeftPerm L₀ Q' →
      Q'.getLastD [] = Q.getLastD [] → sumPos (Q.getLastD []) Q' ≤ sumPos (Q.getLastD []) Q)
    (hnonconst_Q : ∃ b ∈ Q, b ≠ Q.getLastD [])
    (hq0_x : Q[0]'(by omega) = Q.getLastD []) : False := by
  have hQ_ne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  let x := Q.getLastD []
  let Q' := Q.tail ++ [x]
  have hQ_cons : Q = [x] ++ Q.tail := by
    conv_lhs =>
      rw [← List.cons_head_tail hQ_ne, List.head_eq_getElem hQ_ne, hq0_x, ← List.singleton_append]
  have hperm' : Q'.Perm L₀ := by
    have hp : Q'.Perm Q := by
      rw [hQ_cons]
      simp [Q']
    exact hp.trans hQ_perm
  have hgood' : IsGoodLeftPerm L₀ Q' := isGoodLeftPerm_trans hQ_good ⟨by
      rw [hQ_cons]; exact (List.perm_append_comm : ([x] ++ Q.tail).Perm (Q.tail ++ [x])).symm,
    fun s hs1 hslt ↦ by
      have hlen' : Q'.length = Q.length := by simp [Q', List.length_tail]; omega
      by_cases hlast_s : s = Q.length - 1
      · refine ⟨Q.length - 1, by omega, by omega, ?_⟩
        have hx_eq : x = Q[Q.length - 1] := by
          rw [show x = Q.getLastD [] by rfl, getLastD_eq_getLast' hQ_ne,
            List.getLast_eq_getElem hQ_ne]
        have h1 : Q'.drop (Q.length - 1) = [x] := by
          have htl_len : Q.tail.length = Q.length - 1 := List.length_tail
          simp [Q', htl_len]
        have h2 : Q.drop (Q.length - 1) = [x] := by
          rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega), ← hx_eq]
        rw [hlast_s, h1, h2]
      · refine ⟨s + 1, by omega, by omega, ?_⟩
        have h1 : Q'.drop s = Q.tail.drop s ++ [x] := by
          simp only [Q']; rw [List.drop_append_of_le_length (by simp [List.length_tail]; omega)]
        have h2 : Q.drop (s + 1) = Q.tail.drop s := by rw [← List.drop_tail]
        rw [h1, h2, List.flatten_append, List.flatten_singleton]
        exact List.prefix_append _ _⟩
  have hQ'_last : Q'.getLastD [] = x := getLastD_append_singleton Q.tail x []
  obtain ⟨b, hbQ, hbx⟩ := hnonconst_Q
  have hb_tail : b ∈ Q.tail := by
    rw [hQ_cons, List.mem_append, List.mem_singleton] at hbQ
    exact hbQ.resolve_left hbx
  have hlt_sum : sumPos x Q < sumPos x Q' := by
    have h1 : Q = [] ++ [x] ++ Q.tail := by simpa using hQ_cons
    have h2 : Q' = [] ++ Q.tail ++ [x] := by simp [Q']
    rw [h1, h2]
    exact sumPos_move_to_end_lt hb_tail hbx
  exact absurd (hsum_max Q' hperm' hgood' hQ'_last) (not_le_of_gt hlt_sum)

omit [Fintype α] in
private lemma leftChain_periodic_short_absurd {L₀ Q : List (List α)}
    (hQ_perm : Q.Perm L₀) (hQ_good : IsGoodLeftPerm L₀ Q) (hQ_len2 : 2 ≤ Q.length)
    (hsum_max : ∀ Q' : List (List α), Q'.Perm L₀ → IsGoodLeftPerm L₀ Q' →
      Q'.getLastD [] = Q.getLastD [] → sumPos (Q.getLastD []) Q' ≤ sumPos (Q.getLastD []) Q)
    {c : ℕ} (hc1 : 1 ≤ c) (hc_lt : c < Q.length) (h2c : Q.length < 2 * c)
    (hper : ∀ i, i < Q.length - c → Q[c + i]? = Q[i]?)
    (hq0_x : Q[0]'(by omega) ≠ Q.getLastD []) : False := by
  have hQ_ne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  let x := Q.getLastD []
  have hx_eq : x = Q[Q.length - 1] := by
    rw [show x = Q.getLastD [] by rfl, getLastD_eq_getLast' hQ_ne, List.getLast_eq_getElem hQ_ne]
  let A := Q.take (Q.length - c)
  let M := (Q.take c).drop (Q.length - c)
  have hA_len : A.length = Q.length - c := List.length_take_of_le (by omega)
  have hM_len : M.length = 2 * c - Q.length := by
    simp [M, List.length_drop, List.length_take]; omega
  have hQ_drop_c : Q.drop c = A := by
    refine List.ext_getElem (by simp [List.length_drop, hA_len]) fun i hi₁ hi₂ ↦ ?_
    have hi_lt : i < Q.length - c := by simp [List.length_drop] at hi₁; omega
    rw [List.getElem_drop, List.getElem_take]
    have h1 := hper i hi_lt
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      Option.some.injEq] at h1
    exact h1
  have hQ_decomp : Q = A ++ M ++ A := by
    have h1 : Q.take c = A ++ M := by
      have := List.take_append_drop (Q.length - c) (Q.take c)
      rw [List.take_take, min_eq_left (by omega)] at this
      exact this.symm
    rw [← List.take_append_drop c Q, h1, hQ_drop_c, List.append_assoc]
  have hA_ne : A ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hM_ne : M ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hA_last : A.getLast hA_ne = x := by
    rw [List.getLast_eq_getElem hA_ne, List.getElem_take, hx_eq]
    have h1 := hper (Q.length - c - 1) (by omega)
    rw [show c + (Q.length - c - 1) = Q.length - 1 by omega,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      Option.some.injEq] at h1
    have hmod_len : Q.length - c - 1 = A.length - 1 := by omega
    have hidx1 : Q[Q.length - c - 1]'(by omega) = Q[A.length - 1]'(by omega) := by congr 1
    exact hidx1.symm.trans h1.symm
  by_cases hM0_x : M[0]'(by omega) = x
  · let Q' := A ++ M.tail ++ A ++ [x]
    have hM_cons : M = [x] ++ M.tail := by
      conv_lhs =>
        rw [← List.cons_head_tail hM_ne, List.head_eq_getElem hM_ne, hM0_x, ← List.singleton_append]
    have hQ_eq' : Q = A ++ [x] ++ M.tail ++ A := by
      rw [hQ_decomp, hM_cons]; simp [List.append_assoc]
    have hperm' : Q'.Perm L₀ := by
      have hp : Q'.Perm Q := by
        rw [hQ_eq']
        have hp1 : ([x] ++ (M.tail ++ A)).Perm ((M.tail ++ A) ++ [x]) := List.perm_append_comm
        simpa [Q', List.append_assoc] using (hp1.append_left A).symm
      exact hp.trans hQ_perm
    have hgood' : IsGoodLeftPerm L₀ Q' := isGoodLeftPerm_trans hQ_good ⟨by
        rw [hQ_eq']
        have hp1 : ([x] ++ (M.tail ++ A)).Perm ((M.tail ++ A) ++ [x]) := List.perm_append_comm
        simpa [Q', List.append_assoc] using (hp1.append_left A).symm,
      fun s hs1 hslt ↦ by
        have hlen' : Q'.length = Q.length := by
          simp [Q', List.length_tail, hA_len, hM_len]; omega
        have htl : M.tail.length = M.length - 1 := List.length_tail
        by_cases hsA : s < A.length
        · refine ⟨c + s, by omega, by omega, ?_⟩
          have h1 : Q'.drop s = A.drop s ++ M.tail ++ A ++ [x] := by
            simp only [Q', List.append_assoc]; rw [List.drop_append_of_le_length hsA.le]
          have h2 : Q.drop (c + s) = A.drop s := by rw [← List.drop_drop, hQ_drop_c]
          rw [h1, h2, List.flatten_append, List.flatten_append, List.flatten_append]
          exact ⟨(M.tail ++ A ++ [x]).flatten, by simp [List.flatten_append, List.append_assoc]⟩
        · by_cases hsM : s < A.length + M.tail.length
          · refine ⟨s + 1, by omega, by omega, ?_⟩
            have h1 : Q'.drop s = M.tail.drop (s - A.length) ++ A ++ [x] := by
              have hq1 : Q' = A ++ (M.tail ++ (A ++ [x])) := by simp [Q', List.append_assoc]
              rw [hq1, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
                List.drop_append_of_le_length (by omega), List.append_assoc]
            have h2 : Q.drop (s + 1) = M.tail.drop (s - A.length) ++ A := by
              have hq1 : Q = (A ++ [x]) ++ (M.tail ++ A) := by
                rw [hQ_eq']; simp [List.append_assoc]
              rw [hq1, List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
              simp only [List.length_append, List.length_singleton]
              rw [show s + 1 - (A.length + 1) = s - A.length by omega,
                List.drop_append_of_le_length (by omega)]
            rw [h1, h2]
            simp only [List.flatten_append, List.flatten_singleton]
            exact List.prefix_append _ _
          · by_cases hlast_s : s = Q.length - 1
            · refine ⟨Q.length - 1, by omega, by omega, ?_⟩
              have h1 : Q'.drop (Q.length - 1) = [x] := by
                have hq1 : Q' = (A ++ M.tail ++ A) ++ [x] := rfl
                rw [hq1, List.drop_append_of_le_length (by
                  simp [List.length_append, hA_len, hM_len, htl]; omega)]
                simp [List.length_append, hA_len, hM_len, htl]
                omega
              have h2 : Q.drop (Q.length - 1) = [x] := by
                rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega),
                  ← hx_eq]
              rw [hlast_s, h1, h2]
            · let r := s - (A.length + M.tail.length)
              refine ⟨c + r, by omega, by omega, ?_⟩
              have h1 : Q'.drop s = A.drop r ++ [x] := by
                have hq1 : Q' = (A ++ M.tail) ++ (A ++ [x]) := by simp [Q', List.append_assoc]
                rw [hq1, List.drop_append,
                  List.drop_eq_nil_of_le (by simp [List.length_append]; omega), List.nil_append,
                  List.length_append, List.drop_append_of_le_length (by omega)]
              have h2 : Q.drop (c + r) = A.drop r := by rw [← List.drop_drop, hQ_drop_c]
              rw [h1, h2, List.flatten_append, List.flatten_singleton]
              exact List.prefix_append _ _⟩
    have hQ'_last : Q'.getLastD [] = x := getLastD_append_singleton (A ++ M.tail ++ A) x []
    have ha0_mem : Q[0]'(by omega) ∈ M.tail ++ A := by
      apply List.mem_append_right
      have h0_eq : A[0]'(by omega) = Q[0]'(by omega) := List.getElem_take
      rw [← h0_eq]
      exact List.getElem_mem _
    have hlt_sum : sumPos x Q < sumPos x Q' := by
      have h1 : Q = A ++ [x] ++ (M.tail ++ A) := by simpa [List.append_assoc] using hQ_eq'
      have h2 : Q' = A ++ (M.tail ++ A) ++ [x] := by simp [Q', List.append_assoc]
      rw [h1, h2]
      exact sumPos_move_to_end_lt ha0_mem hq0_x
    exact absurd (hsum_max Q' hperm' hgood' hQ'_last) (not_le_of_gt hlt_sum)
  · let m0 := M[0]'(by omega)
    let Q' := [m0] ++ A ++ M.tail ++ A
    have hM_cons : M = [m0] ++ M.tail := by
      conv_lhs =>
        rw [← List.cons_head_tail hM_ne, List.head_eq_getElem hM_ne, ← List.singleton_append]
    have hQ_eq' : Q = A ++ [m0] ++ M.tail ++ A := by
      rw [hQ_decomp, hM_cons]; simp [List.append_assoc]
    have hperm' : Q'.Perm L₀ := by
      have hp : Q'.Perm Q := by
        rw [hQ_eq']
        have hp1 : ([m0] ++ A).Perm (A ++ [m0]) := List.perm_append_comm
        simpa [Q', List.append_assoc] using hp1.append_right (M.tail ++ A)
      exact hp.trans hQ_perm
    have hgood' : IsGoodLeftPerm L₀ Q' := isGoodLeftPerm_trans hQ_good ⟨by
        rw [hQ_eq']
        have hp1 : ([m0] ++ A).Perm (A ++ [m0]) := List.perm_append_comm
        simpa [Q', List.append_assoc] using hp1.append_right (M.tail ++ A),
      fun s hs1 hslt ↦ by
        have hlen' : Q'.length = Q.length := by
          simp [Q', List.length_tail, hA_len, hM_len]; omega
        by_cases hsA : s < 1 + A.length
        · refine ⟨c + (s - 1), by omega, by omega, ?_⟩
          have h1 : Q'.drop s = A.drop (s - 1) ++ M.tail ++ A := by
            have hq1 : Q' = [m0] ++ (A ++ (M.tail ++ A)) := by simp [Q', List.append_assoc]
            rw [hq1, List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
            simp only [List.length_singleton]
            rw [List.drop_append_of_le_length (by omega), List.append_assoc]
          have h2 : Q.drop (c + (s - 1)) = A.drop (s - 1) := by rw [← List.drop_drop, hQ_drop_c]
          rw [h1, h2, List.flatten_append, List.flatten_append]
          exact ⟨(M.tail ++ A).flatten, by simp [List.flatten_append, List.append_assoc]⟩
        · refine ⟨s, hs1, by omega, ?_⟩
          have h1 : Q'.drop s = Q.drop s := by
            have hq1 : Q' = ([m0] ++ A) ++ (M.tail ++ A) := by simp [Q', List.append_assoc]
            have hq0 : Q = (A ++ [m0]) ++ (M.tail ++ A) := by
              rw [hQ_eq']; simp [List.append_assoc]
            have hlen1 : ([m0] ++ A).length = 1 + A.length := by
              rw [List.length_append, List.length_singleton]
            have hlen2 : (A ++ [m0]).length = 1 + A.length := by
              rw [List.length_append, List.length_singleton, Nat.add_comm]
            have hs1' : ([m0] ++ A).length ≤ s := by rw [hlen1]; omega
            have hs2' : (A ++ [m0]).length ≤ s := by rw [hlen2]; omega
            conv_lhs =>
              rw [hq1, List.drop_append, List.drop_eq_nil_of_le hs1', List.nil_append, hlen1]
            conv_rhs =>
              rw [hq0, List.drop_append, List.drop_eq_nil_of_le hs2', List.nil_append, hlen2]
          rw [h1]⟩
    have hQ'_last : Q'.getLastD [] = x := by
      have hne' : Q' ≠ [] := by simp [Q']
      rw [getLastD_eq_getLast' hne']
      exact (List.getLast_append_of_ne_nil _ hA_ne).trans hA_last
    have hlt_sum : sumPos x Q < sumPos x Q' := by
      have hcnt0 : ([m0] : List (List α)).count x = 0 := by simp [m0, hM0_x]
      have hx_A : x ∈ A := hA_last ▸ List.getLast_mem hA_ne
      have hcntA : 1 ≤ A.count x := List.count_pos_iff.mpr hx_A
      have h1 : Q = [] ++ A ++ [m0] ++ (M.tail ++ A) := by simpa [List.append_assoc] using hQ_eq'
      have h2 : Q' = [] ++ [m0] ++ A ++ (M.tail ++ A) := by simp [Q', List.append_assoc]
      rw [h1, h2]
      refine sumPos_swap_lt ?_
      rw [hcnt0, List.length_singleton, zero_mul, Nat.mul_one]
      exact hcntA
    exact absurd (hsum_max Q' hperm' hgood' hQ'_last) (not_le_of_gt hlt_sum)

omit [Fintype α] in
private lemma leftChain_periodic_div_absurd {L₀ Q : List (List α)}
    (hQ_perm : Q.Perm L₀) (hQ_good : IsGoodLeftPerm L₀ Q)
    (hsum_max : ∀ Q' : List (List α), Q'.Perm L₀ → IsGoodLeftPerm L₀ Q' →
      Q'.getLastD [] = Q.getLastD [] → sumPos (Q.getLastD []) Q' ≤ sumPos (Q.getLastD []) Q)
    (hnonconst_Q : ∃ b ∈ Q, b ≠ Q.getLastD [])
    {c : ℕ} (hc1 : 1 ≤ c) (hc_lt : c < Q.length) (h2c_le : 2 * c ≤ Q.length)
    (hper : ∀ i, i < Q.length - c → Q[c + i]? = Q[i]?)
    (hq0_x : Q[0]'(by omega) ≠ Q.getLastD []) (hr0 : Q.length % c = 0) : False := by
  have hQ_ne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  let x := Q.getLastD []
  have hx_eq : x = Q[Q.length - 1] := by
    rw [show x = Q.getLastD [] by rfl, getLastD_eq_getLast' hQ_ne, List.getLast_eq_getElem hQ_ne]
  have hQ_per := getElem_periodic_of_shift_eq hc1 hc_lt hper
  have hc2 : 2 ≤ c := by
    by_contra hc_lt2
    have hc_eq1 : c = 1 := by omega
    obtain ⟨b, hbQ, hbx⟩ := hnonconst_Q
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hbQ
    have hmod0 : i % c = 0 := by rw [hc_eq1]; exact Nat.mod_one i
    have h0 : Q[i] = Q[0] := by
      have h1 := hQ_per i hi
      simp only [hmod0] at h1
      exact h1
    have hlast_eq : x = Q[0] := by
      rw [hx_eq]
      have hmod_last : (Q.length - 1) % c = 0 := by rw [hc_eq1]; exact Nat.mod_one _
      have h1 := hQ_per (Q.length - 1) (by omega)
      simp only [hmod_last] at h1
      exact h1
    exact hbx (h0.trans hlast_eq.symm)
  let B₀ := Q.take c
  have hB₀_len : B₀.length = c := List.length_take_of_le (by omega)
  have hB₀_ne : B₀ ≠ [] := List.ne_nil_of_length_pos (by omega)
  let q0 := Q[0]'(by omega)
  have hB₀_0 : B₀[0]'(by omega) = q0 := List.getElem_take
  have hB₀_cons : B₀ = [q0] ++ B₀.tail := by
    conv_lhs =>
      rw [← List.cons_head_tail hB₀_ne, List.head_eq_getElem hB₀_ne, hB₀_0, ← List.singleton_append]
  have hQ_split_c : Q = [q0] ++ B₀.tail ++ Q.drop c := by
    have h1 : Q = B₀ ++ Q.drop c := (List.take_append_drop c Q).symm
    have h2 : B₀ ++ Q.drop c = ([q0] ++ B₀.tail) ++ Q.drop c :=
      congrArg (· ++ Q.drop c) hB₀_cons
    exact h1.trans h2
  have hQ_drop_nc : Q.drop (Q.length - c) = B₀ := by
    refine List.ext_getElem (by simp [List.length_drop, hB₀_len]; omega) fun k hk₁ hk₂ ↦ ?_
    rw [List.getElem_drop, List.getElem_take]
    have hmod : (Q.length - c + k) % c = k := by
      have hdiv : Q.length = c * (Q.length / c) := by
        have h1 := Nat.div_add_mod Q.length c
        rw [hr0, add_zero] at h1
        exact h1.symm
      have hdiv_pos : 1 ≤ Q.length / c := Nat.div_pos hc_lt.le hc1
      have heq : Q.length - c + k = c * (Q.length / c - 1) + k := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        omega
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [hB₀_len] at hk₂; exact hk₂)]
    have hk_lt : k < Q.length := by rw [hB₀_len] at hk₂; omega
    have h2 := hQ_per (Q.length - c + k) (by omega)
    simp only [hmod] at h2
    exact h2
  let Q' := [q0] ++ Q.drop c ++ B₀.tail
  have hperm' : Q'.Perm L₀ := by
    have hp : Q'.Perm Q := by
      rw [hQ_split_c]
      have hp1 : (B₀.tail ++ Q.drop c).Perm (Q.drop c ++ B₀.tail) := List.perm_append_comm
      simpa [Q', List.append_assoc] using (hp1.append_left [q0]).symm
    exact hp.trans hQ_perm
  have hgood' : IsGoodLeftPerm L₀ Q' := isGoodLeftPerm_trans hQ_good ⟨by
      rw [hQ_split_c]
      have hp1 : (B₀.tail ++ Q.drop c).Perm (Q.drop c ++ B₀.tail) := List.perm_append_comm
      simpa [Q', List.append_assoc] using (hp1.append_left [q0]).symm,
    fun s hs1 hslt ↦ by
      have hlen' : Q'.length = Q.length := by
        simp [Q', List.length_tail, hB₀_len, List.length_drop]; omega
      by_cases hs_nc : s < 1 + (Q.length - c)
      · refine ⟨c + (s - 1), by omega, by omega, ?_⟩
        have h1 : Q'.drop s = (Q.drop c).drop (s - 1) ++ B₀.tail := by
          have hq1 : Q' = [q0] ++ (Q.drop c ++ B₀.tail) := by simp [Q', List.append_assoc]
          rw [hq1, List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
          simp only [List.length_singleton]
          rw [List.drop_append_of_le_length (by simp [List.length_drop]; omega)]
        rw [h1, List.drop_drop, List.flatten_append]
        exact List.prefix_append _ _
      · refine ⟨s, hs1, by omega, ?_⟩
        have h1 : Q'.drop s = Q.drop s := by
          have hq1 : Q' = ([q0] ++ Q.drop c) ++ B₀.tail := by simp [Q', List.append_assoc]
          have hlen1 : ([q0] ++ Q.drop c).length = 1 + (Q.length - c) := by
            rw [List.length_append, List.length_singleton, List.length_drop, Nat.add_comm]
          have hs1' : ([q0] ++ Q.drop c).length ≤ s := by rw [hlen1]; omega
          have hsub : s - (1 + (Q.length - c)) + 1 = s - (Q.length - c) := by omega
          rw [hq1, List.drop_append, List.drop_eq_nil_of_le hs1', List.nil_append, hlen1,
            List.drop_tail, hsub]
          have hs_eq : s = (Q.length - c) + (s - (Q.length - c)) := by omega
          conv_rhs => rw [hs_eq, ← List.drop_drop, hQ_drop_nc]
        rw [h1]⟩
  have hB₀_last : B₀.getLast hB₀_ne = x := by
    have hk : B₀[c - 1]'(by omega) =
        (Q.drop (Q.length - c))[c - 1]'(by simp [List.length_drop]; omega) := by
      simp [hQ_drop_nc]
    rw [List.getLast_eq_getElem hB₀_ne]
    simp only [hB₀_len]
    rw [hk, List.getElem_drop]
    have hidx : Q[Q.length - c + (c - 1)]'(by omega) = Q[Q.length - 1]'(by omega) := by
      congr 1; omega
    exact hidx.trans hx_eq.symm
  have hB₀_tail_ne : B₀.tail ≠ [] := by
    have : B₀.tail.length = c - 1 := by rw [List.length_tail, hB₀_len]
    exact List.ne_nil_of_length_pos (by omega)
  have hB₀_tail_last : B₀.tail.getLast hB₀_tail_ne = x := by
    rw [List.getLast_eq_getElem hB₀_tail_ne, List.getElem_tail, ← hB₀_last,
      List.getLast_eq_getElem hB₀_ne]
    simp only [List.length_tail, hB₀_len]
    have hidx_eq : c - 1 - 1 + 1 = c - 1 := by omega
    simp only [hidx_eq]
  have hQ'_last : Q'.getLastD [] = x := by
    have hne' : Q' ≠ [] := by simp [Q']
    rw [getLastD_eq_getLast' hne', List.getLast_append_of_ne_nil _ hB₀_tail_ne, hB₀_tail_last]
  have hlt_sum : sumPos x Q < sumPos x Q' := by
    have hmod_div : ∀ m : ℕ, 1 ≤ m → m * c ≤ Q.length →
        (Q.drop (Q.length - m * c)).count x = m * B₀.count x := by
      intro m hm hle
      induction m with
      | zero => omega
      | succ m ih =>
        have hmul_succ : (m + 1) * c = m * c + c := by rw [Nat.add_mul, Nat.one_mul]
        have hle_succ : m * c + c ≤ Q.length := hmul_succ ▸ hle
        rcases eq_or_ne m 0 with rfl | hm0
        · simpa using congrArg (List.count x) hQ_drop_nc
        · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          have hsp : Q.drop (Q.length - (m + 1) * c) = B₀ ++ Q.drop (Q.length - m * c) := by
            have hlen_l : Q.length - (m + 1) * c + c = Q.length - m * c := by omega
            have htake_eq : (Q.drop (Q.length - (m + 1) * c)).take c = B₀ := by
              refine List.ext_getElem
                (by simp [List.length_take, hB₀_len]; omega) fun k hk₁ hk₂ ↦ ?_
              rw [List.getElem_take, List.getElem_drop, List.getElem_take]
              have hk_c : k < c := by rw [hB₀_len] at hk₂; exact hk₂
              have hdiv : Q.length = c * (Q.length / c) := by
                have h1 := Nat.div_add_mod Q.length c
                rw [hr0, add_zero] at h1
                exact h1.symm
              have hmodk : (Q.length - (m + 1) * c + k) % c = k := by
                have hdiv_ge : m + 1 ≤ Q.length / c := by
                  rw [hdiv] at hle
                  have hle' : c * (m + 1) ≤ c * (Q.length / c) := by
                    rw [Nat.mul_comm c (m + 1)]; exact hle
                  exact Nat.le_of_mul_le_mul_left hle' (by omega)
                have heq_mul : Q.length - (m + 1) * c + k = c * (Q.length / c - (m + 1)) + k := by
                  rw [Nat.mul_sub_left_distrib, ← hdiv, Nat.mul_comm c (m + 1)]
                rw [heq_mul, Nat.mul_add_mod, Nat.mod_eq_of_lt hk_c]
              have := hQ_per (Q.length - (m + 1) * c + k) (by omega)
              simpa [hmodk] using this
            rw [← List.take_append_drop c (Q.drop (Q.length - (m + 1) * c)),
              htake_eq, List.drop_drop, hlen_l]
          rw [hsp, List.count_append, ih hm1 (by omega), Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hq_div : 2 ≤ Q.length / c := (Nat.le_div_iff_mul_le hc1).mpr (by linarith)
    have hdiv : (Q.length / c - 1) * c = Q.length - c := by
      have h1 := Nat.div_add_mod Q.length c
      rw [Nat.mul_comm c (Q.length / c), hr0, add_zero] at h1
      rw [Nat.sub_mul, Nat.one_mul]
      omega
    have hdrop_cnt : (Q.drop c).count x = (Q.length / c - 1) * B₀.count x := by
      have hmd := hmod_div (Q.length / c - 1) (by omega) (by rw [hdiv]; exact Nat.sub_le _ _)
      have heq_c : Q.length - (Q.length / c - 1) * c = c := by omega
      rwa [heq_c] at hmd
    have hB₀_cnt : B₀.count x = B₀.tail.count x := by
      have hq0_ne : q0 ≠ x := hq0_x
      have h0_cnt : ([q0] : List (List α)).count x = 0 :=
        List.count_eq_zero.mpr fun h ↦ hq0_ne (List.mem_singleton.mp h).symm
      conv_lhs => rw [hB₀_cons]
      rw [List.count_append, h0_cnt, zero_add]
    have hB₀_pos : 1 ≤ B₀.count x :=
      List.count_pos_iff.mpr (hB₀_last ▸ List.getLast_mem hB₀_ne)
    have h1 : Q = [q0] ++ B₀.tail ++ Q.drop c ++ [] := by simpa [List.append_assoc] using hQ_split_c
    have h2 : Q' = [q0] ++ Q.drop c ++ B₀.tail ++ [] := by simp [Q', List.append_assoc]
    have hpos_coef : 1 ≤ (Q.length / c - 1) * B₀.count x := Nat.mul_pos (by omega) hB₀_pos
    have hc_sub : c - 1 < c := by omega
    rw [h1, h2]
    refine sumPos_swap_lt ?_
    rw [hdrop_cnt, ← hB₀_cnt, List.length_drop, List.length_tail, hB₀_len, ← hdiv]
    nlinarith
  exact absurd (hsum_max Q' hperm' hgood' hQ'_last) (not_le_of_gt hlt_sum)

omit [Fintype α] in
private lemma leftChain_periodic_rem_absurd {L₀ Q : List (List α)}
    (hQ_perm : Q.Perm L₀) (hQ_good : IsGoodLeftPerm L₀ Q)
    (hsum_max : ∀ Q' : List (List α), Q'.Perm L₀ → IsGoodLeftPerm L₀ Q' →
      Q'.getLastD [] = Q.getLastD [] → sumPos (Q.getLastD []) Q' ≤ sumPos (Q.getLastD []) Q)
    {c : ℕ} (hc1 : 1 ≤ c) (hc_lt : c < Q.length)
    (hper : ∀ i, i < Q.length - c → Q[c + i]? = Q[i]?)
    (hq0_x : Q[0]'(by omega) ≠ Q.getLastD []) (hr_pos : Q.length % c ≠ 0) : False := by
  have hQ_ne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  let x := Q.getLastD []
  have hx_eq : x = Q[Q.length - 1] := by
    rw [show x = Q.getLastD [] by rfl, getLastD_eq_getLast' hQ_ne, List.getLast_eq_getElem hQ_ne]
  have hQ_per := getElem_periodic_of_shift_eq hc1 hc_lt hper
  let r := Q.length % c
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr_pos
  have hr_lt : r < c := Nat.mod_lt Q.length hc1
  have hdrop_r : Q.drop (Q.length - r) = Q.take r := drop_sub_mod_eq_take_mod hc1 hc_lt hper
  have hqr_x_or : Q[Q.length - 1] = Q[r - 1]'(by omega) := by
    have hmod_last : (Q.length - 1) % c = r - 1 := by
      have h1 := Nat.div_add_mod Q.length c
      have heq : Q.length - 1 = c * (Q.length / c) + (r - 1) := by
        change c * (Q.length / c) + r = Q.length at h1
        omega
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have h1 := hQ_per (Q.length - 1) (by omega)
    simpa [hmod_last] using h1
  by_cases hqr_x : Q[r]'(by omega) = x
  · let Q' := Q.take r ++ Q.drop (r + 1) ++ [x]
    have hQ_r_split : Q = Q.take r ++ [x] ++ Q.drop (r + 1) := by
      have := List.take_append_drop r Q
      rw [List.drop_eq_getElem_cons (by omega), hqr_x] at this
      simpa [List.append_assoc] using this.symm
    have hperm' : Q'.Perm L₀ := by
      have hp : Q'.Perm Q := by
        rw [hQ_r_split]
        have hp1 : ([x] ++ Q.drop (r + 1)).Perm (Q.drop (r + 1) ++ [x]) := List.perm_append_comm
        simpa [Q', List.append_assoc] using (hp1.append_left (Q.take r)).symm
      exact hp.trans hQ_perm
    have hgood' : IsGoodLeftPerm L₀ Q' := isGoodLeftPerm_trans hQ_good ⟨by
        rw [hQ_r_split]
        have hp1 : ([x] ++ Q.drop (r + 1)).Perm (Q.drop (r + 1) ++ [x]) := List.perm_append_comm
        simpa [Q', List.append_assoc] using (hp1.append_left (Q.take r)).symm,
      fun s hs1 hslt ↦ by
        have hlen' : Q'.length = Q.length := by
          simp [Q', List.length_take, List.length_drop]; omega
        by_cases hsr : s < r
        · refine ⟨Q.length - r + s, by omega, by omega, ?_⟩
          have h1 : Q'.drop s = (Q.take r).drop s ++ Q.drop (r + 1) ++ [x] := by
            simp only [Q', List.append_assoc]
            rw [List.drop_append_of_le_length (by simp [List.length_take]; omega)]
          have h2 : Q.drop (Q.length - r + s) = (Q.take r).drop s := by
            rw [← List.drop_drop, hdrop_r]
          rw [h1, h2, List.flatten_append, List.flatten_append]
          exact ⟨(Q.drop (r + 1) ++ [x]).flatten,
            by simp [List.flatten_append, List.append_assoc]⟩
        · by_cases hlast_s : s = Q.length - 1
          · refine ⟨Q.length - 1, by omega, by omega, ?_⟩
            have h1 : Q'.drop (Q.length - 1) = [x] := by
              have hq1 : Q' = (Q.take r ++ Q.drop (r + 1)) ++ [x] := rfl
              rw [hq1, List.drop_append_of_le_length
                (by simp [List.length_take, List.length_drop]; omega)]
              simp [List.length_take, List.length_drop]; omega
            have h2 : Q.drop (Q.length - 1) = [x] := by
              rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega), ← hx_eq]
            rw [hlast_s, h1, h2]
          · refine ⟨s + 1, by omega, by omega, ?_⟩
            have hs_lt_sub : s < Q.length - 1 := by omega
            have h1 : Q'.drop s = Q.drop (s + 1) ++ [x] := by
              have hq1 : Q' = Q.take r ++ (Q.drop (r + 1) ++ [x]) := by
                simp [Q', List.append_assoc]
              have hlen_r : (Q.take r).length = r := List.length_take_of_le (by omega)
              have hlen_d : (Q.drop (r + 1)).length = Q.length - (r + 1) := List.length_drop
              rw [hq1, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hlen_r,
                List.drop_append_of_le_length (by omega), List.drop_drop,
                show r + 1 + (s - r) = s + 1 by omega]
            rw [h1, List.flatten_append, List.flatten_singleton]
            exact List.prefix_append _ _⟩
    have hQ'_last : Q'.getLastD [] = x :=
      getLastD_append_singleton (Q.take r ++ Q.drop (r + 1)) x []
    have hqc_mem : Q[c]'(by omega) ∈ Q.drop (r + 1) := by
      rw [show Q[c]'(by omega) =
          (Q.drop (r + 1))[c - (r + 1)]'(by simp [List.length_drop]; omega)
        by simp [List.getElem_drop]; congr 1; omega]
      exact List.getElem_mem _
    have hqc_ne : Q[c]'(by omega) ≠ x := by
      have h1 := hper 0 (by omega)
      rw [add_zero, List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by omega), Option.some.injEq] at h1
      exact h1.symm ▸ hq0_x
    have hlt_sum : sumPos x Q < sumPos x Q' := by
      have h1 : Q = Q.take r ++ [x] ++ Q.drop (r + 1) := hQ_r_split
      have h2 : Q' = Q.take r ++ Q.drop (r + 1) ++ [x] := by simp [Q']
      rw [h1, h2]
      exact sumPos_move_to_end_lt hqc_mem hqc_ne
    exact absurd (hsum_max Q' hperm' hgood' hQ'_last) (not_le_of_gt hlt_sum)
  · let qr := Q[r]'(by omega)
    let Q' := [qr] ++ Q.take r ++ Q.drop (r + 1)
    have hQ_r_split : Q = Q.take r ++ [qr] ++ Q.drop (r + 1) := by
      have h1 := (List.take_append_drop r Q).symm
      rwa [List.drop_eq_getElem_cons (by omega), ← List.singleton_append, ← List.append_assoc] at h1
    have hperm' : Q'.Perm L₀ := by
      have hp : Q'.Perm Q := by
        rw [hQ_r_split]
        have hp1 : ([qr] ++ Q.take r).Perm (Q.take r ++ [qr]) := List.perm_append_comm
        simpa [Q', List.append_assoc] using hp1.append_right (Q.drop (r + 1))
      exact hp.trans hQ_perm
    have hgood' : IsGoodLeftPerm L₀ Q' := isGoodLeftPerm_trans hQ_good ⟨by
        rw [hQ_r_split]
        have hp1 : ([qr] ++ Q.take r).Perm (Q.take r ++ [qr]) := List.perm_append_comm
        simpa [Q', List.append_assoc] using hp1.append_right (Q.drop (r + 1)),
      fun s hs1 hslt ↦ by
        have hlen' : Q'.length = Q.length := by
          simp [Q', List.length_take, List.length_drop]; omega
        by_cases hsr : s < 1 + r
        · refine ⟨Q.length - r + (s - 1), by omega, by omega, ?_⟩
          have h1 : Q'.drop s = (Q.take r).drop (s - 1) ++ Q.drop (r + 1) := by
            have hq1 : Q' = [qr] ++ (Q.take r ++ Q.drop (r + 1)) := by
              simp [Q', List.append_assoc]
            rw [hq1, List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
            simp only [List.length_singleton]
            rw [List.drop_append_of_le_length (by simp [List.length_take]; omega)]
          have h2 : Q.drop (Q.length - r + (s - 1)) = (Q.take r).drop (s - 1) := by
            rw [← List.drop_drop, hdrop_r]
          rw [h1, h2, List.flatten_append]
          exact List.prefix_append _ _
        · refine ⟨s, hs1, by omega, ?_⟩
          have h1 : Q'.drop s = Q.drop s := by
            have hq1 : Q' = ([qr] ++ Q.take r) ++ Q.drop (r + 1) := by
              simp [Q', List.append_assoc]
            have hq0 : Q = (Q.take r ++ [qr]) ++ Q.drop (r + 1) := hQ_r_split
            have hlen1 : ([qr] ++ Q.take r).length = 1 + r := by
              rw [List.length_append, List.length_singleton,
                List.length_take_of_le (by omega : r ≤ Q.length)]
            have hlen2 : (Q.take r ++ [qr]).length = 1 + r := by
              rw [List.length_append, List.length_singleton,
                List.length_take_of_le (by omega : r ≤ Q.length), Nat.add_comm]
            have hs1' : ([qr] ++ Q.take r).length ≤ s := by rw [hlen1]; omega
            have hs2' : (Q.take r ++ [qr]).length ≤ s := by rw [hlen2]; omega
            conv_lhs =>
              rw [hq1, List.drop_append, List.drop_eq_nil_of_le hs1', List.nil_append, hlen1]
            conv_rhs =>
              rw [hq0, List.drop_append, List.drop_eq_nil_of_le hs2', List.nil_append, hlen2]
          rw [h1]⟩
    have hdrop_ne : Q.drop (r + 1) ≠ [] :=
      List.ne_nil_of_length_pos (by simp [List.length_drop]; omega)
    have hQ'_last : Q'.getLastD [] = x := by
      have hne' : Q' ≠ [] := by simp [Q']
      rw [getLastD_eq_getLast' hne']
      dsimp only [Q']
      rw [List.getLast_append_of_ne_nil _ hdrop_ne, List.getLast_drop hdrop_ne,
        ← getLastD_eq_getLast' hQ_ne]
    have hlt_sum : sumPos x Q < sumPos x Q' := by
      have hcnt0 : ([qr] : List (List α)).count x = 0 := by simp [qr, hqr_x]
      have hx_take : x ∈ Q.take r := by
        have h1 : (Q.take r)[r - 1]'(by simp [List.length_take]; omega) = x := by
          rw [List.getElem_take, ← hqr_x_or, ← hx_eq]
        exact h1 ▸ List.getElem_mem _
      have hcnt_pos : 1 ≤ (Q.take r).count x := List.count_pos_iff.mpr hx_take
      have h1 : Q = [] ++ Q.take r ++ [qr] ++ Q.drop (r + 1) := by
        simpa [List.append_assoc] using hQ_r_split
      have h2 : Q' = [] ++ [qr] ++ Q.take r ++ Q.drop (r + 1) := by
        simp [Q', List.append_assoc]
      rw [h1, h2]
      refine sumPos_swap_lt ?_
      rw [hcnt0, List.length_singleton, zero_mul, Nat.mul_one]
      exact hcnt_pos
    exact absurd (hsum_max Q' hperm' hgood' hQ'_last) (not_le_of_gt hlt_sum)

/-- When `P.epsBalancedCode posSet ε` is maximal, a list `L₀` of at least two left blocks
whose concatenation has length `n`, is `ε`-balanced, has no non-trivial tail concatenation
occurring as a prefix in `P.epsBalancedCode posSet ε`, and contains two distinct blocks leads to a
contradiction. -/
lemma leftChain_nonconst_contradiction {posSet : Finset α} {ε : ℝ}
    (hmax : IsMaximalIn (· ∈ epsBalancedNonOverlappingCodes α posSet n ε)
      (P.epsBalancedCode posSet ε))
    {L₀ : List (List α)} (hL₀_len : 2 ≤ L₀.length) (hL₀_L : ∀ x ∈ L₀, P.IsLeftBlock x)
    (hL₀_flat : L₀.flatten.length = n) (hL₀_bal : IsEpsBalanced posSet ε L₀.flatten)
    (hL₀_np : ∀ s, 1 ≤ s → s < L₀.length →
      ¬ IsCodePrefix (P.epsBalancedCode posSet ε) (L₀.drop s).flatten)
    (hL₀_nonconst : ∃ a ∈ L₀, ∃ b ∈ L₀, a ≠ b) : False := by
  classical
  let N := L₀.length
  let C := P.epsBalancedCode posSet ε
  let score : List (List α) → ℕ :=
    fun Q ↦ (Q.getLastD []).length * (N ^ 2 + 1) + sumPos (Q.getLastD []) Q
  let perms := L₀.permutations.toFinset.filter fun Q ↦ IsGoodLeftPerm L₀ Q
  have hL₀_mem : L₀ ∈ perms := Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr (List.Perm.refl _)),
      isGoodLeftPerm_refl L₀⟩
  obtain ⟨Q, hQ_mem, hQ_max⟩ := Finset.exists_max_image perms score ⟨L₀, hL₀_mem⟩
  rcases Finset.mem_filter.mp hQ_mem with ⟨hQ_perm', hQ_good⟩
  have hQ_perm : Q.Perm L₀ := List.mem_permutations.mp (List.mem_toFinset.mp hQ_perm')
  have hQ_len : Q.length = N := hQ_perm.length_eq
  have hQ_len2 : 2 ≤ Q.length := by rw [hQ_len]; exact hL₀_len
  have hQ_ne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hQ_L : ∀ x ∈ Q, P.IsLeftBlock x := fun x hx ↦ hL₀_L x (hQ_perm.mem_iff.mp hx)
  have hperm_stats := list_flatten_perm_len_posCount (posSet := posSet) hQ_perm
  have hQf_len : Q.flatten.length = n := by rw [hperm_stats.1, hL₀_flat]
  have hQf_bal : IsEpsBalanced posSet ε Q.flatten := by
    rw [isEpsBalanced_def, hQf_len]
    rw [isEpsBalanced_def, hL₀_flat] at hL₀_bal
    simpa [hperm_stats.2] using hL₀_bal
  have hC_sub : C ⊆ P.code := by
    change P.epsBalancedCode posSet ε ⊆ P.code
    rw [P.epsBalancedCode_eq_filter posSet ε]
    exact Finset.filter_subset _ _
  have hQf_not_C : Q.flatten ∉ C :=
    fun hwC ↦ P.leftBlocks_flatten_not_mem_code hQ_len2 hQ_L hQf_len (hC_sub hwC)
  have hC_no : IsNonOverlapping n C := P.epsBalancedCode_isNonOverlapping posSet ε
  have hsum_bound : ∀ Q' : List (List α), Q'.length = N → sumPos (Q'.getLastD []) Q' < N ^ 2 + 1 :=
    fun Q' hlen' ↦ by
      have h1 := sumPos_le (Q'.getLastD []) Q'
      rw [hlen'] at h1
      have h2 : N * (N - 1) ≤ N * N := Nat.mul_le_mul_left N (Nat.sub_le N 1)
      nlinarith
  have hlast_max : ∀ Q' : List (List α), Q'.Perm L₀ → IsGoodLeftPerm L₀ Q' →
      (Q'.getLastD []).length ≤ (Q.getLastD []).length := by
    intro Q' hQ'_perm hQ'_good
    have hQ' : Q' ∈ perms := Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr hQ'_perm), hQ'_good⟩
    have hQ'_len : Q'.length = N := hQ'_perm.length_eq
    have hsc := hQ_max Q' hQ'
    have hbQ := hsum_bound Q hQ_len
    by_contra hgt
    have hgt' : (Q.getLastD []).length + 1 ≤ (Q'.getLastD []).length := by omega
    have hmul : (Q.getLastD []).length * (N ^ 2 + 1) + (N ^ 2 + 1) ≤
        (Q'.getLastD []).length * (N ^ 2 + 1) := by
      have h1 := Nat.mul_le_mul_right (N ^ 2 + 1) hgt'
      linarith
    dsimp only [score] at hsc
    omega
  have hsum_max : ∀ Q' : List (List α), Q'.Perm L₀ → IsGoodLeftPerm L₀ Q' →
      Q'.getLastD [] = Q.getLastD [] →
      sumPos (Q.getLastD []) Q' ≤ sumPos (Q.getLastD []) Q := by
    intro Q' hQ'_perm hQ'_good hlast_eq
    have hQ' : Q' ∈ perms := Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr hQ'_perm), hQ'_good⟩
    have hsc := hQ_max Q' hQ'
    dsimp only [score] at hsc
    rw [hlast_eq] at hsc
    omega
  have hins_mem : insert Q.flatten C ∉ epsBalancedNonOverlappingCodes α posSet n ε := by
    intro hins
    have heq :=
      ((isMaximalIn_def _ _).mp hmax).2 (insert Q.flatten C) hins (Finset.subset_insert _ _)
    change insert Q.flatten C = C at heq
    exact hQf_not_C (heq ▸ Finset.mem_insert_self Q.flatten C)
  rw [mem_epsBalancedNonOverlappingCodes_iff, not_and] at hins_mem
  have hno_false : ¬ IsNonOverlapping n (insert Q.flatten C) :=
    fun hno ↦ hins_mem hno fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hxC
      · exact hQf_bal
      · exact P.epsBalancedCode_isEpsBalanced posSet ε x hxC
  rw [isNonOverlapping_iff, not_and] at hno_false
  have hlen_all : ∀ u ∈ insert Q.flatten C, u.length = n := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huC
    · exact hQf_len
    · exact hC_no.length_eq huC
  have hex_ov : ∃ u₁ ∈ insert Q.flatten C, ∃ u₂ ∈ insert Q.flatten C, ∃ q : List α,
      q ≠ [] ∧ q.length < u₁.length ∧ q <+: u₁ ∧ q <:+ u₂ := by
    by_contra hnone
    apply hno_false hlen_all
    intro u₁ hu₁ u₂ hu₂ q hq_ne hq_lt hq_pref hq_suff
    exact hnone ⟨u₁, hu₁, u₂, hu₂, q, hq_ne, hq_lt, hq_pref, hq_suff⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, q, hq_ne, hq_lt, hq_pref, hq_suff⟩ := hex_ov
  have hq_ltn : q.length < n := by rwa [hlen_all u₁ hu₁] at hq_lt
  have hself : q <+: Q.flatten ∧ q <:+ Q.flatten := by
    rcases Finset.mem_insert.mp hu₁ with rfl | hu₁C <;>
      rcases Finset.mem_insert.mp hu₂ with rfl | hu₂C
    · exact ⟨hq_pref, hq_suff⟩
    · exact False.elim (P.isLeftBlock_prefix_flatten_not_proper_suffix
        (P.code_subset_allWords (hC_sub hu₂C)) hQ_L hq_ne hq_pref hq_suff
        ((P.length_of_mem_code (hC_sub hu₂C)).symm ▸ hq_ltn))
    · obtain ⟨c, hc, hdrop⟩ := P.suffix_flatten_prefix_allWords hQ_L
        (P.code_subset_allWords (hC_sub hu₁C)) hq_ne hq_suff hq_pref
        ((P.length_of_mem_code (hC_sub hu₁C)).symm ▸ hq_ltn)
      have hc1 : 1 ≤ c := by
        rcases eq_or_ne c 0 with rfl | hc0
        · rw [List.drop_zero] at hdrop; rw [hdrop, hQf_len] at hq_ltn; omega
        · omega
      obtain ⟨j, hj1, hjlt, hpref_j⟩ := hQ_good.2 c hc1 hc
      exact False.elim (hL₀_np j hj1 hjlt
        (isCodePrefix_iff.mpr ⟨u₁, hu₁C, hpref_j.trans (hdrop ▸ hq_pref)⟩))
    · exact False.elim ((isNonOverlapping_iff.mp hC_no).2 u₁ hu₁C u₂ hu₂C q hq_ne hq_lt
        hq_pref hq_suff)
  obtain ⟨c, hc1, hc_lt, hs_drop⟩ := P.isProperBifix_flatten_isLeftBlock hQ_L
    ⟨hq_ne, hQf_len ▸ hq_ltn, hself.1, hself.2⟩
  have hc_pref : (Q.drop c).flatten <+: Q.flatten := hs_drop ▸ hself.1
  have hper : ∀ i, i < Q.length - c → Q[c + i]? = Q[i]? :=
    P.leftChain_isPeriodic_of_max hQ_perm hQ_good hQ_L hlast_max hc1 hc_lt hc_pref
  let x := Q.getLastD []
  have hnonconst_Q : ∃ b ∈ Q, b ≠ x := by
    obtain ⟨a, ha, b, hb, hab⟩ := hL₀_nonconst
    have haQ : a ∈ Q := hQ_perm.mem_iff.mpr ha
    have hbQ : b ∈ Q := hQ_perm.mem_iff.mpr hb
    by_cases hax : a = x
    · exact ⟨b, hbQ, fun hbx ↦ hab (hax.trans hbx.symm)⟩
    · exact ⟨a, haQ, hax⟩
  by_cases hq0_x : Q[0]'(by omega) = x
  · exact leftChain_periodic_q0_absurd hQ_perm hQ_good hQ_len2 hsum_max hnonconst_Q hq0_x
  · by_cases h2c : Q.length < 2 * c
    · exact leftChain_periodic_short_absurd hQ_perm hQ_good hQ_len2 hsum_max hc1 hc_lt h2c
        hper hq0_x
    · have h2c_le : 2 * c ≤ Q.length := by omega
      rcases eq_or_ne (Q.length % c) 0 with hr0 | hr_pos
      · exact leftChain_periodic_div_absurd hQ_perm hQ_good hsum_max hnonconst_Q hc1 hc_lt h2c_le
          hper hq0_x hr0
      · exact leftChain_periodic_rem_absurd hQ_perm hQ_good hsum_max hc1 hc_lt hper hq0_x hr_pos

end FimmelPartition

end MaximalLeftChain

end Papers.arxiv_2410_18458
