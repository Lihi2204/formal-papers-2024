module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Jia, Qing Xiang, Jimeng Xiao, Huajun
   Zhang, "Non-uniform Cross-intersecting Families", arXiv:2411.18426,
   https://arxiv.org/abs/2411.18426. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18426.MainTheorem

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Specializations (`qianthm`, `Qianproblem`) and Section 4 Open Problems

This module derives the uniform and non-uniform singleton-size corollaries highlighted in
Section 1 and states the two cross-`t`-intersecting open problems posed in Section 4 of Zhen Jia,
Qing Xiang, Jimeng Xiao, and Huajun Zhang, *"Non-uniform Cross-intersecting Families"*
(`arXiv:2411.18426`):

1. `qianthm`: Shi–Frankl–Qian's `m`-family `k`-uniform cross-intersecting bound (Theorem
   `\ref{qianthm}`, recovered directly from `maintheorem_upper_bound` at `R j = {k}`).
2. `qian_problem`: positive resolution of Shi–Frankl–Qian's non-uniform singleton-size problem
   (Problem `\ref{Qianproblem}`), deduced from `maintheorem_upper_bound` at `R j = {k j}` via
   Pascal induction and `maximal_f` endpoint dominance across indices `γ`.
3. `IsCrossTIntersectingSeq`, `IsNonemptyCrossTIntersecting`: canonical cross-`t`-intersecting
   predicates on `Fin m → Finset (Finset (Fin n))` with `@[simp]` API and `t = 1` equivalence to
   `IsCrossIntersectingSeq`.
4. `ShiFranklQianCrossTProblem`, `GeneralizedNonUniformCrossTProblemPaper`, and
   `GeneralizedNonUniformCrossTProblem`: exact `Prop` statements (with `_def` and `_iff` lemmas)
   of the two open problems in Section 4, together with `t = 1` specialization theorems.

## Source correspondence

From `main.tex`:
- `qianthm`: Theorem `\ref{qianthm}` (Section 1, lines 185–190 & 235).
- `qian_problem`: Problem `\ref{Qianproblem}` affirmative theorem (Section 1, lines 194–199 & 235).
- `ShiFranklQianCrossTProblem`: Section 4 first `problem` (lines 506–511).
- `GeneralizedNonUniformCrossTProblemPaper`, `GeneralizedNonUniformCrossTProblem`: Section 4 second
  `problem` (lines 515–520).

## Formalization Notes

In Section 4's second `problem` (`main.tex`, lines 515–520), `k_{min}^\gamma` is defined as
`min {x ∈ R_j : j ∈ [m] \ {γ}}` (`paperKMin`). At `t = 1`, Erratum 1 shows that the un-repaired
`paperKMin` expression can fall strictly below `∑ |\mathcal{F}_j|`; we state both the literal
`paperKMin` formulation (`GeneralizedNonUniformCrossTProblemPaper`) and the `otherMaxMin`
formulation (`GeneralizedNonUniformCrossTProblem`), prove they coincide whenever every `R_j` is a
singleton, and prove `GeneralizedNonUniformCrossTProblem` at `t = 1` from `maintheorem_upper_bound`
and `ShiFranklQianCrossTProblem` at `t = 1` from `qian_problem`.
-/

public section

open Finset

namespace Papers.arxiv_2411_18426

/-! ### 1. Theorem `qianthm` and Problem `Qianproblem` -/

section QianCorollaries

private lemma twoLargestMax_const {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    twoLargestMax m (fun _ : Fin m ↦ ({k} : Finset ℕ)) = (k, k) := by
  have hne : ∀ j : Fin m, (({k} : Finset ℕ)).Nonempty := fun _ ↦ singleton_nonempty k
  obtain ⟨i₁, i₂, _, hi₁, hi₂, _⟩ := twoLargestMax_spec hm hne
  rw [max'_singleton] at hi₁ hi₂
  exact Prod.ext hi₁.symm hi₂.symm

private lemma twoLargestMax_antitone {m : ℕ} (hm : 2 ≤ m) {k : Fin m → ℕ} (hanti : Antitone k) :
    twoLargestMax m (fun j : Fin m ↦ ({k j} : Finset ℕ)) =
      (k ⟨0, by omega⟩, k ⟨1, by omega⟩) := by
  let R : Fin m → Finset ℕ := fun j ↦ {k j}
  have hne : ∀ j : Fin m, (R j).Nonempty := fun j ↦ singleton_nonempty (k j)
  obtain ⟨i₁, i₂, hi₁₂, hi₁, hi₂, hbound⟩ := twoLargestMax_spec hm hne
  have hmax_eq : ∀ j : Fin m, (R j).max' (hne j) = k j := fun j ↦ max'_singleton (k j)
  rw [hmax_eq] at hi₁ hi₂
  let idx₀ : Fin m := ⟨0, by omega⟩
  let idx₁ : Fin m := ⟨1, by omega⟩
  have h01 : idx₀ ≠ idx₁ := fun h ↦ by have hv := Fin.ext_iff.mp h; dsimp [idx₀, idx₁] at hv; omega
  have h0_le : ∀ j : Fin m, idx₀ ≤ j := fun j ↦ Fin.mk_le_mk.mpr (Nat.zero_le _)
  have hk_i₁_le : k i₁ ≤ k idx₀ := hanti (h0_le i₁)
  have hk0_le_1 : k idx₀ ≤ (twoLargestMax m R).1 := by
    by_cases h0 : idx₀ = i₁
    · rw [h0, hi₁]
    · by_cases h0' : idx₀ = i₂
      · rw [h0', hi₂]; exact twoLargestMax_snd_le_fst m R
      · exact (hmax_eq idx₀ ▸ hbound idx₀ h0 h0').trans (twoLargestMax_snd_le_fst m R)
  have hf1 : (twoLargestMax m R).1 = k idx₀ := _root_.le_antisymm (hi₁ ▸ hk_i₁_le) hk0_le_1
  have hk1_le_2 : k idx₁ ≤ (twoLargestMax m R).2 := by
    by_cases h1 : idx₁ = i₁
    · by_cases hi₂0 : i₂ = idx₀
      · rw [← hi₂, hi₂0]
        exact hanti (h0_le idx₁)
      · have h0_ne_i₁ : idx₀ ≠ i₁ := h1 ▸ h01
        have hbd0 : k idx₀ ≤ (twoLargestMax m R).2 :=
          hmax_eq idx₀ ▸ hbound idx₀ h0_ne_i₁ (Ne.symm hi₂0)
        exact (hanti (h0_le idx₁)).trans hbd0
    · by_cases h1' : idx₁ = i₂
      · rw [h1', hi₂]
      · exact hmax_eq idx₁ ▸ hbound idx₁ h1 h1'
  have h2_le_k1 : (twoLargestMax m R).2 ≤ k idx₁ := by
    by_cases hi₂0 : i₂ = idx₀
    · have hi₁_ge1 : idx₁ ≤ i₁ :=
        Fin.mk_le_mk.mpr (Nat.pos_of_ne_zero fun hz ↦ hi₁₂ (Fin.ext hz |>.trans hi₂0.symm))
      calc (twoLargestMax m R).2
          ≤ (twoLargestMax m R).1 := twoLargestMax_snd_le_fst m R
        _ = k i₁ := hi₁.symm
        _ ≤ k idx₁ := hanti hi₁_ge1
    · have hi₂_ge1 : idx₁ ≤ i₂ :=
        Fin.mk_le_mk.mpr (Nat.pos_of_ne_zero fun hz ↦ hi₂0 (Fin.ext hz))
      rw [← hi₂]
      exact hanti hi₂_ge1
  exact Prod.ext hf1 (_root_.le_antisymm h2_le_k1 hk1_le_2)

/-- **Theorem `qianthm` (Shi–Frankl–Qian, 2022)**: for `2 ≤ m`, `1 ≤ k`, `2 * k ≤ n`, and
non-empty cross-intersecting `k`-uniform families `ℱ₁, …, ℱₘ ⊆ \binom{[n]}{k}`,
`∑ j, #(ℱ j) ≤ max (m * (n - 1).choose (k - 1)) (n.choose k - (n - k).choose k + m - 1)`. -/
theorem qianthm {m n k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    {ℱ : Fin m → Finset (Finset (Fin n))}
    (hsub : ∀ j : Fin m, ℱ j ⊆ (univ : Finset (Fin n)).powersetCard k)
    (hne : ∀ j : Fin m, (ℱ j).Nonempty)
    (hcross : IsCrossIntersectingSeq ℱ) :
    ∑ j : Fin m, #(ℱ j) ≤
      max (m * (n - 1).choose (k - 1)) (n.choose k - (n - k).choose k + m - 1) := by
  let R : Fin m → Finset ℕ := fun _ ↦ {k}
  have hRne : ∀ j : Fin m, (R j).Nonempty := fun _ ↦ singleton_nonempty k
  have hR : ∀ j : Fin m, R j ⊆ Icc 1 n := fun _ x hx ↦
    mem_Icc.mpr ⟨by rw [mem_singleton.mp hx]; exact hk, by rw [mem_singleton.mp hx]; omega⟩
  have hn_k : (twoLargestMax m R).1 + (twoLargestMax m R).2 ≤ n := by
    rw [twoLargestMax_const hm k]; omega
  have hvalid : IsNonemptyCrossIntersecting R ℱ :=
    isNonemptyCrossIntersecting_iff.mpr
      ⟨fun j ↦ by rw [uniformFamily_singleton]; exact hsub j, hne, hcross⟩
  have hub := maintheorem_upper_bound hm (by omega) hRne hR hn_k hvalid
  refine hub.trans ?_
  rw [mainBound_def]
  have hstar : starSumBound m n R = m * (n - 1).choose (k - 1) := by
    rw [starSumBound_def]
    calc ∑ j : Fin m, ∑ a ∈ R j, (n - 1).choose (a - 1)
        = ∑ _ : Fin m, (n - 1).choose (k - 1) := sum_congr rfl fun _ _ ↦ sum_singleton _ _
      _ = m * (n - 1).choose (k - 1) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  refine max_le (hstar ▸ le_max_left _ _) (Finset.sup_le fun γ _ ↦ ?_)
  have hother : otherMaxMin m R γ = k := by
    obtain ⟨j, _, hj⟩ := exists_eq_otherMaxMin hm hRne γ
    rw [← hj]; exact max'_singleton k
  have hm_eq : mConfigSum m n k R γ = n.choose k - (n - k).choose k + m - 1 := by
    rw [mConfigSum_eq_sum_choose (by omega), sum_singleton]
    have hrest : ∑ α ∈ (univ : Finset (Fin m)).erase γ,
        ∑ b ∈ R α, (if k ≤ b then (n - k).choose (b - k) else 0) = m - 1 := by
      calc ∑ α ∈ (univ : Finset (Fin m)).erase γ,
            ∑ b ∈ R α, (if k ≤ b then (n - k).choose (b - k) else 0)
          = ∑ _ ∈ (univ : Finset (Fin m)).erase γ, 1 := by
            refine sum_congr rfl fun _ _ ↦ ?_
            rw [sum_singleton, ite_eq_left le_rfl, Nat.sub_self, Nat.choose_zero_right]
        _ = m - 1 := by
            rw [sum_const, card_erase_of_mem (mem_univ γ), card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one]
    rw [hrest]
    have hle_ch : (n - k).choose k ≤ n.choose k := Nat.choose_le_choose k (Nat.sub_le n k)
    have hpos_ch : 1 ≤ n.choose k := Nat.choose_pos (by omega)
    omega
  rw [hother, hm_eq]
  exact le_max_right _ _

/-- Unimodality inequality `n.choose b ≤ n.choose a` for `b ≤ a` and `a + b ≤ n`. -/
private lemma choose_le_choose_of_add_le :
    ∀ (n a b : ℕ), b ≤ a → a + b ≤ n → n.choose b ≤ n.choose a := by
  intro n
  induction n with
  | zero =>
    intro a b _ hab
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0 hb0; rfl
  | succ K ihK =>
    intro a b hba hab
    rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · rw [Nat.choose_zero_right]; exact Nat.choose_pos (by omega)
    · have hb1 : 1 ≤ b := hb_pos
      have ha1 : 1 ≤ a := hb1.trans hba
      rcases eq_or_lt_of_le hab with heqK | hltK
      · have hsymm : (a + b).choose b = (a + b).choose a := by
          rw [← Nat.choose_symm (Nat.le_add_left b a), Nat.add_sub_cancel_right]
        rw [← heqK, hsymm]
      · have hp1 : (K + 1).choose b = K.choose (b - 1) + K.choose b := by
          simpa [Nat.sub_add_cancel hb1] using Nat.choose_succ_succ K (b - 1)
        have hp2 : (K + 1).choose a = K.choose (a - 1) + K.choose a := by
          simpa [Nat.sub_add_cancel ha1] using Nat.choose_succ_succ K (a - 1)
        have h1 := ihK (a - 1) (b - 1) (by omega) (by omega)
        have h2 := ihK a b hba (by omega)
        omega

/-- Key binomial inequality for `Qianproblem` via Pascal induction on `(a + b, n - (a + b))`:
for `1 ≤ l`, `b ≤ a`, and `a + b ≤ n`,
`n.choose b - (n - l).choose b + (if l ≤ a then (n - l).choose (a - l) else 0) ≤
  n.choose a - (n - l).choose a + (if l ≤ b then (n - l).choose (b - l) else 0)`. -/
private lemma choose_swap_singleton_le_gen :
    ∀ (s : ℕ) {n a b l : ℕ}, a + b = s → 1 ≤ l → b ≤ a → a + b ≤ n →
      n.choose b - (n - l).choose b + (if l ≤ a then (n - l).choose (a - l) else 0) ≤
        n.choose a - (n - l).choose a + (if l ≤ b then (n - l).choose (b - l) else 0) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih_s =>
    intro n a b l hs hl1 hba hab_le
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab_le
    induction d with
    | zero =>
      rw [Nat.add_zero]
      have hsymm1 : (a + b).choose b = (a + b).choose a := by
        rw [← Nat.choose_symm (Nat.le_add_left b a), Nat.add_sub_cancel_right]
      by_cases hlb : l ≤ b
      · have hla : l ≤ a := hlb.trans hba
        rw [ite_eq_left hla, ite_eq_left hlb]
        have hsymm2 : (a + b - l).choose (b - l) = (a + b - l).choose a := by
          rw [← Nat.choose_symm (by omega : b - l ≤ a + b - l),
            show a + b - l - (b - l) = a by omega]
        have hsymm3 : (a + b - l).choose (a - l) = (a + b - l).choose b := by
          rw [← Nat.choose_symm (by omega : a - l ≤ a + b - l),
            show a + b - l - (a - l) = b by omega]
        have hle_b : (a + b - l).choose b ≤ (a + b).choose b :=
          Nat.choose_le_choose b (Nat.sub_le _ _)
        have hle_a : (a + b - l).choose a ≤ (a + b).choose a :=
          Nat.choose_le_choose a (Nat.sub_le _ _)
        rw [hsymm1, hsymm2, hsymm3]
        omega
      · rw [ite_eq_right hlb, add_zero]
        by_cases hla : l ≤ a
        · have hlt_a : a + b - l < a := by omega
          have hsymm3 : (a + b - l).choose (a - l) = (a + b - l).choose b := by
            rw [← Nat.choose_symm (by omega : a - l ≤ a + b - l),
              show a + b - l - (a - l) = b by omega]
          have hle_b : (a + b - l).choose b ≤ (a + b).choose b :=
            Nat.choose_le_choose b (Nat.sub_le _ _)
          rw [ite_eq_left hla, Nat.choose_eq_zero_of_lt hlt_a, tsub_zero, hsymm3, hsymm1]
          omega
        · rw [ite_eq_right hla, add_zero]
          rcases Nat.eq_zero_or_pos a with rfl | ha_pos
          · have hb0 : b = 0 := by omega
            subst hb0; simp
          · have hlt_a : a + b - l < a := by omega
            rw [Nat.choose_eq_zero_of_lt hlt_a, tsub_zero, hsymm1]
            exact Nat.sub_le _ _
    | succ d ih_d =>
      rw [← Nat.add_assoc]
      set N := a + b + d
      rcases Nat.eq_zero_or_pos b with rfl | hb_pos
      · rw [Nat.choose_zero_right, Nat.choose_zero_right, tsub_self, zero_add,
          ite_eq_right (by omega : ¬ l ≤ 0), add_zero]
        by_cases hla : l ≤ a
        · rw [ite_eq_left hla]
          have hvand_le : (N + 1 - l).choose a + (N + 1 - l).choose (a - l) ≤
              (N + 1).choose a := by
            have heq_n : l + (N + 1 - l) = N + 1 := by dsimp only [N]; omega
            have htot : (N + 1).choose a =
                ∑ c ∈ range (a + 1), l.choose c * (N + 1 - l).choose (a - c) := by
              conv_lhs => rw [← heq_n]
              rw [Nat.add_choose_eq,
                Nat.sum_antidiagonal_eq_sum_range_succ fun c e ↦ l.choose c * (N + 1 - l).choose e]
            have h0_mem : 0 ∈ range (a + 1) := mem_range.mpr (by omega)
            have hl_mem : l ∈ range (a + 1) := mem_range.mpr (by omega)
            have hpair_sub : ({0, l} : Finset ℕ) ⊆ range (a + 1) := by
              intro x hx
              rcases mem_insert.mp hx with rfl | hx'
              · exact h0_mem
              · rw [mem_singleton.mp hx']; exact hl_mem
            have hsum_le := sum_le_sum_of_subset
              (f := fun c ↦ l.choose c * (N + 1 - l).choose (a - c)) hpair_sub
            rw [sum_pair (by omega : (0 : ℕ) ≠ l), Nat.choose_zero_right, Nat.choose_self,
              one_mul, one_mul, Nat.sub_zero, ← htot] at hsum_le
            exact hsum_le
          omega
        · rw [ite_eq_right hla]
          exact Nat.zero_le _
      · have hb1 : 1 ≤ b := hb_pos
        have ha1 : 1 ≤ a := hb1.trans hba
        have hpa : (N + 1).choose a = N.choose (a - 1) + N.choose a := by
          simpa [Nat.sub_add_cancel ha1] using Nat.choose_succ_succ N (a - 1)
        have hpb : (N + 1).choose b = N.choose (b - 1) + N.choose b := by
          simpa [Nat.sub_add_cancel hb1] using Nat.choose_succ_succ N (b - 1)
        by_cases hlN : l ≤ N
        · have hsub_succ : N + 1 - l = N - l + 1 := by omega
          have hqa : (N + 1 - l).choose a = (N - l).choose (a - 1) + (N - l).choose a := by
            rw [hsub_succ]
            simpa [Nat.sub_add_cancel ha1] using Nat.choose_succ_succ (N - l) (a - 1)
          have hqb : (N + 1 - l).choose b = (N - l).choose (b - 1) + (N - l).choose b := by
            rw [hsub_succ]
            simpa [Nat.sub_add_cancel hb1] using Nat.choose_succ_succ (N - l) (b - 1)
          have hite_split : ∀ x : ℕ,
              (if l ≤ x then (N + 1 - l).choose (x - l) else 0) =
                (if l ≤ x then (N - l).choose (x - l) else 0) +
                  (if l ≤ x - 1 then (N - l).choose (x - 1 - l) else 0) := by
            intro x
            rw [hsub_succ]
            by_cases hlx : l ≤ x
            · rw [ite_eq_left hlx, ite_eq_left hlx]
              rcases eq_or_lt_of_le hlx with rfl | hlt_lx
              · rw [Nat.sub_self, Nat.choose_zero_right, Nat.choose_zero_right,
                  ite_eq_right (by omega : ¬ l ≤ l - 1), add_zero]
              · rw [ite_eq_left (by omega : l ≤ x - 1)]
                have hp := Nat.choose_succ_succ (N - l) (x - 1 - l)
                rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one,
                  show x - 1 - l + 1 = x - l by omega] at hp
                omega
            · rw [ite_eq_right hlx, ite_eq_right hlx, ite_eq_right (by omega : ¬ l ≤ x - 1),
                add_zero]
          have hstep_N : N.choose b - (N - l).choose b +
              (if l ≤ a then (N - l).choose (a - l) else 0) ≤
              N.choose a - (N - l).choose a +
              (if l ≤ b then (N - l).choose (b - l) else 0) :=
            ih_d (Nat.le_add_right (a + b) d)
          have hprev : N.choose (b - 1) - (N - l).choose (b - 1) +
              (if l ≤ a - 1 then (N - l).choose (a - 1 - l) else 0) ≤
              N.choose (a - 1) - (N - l).choose (a - 1) +
              (if l ≤ b - 1 then (N - l).choose (b - 1 - l) else 0) :=
            ih_s ((a - 1) + (b - 1)) (by omega) (n := N) (l := l) rfl hl1
              (by omega) (by dsimp only [N]; omega)
          have hle_N1 : (N - l).choose (b - 1) ≤ N.choose (b - 1) :=
            Nat.choose_le_choose _ (Nat.sub_le N l)
          have hle_N2 : (N - l).choose (a - 1) ≤ N.choose (a - 1) :=
            Nat.choose_le_choose _ (Nat.sub_le N l)
          have hle_N3 : (N - l).choose b ≤ N.choose b :=
            Nat.choose_le_choose _ (Nat.sub_le N l)
          have hle_N4 : (N - l).choose a ≤ N.choose a :=
            Nat.choose_le_choose _ (Nat.sub_le N l)
          rw [hpa, hpb, hqa, hqb, hite_split a, hite_split b]
          have hsum := Nat.add_le_add hstep_N hprev
          omega
        · have hla_gt : ¬ l ≤ a := by dsimp only [N] at hlN; omega
          have hlb_gt : ¬ l ≤ b := by dsimp only [N] at hlN; omega
          have hlt_nb : N + 1 - l < b := by omega
          have hlt_na : N + 1 - l < a := by omega
          rw [Nat.choose_eq_zero_of_lt hlt_nb, Nat.choose_eq_zero_of_lt hlt_na,
            ite_eq_right hla_gt, ite_eq_right hlb_gt, tsub_zero, tsub_zero, add_zero, add_zero]
          exact choose_le_choose_of_add_le (N + 1) a b hba (by dsimp only [N]; omega)

/-- Specialization of `choose_swap_singleton_le_gen` when `1 ≤ l ≤ b ≤ a` and `a + b ≤ n`. -/
private lemma choose_swap_singleton_le {n a b l : ℕ} (hl1 : 1 ≤ l) (hlb : l ≤ b) (hba : b ≤ a)
    (hab : a + b ≤ n) :
    n.choose b - (n - l).choose b + (n - l).choose (a - l) ≤
      n.choose a - (n - l).choose a + (n - l).choose (b - l) := by
  have h := choose_swap_singleton_le_gen (a + b) rfl hl1 hba hab
  rwa [ite_eq_left (hlb.trans hba), ite_eq_left hlb] at h

/-- Endpoint symmetry inequality `n.choose b - (n - a - p).choose b ≤
n.choose a - (n - b - p).choose a` for `b ≤ a` and `a + b + p ≤ n`, proved by Pascal induction on
`n`. -/
private lemma choose_sub_choose_shift_le :
    ∀ (n a b p : ℕ), b ≤ a → a + b + p ≤ n →
      n.choose b - (n - a - p).choose b ≤ n.choose a - (n - b - p).choose a := by
  intro n
  induction n with
  | zero =>
    intro a b p _ habp
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0 hb0; simp
  | succ N ih =>
    intro a b p hba habp
    rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · rw [Nat.choose_zero_right, Nat.choose_zero_right, tsub_self]; exact Nat.zero_le _
    · have hb1 : 1 ≤ b := hb_pos
      have ha1 : 1 ≤ a := hb1.trans hba
      rcases eq_or_lt_of_le habp with heq_N | hlt_N
      · have h1 : N + 1 - a - p = b := by omega
        have h2 : N + 1 - b - p = a := by omega
        rw [h1, h2, Nat.choose_self, Nat.choose_self]
        exact Nat.sub_le_sub_right (choose_le_choose_of_add_le (N + 1) a b hba (by omega)) 1
      · have hpa : (N + 1).choose a = N.choose (a - 1) + N.choose a := by
          simpa [Nat.sub_add_cancel ha1] using Nat.choose_succ_succ N (a - 1)
        have hpb : (N + 1).choose b = N.choose (b - 1) + N.choose b := by
          simpa [Nat.sub_add_cancel hb1] using Nat.choose_succ_succ N (b - 1)
        have hqa : (N + 1 - b - p).choose a =
            (N - b - p).choose (a - 1) + (N - b - p).choose a := by
          rw [show N + 1 - b - p = N - b - p + 1 by omega]
          simpa [Nat.sub_add_cancel ha1] using Nat.choose_succ_succ (N - b - p) (a - 1)
        have hqb : (N + 1 - a - p).choose b =
            (N - a - p).choose (b - 1) + (N - a - p).choose b := by
          rw [show N + 1 - a - p = N - a - p + 1 by omega]
          simpa [Nat.sub_add_cancel hb1] using Nat.choose_succ_succ (N - a - p) (b - 1)
        have h1 := ih a b p hba (by omega)
        have h2 := ih (a - 1) (b - 1) (p + 1) (by omega) (by omega)
        rw [show N - (a - 1) - (p + 1) = N - a - p by omega,
          show N - (b - 1) - (p + 1) = N - b - p by omega] at h2
        have hle1 : (N - a - p).choose (b - 1) ≤ N.choose (b - 1) :=
          Nat.choose_le_choose _ (by omega)
        have hle2 : (N - a - p).choose b ≤ N.choose b :=
          Nat.choose_le_choose _ (by omega)
        have hle3 : (N - b - p).choose (a - 1) ≤ N.choose (a - 1) :=
          Nat.choose_le_choose _ (by omega)
        have hle4 : (N - b - p).choose a ≤ N.choose a :=
          Nat.choose_le_choose _ (by omega)
        rw [hpa, hpb, hqa, hqb]
        omega

/-- **Positive Resolution of Problem `Qianproblem` (Shi–Frankl–Qian, 2022)**:
Let `2 ≤ m`, `k : Fin m → ℕ` be antitone (`k_0 ≥ k_1 ≥ ⋯ ≥ k_{m-1} ≥ 1`), and
`k_0 + k_1 ≤ n`. For any non-empty cross-intersecting families `ℱ j ⊆ \binom{[n]}{k_j}`,
`∑ j, #(ℱ j) ≤ max (∑ j, (n - 1).choose (k j - 1))
  (n.choose (k 0) - (n - k (m - 1)).choose (k 0) +
    ∑_{j ≠ 0} (n - k (m - 1)).choose (k j - k (m - 1)))`. -/
theorem qian_problem {m n : ℕ} (hm : 2 ≤ m) {k : Fin m → ℕ}
    (hk_pos : ∀ j : Fin m, 1 ≤ k j) (hanti : Antitone k)
    (hn : k ⟨0, by omega⟩ + k ⟨1, by omega⟩ ≤ n)
    {ℱ : Fin m → Finset (Finset (Fin n))}
    (hsub : ∀ j : Fin m, ℱ j ⊆ (univ : Finset (Fin n)).powersetCard (k j))
    (hne : ∀ j : Fin m, (ℱ j).Nonempty)
    (hcross : IsCrossIntersectingSeq ℱ) :
    let idx₀ : Fin m := ⟨0, by omega⟩
    let idx_last : Fin m := ⟨m - 1, by omega⟩
    ∑ j : Fin m, #(ℱ j) ≤
      max (∑ j : Fin m, (n - 1).choose (k j - 1))
        (n.choose (k idx₀) - (n - k idx_last).choose (k idx₀) +
          ∑ j ∈ (univ : Finset (Fin m)).erase idx₀,
            (n - k idx_last).choose (k j - k idx_last)) := by
  intro idx₀ idx_last
  let idx₁ : Fin m := ⟨1, by omega⟩
  have h0_le : ∀ j : Fin m, idx₀ ≤ j := fun j ↦ Fin.mk_le_mk.mpr (Nat.zero_le _)
  have hn' : k idx₀ + k idx₁ ≤ n := hn
  let R : Fin m → Finset ℕ := fun j ↦ {k j}
  have hRne : ∀ j : Fin m, (R j).Nonempty := fun j ↦ singleton_nonempty (k j)
  have hR : ∀ j : Fin m, R j ⊆ Icc 1 n := fun j x hx ↦ by
    rw [mem_singleton.mp hx]
    have hle0 : k j ≤ k idx₀ := hanti (h0_le j)
    have h1_pos : 1 ≤ k idx₁ := hk_pos idx₁
    exact mem_Icc.mpr ⟨hk_pos j, by omega⟩
  have hn_k : (twoLargestMax m R).1 + (twoLargestMax m R).2 ≤ n := by
    rw [twoLargestMax_antitone hm hanti]; exact hn
  have hn_pos : 0 < n := by have := hk_pos idx₀; have := hk_pos idx₁; omega
  have hvalid : IsNonemptyCrossIntersecting R ℱ :=
    isNonemptyCrossIntersecting_iff.mpr
      ⟨fun j ↦ by rw [uniformFamily_singleton]; exact hsub j, hne, hcross⟩
  have hub := maintheorem_upper_bound hm hn_pos hRne hR hn_k hvalid
  refine hub.trans ?_
  have hstar : starSumBound m n R = ∑ j : Fin m, (n - 1).choose (k j - 1) := by
    rw [starSumBound_def]
    exact sum_congr rfl fun j _ ↦ sum_singleton _ _
  have hlast_ne0 : idx_last ≠ idx₀ := fun h ↦ by
    have hv := Fin.ext_iff.mp h; dsimp [idx₀, idx_last] at hv; omega
  have h0_other : otherMaxMin m R idx₀ = k idx_last := by
    refine _root_.le_antisymm ?_ ?_
    · have := otherMaxMin_le hRne hlast_ne0
      rwa [max'_singleton] at this
    · obtain ⟨j, _, hj⟩ := exists_eq_otherMaxMin hm hRne idx₀
      rw [← hj, max'_singleton]
      exact hanti (Fin.mk_le_mk.mpr (by have := j.isLt; omega))
  have hm0_eq : mConfigSum m n (k idx_last) R idx₀ =
      n.choose (k idx₀) - (n - k idx_last).choose (k idx₀) +
        ∑ j ∈ (univ : Finset (Fin m)).erase idx₀,
          (n - k idx_last).choose (k j - k idx_last) := by
    have hkl_le_n : k idx_last ≤ n := (mem_Icc.mp (hR idx_last (mem_singleton_self _))).2
    rw [mConfigSum_eq_sum_choose hkl_le_n, sum_singleton]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_singleton, ite_eq_left (hanti (Fin.mk_le_mk.mpr (by have := j.isLt; omega)))]
  have htarget_eq : max (∑ j : Fin m, (n - 1).choose (k j - 1))
      (n.choose (k idx₀) - (n - k idx_last).choose (k idx₀) +
        ∑ j ∈ (univ : Finset (Fin m)).erase idx₀,
          (n - k idx_last).choose (k j - k idx_last)) =
      max (starSumBound m n R) (mConfigSum m n (otherMaxMin m R idx₀) R idx₀) := by
    rw [hstar, h0_other, hm0_eq]
  rw [htarget_eq, mainBound_def]
  refine max_le (le_max_left _ _) (Finset.sup_le fun γ _ ↦ ?_)
  by_cases hγ0 : γ = idx₀
  · rw [hγ0]; exact le_max_right _ _
  · set l := otherMaxMin m R γ
    have hl1 : 1 ≤ l := one_le_otherMaxMin hm hRne hR γ
    have hl_le_n : l ≤ n := by
      have h0_le_l : l ≤ k idx₀ := by
        have := otherMaxMin_le hRne (Ne.symm hγ0)
        rwa [max'_singleton] at this
      have := (mem_Icc.mp (hR idx₀ (mem_singleton_self _))).2
      omega
    by_cases hl_le_last : l ≤ k idx_last
    · have hcmp_γ0 : mConfigSum m n l R γ ≤ mConfigSum m n l R idx₀ := by
        rw [mConfigSum_eq_sum_choose hl_le_n, mConfigSum_eq_sum_choose hl_le_n,
          sum_singleton, sum_singleton,
          ← add_sum_erase ((univ : Finset (Fin m)).erase γ) _
            (mem_erase.mpr ⟨Ne.symm hγ0, mem_univ idx₀⟩),
          ← add_sum_erase ((univ : Finset (Fin m)).erase idx₀) _
            (mem_erase.mpr ⟨hγ0, mem_univ γ⟩)]
        have herase_eq : (((univ : Finset (Fin m)).erase γ).erase idx₀) =
            (((univ : Finset (Fin m)).erase idx₀).erase γ) := by
          ext x; simp [and_comm]
        rw [herase_eq]
        have hγ_ge_l : l ≤ k γ :=
          hl_le_last.trans (hanti (Fin.mk_le_mk.mpr (by have := γ.isLt; omega)))
        have h0_ge_l : l ≤ k idx₀ := hγ_ge_l.trans (hanti (h0_le γ))
        rw [sum_singleton, ite_eq_left h0_ge_l, sum_singleton, ite_eq_left hγ_ge_l]
        have hγ_le_1 : k γ ≤ k idx₁ := hanti (Fin.mk_le_mk.mpr
          (Nat.pos_of_ne_zero fun hz ↦ hγ0 (Fin.ext hz)))
        have hswap := choose_swap_singleton_le (n := n) hl1 hγ_ge_l (hanti (h0_le γ))
          (by dsimp only [idx₀, idx₁] at *; omega)
        omega
      have hl_le_other0 : l ≤ otherMaxMin m R idx₀ := h0_other ▸ hl_le_last
      exact hcmp_γ0.trans (maximal_f hm hn_pos hRne hR hn_k idx₀ hl1 hl_le_other0).1
    · push Not at hl_le_last
      have hγ_eq_last : γ = idx_last := by
        by_contra hne_last
        have hle := otherMaxMin_le hRne (Ne.symm hne_last)
        rw [max'_singleton] at hle
        omega
      set a := k idx₀
      set b := k idx_last
      have hba : b ≤ a := hanti (h0_le idx_last)
      have hab : a + b ≤ n := by
        have hb_le_1 : b ≤ k idx₁ :=
          hanti (Fin.mk_le_mk.mpr (by omega : 1 ≤ m - 1))
        dsimp only [a, b, idx₀, idx₁] at *
        omega
      let R2 : Fin 2 → Finset ℕ := fun i ↦ if i = 0 then {b} else {a}
      have hR2_0 : R2 0 = {b} := rfl
      have hR2_1 : R2 1 = {a} := rfl
      have hR2ne : ∀ i : Fin 2, (R2 i).Nonempty := fun i ↦ by
        fin_cases i
        · exact hR2_0 ▸ singleton_nonempty b
        · exact hR2_1 ▸ singleton_nonempty a
      have hR2 : ∀ i : Fin 2, R2 i ⊆ Icc 1 n := fun i x hx ↦ by
        fin_cases i
        · change x ∈ R2 0 at hx; rw [hR2_0, mem_singleton] at hx; rw [hx]
          exact hR idx_last (mem_singleton_self b)
        · change x ∈ R2 1 at hx; rw [hR2_1, mem_singleton] at hx; rw [hx]
          exact hR idx₀ (mem_singleton_self a)
      have hn_k2 : (twoLargestMax 2 R2).1 + (twoLargestMax 2 R2).2 ≤ n := by
        obtain ⟨i₁, i₂, hi₁₂, hi₁, hi₂, _⟩ := twoLargestMax_spec (by omega) hR2ne
        have hpair : (i₁ = 0 ∧ i₂ = 1) ∨ (i₁ = 1 ∧ i₂ = 0) := by
          fin_cases i₁ <;> fin_cases i₂ <;> simp_all
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [← hi₁, ← hi₂, show (R2 0).max' (hR2ne 0) = b from by simp [hR2_0],
            show (R2 1).max' (hR2ne 1) = a from by simp [hR2_1]]
          omega
        · rw [← hi₁, ← hi₂, show (R2 1).max' (hR2ne 1) = a from by simp [hR2_1],
            show (R2 0).max' (hR2ne 0) = b from by simp [hR2_0]]
          exact hab
      have hother2 : otherMaxMin 2 R2 0 = a := by
        obtain ⟨j, hj0, hj⟩ := exists_eq_otherMaxMin (by omega) hR2ne 0
        have hj1 : j = 1 := by fin_cases j <;> simp_all
        rw [← hj]; subst hj1; simp [hR2_1]
      have hl_le_a : l ≤ a := by
        have := otherMaxMin_le hRne (Ne.symm hγ0)
        rwa [max'_singleton] at this
      have hl_le_other2 : l ≤ otherMaxMin 2 R2 0 := hother2.symm ▸ hl_le_a
      have hmf2 := (maximal_f (by omega) hn_pos hR2ne hR2 hn_k2 0 hl1 hl_le_other2).1
      have hsum_erase2 : ∀ f : Fin 2 → ℕ, ∑ α ∈ (univ : Finset (Fin 2)).erase 0, f α = f 1 := by
        intro f
        have her : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
        rw [her, sum_singleton]
      have hm2_l : mConfigSum 2 n l R2 0 =
          n.choose b - (n - l).choose b + (n - l).choose (a - l) := by
        rw [mConfigSum_eq_sum_choose hl_le_n, hsum_erase2, hR2_0, hR2_1,
          sum_singleton, sum_singleton, ite_eq_left hl_le_a]
      have hm2_a : mConfigSum 2 n (otherMaxMin 2 R2 0) R2 0 =
          n.choose b - (n - a).choose b + 1 := by
        have ha_le_n : a ≤ n := by omega
        rw [hother2, mConfigSum_eq_sum_choose ha_le_n, hsum_erase2, hR2_0, hR2_1,
          sum_singleton, sum_singleton, ite_eq_left le_rfl, Nat.sub_self, Nat.choose_zero_right]
      have hst2 : starSumBound 2 n R2 = (n - 1).choose (b - 1) + (n - 1).choose (a - 1) := by
        have huniv2 : (univ : Finset (Fin 2)) = {0, 1} := by decide
        rw [starSumBound_def, huniv2, sum_pair (by decide), hR2_0, hR2_1,
          sum_singleton, sum_singleton]
      rw [hm2_l, hst2, hm2_a] at hmf2
      have hm_γ_split : mConfigSum m n l R γ =
          (n.choose b - (n - l).choose b + (n - l).choose (a - l)) +
            ∑ j ∈ ((univ : Finset (Fin m)).erase γ).erase idx₀,
              (n - l).choose (k j - l) := by
        rw [mConfigSum_eq_sum_choose hl_le_n, hγ_eq_last, sum_singleton,
          ← add_sum_erase ((univ : Finset (Fin m)).erase idx_last) _
            (mem_erase.mpr ⟨Ne.symm hlast_ne0, mem_univ idx₀⟩)]
        have h0_sum : ∑ b' ∈ R idx₀, (if l ≤ b' then (n - l).choose (b' - l) else 0) =
            (n - l).choose (a - l) := by
          change ∑ b' ∈ ({a} : Finset ℕ), (if l ≤ b' then (n - l).choose (b' - l) else 0) =
            (n - l).choose (a - l)
          rw [sum_singleton, ite_eq_left hl_le_a]
        have hrest_sum : ∑ α ∈ ((univ : Finset (Fin m)).erase idx_last).erase idx₀,
            ∑ b' ∈ R α, (if l ≤ b' then (n - l).choose (b' - l) else 0) =
            ∑ j ∈ ((univ : Finset (Fin m)).erase idx_last).erase idx₀,
              (n - l).choose (k j - l) := by
          refine sum_congr rfl fun j hj ↦ ?_
          have hj_ne : j ≠ γ := hγ_eq_last ▸ (mem_erase.mp (mem_erase.mp hj).2).1
          have hl_kj : l ≤ k j := by
            have := otherMaxMin_le hRne hj_ne; rwa [max'_singleton] at this
          rw [sum_singleton, ite_eq_left hl_kj]
        rw [h0_sum, hrest_sum, ← add_assoc]
      have htail_star : ∑ j ∈ ((univ : Finset (Fin m)).erase γ).erase idx₀,
          (n - l).choose (k j - l) ≤
          ∑ j ∈ ((univ : Finset (Fin m)).erase γ).erase idx₀,
            (n - 1).choose (k j - 1) := by
        refine sum_le_sum fun j hj ↦ ?_
        have hj_ne : j ≠ γ := (mem_erase.mp (mem_erase.mp hj).2).1
        have hl_kj : l ≤ k j := by
          have := otherMaxMin_le hRne hj_ne; rwa [max'_singleton] at this
        have hsub_eq : (n - 1) - (k j - 1) = (n - l) - (k j - l) := by omega
        have hkj_le_n : k j ≤ n := (mem_Icc.mp (hR j (mem_singleton_self _))).2
        rw [← Nat.choose_symm (by omega : k j - l ≤ n - l),
          ← Nat.choose_symm (by omega : k j - 1 ≤ n - 1), hsub_eq]
        exact Nat.choose_le_choose _ (by omega)
      have htail_m0 : ∑ j ∈ ((univ : Finset (Fin m)).erase γ).erase idx₀,
          (n - l).choose (k j - l) ≤
          ∑ j ∈ ((univ : Finset (Fin m)).erase γ).erase idx₀,
            (n - b).choose (k j - b) := by
        refine sum_le_sum fun j hj ↦ ?_
        have hj_ne : j ≠ γ := (mem_erase.mp (mem_erase.mp hj).2).1
        have hl_kj : l ≤ k j := by
          have := otherMaxMin_le hRne hj_ne; rwa [max'_singleton] at this
        have hb_kj : b ≤ k j := by omega
        have hkj_le_n : k j ≤ n := (mem_Icc.mp (hR j (mem_singleton_self _))).2
        rw [← Nat.choose_symm (by omega : k j - l ≤ n - l),
          ← Nat.choose_symm (by omega : k j - b ≤ n - b),
          show (n - l) - (k j - l) = (n - b) - (k j - b) by omega]
        exact Nat.choose_le_choose _ (by omega)
      rcases le_max_iff.mp hmf2 with hle_st | hle_end
      · refine le_max_of_le_left ?_
        have hst_split : starSumBound m n R =
            ((n - 1).choose (b - 1) + (n - 1).choose (a - 1)) +
              ∑ j ∈ ((univ : Finset (Fin m)).erase γ).erase idx₀,
                (n - 1).choose (k j - 1) := by
          rw [hstar, ← add_sum_erase (univ : Finset (Fin m)) _ (mem_univ γ),
            ← add_sum_erase ((univ : Finset (Fin m)).erase γ) _
              (mem_erase.mpr ⟨Ne.symm hγ0, mem_univ idx₀⟩), hγ_eq_last, ← add_assoc]
        rw [hm_γ_split, hst_split]
        exact Nat.add_le_add hle_st htail_star
      · refine le_max_of_le_right ?_
        have hend_cmp := choose_sub_choose_shift_le n a b 0 hba (by omega)
        rw [Nat.sub_zero, Nat.sub_zero] at hend_cmp
        have hm0_split : mConfigSum m n (otherMaxMin m R idx₀) R idx₀ =
            (n.choose a - (n - b).choose a + 1) +
              ∑ j ∈ ((univ : Finset (Fin m)).erase γ).erase idx₀,
                (n - b).choose (k j - b) := by
          rw [h0_other, hm0_eq,
            ← add_sum_erase ((univ : Finset (Fin m)).erase idx₀) _
              (mem_erase.mpr ⟨hγ0, mem_univ γ⟩)]
          have herase_eq : (((univ : Finset (Fin m)).erase idx₀).erase γ) =
              (((univ : Finset (Fin m)).erase γ).erase idx₀) := by
            ext x; simp [and_comm]
          rw [herase_eq, hγ_eq_last]
          have h1_term : (n - b).choose (k idx_last - b) = 1 := by
            change (n - b).choose (b - b) = 1
            rw [Nat.sub_self, Nat.choose_zero_right]
          rw [h1_term, ← add_assoc]
        rw [hm_γ_split, hm0_split]
        exact Nat.add_le_add (hle_end.trans (Nat.add_le_add_right hend_cmp 1)) htail_m0

end QianCorollaries

/-! ### 2. Section 4 Open Problems on Cross-`t`-Intersecting Families -/

section CrossTOpenProblems

/-- Sequence of families `ℱ : Fin m → Finset (Finset (Fin n))` that are pairwise
cross-`t`-intersecting (`t ≤ #(A ∩ B)` whenever `i ≠ j`, `A ∈ ℱ i`, `B ∈ ℱ j`). -/
def IsCrossTIntersectingSeq {m n : ℕ} (t : ℕ)
    (ℱ : Fin m → Finset (Finset (Fin n))) : Prop :=
  ∀ i j : Fin m, i ≠ j → ∀ ⦃A : Finset (Fin n)⦄, A ∈ ℱ i →
    ∀ ⦃B : Finset (Fin n)⦄, B ∈ ℱ j → t ≤ #(A ∩ B)

/-- Definitional unfolding of `IsCrossTIntersectingSeq`. -/
theorem isCrossTIntersectingSeq_def {m n : ℕ} (t : ℕ)
    (ℱ : Fin m → Finset (Finset (Fin n))) :
    IsCrossTIntersectingSeq t ℱ =
      (∀ i j : Fin m, i ≠ j → ∀ ⦃A : Finset (Fin n)⦄, A ∈ ℱ i →
        ∀ ⦃B : Finset (Fin n)⦄, B ∈ ℱ j → t ≤ #(A ∩ B)) := by rfl

/-- Unfolding equivalence for `IsCrossTIntersectingSeq`. -/
@[grind =] theorem isCrossTIntersectingSeq_iff {m n : ℕ} {t : ℕ}
    {ℱ : Fin m → Finset (Finset (Fin n))} :
    IsCrossTIntersectingSeq t ℱ ↔
      ∀ i j : Fin m, i ≠ j → ∀ ⦃A : Finset (Fin n)⦄, A ∈ ℱ i →
        ∀ ⦃B : Finset (Fin n)⦄, B ∈ ℱ j → t ≤ #(A ∩ B) := by rfl

/-- At `t = 1`, `IsCrossTIntersectingSeq 1 ℱ` coincides with `IsCrossIntersectingSeq ℱ`. -/
@[simp] theorem isCrossTIntersectingSeq_one_iff {m n : ℕ}
    {ℱ : Fin m → Finset (Finset (Fin n))} :
    IsCrossTIntersectingSeq 1 ℱ ↔ IsCrossIntersectingSeq ℱ := by
  rw [isCrossTIntersectingSeq_iff, isCrossIntersectingSeq_iff_ne]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦
    forall_congr' fun A ↦ imp_congr_right fun _ ↦ forall_congr' fun B ↦ imp_congr_right fun _ ↦ ?_
  rw [Nat.one_le_iff_ne_zero, card_ne_zero, ← not_disjoint_iff_nonempty_inter]

/-- Non-empty cross-`t`-intersecting sequence `ℱ i ⊆ uniformFamily n (R i)`. -/
def IsNonemptyCrossTIntersecting {m n : ℕ} (t : ℕ) (R : Fin m → Finset ℕ)
    (ℱ : Fin m → Finset (Finset (Fin n))) : Prop :=
  (∀ i : Fin m, ℱ i ⊆ uniformFamily n (R i)) ∧
    (∀ i : Fin m, (ℱ i).Nonempty) ∧
    IsCrossTIntersectingSeq t ℱ

/-- Definitional unfolding of `IsNonemptyCrossTIntersecting`. -/
theorem isNonemptyCrossTIntersecting_def {m n : ℕ} (t : ℕ) (R : Fin m → Finset ℕ)
    (ℱ : Fin m → Finset (Finset (Fin n))) :
    IsNonemptyCrossTIntersecting t R ℱ =
      ((∀ i : Fin m, ℱ i ⊆ uniformFamily n (R i)) ∧
        (∀ i : Fin m, (ℱ i).Nonempty) ∧
        IsCrossTIntersectingSeq t ℱ) := by rfl

/-- Unfolding equivalence for `IsNonemptyCrossTIntersecting`. -/
@[grind =] theorem isNonemptyCrossTIntersecting_iff {m n : ℕ} {t : ℕ}
    {R : Fin m → Finset ℕ} {ℱ : Fin m → Finset (Finset (Fin n))} :
    IsNonemptyCrossTIntersecting t R ℱ ↔
      (∀ i : Fin m, ℱ i ⊆ uniformFamily n (R i)) ∧
        (∀ i : Fin m, (ℱ i).Nonempty) ∧
        IsCrossTIntersectingSeq t ℱ := by rfl

/-- At `t = 1`, `IsNonemptyCrossTIntersecting 1 R ℱ` coincides with
`IsNonemptyCrossIntersecting R ℱ`. -/
@[simp] theorem isNonemptyCrossTIntersecting_one_iff {m n : ℕ}
    {R : Fin m → Finset ℕ} {ℱ : Fin m → Finset (Finset (Fin n))} :
    IsNonemptyCrossTIntersecting 1 R ℱ ↔ IsNonemptyCrossIntersecting R ℱ := by
  rw [isNonemptyCrossTIntersecting_iff, isNonemptyCrossIntersecting_iff,
    isCrossTIntersectingSeq_one_iff]

/-- **Section 4, Open Problem 1 (Shi–Frankl–Qian Cross-`t`-Intersecting Problem, 2022)**
(`main.tex`, lines 506–511):
For `m ≥ 2`, `t ≥ 1`, positive integers `k_1 ≥ k_2 ≥ ⋯ ≥ k_m ≥ t`, and
`n ≥ k_1 + k_2 - t + 1`, does every sequence of non-empty cross-`t`-intersecting families
`ℱ_j ⊆ \binom{[n]}{k_j}` satisfy
`∑ j, |ℱ_j| ≤ max (∑ j, \binom{n - t}{k_j - t})
  (\binom{n}{k_1} - ∑_{i=0}^{t-1} \binom{k_m}{i} \binom{n - k_m}{k_1 - i} +
    ∑_{j=2}^m \binom{n - k_m}{k_j - k_m})`? -/
def ShiFranklQianCrossTProblem (t : ℕ) : Prop :=
  1 ≤ t →
    ∀ (m n : ℕ) (hm : 2 ≤ m) (k : Fin m → ℕ),
      (∀ j : Fin m, t ≤ k j) →
      Antitone k →
      k ⟨0, by omega⟩ + k ⟨1, by omega⟩ + 1 ≤ n + t →
      ∀ ℱ : Fin m → Finset (Finset (Fin n)),
        (∀ j : Fin m, ℱ j ⊆ (univ : Finset (Fin n)).powersetCard (k j)) →
        (∀ j : Fin m, (ℱ j).Nonempty) →
        IsCrossTIntersectingSeq t ℱ →
        let idx₀ : Fin m := ⟨0, by omega⟩
        let idx_last : Fin m := ⟨m - 1, by omega⟩
        ∑ j : Fin m, #(ℱ j) ≤
          max (∑ j : Fin m, (n - t).choose (k j - t))
            (n.choose (k idx₀) -
              (∑ i ∈ range t, (k idx_last).choose i * (n - k idx_last).choose (k idx₀ - i)) +
              ∑ j ∈ (univ : Finset (Fin m)).erase idx₀,
                (n - k idx_last).choose (k j - k idx_last))

/-- Definitional unfolding of `ShiFranklQianCrossTProblem`. -/
theorem shiFranklQianCrossTProblem_def (t : ℕ) :
    ShiFranklQianCrossTProblem t =
      (1 ≤ t →
        ∀ (m n : ℕ) (hm : 2 ≤ m) (k : Fin m → ℕ),
          (∀ j : Fin m, t ≤ k j) →
          Antitone k →
          k ⟨0, by omega⟩ + k ⟨1, by omega⟩ + 1 ≤ n + t →
          ∀ ℱ : Fin m → Finset (Finset (Fin n)),
            (∀ j : Fin m, ℱ j ⊆ (univ : Finset (Fin n)).powersetCard (k j)) →
            (∀ j : Fin m, (ℱ j).Nonempty) →
            IsCrossTIntersectingSeq t ℱ →
            let idx₀ : Fin m := ⟨0, by omega⟩
            let idx_last : Fin m := ⟨m - 1, by omega⟩
            ∑ j : Fin m, #(ℱ j) ≤
              max (∑ j : Fin m, (n - t).choose (k j - t))
                (n.choose (k idx₀) -
                  (∑ i ∈ range t, (k idx_last).choose i * (n - k idx_last).choose (k idx₀ - i)) +
                  ∑ j ∈ (univ : Finset (Fin m)).erase idx₀,
                    (n - k idx_last).choose (k j - k idx_last))) := by rfl

/-- Unfolding equivalence for `ShiFranklQianCrossTProblem`. -/
@[grind =] theorem shiFranklQianCrossTProblem_iff {t : ℕ} :
    ShiFranklQianCrossTProblem t ↔
      (1 ≤ t →
        ∀ (m n : ℕ) (hm : 2 ≤ m) (k : Fin m → ℕ),
          (∀ j : Fin m, t ≤ k j) →
          Antitone k →
          k ⟨0, by omega⟩ + k ⟨1, by omega⟩ + 1 ≤ n + t →
          ∀ ℱ : Fin m → Finset (Finset (Fin n)),
            (∀ j : Fin m, ℱ j ⊆ (univ : Finset (Fin n)).powersetCard (k j)) →
            (∀ j : Fin m, (ℱ j).Nonempty) →
            IsCrossTIntersectingSeq t ℱ →
            let idx₀ : Fin m := ⟨0, by omega⟩
            let idx_last : Fin m := ⟨m - 1, by omega⟩
            ∑ j : Fin m, #(ℱ j) ≤
              max (∑ j : Fin m, (n - t).choose (k j - t))
                (n.choose (k idx₀) -
                  (∑ i ∈ range t, (k idx_last).choose i * (n - k idx_last).choose (k idx₀ - i)) +
                  ∑ j ∈ (univ : Finset (Fin m)).erase idx₀,
                    (n - k idx_last).choose (k j - k idx_last))) := by rfl

/-- At `t = 1`, `ShiFranklQianCrossTProblem 1` holds unconditionally by `qian_problem`. -/
theorem shiFranklQianCrossTProblem_one : ShiFranklQianCrossTProblem 1 := by
  intro _ m n hm k hk hanti hn_t ℱ hsub hne hcross
  rw [isCrossTIntersectingSeq_one_iff] at hcross
  have h1 := qian_problem hm hk hanti (by omega) hsub hne hcross
  simpa [range_one, sum_singleton, Nat.choose_zero_right, one_mul, Nat.sub_zero] using h1

/-- Minimum element `k₃ = min {x ∈ R_j : 1 ≤ j ≤ m}` across all size sets `R_j`. -/
def globalMinSize (m : ℕ) (R : Fin m → Finset ℕ) : ℕ :=
  let S := (univ : Finset (Fin m)).biUnion R
  if h : S.Nonempty then S.min' h else 0

/-- Definitional unfolding of `globalMinSize`. -/
theorem globalMinSize_def (m : ℕ) (R : Fin m → Finset ℕ) :
    globalMinSize m R =
      (let S := (univ : Finset (Fin m)).biUnion R
       if h : S.Nonempty then S.min' h else 0) := by rfl

/-- Ahlswede–Khachatrian-type `r`-configuration bound expression in Section 4, Problem 2. -/
def akCrossTBound (m n t : ℕ) (R : Fin m → Finset ℕ) : ℕ :=
  (Icc 0 (globalMinSize m R - t)).sup fun r ↦
    ∑ j : Fin m, ∑ a ∈ R j, ∑ i ∈ Icc r (2 * r),
      if t + i ≤ a then (t + 2 * r).choose (t + i) * (n - t - 2 * r).choose (a - t - i) else 0

/-- Definitional unfolding of `akCrossTBound`. -/
theorem akCrossTBound_def (m n t : ℕ) (R : Fin m → Finset ℕ) :
    akCrossTBound m n t R =
      ((Icc 0 (globalMinSize m R - t)).sup fun r ↦
        ∑ j : Fin m, ∑ a ∈ R j, ∑ i ∈ Icc r (2 * r),
          if t + i ≤ a then (t + 2 * r).choose (t + i) * (n - t - 2 * r).choose (a - t - i)
          else 0) := by rfl

/-- Generalized `ℳ₁`/`ℳ₂` cross-`t`-intersecting sum expression at threshold `k` and index `γ` in
Section 4, Problem 2. -/
def crossTMConfigSum (m n t k : ℕ) (R : Fin m → Finset ℕ) (γ : Fin m) : ℕ :=
  (∑ a ∈ R γ, ∑ c ∈ Icc t a,
      if c ≤ a then k.choose c * (n - k).choose (a - c) else 0) +
    ∑ j ∈ (univ : Finset (Fin m)).erase γ, ∑ b ∈ R j,
      if k ≤ b then (n - k).choose (b - k) else 0

/-- Definitional unfolding of `crossTMConfigSum`. -/
theorem crossTMConfigSum_def (m n t k : ℕ) (R : Fin m → Finset ℕ) (γ : Fin m) :
    crossTMConfigSum m n t k R γ =
      (∑ a ∈ R γ, ∑ c ∈ Icc t a,
          if c ≤ a then k.choose c * (n - k).choose (a - c) else 0) +
        ∑ j ∈ (univ : Finset (Fin m)).erase γ, ∑ b ∈ R j,
          if k ≤ b then (n - k).choose (b - k) else 0 := by rfl

/-- **Section 4, Open Problem 2 — Repaired `otherMaxMin` Formulation** (`main.tex`, lines 515–520,
with `otherMaxMin` replacing `paperKMin`):
For `m ≥ 2`, `t ≥ 1`, non-empty `R_j ⊆ Icc t n`, and `n ≥ k₁ + k₂ - t + 1`, does every sequence of
non-empty cross-`t`-intersecting families `ℱ_j ⊆ uniformFamily n (R_j)` satisfy
`∑ j, #(ℱ_j) ≤ max (akCrossTBound m n t R) (sup_γ crossTMConfigSum m n t (otherMaxMin m R γ) R γ)`?
-/
def GeneralizedNonUniformCrossTProblem (t : ℕ) : Prop :=
  1 ≤ t →
    ∀ (m n : ℕ), 2 ≤ m → 0 < n →
      ∀ R : Fin m → Finset ℕ,
        (∀ j : Fin m, (R j).Nonempty) →
        (∀ j : Fin m, R j ⊆ Icc t n) →
        (twoLargestMax m R).1 + (twoLargestMax m R).2 + 1 ≤ n + t →
        ∀ ℱ : Fin m → Finset (Finset (Fin n)),
          IsNonemptyCrossTIntersecting t R ℱ →
          ∑ j : Fin m, #(ℱ j) ≤
            max (akCrossTBound m n t R)
              ((univ : Finset (Fin m)).sup fun γ ↦
                crossTMConfigSum m n t (otherMaxMin m R γ) R γ)

/-- Definitional unfolding of `GeneralizedNonUniformCrossTProblem`. -/
theorem generalizedNonUniformCrossTProblem_def (t : ℕ) :
    GeneralizedNonUniformCrossTProblem t =
      (1 ≤ t →
        ∀ (m n : ℕ), 2 ≤ m → 0 < n →
          ∀ R : Fin m → Finset ℕ,
            (∀ j : Fin m, (R j).Nonempty) →
            (∀ j : Fin m, R j ⊆ Icc t n) →
            (twoLargestMax m R).1 + (twoLargestMax m R).2 + 1 ≤ n + t →
            ∀ ℱ : Fin m → Finset (Finset (Fin n)),
              IsNonemptyCrossTIntersecting t R ℱ →
              ∑ j : Fin m, #(ℱ j) ≤
                max (akCrossTBound m n t R)
                  ((univ : Finset (Fin m)).sup fun γ ↦
                    crossTMConfigSum m n t (otherMaxMin m R γ) R γ)) := by rfl

/-- Unfolding equivalence for `GeneralizedNonUniformCrossTProblem`. -/
@[grind =] theorem generalizedNonUniformCrossTProblem_iff {t : ℕ} :
    GeneralizedNonUniformCrossTProblem t ↔
      (1 ≤ t →
        ∀ (m n : ℕ), 2 ≤ m → 0 < n →
          ∀ R : Fin m → Finset ℕ,
            (∀ j : Fin m, (R j).Nonempty) →
            (∀ j : Fin m, R j ⊆ Icc t n) →
            (twoLargestMax m R).1 + (twoLargestMax m R).2 + 1 ≤ n + t →
            ∀ ℱ : Fin m → Finset (Finset (Fin n)),
              IsNonemptyCrossTIntersecting t R ℱ →
              ∑ j : Fin m, #(ℱ j) ≤
                max (akCrossTBound m n t R)
                  ((univ : Finset (Fin m)).sup fun γ ↦
                    crossTMConfigSum m n t (otherMaxMin m R γ) R γ)) := by rfl

/-- **Section 4, Open Problem 2 — Literal Source `paperKMin` Formulation** (`main.tex`,
lines 515–520, using `paperKMin m R γ`). -/
def GeneralizedNonUniformCrossTProblemPaper (t : ℕ) : Prop :=
  1 ≤ t →
    ∀ (m n : ℕ), 2 ≤ m → 0 < n →
      ∀ R : Fin m → Finset ℕ,
        (∀ j : Fin m, (R j).Nonempty) →
        (∀ j : Fin m, R j ⊆ Icc t n) →
        (twoLargestMax m R).1 + (twoLargestMax m R).2 + 1 ≤ n + t →
        ∀ ℱ : Fin m → Finset (Finset (Fin n)),
          IsNonemptyCrossTIntersecting t R ℱ →
          ∑ j : Fin m, #(ℱ j) ≤
            max (akCrossTBound m n t R)
              ((univ : Finset (Fin m)).sup fun γ ↦
                crossTMConfigSum m n t (paperKMin m R γ) R γ)

/-- Definitional unfolding of `GeneralizedNonUniformCrossTProblemPaper`. -/
theorem generalizedNonUniformCrossTProblemPaper_def (t : ℕ) :
    GeneralizedNonUniformCrossTProblemPaper t =
      (1 ≤ t →
        ∀ (m n : ℕ), 2 ≤ m → 0 < n →
          ∀ R : Fin m → Finset ℕ,
            (∀ j : Fin m, (R j).Nonempty) →
            (∀ j : Fin m, R j ⊆ Icc t n) →
            (twoLargestMax m R).1 + (twoLargestMax m R).2 + 1 ≤ n + t →
            ∀ ℱ : Fin m → Finset (Finset (Fin n)),
              IsNonemptyCrossTIntersecting t R ℱ →
              ∑ j : Fin m, #(ℱ j) ≤
                max (akCrossTBound m n t R)
                  ((univ : Finset (Fin m)).sup fun γ ↦
                    crossTMConfigSum m n t (paperKMin m R γ) R γ)) := by rfl

/-- Unfolding equivalence for `GeneralizedNonUniformCrossTProblemPaper`. -/
@[grind =] theorem generalizedNonUniformCrossTProblemPaper_iff {t : ℕ} :
    GeneralizedNonUniformCrossTProblemPaper t ↔
      (1 ≤ t →
        ∀ (m n : ℕ), 2 ≤ m → 0 < n →
          ∀ R : Fin m → Finset ℕ,
            (∀ j : Fin m, (R j).Nonempty) →
            (∀ j : Fin m, R j ⊆ Icc t n) →
            (twoLargestMax m R).1 + (twoLargestMax m R).2 + 1 ≤ n + t →
            ∀ ℱ : Fin m → Finset (Finset (Fin n)),
              IsNonemptyCrossTIntersecting t R ℱ →
              ∑ j : Fin m, #(ℱ j) ≤
                max (akCrossTBound m n t R)
                  ((univ : Finset (Fin m)).sup fun γ ↦
                    crossTMConfigSum m n t (paperKMin m R γ) R γ)) := by rfl

/-- On singleton size sets `R j = {k j}`, the literal `paperKMin` bound in Section 4 Problem 2
equals the repaired `otherMaxMin` bound. -/
theorem crossTMConfigSum_paperKMin_eq_of_singleton {m n t : ℕ} (hm : 2 ≤ m) (k : Fin m → ℕ) :
    let R : Fin m → Finset ℕ := fun j ↦ {k j}
    max (akCrossTBound m n t R)
        ((univ : Finset (Fin m)).sup fun γ ↦ crossTMConfigSum m n t (paperKMin m R γ) R γ) =
      max (akCrossTBound m n t R)
        ((univ : Finset (Fin m)).sup fun γ ↦ crossTMConfigSum m n t (otherMaxMin m R γ) R γ) := by
  intro R
  congr 2
  ext γ
  rw [paperKMin_eq_otherMaxMin_of_singleton hm k γ]

/-- At `t = 1`, `GeneralizedNonUniformCrossTProblem 1` holds unconditionally by Theorem
`maintheorem`. -/
theorem generalizedNonUniformCrossTProblem_one : GeneralizedNonUniformCrossTProblem 1 := by
  intro _ m n hm hn R hRne hR hn_t ℱ hℱ
  rw [isNonemptyCrossTIntersecting_one_iff] at hℱ
  have hub := maintheorem_upper_bound hm hn hRne hR (by omega) hℱ
  refine hub.trans ?_
  rw [mainBound_def]
  refine max_le ?_ ?_
  · refine le_max_of_le_left ?_
    rw [akCrossTBound_def]
    set S_r : Finset ℕ := Icc 0 (globalMinSize m R - 1)
    set F_r : ℕ → ℕ := fun r ↦ ∑ j : Fin m, ∑ a ∈ R j, ∑ i ∈ Icc r (2 * r),
      if 1 + i ≤ a then (1 + 2 * r).choose (1 + i) * (n - 1 - 2 * r).choose (a - 1 - i) else 0
    have h0_mem : 0 ∈ S_r := mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
    have hr0 : F_r 0 = starSumBound m n R := by
      dsimp only [F_r]
      rw [starSumBound_def]
      refine sum_congr rfl fun j _ ↦ sum_congr rfl fun a ha ↦ ?_
      have ha1 : 1 ≤ a := (mem_Icc.mp (hR j ha)).1
      simp [ha1]
    rw [← hr0]
    exact le_sup (s := S_r) (f := F_r) h0_mem
  · refine le_max_of_le_right (Finset.sup_le fun γ _ ↦ ?_)
    set k := otherMaxMin m R γ
    have hkn : k ≤ n := by
      obtain ⟨j, _, hj⟩ := exists_eq_otherMaxMin hm hRne γ
      dsimp only [k]
      rw [← hj]; exact (mem_Icc.mp (hR j (max'_mem (R j) (hRne j)))).2
    have hm_eq : mConfigSum m n k R γ = crossTMConfigSum m n 1 k R γ := by
      rw [mConfigSum_eq_sum_choose hkn, crossTMConfigSum_def]
      congr 1
      refine sum_congr rfl fun a _ ↦ ?_
      have hvand : k + (n - k) = n := Nat.add_sub_of_le hkn
      have htotal : n.choose a = ∑ c ∈ range (a + 1), k.choose c * (n - k).choose (a - c) := by
        conv_lhs => rw [← hvand]
        rw [Nat.add_choose_eq]
        rw [Nat.sum_antidiagonal_eq_sum_range_succ fun c d ↦ k.choose c * (n - k).choose d]
      have hsplit : ∑ c ∈ range (a + 1), k.choose c * (n - k).choose (a - c) =
          (n - k).choose a + ∑ c ∈ Icc 1 a, k.choose c * (n - k).choose (a - c) := by
        have h0_mem_r : 0 ∈ range (a + 1) := mem_range.mpr (by omega)
        rw [← add_sum_erase (range (a + 1)) _ h0_mem_r]
        have herase : (range (a + 1)).erase 0 = Icc 1 a := by
          ext c; simp only [mem_erase, mem_range, mem_Icc]; omega
        rw [herase, Nat.choose_zero_right, one_mul, Nat.sub_zero]
      have hicc_ite : (∑ c ∈ Icc 1 a, if c ≤ a then k.choose c * (n - k).choose (a - c) else 0) =
          ∑ c ∈ Icc 1 a, k.choose c * (n - k).choose (a - c) :=
        sum_congr rfl fun c hc ↦ ite_eq_left (mem_Icc.mp hc).2
      rw [hicc_ite, htotal, hsplit, Nat.add_sub_cancel_left]
    set G_γ : Fin m → ℕ := fun δ ↦ crossTMConfigSum m n 1 (otherMaxMin m R δ) R δ
    have hle_G : G_γ γ ≤ (univ : Finset (Fin m)).sup G_γ := le_sup (mem_univ γ)
    exact hm_eq.trans_le hle_G

end CrossTOpenProblems

end Papers.arxiv_2411_18426
end
