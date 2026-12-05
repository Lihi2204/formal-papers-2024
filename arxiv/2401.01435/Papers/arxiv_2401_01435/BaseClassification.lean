module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayak Sengupta, "Nilpotent polynomials over
   $\mathbb{Z}$", arXiv:2401.01435, https://arxiv.org/abs/2401.01435. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01435.Tools

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Nilpotent Polynomials over `ℤ`: Classification for $|r| \le 1$

Formalization under standard Lean axioms of Facts 1.2, 1.3, and 1.4 (`Section 1.1`) of Sayak
Sengupta's *Nilpotent polynomials over $\mathbb{Z}$* (`arXiv:2401.01435v4`), classifying the
finite nilpotent integer sequence sets $N_1$, $N_{-1}$, and $N_0$ as well as the corresponding
polynomial sets (`nilpotentSet`, `nilpotentIndexSet`) for $r \in \{1, -1, 0\}$.

## Main declarations

* `nilpotentIntSeqSet_one_eq_one`, `nilpotentIntSeqSet_one_eq_two`,
  `nilpotentIntSeqSet_one_eq_three`, `nilpotentIntSeqSet_one_eq_empty_of_three_lt`,
  `nilpotentIntSeq_one_eq` (**Fact 1.2**):
  $N_1 = N_{1,1} \cup N_{1,2} \cup N_{1,3}$ with $N_{1,1} = \{(1, 0)\}$,
  $N_{1,2} = \{(1, 2, 0)\}$, and $N_{1,3} = \{(1, 2, 3, 0)\}$.
* `mem_nilpotentSet_one_iff`, `mem_nilpotentIndexSet_one_iff`,
  `nilpotencyIndex_le_three_of_mem_one`: polynomial classification at `1`:
  `(X - 1) * p` (index 1), `-2 * X + 4 + p * (X - 1) * (X - 2)` (index 2), or
  `-2 * X^2 + 7 * X - 3 + p * (X - 1) * (X - 2) * (X - 3)` (index 3).
* `nilpotentIntSeqSet_neg_one_eq_one`, `nilpotentIntSeqSet_neg_one_eq_two`,
  `nilpotentIntSeqSet_neg_one_eq_three`, `nilpotentIntSeqSet_neg_one_eq_empty_of_three_lt`,
  `nilpotentIntSeq_neg_one_eq` (**Fact 1.3**):
  $N_{-1} = N_{-1,1} \cup N_{-1,2} \cup N_{-1,3}$ with $N_{-1,1} = \{(-1, 0)\}$,
  $N_{-1,2} = \{(-1, -2, 0)\}$, and $N_{-1,3} = \{(-1, -2, -3, 0)\}$.
* `mem_nilpotentSet_neg_one_iff`, `mem_nilpotentIndexSet_neg_one_iff`,
  `nilpotencyIndex_le_three_of_mem_neg_one`: polynomial classification at `-1`:
  `(X + 1) * p` (index 1), `-2 * X - 4 + p * (X + 1) * (X + 2)` (index 2), or
  `2 * X^2 + 7 * X + 3 + p * (X + 1) * (X + 2) * (X + 3)` (index 3), derived via `negConj`.
* `nilpotentIntSeqSet_zero_eq_one`, `nilpotentIntSeqSet_zero_eq_two`,
  `nilpotentIntSeqSet_zero_eq_empty_of_two_lt`, `nilpotentIntSeq_zero_eq` (**Fact 1.4**):
  $N_0 = N_{0,1} \cup N_{0,2}$ with $N_{0,1} = \{(0, 0)\}$ and
  $N_{0,2} = \{(0, a, 0) \mid a \in \mathbb{Z} \setminus \{0\}\}$.
* `mem_nilpotentSet_zero_iff`, `mem_nilpotentIndexSet_zero_iff`,
  `nilpotencyIndex_le_two_of_mem_zero`: polynomial classification at `0`:
  $u = X \cdot p$ for $p \in \mathbb{Z}[X]$ (index 1) or $u = (X - a)(X \cdot p - 1)$ for
  $a \in \mathbb{Z} \setminus \{0\}$ and $p \in \mathbb{Z}[X]$ (index 2).

## Source correspondence

* Section 1.1, `Fact 1.2` (`main.tex:147-149`): `nilpotentIntSeqSet_one_eq_one`,
  `nilpotentIntSeqSet_one_eq_two`, `nilpotentIntSeqSet_one_eq_three`,
  `nilpotentIntSeqSet_one_eq_empty_of_three_lt`, `nilpotentIntSeq_one_eq`, together with
  `mem_nilpotentSet_one_iff`, `mem_nilpotentIndexSet_one_iff`,
  `nilpotencyIndex_le_three_of_mem_one`.
* Section 1.1, `Fact 1.3` (`main.tex:153-155`): `nilpotentIntSeqSet_neg_one_eq_one`,
  `nilpotentIntSeqSet_neg_one_eq_two`, `nilpotentIntSeqSet_neg_one_eq_three`,
  `nilpotentIntSeqSet_neg_one_eq_empty_of_three_lt`, `nilpotentIntSeq_neg_one_eq`, together with
  `mem_nilpotentSet_neg_one_iff`, `mem_nilpotentIndexSet_neg_one_iff`,
  `nilpotencyIndex_le_three_of_mem_neg_one`.
* Section 1.1, `Fact 1.4` (`main.tex:159-161`): `nilpotentIntSeqSet_zero_eq_one`,
  `nilpotentIntSeqSet_zero_eq_two`, `nilpotentIntSeqSet_zero_eq_empty_of_two_lt`,
  `nilpotentIntSeq_zero_eq`, together with `mem_nilpotentSet_zero_iff`,
  `mem_nilpotentIndexSet_zero_iff`, `nilpotencyIndex_le_two_of_mem_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01435

open Polynomial

section Fact12

private lemma dvd_eval_sub_of_nilpotent_one {u : ℤ[X]} (hu : u ∈ nilpotentSet 1) :
    iterDiff u 1 0 ∣ 1 := by
  obtain ⟨m, hm0, hm⟩ := hu
  simpa only [Function.iterate_zero_apply] using iterDiff_dvd_iterate hm0.le hm

private lemma dvd_eval_sub_step {u : ℤ[X]} {r : ℤ} {k m : ℕ} (hkm : k < m)
    (hm : (fun x ↦ u.eval x)^[m] r = 0) :
    iterDiff u r k ∣ (fun x ↦ u.eval x)^[k] r :=
  iterDiff_dvd_iterate hkm.le hm

private lemma eq_add_nodal_of_evals_one_two {u : ℤ[X]} (h1 : u.eval 1 = 2) (h2 : u.eval 2 = 0) :
    ∃ p : ℤ[X], u = -C 2 * X + C 4 + p * (X - C 1) * (X - C 2) := by
  have hd1 : (X - C 1) ∣ (u - (-C 2 * X + C 4)) := by
    rw [dvd_iff_isRoot, IsRoot]
    simp [h1]
  obtain ⟨q, hq⟩ := hd1
  have hq2 : q.eval 2 = 0 := by
    have hu2 := congrArg (fun f : ℤ[X] ↦ f.eval 2) hq
    simp only [eval_sub, eval_add, eval_mul, eval_neg, eval_C, eval_X, h2] at hu2
    norm_num at hu2
    linarith
  obtain ⟨p, hp⟩ := dvd_iff_isRoot.mpr hq2
  refine ⟨p, ?_⟩
  have heq : u = (-C 2 * X + C 4) + (X - C 1) * q := by
    rw [← hq]
    ring
  rw [heq, hp]
  ring

private lemma eq_add_nodal_of_evals_one_two_three {u : ℤ[X]}
    (h1 : u.eval 1 = 2) (h2 : u.eval 2 = 3) (h3 : u.eval 3 = 0) :
    ∃ p : ℤ[X],
      u = -C 2 * X ^ 2 + C 7 * X - C 3 + p * (X - C 1) * (X - C 2) * (X - C 3) := by
  let f0 : ℤ[X] := -C 2 * X ^ 2 + C 7 * X - C 3
  have hf1 : f0.eval 1 = 2 := by norm_num [f0]
  have hf2 : f0.eval 2 = 3 := by norm_num [f0]
  have hf3 : f0.eval 3 = 0 := by norm_num [f0]
  have hd1 : (X - C 1) ∣ (u - f0) := by
    rw [dvd_iff_isRoot, IsRoot]
    simp [h1, hf1]
  obtain ⟨q1, hq1⟩ := hd1
  have hq1_2 : q1.eval 2 = 0 := by
    have he := congrArg (fun f : ℤ[X] ↦ f.eval 2) hq1
    simp only [eval_sub, eval_mul, eval_X, eval_C, h2, hf2] at he
    linarith
  obtain ⟨q2, hq2⟩ := dvd_iff_isRoot.mpr hq1_2
  have hq2_3 : q2.eval 3 = 0 := by
    have he := congrArg (fun f : ℤ[X] ↦ f.eval 3) hq1
    rw [hq2] at he
    simp only [eval_sub, eval_mul, eval_X, eval_C, h3, hf3] at he
    linarith
  obtain ⟨p, hp⟩ := dvd_iff_isRoot.mpr hq2_3
  refine ⟨p, ?_⟩
  have heq : u = f0 + (X - C 1) * ((X - C 2) * ((X - C 3) * p)) := by
    rw [← hp, ← hq2, ← hq1]
    ring
  rw [heq]
  simp only [f0]
  ring

private lemma not_nilpotent_one_eval_two_eval_three {u : ℤ[X]}
    (h1 : u.eval 1 = 2) (h2 : u.eval 2 = 3) (h3 : u.eval 3 ≠ 0) :
    u ∉ nilpotentSet 1 := by
  rintro ⟨m, hm0, hm⟩
  have hit2 : (fun x ↦ u.eval x)^[2] 1 = 3 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one, h1, h2]
  have hu2_dvd : iterDiff u 1 2 ∣ 3 := by
    rcases Nat.lt_trichotomy m 2 with hm_lt2 | rfl | hm_gt2
    · have hm1 : m = 1 := by omega
      subst hm1
      rw [Function.iterate_one, h1] at hm
      norm_num at hm
    · rw [hit2] at hm
      norm_num at hm
    · have h := dvd_eval_sub_step hm_gt2 hm
      rwa [hit2] at h
  have hit2_val : iterDiff u 1 2 = u.eval 3 - 3 := by
    rw [iterDiff_def, Function.iterate_succ_apply', hit2]
  have hu3_sub : (u.eval 3 - 3) ∣ 3 := hit2_val ▸ hu2_dvd
  have hu3_bounds : u.eval 3 = 0 ∨ u.eval 3 = 2 ∨ u.eval 3 = 4 ∨ u.eval 3 = 6 := by
    have hdiv : u.eval 3 - 3 = 1 ∨ u.eval 3 - 3 = -1 ∨
        u.eval 3 - 3 = 3 ∨ u.eval 3 - 3 = -3 := by
      have hn : (u.eval 3 - 3).natAbs ∣ 3 := Int.natAbs_dvd_natAbs.mpr hu3_sub
      have hle : (u.eval 3 - 3).natAbs ≤ 3 := Nat.le_of_dvd (by decide) hn
      have hpos : (u.eval 3 - 3).natAbs ≠ 0 := by
        intro hz
        have h0 : u.eval 3 - 3 = 0 := Int.natAbs_eq_zero.mp hz
        rw [h0, zero_dvd_iff] at hu3_sub
        norm_num at hu3_sub
      have hcases : (u.eval 3 - 3).natAbs = 1 ∨ (u.eval 3 - 3).natAbs = 3 := by
        rcases show (u.eval 3 - 3).natAbs = 1 ∨ (u.eval 3 - 3).natAbs = 2 ∨
            (u.eval 3 - 3).natAbs = 3 by omega with h1' | h2' | h3'
        · exact Or.inl h1'
        · rw [h2'] at hn; norm_num at hn
        · exact Or.inr h3'
      rcases hcases with h1' | h3'
      · rcases Int.natAbs_eq (u.eval 3 - 3) with hp | hm' <;> omega
      · rcases Int.natAbs_eq (u.eval 3 - 3) with hp | hm' <;> omega
    rcases hdiv with h_1 | h_neg1 | h_3 | h_neg3
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inr (by omega)))
    · exact Or.inl (by omega)
  rcases hu3_bounds with h_0 | h_2 | h_4 | h_6
  · exact h3 h_0
  · have h_cycle : ∀ n : ℕ, 1 ≤ n →
        (fun x ↦ u.eval x)^[n] 1 = 2 ∨ (fun x ↦ u.eval x)^[n] 1 = 3 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact Or.inl (by simpa using h1)
      | succ j _ ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with h2' | h3'
        · exact Or.inr (by rw [h2', h2])
        · exact Or.inl (by rw [h3', h_2])
    rcases h_cycle m hm0 with h2' | h3' <;> omega
  · have h_all : ∀ j : ℕ, 1 ≤ j → (fun x ↦ u.eval x)^[j] 1 = (j : ℤ) + 1 := by
      intro j hj
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        rcases show j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j by omega with rfl | rfl | rfl | hj4
        · simpa using h1
        · exact hit2.trans (by norm_num)
        · rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', hit2, h_4]
          norm_num
        · have hj1 : 1 ≤ j - 1 := by omega
          have hprev : ∀ i : ℕ, i < j - 1 → u.eval (1 + (i : ℤ)) = 1 + (i : ℤ) + 1 := by
            intro i hi
            rcases eq_or_ne i 0 with rfl | hi0
            · simpa using h1
            · have hi_lt : i + 1 < j := by omega
              have hstep := ih (i + 1) hi_lt (by omega)
              have hprev_step := ih i (by omega) (by omega)
              have hev : u.eval ((fun x ↦ u.eval x)^[i] 1) = (fun x ↦ u.eval x)^[i + 1] 1 :=
                (Function.iterate_succ_apply' (fun x ↦ u.eval x) i 1).symm
              rw [hprev_step, hstep] at hev
              push_cast at hev ⊢
              rw [add_comm (1 : ℤ) (i : ℤ)]
              exact hev
          have h_j1 : (fun x ↦ u.eval x)^[j - 1] 1 = (j : ℤ) := by
            have := ih (j - 1) (by omega) hj1
            omega
          by_contra hne_step
          have h_cs : ConsecutiveStepAt u 1 (j - 1) := by
            refine ⟨hprev, ?_⟩
            intro heq
            apply hne_step
            rw [← Nat.sub_add_cancel (by omega : 1 ≤ j), Function.iterate_succ_apply', h_j1]
            have h1j : (1 : ℤ) + ↑(j - 1) = (j : ℤ) := by omega
            rw [h1j] at heq
            rw [heq]
            omega
          obtain ⟨g, _, _, _, hfac_ge⟩ := eq_add_prod_mul_of_consecutiveStepAt h_cs
          have hm_gt : j - 1 < m :=
            lt_nilpotencyIndex_of_consecutiveStepAt (by omega) h_cs ⟨m, hm0, hm⟩ |>.trans_le
              (nilpotencyIndex_le_of_iterate_eval_eq_zero hm0 hm)
          have hdvd := iterDiff_dvd_iterate hm_gt.le hm
          rw [h_j1] at hdvd
          have h_ne0 : iterDiff u 1 (j - 1) ≠ 0 := by
            intro h0
            rw [h0, zero_dvd_iff] at hdvd
            omega
          have hid_le : |iterDiff u 1 (j - 1)| ≤ (j : ℤ) := by
            have hd : (iterDiff u 1 (j - 1)).natAbs ∣ (j : ℤ).natAbs :=
              Int.natAbs_dvd_natAbs.mpr hdvd
            have hnat : (iterDiff u 1 (j - 1)).natAbs ≤ j :=
              Nat.le_of_dvd (by omega) (by simpa using hd)
            have hle := Int.ofNat_le.mpr hnat
            simpa only [Int.natCast_natAbs] using hle
          have hfac_gt : (j : ℤ) + 1 < ((j - 1).factorial : ℤ) := by
            have hj3 : 3 ≤ j - 1 := by omega
            have hstep : ∀ t : ℕ, 3 ≤ t → (t : ℤ) + 2 < (t.factorial : ℤ) := by
              intro t ht
              obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' ht
              induction d with
              | zero => decide
              | succ d ih_d =>
                have hd6 : (6 : ℤ) ≤ ((d + 3).factorial : ℤ) := by
                  have : Nat.factorial 3 ≤ (d + 3).factorial := Nat.factorial_le (by omega)
                  exact_mod_cast le_trans (by decide : 6 ≤ Nat.factorial 3) this
                rw [show d + 1 + 3 = (d + 3) + 1 by omega, Nat.factorial_succ]
                push_cast
                nlinarith
            have := hstep (j - 1) hj3
            omega
          linarith
    have := h_all m hm0
    omega
  · have hd4 : (4 : ℤ) ∣ u.eval 6 - 3 := by
      have := u.sub_dvd_eval_sub 6 2
      rw [h2] at this
      simpa using this
    have hd5 : (5 : ℤ) ∣ u.eval 6 - 2 := by
      have := u.sub_dvd_eval_sub 6 1
      rw [h1] at this
      simpa using this
    have hit3_eq_6 : (fun x ↦ u.eval x)^[3] 1 = 6 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', hit2, h_6]
    have hm_gt3 : 3 < m := by
      rcases show m = 1 ∨ m = 2 ∨ m = 3 ∨ 3 < m by omega with rfl | rfl | rfl | hm3
      · rw [Function.iterate_one, h1] at hm; norm_num at hm
      · rw [hit2] at hm; norm_num at hm
      · rw [hit3_eq_6] at hm; norm_num at hm
      · exact hm3
    have hit3_dvd_2 : (3 : ℤ) ∣ iterDiff u 1 3 := by
      have h := iterDiff_dvd_succ u 1 2
      have hit2_diff : iterDiff u 1 2 = 3 := by
        rw [hit2_val, h_6]; norm_num
      rwa [hit2_diff] at h
    have hit3_dvd_6 : iterDiff u 1 3 ∣ 6 := by
      have h := dvd_eval_sub_step hm_gt3 hm
      rwa [hit3_eq_6] at h
    have hit3_eq : iterDiff u 1 3 = u.eval 6 - 6 := by
      rw [iterDiff_def, Function.iterate_succ_apply', hit3_eq_6]
    rw [hit3_eq] at hit3_dvd_2 hit3_dvd_6
    obtain ⟨t, ht⟩ := hit3_dvd_2
    rw [ht] at hit3_dvd_6
    have ht_dvd2 : t ∣ 2 := by
      obtain ⟨k, hk⟩ := hit3_dvd_6
      refine ⟨k, ?_⟩
      linarith
    have ht_cases : t = 1 ∨ t = -1 ∨ t = 2 ∨ t = -2 := by
      have hn : t.natAbs ∣ 2 := Int.natAbs_dvd_natAbs.mpr ht_dvd2
      have hpos : t.natAbs ≠ 0 := by
        intro hz
        have h0 : t = 0 := Int.natAbs_eq_zero.mp hz
        rw [h0, zero_dvd_iff] at ht_dvd2
        norm_num at ht_dvd2
      have hle : t.natAbs ≤ 2 := Nat.le_of_dvd (by decide) hn
      rcases show t.natAbs = 1 ∨ t.natAbs = 2 by omega with h1' | h2'
      · rcases Int.natAbs_eq t with hp | hm' <;> omega
      · rcases Int.natAbs_eq t with hp | hm' <;> omega
    rcases ht_cases with rfl | rfl | rfl | rfl <;> omega

/-- Complete classification of `nilpotentSet 1` together with exact nilpotency indices:
1. `(X - C 1) * p` (`p : ℤ[X]`), nilpotent at `1` of index `1`.
2. `-C 2 * X + C 4 + p * (X - C 1) * (X - C 2)` (`p : ℤ[X]`), nilpotent at `1` of index `2`.
3. `-C 2 * X ^ 2 + C 7 * X - C 3 + p * (X - C 1) * (X - C 2) * (X - C 3)` (`p : ℤ[X]`),
   nilpotent at `1` of index `3`. -/
theorem mem_nilpotentSet_one_iff {u : ℤ[X]} :
    u ∈ nilpotentSet 1 ↔
      (∃ p : ℤ[X], u = (X - C 1) * p) ∨
      (∃ p : ℤ[X], u = -C 2 * X + C 4 + p * (X - C 1) * (X - C 2)) ∨
      (∃ p : ℤ[X], u = -C 2 * X ^ 2 + C 7 * X - C 3 +
        p * (X - C 1) * (X - C 2) * (X - C 3)) := by
  constructor
  · intro hu
    have hdiv : (u.eval 1 - 1) ∣ 1 := dvd_eval_sub_of_nilpotent_one hu
    have hu1_cases : u.eval 1 = 0 ∨ u.eval 1 = 2 := by
      have hn : (u.eval 1 - 1).natAbs ∣ 1 := Int.natAbs_dvd_natAbs.mpr hdiv
      have h1 : (u.eval 1 - 1).natAbs = 1 := Nat.eq_one_of_dvd_one hn
      rcases Int.natAbs_eq (u.eval 1 - 1) with hp | hm <;> omega
    rcases hu1_cases with h1_0 | h1_2
    · left
      exact dvd_iff_isRoot.mpr h1_0
    · obtain ⟨m, hm0, hm⟩ := hu
      have hm_gt1 : 1 < m := by
        rcases Nat.lt_trichotomy m 1 with hlt | rfl | hgt
        · omega
        · rw [Function.iterate_one, h1_2] at hm
          norm_num at hm
        · exact hgt
      have hdiv2 : (u.eval 2 - 2) ∣ 2 := by
        have h := dvd_eval_sub_step hm_gt1 hm
        rwa [iterDiff_def, Function.iterate_succ_apply', Function.iterate_one, h1_2] at h
      have hu2_cases : u.eval 2 = 0 ∨ u.eval 2 = 1 ∨ u.eval 2 = 3 ∨ u.eval 2 = 4 := by
        have hn : (u.eval 2 - 2).natAbs ∣ 2 := Int.natAbs_dvd_natAbs.mpr hdiv2
        have hpos : (u.eval 2 - 2).natAbs ≠ 0 := by
          intro hz
          have h0 : u.eval 2 - 2 = 0 := Int.natAbs_eq_zero.mp hz
          rw [h0, zero_dvd_iff] at hdiv2
          norm_num at hdiv2
        have hle : (u.eval 2 - 2).natAbs ≤ 2 := Nat.le_of_dvd (by decide) hn
        rcases show (u.eval 2 - 2).natAbs = 1 ∨ (u.eval 2 - 2).natAbs = 2 by omega with h1' | h2'
        · rcases Int.natAbs_eq (u.eval 2 - 2) with hp | hm' <;> omega
        · rcases Int.natAbs_eq (u.eval 2 - 2) with hp | hm' <;> omega
      rcases hu2_cases with h2_0 | h2_1 | h2_3 | h2_4
      · right; left
        exact eq_add_nodal_of_evals_one_two h1_2 h2_0
      · exfalso
        have h_cyc : ∀ n : ℕ, 1 ≤ n →
            (fun x ↦ u.eval x)^[n] 1 = 2 ∨ (fun x ↦ u.eval x)^[n] 1 = 1 := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => exact Or.inl (by simpa using h1_2)
          | succ j _ ih =>
            rw [Function.iterate_succ_apply']
            rcases ih with h2' | h1'
            · exact Or.inr (by rw [h2', h2_1])
            · exact Or.inl (by rw [h1', h1_2])
        rcases h_cyc m hm0 with h2' | h1' <;> omega
      · right; right
        have h3_0 : u.eval 3 = 0 := by
          by_contra h3_ne
          exact not_nilpotent_one_eval_two_eval_three h1_2 h2_3 h3_ne ⟨m, hm0, hm⟩
        exact eq_add_nodal_of_evals_one_two_three h1_2 h2_3 h3_0
      · exfalso
        have hit2 : (fun x ↦ u.eval x)^[2] 1 = 4 := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
            h1_2, h2_4]
        have hm_gt2 : 2 < m := by
          rcases show m = 1 ∨ m = 2 ∨ 2 < m by omega with rfl | rfl | hm2
          · rw [Function.iterate_one, h1_2] at hm; norm_num at hm
          · rw [hit2] at hm; norm_num at hm
          · exact hm2
        have hu4_mod3 : (3 : ℤ) ∣ u.eval 4 - 2 := by
          have := u.sub_dvd_eval_sub 4 1
          rw [h1_2] at this
          simpa using this
        have hu4_step : u.eval 4 - 4 ∣ 4 := by
          have h := dvd_eval_sub_step hm_gt2 hm
          have hid2 : iterDiff u 1 2 = u.eval 4 - 4 := by
            rw [iterDiff_def, Function.iterate_succ_apply', hit2]
          rwa [hit2, hid2] at h
        have hu4_even : (2 : ℤ) ∣ u.eval 4 - 4 := by
          have h := iterDiff_dvd_succ u 1 1
          have hit1 : iterDiff u 1 1 = 2 := by
            rw [iterDiff_def, Function.iterate_succ_apply', Function.iterate_one, h1_2, h2_4]
            norm_num
          have hid2 : iterDiff u 1 2 = u.eval 4 - 4 := by
            rw [iterDiff_def, Function.iterate_succ_apply', hit2]
          rwa [hit1, hid2] at h
        obtain ⟨t, ht⟩ := hu4_even
        rw [ht] at hu4_step
        have ht_dvd2 : t ∣ 2 := by
          obtain ⟨q, hq⟩ := hu4_step
          exact ⟨q, by linarith⟩
        have hu4_cases : u.eval 4 = 2 ∨ u.eval 4 = 8 := by
          have hn : t.natAbs ∣ 2 := Int.natAbs_dvd_natAbs.mpr ht_dvd2
          have hpos : t.natAbs ≠ 0 := by
            intro hz
            have h0 : t = 0 := Int.natAbs_eq_zero.mp hz
            rw [h0, zero_dvd_iff] at ht_dvd2
            norm_num at ht_dvd2
          have hle : t.natAbs ≤ 2 := Nat.le_of_dvd (by decide) hn
          have ht_cases : t = 1 ∨ t = -1 ∨ t = 2 ∨ t = -2 := by
            rcases show t.natAbs = 1 ∨ t.natAbs = 2 by omega with h1' | h2'
            · rcases Int.natAbs_eq t with hp | hm' <;> omega
            · rcases Int.natAbs_eq t with hp | hm' <;> omega
          rcases ht_cases with rfl | rfl | rfl | rfl <;> omega
        rcases hu4_cases with h4_2 | h4_8
        · have h_cyc : ∀ n : ℕ, 1 ≤ n →
              (fun x ↦ u.eval x)^[n] 1 = 2 ∨ (fun x ↦ u.eval x)^[n] 1 = 4 := by
            intro n hn
            induction n, hn using Nat.le_induction with
            | base => exact Or.inl (by simpa using h1_2)
            | succ j _ ih =>
              rw [Function.iterate_succ_apply']
              rcases ih with h2' | h4'
              · exact Or.inr (by rw [h2', h2_4])
              · exact Or.inl (by rw [h4', h4_2])
          rcases h_cyc m hm0 with h2' | h4' <;> omega
        · have h_pow2 : ∀ k : ℕ, (fun x ↦ u.eval x)^[k] 1 = (2 : ℤ) ^ k := by
            intro k
            induction k using Nat.strong_induction_on with
            | ind k ih =>
              rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega with
                  rfl | rfl | rfl | rfl | hk4
              · simp
              · simpa using h1_2
              · exact hit2.trans (by norm_num)
              · rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', hit2, h4_8]
                norm_num
              · have h_prev : (fun x ↦ u.eval x)^[k - 1] 1 = (2 : ℤ) ^ (k - 1) :=
                  ih (k - 1) (by omega)
                have hx_dvd : ((X - C 1) * (X - C 2) * (X - C 4)) ∣ (u - C 2 * X) := by
                  have ha : (X - C 1) ∣ (u - C 2 * X) := by
                    rw [dvd_iff_isRoot, IsRoot]
                    simp [h1_2]
                  obtain ⟨qa, hqa⟩ := ha
                  have hb : (X - C 2) ∣ qa := by
                    rw [dvd_iff_isRoot, IsRoot]
                    have he := congrArg (fun f : ℤ[X] ↦ f.eval 2) hqa
                    simp only [eval_sub, eval_mul, eval_C, eval_X, h2_4] at he
                    norm_num at he
                    linarith
                  obtain ⟨qb, hqb⟩ := hb
                  have hc : (X - C 4) ∣ qb := by
                    rw [dvd_iff_isRoot, IsRoot]
                    have he := congrArg (fun f : ℤ[X] ↦ f.eval 4) hqa
                    rw [hqb] at he
                    simp only [eval_sub, eval_mul, eval_C, eval_X, h4_8] at he
                    norm_num at he
                    linarith
                  obtain ⟨qc, hqc⟩ := hc
                  exact ⟨qc, by rw [hqa, hqb, hqc]; ring⟩
                obtain ⟨g, hg⟩ := hx_dvd
                have heval_k :
                    u.eval ((2 : ℤ) ^ (k - 1)) = 2 * (2 : ℤ) ^ (k - 1) +
                      ((2 : ℤ) ^ (k - 1) - 1) * ((2 : ℤ) ^ (k - 1) - 2) *
                        ((2 : ℤ) ^ (k - 1) - 4) * g.eval ((2 : ℤ) ^ (k - 1)) := by
                  have he := congrArg (fun f : ℤ[X] ↦ f.eval ((2 : ℤ) ^ (k - 1))) hg
                  simp only [eval_sub, eval_mul, eval_C, eval_X] at he
                  linarith
                have hm_gt : k - 1 < m := by
                  by_contra hle
                  push Not at hle
                  have hm_pow := ih m (by omega)
                  rw [hm_pow] at hm
                  have hpos : (0 : ℤ) < 2 ^ m := pow_pos (by norm_num) m
                  omega
                have hstep_dvd : u.eval ((2 : ℤ) ^ (k - 1)) - (2 : ℤ) ^ (k - 1) ∣
                    (2 : ℤ) ^ (k - 1) := by
                  have h := dvd_eval_sub_step hm_gt hm
                  rwa [iterDiff_def, Function.iterate_succ_apply', h_prev] at h
                have hg0 : g.eval ((2 : ℤ) ^ (k - 1)) = 0 := by
                  by_contra hgne
                  have hp3 : (8 : ℤ) ≤ (2 : ℤ) ^ (k - 1) := by
                    have h3 : 3 ≤ k - 1 := by omega
                    calc (8 : ℤ) = (2 : ℤ) ^ 3 := by norm_num
                      _ ≤ (2 : ℤ) ^ (k - 1) :=
                        pow_le_pow_right₀ (by norm_num) h3
                  let P : ℤ := ((2 : ℤ) ^ (k - 1) - 1) * ((2 : ℤ) ^ (k - 1) - 2) *
                    ((2 : ℤ) ^ (k - 1) - 4)
                  have hP_ge : 3 * (2 : ℤ) ^ (k - 1) < P := by
                    have h1 : (7 : ℤ) ≤ (2 : ℤ) ^ (k - 1) - 1 := by omega
                    have h2 : (6 : ℤ) ≤ (2 : ℤ) ^ (k - 1) - 2 := by omega
                    have h_pos : (0 : ℤ) < (2 : ℤ) ^ (k - 1) - 4 := by omega
                    have hprod : 42 * ((2 : ℤ) ^ (k - 1) - 4) ≤ P := by
                      have h12 : 42 ≤ ((2 : ℤ) ^ (k - 1) - 1) * ((2 : ℤ) ^ (k - 1) - 2) := by
                        nlinarith
                      dsimp [P]
                      exact mul_le_mul_of_nonneg_right h12 h_pos.le
                    linarith
                  have habs_g : 1 ≤ |g.eval ((2 : ℤ) ^ (k - 1))| := Int.one_le_abs hgne
                  have hPg_ge : P ≤ |P * g.eval ((2 : ℤ) ^ (k - 1))| := by
                    rw [abs_mul, abs_of_pos (by linarith)]
                    exact le_mul_of_one_le_right (by linarith) habs_g
                  have hdiff_ge : (2 : ℤ) ^ (k - 1) <
                      |u.eval ((2 : ℤ) ^ (k - 1)) - (2 : ℤ) ^ (k - 1)| := by
                    rw [heval_k]
                    have hP_pos : 0 < P := by linarith [pow_pos (by norm_num : (0 : ℤ) < 2) (k - 1)]
                    have htri := abs_sub_abs_le_abs_sub
                      (P * g.eval ((2 : ℤ) ^ (k - 1))) (-(2 : ℤ) ^ (k - 1))
                    have hsub_eq : P * g.eval ((2 : ℤ) ^ (k - 1)) - (-(2 : ℤ) ^ (k - 1)) =
                        2 * (2 : ℤ) ^ (k - 1) + P * g.eval ((2 : ℤ) ^ (k - 1)) -
                          (2 : ℤ) ^ (k - 1) := by ring
                    have hpos2 : (0 : ℤ) < 2 ^ (k - 1) := by positivity
                    rw [hsub_eq, abs_neg, abs_of_pos hpos2] at htri
                    linarith
                  have hdvd_le : |u.eval ((2 : ℤ) ^ (k - 1)) - (2 : ℤ) ^ (k - 1)| ≤
                      (2 : ℤ) ^ (k - 1) := by
                    have hpos2 : (0 : ℤ) < 2 ^ (k - 1) := by positivity
                    have hnat := Nat.le_of_dvd (Int.natAbs_pos.mpr hpos2.ne')
                      (Int.natAbs_dvd_natAbs.mpr hstep_dvd)
                    have hle := Int.ofNat_le.mpr hnat
                    rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos hpos2] at hle
                    exact hle
                  linarith
                rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), Function.iterate_succ_apply',
                  h_prev, heval_k, hg0, mul_zero, add_zero, pow_succ']
          have := h_pow2 m
          rw [this] at hm
          have hpos : (0 : ℤ) < 2 ^ m := pow_pos (by norm_num) m
          omega
  · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩)
    · refine ⟨1, Nat.one_pos, by simp⟩
    · refine ⟨2, by decide, ?_⟩
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      have h1 : (-C 2 * X + C 4 + p * (X - C 1) * (X - C 2)).eval 1 = 2 := by
        simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X]
        ring
      rw [h1]
      simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X]
      ring
    · refine ⟨3, by decide, ?_⟩
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      have h1 : (-C 2 * X ^ 2 + C 7 * X - C 3 +
          p * (X - C 1) * (X - C 2) * (X - C 3)).eval 1 = 2 := by
        simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, eval_X]
        ring
      have h2 : (-C 2 * X ^ 2 + C 7 * X - C 3 +
          p * (X - C 1) * (X - C 2) * (X - C 3)).eval 2 = 3 := by
        simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, eval_X]
        ring
      rw [h1, h2]
      simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, eval_X]
      ring

lemma nilpotencyIndex_le_three_of_mem_one {u : ℤ[X]} (hu : u ∈ nilpotentSet 1) :
    nilpotencyIndex u 1 ≤ 3 := by
  rcases mem_nilpotentSet_one_iff.mp hu with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact le_trans (nilpotencyIndex_le_of_iterate_eval_eq_zero Nat.one_pos (by simp)) (by decide)
  · refine le_trans (nilpotencyIndex_le_of_iterate_eval_eq_zero (by decide : 0 < 2) ?_) (by decide)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    have h1 : (-C 2 * X + C 4 + p * (X - C 1) * (X - C 2)).eval 1 = 2 := by
      simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X]; ring
    rw [h1]
    simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X]
    ring
  · refine nilpotencyIndex_le_of_iterate_eval_eq_zero (by decide) ?_
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    have h1 : (-C 2 * X ^ 2 + C 7 * X - C 3 +
        p * (X - C 1) * (X - C 2) * (X - C 3)).eval 1 = 2 := by
      simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, eval_X]; ring
    have h2 : (-C 2 * X ^ 2 + C 7 * X - C 3 +
        p * (X - C 1) * (X - C 2) * (X - C 3)).eval 2 = 3 := by
      simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, eval_X]; ring
    rw [h1, h2]
    simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, eval_X]
    ring

lemma mem_nilpotentIndexSet_one_iff {u : ℤ[X]} {i : ℕ} :
    u ∈ nilpotentIndexSet 1 i ↔
      (i = 1 ∧ ∃ p : ℤ[X], u = (X - C 1) * p) ∨
      (i = 2 ∧ ∃ p : ℤ[X], u = -C 2 * X + C 4 + p * (X - C 1) * (X - C 2)) ∨
      (i = 3 ∧ ∃ p : ℤ[X], u = -C 2 * X ^ 2 + C 7 * X - C 3 +
        p * (X - C 1) * (X - C 2) * (X - C 3)) := by
  have he2 : ∀ p : ℤ[X],
      (-C 2 * X + C 4 + p * (X - C 1) * (X - C 2)).eval 1 = 2 ∧
      (-C 2 * X + C 4 + p * (X - C 1) * (X - C 2)).eval 2 = 0 := fun p ↦
    ⟨by simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X]; ring,
     by simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X]; ring⟩
  have he3 : ∀ p : ℤ[X],
      (-C 2 * X ^ 2 + C 7 * X - C 3 + p * (X - C 1) * (X - C 2) * (X - C 3)).eval 1 = 2 ∧
      (-C 2 * X ^ 2 + C 7 * X - C 3 + p * (X - C 1) * (X - C 2) * (X - C 3)).eval 2 = 3 ∧
      (-C 2 * X ^ 2 + C 7 * X - C 3 + p * (X - C 1) * (X - C 2) * (X - C 3)).eval 3 = 0 :=
    fun p ↦
    ⟨by simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, eval_X]; ring,
     by simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, eval_X]; ring,
     by simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, eval_X]; ring⟩
  constructor
  · rintro ⟨hu_nil, rfl⟩
    rcases mem_nilpotentSet_one_iff.mp hu_nil with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩
    · left
      exact ⟨nilpotencyIndex_eq_one_iff.mpr (by simp), ⟨p, rfl⟩⟩
    · right; left
      refine ⟨(nilpotencyIndex_eq_iff (by decide : 0 < 2)).mpr ⟨?_, ?_⟩, ⟨p, rfl⟩⟩
      · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
        rw [(he2 p).1, (he2 p).2]
      · intro k hk0 hk2
        have hk1 : k = 1 := by omega
        subst hk1; rw [Function.iterate_one, (he2 p).1]; norm_num
    · right; right
      refine ⟨(nilpotencyIndex_eq_iff (by decide : 0 < 3)).mpr ⟨?_, ?_⟩, ⟨p, rfl⟩⟩
      · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
        rw [(he3 p).1, (he3 p).2.1, (he3 p).2.2]
      · intro k hk0 hk3
        rcases show k = 1 ∨ k = 2 by omega with rfl | rfl
        · rw [Function.iterate_one, (he3 p).1]; norm_num
        · rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
            (he3 p).1, (he3 p).2.1]; norm_num
  · rintro (⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩)
    · exact ⟨⟨1, Nat.one_pos, by simp⟩, nilpotencyIndex_eq_one_iff.mpr (by simp)⟩
    · refine ⟨⟨2, by decide, ?_⟩, (nilpotencyIndex_eq_iff (by decide : 0 < 2)).mpr ⟨?_, ?_⟩⟩
      · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
        rw [(he2 p).1, (he2 p).2]
      · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
        rw [(he2 p).1, (he2 p).2]
      · intro k hk0 hk2
        have hk1 : k = 1 := by omega
        subst hk1; rw [Function.iterate_one, (he2 p).1]; norm_num
    · refine ⟨⟨3, by decide, ?_⟩, (nilpotencyIndex_eq_iff (by decide : 0 < 3)).mpr ⟨?_, ?_⟩⟩
      · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
        rw [(he3 p).1, (he3 p).2.1, (he3 p).2.2]
      · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
        rw [(he3 p).1, (he3 p).2.1, (he3 p).2.2]
      · intro k hk0 hk3
        rcases show k = 1 ∨ k = 2 by omega with rfl | rfl
        · rw [Function.iterate_one, (he3 p).1]; norm_num
        · rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
            (he3 p).1, (he3 p).2.1]; norm_num

/-- At `r = 1`, the length-`1` nilpotent integer sequence set is `{[1, 0]}`. -/
theorem nilpotentIntSeqSet_one_eq_one :
    nilpotentIntSeqSet 1 1 = {[1, 0]} := by
  ext s
  rw [mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq Nat.one_pos, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_nilpotentIndexSet_one_iff] at hu
    rcases hu with ⟨_, p, rfl⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
    · exact finiteOrbitSeq_one_of_eval (by simp)
    · omega
    · omega
  · rintro rfl
    refine ⟨(X - C 1) * 1, mem_nilpotentIndexSet_one_iff.mpr (Or.inl ⟨rfl, 1, rfl⟩),
      finiteOrbitSeq_one_of_eval (by simp)⟩

/-- At `r = 1`, the length-`2` nilpotent integer sequence set is `{[1, 2, 0]}`. -/
theorem nilpotentIntSeqSet_one_eq_two :
    nilpotentIntSeqSet 1 2 = {[1, 2, 0]} := by
  ext s
  rw [mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq (by decide : 0 < 2), Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_nilpotentIndexSet_one_iff] at hu
    rcases hu with ⟨h1, _⟩ | ⟨_, p, rfl⟩ | ⟨h3, _⟩
    · omega
    · refine finiteOrbitSeq_two_of_eval ?_ ?_
      · simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X]
        ring
      · simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X]
        ring
    · omega
  · rintro rfl
    refine ⟨-C 2 * X + C 4 + 0 * (X - C 1) * (X - C 2),
      mem_nilpotentIndexSet_one_iff.mpr (Or.inr (Or.inl ⟨rfl, 0, rfl⟩)),
      finiteOrbitSeq_two_of_eval ?_ ?_⟩
    · simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X]
      ring
    · simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X]
      ring

/-- At `r = 1`, the length-`3` nilpotent integer sequence set is `{[1, 2, 3, 0]}`. -/
theorem nilpotentIntSeqSet_one_eq_three :
    nilpotentIntSeqSet 1 3 = {[1, 2, 3, 0]} := by
  ext s
  rw [mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq (by decide : 0 < 3), Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_nilpotentIndexSet_one_iff] at hu
    rcases hu with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, p, rfl⟩
    · omega
    · omega
    · refine finiteOrbitSeq_three_of_eval ?_ ?_ ?_
      · simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, eval_X]
        ring
      · simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, eval_X]
        ring
      · simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, eval_X]
        ring
  · rintro rfl
    refine ⟨-C 2 * X ^ 2 + C 7 * X - C 3 + 0 * (X - C 1) * (X - C 2) * (X - C 3),
      mem_nilpotentIndexSet_one_iff.mpr (Or.inr (Or.inr ⟨rfl, 0, rfl⟩)),
      finiteOrbitSeq_three_of_eval ?_ ?_ ?_⟩
    · simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, eval_X]
      ring
    · simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, eval_X]
      ring
    · simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, eval_X]
      ring

/-- At `r = 1`, there are no nilpotent integer sequences of length `i > 3`. -/
theorem nilpotentIntSeqSet_one_eq_empty_of_three_lt {i : ℕ} (hi : 3 < i) :
    nilpotentIntSeqSet 1 i = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro s hs
  obtain ⟨u, hu, _⟩ := (mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq (by omega : 0 < i)).1 hs
  have hle := nilpotencyIndex_le_three_of_mem_one hu.1
  have := hu.2
  omega

/-- Complete classification of the nilpotent integer sequence set at `r = 1`:
`nilpotentIntSeq 1 = nilpotentIntSeqSet 1 1 ∪ nilpotentIntSeqSet 1 2 ∪`
`nilpotentIntSeqSet 1 3`. -/
theorem nilpotentIntSeq_one_eq :
    nilpotentIntSeq 1 =
      nilpotentIntSeqSet 1 1 ∪ nilpotentIntSeqSet 1 2 ∪ nilpotentIntSeqSet 1 3 := by
  ext s
  simp only [mem_nilpotentIntSeq_iff, Set.mem_union]
  constructor
  · rintro ⟨m, hm0, hs⟩
    rcases show m = 1 ∨ m = 2 ∨ m = 3 ∨ 3 < m by omega with rfl | rfl | rfl | hm3
    · exact Or.inl (Or.inl hs)
    · exact Or.inl (Or.inr hs)
    · exact Or.inr hs
    · rw [nilpotentIntSeqSet_one_eq_empty_of_three_lt hm3] at hs
      exact False.elim hs
  · rintro ((hs | hs) | hs)
    · exact ⟨1, Nat.one_pos, hs⟩
    · exact ⟨2, by decide, hs⟩
    · exact ⟨3, by decide, hs⟩

end Fact12

section Fact13

/-- Complete classification of `nilpotentSet (-1)` derived via `negConj`:
1. `(X + C 1) * p`, nilpotent at `-1` of index `1`.
2. `-C 2 * X - C 4 + p * (X + C 1) * (X + C 2)`, nilpotent at `-1` of index `2`.
3. `C 2 * X ^ 2 + C 7 * X + C 3 + p * (X + C 1) * (X + C 2) * (X + C 3)`, nilpotent at `-1` of
   index `3`. -/
theorem mem_nilpotentSet_neg_one_iff {u : ℤ[X]} :
    u ∈ nilpotentSet (-1) ↔
      (∃ p : ℤ[X], u = (X + C 1) * p) ∨
      (∃ p : ℤ[X], u = -C 2 * X - C 4 + p * (X + C 1) * (X + C 2)) ∨
      (∃ p : ℤ[X], u = C 2 * X ^ 2 + C 7 * X + C 3 +
        p * (X + C 1) * (X + C 2) * (X + C 3)) := by
  have hconj : u ∈ nilpotentSet (-1) ↔ negConj u ∈ nilpotentSet 1 := by
    simpa only [neg_neg] using negConj_mem_nilpotentSet_iff u (-1)
  rw [hconj, mem_nilpotentSet_one_iff]
  constructor
  · rintro (⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩)
    · left
      refine ⟨q.comp (-X), ?_⟩
      have hu := congrArg negConj hq
      rw [negConj_involutive, negConj_def] at hu
      rw [hu, mul_comp, sub_comp, X_comp, C_comp]
      ring
    · right; left
      refine ⟨-(q.comp (-X)), ?_⟩
      have hu := congrArg negConj hq
      rw [negConj_involutive, negConj_def] at hu
      rw [hu]
      simp only [add_comp, mul_comp, sub_comp, neg_comp, C_comp, X_comp]
      ring
    · right; right
      refine ⟨q.comp (-X), ?_⟩
      have hu := congrArg negConj hq
      rw [negConj_involutive, negConj_def] at hu
      rw [hu]
      simp only [add_comp, sub_comp, mul_comp, neg_comp, C_comp, X_comp, pow_comp]
      ring
  · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩)
    · left
      refine ⟨p.comp (-X), ?_⟩
      rw [negConj_def]
      simp only [mul_comp, add_comp, X_comp, C_comp]
      ring
    · right; left
      refine ⟨-(p.comp (-X)), ?_⟩
      rw [negConj_def]
      simp only [sub_comp, add_comp, mul_comp, neg_comp, C_comp, X_comp]
      ring
    · right; right
      refine ⟨p.comp (-X), ?_⟩
      rw [negConj_def]
      simp only [add_comp, mul_comp, C_comp, X_comp, pow_comp]
      ring

lemma mem_nilpotentIndexSet_neg_one_iff {u : ℤ[X]} {i : ℕ} :
    u ∈ nilpotentIndexSet (-1) i ↔
      (i = 1 ∧ ∃ p : ℤ[X], u = (X + C 1) * p) ∨
      (i = 2 ∧ ∃ p : ℤ[X], u = -C 2 * X - C 4 + p * (X + C 1) * (X + C 2)) ∨
      (i = 3 ∧ ∃ p : ℤ[X], u = C 2 * X ^ 2 + C 7 * X + C 3 +
        p * (X + C 1) * (X + C 2) * (X + C 3)) := by
  have hconj : u ∈ nilpotentIndexSet (-1) i ↔ negConj u ∈ nilpotentIndexSet 1 i := by
    simpa only [neg_neg] using negConj_mem_nilpotentIndexSet_iff u (-1) i
  rw [hconj, mem_nilpotentIndexSet_one_iff]
  constructor
  · rintro (⟨rfl, q, hq⟩ | ⟨rfl, q, hq⟩ | ⟨rfl, q, hq⟩)
    · left
      refine ⟨rfl, q.comp (-X), ?_⟩
      have hu := congrArg negConj hq
      rw [negConj_involutive, negConj_def] at hu
      rw [hu, mul_comp, sub_comp, X_comp, C_comp]
      ring
    · right; left
      refine ⟨rfl, -(q.comp (-X)), ?_⟩
      have hu := congrArg negConj hq
      rw [negConj_involutive, negConj_def] at hu
      rw [hu]
      simp only [add_comp, mul_comp, sub_comp, neg_comp, C_comp, X_comp]
      ring
    · right; right
      refine ⟨rfl, q.comp (-X), ?_⟩
      have hu := congrArg negConj hq
      rw [negConj_involutive, negConj_def] at hu
      rw [hu]
      simp only [add_comp, sub_comp, mul_comp, neg_comp, C_comp, X_comp, pow_comp]
      ring
  · rintro (⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩)
    · left
      refine ⟨rfl, p.comp (-X), ?_⟩
      rw [negConj_def]
      simp only [mul_comp, add_comp, X_comp, C_comp]
      ring
    · right; left
      refine ⟨rfl, -(p.comp (-X)), ?_⟩
      rw [negConj_def]
      simp only [sub_comp, add_comp, mul_comp, neg_comp, C_comp, X_comp]
      ring
    · right; right
      refine ⟨rfl, p.comp (-X), ?_⟩
      rw [negConj_def]
      simp only [add_comp, mul_comp, C_comp, X_comp, pow_comp]
      ring

lemma nilpotencyIndex_le_three_of_mem_neg_one {u : ℤ[X]} (hu : u ∈ nilpotentSet (-1)) :
    nilpotencyIndex u (-1) ≤ 3 := by
  have : u ∈ nilpotentIndexSet (-1) (nilpotencyIndex u (-1)) := ⟨hu, rfl⟩
  rw [mem_nilpotentIndexSet_neg_one_iff] at this
  rcases this with ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ <;> omega

/-- At `r = -1`, the length-`1` nilpotent integer sequence set is `{[-1, 0]}`. -/
theorem nilpotentIntSeqSet_neg_one_eq_one :
    nilpotentIntSeqSet (-1) 1 = {[-1, 0]} := by
  ext s
  rw [mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq Nat.one_pos, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_nilpotentIndexSet_neg_one_iff] at hu
    rcases hu with ⟨_, p, rfl⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
    · exact finiteOrbitSeq_one_of_eval (by simp)
    · omega
    · omega
  · rintro rfl
    refine ⟨(X + C 1) * 1, mem_nilpotentIndexSet_neg_one_iff.mpr (Or.inl ⟨rfl, 1, rfl⟩),
      finiteOrbitSeq_one_of_eval (by simp)⟩

/-- At `r = -1`, the length-`2` nilpotent integer sequence set is `{[-1, -2, 0]}`. -/
theorem nilpotentIntSeqSet_neg_one_eq_two :
    nilpotentIntSeqSet (-1) 2 = {[-1, -2, 0]} := by
  ext s
  rw [mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq (by decide : 0 < 2), Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_nilpotentIndexSet_neg_one_iff] at hu
    rcases hu with ⟨h1, _⟩ | ⟨_, p, rfl⟩ | ⟨h3, _⟩
    · omega
    · refine finiteOrbitSeq_two_of_eval ?_ ?_
      · simp only [eval_sub, eval_add, eval_mul, eval_neg, eval_C, eval_X]
        ring
      · simp only [eval_sub, eval_add, eval_mul, eval_neg, eval_C, eval_X]
        ring
    · omega
  · rintro rfl
    refine ⟨-C 2 * X - C 4 + 0 * (X + C 1) * (X + C 2),
      mem_nilpotentIndexSet_neg_one_iff.mpr (Or.inr (Or.inl ⟨rfl, 0, rfl⟩)),
      finiteOrbitSeq_two_of_eval ?_ ?_⟩
    · simp only [eval_sub, eval_add, eval_mul, eval_neg, eval_C, eval_X]
      ring
    · simp only [eval_sub, eval_add, eval_mul, eval_neg, eval_C, eval_X]
      ring

/-- At `r = -1`, the length-`3` nilpotent integer sequence set is `{[-1, -2, -3, 0]}`. -/
theorem nilpotentIntSeqSet_neg_one_eq_three :
    nilpotentIntSeqSet (-1) 3 = {[-1, -2, -3, 0]} := by
  ext s
  rw [mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq (by decide : 0 < 3), Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_nilpotentIndexSet_neg_one_iff] at hu
    rcases hu with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, p, rfl⟩
    · omega
    · omega
    · refine finiteOrbitSeq_three_of_eval ?_ ?_ ?_
      · simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
        ring
      · simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
        ring
      · simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
        ring
  · rintro rfl
    refine ⟨C 2 * X ^ 2 + C 7 * X + C 3 + 0 * (X + C 1) * (X + C 2) * (X + C 3),
      mem_nilpotentIndexSet_neg_one_iff.mpr (Or.inr (Or.inr ⟨rfl, 0, rfl⟩)),
      finiteOrbitSeq_three_of_eval ?_ ?_ ?_⟩
    · simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
      ring
    · simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
      ring
    · simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
      ring

/-- At `r = -1`, there are no nilpotent integer sequences of length `i > 3`. -/
theorem nilpotentIntSeqSet_neg_one_eq_empty_of_three_lt {i : ℕ} (hi : 3 < i) :
    nilpotentIntSeqSet (-1) i = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro s hs
  obtain ⟨u, hu, _⟩ := (mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq (by omega : 0 < i)).1 hs
  have hle := nilpotencyIndex_le_three_of_mem_neg_one hu.1
  have := hu.2
  omega

/-- Complete classification of the nilpotent integer sequence set at `r = -1`:
`nilpotentIntSeq (-1) = nilpotentIntSeqSet (-1) 1 ∪ nilpotentIntSeqSet (-1) 2 ∪`
`nilpotentIntSeqSet (-1) 3`. -/
theorem nilpotentIntSeq_neg_one_eq :
    nilpotentIntSeq (-1) =
      nilpotentIntSeqSet (-1) 1 ∪ nilpotentIntSeqSet (-1) 2 ∪ nilpotentIntSeqSet (-1) 3 := by
  ext s
  simp only [mem_nilpotentIntSeq_iff, Set.mem_union]
  constructor
  · rintro ⟨m, hm0, hs⟩
    rcases show m = 1 ∨ m = 2 ∨ m = 3 ∨ 3 < m by omega with rfl | rfl | rfl | hm3
    · exact Or.inl (Or.inl hs)
    · exact Or.inl (Or.inr hs)
    · exact Or.inr hs
    · rw [nilpotentIntSeqSet_neg_one_eq_empty_of_three_lt hm3] at hs
      exact False.elim hs
  · rintro ((hs | hs) | hs)
    · exact ⟨1, Nat.one_pos, hs⟩
    · exact ⟨2, by decide, hs⟩
    · exact ⟨3, by decide, hs⟩

end Fact13

section Fact14

/-- Complete classification of `nilpotentSet 0` (including `p = 0` for `u = 0`):
1. `X * p` (`p : ℤ[X]`), nilpotent at `0` of index `1`.
2. `(X - C a) * (X * p - 1)` (`a : ℤ`, `a ≠ 0`, `p : ℤ[X]`), nilpotent at `0` of index `2`. -/
theorem mem_nilpotentSet_zero_iff {u : ℤ[X]} :
    u ∈ nilpotentSet 0 ↔
      (∃ p : ℤ[X], u = X * p) ∨
      (∃ a : ℤ, a ≠ 0 ∧ ∃ p : ℤ[X], u = (X - C a) * (X * p - 1)) := by
  constructor
  · intro hu
    obtain ⟨m, hm0, hm⟩ := hu
    by_cases hu0 : u.eval 0 = 0
    · left
      obtain ⟨p, hp⟩ := dvd_iff_isRoot.mpr hu0
      exact ⟨p, by simpa using hp⟩
    · right
      let a := u.eval 0
      have ha : a ≠ 0 := hu0
      have hm_gt1 : 1 < m := by
        rcases Nat.lt_trichotomy m 1 with hlt | rfl | hgt
        · omega
        · rw [Function.iterate_one] at hm; exact False.elim (ha hm)
        · exact hgt
      obtain ⟨w, hw⟩ := exists_scaleDiv_of_dvd_eval_zero u dvd_rfl
      have hw0 : w.eval 0 = 1 := by
        have h := congrArg (fun f : ℤ[X] ↦ f.eval 0) hw
        simp only [eval_mul, eval_C, eval_comp, eval_X, mul_zero] at h
        change a * w.eval 0 = a at h
        exact mul_left_cancel₀ ha (by simpa [mul_one] using h)
      have hw_nil1 : w ∈ nilpotentSet 1 := by
        refine ⟨m - 1, Nat.sub_pos_of_lt hm_gt1, ?_⟩
        have hstep : a * (fun x ↦ w.eval x)^[m - 1] 1 = 0 := by
          rw [← hw0, ← Function.iterate_succ_apply (fun x ↦ w.eval x) (m - 1) 0,
            Nat.succ_eq_add_one, Nat.sub_add_cancel hm_gt1.le,
            ← iterate_eval_scaleDiv hw m 0, mul_zero]
          exact hm
        exact (mul_eq_zero.mp hstep).resolve_left ha
      have hw1_0 : w.eval 1 = 0 := by
        rcases mem_nilpotentSet_one_iff.mp hw_nil1 with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
        · rw [hq]; simp
        · exfalso
          have he := congrArg (fun f : ℤ[X] ↦ f.eval 0) hq
          rw [hw0] at he
          simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X] at he
          omega
        · exfalso
          have he := congrArg (fun f : ℤ[X] ↦ f.eval 0) hq
          rw [hw0] at he
          simp only [eval_sub, eval_add, eval_mul, eval_neg, eval_C, eval_X, eval_pow] at he
          omega
      have hua : u.eval a = 0 := by
        have h := congrArg (fun f : ℤ[X] ↦ f.eval 1) hw
        simp only [eval_mul, eval_C, eval_comp, eval_X, mul_one, hw1_0, mul_zero] at h
        exact h.symm
      obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hua
      have hq0 : q.eval 0 = -1 := by
        have h := congrArg (fun f : ℤ[X] ↦ f.eval 0) hq
        simp only [eval_mul, eval_sub, eval_X, eval_C, zero_sub] at h
        change a = -a * q.eval 0 at h
        have h' : a * (1 + q.eval 0) = 0 := by linarith
        have := (mul_eq_zero.mp h').resolve_left ha
        linarith
      have hX_dvd : (X - C 0) ∣ (q + 1) := by
        rw [dvd_iff_isRoot, IsRoot]
        simp [hq0]
      obtain ⟨p, hp⟩ := hX_dvd
      rw [C_0, sub_zero] at hp
      refine ⟨a, ha, p, ?_⟩
      have hqp : q = X * p - 1 := by rw [← hp]; ring
      rw [hq, hqp]
  · rintro (⟨p, rfl⟩ | ⟨a, _, p, rfl⟩)
    · exact ⟨1, Nat.one_pos, by simp⟩
    · refine ⟨2, by decide, ?_⟩
      simp [Function.iterate_succ_apply']

lemma mem_nilpotentIndexSet_zero_iff {u : ℤ[X]} {i : ℕ} :
    u ∈ nilpotentIndexSet 0 i ↔
      (i = 1 ∧ ∃ p : ℤ[X], u = X * p) ∨
      (i = 2 ∧ ∃ a : ℤ, a ≠ 0 ∧ ∃ p : ℤ[X], u = (X - C a) * (X * p - 1)) := by
  constructor
  · rintro ⟨hu_nil, rfl⟩
    rcases mem_nilpotentSet_zero_iff.mp hu_nil with ⟨p, rfl⟩ | ⟨a, ha, p, rfl⟩
    · left
      exact ⟨nilpotencyIndex_eq_one_iff.mpr (by simp), ⟨p, rfl⟩⟩
    · right
      refine ⟨(nilpotencyIndex_eq_iff (by decide : 0 < 2)).mpr ⟨?_, ?_⟩, ⟨a, ha, p, rfl⟩⟩
      · simp [Function.iterate_succ_apply']
      · intro k hk0 hk2
        have hk1 : k = 1 := by omega
        subst hk1
        rw [Function.iterate_one]
        simpa using ha
  · rintro (⟨rfl, p, rfl⟩ | ⟨rfl, a, ha, p, rfl⟩)
    · exact ⟨⟨1, Nat.one_pos, by simp⟩, nilpotencyIndex_eq_one_iff.mpr (by simp)⟩
    · refine ⟨⟨2, by decide, ?_⟩, (nilpotencyIndex_eq_iff (by decide : 0 < 2)).mpr ⟨?_, ?_⟩⟩
      · simp [Function.iterate_succ_apply']
      · simp [Function.iterate_succ_apply']
      · intro k hk0 hk2
        have hk1 : k = 1 := by omega
        subst hk1
        rw [Function.iterate_one]
        simpa using ha

lemma nilpotencyIndex_le_two_of_mem_zero {u : ℤ[X]} (hu : u ∈ nilpotentSet 0) :
    nilpotencyIndex u 0 ≤ 2 := by
  have : u ∈ nilpotentIndexSet 0 (nilpotencyIndex u 0) := ⟨hu, rfl⟩
  rw [mem_nilpotentIndexSet_zero_iff] at this
  rcases this with ⟨hi, _⟩ | ⟨hi, _⟩ <;> omega

/-- At `r = 0`, the length-`1` nilpotent integer sequence set is `{[0, 0]}`. -/
theorem nilpotentIntSeqSet_zero_eq_one :
    nilpotentIntSeqSet 0 1 = {[0, 0]} := by
  ext s
  rw [mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq Nat.one_pos, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_nilpotentIndexSet_zero_iff] at hu
    rcases hu with ⟨_, p, rfl⟩ | ⟨h2, _⟩
    · exact finiteOrbitSeq_one_of_eval (by simp)
    · omega
  · rintro rfl
    refine ⟨X * 0, mem_nilpotentIndexSet_zero_iff.mpr (Or.inl ⟨rfl, 0, rfl⟩),
      finiteOrbitSeq_one_of_eval (by simp)⟩

/-- At `r = 0`, the length-`2` nilpotent integer sequence set consists of all `[0, a, 0]` with
`a ≠ 0`. -/
theorem nilpotentIntSeqSet_zero_eq_two :
    nilpotentIntSeqSet 0 2 = {s | ∃ a : ℤ, a ≠ 0 ∧ s = [0, a, 0]} := by
  ext s
  rw [mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq (by decide : 0 < 2), Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_nilpotentIndexSet_zero_iff] at hu
    rcases hu with ⟨h1, _⟩ | ⟨_, a, ha, p, rfl⟩
    · omega
    · refine ⟨a, ha, finiteOrbitSeq_two_of_eval ?_ ?_⟩
      · simp
      · simp
  · rintro ⟨a, ha, rfl⟩
    refine ⟨(X - C a) * (X * 0 - 1),
      mem_nilpotentIndexSet_zero_iff.mpr (Or.inr ⟨rfl, a, ha, 0, rfl⟩),
      finiteOrbitSeq_two_of_eval (by simp) (by simp)⟩

/-- At `r = 0`, there are no nilpotent integer sequences of length `i > 2`. -/
theorem nilpotentIntSeqSet_zero_eq_empty_of_two_lt {i : ℕ} (hi : 2 < i) :
    nilpotentIntSeqSet 0 i = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro s hs
  obtain ⟨u, hu, _⟩ := (mem_nilpotentIntSeqSet_iff_exists_finiteOrbitSeq (by omega : 0 < i)).1 hs
  have hle := nilpotencyIndex_le_two_of_mem_zero hu.1
  have := hu.2
  omega

/-- Complete classification of the nilpotent integer sequence set at `r = 0`:
`nilpotentIntSeq 0 = nilpotentIntSeqSet 0 1 ∪ nilpotentIntSeqSet 0 2`. -/
theorem nilpotentIntSeq_zero_eq :
    nilpotentIntSeq 0 = nilpotentIntSeqSet 0 1 ∪ nilpotentIntSeqSet 0 2 := by
  ext s
  simp only [mem_nilpotentIntSeq_iff, Set.mem_union]
  constructor
  · rintro ⟨m, hm0, hs⟩
    rcases show m = 1 ∨ m = 2 ∨ 2 < m by omega with rfl | rfl | hm2
    · exact Or.inl hs
    · exact Or.inr hs
    · rw [nilpotentIntSeqSet_zero_eq_empty_of_two_lt hm2] at hs
      exact False.elim hs
  · rintro (hs | hs)
    · exact ⟨1, Nat.one_pos, hs⟩
    · exact ⟨2, by decide, hs⟩

end Fact14

end Papers.arxiv_2401_01435
