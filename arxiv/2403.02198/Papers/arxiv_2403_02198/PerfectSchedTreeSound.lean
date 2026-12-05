module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Friedetzky, David C. Kutner, George B.
   Mertzios, Iain A. Stewart, Amitabh Trehan, "Payment Scheduling in the Interval Debt Model",
   arXiv:2403.02198, https://arxiv.org/abs/2403.02198, DOI:
   https://doi.org/10.1016/j.tcs.2024.115028. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02198.PerfectSchedTreeHelpers

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Soundness of the Theorem 4 Multiditree Reduction

Proves the soundness direction of **Theorem 4** (`thm:perfsched multiditree`,
`tcs_idm.tex:1182-1343`): any valid AoN perfect schedule of `thm4RedCore Φ` induces a satisfying
assignment of `Φ`.
-/

public section

namespace Papers.arxiv_2403_02198

open Cslib.Logic.PL

private lemma thm4_root_eq (Φ : CNF3Reg) (σ : Schedule) (t : ℕ) :
    (thm4RedCore Φ).cash σ 0 t =
      (∑ i : Fin Φ.numVars,
        (cumFlow (thm4RedCore Φ) σ (1 + 3 * i.1 + 2) 0 t -
         cumFlow (thm4RedCore Φ) σ 0 (1 + 3 * i.1 + 2) t)) -
      (∑ j : Fin Φ.clauses.length,
        (cumFlow (thm4RedCore Φ) σ 0 (1 + 3 * Φ.numVars + 4 * j.1 + 2) t -
         cumFlow (thm4RedCore Φ) σ (1 + 3 * Φ.numVars + 4 * j.1 + 2) 0 t)) := by
  set I := thm4RedCore Φ
  rw [cash_eq_init_add_cumIn_sub_cumOut]
  have ha0 : I.initAsset 0 = 0 := by rw [thm4RedCore_initAsset]; simp
  rw [ha0, Nat.cast_zero, zero_add]
  have hsum_in : (∑ e : Fin I.debts.length,
      if I.debts[e].creditor = 0 then IDMInstance.paidBy σ e.1 t else 0) =
      (∑ i : Fin Φ.numVars, cumFlow I σ (1 + 3 * i.1 + 2) 0 t) +
      (∑ j : Fin Φ.clauses.length, cumFlow I σ (1 + 3 * Φ.numVars + 4 * j.1 + 2) 0 t) := by
    dsimp only [cumFlow_eq]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin Φ.numVars)),
      Finset.sum_comm (s := Finset.univ (α := Fin Φ.clauses.length)), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro e _
    by_cases hcr : I.debts[e].creditor = 0
    · rcases thm4RedCore_debt_cases Φ I.debts[e] (List.getElem_mem e.2) with
        ⟨i', hi', hvd⟩ | ⟨j', hj', hcd⟩
      · simp only [thm4VarDebts_eq, List.mem_cons, List.not_mem_nil, or_false] at hvd
        rcases hvd with h | h | h | h | h | h | h | h
        · rw [h] at hcr; dsimp only at hcr; omega
        · rw [h] at hcr; dsimp only at hcr; omega
        · rw [h] at hcr; dsimp only at hcr; omega
        · rw [h] at hcr; dsimp only at hcr; omega
        · rw [h] at hcr; dsimp only at hcr; omega
        · rw [h] at hcr; dsimp only at hcr; omega
        · have h1 : (∑ i : Fin Φ.numVars, if I.debts[e].debtor = 1 + 3 * i.1 + 2 ∧
              I.debts[e].creditor = 0 then IDMInstance.paidBy σ e.1 t else 0) =
              IDMInstance.paidBy σ e.1 t := by
            rw [Finset.sum_eq_single ⟨i', hi'⟩]
            · rw [h]; simp
            · intro i _ hne; have : i.1 ≠ i' := fun he => hne (Fin.ext he)
              rw [h]
              simp only [show 1 + 3 * i' + 2 ≠ 1 + 3 * i.1 + 2 by omega, false_and, ↓reduceIte]
            · intro hnm; exact absurd (Finset.mem_univ _) hnm
          have h2 : (∑ j : Fin Φ.clauses.length,
              if I.debts[e].debtor = 1 + 3 * Φ.numVars + 4 * j.1 + 2 ∧
                I.debts[e].creditor = 0 then IDMInstance.paidBy σ e.1 t else 0) = 0 := by
            apply Finset.sum_eq_zero; intro j _
            rw [h]; simp only [show 1 + 3 * i' + 2 ≠ 1 + 3 * Φ.numVars + 4 * j.1 + 2 by omega,
              false_and, ↓reduceIte]
          rw [h1, h2, add_zero]; simp only [hcr, ↓reduceIte]
        · rw [h] at hcr; dsimp only at hcr; omega
      · simp only [thm4ClauseDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_replicate, List.mem_flatMap] at hcd
        rcases hcd with (((h | h) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, _, hld⟩
        · rw [h] at hcr; dsimp only at hcr; omega
        · have h1 : (∑ i : Fin Φ.numVars, if I.debts[e].debtor = 1 + 3 * i.1 + 2 ∧
              I.debts[e].creditor = 0 then IDMInstance.paidBy σ e.1 t else 0) = 0 := by
            apply Finset.sum_eq_zero; intro i _
            rw [h]; simp only [show 1 + 3 * Φ.numVars + 4 * j' + 2 ≠ 1 + 3 * i.1 + 2 by omega,
              false_and, ↓reduceIte]
          have h2 : (∑ j : Fin Φ.clauses.length,
              if I.debts[e].debtor = 1 + 3 * Φ.numVars + 4 * j.1 + 2 ∧
                I.debts[e].creditor = 0 then IDMInstance.paidBy σ e.1 t else 0) =
              IDMInstance.paidBy σ e.1 t := by
            rw [Finset.sum_eq_single ⟨j', hj'⟩]
            · rw [h]; simp
            · intro j _ hne; have : j.1 ≠ j' := fun he => hne (Fin.ext he)
              rw [h]
              simp only [show 1 + 3 * Φ.numVars + 4 * j' + 2 ≠ 1 + 3 * Φ.numVars + 4 * j.1 + 2 by
                omega, false_and, ↓reduceIte]
            · intro hnm; exact absurd (Finset.mem_univ _) hnm
          rw [h1, h2, zero_add]; simp only [hcr, ↓reduceIte]
        · rw [h] at hcr; dsimp only at hcr; omega
        · rw [h] at hcr; dsimp only at hcr; omega
        · rcases hld with h | h | h | h <;> (rw [h] at hcr; dsimp only at hcr; omega)
    · simp only [Fin.getElem_fin] at hcr ⊢
      simp only [hcr, and_false, ↓reduceIte, Finset.sum_const_zero, add_zero]
  have hsum_out : (∑ e : Fin I.debts.length,
      if I.debts[e].debtor = 0 then IDMInstance.paidBy σ e.1 t else 0) =
      (∑ i : Fin Φ.numVars, cumFlow I σ 0 (1 + 3 * i.1 + 2) t) +
      (∑ j : Fin Φ.clauses.length, cumFlow I σ 0 (1 + 3 * Φ.numVars + 4 * j.1 + 2) t) := by
    dsimp only [cumFlow_eq]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin Φ.numVars)),
      Finset.sum_comm (s := Finset.univ (α := Fin Φ.clauses.length)), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro e _
    by_cases hdb : I.debts[e].debtor = 0
    · rcases thm4RedCore_debt_cases Φ I.debts[e] (List.getElem_mem e.2) with
        ⟨i', hi', hvd⟩ | ⟨j', hj', hcd⟩
      · simp only [thm4VarDebts_eq, List.mem_cons, List.not_mem_nil, or_false] at hvd
        rcases hvd with h | h | h | h | h | h | h | h
        · rw [h] at hdb; dsimp only at hdb; omega
        · rw [h] at hdb; dsimp only at hdb; omega
        · rw [h] at hdb; dsimp only at hdb; omega
        · rw [h] at hdb; dsimp only at hdb; omega
        · rw [h] at hdb; dsimp only at hdb; omega
        · rw [h] at hdb; dsimp only at hdb; omega
        · rw [h] at hdb; dsimp only at hdb; omega
        · have h1 : (∑ i : Fin Φ.numVars, if I.debts[e].debtor = 0 ∧
              I.debts[e].creditor = 1 + 3 * i.1 + 2 then IDMInstance.paidBy σ e.1 t else 0) =
              IDMInstance.paidBy σ e.1 t := by
            rw [Finset.sum_eq_single ⟨i', hi'⟩]
            · rw [h]; simp
            · intro i _ hne; have : i.1 ≠ i' := fun he => hne (Fin.ext he)
              rw [h]
              simp only [show 1 + 3 * i' + 2 ≠ 1 + 3 * i.1 + 2 by omega, and_false, ↓reduceIte]
            · intro hnm; exact absurd (Finset.mem_univ _) hnm
          have h2 : (∑ j : Fin Φ.clauses.length,
              if I.debts[e].debtor = 0 ∧
                I.debts[e].creditor = 1 + 3 * Φ.numVars + 4 * j.1 + 2
              then IDMInstance.paidBy σ e.1 t else 0) = 0 := by
            apply Finset.sum_eq_zero; intro j _
            rw [h]; simp only [show 1 + 3 * i' + 2 ≠ 1 + 3 * Φ.numVars + 4 * j.1 + 2 by omega,
              and_false, ↓reduceIte]
          rw [h1, h2, add_zero]; simp only [hdb, ↓reduceIte]
      · simp only [thm4ClauseDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_replicate, List.mem_flatMap] at hcd
        rcases hcd with (((h | h) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, _, hld⟩
        · have h1 : (∑ i : Fin Φ.numVars, if I.debts[e].debtor = 0 ∧
              I.debts[e].creditor = 1 + 3 * i.1 + 2
              then IDMInstance.paidBy σ e.1 t else 0) = 0 := by
            apply Finset.sum_eq_zero; intro i _
            rw [h]; simp only [show 1 + 3 * Φ.numVars + 4 * j' + 2 ≠ 1 + 3 * i.1 + 2 by omega,
              and_false, ↓reduceIte]
          have h2 : (∑ j : Fin Φ.clauses.length,
              if I.debts[e].debtor = 0 ∧
                I.debts[e].creditor = 1 + 3 * Φ.numVars + 4 * j.1 + 2
              then IDMInstance.paidBy σ e.1 t else 0) =
              IDMInstance.paidBy σ e.1 t := by
            rw [Finset.sum_eq_single ⟨j', hj'⟩]
            · rw [h]; simp
            · intro j _ hne; have : j.1 ≠ j' := fun he => hne (Fin.ext he)
              rw [h]
              simp only [show 1 + 3 * Φ.numVars + 4 * j' + 2 ≠ 1 + 3 * Φ.numVars + 4 * j.1 + 2 by
                omega, and_false, ↓reduceIte]
            · intro hnm; exact absurd (Finset.mem_univ _) hnm
          rw [h1, h2, zero_add]; simp only [hdb, ↓reduceIte]
        · rw [h] at hdb; dsimp only at hdb; omega
        · rw [h] at hdb; dsimp only at hdb; omega
        · rw [h] at hdb; dsimp only at hdb; omega
        · rcases hld with h | h | h | h <;> (rw [h] at hdb; dsimp only at hdb; omega)
    · simp only [Fin.getElem_fin] at hdb ⊢
      simp only [hdb, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero]
  rw [hsum_in, hsum_out]
  simp only [Finset.sum_sub_distrib]
  ring

private lemma thm4_B_eq_ae {Φ : CNF3Reg} (hΦ : Φ.IsValid) {σ : Schedule}
    (hval : (thm4RedCore Φ).IsValidScheduleWithBailout .AoN (fun _ => 0) σ)
    (hperf : ∀ (e : Fin (thm4RedCore Φ).debts.length) (t : ℕ), ¬ (thm4RedCore Φ).IsOverdue σ e t)
    {j : ℕ} (hj : j < Φ.clauses.length) {t : ℕ} (ht : t ≤ 10 * Φ.numVars) :
    let I := thm4RedCore Φ
    let b := 1 + 3 * Φ.numVars + 4 * j
    cumFlow I σ 0 (b + 2) t - cumFlow I σ (b + 2) 0 t =
      I.cash σ (b + 1) t + I.cash σ (b + 2) t := by
  intro I b
  let Sc : Finset ℕ := {b, b + 1, b + 2, b + 3}
  have hsum := sum_subset_cash I σ Sc t
  have hinit : (∑ v ∈ Sc, (I.initAsset v : ℚ)) = 1 := by
    simp only [Sc, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      show b ≠ b + 1 by omega, show b ≠ b + 2 by omega, show b ≠ b + 3 by omega,
      show b + 1 ≠ b + 2 by omega, show b + 1 ≠ b + 3 by omega, show b + 2 ≠ b + 3 by omega,
      or_self, not_false_eq_true, Finset.sum_singleton]
    have ha0 : I.initAsset b = 1 := by rw [thm4RedCore_initAsset]; split_ifs <;> omega
    have ha1 : I.initAsset (b + 1) = 0 := by rw [thm4RedCore_initAsset]; split_ifs <;> omega
    have ha2 : I.initAsset (b + 2) = 0 := by rw [thm4RedCore_initAsset]; split_ifs <;> omega
    have ha3 : I.initAsset (b + 3) = 0 := by rw [thm4RedCore_initAsset]; split_ifs <;> omega
    rw [ha0, ha1, ha2, ha3]; norm_num
  have hcin : (∑ e : Fin I.debts.length,
      if I.debts[e].debtor ∉ Sc ∧ I.debts[e].creditor ∈ Sc
      then IDMInstance.paidBy σ e.1 t else 0) = cumFlow I σ 0 (b + 2) t := by
    dsimp only [cumFlow_eq]; apply Finset.sum_congr rfl; intro e _
    have hiff : (I.debts[e].debtor ∉ Sc ∧ I.debts[e].creditor ∈ Sc) ↔
        (I.debts[e].debtor = 0 ∧ I.debts[e].creditor = b + 2) := by
      simp only [Sc, Finset.mem_insert, Finset.mem_singleton, not_or]
      rcases thm4RedCore_debt_cases Φ I.debts[e] (List.getElem_mem e.2) with
        ⟨i', _, hvd⟩ | ⟨j', _, hcd⟩
      · simp only [thm4VarDebts_eq, List.mem_cons, List.not_mem_nil, or_false] at hvd
        rcases hvd with h | h | h | h | h | h | h | h <;> rw [h] <;> dsimp only [b] <;> omega
      · simp only [thm4ClauseDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_replicate, List.mem_flatMap] at hcd
        rcases hcd with (((h | h) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, _, hld⟩
        · rw [h]; dsimp only [b]; omega
        · rw [h]; dsimp only [b]; omega
        · rw [h]; dsimp only [b]; omega
        · rw [h]; dsimp only [b]; omega
        · rcases hld with h | h | h | h <;> (rw [h]; dsimp only [b]; omega)
    simp only [hiff]
  have hcout : (∑ e : Fin I.debts.length,
      if I.debts[e].debtor ∈ Sc ∧ I.debts[e].creditor ∉ Sc
      then IDMInstance.paidBy σ e.1 t else 0) = cumFlow I σ (b + 2) 0 t := by
    dsimp only [cumFlow_eq]; apply Finset.sum_congr rfl; intro e _
    have hiff : (I.debts[e].debtor ∈ Sc ∧ I.debts[e].creditor ∉ Sc) ↔
        (I.debts[e].debtor = b + 2 ∧ I.debts[e].creditor = 0) := by
      simp only [Sc, Finset.mem_insert, Finset.mem_singleton, not_or]
      rcases thm4RedCore_debt_cases Φ I.debts[e] (List.getElem_mem e.2) with
        ⟨i', _, hvd⟩ | ⟨j', _, hcd⟩
      · simp only [thm4VarDebts_eq, List.mem_cons, List.not_mem_nil, or_false] at hvd
        rcases hvd with h | h | h | h | h | h | h | h <;> rw [h] <;> dsimp only [b] <;> omega
      · simp only [thm4ClauseDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_replicate, List.mem_flatMap] at hcd
        rcases hcd with (((h | h) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, _, hld⟩
        · rw [h]; dsimp only [b]; omega
        · rw [h]; dsimp only [b]; omega
        · rw [h]; dsimp only [b]; omega
        · rw [h]; dsimp only [b]; omega
        · rcases hld with h | h | h | h <;> (rw [h]; dsimp only [b]; omega)
    simp only [hiff]
  have hbd := thm4_cl_bd_cash hΦ hval hperf j hj t ht
  rw [hinit, hcin, hcout] at hsum
  simp only [Sc, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    show b ≠ b + 1 by omega, show b ≠ b + 2 by omega, show b ≠ b + 3 by omega,
    show b + 1 ≠ b + 2 by omega, show b + 1 ≠ b + 3 by omega, show b + 2 ≠ b + 3 by omega,
    or_self, not_false_eq_true, Finset.sum_singleton] at hsum
  have hbd_sum : I.cash σ b t + I.cash σ (b + 3) t = 1 := by
    rcases hbd with ⟨h1, h2⟩
    split_ifs at h1 h2 <;> linarith
  linarith

private lemma thm4_L_outside {Φ : CNF3Reg} (hΦ : Φ.IsValid) {σ : Schedule}
    (hval : (thm4RedCore Φ).IsValidScheduleWithBailout .AoN (fun _ => 0) σ)
    (hperf : ∀ (e : Fin (thm4RedCore Φ).debts.length) (t : ℕ), ¬ (thm4RedCore Φ).IsOverdue σ e t)
    {i : ℕ} (hi : i < Φ.numVars) {t : ℕ} (ht : t ≤ 10 * Φ.numVars)
    (hcase : t < 10 * i + 1 ∨ 10 * i + 9 ≤ t) :
    cumFlow (thm4RedCore Φ) σ (1 + 3 * i + 2) 0 t -
      cumFlow (thm4RedCore Φ) σ 0 (1 + 3 * i + 2) t = 0 := by
  set I := thm4RedCore Φ
  have hlife : I.lifetime = 10 * Φ.numVars := thm4RedCore_lifetime hΦ
  have hunit : ∀ e : Fin I.debts.length, I.debts[e].amount = 1 := fun e =>
    (thm4RedCore_restriction hΦ).2.2.1 _ (List.getElem_mem e.2)
  have hfull : ∀ (e : Fin I.debts.length) (t : ℕ), I.debts[e].deadline ≤ t → t ≤ 10 * Φ.numVars →
      IDMInstance.paidBy σ e.1 t = 1 := fun e t hdl ht' => by
    have := paidBy_eq_amount_of_ge_deadline hval hperf e hdl (by rw [hlife]; exact ht')
    rwa [hunit e, Nat.cast_one] at this
  have hzero : ∀ (e : Fin I.debts.length) (t : ℕ), t < I.debts[e].start →
      IDMInstance.paidBy σ e.1 t = 0 := fun e t hlt => thm4_paidBy_eq_zero_of_lt_start hval e hlt
  obtain ⟨e1, he1, huniq1⟩ := thm4_var_unique_w0 Φ i hi
  obtain ⟨e2, he2, huniq2⟩ := thm4_var_unique_0w Φ i hi
  have hde1 : I.debts[e1].start = 10 * i + 1 ∧ I.debts[e1].deadline = 10 * i + 9 := by
    rcases thm4RedCore_debt_cases Φ I.debts[e1] (List.getElem_mem e1.2) with
      ⟨i', _, hvd⟩ | ⟨j', _, hcd⟩
    · simp only [thm4VarDebts_eq, List.mem_cons, List.not_mem_nil, or_false] at hvd
      rcases hvd with h | h | h | h | h | h | h | h <;>
        (rw [h] at he1; dsimp only at he1; try omega)
      rw [h]; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    · simp only [thm4ClauseDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_replicate, List.mem_flatMap] at hcd
      rcases hcd with (((h | h) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, _, hld⟩
      · rw [h] at he1; dsimp only at he1; omega
      · rw [h] at he1; dsimp only at he1; omega
      · rw [h] at he1; dsimp only at he1; omega
      · rw [h] at he1; dsimp only at he1; omega
      · rcases hld with h | h | h | h <;> (rw [h] at he1; dsimp only at he1; omega)
  have hde2 : I.debts[e2].start = 10 * i + 1 ∧ I.debts[e2].deadline = 10 * i + 9 := by
    rcases thm4RedCore_debt_cases Φ I.debts[e2] (List.getElem_mem e2.2) with
      ⟨i', _, hvd⟩ | ⟨j', _, hcd⟩
    · simp only [thm4VarDebts_eq, List.mem_cons, List.not_mem_nil, or_false] at hvd
      rcases hvd with h | h | h | h | h | h | h | h <;>
        (rw [h] at he2; dsimp only at he2; try omega)
      rw [h]; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    · simp only [thm4ClauseDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_replicate, List.mem_flatMap] at hcd
      rcases hcd with (((h | h) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, _, hld⟩
      · rw [h] at he2; dsimp only at he2; omega
      · rw [h] at he2; dsimp only at he2; omega
      · rw [h] at he2; dsimp only at he2; omega
      · rw [h] at he2; dsimp only at he2; omega
      · rcases hld with h | h | h | h <;> (rw [h] at he2; dsimp only at he2; omega)
  have hs1 : cumFlow I σ (1 + 3 * i + 2) 0 t = IDMInstance.paidBy σ e1.1 t := by
    dsimp only [cumFlow_eq]; rw [Finset.sum_eq_single e1]
    · dsimp only [I]; rw [ite_eq_left_iff.mpr fun h => absurd he1 h]
    · intro e _ hne; simp only [ite_eq_right_iff]; intro h; exact absurd (huniq1 e h) hne
    · intro hnm; exact absurd (Finset.mem_univ e1) hnm
  have hs2 : cumFlow I σ 0 (1 + 3 * i + 2) t = IDMInstance.paidBy σ e2.1 t := by
    dsimp only [cumFlow_eq]; rw [Finset.sum_eq_single e2]
    · dsimp only [I]; rw [ite_eq_left_iff.mpr fun h => absurd he2 h]
    · intro e _ hne; simp only [ite_eq_right_iff]; intro h; exact absurd (huniq2 e h) hne
    · intro hnm; exact absurd (Finset.mem_univ e2) hnm
  rw [hs1, hs2]
  rcases hcase with hlt | hge
  · rw [hzero e1 t (by omega), hzero e2 t (by omega), sub_self]
  · rw [hfull e1 t (by omega) ht, hfull e2 t (by omega) ht, sub_self]

private lemma thm4_cum_01 {Φ : CNF3Reg} (hΦ : Φ.IsValid) {σ : Schedule}
    (hval : (thm4RedCore Φ).IsValidScheduleWithBailout .AoN (fun _ => 0) σ)
    {i : ℕ} (hi : i < Φ.numVars) {t : ℕ} (ht : t ≤ 10 * Φ.numVars) :
    (cumFlow (thm4RedCore Φ) σ (1 + 3 * i + 2) 0 t = 0 ∨
      cumFlow (thm4RedCore Φ) σ (1 + 3 * i + 2) 0 t = 1) ∧
    (cumFlow (thm4RedCore Φ) σ 0 (1 + 3 * i + 2) t = 0 ∨
      cumFlow (thm4RedCore Φ) σ 0 (1 + 3 * i + 2) t = 1) := by
  set I := thm4RedCore Φ
  have hlife : I.lifetime = 10 * Φ.numVars := thm4RedCore_lifetime hΦ
  have hunit : ∀ e : Fin I.debts.length, I.debts[e].amount = 1 := fun e =>
    (thm4RedCore_restriction hΦ).2.2.1 _ (List.getElem_mem e.2)
  constructor
  · obtain ⟨e0, he0, huniq⟩ := thm4_var_unique_w0 Φ i hi
    have hsum : cumFlow I σ (1 + 3 * i + 2) 0 t = IDMInstance.paidBy σ e0.1 t := by
      dsimp only [cumFlow_eq]
      rw [Finset.sum_eq_single e0]
      · dsimp only [I]; rw [ite_eq_left_iff.mpr fun h => absurd he0 h]
      · intro e _ hne; simp only [ite_eq_right_iff]; intro h; exact absurd (huniq e h) hne
      · intro hnm; exact absurd (Finset.mem_univ e0) hnm
    rw [hsum]
    exact paidBy_mem_zero_one_of_aon_unit hval e0 (hunit e0) (by rw [hlife]; exact ht)
  · obtain ⟨e0, he0, huniq⟩ := thm4_var_unique_0w Φ i hi
    have hsum : cumFlow I σ 0 (1 + 3 * i + 2) t = IDMInstance.paidBy σ e0.1 t := by
      dsimp only [cumFlow_eq]
      rw [Finset.sum_eq_single e0]
      · dsimp only [I]; rw [ite_eq_left_iff.mpr fun h => absurd he0 h]
      · intro e _ hne; simp only [ite_eq_right_iff]; intro h; exact absurd (huniq e h) hne
      · intro hnm; exact absurd (Finset.mem_univ e0) hnm
    rw [hsum]
    exact paidBy_mem_zero_one_of_aon_unit hval e0 (hunit e0) (by rw [hlife]; exact ht)

private lemma thm4_sound_core {Φ : CNF3Reg} (hΦ : Φ.IsValid)
    (f_w0 f_0w B : ℕ → ℕ → ℚ) (c0 : ℕ → ℚ)
    (hB_nn : ∀ j < Φ.clauses.length, ∀ t ≤ 10 * Φ.numVars, 0 ≤ B j t)
    (hcl_pos : ∀ j (hj : j < Φ.clauses.length), ∃ l ∈ Φ.clauses[j], 0 < B j (thm4LitTime Φ j l))
    (hL_out : ∀ i < Φ.numVars, ∀ t ≤ 10 * Φ.numVars,
      t < 10 * i + 1 ∨ 10 * i + 9 ≤ t → f_w0 i t - f_0w i t = 0)
    (hc0_nn : ∀ t ≤ 10 * Φ.numVars, 0 ≤ c0 t)
    (hroot : ∀ t ≤ 10 * Φ.numVars,
      c0 t = (∑ i : Fin Φ.numVars, (f_w0 i.1 t - f_0w i.1 t)) -
        (∑ j : Fin Φ.clauses.length, B j.1 t))
    (h01 : ∀ i < Φ.numVars, ∀ t ≤ 10 * Φ.numVars,
      (f_w0 i t = 0 ∨ f_w0 i t = 1) ∧ (f_0w i t = 0 ∨ f_0w i t = 1))
    (hmono_w0 : ∀ i < Φ.numVars, ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ 10 * Φ.numVars → f_w0 i t₁ ≤ f_w0 i t₂)
    (hmono_0w : ∀ i < Φ.numVars, ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ 10 * Φ.numVars → f_0w i t₁ ≤ f_0w i t₂)
    (hmid : ∀ i < Φ.numVars, f_w0 i (10 * i + 4) - f_0w i (10 * i + 4) ≤ 0) :
    Φ ∈ ThreeSatThreeReg := by
  refine ⟨hΦ, fun i => decide (f_0w i (10 * i + 4) = 1), ?_⟩
  rw [CNF.eval_eq_true_iff]
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨l, hl, hBj_pos⟩ := hcl_pos j hj
  rw [Clause.eval_eq_true_iff]
  refine ⟨l, hl, ?_⟩
  have hlt : l.1 < Φ.numVars := (hΦ.2.2.1 _ (List.getElem_mem hj)).2.2 l hl
  have hocc := occBefore_le_one hΦ hj hl
  set s := thm4LitTime Φ j l
  have htb := thm4LitTime_bounds hΦ hj hl
  have hsT : s ≤ 10 * Φ.numVars := by omega
  have hsumL : (∑ i : Fin Φ.numVars, (f_w0 i.1 s - f_0w i.1 s)) = f_w0 l.1 s - f_0w l.1 s := by
    rw [Finset.sum_eq_single ⟨l.1, hlt⟩]
    · intro i _ hne
      have hne' : i.1 ≠ l.1 := fun h => hne (Fin.ext h)
      apply hL_out i.1 i.2 s hsT
      dsimp only [s, thm4LitTime_eq]
      cases l.2 <;> simp <;> omega
    · intro hnm; exact absurd (Finset.mem_univ _) hnm
  have hsumB : B j s ≤ ∑ j' : Fin Φ.clauses.length, B j'.1 s :=
    Finset.single_le_sum (f := fun j' : Fin Φ.clauses.length => B j'.1 s)
      (fun j' _ => hB_nn j'.1 j'.2 s hsT) (Finset.mem_univ ⟨j, hj⟩)
  have hc0 := hc0_nn s hsT
  have hr := hroot s hsT
  rw [hsumL] at hr
  have hL_pos : 0 < f_w0 l.1 s - f_0w l.1 s := by linarith
  have h01s := h01 l.1 hlt s hsT
  have hw0_1 : f_w0 l.1 s = 1 := by
    rcases h01s.1 with h0 | h1
    · exfalso; rcases h01s.2 with h0' | h1' <;> linarith
    · exact h1
  have h0w_0 : f_0w l.1 s = 0 := by
    rcases h01s.2 with h0 | h1
    · exact h0
    · exfalso; linarith
  rcases l with ⟨i, pol⟩
  dsimp only [Literal.eval]
  cases pol
  · have hle : 10 * i + 4 ≤ s := by dsimp only [s, thm4LitTime_eq]; simp; omega
    have hmono := hmono_0w i hlt (10 * i + 4) s hle hsT
    have hneq : f_0w i (10 * i + 4) ≠ 1 := by linarith
    simp [hneq]
  · have hle : s ≤ 10 * i + 4 := by dsimp only [s, thm4LitTime_eq]; simp; omega
    have hmono := hmono_w0 i hlt s (10 * i + 4) hle (by omega)
    have hmi := hmid i hlt
    have h1 : f_0w i (10 * i + 4) = 1 := by
      rcases (h01 i hlt (10 * i + 4) (by omega)).2 with h0 | h1
      · linarith
      · exact h1
    simp [h1]

/-- Soundness of Theorem 4: if `thm4RedCore Φ` has a valid perfect AoN schedule, then `Φ` is
satisfiable. -/
lemma thm4RedCore_sound {Φ : CNF3Reg} (hΦ : Φ.IsValid)
    (hmem : thm4RedCore Φ ∈ PerfectScheduling .AoN) : Φ ∈ ThreeSatThreeReg := by
  rcases hmem with ⟨_, σ, hval, hperf⟩
  have hlife : (thm4RedCore Φ).lifetime = 10 * Φ.numVars := thm4RedCore_lifetime hΦ
  have hnodes : (thm4RedCore Φ).numNodes = 1 + 3 * Φ.numVars + 4 * Φ.clauses.length := rfl
  have hB_eq_ae : ∀ j < Φ.clauses.length, ∀ t ≤ 10 * Φ.numVars,
      let b := 1 + 3 * Φ.numVars + 4 * j
      cumFlow (thm4RedCore Φ) σ 0 (b + 2) t - cumFlow (thm4RedCore Φ) σ (b + 2) 0 t =
        (thm4RedCore Φ).cash σ (b + 1) t + (thm4RedCore Φ).cash σ (b + 2) t :=
    fun j hj t ht => thm4_B_eq_ae hΦ hval hperf hj ht
  refine thm4_sound_core hΦ
    (fun i t => cumFlow (thm4RedCore Φ) σ (1 + 3 * i + 2) 0 t)
    (fun i t => cumFlow (thm4RedCore Φ) σ 0 (1 + 3 * i + 2) t)
    (fun j t => cumFlow (thm4RedCore Φ) σ 0 (1 + 3 * Φ.numVars + 4 * j + 2) t -
      cumFlow (thm4RedCore Φ) σ (1 + 3 * Φ.numVars + 4 * j + 2) 0 t)
    (fun t => (thm4RedCore Φ).cash σ 0 t)
    (fun j hj t ht => by
      rw [hB_eq_ae j hj t ht]
      exact add_nonneg
        (hval.2.1 _ (by rw [hnodes]; omega) t (by rw [hlife]; exact ht))
        (hval.2.1 _ (by rw [hnodes]; omega) t (by rw [hlife]; exact ht)))
    (fun j hj => thm4_cl_pos hΦ hval hperf hB_eq_ae hj)
    (fun i hi t ht hc => thm4_L_outside hΦ hval hperf hi ht hc)
    (fun t ht => hval.2.1 0 (by rw [hnodes]; omega) t (by rw [hlife]; exact ht))
    (fun t _ => thm4_root_eq Φ σ t)
    (fun i hi t ht => thm4_cum_01 hΦ hval hi ht)
    (fun i _ t₁ t₂ hle ht₂ => cumFlow_mono hval (1 + 3 * i + 2) 0 hle (by rw [hlife]; exact ht₂))
    (fun i _ t₁ t₂ hle ht₂ => cumFlow_mono hval 0 (1 + 3 * i + 2) hle (by rw [hlife]; exact ht₂))
    (fun i hi => thm4_var_L_mid_le hΦ hval hperf i hi)

end Papers.arxiv_2403_02198
