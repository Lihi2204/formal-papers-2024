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

public import Papers.arxiv_2403_02198.PerfectSchedDAGSound

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Theorem 3: NP-Completeness of Perfect Scheduling on Restricted DAGs (AoN & PP)

Formalizes **Theorem 3** (`thm:perfschedDAG`, `tcs_idm.tex:1037-1180`): completeness of
`thm3RedCore`, polynomial-time computability of `thm3Reduction`, NP-completeness of
`PerfectScheduling` (plus `BankruptcyMinimization` and `BailoutMinimization` corollaries) on
restricted DAGs for AoN and PP, and the joint non-vacuity witness `thm3_nonvacuous`.
-/

public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

private def thm3PayTime (n : ℕ) (X : ℕ → Bool) (d : Debt) : ℕ :=
  if d.start = 3 then 3
  else if d.deadline = 1 then 1
  else if d.debtor < 2 * n then
    let k := (d.creditor - 4 * n) / 5
    if X (k / 2) = decide (k % 2 = 0) then 1 else 3
  else if d.debtor < 4 * n then
    let k := d.debtor - 2 * n
    if X (k / 2) = decide (k % 2 = 0) then 1 else 3
  else
    let k := (d.debtor - 4 * n) / 5
    let act := decide (X (k / 2) = decide (k % 2 = 0))
    if d.creditor < 4 * n then
      if act then 1 else 3
    else if d.start = 2 then
      if act then 3 else 2
    else if d.deadline = 2 then
      if act then 1 else 2
    else
      if act then 3 else 1

private lemma thm3_zero_range (N : ℕ) (f : ℕ → ℚ) (hf : ∀ i < N, f i = 0) :
    ((List.range N).map f).sum = 0 := by
  apply List.sum_eq_zero; intro x hx
  rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
  exact hf i (List.mem_range.mp hi)

private lemma thm3_single_range (N i0 : ℕ) (f : ℕ → ℚ) (hi0 : i0 < N)
    (hoth : ∀ i < N, i ≠ i0 → f i = 0) : ((List.range N).map f).sum = f i0 := by
  have hsr : ∀ k, ((List.range k).map f).sum = ∑ j ∈ Finset.range k, f j := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih, Finset.sum_range_succ]
  rw [hsr, Finset.sum_eq_single i0]
  · intro j hj hne; exact hoth j (Finset.mem_range.mp hj) hne
  · intro hnm; exact absurd (Finset.mem_range.mpr hi0) hnm

private lemma thm3_nonneg_range (N : ℕ) (f : ℕ → ℚ) (hf : ∀ i < N, 0 ≤ f i) :
    0 ≤ ((List.range N).map f).sum := by
  have hsr : ∀ k, ((List.range k).map f).sum = ∑ j ∈ Finset.range k, f j := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih, Finset.sum_range_succ]
  rw [hsr]
  exact Finset.sum_nonneg fun j hj => hf j (Finset.mem_range.mp hj)

private lemma thm3RedCore_complete_case5 {Φ : CNF3Reg} (hΦ : Φ.IsValid)
    {X : ℕ → Bool} (hX : Φ.clauses.eval X = true) {v t : ℕ}
    (_hv : v < (thm3RedCore Φ).numNodes) (hv4 : ¬ v < 14 * Φ.numVars) :
    let n := Φ.numVars
    let m := Φ.clauses.length
    let payTime := thm3PayTime n X
    let net : Debt → ℚ := fun d =>
      (if d.creditor = v ∧ payTime d ≤ t then (d.amount : ℚ) else 0) -
      (if d.debtor = v ∧ payTime d ≤ t then (d.amount : ℚ) else 0)
    0 ≤ ((thm3RedCore Φ).initAsset v : ℚ) +
      (((List.range n).map fun i =>
          (([⟨i, n + i, 1, 3, 3⟩, ⟨n + i, 4 * n + 5 * (2 * i) + 2, 1, 1, 3⟩,
            ⟨n + i, 4 * n + 5 * (2 * i + 1) + 2, 1, 1, 3⟩] : List Debt).map net).sum).sum +
       (((List.range (2 * n)).map fun k =>
          (([⟨4 * n + 5 * k, 4 * n + 5 * k + 1, 2, 3, 3⟩,
            ⟨4 * n + 5 * k + 1, 2 * n + k, 2, 1, 3⟩,
            ⟨4 * n + 5 * k + 1, 4 * n + 5 * k + 2, 1, 2, 3⟩,
            ⟨4 * n + 5 * k + 1, 4 * n + 5 * k + 3, 1, 1, 3⟩,
            ⟨4 * n + 5 * k + 2, 4 * n + 5 * k + 3, 1, 1, 2⟩,
            ⟨4 * n + 5 * k + 3, 4 * n + 5 * k + 4, 1, 1, 1⟩] : List Debt).map net).sum).sum +
        (((List.range m).map fun j =>
          (((Φ.clauses.getD j []).map fun l =>
            (⟨2 * n + thm3LitIdx l.1 l.2, 14 * n + j, 1, 1, 3⟩ : Debt)).map net).sum).sum +
         (((List.range m).map fun j =>
          (⟨14 * n + j, 14 * n + m + j, 1, 1, 1⟩ : Debt)).map net).sum))) := by
  dsimp only
  set I := thm3RedCore Φ; set n := Φ.numVars; set m := Φ.clauses.length
  set payTime := thm3PayTime n X
  let net : Debt → ℚ := fun d =>
    (if d.creditor = v ∧ payTime d ≤ t then (d.amount : ℚ) else 0) -
    (if d.debtor = v ∧ payTime d ≤ t then (d.amount : ℚ) else 0)
  have hzero_list : ∀ (L : List Debt), (∀ d ∈ L, d.creditor ≠ v ∧ d.debtor ≠ v) →
      (L.map net).sum = 0 := by
    intro L hL; apply List.sum_eq_zero; intro x hx
    rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
    obtain ⟨hc, hdb⟩ := hL d hd; simp [net, hc, hdb]
  have hi : I.initAsset v = 0 := by rw [thm3RedCore_initAsset]; split_ifs <;> omega
  rw [hi, Nat.cast_zero, zero_add]
  have h1 : ((List.range n).map fun i =>
      (([⟨i, n + i, 1, 3, 3⟩, ⟨n + i, 4 * n + 5 * (2 * i) + 2, 1, 1, 3⟩,
        ⟨n + i, 4 * n + 5 * (2 * i + 1) + 2, 1, 1, 3⟩] : List Debt).map net).sum).sum = 0 :=
    thm3_zero_range _ _ fun i hi => hzero_list _ fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> dsimp only <;> omega
  have h2 : ((List.range (2 * n)).map fun k =>
      (([⟨4 * n + 5 * k, 4 * n + 5 * k + 1, 2, 3, 3⟩,
        ⟨4 * n + 5 * k + 1, 2 * n + k, 2, 1, 3⟩,
        ⟨4 * n + 5 * k + 1, 4 * n + 5 * k + 2, 1, 2, 3⟩,
        ⟨4 * n + 5 * k + 1, 4 * n + 5 * k + 3, 1, 1, 3⟩,
        ⟨4 * n + 5 * k + 2, 4 * n + 5 * k + 3, 1, 1, 2⟩,
        ⟨4 * n + 5 * k + 3, 4 * n + 5 * k + 4, 1, 1, 1⟩] : List Debt).map net).sum).sum = 0 :=
    thm3_zero_range _ _ fun k hk => hzero_list _ fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  rw [h1, h2, zero_add, zero_add]
  by_cases hv5 : v < 14 * n + m
  · set j0 := v - 14 * n
    have hj0 : j0 < m := by omega
    have hcl_mem : Φ.clauses[j0] ∈ Φ.clauses := List.getElem_mem hj0
    have hsat_j0 := (CNF.eval_eq_true_iff _ _).mp hX Φ.clauses[j0] hcl_mem
    obtain ⟨l0, hl0_mem, hl0_sat⟩ := (Clause.eval_eq_true_iff _ _).mp hsat_j0
    have h3_ge : (if 1 ≤ t then (1 : ℚ) else 0) ≤
        ((List.range m).map fun j =>
          (((Φ.clauses.getD j []).map fun l =>
            (⟨2 * n + thm3LitIdx l.1 l.2, 14 * n + j, 1, 1, 3⟩ : Debt)).map net).sum).sum := by
      rw [thm3_single_range m j0 _ hj0 fun j hj hne => hzero_list _ fun d hd => by
        rcases List.mem_map.mp hd with ⟨l, hlmem, rfl⟩
        have hcl : Φ.clauses.getD j [] ∈ Φ.clauses := by
          rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
        have hllt : l.1 < n := (hΦ.2.2.1 _ hcl).2.2 l hlmem
        dsimp only [thm3LitIdx_eq]; cases l.2 <;> simp <;> omega]
      rw [List.getD_eq_getElem _ _ hj0]
      have hl0_lt : l0.1 < n := (hΦ.2.2.1 _ hcl_mem).2.2 l0 hl0_mem
      have hpt_l0 : payTime ⟨2 * n + thm3LitIdx l0.1 l0.2, 14 * n + j0, 1, 1, 3⟩ = 1 := by
        simp only [payTime, thm3PayTime, show (1 : ℕ) ≠ 3 by decide, show (3 : ℕ) ≠ 1 by decide,
          show ¬ (2 * n + thm3LitIdx l0.1 l0.2 < 2 * n) by omega,
          show 2 * n + thm3LitIdx l0.1 l0.2 < 4 * n by
            dsimp only [thm3LitIdx_eq]; cases l0.2 <;> simp <;> omega, ↓reduceIte]
        have hsub : 2 * n + thm3LitIdx l0.1 l0.2 - 2 * n = thm3LitIdx l0.1 l0.2 := by omega
        rw [hsub]; rcases l0 with ⟨vi, pol⟩; cases pol
        · simp [thm3LitIdx_eq, show (2 * vi + 1) / 2 = vi by omega, hl0_sat]
        · simp [thm3LitIdx_eq, show (2 * vi) / 2 = vi by omega,
            show (2 * vi) % 2 = 0 by omega, hl0_sat]
      have hlist_ge : ∀ L : List (Literal ℕ), (∀ l ∈ L, l.1 < n) → l0 ∈ L →
          (if 1 ≤ t then (1 : ℚ) else 0) ≤
            ((L.map fun l =>
              (⟨2 * n + thm3LitIdx l.1 l.2, 14 * n + j0, 1, 1, 3⟩ : Debt)).map net).sum := by
        intro L; induction L with
        | nil => intro _ hmem; simp at hmem
        | cons l ls ih =>
          intro hall hmem
          have hl_lt := hall l List.mem_cons_self
          have hnet_nn : ∀ a : Literal ℕ, a.1 < n →
              0 ≤ net ⟨2 * n + thm3LitIdx a.1 a.2, 14 * n + j0, 1, 1, 3⟩ := by
            intro a ha
            have hne : 2 * n + thm3LitIdx a.1 a.2 ≠ v := by
              dsimp only [thm3LitIdx_eq]; cases a.2 <;> simp <;> omega
            simp only [net, hne, false_and, ↓reduceIte, sub_zero]; split_ifs <;> norm_num
          have hsum_nn : ∀ L' : List (Literal ℕ), (∀ a ∈ L', a.1 < n) →
              0 ≤ ((L'.map fun a =>
                (⟨2 * n + thm3LitIdx a.1 a.2, 14 * n + j0, 1, 1, 3⟩ : Debt)).map net).sum := by
            intro L'; induction L' with
            | nil => intro _; simp
            | cons a as iha =>
              intro ha; simp only [List.map_cons, List.sum_cons]
              linarith [hnet_nn a (ha a List.mem_cons_self),
                iha fun x hx => ha x (List.mem_cons_of_mem _ hx)]
          rw [List.map_cons, List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hmem with rfl | htail
          · have hne : 2 * n + thm3LitIdx l0.1 l0.2 ≠ v := by
              dsimp only [thm3LitIdx_eq]; cases l0.2 <;> simp <;> omega
            have hcr : 14 * n + j0 = v := by omega
            have hnet0 : net ⟨2 * n + thm3LitIdx l0.1 l0.2, 14 * n + j0, 1, 1, 3⟩ =
                if 1 ≤ t then (1 : ℚ) else 0 := by
              dsimp only [net]; rw [hpt_l0]
              simp only [hcr, hne, true_and, false_and, ↓reduceIte, sub_zero, Nat.cast_one]
            rw [hnet0]
            linarith [hsum_nn ls fun x hx => hall x (List.mem_cons_of_mem _ hx)]
          · linarith [hnet_nn l hl_lt, ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) htail]
      exact hlist_ge Φ.clauses[j0] (fun l hl => (hΦ.2.2.1 _ hcl_mem).2.2 l hl) hl0_mem
    have h4_eq : (((List.range m).map fun j =>
        (⟨14 * n + j, 14 * n + m + j, 1, 1, 1⟩ : Debt)).map net).sum =
        -(if 1 ≤ t then (1 : ℚ) else 0) := by
      rw [List.map_map, thm3_single_range m j0 _ hj0 fun j hj hne => by
        simp [Function.comp, net, show 14 * n + m + j ≠ v by omega,
          show 14 * n + j ≠ v by omega]]
      simp [Function.comp, net, payTime, thm3PayTime, show 14 * n + m + j0 ≠ v by omega,
        show 14 * n + j0 = v by omega]
    rw [h4_eq]; linarith
  · have h3 : ((List.range m).map fun j =>
        (((Φ.clauses.getD j []).map fun l =>
          (⟨2 * n + thm3LitIdx l.1 l.2, 14 * n + j, 1, 1, 3⟩ : Debt)).map net).sum).sum = 0 :=
      thm3_zero_range _ _ fun j hj => hzero_list _ fun d hd => by
        rcases List.mem_map.mp hd with ⟨l, hlmem, rfl⟩
        have hcl : Φ.clauses.getD j [] ∈ Φ.clauses := by
          rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
        have hllt : l.1 < n := (hΦ.2.2.1 _ hcl).2.2 l hlmem
        dsimp only [thm3LitIdx_eq]; cases l.2 <;> simp <;> omega
    have h4_nn : 0 ≤ (((List.range m).map fun j =>
        (⟨14 * n + j, 14 * n + m + j, 1, 1, 1⟩ : Debt)).map net).sum := by
      rw [List.map_map]
      exact thm3_nonneg_range m _ fun j hj => by
        simp only [Function.comp, net, show 14 * n + j ≠ v by omega, false_and, ↓reduceIte,
          sub_zero]; split_ifs <;> norm_num
    rw [h3]; linarith

/-- **Completeness (Claim `prop:sat to psdag`)**: if `Φ.clauses` is satisfiable, then
`thm3RedCore Φ` admits a perfect **AoN** schedule (and hence also a perfect **PP** schedule). -/
theorem thm3RedCore_complete {Φ : CNF3Reg} (hΦ : Φ.IsValid)
    (hsat : Φ.clauses.Satisfiable) : thm3RedCore Φ ∈ PerfectScheduling .AoN := by
  set I := thm3RedCore Φ
  set n := Φ.numVars
  set m := Φ.clauses.length
  have hwf : I.IsWellFormed := thm3RedCore_isWellFormed hΦ
  have hlife : I.lifetime = 3 := thm3RedCore_lifetime hΦ
  obtain ⟨X, hX⟩ := hsat
  -- Every debt `d` is paid in full at a single timestamp `payTime d ∈ {1, 2, 3}`!
  let payTime : Debt → ℕ := thm3PayTime n X
  let σ : Schedule := fun e t =>
    if h : e < I.debts.length then
      if t = payTime I.debts[e] then (I.debts[e].amount : ℚ) else 0
    else 0
  have hpt_bounds : ∀ d ∈ I.debts, d.start ≤ payTime d ∧ payTime d ≤ d.deadline := by
    intro d hd
    rcases thm3RedCore_debt_cases Φ d hd with
      ⟨i, hi, rfl | rfl | rfl⟩ |
      ⟨k, hk, rfl | rfl | rfl | rfl | rfl | rfl⟩ |
      ⟨j, hj, l, hlmem, rfl⟩ | ⟨j, hj, rfl⟩
    · simp [payTime, thm3PayTime]
    · simp only [payTime, thm3PayTime, show ¬ (1 : ℕ) = 3 by decide, show ¬ (3 : ℕ) = 1 by decide,
        show Φ.numVars + i < 2 * n by omega, ↓reduceIte]; split_ifs <;> omega
    · simp only [payTime, thm3PayTime, show ¬ (1 : ℕ) = 3 by decide, show ¬ (3 : ℕ) = 1 by decide,
        show Φ.numVars + i < 2 * n by omega, ↓reduceIte]; split_ifs <;> omega
    · simp [payTime, thm3PayTime]
    · simp only [payTime, thm3PayTime, show ¬ (1 : ℕ) = 3 by decide, show ¬ (3 : ℕ) = 1 by decide,
        show ¬ 4 * Φ.numVars + 5 * k + 1 < 2 * n by omega,
        show ¬ 4 * Φ.numVars + 5 * k + 1 < 4 * n by omega,
        show 2 * Φ.numVars + k < 4 * n by omega, ↓reduceIte]; split_ifs <;> omega
    · simp only [payTime, thm3PayTime, show ¬ (2 : ℕ) = 3 by decide, show ¬ (3 : ℕ) = 1 by decide,
        show ¬ 4 * Φ.numVars + 5 * k + 1 < 2 * n by omega,
        show ¬ 4 * Φ.numVars + 5 * k + 1 < 4 * n by omega,
        show ¬ 4 * Φ.numVars + 5 * k + 2 < 4 * n by omega, ↓reduceIte]; split_ifs <;> omega
    · simp only [payTime, thm3PayTime, show ¬ (1 : ℕ) = 3 by decide, show ¬ (3 : ℕ) = 1 by decide,
        show ¬ 4 * Φ.numVars + 5 * k + 1 < 2 * n by omega,
        show ¬ 4 * Φ.numVars + 5 * k + 1 < 4 * n by omega,
        show ¬ 4 * Φ.numVars + 5 * k + 3 < 4 * n by omega,
        show ¬ (1 : ℕ) = 2 by decide, show ¬ (3 : ℕ) = 2 by decide, ↓reduceIte]
      split_ifs <;> omega
    · simp only [payTime, thm3PayTime, show ¬ (1 : ℕ) = 3 by decide, show ¬ (2 : ℕ) = 1 by decide,
        show ¬ 4 * Φ.numVars + 5 * k + 2 < 2 * n by omega,
        show ¬ 4 * Φ.numVars + 5 * k + 2 < 4 * n by omega,
        show ¬ 4 * Φ.numVars + 5 * k + 3 < 4 * n by omega,
        show ¬ (1 : ℕ) = 2 by decide, ↓reduceIte]; split_ifs <;> omega
    · simp [payTime, thm3PayTime]
    · have hcl : Φ.clauses.getD j [] ∈ Φ.clauses := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      have hllt : l.1 < n := (hΦ.2.2.1 _ hcl).2.2 l hlmem
      have hlt4 : 2 * Φ.numVars + thm3LitIdx l.1 l.2 < 4 * n := by
        dsimp only [thm3LitIdx_eq]; cases l.2 <;> simp <;> omega
      simp only [payTime, thm3PayTime, show ¬ (1 : ℕ) = 3 by decide, show ¬ (3 : ℕ) = 1 by decide,
        show ¬ 2 * Φ.numVars + thm3LitIdx l.1 l.2 < 2 * n by omega, hlt4, ↓reduceIte]
      split_ifs <;> omega
    · simp [payTime, thm3PayTime]
  have hpaid_by : ∀ (e : Fin I.debts.length) (t : ℕ), t ≤ 3 →
      IDMInstance.paidBy σ e.1 t =
        if payTime I.debts[e] ≤ t then (I.debts[e].amount : ℚ) else 0 := by
    intro e t ht
    obtain ⟨hs, hd⟩ := hpt_bounds I.debts[e] (List.getElem_mem e.2)
    have h1 : 1 ≤ payTime I.debts[e] := ((hwf.2 _ (List.getElem_mem e.2)).2.2.2.1).trans hs
    have h3 : payTime I.debts[e] ≤ 3 :=
      hd.trans (hlife ▸ I.le_lifetime_of_mem (List.getElem_mem e.2))
    dsimp only [IDMInstance.paidBy_eq]
    by_cases hle : payTime I.debts[e] ≤ t
    · simp only [hle, ↓reduceIte]
      rw [Finset.sum_eq_single (payTime I.debts[e])]
      · simp [σ, e.2]
      · intro τ _ hne; rw [Fin.getElem_fin] at hne; simp [σ, e.2, hne]
      · intro hnm; exact absurd (Finset.mem_Icc.mpr ⟨h1, hle⟩) hnm
    · simp only [hle, ↓reduceIte]
      apply Finset.sum_eq_zero; intro τ hτ
      have hne : τ ≠ payTime I.debts[e.1] := by
        rw [← Fin.getElem_fin]; have := (Finset.mem_Icc.mp hτ).2; omega
      simp [σ, e.2, hne]
  have hnoov : ∀ (e : Fin I.debts.length) (t : ℕ), ¬ I.IsOverdue σ e t := by
    intro e t ⟨hdl, htT, hlt⟩
    rw [hlife] at htT
    obtain ⟨_, hpd⟩ := hpt_bounds I.debts[e] (List.getElem_mem e.2)
    rw [hpaid_by e t htT] at hlt; simp only [hpd.trans hdl, ↓reduceIte] at hlt
    exact lt_irrefl _ hlt
  -- Express `cash σ v t` as a list sum over `I.debts`!
  have hcash_eq : ∀ v t, t ≤ 3 →
      I.cash σ v t = (I.initAsset v : ℚ) +
        (I.debts.map fun d =>
          (if d.creditor = v ∧ payTime d ≤ t then (d.amount : ℚ) else 0) -
          (if d.debtor = v ∧ payTime d ≤ t then (d.amount : ℚ) else 0)).sum := by
    intro v t ht
    dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq, IDMInstance.incoming_eq,
      IDMInstance.outgoing_eq]
    rw [add_zero, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := Finset.Icc 1 t)
      (f := fun τ (e : Fin I.debts.length) => if I.debts[e].creditor = v then σ e.1 τ else 0)]
    rw [Finset.sum_comm (s := Finset.Icc 1 t)
      (f := fun τ (e : Fin I.debts.length) => if I.debts[e].debtor = v then σ e.1 τ else 0)]
    have h1 : (∑ e : Fin I.debts.length, ∑ τ ∈ Finset.Icc 1 t,
          if I.debts[e].creditor = v then σ e.1 τ else 0) -
        (∑ e : Fin I.debts.length, ∑ τ ∈ Finset.Icc 1 t,
          if I.debts[e].debtor = v then σ e.1 τ else 0) =
        ∑ e : Fin I.debts.length,
          ((if I.debts[e].creditor = v ∧ payTime I.debts[e] ≤ t then
              (I.debts[e].amount : ℚ) else 0) -
           (if I.debts[e].debtor = v ∧ payTime I.debts[e] ≤ t then
              (I.debts[e].amount : ℚ) else 0)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro e _
      have hcr : (∑ τ ∈ Finset.Icc 1 t, if I.debts[e].creditor = v then σ e.1 τ else 0) =
          if I.debts[e].creditor = v ∧ payTime I.debts[e] ≤ t then
            (I.debts[e].amount : ℚ) else 0 := by
        by_cases hc : I.debts[e].creditor = v
        · simp only [hc, true_and, ↓reduceIte]
          exact hpaid_by e t ht
        · simp only [hc, false_and, ↓reduceIte, Finset.sum_const_zero]
      have hdb : (∑ τ ∈ Finset.Icc 1 t, if I.debts[e].debtor = v then σ e.1 τ else 0) =
          if I.debts[e].debtor = v ∧ payTime I.debts[e] ≤ t then
            (I.debts[e].amount : ℚ) else 0 := by
        by_cases hd : I.debts[e].debtor = v
        · simp only [hd, true_and, ↓reduceIte]
          exact hpaid_by e t ht
        · simp only [hd, false_and, ↓reduceIte, Finset.sum_const_zero]
      rw [hcr, hdb]
    rw [h1]
    congr 1
    rw [Fin.sum_univ_def]
    have hmap := List.map_getElem_finRange (l := I.debts)
    conv_rhs => rw [← hmap, List.map_map]
    rfl
  -- Helper for list sums over flatMap in `ℚ`.
  have hsum_flatMap : ∀ {α : Type} (l : List α) (f : α → List Debt) (g : Debt → ℚ),
      ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
    intro α l f g; induction l with
    | nil => simp
    | cons a as ih => simp [List.flatMap_cons, List.map_append, ih]
  refine ⟨hwf, σ, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hnoov⟩⟩
  · -- MeetsVariant .AoN
    intro e t _ _
    simp only [σ, e.2, ↓reduceDIte]
    split_ifs <;> simp
  · -- Nonnegative cash at every `v < 14*n + 2*m` and `t ≤ 3`!
    intro v hv t ht
    rw [hlife] at ht
    change 0 ≤ I.cash σ v t
    rw [hcash_eq v t ht]
    -- Split by node type!
    let net : Debt → ℚ := fun d =>
      (if d.creditor = v ∧ payTime d ≤ t then (d.amount : ℚ) else 0) -
      (if d.debtor = v ∧ payTime d ≤ t then (d.amount : ℚ) else 0)
    change 0 ≤ (I.initAsset v : ℚ) + (I.debts.map net).sum
    have hdebts_eq : (I.debts.map net).sum =
        ((List.range n).map fun i =>
            (([⟨i, n + i, 1, 3, 3⟩, ⟨n + i, 4 * n + 5 * (2 * i) + 2, 1, 1, 3⟩,
              ⟨n + i, 4 * n + 5 * (2 * i + 1) + 2, 1, 1, 3⟩] : List Debt).map net).sum).sum +
        (((List.range (2 * n)).map fun k =>
            (([⟨4 * n + 5 * k, 4 * n + 5 * k + 1, 2, 3, 3⟩,
              ⟨4 * n + 5 * k + 1, 2 * n + k, 2, 1, 3⟩,
              ⟨4 * n + 5 * k + 1, 4 * n + 5 * k + 2, 1, 2, 3⟩,
              ⟨4 * n + 5 * k + 1, 4 * n + 5 * k + 3, 1, 1, 3⟩,
              ⟨4 * n + 5 * k + 2, 4 * n + 5 * k + 3, 1, 1, 2⟩,
              ⟨4 * n + 5 * k + 3, 4 * n + 5 * k + 4, 1, 1, 1⟩] : List Debt).map net).sum).sum +
         (((List.range m).map fun j =>
            (((Φ.clauses.getD j []).map fun l =>
              (⟨2 * n + thm3LitIdx l.1 l.2, 14 * n + j, 1, 1, 3⟩ : Debt)).map net).sum).sum +
          (((List.range m).map fun j =>
            (⟨14 * n + j, 14 * n + m + j, 1, 1, 1⟩ : Debt)).map net).sum)) := by
      simp only [I, thm3RedCore_eq, List.map_append, List.sum_append, hsum_flatMap, n, m]
      ring
    rw [hdebts_eq]
    have hzero_list : ∀ (L : List Debt), (∀ d ∈ L, d.creditor ≠ v ∧ d.debtor ≠ v) →
        (L.map net).sum = 0 := by
      intro L hL; apply List.sum_eq_zero; intro x hx
      rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
      obtain ⟨hc, hdb⟩ := hL d hd
      simp [net, hc, hdb]
    have hzero_range : ∀ (N : ℕ) (f : ℕ → ℚ), (∀ i < N, f i = 0) →
        ((List.range N).map f).sum = 0 := by
      intro N f hf; apply List.sum_eq_zero; intro x hx
      rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      exact hf i (List.mem_range.mp hi)
    have hsingle_range : ∀ (N i0 : ℕ) (f : ℕ → ℚ), i0 < N →
        (∀ i < N, i ≠ i0 → f i = 0) → ((List.range N).map f).sum = f i0 := by
      intro N i0 f hi0 hoth
      have hsr : ∀ k, ((List.range k).map f).sum = ∑ j ∈ Finset.range k, f j := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, ih, Finset.sum_range_succ]
      rw [hsr, Finset.sum_eq_single i0]
      · intro j hj hne; exact hoth j (Finset.mem_range.mp hj) hne
      · intro hnm; exact absurd (Finset.mem_range.mpr hi0) hnm
    have hnonneg_range : ∀ (N : ℕ) (f : ℕ → ℚ), (∀ i < N, 0 ≤ f i) →
        0 ≤ ((List.range N).map f).sum := by
      intro N f hf
      have hsr : ∀ k, ((List.range k).map f).sum = ∑ j ∈ Finset.range k, f j := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, ih, Finset.sum_range_succ]
      rw [hsr]
      exact Finset.sum_nonneg fun j hj => hf j (Finset.mem_range.mp hj)
    -- Case 1: `v < n` (`s_i`).
    by_cases hv1 : v < n
    · have hi : I.initAsset v = 1 := by rw [thm3RedCore_initAsset]; split_ifs <;> omega
      rw [hi]
      have h1 : ((List.range n).map fun i =>
          (([⟨i, n + i, 1, 3, 3⟩, ⟨n + i, 4 * n + 5 * (2 * i) + 2, 1, 1, 3⟩,
            ⟨n + i, 4 * n + 5 * (2 * i + 1) + 2, 1, 1, 3⟩] : List Debt).map net).sum).sum =
          - (if 3 ≤ t then (1 : ℚ) else 0) := by
        rw [hsingle_range n v _ hv1 (fun i hi hne => hzero_list _ fun d hd => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl <;> dsimp only <;> omega)]
        simp [net, payTime, thm3PayTime, show n ≠ 0 by omega,
          show 4 * n + 5 * (2 * v) + 2 ≠ v by omega,
          show 4 * n + 5 * (2 * v + 1) + 2 ≠ v by omega]
      have h2 : ((List.range (2 * n)).map fun k =>
          (([⟨4 * n + 5 * k, 4 * n + 5 * k + 1, 2, 3, 3⟩,
            ⟨4 * n + 5 * k + 1, 2 * n + k, 2, 1, 3⟩,
            ⟨4 * n + 5 * k + 1, 4 * n + 5 * k + 2, 1, 2, 3⟩,
            ⟨4 * n + 5 * k + 1, 4 * n + 5 * k + 3, 1, 1, 3⟩,
            ⟨4 * n + 5 * k + 2, 4 * n + 5 * k + 3, 1, 1, 2⟩,
            ⟨4 * n + 5 * k + 3, 4 * n + 5 * k + 4, 1, 1, 1⟩] : List Debt).map net).sum).sum = 0 :=
        hzero_range _ _ fun k _ => hzero_list _ fun d hd => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
      have h3 : ((List.range m).map fun j =>
          (((Φ.clauses.getD j []).map fun l =>
            (⟨2 * n + thm3LitIdx l.1 l.2, 14 * n + j, 1, 1, 3⟩ : Debt)).map net).sum).sum = 0 :=
        hzero_range _ _ fun j _ => hzero_list _ fun d hd => by
          rcases List.mem_map.mp hd with ⟨l, _, rfl⟩; dsimp only [thm3LitIdx_eq]; omega
      have h4 : (((List.range m).map fun j =>
          (⟨14 * n + j, 14 * n + m + j, 1, 1, 1⟩ : Debt)).map net).sum = 0 :=
        hzero_list _ fun d hd => by
          rcases List.mem_map.mp hd with ⟨j, _, rfl⟩; dsimp only; omega
      rw [h1, h2, h3, h4]; split_ifs <;> norm_num
    -- Case 2: `n ≤ v < 2 * n` (`a_i`).
    · by_cases hv2 : v < 2 * n
      · set i0 := v - n
        have hi : I.initAsset v = 1 := by rw [thm3RedCore_initAsset]; split_ifs <;> omega
        rw [hi]
        have h1 : ((List.range n).map fun i =>
            (([⟨i, n + i, 1, 3, 3⟩, ⟨n + i, 4 * n + 5 * (2 * i) + 2, 1, 1, 3⟩,
              ⟨n + i, 4 * n + 5 * (2 * i + 1) + 2, 1, 1, 3⟩] : List Debt).map net).sum).sum =
            (if 3 ≤ t then (1 : ℚ) else 0) -
            (if (if X i0 = true then 1 else 3) ≤ t then (1 : ℚ) else 0) -
            (if (if X i0 = false then 1 else 3) ≤ t then (1 : ℚ) else 0) := by
          rw [hsingle_range n i0 _ (by omega) (fun i hi hne => hzero_list _ fun d hd => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl <;> dsimp only <;> omega)]
          have hv_eq : n + i0 = v := by omega
          have hdiv0 : (4 * n + 5 * (2 * i0) + 2 - 4 * n) / 5 = 2 * i0 := by omega
          have hdiv1 : (4 * n + 5 * (2 * i0 + 1) + 2 - 4 * n) / 5 = 2 * i0 + 1 := by omega
          have h20 : (2 * i0) / 2 = i0 := by omega
          have h21 : (2 * i0 + 1) / 2 = i0 := by omega
          have hm0 : (2 * i0) % 2 = 0 := by omega
          have hm1 : (2 * i0 + 1) % 2 ≠ 0 := by omega
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, net,
            payTime, thm3PayTime, hv_eq, show i0 ≠ v by omega,
            show 4 * n + 5 * (2 * i0) + 2 ≠ v by omega,
            show 4 * n + 5 * (2 * i0 + 1) + 2 ≠ v by omega,
            show v < 2 * n from hv2, hdiv0, hdiv1, h20, h21, hm0, hm1,
            decide_true, decide_false, ↓reduceIte, true_and, false_and, Nat.cast_one,
            zero_sub, sub_zero]
          have hne31 : (1 : ℕ) ≠ 3 := by decide
          have hne3 : (3 : ℕ) ≠ 1 := by decide
          simp only [hne31, hne3, ↓reduceIte]
          ring
        have h2 : ((List.range (2 * n)).map fun k =>
            (([⟨4 * n + 5 * k, 4 * n + 5 * k + 1, 2, 3, 3⟩,
              ⟨4 * n + 5 * k + 1, 2 * n + k, 2, 1, 3⟩,
              ⟨4 * n + 5 * k + 1, 4 * n + 5 * k + 2, 1, 2, 3⟩,
              ⟨4 * n + 5 * k + 1, 4 * n + 5 * k + 3, 1, 1, 3⟩,
              ⟨4 * n + 5 * k + 2, 4 * n + 5 * k + 3, 1, 1, 2⟩,
              ⟨4 * n + 5 * k + 3, 4 * n + 5 * k + 4, 1, 1, 1⟩] : List Debt).map net).sum).sum = 0 :=
          hzero_range _ _ fun k _ => hzero_list _ fun d hd => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
        have h3 : ((List.range m).map fun j =>
            (((Φ.clauses.getD j []).map fun l =>
              (⟨2 * n + thm3LitIdx l.1 l.2, 14 * n + j, 1, 1, 3⟩ : Debt)).map net).sum).sum = 0 :=
          hzero_range _ _ fun j _ => hzero_list _ fun d hd => by
            rcases List.mem_map.mp hd with ⟨l, _, rfl⟩; dsimp only [thm3LitIdx_eq]; omega
        have h4 : (((List.range m).map fun j =>
            (⟨14 * n + j, 14 * n + m + j, 1, 1, 1⟩ : Debt)).map net).sum = 0 :=
          hzero_list _ fun d hd => by
            rcases List.mem_map.mp hd with ⟨j, _, rfl⟩; dsimp only; omega
        rw [h1, h2, h3, h4]
        cases X i0 <;> interval_cases t <;> norm_num
      -- Case 3: `2 * n ≤ v < 4 * n` (`lit(i, b)`).
      · by_cases hv3 : v < 4 * n
        · set k0 := v - 2 * n
          have hi : I.initAsset v = 0 := by rw [thm3RedCore_initAsset]; split_ifs <;> omega
          rw [hi, Nat.cast_zero, zero_add]
          have h1 : ((List.range n).map fun i =>
              (([⟨i, n + i, 1, 3, 3⟩, ⟨n + i, 4 * n + 5 * (2 * i) + 2, 1, 1, 3⟩,
                ⟨n + i, 4 * n + 5 * (2 * i + 1) + 2, 1, 1, 3⟩] : List Debt).map net).sum).sum = 0 :=
            hzero_range _ _ fun i hi => hzero_list _ fun d hd => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
              rcases hd with rfl | rfl | rfl <;> dsimp only <;> omega
          let tLit := if X (k0 / 2) = decide (k0 % 2 = 0) then 1 else 3
          have h2 : ((List.range (2 * n)).map fun k =>
              (([⟨4 * n + 5 * k, 4 * n + 5 * k + 1, 2, 3, 3⟩,
                ⟨4 * n + 5 * k + 1, 2 * n + k, 2, 1, 3⟩,
                ⟨4 * n + 5 * k + 1, 4 * n + 5 * k + 2, 1, 2, 3⟩,
                ⟨4 * n + 5 * k + 1, 4 * n + 5 * k + 3, 1, 1, 3⟩,
                ⟨4 * n + 5 * k + 2, 4 * n + 5 * k + 3, 1, 1, 2⟩,
                ⟨4 * n + 5 * k + 3, 4 * n + 5 * k + 4, 1, 1, 1⟩] : List Debt).map net).sum).sum =
              if tLit ≤ t then (2 : ℚ) else 0 := by
            rw [hsingle_range (2 * n) k0 _ (by omega) (fun k hk hne => hzero_list _ fun d hd => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
              rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega)]
            have hv_eq : 2 * n + k0 = v := by omega
            have hdiv : (4 * n + 5 * k0 + 1 - 4 * n) / 5 = k0 := by omega
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
              net, payTime, thm3PayTime, hv_eq,
              show 4 * n + 5 * k0 ≠ v by omega, show 4 * n + 5 * k0 + 1 ≠ v by omega,
              show 4 * n + 5 * k0 + 2 ≠ v by omega, show 4 * n + 5 * k0 + 3 ≠ v by omega,
              show 4 * n + 5 * k0 + 4 ≠ v by omega,
              show ¬ (4 * n + 5 * k0 + 1 < 2 * n) by omega,
              show ¬ (4 * n + 5 * k0 + 1 < 4 * n) by omega,
              show v < 4 * n from hv3, hdiv,
              show (1 : ℕ) ≠ 3 by decide, show (3 : ℕ) ≠ 1 by decide,
              ↓reduceIte, true_and, false_and, sub_zero, sub_self, Nat.cast_ofNat, tLit]
            cases hdec : decide (X (k0 / 2) = decide (k0 % 2 = 0))
            · have hne : ¬ (X (k0 / 2) = decide (k0 % 2 = 0)) := of_decide_eq_false hdec
              simp [hne]
            · have heq : X (k0 / 2) = decide (k0 % 2 = 0) := of_decide_eq_true hdec
              simp [heq]
          have h4 : (((List.range m).map fun j =>
              (⟨14 * n + j, 14 * n + m + j, 1, 1, 1⟩ : Debt)).map net).sum = 0 :=
            hzero_list _ fun d hd => by
              rcases List.mem_map.mp hd with ⟨j, _, rfl⟩; dsimp only; omega
          -- Every outgoing edge from `v` in `litDebts` has `payTime = tLit` and there are ≤ 2!
          have h3_ge : -(if tLit ≤ t then (2 : ℚ) else 0) ≤
              ((List.range m).map fun j =>
                (((Φ.clauses.getD j []).map fun l =>
                  (⟨2 * n + thm3LitIdx l.1 l.2, 14 * n +
                    j, 1, 1, 3⟩ : Debt)).map net).sum).sum := by
            have hterm : ∀ d ∈ ((List.range m).flatMap fun j =>
                (Φ.clauses.getD j []).map fun l =>
                  (⟨2 * n + thm3LitIdx l.1 l.2, 14 * n + j, 1, 1, 3⟩ : Debt)),
                net d = -(if d.debtor = v ∧ tLit ≤ t then (1 : ℚ) else 0) := by
              intro d hd
              simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hd
              rcases hd with ⟨j, hj, l, hlmem, rfl⟩
              have hcl : Φ.clauses.getD j [] ∈ Φ.clauses := by
                rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
              have hllt : l.1 < n := (hΦ.2.2.1 _ hcl).2.2 l hlmem
              have hne_cr : 14 * n + j ≠ v := by omega
              by_cases hdb : 2 * n + thm3LitIdx l.1 l.2 = v
              · have hpt : payTime ⟨2 * n + thm3LitIdx l.1 l.2, 14 * n + j, 1, 1, 3⟩ = tLit := by
                  simp only [payTime, thm3PayTime, hdb, show (1 : ℕ) ≠ 3 by decide, show (3 : ℕ) ≠
                    1 by decide,
                    show ¬ v < 2 * n from hv2, show v < 4 * n from hv3, ↓reduceIte, tLit, k0]
                rw [show net ⟨2 * n + thm3LitIdx l.1 l.2, 14 * n + j, 1, 1, 3⟩ =
                    -(if tLit ≤ t then (1 : ℚ) else 0) by
                  dsimp only [net]; rw [hpt]; simp [hne_cr, hdb]]
                simp [hdb]
              · simp [net, hne_cr, hdb]
            rw [← hsum_flatMap]
            have hcnt_le : (((List.range m).flatMap fun j =>
                (Φ.clauses.getD j []).map fun l =>
                  (⟨2 * n + thm3LitIdx l.1 l.2, 14 * n + j, 1, 1, 3⟩ : Debt)).filter
                fun d => decide (d.debtor = v)).length ≤ 2 := by
              let lit : Literal ℕ := (k0 / 2, decide (k0 % 2 = 0))
              have hlit_inj : ∀ l : Literal ℕ, 2 * n + thm3LitIdx l.1 l.2 = v ↔ l = lit := by
                intro l; constructor
                · intro heq
                  dsimp only [thm3LitIdx_eq] at heq
                  rcases l with ⟨var, pol⟩
                  dsimp only [lit, k0] at heq ⊢
                  cases pol <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq
                  · apply Prod.ext (by omega)
                    simp only [Bool.false_eq, decide_eq_false_iff_not]; omega
                  · apply Prod.ext (by omega)
                    simp only [Bool.true_eq, decide_eq_true_eq]; omega
                · rintro rfl; dsimp only [lit, thm3LitIdx_eq, k0]
                  by_cases hev : (v - 2 * n) % 2 = 0 <;> simp [hev] <;> omega
              have hffl : ∀ {α β : Type} (l : List α) (f : α → List β) (p : β → Bool),
                  ((l.flatMap f).filter p).length =
                    (l.map fun x => ((f x).filter p).length).sum := by
                intro α β l f p; induction l with
                | nil => simp
                | cons a as ih => simp [List.filter_append, ih]
              rw [hffl]
              have hmap_eq :
                  ((List.range m).map fun j =>
                    (((Φ.clauses.getD j []).map fun l =>
                      (⟨2 * n + thm3LitIdx l.1 l.2, 14 * n + j, 1, 1, 3⟩ : Debt)).filter
                      fun d => decide (d.debtor = v)).length) =
                  Φ.clauses.map fun c => (c.filter fun l => l == lit).length := by
                apply List.ext_getElem (by simp [m])
                intro j hj1 hj2
                simp only [List.getElem_map, List.getElem_range]
                rw [List.filter_map, List.length_map,
                  List.getD_eq_getElem Φ.clauses [] (by simpa using hj2)]
                congr 1; apply List.filter_congr; intro l _
                simp only [Function.comp, hlit_inj l]
                by_cases h : l = lit <;> simp [h]
              rw [hmap_eq]
              have hfl : (Φ.clauses.map fun c => (c.filter fun l => l == lit).length).sum =
                  (Φ.clauses.flatten.filter fun l => l == lit).length := by
                clear hmap_eq; induction Φ.clauses with
                | nil => simp
                | cons c cs ih => simp [List.filter_append, ih]
              rw [hfl]
              have hcnt := hΦ.2.2.2 (k0 / 2) (by dsimp only [k0]; omega)
              dsimp only [CNF3Reg.posCount_eq, CNF3Reg.negCount_eq] at hcnt
              change (Φ.clauses.flatten.filter fun l =>
                l == (k0 / 2, decide (k0 % 2 = 0))).length ≤ 2
              by_cases hev : k0 % 2 = 0
              · simp only [hev, decide_true]; omega
              · simp only [hev, decide_false]; omega
            have hsum_eq : ∀ L : List Debt,
                (∀ d ∈ L, net d = -(if d.debtor = v ∧ tLit ≤ t then (1 : ℚ) else 0)) →
                (L.map net).sum =
                  -(if tLit ≤ t then ((L.filter fun d => decide (d.debtor =
                    v)).length : ℚ) else 0) := by
              intro L hL; induction L with
              | nil => simp
              | cons d ds ih =>
                rw [List.map_cons, List.sum_cons, hL d List.mem_cons_self,
                  ih fun x hx => hL x (List.mem_cons_of_mem _ hx), List.filter_cons]
                by_cases hdb : d.debtor = v <;> by_cases htl : tLit ≤ t <;>
                  simp [hdb, htl]
            rw [hsum_eq _ hterm]
            split_ifs
            · have : (((((List.range m).flatMap fun j =>
                  (Φ.clauses.getD j []).map fun l =>
                    (⟨2 * n + thm3LitIdx l.1 l.2, 14 * n + j, 1, 1, 3⟩ : Debt)).filter
                  fun d => decide (d.debtor = v)).length : ℕ) : ℚ) ≤ 2 := by exact_mod_cast hcnt_le
              linarith
            · linarith
          rw [h1, h2, h4]
          linarith
        -- Case 4: `4 * n ≤ v < 14 * n` (multiplier nodes `s_mul, m0, m1, m2, m3`).
        · by_cases hv4 : v < 14 * n
          · set k0 := (v - 4 * n) / 5
            set r0 := (v - 4 * n) % 5
            have hv_eq : v = 4 * n + 5 * k0 + r0 := by omega
            have hk0 : k0 < 2 * n := by omega
            have hr0 : r0 < 5 := by omega
            have h3 : ((List.range m).map fun j =>
                (((Φ.clauses.getD j []).map fun l =>
                  (⟨2 * n + thm3LitIdx l.1 l.2, 14 * n + j, 1, 1, 3⟩ : Debt)).map net).sum).sum =
                    0 :=
              hzero_range _ _ fun j hj => hzero_list _ fun d hd => by
                rcases List.mem_map.mp hd with ⟨l, hlmem, rfl⟩
                have hcl : Φ.clauses.getD j [] ∈ Φ.clauses := by
                  rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
                have hllt : l.1 < n := (hΦ.2.2.1 _ hcl).2.2 l hlmem
                dsimp only [thm3LitIdx_eq]; cases l.2 <;> simp <;> omega
            have h4 : (((List.range m).map fun j =>
                (⟨14 * n + j, 14 * n + m + j, 1, 1, 1⟩ : Debt)).map net).sum = 0 :=
              hzero_list _ fun d hd => by
                rcases List.mem_map.mp hd with ⟨j, _, rfl⟩; dsimp only; omega
            -- Compute `mulDebts` contribution from `k0` only.
            have h2_single :
                ((List.range (2 * n)).map fun k =>
                  (([⟨4 * n + 5 * k, 4 * n + 5 * k + 1, 2, 3, 3⟩,
                    ⟨4 * n + 5 * k + 1, 2 * n + k, 2, 1, 3⟩,
                    ⟨4 * n + 5 * k + 1, 4 * n + 5 * k + 2, 1, 2, 3⟩,
                    ⟨4 * n + 5 * k + 1, 4 * n + 5 * k + 3, 1, 1, 3⟩,
                    ⟨4 * n + 5 * k + 2, 4 * n + 5 * k + 3, 1, 1, 2⟩,
                    ⟨4 * n + 5 * k + 3, 4 * n + 5 * k +
                      4, 1, 1, 1⟩] : List Debt).map net).sum).sum =
                (([⟨4 * n + 5 * k0, 4 * n + 5 * k0 + 1, 2, 3, 3⟩,
                  ⟨4 * n + 5 * k0 + 1, 2 * n + k0, 2, 1, 3⟩,
                  ⟨4 * n + 5 * k0 + 1, 4 * n + 5 * k0 + 2, 1, 2, 3⟩,
                  ⟨4 * n + 5 * k0 + 1, 4 * n + 5 * k0 + 3, 1, 1, 3⟩,
                  ⟨4 * n + 5 * k0 + 2, 4 * n + 5 * k0 + 3, 1, 1, 2⟩,
                  ⟨4 * n + 5 * k0 + 3, 4 * n + 5 * k0 + 4, 1, 1, 1⟩] : List Debt).map net).sum :=
              hsingle_range (2 * n) k0 _ hk0 fun k hk hne => hzero_list _ fun d hd => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
                rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
            rw [h2_single, h3, h4]
            have h1_nonneg : 0 ≤ ((List.range n).map fun i =>
                (([⟨i, n + i, 1, 3, 3⟩, ⟨n + i, 4 * n + 5 * (2 * i) + 2, 1, 1, 3⟩,
                  ⟨n + i, 4 * n + 5 * (2 * i + 1) + 2, 1, 1, 3⟩] : List Debt).map net).sum).sum :=
              hnonneg_range n _ fun i hi => by
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, net,
                  show i ≠ v by omega, show n + i ≠ v by omega, false_and, ↓reduceIte, sub_zero]
                split_ifs <;> norm_num
            have h1_m1 : r0 = 2 →
                ((List.range n).map fun i =>
                  (([⟨i, n + i, 1, 3, 3⟩, ⟨n + i, 4 * n + 5 * (2 * i) + 2, 1, 1, 3⟩,
                    ⟨n + i, 4 * n + 5 * (2 * i + 1) + 2, 1, 1, 3⟩] : List Debt).map net).sum).sum =
                if (if X (k0 / 2) = decide (k0 % 2 = 0) then 1 else 3) ≤ t then (1 : ℚ) else 0 := by
              intro hr2
              rw [hsingle_range n (k0 / 2) _ (by omega) fun i hi hne => hzero_list _ fun d hd => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
                rcases hd with rfl | rfl | rfl <;> dsimp only <;> omega]
              have hdiv0 : (4 * n + 5 * (2 * (k0 / 2)) + 2 - 4 * n) / 5 = 2 * (k0 / 2) := by omega
              have hdiv1 : (4 * n + 5 * (2 * (k0 / 2) + 1) + 2 - 4 * n) / 5 = 2 * (k0 / 2) + 1 := by
                omega
              by_cases hev : k0 % 2 = 0
              · have hk_eq : 2 * (k0 / 2) = k0 := by omega
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, net,
                  payTime, thm3PayTime, hv_eq, hr2, hk_eq, show k0 / 2 ≠
                    4 * n + 5 * k0 + 2 by omega,
                  show n + k0 / 2 ≠ 4 * n + 5 * k0 + 2 by omega,
                  show 4 * n + 5 * (k0 + 1) + 2 ≠ 4 * n + 5 * k0 + 2 by omega,
                  show n + k0 / 2 < 2 * n by omega,
                  show (4 * n + 5 * k0 + 2 - 4 * n) / 5 = k0 by omega,
                  show (1 : ℕ) ≠ 3 by decide, show (3 : ℕ) ≠ 1 by decide,
                  ↓reduceIte, true_and, false_and, sub_zero, zero_add, Nat.cast_one]
              · have hk_eq : 2 * (k0 / 2) + 1 = k0 := by omega
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, net,
                  payTime, thm3PayTime, hv_eq, hr2, hk_eq, show k0 / 2 ≠
                    4 * n + 5 * k0 + 2 by omega,
                  show n + k0 / 2 ≠ 4 * n + 5 * k0 + 2 by omega,
                  show 4 * n + 5 * (2 * (k0 / 2)) + 2 ≠ 4 * n + 5 * k0 + 2 by omega,
                  show n + k0 / 2 < 2 * n by omega,
                  show (4 * n + 5 * k0 + 2 - 4 * n) / 5 = k0 by omega,
                  show (1 : ℕ) ≠ 3 by decide, show (3 : ℕ) ≠ 1 by decide,
                  ↓reduceIte, true_and, false_and, sub_zero, zero_add, Nat.cast_one]
            have hdiv1 : (4 * n + 5 * k0 + 1 - 4 * n) / 5 = k0 := by omega
            have hdiv2 : (4 * n + 5 * k0 + 2 - 4 * n) / 5 = k0 := by omega
            have hinit_v : I.initAsset v = if r0 < 2 then 2 else 0 := by
              rw [thm3RedCore_initAsset]
              have : (v - 4 * n) % 5 = r0 := rfl
              split_ifs <;> omega
            rw [hinit_v]
            generalize ((List.range n).map fun i =>
              (([⟨i, n + i, 1, 3, 3⟩, ⟨n + i, 4 * n + 5 * (2 * i) + 2, 1, 1, 3⟩,
                ⟨n + i, 4 * n + 5 * (2 * i + 1) + 2, 1, 1, 3⟩] : List Debt).map net).sum).sum = S1
              at h1_nonneg h1_m1 ⊢
            interval_cases r0
            · -- `r0 = 0` (`s_mul`): init 2, pays 2@3.
              simp only [add_zero] at hv_eq
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                net, payTime, thm3PayTime, hv_eq, show (0 : ℕ) < 2 by decide,
                show 4 * n + 5 * k0 + 1 ≠ 4 * n + 5 * k0 by omega,
                show 2 * n + k0 ≠ 4 * n + 5 * k0 by omega,
                show 4 * n + 5 * k0 + 2 ≠ 4 * n + 5 * k0 by omega,
                show 4 * n + 5 * k0 + 3 ≠ 4 * n + 5 * k0 by omega,
                show 4 * n + 5 * k0 + 4 ≠ 4 * n + 5 * k0 by omega,
                ↓reduceIte, true_and, false_and, zero_sub, Nat.cast_ofNat]
              have : (if 3 ≤ t then (2 : ℚ) else 0) ≤ 2 := by split_ifs <;> norm_num
              linarith
            · -- `r0 = 1` (`m0`): init 2, receives 2@3, pays `2@(1/3)`, `1@(3/2)`, `1@(3/1)`.
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                net, payTime, thm3PayTime, hv_eq, hdiv1, show (1 : ℕ) < 2 by decide,
                show 4 * n + 5 * k0 ≠ 4 * n + 5 * k0 + 1 by omega,
                show 2 * n + k0 ≠ 4 * n + 5 * k0 + 1 by omega,
                show 4 * n + 5 * k0 + 2 ≠ 4 * n + 5 * k0 + 1 by omega,
                show 4 * n + 5 * k0 + 3 ≠ 4 * n + 5 * k0 + 1 by omega,
                show 4 * n + 5 * k0 + 4 ≠ 4 * n + 5 * k0 + 1 by omega,
                show ¬ (4 * n + 5 * k0 + 1 < 2 * n) by omega,
                show ¬ (4 * n + 5 * k0 + 1 < 4 * n) by omega,
                show 2 * n + k0 < 4 * n by omega,
                show ¬ (4 * n + 5 * k0 + 2 < 4 * n) by omega,
                show ¬ (4 * n + 5 * k0 + 3 < 4 * n) by omega,
                show (1 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 3 by decide,
                show (3 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 1 by decide,
                show (3 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 2 by decide,
                ↓reduceIte, true_and, false_and, sub_zero, zero_sub, Nat.cast_ofNat,
                Nat.cast_one]
              cases hact : decide (X (k0 / 2) = decide (k0 % 2 = 0))
              · simp only [Bool.false_eq_true,
                ↓reduceIte]; interval_cases t <;> norm_num <;> linarith
              · simp only [↓reduceIte]; interval_cases t <;> norm_num <;> linarith
            · -- `r0 = 2` (`m1`): init 0, receives `1@(1/3)` from `a`, `1@(3/2)` from `m0`,
              -- pays `1@(1/2)`.
              rw [h1_m1 rfl]
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                zero_add, net, payTime, thm3PayTime, hv_eq, hdiv1, hdiv2,
                  show ¬ ((2 : ℕ) < 2) by decide,
                show 4 * n + 5 * k0 ≠ 4 * n + 5 * k0 + 2 by omega,
                show 4 * n + 5 * k0 + 1 ≠ 4 * n + 5 * k0 + 2 by omega,
                show 2 * n + k0 ≠ 4 * n + 5 * k0 + 2 by omega,
                show 4 * n + 5 * k0 + 3 ≠ 4 * n + 5 * k0 + 2 by omega,
                show 4 * n + 5 * k0 + 4 ≠ 4 * n + 5 * k0 + 2 by omega,
                show ¬ (4 * n + 5 * k0 + 1 < 2 * n) by omega,
                show ¬ (4 * n + 5 * k0 + 1 < 4 * n) by omega,
                show ¬ (4 * n + 5 * k0 + 2 < 2 * n) by omega,
                show ¬ (4 * n + 5 * k0 + 2 < 4 * n) by omega,
                show ¬ (4 * n + 5 * k0 + 3 < 4 * n) by omega,
                show (1 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 3 by decide,
                show (3 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 1 by decide,
                show (1 : ℕ) ≠ 2 by decide,
                ↓reduceIte, true_and, false_and, sub_self, sub_zero, zero_sub, Nat.cast_zero,
                Nat.cast_one]
              cases hact : decide (X (k0 / 2) = decide (k0 % 2 = 0))
              · have hne : ¬ (X (k0 / 2) = decide (k0 % 2 = 0)) := of_decide_eq_false hact
                simp only [hne, ↓reduceIte]; interval_cases t <;> norm_num
              · have heq : X (k0 / 2) = decide (k0 % 2 = 0) := of_decide_eq_true hact
                simp only [heq, ↓reduceIte]; interval_cases t <;> norm_num
            · -- `r0 = 3` (`m2`): init 0, receives `1@(3/1)` from `m0`, `1@(1/2)` from `m1`,
              -- pays `1@1`.
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                zero_add, net, payTime, thm3PayTime, hv_eq, hdiv1, hdiv2,
                  show ¬ ((3 : ℕ) < 2) by decide,
                show 4 * n + 5 * k0 ≠ 4 * n + 5 * k0 + 3 by omega,
                show 4 * n + 5 * k0 + 1 ≠ 4 * n + 5 * k0 + 3 by omega,
                show 2 * n + k0 ≠ 4 * n + 5 * k0 + 3 by omega,
                show 4 * n + 5 * k0 + 2 ≠ 4 * n + 5 * k0 + 3 by omega,
                show 4 * n + 5 * k0 + 4 ≠ 4 * n + 5 * k0 + 3 by omega,
                show ¬ (4 * n + 5 * k0 + 1 < 2 * n) by omega,
                show ¬ (4 * n + 5 * k0 + 1 < 4 * n) by omega,
                show ¬ (4 * n + 5 * k0 + 2 < 2 * n) by omega,
                show ¬ (4 * n + 5 * k0 + 2 < 4 * n) by omega,
                show ¬ (4 * n + 5 * k0 + 3 < 4 * n) by omega,
                show (1 : ℕ) ≠ 3 by decide, show (3 : ℕ) ≠ 1 by decide,
                show (1 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 2 by decide,
                ↓reduceIte, true_and, false_and, sub_self, sub_zero, zero_sub, Nat.cast_zero,
                Nat.cast_one]
              cases hact : decide (X (k0 / 2) = decide (k0 % 2 = 0))
              · simp only [Bool.false_eq_true,
                ↓reduceIte]; interval_cases t <;> norm_num <;> linarith
              · simp only [↓reduceIte]; interval_cases t <;> norm_num <;> linarith
            · -- `r0 = 4` (`m3`): init 0, receives `1@1`, pays nothing.
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                zero_add, net, payTime, thm3PayTime, hv_eq, show ¬ ((4 : ℕ) < 2) by decide,
                show 4 * n + 5 * k0 ≠ 4 * n + 5 * k0 + 4 by omega,
                show 4 * n + 5 * k0 + 1 ≠ 4 * n + 5 * k0 + 4 by omega,
                show 2 * n + k0 ≠ 4 * n + 5 * k0 + 4 by omega,
                show 4 * n + 5 * k0 + 2 ≠ 4 * n + 5 * k0 + 4 by omega,
                show 4 * n + 5 * k0 + 3 ≠ 4 * n + 5 * k0 + 4 by omega,
                show (1 : ℕ) ≠ 3 by decide,
                ↓reduceIte, true_and, false_and, sub_zero, Nat.cast_zero, Nat.cast_one]
              have : (0 : ℚ) ≤ if 1 ≤ t then 1 else 0 := by split_ifs <;> norm_num
              linarith
          -- Case 5: `14 * n ≤ v < 14 * n + m` (`q_j`) or `14 * n + m ≤ v` (`d_j`).
          · exact thm3RedCore_complete_case5 hΦ hX hv hv4
  · -- `totalPaid σ e ≤ amount`
    intro e
    dsimp only [IDMInstance.totalPaid_eq]
    rw [hlife, hpaid_by e 3 le_rfl]
    split_ifs <;> first | exact le_rfl | positivity
  · -- No payment before `start`
    intro e t _ hlt
    obtain ⟨hs, _⟩ := hpt_bounds I.debts[e] (List.getElem_mem e.2)
    have hne : t ≠ payTime I.debts[e.1] := by rw [← Fin.getElem_fin]; omega
    simp [σ, e.2, hne]
  · -- No withholding (vacuous since no overdue debt)
    intro v _ t ⟨_, _, e, _, hov, _⟩
    exact hnoov e t hov

theorem thm3RedCore_mem_iff {Φ : CNF3Reg} (hΦ : Φ.IsValid) {variant : PaymentVariant}
    (hvar : variant = .AoN ∨ variant = .PP) :
    Φ ∈ ThreeSatThreeReg ↔ thm3RedCore Φ ∈ PerfectScheduling variant := by
  constructor
  · rintro ⟨_, hsat⟩
    have haon := thm3RedCore_complete hΦ hsat
    rcases hvar with rfl | rfl
    · exact haon
    · obtain ⟨hwf, σ, hperf⟩ := haon
      exact ⟨hwf, σ, isPerfectSchedule_aon_to_pp hperf⟩
  · intro hmem
    refine ⟨hΦ, thm3RedCore_sound hΦ ?_⟩
    rcases hvar with rfl | rfl
    · obtain ⟨hwf, σ, hperf⟩ := hmem
      exact ⟨hwf, σ, isPerfectSchedule_aon_to_pp hperf⟩
    · exact hmem

/-! ### Polynomial-Time Computability of `thm3Reduction` & Headline Theorem 3 -/

private lemma computableInPolyTime_thm3RedCore :
    ComputableInPolyTime thm3RedCore encCNF3Reg encIDM := by
  change ComputableInPolyTime (fun Φ => thm3RedCore Φ) encCNF3Reg encIDM
  dsimp only [thm3RedCore_eq]
  have hclauses : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.clauses)
      encCNF3Reg (encList (encList (encPair encNat encBool))) :=
    encCNF3Reg_clauses_polyTime (by fun_prop)
  have hnU : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.numVars) encCNF3Reg encUnary :=
    encCNF3Reg_numVars_polyTime (by fun_prop)
  have hnB : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.numVars) encCNF3Reg encNat :=
    unary_to_binary.comp hnU
  have hmU : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.clauses.length) encCNF3Reg encUnary :=
    (ComputableInPolyTime.length_list (encList (encPair encNat encBool))).comp hclauses
  have hmB : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.clauses.length) encCNF3Reg encNat :=
    unary_to_binary.comp hmU
  have hnumNodes : ComputableInPolyTime (fun Φ : CNF3Reg => 14 * Φ.numVars + 2 * Φ.clauses.length)
      encCNF3Reg encNat := by fun_prop
  have hrn : ComputableInPolyTime (fun Φ : CNF3Reg => List.range Φ.numVars)
      encCNF3Reg (encList encUnary) :=
    (show ComputableInPolyTime List.range encUnary (encList encUnary) by fun_prop).comp hnU
  have hr2n : ComputableInPolyTime (fun Φ : CNF3Reg => List.range (2 * Φ.numVars))
      encCNF3Reg (encList encUnary) := by
    have h2n : ComputableInPolyTime (fun Φ : CNF3Reg => 2 * Φ.numVars) encCNF3Reg encUnary := by
      have : ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encUnary := by fun_prop
      exact this.comp hnU
    exact (show ComputableInPolyTime List.range encUnary (encList encUnary) by fun_prop).comp h2n
  have hrm : ComputableInPolyTime (fun Φ : CNF3Reg => List.range Φ.clauses.length)
      encCNF3Reg (encList encUnary) :=
    (show ComputableInPolyTime List.range encUnary (encList encUnary) by fun_prop).comp hmU
  have hmkDebt : ∀ {α : Type} {enc : α ↪ List Bool}
      {f1 f2 f3 f4 f5 : α → ℕ},
      ComputableInPolyTime f1 enc encNat → ComputableInPolyTime f2 enc encNat →
      ComputableInPolyTime f3 enc encNat → ComputableInPolyTime f4 enc encNat →
      ComputableInPolyTime f5 enc encNat →
      ComputableInPolyTime (fun x => Debt.mk (f1 x) (f2 x) (f3 x) (f4 x) (f5 x)) enc encDebt :=
    fun h1 h2 h3 h4 h5 => encDebt_mk_polyTime h1 h2 h3 h4 h5
  have hvarDebts : ComputableInPolyTime
      (fun Φ : CNF3Reg => (List.range Φ.numVars).flatMap fun i =>
        [⟨i, Φ.numVars + i, 1, 3, 3⟩,
         ⟨Φ.numVars + i, 4 * Φ.numVars + 5 * (2 * i) + 2, 1, 1, 3⟩,
         ⟨Φ.numVars + i, 4 * Φ.numVars + 5 * (2 * i + 1) + 2, 1, 1, 3⟩])
      encCNF3Reg (encList encDebt) := by
    refine ComputableInPolyTime.flatMapWithInput hrn ?_
    let encP := encPair encCNF3Reg encUnary
    have hn' : ComputableInPolyTime (fun p : CNF3Reg × ℕ => p.1.numVars) encP encNat :=
      hnB.comp (fst _ _)
    have hi' : ComputableInPolyTime (fun p : CNF3Reg × ℕ => p.2) encP encNat :=
      unary_to_binary.comp (snd _ _)
    have hd1 : ComputableInPolyTime (fun p : CNF3Reg × ℕ => (⟨p.2, p.1.numVars +
      p.2, 1, 3, 3⟩ : Debt))
        encP encDebt := hmkDebt hi' (by fun_prop) (const 1) (const 3) (const 3)
    have hd2 : ComputableInPolyTime
        (fun p : CNF3Reg × ℕ =>
          (⟨p.1.numVars + p.2, 4 * p.1.numVars + 5 * (2 * p.2) + 2, 1, 1, 3⟩ : Debt))
        encP encDebt := hmkDebt (by fun_prop) (by fun_prop) (const 1) (const 1) (const 3)
    have hd3 : ComputableInPolyTime
        (fun p : CNF3Reg × ℕ =>
          (⟨p.1.numVars + p.2, 4 * p.1.numVars + 5 * (2 * p.2 + 1) + 2, 1, 1, 3⟩ : Debt))
        encP encDebt := hmkDebt (by fun_prop) (by fun_prop) (const 1) (const 1) (const 3)
    exact (hd1.prod (hd2.prod hd3)).trans
      (show ComputableInPolyTime (fun q : Debt × Debt × Debt => [q.1, q.2.1, q.2.2])
        (encPair encDebt (encPair encDebt encDebt)) (encList encDebt) by fun_prop)
  have hmulDebts : ComputableInPolyTime
      (fun Φ : CNF3Reg => (List.range (2 * Φ.numVars)).flatMap fun k =>
        let b := 4 * Φ.numVars + 5 * k
        [⟨b, b + 1, 2, 3, 3⟩, ⟨b + 1, 2 * Φ.numVars + k, 2, 1, 3⟩,
         ⟨b + 1, b + 2, 1, 2, 3⟩, ⟨b + 1, b + 3, 1, 1, 3⟩,
         ⟨b + 2, b + 3, 1, 1, 2⟩, ⟨b + 3, b + 4, 1, 1, 1⟩])
      encCNF3Reg (encList encDebt) := by
    refine ComputableInPolyTime.flatMapWithInput hr2n ?_
    let encP := encPair encCNF3Reg encUnary
    have hn' : ComputableInPolyTime (fun p : CNF3Reg × ℕ => p.1.numVars) encP encNat :=
      hnB.comp (fst _ _)
    have hk' : ComputableInPolyTime (fun p : CNF3Reg × ℕ => p.2) encP encNat :=
      unary_to_binary.comp (snd _ _)
    have hb : ComputableInPolyTime (fun p : CNF3Reg × ℕ => 4 * p.1.numVars +
      5 * p.2) encP encNat := by
      fun_prop
    have hd1 : ComputableInPolyTime
        (fun p : CNF3Reg × ℕ => (⟨4 * p.1.numVars + 5 * p.2, 4 * p.1.numVars + 5 * p.2 +
          1, 2, 3, 3⟩ : Debt))
        encP encDebt := hmkDebt hb (by fun_prop) (const 2) (const 3) (const 3)
    have hd2 : ComputableInPolyTime
        (fun p : CNF3Reg × ℕ => (⟨4 * p.1.numVars + 5 * p.2 + 1, 2 * p.1.numVars +
          p.2, 2, 1, 3⟩ : Debt))
        encP encDebt := hmkDebt (by fun_prop) (by fun_prop) (const 2) (const 1) (const 3)
    have hd3 : ComputableInPolyTime
        (fun p : CNF3Reg × ℕ => (⟨4 * p.1.numVars + 5 * p.2 + 1, 4 * p.1.numVars + 5 * p.2 +
          2, 1, 2, 3⟩ : Debt))
        encP encDebt := hmkDebt (by fun_prop) (by fun_prop) (const 1) (const 2) (const 3)
    have hd4 : ComputableInPolyTime
        (fun p : CNF3Reg × ℕ => (⟨4 * p.1.numVars + 5 * p.2 + 1, 4 * p.1.numVars + 5 * p.2 +
          3, 1, 1, 3⟩ : Debt))
        encP encDebt := hmkDebt (by fun_prop) (by fun_prop) (const 1) (const 1) (const 3)
    have hd5 : ComputableInPolyTime
        (fun p : CNF3Reg × ℕ => (⟨4 * p.1.numVars + 5 * p.2 + 2, 4 * p.1.numVars + 5 * p.2 +
          3, 1, 1, 2⟩ : Debt))
        encP encDebt := hmkDebt (by fun_prop) (by fun_prop) (const 1) (const 1) (const 2)
    have hd6 : ComputableInPolyTime
        (fun p : CNF3Reg × ℕ => (⟨4 * p.1.numVars + 5 * p.2 + 3, 4 * p.1.numVars + 5 * p.2 +
          4, 1, 1, 1⟩ : Debt))
        encP encDebt := hmkDebt (by fun_prop) (by fun_prop) (const 1) (const 1) (const 1)
    exact (((hd1.prod hd2).prod (hd3.prod hd4)).prod (hd5.prod hd6)).trans
      (show ComputableInPolyTime
        (fun q : ((Debt × Debt) × (Debt × Debt)) × (Debt × Debt) =>
          [q.1.1.1, q.1.1.2, q.1.2.1, q.1.2.2, q.2.1, q.2.2])
        (encPair (encPair (encPair encDebt encDebt) (encPair encDebt encDebt))
          (encPair encDebt encDebt))
        (encList encDebt) by fun_prop)
  have hlitDebts : ComputableInPolyTime
      (fun Φ : CNF3Reg => (List.range Φ.clauses.length).flatMap fun j =>
        (Φ.clauses.getD j []).map fun l =>
          ⟨2 * Φ.numVars + thm3LitIdx l.1 l.2, 14 * Φ.numVars + j, 1, 1, 3⟩)
      encCNF3Reg (encList encDebt) := by
    refine ComputableInPolyTime.flatMapWithInput hrm ?_
    let encP := encPair encCNF3Reg encUnary
    have hcj : ComputableInPolyTime (fun p : CNF3Reg × ℕ => p.1.clauses.getD p.2 [])
        encP (encList (encPair encNat encBool)) :=
      ((hclauses.comp (fst _ _)).prod (snd _ _)).trans (ComputableInPolyTime.listGetD [])
    refine ComputableInPolyTime.mapWithInput hcj ?_
    let encQ := encPair encP (encPair encNat encBool)
    have hn'' : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × Literal ℕ => q.1.1.numVars)
        encQ encNat := hnB.comp ((fst _ _).comp (fst _ _))
    have hj'' : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × Literal ℕ => q.1.2)
        encQ encNat := unary_to_binary.comp ((snd _ _).comp (fst _ _))
    have hv'' : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × Literal ℕ => q.2.1)
        encQ encNat := (fst encNat encBool).comp (snd _ _)
    have hb'' : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × Literal ℕ => q.2.2)
        encQ encBool := (snd encNat encBool).comp (snd _ _)
    have hoff : ComputableInPolyTime
        (fun q : (CNF3Reg × ℕ) × Literal ℕ => if q.2.2 = true then (0 : ℕ) else 1) encQ encNat :=
      ComputableInPolyTime.ite hb'' (const 0) (const 1)
    have hdeb : ComputableInPolyTime
        (fun q : (CNF3Reg × ℕ) × Literal ℕ => 2 * q.1.1.numVars + thm3LitIdx q.2.1 q.2.2)
        encQ encNat := by
      dsimp only [thm3LitIdx_eq]
      have h1 : ComputableInPolyTime
          (fun q : (CNF3Reg × ℕ) × Literal ℕ =>
            2 * q.1.1.numVars + (2 * q.2.1 + if q.2.2 = true then 0 else 1)) encQ encNat := by
        fun_prop
      simpa using h1
    exact hmkDebt hdeb (by fun_prop) (const 1) (const 1) (const 3)
  have hclDebts : ComputableInPolyTime
      (fun Φ : CNF3Reg => (List.range Φ.clauses.length).map fun j =>
        (⟨14 * Φ.numVars + j, 14 * Φ.numVars + Φ.clauses.length + j, 1, 1, 1⟩ : Debt))
      encCNF3Reg (encList encDebt) := by
    refine ComputableInPolyTime.mapWithInput hrm ?_
    let encP := encPair encCNF3Reg encUnary
    have hn' : ComputableInPolyTime (fun p : CNF3Reg × ℕ => p.1.numVars) encP encNat :=
      hnB.comp (fst _ _)
    have hm' : ComputableInPolyTime (fun p : CNF3Reg × ℕ => p.1.clauses.length) encP encNat :=
      hmB.comp (fst _ _)
    have hj' : ComputableInPolyTime (fun p : CNF3Reg × ℕ => p.2) encP encNat :=
      unary_to_binary.comp (snd _ _)
    exact hmkDebt (by fun_prop) (by fun_prop) (const 1) (const 1) (const 1)
  have hdebts : ComputableInPolyTime
      (fun Φ : CNF3Reg =>
        ((List.range Φ.numVars).flatMap fun i =>
          [⟨i, Φ.numVars + i, 1, 3, 3⟩,
           ⟨Φ.numVars + i, 4 * Φ.numVars + 5 * (2 * i) + 2, 1, 1, 3⟩,
           ⟨Φ.numVars + i, 4 * Φ.numVars + 5 * (2 * i + 1) + 2, 1, 1, 3⟩]) ++
        ((List.range (2 * Φ.numVars)).flatMap fun k =>
          let b := 4 * Φ.numVars + 5 * k
          [⟨b, b + 1, 2, 3, 3⟩, ⟨b + 1, 2 * Φ.numVars + k, 2, 1, 3⟩,
           ⟨b + 1, b + 2, 1, 2, 3⟩, ⟨b + 1, b + 3, 1, 1, 3⟩,
           ⟨b + 2, b + 3, 1, 1, 2⟩, ⟨b + 3, b + 4, 1, 1, 1⟩]) ++
        ((List.range Φ.clauses.length).flatMap fun j =>
          (Φ.clauses.getD j []).map fun l =>
            ⟨2 * Φ.numVars + thm3LitIdx l.1 l.2, 14 * Φ.numVars + j, 1, 1, 3⟩) ++
        ((List.range Φ.clauses.length).map fun j =>
          ⟨14 * Φ.numVars + j, 14 * Φ.numVars + Φ.clauses.length + j, 1, 1, 1⟩))
      encCNF3Reg (encList encDebt) :=
    ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' hvarDebts hmulDebts) hlitDebts)
      hclDebts
  have hrep : ∀ (f : CNF3Reg → ℕ) (c : ℕ),
      ComputableInPolyTime f encCNF3Reg encUnary →
      ComputableInPolyTime (fun Φ => List.replicate (f Φ) c) encCNF3Reg (encList encNat) := by
    intro f c hf
    have hmap : ComputableInPolyTime (fun Φ => (List.range (f Φ)).map fun _ => c)
        encCNF3Reg (encList encNat) :=
      ComputableInPolyTime.mapWithInput
        ((show ComputableInPolyTime List.range encUnary (encList encUnary) by fun_prop).comp hf)
        (const c)
    rwa [show (fun Φ => (List.range (f Φ)).map fun _ => c) =
        (fun Φ => List.replicate (f Φ) c) from funext fun Φ => by simp] at hmap
  have h2nU : ComputableInPolyTime (fun Φ : CNF3Reg => 2 * Φ.numVars) encCNF3Reg encUnary :=
    (show ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encUnary by fun_prop).comp hnU
  have h2mU : ComputableInPolyTime (fun Φ : CNF3Reg => 2 * Φ.clauses.length) encCNF3Reg encUnary :=
    (show ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encUnary by fun_prop).comp hmU
  have hmulA : ComputableInPolyTime
      (fun Φ : CNF3Reg => (List.range (2 * Φ.numVars)).flatMap fun _ => [2, 2, 0, 0, 0])
      encCNF3Reg (encList encNat) :=
    ComputableInPolyTime.flatMapWithInput hr2n (const [2, 2, 0, 0, 0])
  have hassets : ComputableInPolyTime
      (fun Φ : CNF3Reg =>
        List.replicate Φ.numVars 1 ++ List.replicate Φ.numVars 1 ++
        List.replicate (2 * Φ.numVars) 0 ++
        (List.range (2 * Φ.numVars)).flatMap (fun _ => [2, 2, 0, 0, 0]) ++
        List.replicate (2 * Φ.clauses.length) 0)
      encCNF3Reg (encList encNat) :=
    ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend' (hrep _ 1 hnU) (hrep _ 1 hnU))
          (hrep _ 0 h2nU))
        hmulA)
      (hrep _ 0 h2mU)
  exact encIDM_mk_polyTime hnumNodes hdebts hassets

theorem computableInPolyTime_thm3Reduction :
    ComputableInPolyTime thm3Reduction encCNF3Reg encIDM :=
  computableInPolyTime_thm3RedCore.comp computableInPolyTime_normalizeCNF3Reg

/-- **Theorem 3** (`thm:perfschedDAG`, `tcs_idm.tex:1037-1180`):
For `variant ∈ {AoN, PP}`, `PerfectScheduling variant` restricted to DAGs with `T ≤ 3`,
out-degree `≤ 3`, in-degree `≤ 3`, debt amounts `≤ 2`, and initial assets `≤ 3` is NP-complete. -/
theorem theorem_3_perfectScheduling_dag_npComplete {variant : PaymentVariant}
    (hvar : variant = .AoN ∨ variant = .PP) :
    NPComplete encIDM (PerfectScheduling variant ∩ {I | PerfectSchedDAGRestriction I}) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, V, hV, hmem⟩ := perfectScheduling_mem_NP variant
    have hV' : ComputableInPolyTime
        (fun x : IDMInstance × List Bool => perfectSchedDAGRestrictionBool x.1 && V x)
        (encPair encIDM encBits) encBool :=
      ((computableInPolyTime_perfectSchedDAGRestrictionBool.comp (fst encIDM encBits)).prod
        hV).trans (show ComputableInPolyTime (fun r : Bool × Bool => r.1 && r.2)
          (encPair encBool encBool) encBool by fun_prop)
    refine ⟨p, _, hV', fun I => ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Bool.and_eq_true, hmem I]
    constructor
    · rintro ⟨⟨w, hwl, hVw⟩, hrest⟩
      have hI : I.IsWellFormed := ((hmem I).mpr ⟨w, hwl, hVw⟩).1
      exact ⟨w, hwl, (perfectSchedDAGRestrictionBool_eq_true_iff hI).mpr hrest, hVw⟩
    · rintro ⟨w, hwl, hbool, hVw⟩
      have hps : I ∈ PerfectScheduling variant := (hmem I).mpr ⟨w, hwl, hVw⟩
      exact ⟨⟨w, hwl, hVw⟩, (perfectSchedDAGRestrictionBool_eq_true_iff hps.1).mp hbool⟩
  · refine threeSatThreeReg_npHard.trans
      ⟨thm3Reduction, computableInPolyTime_thm3Reduction, fun Φ => ?_⟩
    dsimp only [thm3Reduction_eq]
    have hnv := normalizeCNF3Reg_isValid Φ
    have hrest := thm3RedCore_restriction hnv
    have hiff := thm3RedCore_mem_iff hnv hvar
    rw [← normalizeCNF3Reg_mem_iff Φ]
    exact ⟨fun h => ⟨hiff.mp h, hrest⟩, fun h => hiff.mpr h.1⟩

/-- **Section 3.2 Corollary (Theorem 3 → Bankruptcy Minimization)**:
`BankruptcyMinimization` for AoN and PP is NP-complete under the Theorem 3 DAG restriction. -/
theorem theorem_3_bankruptcyMinimization_dag_npComplete {variant : PaymentVariant}
    (hvar : variant = .AoN ∨ variant = .PP) :
    NPComplete encIDMBound
      (BankruptcyMinimization variant ∩ {p | PerfectSchedDAGRestriction p.1}) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, V, hV, hmem⟩ := bankruptcyMinimization_mem_NP variant
    have hc : ComputableInPolyTime
        (fun x : IDMInstance × ℕ => perfectSchedDAGRestrictionBool x.1) encIDMBound encBool :=
      computableInPolyTime_perfectSchedDAGRestrictionBool.comp (fst encIDM encNat)
    have hV' : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × List Bool => perfectSchedDAGRestrictionBool x.1.1 && V x)
        (encPair encIDMBound encBits) encBool :=
      ((hc.comp (fst encIDMBound encBits)).prod hV).trans
        (show ComputableInPolyTime (fun r : Bool × Bool => r.1 && r.2)
          (encPair encBool encBool) encBool by fun_prop)
    refine ⟨p, _, hV', fun ⟨I, k⟩ => ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Bool.and_eq_true, hmem (I, k)]
    constructor
    · rintro ⟨⟨w, hwl, hVw⟩, hrest⟩
      have hI : I.IsWellFormed := ((hmem (I, k)).mpr ⟨w, hwl, hVw⟩).1
      exact ⟨w, hwl, (perfectSchedDAGRestrictionBool_eq_true_iff hI).mpr hrest, hVw⟩
    · rintro ⟨w, hwl, hbool, hVw⟩
      have hbm : (I, k) ∈ BankruptcyMinimization variant := (hmem (I, k)).mpr ⟨w, hwl, hVw⟩
      exact ⟨⟨w, hwl, hVw⟩, (perfectSchedDAGRestrictionBool_eq_true_iff hbm.1).mp hbool⟩
  · refine (theorem_3_perfectScheduling_dag_npComplete hvar).2.trans
      ⟨fun I => (I, 0),
        (by fun_prop : ComputableInPolyTime (fun I : IDMInstance => I) encIDM encIDM).prod
          (const 0),
        fun I => by
          simp [Set.mem_inter_iff, perfectScheduling_iff_bankruptcyMinimization_zero variant I]⟩

/-- **Section 3.2 Corollary (Theorem 3 → Bailout Minimization)**:
`BailoutMinimization` for AoN and PP is NP-complete under the Theorem 3 DAG restriction. -/
theorem theorem_3_bailoutMinimization_dag_npComplete {variant : PaymentVariant}
    (hvar : variant = .AoN ∨ variant = .PP) :
    NPComplete encIDMBound
      (BailoutMinimization variant ∩ {p | PerfectSchedDAGRestriction p.1}) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, V, hV, hmem⟩ := bailoutMinimization_mem_NP variant
    have hc : ComputableInPolyTime
        (fun x : IDMInstance × ℕ => perfectSchedDAGRestrictionBool x.1) encIDMBound encBool :=
      computableInPolyTime_perfectSchedDAGRestrictionBool.comp (fst encIDM encNat)
    have hV' : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × List Bool => perfectSchedDAGRestrictionBool x.1.1 && V x)
        (encPair encIDMBound encBits) encBool :=
      ((hc.comp (fst encIDMBound encBits)).prod hV).trans
        (show ComputableInPolyTime (fun r : Bool × Bool => r.1 && r.2)
          (encPair encBool encBool) encBool by fun_prop)
    refine ⟨p, _, hV', fun ⟨I, b⟩ => ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Bool.and_eq_true, hmem (I, b)]
    constructor
    · rintro ⟨⟨w, hwl, hVw⟩, hrest⟩
      have hI : I.IsWellFormed := ((hmem (I, b)).mpr ⟨w, hwl, hVw⟩).1
      exact ⟨w, hwl, (perfectSchedDAGRestrictionBool_eq_true_iff hI).mpr hrest, hVw⟩
    · rintro ⟨w, hwl, hbool, hVw⟩
      have hbm : (I, b) ∈ BailoutMinimization variant := (hmem (I, b)).mpr ⟨w, hwl, hVw⟩
      exact ⟨⟨w, hwl, hVw⟩, (perfectSchedDAGRestrictionBool_eq_true_iff hbm.1).mp hbool⟩
  · refine (theorem_3_perfectScheduling_dag_npComplete hvar).2.trans
      ⟨fun I => (I, 0),
        (by fun_prop : ComputableInPolyTime (fun I : IDMInstance => I) encIDM encIDM).prod
          (const 0),
        fun I => by
          simp [Set.mem_inter_iff, perfectScheduling_iff_bailoutMinimization_zero variant I]⟩

/-- Joint non-vacuity witness for Theorem 3: `thm3RedCore CNF3Reg.satWitness` satisfies
`PerfectSchedDAGRestriction` and belongs to `PerfectScheduling variant` for both AoN and PP. -/
theorem thm3_nonvacuous {variant : PaymentVariant} (hvar : variant = .AoN ∨ variant = .PP) :
    thm3RedCore CNF3Reg.satWitness ∈
      PerfectScheduling variant ∩ {I | PerfectSchedDAGRestriction I} :=
  ⟨(thm3RedCore_mem_iff CNF3Reg.satWitness_isValid hvar).mp
      ⟨CNF3Reg.satWitness_isValid, CNF3Reg.satWitness_satisfiable⟩,
    thm3RedCore_restriction CNF3Reg.satWitness_isValid⟩

end Papers.arxiv_2403_02198
