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


public import Papers.arxiv_2403_02198.BankruptcyMinDAGDefs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Theorem 1: Bankruptcy Minimization on Bounded-Degree Bounded-Path DAGs

Formalizes **Theorem 1** (`thm:bankmin`, `tcs_idm.tex:641-739`): for each of the AoN, PP, and FP
variants, `BankruptcyMinimization` is NP-complete even when restricted to instances `(I, k)`
satisfying `BankruptcyMinDAGRestriction`.
-/

public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime


private lemma thm1LitNode_inj {n i₁ i₂ : ℕ} {b₁ b₂ : Bool}
    (h : thm1LitNode n i₁ b₁ = thm1LitNode n i₂ b₂) : i₁ = i₂ ∧ b₁ = b₂ := by
  simp only [thm1LitNode_eq] at h
  cases b₁ <;> cases b₂ <;> simp at h ⊢ <;> omega

private lemma thm1RedCore_src_idx (Φ : CNF3Reg) (v : ℕ) (b : Bool)
    (f : Fin (thm1RedCore Φ).1.debts.length)
    (hfdeb : (thm1RedCore Φ).1.debts[f].debtor = v)
    (hfcr : (thm1RedCore Φ).1.debts[f].creditor = thm1LitNode Φ.numVars v b)
    (hv : v < Φ.numVars) :
    f.1 = 2 * v + if b then 0 else 1 := by
  set n := Φ.numVars
  set m := Φ.clauses.length
  set srcDebts : List Debt := (List.range n).flatMap fun i =>
    ([⟨i, thm1LitNode n i true, 3, 1, 1⟩, ⟨i, thm1LitNode n i false, 3, 1, 1⟩] : List Debt)
  set litDebts : List Debt := (List.range m).flatMap fun j =>
    (Φ.clauses.getD j []).map fun l =>
      let cnt := (Φ.clauses.flatten.filter fun x => x == l).length
      let prev := ((Φ.clauses.take j).flatten.filter fun x => x == l).length
      let amt := if cnt = 1 then 3 else if prev = 0 then 2 else 1
      (⟨thm1LitNode n l.1 l.2, 3 * n + j, amt, 1, 1⟩ : Debt)
  set clDebts : List Debt := (List.range m).flatMap fun j =>
    ([⟨3 * n + j, 3 * n + m + j, 1, 1, 1⟩,
      ⟨3 * n + m + j, 3 * n + 2 * m + j, 1, 1, 1⟩] : List Debt)
  have hsplit : (thm1RedCore Φ).1.debts = srcDebts ++ (litDebts ++ clDebts) := by
    simp [thm1RedCore_eq, srcDebts, litDebts, clDebts, n, m, List.append_assoc]
  have hlen_k : ∀ k, ((List.range k).flatMap fun i =>
      ([⟨i, thm1LitNode n i true, 3, 1, 1⟩,
        ⟨i, thm1LitNode n i false, 3, 1, 1⟩] : List Debt)).length = 2 * k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.flatMap_append]; simp [ih]; omega
  have hsrc_len : srcDebts.length = 2 * n := hlen_k n
  have hf_src : f.1 < 2 * n := by
    by_contra hge
    have hge' : srcDebts.length ≤ f.1 := by omega
    have hfmem : (thm1RedCore Φ).1.debts[f] ∈ litDebts ++ clDebts := by
      have hf_eq : (thm1RedCore Φ).1.debts[f] =
          (srcDebts ++ (litDebts ++ clDebts))[f.1]'(by rw [← hsplit]; exact f.2) := by
        simp only [Fin.getElem_fin, hsplit]
      rw [hf_eq, List.getElem_append_right hge']
      exact List.getElem_mem _
    simp only [List.mem_append, litDebts, clDebts, List.mem_flatMap, List.mem_map,
      List.mem_range] at hfmem
    rcases hfmem with ⟨_, _, _, _, h⟩ | ⟨_, _, hdj⟩
    · rw [← h] at hfdeb; simp [thm1LitNode_eq] at hfdeb; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hdj
      rcases hdj with h | h <;> rw [h] at hfdeb <;> dsimp only at hfdeb <;> omega
  have hget_src : ∀ k (idx : ℕ) (hidx : idx < 2 * k),
      (((List.range k).flatMap fun i =>
        ([⟨i, thm1LitNode n i true, 3, 1, 1⟩,
          ⟨i, thm1LitNode n i false, 3, 1, 1⟩] : List Debt))[idx]'(by rw [hlen_k k]; omega)) =
      (⟨idx / 2, thm1LitNode n (idx / 2) (decide (idx % 2 = 0)), 3, 1, 1⟩ : Debt) := by
    intro k; induction k with
    | zero => intro idx h; omega
    | succ k ih =>
      intro idx hidx
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      by_cases hlt : idx < 2 * k
      · rw [List.getElem_append_left (by rw [hlen_k k]; omega)]
        exact ih idx hlt
      · rw [List.getElem_append_right (by rw [hlen_k k]; omega)]
        have hsub : idx = 2 * k ∨ idx = 2 * k + 1 := by omega
        rcases hsub with rfl | rfl <;> simp [hlen_k k, show (2 * k + 1) / 2 = k by omega]
  have hfeq : (thm1RedCore Φ).1.debts[f] =
      (⟨f.1 / 2, thm1LitNode n (f.1 / 2) (decide (f.1 % 2 = 0)), 3, 1, 1⟩ : Debt) := by
    have hf_eq : (thm1RedCore Φ).1.debts[f] =
        (srcDebts ++ (litDebts ++ clDebts))[f.1]'(by rw [← hsplit]; exact f.2) := by
      simp only [Fin.getElem_fin, hsplit]
    rw [hf_eq, List.getElem_append_left (by omega)]
    exact hget_src n f.1 hf_src
  rw [hfeq] at hfdeb hfcr
  dsimp only at hfdeb hfcr
  obtain ⟨_, hb⟩ := thm1LitNode_inj hfcr
  cases b <;> simp at hb ⊢ <;> omega

private lemma thm1RedCore_clause_sink_out_le_one {Φ : CNF3Reg} (hΦ : Φ.IsValid) (v : ℕ)
    (hv : 3 * Φ.numVars ≤ v) :
    (∑ e : Fin (thm1RedCore Φ).1.debts.length,
      if (thm1RedCore Φ).1.debts[e].debtor = v then
        (thm1RedCore Φ).1.debts[e].amount else 0) ≤ 1 := by
  set I := (thm1RedCore Φ).1
  set n := Φ.numVars
  set m := Φ.clauses.length
  rw [Fin.sum_univ_def]
  have hfeq : (List.map (fun x : Fin I.debts.length => if I.debts[x].debtor = v then
      I.debts[x].amount else 0) (List.finRange I.debts.length)).sum =
      (I.debts.map fun d => if d.debtor = v then d.amount else 0).sum := by
    conv_rhs => rw [← List.map_getElem_finRange (l := I.debts), List.map_map]
    rfl
  rw [hfeq]
  simp only [I, thm1RedCore_eq, List.map_append, List.sum_append]
  have h01 : (((List.range n).flatMap fun i =>
      ([⟨i, thm1LitNode n i true, 3, 1, 1⟩,
        ⟨i, thm1LitNode n i false, 3, 1, 1⟩] : List Debt)).map
      fun d => if d.debtor = v then d.amount else 0).sum = 0 := by
    apply List.sum_eq_zero; intro x hx
    simp only [List.mem_map, List.mem_flatMap, List.mem_range] at hx
    rcases hx with ⟨d, ⟨i, hi, hdi⟩, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdi
    rcases hdi with rfl | rfl <;> simp [show i ≠ v by omega]
  have h02 : (((List.range m).flatMap fun j' =>
      (Φ.clauses.getD j' []).map fun l =>
        let cnt := (Φ.clauses.flatten.filter fun x => x == l).length
        let prev := ((Φ.clauses.take j').flatten.filter fun x => x == l).length
        let amt := if cnt = 1 then 3 else if prev = 0 then 2 else 1
        (⟨thm1LitNode n l.1 l.2, 3 * n + j', amt, 1, 1⟩ : Debt)).map
      fun d => if d.debtor = v then d.amount else 0).sum = 0 := by
    apply List.sum_eq_zero; intro x hx
    simp only [List.mem_map, List.mem_flatMap, List.mem_range] at hx
    rcases hx with ⟨d, ⟨j', hj', l', hl', rfl⟩, rfl⟩
    rw [List.getD_eq_getElem _ _ hj'] at hl'
    have hlv' := (hΦ.2.2.1 _ (List.getElem_mem hj')).2.2 l' hl'
    have hne : thm1LitNode n l'.1 l'.2 ≠ v := by
      simp only [thm1LitNode_eq]; cases l'.2 <;> simp <;> omega
    simp [hne]
  have h03 : ∀ k ≤ m,
      (((List.range k).flatMap fun j' =>
        ([⟨3 * n + j', 3 * n + m + j', 1, 1, 1⟩,
          ⟨3 * n + m + j', 3 * n + 2 * m + j', 1, 1, 1⟩] : List Debt)).map
        fun d => if d.debtor = v then d.amount else 0).sum ≤ 1 := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append]
      simp only [List.flatMap_singleton, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      by_cases h1 : 3 * n + k = v
      · have hne2 : 3 * n + m + k ≠ v := by omega
        have hprev : (((List.range k).flatMap fun j' =>
            ([⟨3 * n + j', 3 * n + m + j', 1, 1, 1⟩,
              ⟨3 * n + m + j', 3 * n + 2 * m + j', 1, 1, 1⟩] : List Debt)).map
            fun d => if d.debtor = v then d.amount else 0).sum = 0 := by
          apply List.sum_eq_zero; intro x hx
          simp only [List.mem_map, List.mem_flatMap, List.mem_range] at hx
          rcases hx with ⟨d, ⟨j', hj', hdj⟩, rfl⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hdj
          rcases hdj with rfl | rfl <;> simp [show 3 * n + j' ≠ v by omega,
            show 3 * n + m + j' ≠ v by omega]
        rw [hprev]; simp [h1, hne2]
      · by_cases h2 : 3 * n + m + k = v
        · have hprev : (((List.range k).flatMap fun j' =>
              ([⟨3 * n + j', 3 * n + m + j', 1, 1, 1⟩,
                ⟨3 * n + m + j', 3 * n + 2 * m + j', 1, 1, 1⟩] : List Debt)).map
              fun d => if d.debtor = v then d.amount else 0).sum = 0 := by
            apply List.sum_eq_zero; intro x hx
            simp only [List.mem_map, List.mem_flatMap, List.mem_range] at hx
            rcases hx with ⟨d, ⟨j', hj', hdj⟩, rfl⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hdj
            rcases hdj with rfl | rfl <;> simp [show 3 * n + j' ≠ v by omega,
              show 3 * n + m + j' ≠ v by omega]
          rw [hprev]; simp [h1, h2]
        · simp only [h1, h2, ↓reduceIte, add_zero]; exact ih (by omega)
  have h3 := h03 m le_rfl
  change (((List.range n).flatMap fun i =>
      ([⟨i, thm1LitNode n i true, 3, 1, 1⟩,
        ⟨i, thm1LitNode n i false, 3, 1, 1⟩] : List Debt)).map
      fun d => if d.debtor = v then d.amount else 0).sum +
    (((List.range m).flatMap fun j' =>
      (Φ.clauses.getD j' []).map fun l =>
        let cnt := (Φ.clauses.flatten.filter fun x => x == l).length
        let prev := ((Φ.clauses.take j').flatten.filter fun x => x == l).length
        let amt := if cnt = 1 then 3 else if prev = 0 then 2 else 1
        (⟨thm1LitNode n l.1 l.2, 3 * n + j', amt, 1, 1⟩ : Debt)).map
      fun d => if d.debtor = v then d.amount else 0).sum +
    (((List.range m).flatMap fun j' =>
      ([⟨3 * n + j', 3 * n + m + j', 1, 1, 1⟩,
        ⟨3 * n + m + j', 3 * n + 2 * m + j', 1, 1, 1⟩] : List Debt)).map
      fun d => if d.debtor = v then d.amount else 0).sum ≤ 1
  omega

private lemma thm1RedCore_sound (variant : PaymentVariant) {Φ : CNF3Reg} (hΦ : Φ.IsValid) :
    thm1RedCore Φ ∈ BankruptcyMinimization variant → Φ ∈ ThreeSatThreeReg := by
  have hwf := thm1RedCore_isWellFormed hΦ
  have hrest := thm1RedCore_restriction hΦ
  have hlife : (thm1RedCore Φ).1.lifetime = 1 := hrest.1
  set I := (thm1RedCore Φ).1
  set n := Φ.numVars
  set m := Φ.clauses.length
  · -- Soundness: valid schedule `σ` with `≤ 2n` bankruptcies yields a satisfying assignment.
    rintro ⟨_, σ, hval, hcnt⟩
    change I.IsValidSchedule variant σ at hval
    -- Helper: every source `i < n` is bankrupt (asset 3, incoming 0, outgoing debt 6).
    have hsrc_bank : ∀ i < n, I.IsBankrupt σ i := by
      intro i hi
      by_contra hnb
      have hi_lt : i < I.numNodes := by simp [I, thm1RedCore_eq]; omega
      have hcash := hval.2.1 i hi_lt 1 (by omega)
      dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq] at hcash
      have hIcc1 : Finset.Icc 1 1 = {1} := by decide
      rw [hIcc1, Finset.sum_singleton, add_zero] at hcash
      have hinit : I.initAsset i = 3 := by
        dsimp only [IDMInstance.initAsset_eq]
        simp only [I, thm1RedCore_eq]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega)]
        simp
      have hin0 : I.incoming σ i 1 = 0 := by
        dsimp only [IDMInstance.incoming_eq]
        apply Finset.sum_eq_zero; intro e _
        split_ifs with hcr
        · exfalso
          set d := I.debts[e]
          have hd : d ∈ I.debts := List.getElem_mem e.2
          simp only [I, thm1RedCore_eq, List.mem_append] at hd
          rcases hd with (hs | hl) | hc
          · simp only [List.mem_flatMap, List.mem_range] at hs
            rcases hs with ⟨_, _, hdi⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hdi
            rcases hdi with h | h <;> rw [h] at hcr <;> simp [thm1LitNode_eq] at hcr <;> omega
          · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hl
            rcases hl with ⟨_, _, _, _, h⟩
            rw [← h] at hcr; dsimp only at hcr; omega
          · simp only [List.mem_flatMap, List.mem_range] at hc
            rcases hc with ⟨_, _, hdj⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hdj
            rcases hdj with h | h <;> rw [h] at hcr <;> dsimp only at hcr <;> omega
        · rfl
      have hmem1 : (⟨i, thm1LitNode n i true, 3, 1, 1⟩ : Debt) ∈ I.debts := by
        simp only [I, thm1RedCore_eq, List.mem_append]; left; left
        exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩
      have hmem2 : (⟨i, thm1LitNode n i false, 3, 1, 1⟩ : Debt) ∈ I.debts := by
        simp only [I, thm1RedCore_eq, List.mem_append]; left; left
        exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
          List.mem_cons_of_mem _ List.mem_cons_self⟩
      obtain ⟨e1, he1⟩ := List.mem_iff_getElem.mp hmem1
      obtain ⟨e2, he2⟩ := List.mem_iff_getElem.mp hmem2
      let f1 : Fin I.debts.length := ⟨e1, he1.1⟩
      let f2 : Fin I.debts.length := ⟨e2, he2.1⟩
      have hne : f1 ≠ f2 := by
        intro heq
        have h12 : I.debts[f1] = I.debts[f2] := congrArg (fun x => I.debts[x]) heq
        rw [Fin.getElem_fin, Fin.getElem_fin, he1.2, he2.2] at h12
        have := congrArg Debt.creditor h12
        simp [thm1LitNode_eq] at this
      have hp1 : (3 : ℚ) ≤ σ f1.1 1 := by
        by_contra hlt; push Not at hlt
        apply hnb; refine ⟨1, f1, by simp [f1, he1.2], by simp [f1, he1.2], by omega, ?_⟩
        dsimp only [IDMInstance.paidBy_eq]; rw [hIcc1, Finset.sum_singleton]; simpa [f1,
          he1.2] using hlt
      have hp2 : (3 : ℚ) ≤ σ f2.1 1 := by
        by_contra hlt; push Not at hlt
        apply hnb; refine ⟨1, f2, by simp [f2, he2.2], by simp [f2, he2.2], by omega, ?_⟩
        dsimp only [IDMInstance.paidBy_eq]; rw [hIcc1, Finset.sum_singleton]; simpa [f2,
          he2.2] using hlt
      have hout6 : (6 : ℚ) ≤ I.outgoing σ i 1 := by
        dsimp only [IDMInstance.outgoing_eq]
        have hpair :
            (∑ e ∈ ({f1, f2} : Finset (Fin I.debts.length)),
              if I.debts[e].debtor = i then σ e.1 1 else 0) =
            (if I.debts[f1].debtor = i then σ f1.1 1 else 0) +
            (if I.debts[f2].debtor = i then σ f2.1 1 else 0) :=
          Finset.sum_pair (f := fun e : Fin I.debts.length =>
            if I.debts[e].debtor = i then σ e.1 1 else 0) hne
        calc (6 : ℚ) ≤ σ f1.1 1 + σ f2.1 1 := by linarith
          _ = (if I.debts[f1].debtor = i then σ f1.1 1 else 0) +
              (if I.debts[f2].debtor = i then σ f2.1 1 else 0) := by
                simp [f1, f2, he1.2, he2.2]
          _ = ∑ e ∈ ({f1, f2} : Finset (Fin I.debts.length)),
              if I.debts[e].debtor = i then σ e.1 1 else 0 := hpair.symm
          _ ≤ ∑ e : Fin I.debts.length, if I.debts[e].debtor = i then σ e.1 1 else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => by
              split_ifs
              · exact hval.1.nonneg e le_rfl (by omega)
              · exact le_rfl
      rw [hinit, hin0] at hcash; norm_num at hcash; linarith
    -- Helper: sum of incoming payments to `lit(i, true)` and `lit(i, false)` at `t = 1` is `≤ 3`.
    have hlit_in_sum : ∀ i < n,
        I.incoming σ (thm1LitNode n i true) 1 + I.incoming σ (thm1LitNode n i false) 1 ≤ 3 := by
      intro i hi
      have hcash := hval.2.1 i (by simp [I, thm1RedCore_eq]; omega) 1 (by omega)
      dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq] at hcash
      have hIcc1 : Finset.Icc 1 1 = {1} := by decide
      rw [hIcc1, Finset.sum_singleton, add_zero] at hcash
      have hinit : I.initAsset i = 3 := by
        dsimp only [IDMInstance.initAsset_eq]
        simp only [I, thm1RedCore_eq]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega)]
        simp
      have hin_i : I.incoming σ i 1 = 0 := by
        dsimp only [IDMInstance.incoming_eq]
        apply Finset.sum_eq_zero
        intro e _
        split_ifs with hcr
        · exfalso
          set d := I.debts[e]
          have hd : d ∈ I.debts := List.getElem_mem e.2
          simp only [I, thm1RedCore_eq, List.mem_append] at hd
          rcases hd with (hs | hl) | hc
          · simp only [List.mem_flatMap, List.mem_range] at hs
            rcases hs with ⟨_, _, hdi⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hdi
            rcases hdi with h | h <;> rw [h] at hcr <;> simp [thm1LitNode_eq] at hcr <;> omega
          · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hl
            rcases hl with ⟨_, _, _, _, h⟩
            rw [← h] at hcr; dsimp only at hcr; omega
          · simp only [List.mem_flatMap, List.mem_range] at hc
            rcases hc with ⟨_, _, hdj⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hdj
            rcases hdj with h | h <;> rw [h] at hcr <;> dsimp only at hcr <;> omega
        · rfl
      have hout_le : I.outgoing σ i 1 ≤ 3 := by
        rw [hinit, hin_i] at hcash; norm_num at hcash; linarith
      have hle_out :
          I.incoming σ (thm1LitNode n i true) 1 + I.incoming σ (thm1LitNode n i false) 1 ≤
            I.outgoing σ i 1 := by
        dsimp only [IDMInstance.incoming_eq, IDMInstance.outgoing_eq]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro e _
        have hnn : 0 ≤ σ e.1 1 := hval.1.nonneg e le_rfl (by omega)
        have hlt_ne : thm1LitNode n i true ≠ thm1LitNode n i false := by
          simp [thm1LitNode_eq]
        by_cases h1 : I.debts[e].creditor = thm1LitNode n i true
        · have h2 : I.debts[e].creditor ≠ thm1LitNode n i false := by rw [h1]; exact hlt_ne
          have hdeb : I.debts[e].debtor = i := by
            set d := I.debts[e]
            have hd : d ∈ I.debts := List.getElem_mem e.2
            simp only [I, thm1RedCore_eq, List.mem_append] at hd
            rcases hd with (hs | hl) | hc
            · simp only [List.mem_flatMap, List.mem_range] at hs
              rcases hs with ⟨k, hk, hdk⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hdk
              rcases hdk with h | h <;> rw [h] at h1 ⊢ <;> simp [thm1LitNode_eq] at h1 ⊢ <;> omega
            · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hl
              rcases hl with ⟨_, _, _, _, h⟩
              rw [← h] at h1; simp [thm1LitNode_eq] at h1; omega
            · simp only [List.mem_flatMap, List.mem_range] at hc
              rcases hc with ⟨_, _, hdj⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hdj
              rcases hdj with h | h <;> rw [h] at h1 <;> simp [thm1LitNode_eq] at h1 <;> omega
          simp only [h1, hdeb, ↓reduceIte, hlt_ne, add_zero, le_rfl]
        · by_cases h2 : I.debts[e].creditor = thm1LitNode n i false
          · have hdeb : I.debts[e].debtor = i := by
              set d := I.debts[e]
              have hd : d ∈ I.debts := List.getElem_mem e.2
              simp only [I, thm1RedCore_eq, List.mem_append] at hd
              rcases hd with (hs | hl) | hc
              · simp only [List.mem_flatMap, List.mem_range] at hs
                rcases hs with ⟨k, hk, hdk⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hdk
                rcases hdk with h | h <;> rw [h] at h2 ⊢ <;> simp [thm1LitNode_eq] at h2 ⊢ <;> omega
              · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hl
                rcases hl with ⟨_, _, _, _, h⟩
                rw [← h] at h2; simp [thm1LitNode_eq] at h2; omega
              · simp only [List.mem_flatMap, List.mem_range] at hc
                rcases hc with ⟨_, _, hdj⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hdj
                rcases hdj with h | h <;> rw [h] at h2 <;> simp [thm1LitNode_eq] at h2 <;> omega
            simp only [h2, hdeb, ↓reduceIte, hlt_ne.symm, zero_add, le_rfl]
          · simp only [h1, h2, ↓reduceIte, add_zero]; split_ifs <;> linarith
      linarith
    -- Helper: if `lit(i, b)` is NOT bankrupt, then `I.incoming σ (lit(i, b)) 1 ≥ 3`.
    have hlit_not_bank_in : ∀ i < n, ∀ b : Bool,
        ¬ I.IsBankrupt σ (thm1LitNode n i b) → 3 ≤ I.incoming σ (thm1LitNode n i b) 1 := by
      intro i hi b hnb
      set u := thm1LitNode n i b
      have hu_lt : u < I.numNodes := by
        simp only [I, thm1RedCore_eq, u, thm1LitNode_eq]; cases b <;> simp <;> omega
      have hcash := hval.2.1 u hu_lt 1 (by omega)
      dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq] at hcash
      have hIcc1 : Finset.Icc 1 1 = {1} := by decide
      rw [hIcc1, Finset.sum_singleton, add_zero] at hcash
      have hinit0 : I.initAsset u = 0 := by
        dsimp only [IDMInstance.initAsset_eq]
        simp only [I, thm1RedCore_eq]
        have hu_ge : n ≤ u := by simp only [u, thm1LitNode_eq]; omega
        have hu_len : u < (List.replicate Φ.numVars 3 ++
            List.replicate (2 * Φ.numVars + 3 * Φ.clauses.length) 0).length := by
          simp only [List.length_append, List.length_replicate, u, thm1LitNode_eq]
          cases b <;> simp <;> omega
        rw [List.getD_eq_getElem _ _ hu_len, List.getElem_append_right (by simp; omega)]
        simp
      have hout3 : I.outgoing σ u 1 = 3 := by
        dsimp only [IDMInstance.outgoing_eq]
        have heq : ∀ e : Fin I.debts.length,
            (if I.debts[e].debtor = u then σ e.1 1 else 0) =
              ((if I.debts[e].debtor = u then I.debts[e].amount else 0 : ℕ) : ℚ) := by
          intro e
          split_ifs with hdeb
          · have hdl : I.debts[e].deadline = 1 :=
              (lifetime_eq_one_iff hwf).mp hlife |>.2 _ (List.getElem_mem e.2)
            have hge : (I.debts[e].amount : ℚ) ≤ σ e.1 1 := by
              by_contra hlt
              push Not at hlt
              apply hnb
              refine ⟨1, e, hdeb, by omega, by omega, ?_⟩
              dsimp only [IDMInstance.paidBy_eq]
              rw [hIcc1, Finset.sum_singleton]
              exact hlt
            have hle : σ e.1 1 ≤ (I.debts[e].amount : ℚ) := by
              have htp := hval.2.2.1 e
              dsimp only [IDMInstance.totalPaid_eq, IDMInstance.paidBy_eq] at htp
              rw [hlife, hIcc1, Finset.sum_singleton] at htp
              exact htp
            linarith
          · simp
        rw [Finset.sum_congr rfl fun e _ => heq e, ← Nat.cast_sum, litNode_outgoing_sum hΦ hi b]
        norm_num
      rw [hinit0, hout3] at hcash
      norm_num at hcash
      linarith
    -- Hence for each `i < n`, at least one of `lit(i, true)` and `lit(i, false)` is bankrupt!
    have hlit_one_bank : ∀ i < n,
        I.IsBankrupt σ (thm1LitNode n i true) ∨ I.IsBankrupt σ (thm1LitNode n i false) := by
      intro i hi
      by_contra hneither
      push Not at hneither
      have h1 := hlit_not_bank_in i hi true hneither.1
      have h2 := hlit_not_bank_in i hi false hneither.2
      have hsum := hlit_in_sum i hi
      linarith
    -- Count bankrupt nodes: `S_src` (size `n`) and `S_lit` (size `≥ n`) are disjoint subsets of
    -- the bankrupt set (size `≤ 2n`), so NO other node (and no second literal per variable) is
    -- bankrupt!
    classical
    let Bset : Finset ℕ := (Finset.range I.numNodes).filter (I.IsBankrupt σ)
    have hBcard : Bset.card ≤ 2 * n := by
      change I.bankruptcyCount σ ≤ 2 * n at hcnt
      rw [IDMInstance.bankruptcyCount_eq_card] at hcnt
      simpa [Bset] using hcnt
    let srcSet : Finset ℕ := Finset.range n
    let pickLit (i : ℕ) : ℕ :=
      if I.IsBankrupt σ (thm1LitNode n i true) then thm1LitNode n i true else thm1LitNode n i false
    let litSet : Finset ℕ := (Finset.range n).image pickLit
    have hsrc_sub : srcSet ⊆ Bset := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp [I, thm1RedCore_eq]; omega),
        hsrc_bank i hi'⟩
    have hlit_sub : litSet ⊆ Bset := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      have hi' := Finset.mem_range.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · simp only [pickLit, I, thm1RedCore_eq, thm1LitNode_eq]; split_ifs <;> omega
      · simp only [pickLit]
        split_ifs with h
        · exact h
        · exact (hlit_one_bank i hi').resolve_left h
    have hdisj : Disjoint srcSet litSet := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have hu1' := Finset.mem_range.mp hu1
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu2
      simp only [pickLit, thm1LitNode_eq] at hu1'
      split_ifs at hu1' <;> omega
    have hlit_card : litSet.card = n := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i _ j _ hij
      simp only [pickLit, thm1LitNode_eq] at hij
      split_ifs at hij <;> omega
    have hunion_eq : srcSet ∪ litSet = Bset := by
      apply Finset.eq_of_subset_of_card_le (Finset.union_subset hsrc_sub hlit_sub)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_range, hlit_card]
      omega
    -- Every `v ∉ srcSet ∪ litSet` is NOT bankrupt!
    have hnot_bank_of_not_mem : ∀ v < I.numNodes, v ∉ srcSet ∪ litSet → ¬ I.IsBankrupt σ v := by
      intro v hv hnot hb
      have hmem : v ∈ Bset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, hb⟩
      rw [← hunion_eq] at hmem
      exact hnot hmem
    -- Define truth assignment `X i := !decide (I.IsBankrupt σ (thm1LitNode n i true))`.
    let X : ℕ → Bool := fun i => !decide (I.IsBankrupt σ (thm1LitNode n i true))
    -- For every `i < n`, `lit(i, X i)` is NOT bankrupt, hence `incoming(lit(i, !X i)) = 0`!
    have hfalse_lit_in_zero : ∀ i < n, I.incoming σ (thm1LitNode n i (!X i)) 1 = 0 := by
      intro i hi
      have htrue_nb : ¬ I.IsBankrupt σ (thm1LitNode n i (X i)) := by
        dsimp only [X]
        by_cases hbt : I.IsBankrupt σ (thm1LitNode n i true)
        · simp only [hbt, decide_true, Bool.not_true]
          apply hnot_bank_of_not_mem _ (by simp [I, thm1RedCore_eq, thm1LitNode_eq]; omega)
          intro hmem
          simp only [Finset.mem_union, srcSet, litSet, Finset.mem_range, Finset.mem_image] at hmem
          rcases hmem with h1 | ⟨k, _, h2⟩
          · simp [thm1LitNode_eq] at h1; omega
          · simp only [pickLit] at h2
            split_ifs at h2 with hbk
            · exact Bool.noConfusion (thm1LitNode_inj h2).2
            · obtain ⟨hki, _⟩ := thm1LitNode_inj h2
              subst hki; exact hbk hbt
        · simp [hbt]
      have hge3 := hlit_not_bank_in i hi (X i) htrue_nb
      have hsum := hlit_in_sum i hi
      have hnn : 0 ≤ I.incoming σ (thm1LitNode n i (!X i)) 1 := by
        dsimp only [IDMInstance.incoming_eq]
        exact Finset.sum_nonneg fun e _ => by
          split_ifs
          · exact hval.1.nonneg e le_rfl (by omega)
          · exact le_rfl
      cases hXi : X i <;> simp [hXi] at hge3 hnn ⊢ <;> linarith
    -- Therefore every debt leaving `lit(i, !X i)` is paid `0` at `t = 1`!
    have hfalse_lit_pay_zero : ∀ (e : Fin I.debts.length) (i : ℕ), i < n →
        I.debts[e].debtor = thm1LitNode n i (!X i) → σ e.1 1 = 0 := by
      intro e i hi hdeb
      set u := thm1LitNode n i (!X i)
      have hu_lt : u < I.numNodes := by
        simp only [I, thm1RedCore_eq, u, thm1LitNode_eq]; cases !X i <;> simp <;> omega
      have hcash := hval.2.1 u hu_lt 1 (by omega)
      dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq] at hcash
      have hIcc1 : Finset.Icc 1 1 = {1} := by decide
      rw [hIcc1, Finset.sum_singleton, add_zero] at hcash
      have hinit0 : I.initAsset u = 0 := by
        dsimp only [IDMInstance.initAsset_eq]
        simp only [I, thm1RedCore_eq]
        have hu_ge : n ≤ u := by simp only [u, thm1LitNode_eq]; omega
        have hu_len : u < (List.replicate Φ.numVars 3 ++
            List.replicate (2 * Φ.numVars + 3 * Φ.clauses.length) 0).length := by
          simp only [List.length_append, List.length_replicate, u, thm1LitNode_eq]
          cases !X i <;> simp <;> omega
        rw [List.getD_eq_getElem _ _ hu_len, List.getElem_append_right (by simp; omega)]
        simp
      rw [hinit0, hfalse_lit_in_zero i hi] at hcash
      norm_num at hcash
      have hle : σ e.1 1 ≤ I.outgoing σ u 1 := by
        dsimp only [IDMInstance.outgoing_eq]
        have h1L : 1 ≤ I.lifetime := by omega
        have hterm : (if I.debts[e].debtor = u then σ e.1 1 else 0) ≤
            ∑ e' : Fin I.debts.length, if I.debts[e'].debtor = u then σ e'.1 1 else 0 :=
          Finset.single_le_sum (f := fun e' : Fin I.debts.length =>
              if I.debts[e'].debtor = u then σ e'.1 1 else 0)
            (fun e' _ => by
              split_ifs
              · exact hval.1.nonneg e' le_rfl h1L
              · exact le_rfl) (Finset.mem_univ e)
        simp only [hdeb, ↓reduceIte] at hterm
        exact hterm
      have hnn := hval.1.nonneg e le_rfl (by omega)
      linarith
    -- Finally, verify `X` satisfies every clause `c_j`!
    refine ⟨hΦ, X, ?_⟩
    rw [CNF.eval_eq_true_iff]
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    -- Clause node `3 * n + j` is NOT bankrupt!
    have hqj_nb : ¬ I.IsBankrupt σ (3 * n + j) := by
      apply hnot_bank_of_not_mem _ (by simp [I, thm1RedCore_eq]; omega)
      intro hmem
      simp only [Finset.mem_union, srcSet, litSet, Finset.mem_range, Finset.mem_image] at hmem
      rcases hmem with h1 | ⟨k, hk, h2⟩
      · omega
      · simp only [pickLit, thm1LitNode_eq] at h2
        split_ifs at h2 <;> omega
    -- Debt `3 * n + j --1@1--> 3 * n + m + j` is paid `≥ 1`, so `incoming(3 * n + j) ≥ 1`.
    have hqj_debt : (⟨3 * n + j, 3 * n + m + j, 1, 1, 1⟩ : Debt) ∈ I.debts := by
      simp only [I, thm1RedCore_eq, List.mem_append]
      right
      exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_cons_self⟩
    obtain ⟨ej, hej⟩ := List.mem_iff_getElem.mp hqj_debt
    have hej_pay : (1 : ℚ) ≤ σ ej 1 := by
      by_contra hlt
      push Not at hlt
      apply hqj_nb
      refine ⟨1, ⟨ej, hej.1⟩, ?_, ?_, by omega, ?_⟩
      · simp [hej.2]
      · simp [hej.2]
      · dsimp only [IDMInstance.paidBy_eq]
        have hIcc1 : Finset.Icc 1 1 = {1} := by decide
        rw [hIcc1, Finset.sum_singleton]
        simpa [hej.2] using hlt
    have hqj_cash := hval.2.1 (3 * n + j) (by simp [I, thm1RedCore_eq]; omega) 1 (by omega)
    dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq] at hqj_cash
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    rw [hIcc1, Finset.sum_singleton, add_zero] at hqj_cash
    have hqj_init : I.initAsset (3 * n + j) = 0 := by
      dsimp only [IDMInstance.initAsset_eq]
      simp only [I, thm1RedCore_eq]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp
    have hqj_out : 1 ≤ I.outgoing σ (3 * n + j) 1 := by
      dsimp only [IDMInstance.outgoing_eq]
      have h1L : 1 ≤ I.lifetime := by omega
      let fej : Fin I.debts.length := ⟨ej, hej.1⟩
      have hterm : (if I.debts[fej].debtor = 3 * n + j then σ fej.1 1 else 0) ≤
          ∑ e' : Fin I.debts.length,
            if I.debts[e'].debtor = 3 * n + j then σ e'.1 1 else 0 :=
        Finset.single_le_sum (f := fun e' : Fin I.debts.length =>
            if I.debts[e'].debtor = 3 * n + j then σ e'.1 1 else 0)
          (fun e' _ => by
            split_ifs
            · exact hval.1.nonneg e' le_rfl h1L
            · exact le_rfl) (Finset.mem_univ fej)
      have heq : (if I.debts[fej].debtor = 3 * n + j then σ fej.1 1 else 0) = σ ej 1 := by
        simp [fej, hej.2]
      linarith
    have hqj_in_pos : 0 < I.incoming σ (3 * n + j) 1 := by
      rw [hqj_init] at hqj_cash; norm_num at hqj_cash; linarith
    -- So some incoming edge `e` to `3 * n + j` has `σ e.1 1 > 0`!
    dsimp only [IDMInstance.incoming_eq] at hqj_in_pos
    obtain ⟨e, _, he_pos⟩ : ∃ e ∈ (Finset.univ : Finset (Fin I.debts.length)),
        0 < if I.debts[e].creditor = 3 * n + j then σ e.1 1 else 0 := by
      by_contra hall
      push Not at hall
      have hle0 := Finset.sum_nonpos hall
      linarith
    split_ifs at he_pos with hcr
    swap; · linarith
    -- That edge `e` must come from `litDebts` for clause `j`!
    set d := I.debts[e]
    have hd : d ∈ I.debts := List.getElem_mem e.2
    simp only [I, thm1RedCore_eq, List.mem_append] at hd
    rcases hd with (hs | hl) | hc'
    · simp only [List.mem_flatMap, List.mem_range] at hs
      rcases hs with ⟨i, hi, hdi⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdi
      rcases hdi with h | h <;> rw [h] at hcr <;> simp [thm1LitNode_eq] at hcr <;> omega
    · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hl
      rcases hl with ⟨j', hj', l, hlj', hdeq⟩
      have hjj : j' = j := by
        rw [← hdeq] at hcr; dsimp only at hcr; omega
      subst hjj
      rw [List.getD_eq_getElem _ _ hj'] at hlj'
      have hlv : l.1 < n := (hΦ.2.2.1 _ (List.getElem_mem hj')).2.2 l hlj'
      have hl_true : l.2 = X l.1 := by
        by_contra hne
        have hpol : l.2 = !X l.1 := by
          cases hl2 : l.2 <;> cases hX1 : X l.1 <;> simp [hl2, hX1] at hne ⊢
        have hdeb : I.debts[e].debtor = thm1LitNode n l.1 (!X l.1) := by
          change d.debtor = thm1LitNode n l.1 (!X l.1)
          rw [← hdeq, hpol]
        have h0 := hfalse_lit_pay_zero e l.1 hlv hdeb
        linarith
      rw [Clause.eval_eq_true_iff]
      refine ⟨l, hlj', ?_⟩
      simp [hl_true]
    · simp only [List.mem_flatMap, List.mem_range] at hc'
      rcases hc' with ⟨_, _, hdj⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdj
      rcases hdj with h | h <;> rw [h] at hcr <;> dsimp only at hcr <;> omega

private lemma thm1RedCore_complete (variant : PaymentVariant) {Φ : CNF3Reg} (hΦ : Φ.IsValid) :
    Φ ∈ ThreeSatThreeReg → thm1RedCore Φ ∈ BankruptcyMinimization variant := by
  have hwf := thm1RedCore_isWellFormed hΦ
  have hrest := thm1RedCore_restriction hΦ
  have hlife : (thm1RedCore Φ).1.lifetime = 1 := hrest.1
  set I := (thm1RedCore Φ).1
  set n := Φ.numVars
  set m := Φ.clauses.length
  · -- Completeness: satisfying assignment `X` gives a valid schedule with `2n` bankruptcies.
    rintro ⟨_, X, hX⟩
    -- Active edges: paid in full at `t = 1`; all other edges paid `0`.
    let isPaid (d : Debt) : Bool :=
      if d.debtor < n then decide (d.creditor = thm1LitNode n d.debtor (X d.debtor))
      else if d.debtor < 3 * n then
        let i := (d.debtor - n) / 2
        decide (d.debtor = thm1LitNode n i (X i))
      else true
    let σ : Schedule := fun e t =>
      if h : e < I.debts.length then
        if t = 1 ∧ isPaid I.debts[e] then (I.debts[e].amount : ℚ) else 0
      else 0
    have hσ_eq : ∀ e : Fin I.debts.length,
        σ e.1 1 = if isPaid I.debts[e] then (I.debts[e].amount : ℚ) else 0 := by
      intro e; simp [σ, e.2]
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    have hmv : I.MeetsVariant variant σ := by
      intro e t _ _
      cases variant with
      | AoN =>
        simp only [σ, e.2, ↓reduceDIte]
        split_ifs
        · right; rfl
        · left; rfl
      | PP =>
        simp only [σ, e.2, ↓reduceDIte]
        split_ifs
        · exact ⟨I.debts[e].amount, rfl⟩
        · exact ⟨0, by simp⟩
      | FP =>
        simp only [σ, e.2, ↓reduceDIte]
        split_ifs
        · exact Nat.cast_nonneg _
        · exact le_rfl
    -- Precompute `outgoing` and `incoming` for each node type!
    have hcash_nonneg : ∀ v < I.numNodes,
        0 ≤ I.cash σ v 1 ∧
        (v < n → I.cash σ v 1 = 0) ∧
        (∀ i < n, v = thm1LitNode n i (!X i) → I.cash σ v 1 = 0) := by
      intro v hv
      dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq]
      rw [hIcc1, Finset.sum_singleton, add_zero]
      by_cases h1 : v < n
      · -- Source node `v`: initAsset = 3, incoming = 0, outgoing = 3.
        have hinit : I.initAsset v = 3 := by
          dsimp only [IDMInstance.initAsset_eq]; simp only [I, thm1RedCore_eq]
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega)]
          simp
        have hin0 : I.incoming σ v 1 = 0 := by
          dsimp only [IDMInstance.incoming_eq]
          apply Finset.sum_eq_zero; intro e _
          split_ifs with hcr
          · exfalso
            set d := I.debts[e]
            have hd : d ∈ I.debts := List.getElem_mem e.2
            simp only [I, thm1RedCore_eq, List.mem_append] at hd
            rcases hd with (hs | hl) | hc
            · simp only [List.mem_flatMap, List.mem_range] at hs
              rcases hs with ⟨_, _, hdi⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hdi
              rcases hdi with h | h <;> rw [h] at hcr <;> simp [thm1LitNode_eq] at hcr <;> omega
            · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hl
              rcases hl with ⟨_, _, _, _, h⟩; rw [← h] at hcr; dsimp only at hcr; omega
            · simp only [List.mem_flatMap, List.mem_range] at hc
              rcases hc with ⟨_, _, hdj⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hdj
              rcases hdj with h | h <;> rw [h] at hcr <;> dsimp only at hcr <;> omega
          · rfl
        have hout3 : I.outgoing σ v 1 = 3 := by
          dsimp only [IDMInstance.outgoing_eq]
          have hmem : (⟨v, thm1LitNode n v (X v), 3, 1, 1⟩ : Debt) ∈ I.debts := by
            simp only [I, thm1RedCore_eq, List.mem_append]
            left; left
            refine List.mem_flatMap.mpr ⟨v, List.mem_range.mpr h1, ?_⟩
            cases X v <;> simp [n]
          obtain ⟨ev, hev⟩ := List.mem_iff_getElem.mp hmem
          let fev : Fin I.debts.length := ⟨ev, hev.1⟩
          have hev_val : (if I.debts[fev].debtor = v then σ fev.1 1 else 0) = 3 := by
            rw [hσ_eq fev]
            simp [fev, hev.2, isPaid, h1]
          have hothers : ∀ e : Fin I.debts.length, e ≠ fev →
              (if I.debts[e].debtor = v then σ e.1 1 else 0) = 0 := by
            intro e hne
            split_ifs with hdeb
            · rw [hσ_eq e]
              split_ifs with hp
              · exfalso
                simp only [isPaid, hdeb, h1, ↓reduceIte, decide_eq_true_eq] at hp
                have h1e := thm1RedCore_src_idx Φ v (X v) e hdeb hp h1
                have hfev_eq : (thm1RedCore Φ).1.debts[fev] =
                    ⟨v, thm1LitNode n v (X v), 3, 1, 1⟩ := by
                  simpa only [Fin.getElem_fin, fev] using hev.2
                have h2e := thm1RedCore_src_idx Φ v (X v) fev
                  (by rw [hfev_eq]) (by rw [hfev_eq]) h1
                exact hne (Fin.ext (by omega))
              · rfl
            · rfl
          rw [Finset.sum_eq_single fev (fun e _ hne => hothers e hne) (by simp)]
          exact hev_val
        rw [hinit, hin0, hout3]
        refine ⟨by norm_num, fun _ => by norm_num, fun i _ heq => ?_⟩
        simp [thm1LitNode_eq] at heq; omega
      · by_cases h2 : v < 3 * n
        · -- Literal node `v = lit(i, b)`:
          set i := (v - n) / 2
          set b : Bool := decide ((v - n) % 2 = 0)
          have hi : i < n := by omega
          have hv_eq : thm1LitNode n i b = v := by
            simp only [thm1LitNode_eq, i, b, decide_eq_true_eq]; split_ifs <;> omega
          have hinit0 : I.initAsset v = 0 := by
            dsimp only [IDMInstance.initAsset_eq]; simp only [I, thm1RedCore_eq]
            rw [List.getD_eq_getElem _ _ (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp
          by_cases hb : b = X i
          · -- True literal: receives 3 from `s(i)`, pays 3 to clauses.
            have hin3 : 3 ≤ I.incoming σ v 1 := by
              have hmem : (⟨i, v, 3, 1, 1⟩ : Debt) ∈ I.debts := by
                simp only [I, thm1RedCore_eq, List.mem_append]
                left; left
                refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
                rw [← hv_eq]; cases b <;> simp [n]
              obtain ⟨ei, hei⟩ := List.mem_iff_getElem.mp hmem
              let fei : Fin I.debts.length := ⟨ei, hei.1⟩
              dsimp only [IDMInstance.incoming_eq]
              have h1L : 1 ≤ I.lifetime := by omega
              have hterm : (if I.debts[fei].creditor = v then σ fei.1 1 else 0) ≤
                  ∑ e' : Fin I.debts.length,
                    if I.debts[e'].creditor = v then σ e'.1 1 else 0 :=
                Finset.single_le_sum (f := fun e' : Fin I.debts.length =>
                    if I.debts[e'].creditor = v then σ e'.1 1 else 0)
                  (fun e' _ => by
                    split_ifs
                    · exact hmv.nonneg e' le_rfl h1L
                    · exact le_rfl) (Finset.mem_univ fei)
              have hval_ei : (if I.debts[fei].creditor = v then σ fei.1 1 else 0) = 3 := by
                rw [hσ_eq fei]
                simp [fei, hei.2, isPaid, hi, ← hb, hv_eq]
              linarith
            have hout3 : I.outgoing σ v 1 ≤ 3 := by
              dsimp only [IDMInstance.outgoing_eq]
              calc ∑ e : Fin I.debts.length, (if I.debts[e].debtor = v then σ e.1 1 else 0)
                  ≤ ∑ e : Fin I.debts.length,
                      ((if I.debts[e].debtor = v then I.debts[e].amount else 0 : ℕ) : ℚ) := by
                    apply Finset.sum_le_sum; intro e _
                    split_ifs
                    · rw [hσ_eq e]; split_ifs
                      · exact le_rfl
                      · exact Nat.cast_nonneg _
                    · simp
                _ = 3 := by
                    rw [← Nat.cast_sum, ← hv_eq, litNode_outgoing_sum hΦ hi b]; norm_num
            rw [hinit0]
            refine ⟨by linarith, fun hc => (h1 hc).elim, fun i' _ heq => ?_⟩
            rw [← hv_eq] at heq
            obtain ⟨hi', hb'⟩ := thm1LitNode_inj heq
            rw [← hi', hb] at hb'
            cases hXi : X i <;> simp [hXi] at hb'
          · -- False literal: receives 0, pays 0.
            have hin0 : I.incoming σ v 1 = 0 := by
              dsimp only [IDMInstance.incoming_eq]
              apply Finset.sum_eq_zero; intro e _
              split_ifs with hcr
              · rw [hσ_eq e]
                split_ifs with hp
                · exfalso
                  set d := I.debts[e]
                  have hd : d ∈ I.debts := List.getElem_mem e.2
                  simp only [I, thm1RedCore_eq, List.mem_append] at hd
                  rcases hd with (hs | hl) | hc
                  · simp only [List.mem_flatMap, List.mem_range] at hs
                    rcases hs with ⟨k, hk, hdk⟩
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdk
                    rcases hdk with h | h <;> rw [h] at hcr hp
                    · simp only [isPaid, show k < n from hk, ↓reduceIte,
                        decide_eq_true_eq] at hp
                      rw [← hv_eq] at hcr
                      obtain ⟨hk1, hb1⟩ := thm1LitNode_inj hcr
                      obtain ⟨_, hb2⟩ := thm1LitNode_inj hp
                      subst hk1; exact hb (hb1.symm.trans hb2)
                    · simp only [isPaid, show k < n from hk, ↓reduceIte,
                        decide_eq_true_eq] at hp
                      rw [← hv_eq] at hcr
                      obtain ⟨hk1, hb1⟩ := thm1LitNode_inj hcr
                      obtain ⟨_, hb2⟩ := thm1LitNode_inj hp
                      subst hk1; exact hb (hb1.symm.trans hb2)
                  · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hl
                    rcases hl with ⟨_, _, _, _, h⟩; rw [← h] at hcr; dsimp only at hcr; omega
                  · simp only [List.mem_flatMap, List.mem_range] at hc
                    rcases hc with ⟨_, _, hdj⟩
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdj
                    rcases hdj with h | h <;> rw [h] at hcr <;> dsimp only at hcr <;> omega
                · rfl
              · rfl
            have hout0 : I.outgoing σ v 1 = 0 := by
              dsimp only [IDMInstance.outgoing_eq]
              apply Finset.sum_eq_zero; intro e _
              split_ifs with hdeb
              · rw [hσ_eq e]
                have hnp : isPaid I.debts[e] = false := by
                  simp only [isPaid, hdeb, h1, h2, ↓reduceIte, decide_eq_false_iff_not]
                  intro heq
                  rw [← hv_eq] at heq
                  obtain ⟨hi_eq, hb_eq⟩ := thm1LitNode_inj heq
                  rw [← hi_eq] at hb_eq
                  exact hb hb_eq
                simp only [hnp, Bool.false_eq_true, ↓reduceIte]
              · rfl
            rw [hinit0, hin0, hout0]
            exact ⟨by norm_num, fun hc => (h1 hc).elim, fun _ _ _ => by norm_num⟩
        · -- Clause or sink node `v ≥ 3 * n`:
          have hinit0 : I.initAsset v = 0 := by
            dsimp only [IDMInstance.initAsset_eq]; simp only [I, thm1RedCore_eq]
            rw [List.getD_eq_getElem _ _ (by simp; simp [I, thm1RedCore_eq] at hv; omega),
              List.getElem_append_right (by simp; omega)]
            simp
          have hout_le_one : I.outgoing σ v 1 ≤ 1 := by
            dsimp only [IDMInstance.outgoing_eq]
            have hle_sum :
                (∑ e : Fin I.debts.length, if I.debts[e].debtor = v then σ e.1 1 else 0) ≤
                  ((∑ e : Fin I.debts.length,
                    if I.debts[e].debtor = v then I.debts[e].amount else 0 : ℕ) : ℚ) := by
              rw [Nat.cast_sum]
              apply Finset.sum_le_sum; intro e _
              split_ifs
              · rw [hσ_eq e]; split_ifs
                · exact le_rfl
                · exact Nat.cast_nonneg _
              · simp
            have hq : ((∑ e : Fin I.debts.length,
                if I.debts[e].debtor = v then I.debts[e].amount else 0 : ℕ) : ℚ) ≤ 1 := by
              exact_mod_cast thm1RedCore_clause_sink_out_le_one hΦ v (by omega)
            linarith
          have hres : 0 ≤ I.incoming σ v 1 - I.outgoing σ v 1 := by
            by_cases h3 : v < 3 * n + m
            · -- Clause node `3 * n + j`: receives ≥ 1 from a true literal in `c_j`,
              -- pays ≤ 1.
              set j := v - 3 * n
              have hj : j < m := by omega
              have hvj : 3 * n + j = v := by omega
              have hc_sat : Φ.clauses[j].eval X = true :=
                (CNF.eval_eq_true_iff _ _).mp hX _ (List.getElem_mem hj)
              obtain ⟨l, hlj, hlX⟩ := (Clause.eval_eq_true_iff _ _).mp hc_sat
              have hlv : l.1 < n := (hΦ.2.2.1 _ (List.getElem_mem hj)).2.2 l hlj
              have hlb : l.2 = X l.1 := by
                cases hl2 : l.2 <;> cases hX1 : X l.1 <;> simp [hl2, hX1] at hlX ⊢
              set cnt := (Φ.clauses.flatten.filter fun x => x == l).length
              set prev := ((Φ.clauses.take j).flatten.filter fun x => x == l).length
              set amt := if cnt = 1 then 3 else if prev = 0 then 2 else 1
              have hamt1 : 1 ≤ amt := by dsimp only [amt]; split_ifs <;> omega
              have hmem : (⟨thm1LitNode n l.1 l.2, v, amt, 1, 1⟩ : Debt) ∈ I.debts := by
                simp only [I, thm1RedCore_eq, List.mem_append]
                left; right
                refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_map.mpr ?_⟩
                refine ⟨l, by rwa [List.getD_eq_getElem _ _ hj], ?_⟩
                simp [cnt, prev, amt, n, hvj]
              obtain ⟨el, hel⟩ := List.mem_iff_getElem.mp hmem
              let fel : Fin I.debts.length := ⟨el, hel.1⟩
              have hin1 : 1 ≤ I.incoming σ v 1 := by
                dsimp only [IDMInstance.incoming_eq]
                have hpay : isPaid I.debts[fel] = true := by
                  simp only [isPaid, fel, Fin.getElem_fin, hel.2, thm1LitNode_eq]
                  have hlt1 : ¬ (n + 2 * l.1 + if l.2 then 0 else 1) < n := by omega
                  have hlt2 : (n + 2 * l.1 + if l.2 then 0 else 1) < 3 * n := by
                    cases l.2 <;> simp <;> omega
                  simp only [hlt1, hlt2, ↓reduceIte]
                  have hdiv : (n + 2 * l.1 + (if l.2 then 0 else 1) - n) / 2 = l.1 := by
                    cases l.2 <;> simp; omega
                  rw [hdiv, hlb]; simp
                have h1L : 1 ≤ I.lifetime := by omega
                have hterm : (if I.debts[fel].creditor = v then σ fel.1 1 else 0) ≤
                    ∑ e' : Fin I.debts.length,
                      if I.debts[e'].creditor = v then σ e'.1 1 else 0 :=
                  Finset.single_le_sum (f := fun e' : Fin I.debts.length =>
                      if I.debts[e'].creditor = v then σ e'.1 1 else 0)
                    (fun e' _ => by
                      split_ifs
                      · exact hmv.nonneg e' le_rfl h1L
                      · exact le_rfl) (Finset.mem_univ fel)
                have hval_el : (if I.debts[fel].creditor = v then σ fel.1 1 else 0) =
                  (amt : ℚ) := by
                  rw [hσ_eq fel, hpay]; simp [fel, hel.2]
                have hamt_q : (1 : ℚ) ≤ (amt : ℚ) := by exact_mod_cast hamt1
                linarith
              linarith
            · by_cases h4 : v < 3 * n + 2 * m
              · -- Sink1 node `3 * n + m + j`: receives 1 from `q(j)`, pays ≤ 1.
                set j := v - (3 * n + m)
                have hj : j < m := by omega
                have hvj : 3 * n + m + j = v := by omega
                have hmem : (⟨3 * n + j, v, 1, 1, 1⟩ : Debt) ∈ I.debts := by
                  simp only [I, thm1RedCore_eq, List.mem_append]
                  right
                  refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
                  simp [n, m, hvj]
                obtain ⟨ej, hej⟩ := List.mem_iff_getElem.mp hmem
                let fej : Fin I.debts.length := ⟨ej, hej.1⟩
                have hin1 : 1 ≤ I.incoming σ v 1 := by
                  dsimp only [IDMInstance.incoming_eq]
                  have hpay : isPaid I.debts[fej] = true := by
                    simp only [isPaid, fej, Fin.getElem_fin, hej.2]
                    have h1' : ¬ 3 * n + j < n := by omega
                    have h2' : ¬ 3 * n + j < 3 * n := by omega
                    simp [h1', h2']
                  have h1L : 1 ≤ I.lifetime := by omega
                  have hterm : (if I.debts[fej].creditor = v then σ fej.1 1 else 0) ≤
                      ∑ e' : Fin I.debts.length,
                        if I.debts[e'].creditor = v then σ e'.1 1 else 0 :=
                    Finset.single_le_sum (f := fun e' : Fin I.debts.length =>
                        if I.debts[e'].creditor = v then σ e'.1 1 else 0)
                      (fun e' _ => by
                        split_ifs
                        · exact hmv.nonneg e' le_rfl h1L
                        · exact le_rfl) (Finset.mem_univ fej)
                  have hval_ej : (if I.debts[fej].creditor = v then σ fej.1 1 else 0) = 1 := by
                    rw [hσ_eq fej, hpay]; simp [fej, hej.2]
                  linarith
                linarith
              · -- Sink2 node `v ≥ 3 * n + 2 * m`: no outgoing debts.
                have hout0 : I.outgoing σ v 1 = 0 := by
                  dsimp only [IDMInstance.outgoing_eq]
                  apply Finset.sum_eq_zero; intro e _
                  split_ifs with hdeb
                  · exfalso
                    set d := I.debts[e]
                    have hd : d ∈ I.debts := List.getElem_mem e.2
                    simp only [I, thm1RedCore_eq, List.mem_append] at hd
                    rcases hd with (hs | hl) | hc
                    · simp only [List.mem_flatMap, List.mem_range] at hs
                      rcases hs with ⟨i, hi, hdi⟩
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdi
                      rcases hdi with h | h <;> rw [h] at hdeb <;> dsimp only at hdeb <;> omega
                    · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hl
                      rcases hl with ⟨j', hj', l', hl', h⟩
                      rw [List.getD_eq_getElem _ _ hj'] at hl'
                      have hlv' := (hΦ.2.2.1 _ (List.getElem_mem hj')).2.2 l' hl'
                      rw [← h] at hdeb; dsimp only [thm1LitNode_eq] at hdeb
                      cases hl2 : l'.2 <;> simp [hl2] at hdeb <;> omega
                    · simp only [List.mem_flatMap, List.mem_range] at hc
                      rcases hc with ⟨j', hj', hdj⟩
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdj
                      rcases hdj with h | h <;> rw [h] at hdeb <;> dsimp only at hdeb <;> omega
                  · rfl
                have hin_nn : 0 ≤ I.incoming σ v 1 := by
                  dsimp only [IDMInstance.incoming_eq]
                  exact Finset.sum_nonneg fun e _ => by
                    split_ifs
                    · exact hmv.nonneg e le_rfl (by omega)
                    · exact le_rfl
                linarith
          rw [hinit0]
          refine ⟨by linarith, fun hc => (h1 hc).elim, fun i' hi' heq => ?_⟩
          simp only [thm1LitNode_eq] at heq
          cases hXi' : X i' <;> simp [hXi'] at heq <;> omega
    -- Show every bankrupt node is either `v < n` or `v = lit(i, !X i)` (hence cash = 0 and count ≤
    -- 2n).
    have hbank_mem : ∀ v < I.numNodes, I.IsBankrupt σ v →
        v < n ∨ ∃ i < n, v = thm1LitNode n i (!X i) := by
      intro v hv ⟨t, e, hdeb, hdl, htT, hlt⟩
      have ht1 : t = 1 := by
        have h1 : 1 ≤ I.debts[e].deadline := by
          have hs := (hwf.2 _ (List.getElem_mem e.2)).2.2.2.1
          have hd := (hwf.2 _ (List.getElem_mem e.2)).2.2.2.2
          rw [Fin.getElem_fin]; omega
        omega
      subst ht1
      dsimp only [IDMInstance.paidBy_eq] at hlt
      rw [hIcc1, Finset.sum_singleton, hσ_eq e] at hlt
      have hnp : isPaid I.debts[e] = false := by
        cases hp : isPaid I.debts[e]
        · rfl
        · simp only [hp, ↓reduceIte] at hlt
          exact (lt_irrefl _ hlt).elim
      by_cases h1 : v < n
      · exact Or.inl h1
      · by_cases h2 : v < 3 * n
        · right
          set i := (v - n) / 2
          have hi : i < n := by omega
          simp only [isPaid, hdeb, h1, h2, ↓reduceIte, decide_eq_false_iff_not] at hnp
          refine ⟨i, hi, ?_⟩
          have hmod : v = n + 2 * i ∨ v = n + 2 * i + 1 := by omega
          change v ≠ thm1LitNode n i (X i) at hnp
          simp only [thm1LitNode_eq] at hnp ⊢
          rcases hmod with h0 | h1' <;> cases hXi : X i <;> simp [hXi] at hnp ⊢ <;> omega
        · simp only [isPaid, hdeb, h1, h2, ↓reduceIte] at hnp
          cases hnp
    have hvalid : I.IsValidSchedule variant σ := by
      refine ⟨hmv, ?_, ?_, ?_, ?_⟩
      · intro v hv t ht
        rw [hlife] at ht
        interval_cases t
        · simp [IDMInstance.cashWithBailout_eq]
        · exact (hcash_nonneg v hv).1
      · intro e
        dsimp only [IDMInstance.totalPaid_eq, IDMInstance.paidBy_eq]
        rw [hlife, hIcc1, Finset.sum_singleton, hσ_eq e]
        split_ifs
        · exact le_rfl
        · exact Nat.cast_nonneg _
      · intro e t ht1 hlt
        have hs1 : 1 ≤ I.debts[e].start := (hwf.2 _ (List.getElem_mem e.2)).2.2.2.1
        have hdl : I.debts[e].deadline = 1 :=
          (lifetime_eq_one_iff hwf).mp hlife |>.2 _ (List.getElem_mem e.2)
        have hsd : I.debts[e].start ≤ I.debts[e].deadline :=
          (hwf.2 _ (List.getElem_mem e.2)).2.2.2.2
        omega
      · intro v hv t ⟨ht1, htT, e, hdeb, hov, hpos⟩
        have ht1' : t = 1 := by omega
        subst ht1'
        have hbank : I.IsBankrupt σ v := ⟨1, e, hdeb, hov⟩
        have hcash0 : I.cashWithBailout (fun _ => 0) σ v 1 = 0 := by
          rcases hbank_mem v hv hbank with hlt | ⟨i, hi, heq⟩
          · exact (hcash_nonneg v hv).2.1 hlt
          · exact (hcash_nonneg v hv).2.2 i hi heq
        cases variant with
        | AoN =>
          have hge1 : (1 : ℚ) ≤ (I.debts[e].amount : ℚ) := by
            exact_mod_cast (hwf.2 _ (List.getElem_mem e.2)).2.2.1
          dsimp only at hpos; rw [hcash0] at hpos; linarith
        | PP => dsimp only at hpos; rw [hcash0] at hpos; linarith
        | FP => dsimp only at hpos; rw [hcash0] at hpos; linarith
    refine ⟨hwf, σ, hvalid, ?_⟩
    classical
    rw [IDMInstance.bankruptcyCount_eq_card]
    let S : Finset ℕ := Finset.range n ∪ (Finset.range n).image (fun i => thm1LitNode n i (!X i))
    have hsub : (Finset.range I.numNodes).filter (I.IsBankrupt σ) ⊆ S := by
      intro v hv
      obtain ⟨hvr, hvb⟩ := Finset.mem_filter.mp hv
      rcases hbank_mem v (Finset.mem_range.mp hvr) hvb with hlt | ⟨i, hi, heq⟩
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr hlt)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, heq.symm⟩)
    calc ((Finset.range I.numNodes).filter (I.IsBankrupt σ)).card
        ≤ S.card := Finset.card_le_card hsub
      _ ≤ (Finset.range n).card + ((Finset.range n).image (fun i => thm1LitNode n i (!X i))).card :=
          Finset.card_union_le _ _
      _ ≤ n + n := Nat.add_le_add (by simp) ((Finset.card_image_le).trans (by simp))
      _ = 2 * n := by omega

private lemma thm1RedCore_mem_iff (variant : PaymentVariant) {Φ : CNF3Reg} (hΦ : Φ.IsValid) :
    thm1RedCore Φ ∈ BankruptcyMinimization variant ↔ Φ ∈ ThreeSatThreeReg :=
  ⟨thm1RedCore_sound variant hΦ, thm1RedCore_complete variant hΦ⟩

theorem computableInPolyTime_thm1Reduction :
    ComputableInPolyTime thm1Reduction encCNF3Reg encIDMBound := by
  have hcore : ComputableInPolyTime thm1RedCore encCNF3Reg encIDMBound := by
    change ComputableInPolyTime (fun Φ => thm1RedCore Φ) encCNF3Reg encIDMBound
    dsimp only [thm1RedCore_eq]
    have hnumU : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.numVars) encCNF3Reg encUnary :=
      encCNF3Reg_numVars_polyTime (by fun_prop)
    have hnumB : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.numVars) encCNF3Reg encNat :=
      unary_to_binary.comp hnumU
    have hcl : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.clauses) encCNF3Reg encCNF :=
      encCNF3Reg_clauses_polyTime (by fun_prop)
    have hmU : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.clauses.length) encCNF3Reg encUnary :=
      (ComputableInPolyTime.length_list (encList (encPair encNat encBool))).comp hcl
    have hnumNodes : ComputableInPolyTime
        (fun Φ : CNF3Reg => 3 * Φ.numVars + 3 * Φ.clauses.length) encCNF3Reg encNat :=
      unary_to_binary.comp
        ((show ComputableInPolyTime (fun p : ℕ × ℕ => 3 * p.1 + 3 * p.2)
          (encPair encUnary encUnary) encUnary by fun_prop).comp (hnumU.prod hmU))
    have hsrcDebts : ComputableInPolyTime
        (fun Φ : CNF3Reg => (List.range Φ.numVars).flatMap fun i =>
          [⟨i, thm1LitNode Φ.numVars i true, 3, 1, 1⟩,
           ⟨i, thm1LitNode Φ.numVars i false, 3, 1, 1⟩])
        encCNF3Reg (encList encDebt) := by
      refine ComputableInPolyTime.flatMapWithInput
        ((show ComputableInPolyTime List.range encUnary (encList encUnary) by
          fun_prop).comp hnumU) ?_
      have hiB : ComputableInPolyTime (fun p : CNF3Reg × ℕ => p.2)
          (encPair encCNF3Reg encUnary) encNat := unary_to_binary.comp (snd _ _)
      have hnB : ComputableInPolyTime (fun p : CNF3Reg × ℕ => p.1.numVars)
          (encPair encCNF3Reg encUnary) encNat := hnumB.comp (fst _ _)
      have hltT : ComputableInPolyTime (fun p : CNF3Reg × ℕ => thm1LitNode p.1.numVars p.2 true)
          (encPair encCNF3Reg encUnary) encNat := by
        dsimp only [thm1LitNode_eq]
        exact (show ComputableInPolyTime (fun q : ℕ × ℕ => q.1 + 2 * q.2 + 0)
          (encPair encNat encNat) encNat by fun_prop).comp (hnB.prod hiB)
      have hltF : ComputableInPolyTime (fun p : CNF3Reg × ℕ => thm1LitNode p.1.numVars p.2 false)
          (encPair encCNF3Reg encUnary) encNat := by
        dsimp only [thm1LitNode_eq]
        exact (show ComputableInPolyTime (fun q : ℕ × ℕ => q.1 + 2 * q.2 + 1)
          (encPair encNat encNat) encNat by fun_prop).comp (hnB.prod hiB)
      have hd1 : ComputableInPolyTime
          (fun p : CNF3Reg × ℕ => (⟨p.2, thm1LitNode p.1.numVars p.2 true, 3, 1, 1⟩ : Debt))
          (encPair encCNF3Reg encUnary) encDebt :=
        encDebt_mk_polyTime hiB hltT (const 3) (const 1) (const 1)
      have hd2 : ComputableInPolyTime
          (fun p : CNF3Reg × ℕ => (⟨p.2, thm1LitNode p.1.numVars p.2 false, 3, 1, 1⟩ : Debt))
          (encPair encCNF3Reg encUnary) encDebt :=
        encDebt_mk_polyTime hiB hltF (const 3) (const 1) (const 1)
      exact (hd1.prod hd2).trans
        (show ComputableInPolyTime (fun q : Debt × Debt => [q.1, q.2])
          (encPair encDebt encDebt) (encList encDebt) by fun_prop)
    have hcl' : ComputableInPolyTime (fun Φ : CNF3Reg => Φ.clauses)
        encCNF3Reg (encList (encList (encPair encNat encBool))) := hcl
    have hlitDebts : ComputableInPolyTime
        (fun Φ : CNF3Reg => (List.range Φ.clauses.length).flatMap fun j =>
          (Φ.clauses.getD j []).map fun l =>
            let cnt := (Φ.clauses.flatten.filter fun x => x == l).length
            let prev := ((Φ.clauses.take j).flatten.filter fun x => x == l).length
            let amt := if cnt = 1 then 3 else if prev = 0 then 2 else 1
            (⟨thm1LitNode Φ.numVars l.1 l.2, 3 * Φ.numVars + j, amt, 1, 1⟩ : Debt))
        encCNF3Reg (encList encDebt) := by
      refine ComputableInPolyTime.flatMapWithInput
        ((show ComputableInPolyTime List.range encUnary (encList encUnary) by fun_prop).comp hmU) ?_
      have hgetC : ComputableInPolyTime (fun p : CNF3Reg × ℕ => p.1.clauses.getD p.2 [])
          (encPair encCNF3Reg encUnary) (encList (encPair encNat encBool)) :=
        ((hcl'.comp (fst _ _)).prod (snd _ _)).trans (ComputableInPolyTime.listGetD [])
      refine ComputableInPolyTime.mapWithInput hgetC ?_
      let encP := encPair (encPair encCNF3Reg encUnary) (encPair encNat encBool)
      have hnB : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × Literal ℕ => q.1.1.numVars)
          encP encNat := hnumB.comp ((fst _ _).comp (fst _ _))
      have hvB : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × Literal ℕ => q.2.1)
          encP encNat := (fst _ _).comp (snd _ _)
      have hb : ComputableInPolyTime (fun q : (CNF3Reg × ℕ) × Literal ℕ => q.2.2)
          encP encBool := (snd _ _).comp (snd _ _)
      have hdeb : ComputableInPolyTime
          (fun q : (CNF3Reg × ℕ) × Literal ℕ => thm1LitNode q.1.1.numVars q.2.1 q.2.2)
          encP encNat := by
        dsimp only [thm1LitNode_eq]
        have hbase : ComputableInPolyTime
            (fun q : (CNF3Reg × ℕ) × Literal ℕ => q.1.1.numVars + 2 * q.2.1)
            encP encNat :=
          (show ComputableInPolyTime (fun r : ℕ × ℕ => r.1 + 2 * r.2)
            (encPair encNat encNat) encNat by fun_prop).comp (hnB.prod hvB)
        have hbit : ComputableInPolyTime
            (fun q : (CNF3Reg × ℕ) × Literal ℕ => if q.2.2 then (0 : ℕ) else 1)
            encP encNat := ComputableInPolyTime.ite hb (const 0) (const 1)
        exact (show ComputableInPolyTime (fun r : ℕ × ℕ => r.1 + r.2)
          (encPair encNat encNat) encNat by fun_prop).comp (hbase.prod hbit)
      have hcred : ComputableInPolyTime
          (fun q : (CNF3Reg × ℕ) × Literal ℕ => 3 * q.1.1.numVars + q.1.2)
          encP encNat :=
        unary_to_binary.comp
          ((show ComputableInPolyTime (fun r : ℕ × ℕ => 3 * r.1 + r.2)
            (encPair encUnary encUnary) encUnary by fun_prop).comp
            ((hnumU.comp ((fst _ _).comp (fst _ _))).prod ((snd _ _).comp (fst _ _))))
      have hcnt : ComputableInPolyTime
          (fun q : (CNF3Reg × ℕ) × Literal ℕ =>
            (q.1.1.clauses.flatten.filter fun x => x == q.2).length)
          encP encUnary := by
        have hflt : ComputableInPolyTime
            (fun q : (CNF3Reg × ℕ) × Literal ℕ =>
              q.1.1.clauses.flatten.filter fun x => x == q.2)
            encP (encList (encPair encNat encBool)) := by
          refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
          fun_prop
        exact (ComputableInPolyTime.length_list (encPair encNat encBool)).comp hflt
      have hprev : ComputableInPolyTime
          (fun q : (CNF3Reg × ℕ) × Literal ℕ =>
            ((q.1.1.clauses.take q.1.2).flatten.filter fun x => x == q.2).length)
          encP encUnary := by
        have hflt : ComputableInPolyTime
            (fun q : (CNF3Reg × ℕ) × Literal ℕ =>
              (q.1.1.clauses.take q.1.2).flatten.filter fun x => x == q.2)
            encP (encList (encPair encNat encBool)) := by
          refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
          fun_prop
        exact (ComputableInPolyTime.length_list (encPair encNat encBool)).comp hflt
      have hamt : ComputableInPolyTime
          (fun q : (CNF3Reg × ℕ) × Literal ℕ =>
            let cnt := (q.1.1.clauses.flatten.filter fun x => x == q.2).length
            let prev := ((q.1.1.clauses.take q.1.2).flatten.filter fun x => x == q.2).length
            if cnt = 1 then 3 else if prev = 0 then 2 else 1)
          encP encNat :=
        unary_to_binary.comp
          ((show ComputableInPolyTime
              (fun r : ℕ × ℕ => if r.1 = 1 then 3 else if r.2 = 0 then 2 else 1)
              (encPair encUnary encUnary) encUnary by
            have hc1 : ComputableInPolyTime (fun r : ℕ × ℕ => decide (r.1 = 1))
                (encPair encUnary encUnary) encBool := by fun_prop
            have hc2 : ComputableInPolyTime (fun r : ℕ × ℕ => decide (r.2 = 0))
                (encPair encUnary encUnary) encBool := by fun_prop
            have hi2 := ComputableInPolyTime.ite hc2
              (const (encOut := encUnary) 2) (const (encOut := encUnary) 1)
            have hi1 := ComputableInPolyTime.ite hc1 (const (encOut := encUnary) 3) hi2
            convert hi1 using 1
            ext r; simp).comp (hcnt.prod hprev))
      exact encDebt_mk_polyTime hdeb hcred hamt (const 1) (const 1)
    have hclDebts : ComputableInPolyTime
        (fun Φ : CNF3Reg => (List.range Φ.clauses.length).flatMap fun j =>
          [⟨3 * Φ.numVars + j, 3 * Φ.numVars + Φ.clauses.length + j, 1, 1, 1⟩,
           ⟨3 * Φ.numVars + Φ.clauses.length + j, 3 * Φ.numVars + 2 * Φ.clauses.length +
             j, 1, 1, 1⟩])
        encCNF3Reg (encList encDebt) := by
      refine ComputableInPolyTime.flatMapWithInput
        ((show ComputableInPolyTime List.range encUnary (encList encUnary) by fun_prop).comp hmU) ?_
      have hn : ComputableInPolyTime (fun p : CNF3Reg × ℕ => p.1.numVars)
          (encPair encCNF3Reg encUnary) encUnary := hnumU.comp (fst _ _)
      have hm : ComputableInPolyTime (fun p : CNF3Reg × ℕ => p.1.clauses.length)
          (encPair encCNF3Reg encUnary) encUnary := hmU.comp (fst _ _)
      have hj : ComputableInPolyTime (fun p : CNF3Reg × ℕ => p.2)
          (encPair encCNF3Reg encUnary) encUnary := snd _ _
      have ha1 : ComputableInPolyTime (fun p : CNF3Reg × ℕ => 3 * p.1.numVars + p.2)
          (encPair encCNF3Reg encUnary) encNat :=
        unary_to_binary.comp
          ((show ComputableInPolyTime (fun r : ℕ × ℕ => 3 * r.1 + r.2)
            (encPair encUnary encUnary) encUnary by fun_prop).comp (hn.prod hj))
      have ha2 : ComputableInPolyTime
          (fun p : CNF3Reg × ℕ => 3 * p.1.numVars + p.1.clauses.length + p.2)
          (encPair encCNF3Reg encUnary) encNat :=
        unary_to_binary.comp
          ((show ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ => 3 * r.1.1 + r.1.2 + r.2)
            (encPair (encPair encUnary encUnary) encUnary) encUnary by fun_prop).comp
            ((hn.prod hm).prod hj))
      have ha3 : ComputableInPolyTime
          (fun p : CNF3Reg × ℕ => 3 * p.1.numVars + 2 * p.1.clauses.length + p.2)
          (encPair encCNF3Reg encUnary) encNat :=
        unary_to_binary.comp
          ((show ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ => 3 * r.1.1 + 2 * r.1.2 + r.2)
            (encPair (encPair encUnary encUnary) encUnary) encUnary by fun_prop).comp
            ((hn.prod hm).prod hj))
      have hd1 : ComputableInPolyTime
          (fun p : CNF3Reg × ℕ =>
            (⟨3 * p.1.numVars + p.2, 3 * p.1.numVars + p.1.clauses.length + p.2, 1, 1, 1⟩ : Debt))
          (encPair encCNF3Reg encUnary) encDebt :=
        encDebt_mk_polyTime ha1 ha2 (const 1) (const 1) (const 1)
      have hd2 : ComputableInPolyTime
          (fun p : CNF3Reg × ℕ =>
            (⟨3 * p.1.numVars + p.1.clauses.length + p.2,
              3 * p.1.numVars + 2 * p.1.clauses.length + p.2, 1, 1, 1⟩ : Debt))
          (encPair encCNF3Reg encUnary) encDebt :=
        encDebt_mk_polyTime ha2 ha3 (const 1) (const 1) (const 1)
      exact (hd1.prod hd2).trans
        (show ComputableInPolyTime (fun q : Debt × Debt => [q.1, q.2])
          (encPair encDebt encDebt) (encList encDebt) by fun_prop)
    have hdebts : ComputableInPolyTime
        (fun Φ : CNF3Reg =>
          ((List.range Φ.numVars).flatMap fun i =>
            [⟨i, thm1LitNode Φ.numVars i true, 3, 1, 1⟩,
             ⟨i, thm1LitNode Φ.numVars i false, 3, 1, 1⟩]) ++
          ((List.range Φ.clauses.length).flatMap fun j =>
            (Φ.clauses.getD j []).map fun l =>
              let cnt := (Φ.clauses.flatten.filter fun x => x == l).length
              let prev := ((Φ.clauses.take j).flatten.filter fun x => x == l).length
              let amt := if cnt = 1 then 3 else if prev = 0 then 2 else 1
              (⟨thm1LitNode Φ.numVars l.1 l.2, 3 * Φ.numVars + j, amt, 1, 1⟩ : Debt)) ++
          ((List.range Φ.clauses.length).flatMap fun j =>
            [⟨3 * Φ.numVars + j, 3 * Φ.numVars + Φ.clauses.length + j, 1, 1, 1⟩,
             ⟨3 * Φ.numVars + Φ.clauses.length + j, 3 * Φ.numVars + 2 * Φ.clauses.length +
               j, 1, 1, 1⟩]))
        encCNF3Reg (encList encDebt) :=
      ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' hsrcDebts hlitDebts) hclDebts
    have hrep : ∀ c : ℕ, ComputableInPolyTime (fun k : ℕ => List.replicate k c)
        encUnary (encList encNat) := fun c => by
      have hmap : ComputableInPolyTime (fun k : ℕ => (List.range k).map fun _ => c)
          encUnary (encList encNat) :=
        ComputableInPolyTime.mapWithInput (by fun_prop) (const c)
      rwa [show (fun k : ℕ => (List.range k).map fun _ => c) =
          (fun k => List.replicate k c) from funext fun k => by simp] at hmap
    have hassets : ComputableInPolyTime
        (fun Φ : CNF3Reg =>
          List.replicate Φ.numVars 3 ++ List.replicate (2 * Φ.numVars + 3 * Φ.clauses.length) 0)
        encCNF3Reg (encList encNat) :=
      ComputableInPolyTime.listAppend' ((hrep 3).comp hnumU)
        ((hrep 0).comp
          ((show ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.1 + 3 * p.2)
            (encPair encUnary encUnary) encUnary by fun_prop).comp (hnumU.prod hmU)))
    have hI : ComputableInPolyTime (fun Φ : CNF3Reg => (thm1RedCore Φ).1) encCNF3Reg encIDM :=
      encIDM_mk_polyTime hnumNodes hdebts hassets
    have hk : ComputableInPolyTime (fun Φ : CNF3Reg => 2 * Φ.numVars) encCNF3Reg encNat :=
      unary_to_binary.comp
        ((show ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encUnary by fun_prop).comp hnumU)
    exact hI.prod hk
  exact hcore.comp computableInPolyTime_normalizeCNF3Reg

/-- **Theorem 1 (`thm:bankmin`, `tcs_idm.tex:641-739`)**:
For each of the AoN, PP, and FP variants, `BankruptcyMinimization` is NP-complete even when
restricted to instances with `T = 1`, DAG longest path length ≤ 4, out-degree ≤ 2, in-degree ≤ 3,
debt amounts ≤ 3, and initial external assets ≤ 3. -/
theorem thm1_bankruptcyMinimization_npComplete (variant : PaymentVariant) :
    NPComplete encIDMBound
      (BankruptcyMinimization variant ∩ {p | BankruptcyMinDAGRestriction p.1}) := by
  constructor
  · -- Membership in `NP` via polynomial-time restriction guard.
    obtain ⟨p, V, hV, hmem⟩ := bankruptcyMinimization_mem_NP variant
    have hc : ComputableInPolyTime (fun x : IDMInstance × ℕ => bankruptcyMinDAGRestrictionBool x.1)
        encIDMBound encBool :=
      computableInPolyTime_bankruptcyMinDAGRestrictionBool.comp (fst encIDM encNat)
    have hV' : ComputableInPolyTime
        (fun x : (IDMInstance × ℕ) × List Bool => bankruptcyMinDAGRestrictionBool x.1.1 && V x)
        (encPair encIDMBound encBits) encBool :=
      ((hc.comp (fst encIDMBound encBits)).prod hV).trans
        (show ComputableInPolyTime (fun r : Bool × Bool => r.1 && r.2)
          (encPair encBool encBool) encBool by fun_prop)
    refine ⟨p, _, hV', ?_⟩
    intro ⟨I, k⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Bool.and_eq_true, hmem (I, k)]
    constructor
    · rintro ⟨⟨w, hwl, hVw⟩, hrest⟩
      have hI : I.IsWellFormed := ((hmem (I, k)).mpr ⟨w, hwl, hVw⟩).1
      exact ⟨w, hwl, (bankruptcyMinDAGRestrictionBool_eq_true_iff hI).mpr hrest, hVw⟩
    · rintro ⟨w, hwl, hbool, hVw⟩
      have hbm : (I, k) ∈ BankruptcyMinimization variant := (hmem (I, k)).mpr ⟨w, hwl, hVw⟩
      exact ⟨⟨w, hwl, hVw⟩, (bankruptcyMinDAGRestrictionBool_eq_true_iff hbm.1).mp hbool⟩
  · -- NP-hardness by reduction from `ThreeSatThreeReg`.
    refine threeSatThreeReg_npHard.trans ⟨thm1Reduction, computableInPolyTime_thm1Reduction, ?_⟩
    intro Φ
    have hval := normalizeCNF3Reg_isValid Φ
    have hrest := thm1RedCore_restriction hval
    simp only [thm1Reduction_eq, Set.mem_inter_iff, Set.mem_ofPred_eq, hrest, and_true]
    exact (normalizeCNF3Reg_mem_iff Φ).symm.trans (thm1RedCore_mem_iff variant hval).symm

/-- Non-vacuity witness for Theorem 1: `thm1Reduction CNF3Reg.satWitness` satisfies all Theorem 1
restrictions and is a yes-instance in all three variants. -/
theorem thm1_nonvacuous_yes (variant : PaymentVariant) :
    thm1Reduction CNF3Reg.satWitness ∈
      BankruptcyMinimization variant ∩ {p | BankruptcyMinDAGRestriction p.1} := by
  have hval := normalizeCNF3Reg_isValid CNF3Reg.satWitness
  refine ⟨?_, thm1RedCore_restriction hval⟩
  rw [thm1Reduction_eq, thm1RedCore_mem_iff variant hval, normalizeCNF3Reg_mem_iff]
  exact ⟨CNF3Reg.satWitness_isValid, CNF3Reg.satWitness_satisfiable⟩

/-- Non-vacuity witness for Theorem 1: `thm1Reduction CNF3Reg.unsatWitness` satisfies all Theorem 1
restrictions and is a no-instance in all three variants. -/
theorem thm1_nonvacuous_no (variant : PaymentVariant) :
    BankruptcyMinDAGRestriction (thm1Reduction CNF3Reg.unsatWitness).1 ∧
      thm1Reduction CNF3Reg.unsatWitness ∉ BankruptcyMinimization variant := by
  have hval := normalizeCNF3Reg_isValid CNF3Reg.unsatWitness
  refine ⟨thm1RedCore_restriction hval, ?_⟩
  rw [thm1Reduction_eq, thm1RedCore_mem_iff variant hval, normalizeCNF3Reg_mem_iff]
  intro h
  exact CNF3Reg.unsatWitness_not_satisfiable h.2

end Papers.arxiv_2403_02198
