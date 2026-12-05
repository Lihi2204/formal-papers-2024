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

public import Papers.arxiv_2403_02198.BankruptcyMinConstFlow

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Theorem 2 (PP & FP) Branch Potential Bounds

Proves `thm2_branch_potential_bounds`, giving the algebraic flow-potential bounds on each branch
of the Figure 6 reduction for **Theorem 2** (`thm:bankminconstant`, `tcs_idm.tex:743-1030`).
-/

public section

namespace Papers.arxiv_2403_02198

private lemma thm2_hm127_bounds {ds : List ℕ} {variant : PaymentVariant} {σ : Schedule}
    (h2 : 2 ≤ ds.length) (hval : (thm2PPFPRedCore ds).1.IsValidSchedule variant σ)
    {base off : ℕ} (hbo : (base = 5 ∧ off = 0) ∨ (base = 18 ∧ off = 5))
    (hnb12 : ¬ (thm2PPFPRedCore ds).1.IsBankrupt σ (base + 8)) :
    let I := (thm2PPFPRedCore ds).1
    let n := ds.length
    let T := 10 * n + 7
    (∀ t, 1 ≤ t → t ≤ T → (∀ i < n, t ≠ 10 * (i + 1) + off + 1) →
      pairFlow I σ (base + 8) (base + 3) t = 0) ∧
    (∀ i < n, pairFlow I σ (base + 8) (base + 3) (10 * (i + 1) + off + 1) ≤ 1) := by
  intro I n T
  have hlife : I.lifetime = T := thm2PPFPRedCore_lifetime h2
  have hm127_char : ∀ d ∈ I.debts, d.debtor = base + 8 → d.creditor = base + 3 →
      ∃ j < n, d.start = 10 * (j + 1) + off + 1 ∧ d.deadline = 10 * (j + 1) + off + 1 ∧
        d.amount = 1 := by
    intro d hd hd1 hd2
    simp only [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hd
    rcases hd with (((hr | ⟨j, hj, hm⟩) | ((hr | ⟨j, hj, hm⟩) | (rfl | rfl))) |
      ((hr | ⟨j, hj, hm⟩) | (rfl | rfl))) <;> rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first
      | (rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp only at hd1 hd2 <;> omega)
      | (rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp only at hd1 hd2 <;> first | omega | exact ⟨j, hj, rfl, rfl, rfl⟩)
      | (dsimp only at hd1 hd2; omega)
  have hm127_zero : ∀ t, 1 ≤ t → t ≤ T → (∀ i < n, t ≠ 10 * (i + 1) + off + 1) →
      pairFlow I σ (base + 8) (base + 3) t = 0 := by
    intro t ht1 htT hne
    dsimp only [pairFlow_eq]
    apply Finset.sum_eq_zero; intro e _
    split_ifs with hdb
    · obtain ⟨hd1, hd2⟩ := hdb
      have hex := hm127_char I.debts[e] (List.getElem_mem e.2) hd1 hd2
      obtain ⟨j, hj, hst, hdl, hamt⟩ := hex
      set tj := 10 * (j + 1) + off + 1
      have htj_T : tj ≤ T := by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      by_cases hlt : t < tj
      · exact hval.2.2.2.1 e t ht1 (by rw [hst]; exact hlt)
      · have hgt : tj < t := by have := hne j hj; omega
        have hpaid_ge : (1 : ℚ) ≤ IDMInstance.paidBy σ e.1 tj := by
          by_contra hlt1; push Not at hlt1
          exact hnb12 ⟨tj, e, hd1, by rw [hdl], by rw [hlife]; exact htj_T,
            by rw [hamt]; simpa using hlt1⟩
        have htot_le := hval.2.2.1 e
        rw [hamt] at htot_le
        have hsub : insert t (Finset.Icc 1 tj) ⊆ Finset.Icc 1 I.lifetime := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_Icc] at hx ⊢
          rcases hx with rfl | ⟨h1, h2⟩ <;> rw [hlife] <;> omega
        have hnm : t ∉ Finset.Icc 1 tj := by simp; omega
        have hsum_le : σ e.1 t + IDMInstance.paidBy σ e.1 tj ≤ I.totalPaid σ e := by
          dsimp only [IDMInstance.totalPaid_eq, IDMInstance.paidBy_eq]
          rw [← Finset.sum_insert hnm]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun τ hτ _ =>
            hval.1.nonneg e (Finset.mem_Icc.mp hτ).1 (Finset.mem_Icc.mp hτ).2
        have hnn := hval.1.nonneg e ht1 (by rw [hlife]; exact htT)
        norm_num at htot_le; linarith
    · rfl
  have hm127_at : ∀ i < n, pairFlow I σ (base + 8) (base + 3) (10 * (i + 1) + off + 1) ≤ 1 := by
    intro i hi
    set t1 := 10 * (i + 1) + off + 1
    have ht1_T : t1 ≤ T := by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    -- Every `m12 → m7` debt with `start ≠ t1` has `σ e t1 = 0`!
    dsimp only [pairFlow_eq]
    calc (∑ e : Fin I.debts.length,
            if I.debts[e].debtor = base + 8 ∧ I.debts[e].creditor = base + 3 then σ e.1 t1 else 0)
        ≤ ∑ e : Fin I.debts.length,
            if I.debts[e].debtor = base + 8 ∧ I.debts[e].creditor = base + 3 ∧
              I.debts[e].start = t1 then (I.debts[e].amount : ℚ) else 0 := by
          apply Finset.sum_le_sum; intro e _
          by_cases hdb : I.debts[e].debtor = base + 8 ∧ I.debts[e].creditor = base + 3
          · obtain ⟨hd1, hd2⟩ := hdb
            by_cases hst : I.debts[e].start = t1
            · simp only [hd1, hd2, hst, and_self, ↓reduceIte]
              have hle : σ e.1 t1 ≤ I.totalPaid σ e := by
                dsimp only [IDMInstance.totalPaid_eq, IDMInstance.paidBy_eq]
                exact Finset.single_le_sum (fun τ hτ => hval.1.nonneg e
                  (Finset.mem_Icc.mp hτ).1 (Finset.mem_Icc.mp hτ).2)
                  (Finset.mem_Icc.mpr ⟨by omega, by rw [hlife]; exact ht1_T⟩)
              exact hle.trans (hval.2.2.1 e)
            · simp only [hd1, hd2, hst, and_false, and_self, ↓reduceIte]
              have hex := hm127_char I.debts[e] (List.getElem_mem e.2) hd1 hd2
              obtain ⟨j, hj, hstj, hdlj, hamtj⟩ := hex
              set tj := 10 * (j + 1) + off + 1
              have htj_T : tj ≤ T := by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
              by_cases hlt : t1 < tj
              · exact le_of_eq (hval.2.2.2.1 e t1 (by omega) (by rw [hstj]; exact hlt))
              · have hgt : tj < t1 := by omega
                have hpaid_ge : (1 : ℚ) ≤ IDMInstance.paidBy σ e.1 tj := by
                  by_contra hlt1; push Not at hlt1
                  exact hnb12 ⟨tj, e, hd1, by rw [hdlj], by rw [hlife]; exact htj_T,
                    by rw [hamtj]; simpa using hlt1⟩
                have htot_le := hval.2.2.1 e; rw [hamtj] at htot_le
                have hsub : insert t1 (Finset.Icc 1 tj) ⊆ Finset.Icc 1 I.lifetime := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_Icc] at hx ⊢
                  rcases hx with rfl | ⟨h1, h2⟩ <;> rw [hlife] <;> omega
                have hnm : t1 ∉ Finset.Icc 1 tj := by simp; omega
                have hsum_le : σ e.1 t1 + IDMInstance.paidBy σ e.1 tj ≤ I.totalPaid σ e := by
                  dsimp only [IDMInstance.totalPaid_eq, IDMInstance.paidBy_eq]
                  rw [← Finset.sum_insert hnm]
                  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun τ hτ _ =>
                    hval.1.nonneg e (Finset.mem_Icc.mp hτ).1 (Finset.mem_Icc.mp hτ).2
                norm_num at htot_le; linarith
          · by_cases h1 : I.debts[e].debtor = base + 8
            · have h2 : I.debts[e].creditor ≠ base + 3 := fun h => hdb ⟨h1, h⟩
              simp only [Fin.getElem_fin] at h1 h2
              simp [h1, h2]
            · simp only [Fin.getElem_fin] at h1
              simp [h1]
      _ = 1 := by
          rw [fin_debts_sum_eq_list_sum I (fun d =>
            if d.debtor = base + 8 ∧ d.creditor = base + 3 ∧ d.start = t1
            then (d.amount : ℚ) else 0)]
          simp only [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, List.map_append, List.sum_append,
            list_sum_flatMap_Q]
          have hrange_one : ∀ (c : ℕ),
              ((List.range n).map fun j =>
                if 10 * (j + 1) + c + 1 = 10 * (i + 1) + c + 1 then (1 : ℚ) else 0).sum = 1 := by
            intro c
            have hsum_r : ∀ (k : ℕ) (g : ℕ → ℚ),
                ((List.range k).map g).sum = ∑ j ∈ Finset.range k, g j := by
              intro k g; induction k with
              | zero => simp
              | succ k ih =>
                rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                  List.sum_singleton, ih, Finset.sum_range_succ]
            rw [hsum_r, Finset.sum_eq_single i]
            · simp
            · intro j _ hne; simp [hne]
            · intro hnm; exact absurd (Finset.mem_range.mpr hi) hnm
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              Nat.reduceEqDiff, true_and, false_and, ↓reduceIte, zero_add, add_zero, t1]
            simpa using hrange_one 0
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              Nat.reduceEqDiff, true_and, false_and, ↓reduceIte, zero_add, add_zero, t1]
            simpa using hrange_one 5
  exact ⟨hm127_zero, hm127_at⟩

private lemma thm2_branch_partB {ds : List ℕ} {variant : PaymentVariant} {σ : Schedule}
    (h2 : 2 ≤ ds.length) (hvar : variant = .PP ∨ variant = .FP)
    (hval : (thm2PPFPRedCore ds).1.IsValidSchedule variant σ)
    {base off : ℕ} (hbo : (base = 5 ∧ off = 0) ∨ (base = 18 ∧ off = 5))
    (hnb12 : ¬ (thm2PPFPRedCore ds).1.IsBankrupt σ (base + 8))
    (hR0 : let I := (thm2PPFPRedCore ds).1
      I.cash σ (base + 3) 0 + I.cash σ (base + 12) 0 +
        (∑ τ ∈ Finset.Icc 1 0, pairFlow I σ (base + 12) 31 τ) = 0)
    (hRT_ge : let I := (thm2PPFPRedCore ds).1; let T := 10 * ds.length + 7
      (ds.sum : ℚ) ≤ I.cash σ (base + 3) T + I.cash σ (base + 12) T +
        ∑ τ ∈ Finset.Icc 1 T, pairFlow I σ (base + 12) 31 τ)
    (hm67_zero : ∀ t, 1 ≤ t → t ≤ 10 * ds.length + 7 →
      (∀ i < ds.length, t ≠ 10 * (i + 1) + off) →
      pairFlow (thm2PPFPRedCore ds).1 σ (base + 2) (base + 3) t = 0)
    (hm1112_zero : ∀ t, 1 ≤ t → t ≤ 10 * ds.length + 7 →
      (∀ i < ds.length, t ≠ 10 * (i + 1) + off + 1) →
      pairFlow (thm2PPFPRedCore ds).1 σ (base + 7) (base + 8) t = 0)
    (hm1516_zero : ∀ t, 1 ≤ t → t ≤ 10 * ds.length + 7 →
      (∀ i < ds.length, t ≠ 10 * (i + 1) + off + 2) →
      pairFlow (thm2PPFPRedCore ds).1 σ (base + 11) (base + 12) t = 0)
    (hloop_eq : ∀ t, 1 ≤ t → t ≤ 10 * ds.length + 7 →
      pairFlow (thm2PPFPRedCore ds).1 σ (base + 7) (base + 8) t +
        pairFlow (thm2PPFPRedCore ds).1 σ (base + 4) 1 t =
        pairFlow (thm2PPFPRedCore ds).1 σ (base + 3) (base + 4) t)
    (hout_eq : ∀ t, 1 ≤ t → t ≤ 10 * ds.length + 7 →
      pairFlow (thm2PPFPRedCore ds).1 σ (base + 11) (base + 12) t +
        pairFlow (thm2PPFPRedCore ds).1 σ (base + 9) 1 t =
        pairFlow (thm2PPFPRedCore ds).1 σ (base + 3) (base + 9) t)
    (hm7_step : ∀ t, 1 ≤ t → t ≤ 10 * ds.length + 7 →
      (thm2PPFPRedCore ds).1.cash σ (base + 3) t -
        (thm2PPFPRedCore ds).1.cash σ (base + 3) (t - 1) =
        pairFlow (thm2PPFPRedCore ds).1 σ (base + 2) (base + 3) t +
        pairFlow (thm2PPFPRedCore ds).1 σ (base + 8) (base + 3) t -
        pairFlow (thm2PPFPRedCore ds).1 σ (base + 3) (base + 4) t -
        pairFlow (thm2PPFPRedCore ds).1 σ (base + 3) (base + 9) t)
    (hR_step : ∀ t, 1 ≤ t → t ≤ 10 * ds.length + 7 →
      let I := (thm2PPFPRedCore ds).1
      (I.cash σ (base + 3) t + I.cash σ (base + 12) t +
        ∑ τ ∈ Finset.Icc 1 t, pairFlow I σ (base + 12) 31 τ) -
      (I.cash σ (base + 3) (t - 1) + I.cash σ (base + 12) (t - 1) +
        ∑ τ ∈ Finset.Icc 1 (t - 1), pairFlow I σ (base + 12) 31 τ) =
        pairFlow I σ (base + 2) (base + 3) t + pairFlow I σ (base + 8) (base + 3) t -
        pairFlow I σ (base + 3) (base + 4) t - pairFlow I σ (base + 9) 1 t)
    (hRc12_step : ∀ t, 1 ≤ t → t ≤ 10 * ds.length + 7 →
      let I := (thm2PPFPRedCore ds).1
      ((I.cash σ (base + 3) t + I.cash σ (base + 12) t +
        ∑ τ ∈ Finset.Icc 1 t, pairFlow I σ (base + 12) 31 τ) + I.cash σ (base + 8) t) -
      ((I.cash σ (base + 3) (t - 1) + I.cash σ (base + 12) (t - 1) +
        ∑ τ ∈ Finset.Icc 1 (t - 1), pairFlow I σ (base + 12) 31 τ) + I.cash σ (base + 8) (t - 1)) =
        pairFlow I σ (base + 2) (base + 3) t - pairFlow I σ (base + 4) 1 t -
        pairFlow I σ (base + 9) 1 t)
    (hsum_f : (∑ τ ∈ Finset.Icc 1 (10 * ds.length + 7),
        pairFlow (thm2PPFPRedCore ds).1 σ (base + 2) (base + 3) τ) =
      ∑ i : Fin ds.length,
        pairFlow (thm2PPFPRedCore ds).1 σ (base + 2) (base + 3) (10 * (i.1 + 1) + off)) :
    let I := (thm2PPFPRedCore ds).1
    let n := ds.length
    let f : Fin n → ℚ := fun i => pairFlow I σ (base + 2) (base + 3) (10 * (i.1 + 1) + off)
    (ds.sum : ℚ) ≤ (∑ i : Fin n, f i) ∧
    (ds.sum : ℚ) + (∑ i : Fin n, min (1 : ℚ) (f i)) ≤
      ((n / 2 : ℕ) : ℚ) + ∑ i : Fin n, f i := by
  intro I n f
  let T := 10 * n + 7
  let K := ds.sum
  let h := n / 2
  let R : ℕ → ℚ := fun t =>
    I.cash σ (base + 3) t + I.cash σ (base + 12) t +
      ∑ τ ∈ Finset.Icc 1 t, pairFlow I σ (base + 12) 31 τ
  have hlife : I.lifetime = T := thm2PPFPRedCore_lifetime h2
  have hvalI : I.IsValidSchedule variant σ := hval
  obtain ⟨hm127_zero, hm127_at⟩ := thm2_hm127_bounds h2 hval hbo hnb12
  have hkeyA : ∀ i : Fin n,
      R (10 * (i.1 + 1) + off + 1) - R (10 * (i.1 + 1) + off - 1) ≤ f i := by
    intro i
    set t0 := 10 * (i.1 + 1) + off
    have ht0_1 : 1 ≤ t0 := by omega
    have ht0_T : t0 + 1 ≤ T := by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hst0 := hR_step t0 ht0_1 (by omega)
    have hst1 := hR_step (t0 + 1) (by omega) ht0_T
    have hz12_0 := hm127_zero t0 ht0_1 (by omega) (fun j _ => by omega)
    have hz67_1 := hm67_zero (t0 + 1) (by omega) ht0_T (fun j _ => by omega)
    have h12_1 := hm127_at i.1 i.2
    have hnn13_0 := pairFlow_nonneg hval (base + 9) 1 t0 ht0_1 (by rw [hlife]; omega)
    have hnn13_1 :=
      pairFlow_nonneg hval (base + 9) 1 (t0 + 1) (by omega) (by rw [hlife]; exact ht0_T)
    have hnn78_1 := pairFlow_nonneg hval (base + 3) (base + 4) (t0 + 1) (by omega)
      (by rw [hlife]; exact ht0_T)
    have hdiff : R (t0 + 1) - R (t0 - 1) =
        f i + pairFlow I σ (base + 8) (base + 3) (t0 + 1) -
        pairFlow I σ (base + 3) (base + 4) t0 - pairFlow I σ (base + 9) 1 t0 -
        pairFlow I σ (base + 3) (base + 4) (t0 + 1) - pairFlow I σ (base + 9) 1 (t0 + 1) := by
      dsimp only [R, f, t0] at *; simp only [Nat.add_sub_cancel] at hst1; linarith
    by_cases hw : (1 : ℚ) ≤ pairFlow I σ (base + 3) (base + 4) t0 +
        pairFlow I σ (base + 3) (base + 4) (t0 + 1)
    · linarith
    · push Not at hw
      have hd_mem : (⟨base + 3, base + 4, 1, t0, t0⟩ : Debt) ∈ I.debts := by
        rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, List.mem_append, List.mem_flatMap,
            List.mem_range, List.mem_cons]
          left; right; left; right; exact ⟨i.1, i.2, Or.inr (Or.inr (Or.inl rfl))⟩
        · simp only [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, List.mem_append, List.mem_flatMap,
            List.mem_range, List.mem_cons]
          right; left; right; exact ⟨i.1, i.2, Or.inr (Or.inr (Or.inl rfl))⟩
      obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp hd_mem
      have hzero_prev : ∀ τ ∈ Finset.Icc 1 (t0 - 1), σ idx τ = 0 := fun τ hτ =>
        hvalI.2.2.2.1 ⟨idx, hlt⟩ τ (Finset.mem_Icc.mp hτ).1
          (by rw [Fin.getElem_fin, heq]; dsimp only; have := (Finset.mem_Icc.mp hτ).2; omega)
      have hle_pf : ∀ τ, 1 ≤ τ → τ ≤ T → σ idx τ ≤ pairFlow I σ (base + 3) (base + 4) τ := by
        intro τ h1 hT
        let e0 : Fin I.debts.length := ⟨idx, hlt⟩
        have h1' : σ idx τ = if I.debts[e0].debtor = base + 3 ∧
            I.debts[e0].creditor = base + 4 then σ e0.1 τ else 0 := by
          simp only [e0, Fin.getElem_fin, heq, and_self, ↓reduceIte]
        rw [h1']
        exact Finset.single_le_sum (f := fun e' : Fin I.debts.length =>
          if I.debts[e'].debtor = base + 3 ∧ I.debts[e'].creditor = base + 4 then σ e'.1 τ else 0)
          (fun e' _ => by
            split_ifs
            · exact hvalI.1.nonneg e' h1 (by rw [hlife]; exact hT)
            · exact le_rfl) (Finset.mem_univ e0)
      have hp0 : IDMInstance.paidBy σ idx t0 < (I.debts[idx].amount : ℚ) := by
        dsimp only [IDMInstance.paidBy_eq]
        have hsp : Finset.Icc 1 t0 = insert t0 (Finset.Icc 1 (t0 - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp; omega), Finset.sum_eq_zero hzero_prev, add_zero, heq]
        dsimp only; norm_num
        have := hle_pf t0 ht0_1 (by omega)
        linarith
      have hp1 : IDMInstance.paidBy σ idx (t0 + 1) < (I.debts[idx].amount : ℚ) := by
        dsimp only [IDMInstance.paidBy_eq]
        have hsp1 : Finset.Icc 1 (t0 + 1) = insert (t0 + 1) (Finset.Icc 1 t0) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hsp0 : Finset.Icc 1 t0 = insert t0 (Finset.Icc 1 (t0 - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp1, Finset.sum_insert (by simp), hsp0, Finset.sum_insert (by simp; omega),
          Finset.sum_eq_zero hzero_prev, add_zero, heq]
        dsimp only; norm_num
        have h0 := hle_pf t0 ht0_1 (by omega)
        have h1 := hle_pf (t0 + 1) (by omega) ht0_T
        linarith
      have hdeb_e : I.debts[(⟨idx, hlt⟩ : Fin I.debts.length)].debtor = base + 3 := by
        rw [Fin.getElem_fin, heq]
      have hdl_e0 : I.debts[(⟨idx, hlt⟩ : Fin I.debts.length)].deadline ≤ t0 := by
        rw [Fin.getElem_fin, heq]
      have hdl_e1 : I.debts[(⟨idx, hlt⟩ : Fin I.debts.length)].deadline ≤ t0 + 1 := by
        rw [Fin.getElem_fin, heq]; dsimp only; omega
      have hlt_v : base + 3 < I.numNodes := by
        change base + 3 < 32; rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hc0 : I.cash σ (base + 3) t0 = 0 :=
        cash_eq_zero_of_overdue_pp_fp (I := I) (e := ⟨idx, hlt⟩) hvar hvalI hlt_v ht0_1
          (by rw [hlife]; omega) hdeb_e hdl_e0 (by rwa [Fin.getElem_fin])
      have hc1 : I.cash σ (base + 3) (t0 + 1) = 0 :=
        cash_eq_zero_of_overdue_pp_fp (I := I) (e := ⟨idx, hlt⟩) hvar hvalI hlt_v (by omega)
          (by rw [hlife]; exact ht0_T) hdeb_e hdl_e1 (by rwa [Fin.getElem_fin])
      have hm7s1 := hm7_step (t0 + 1) (by omega) ht0_T
      change I.cash σ (base + 3) (t0 + 1) - I.cash σ (base + 3) (t0 + 1 - 1) = _ at hm7s1
      simp only [Nat.add_sub_cancel, hc0, hc1, hz67_1] at hm7s1
      have h1516_1 := hm1516_zero (t0 + 1) (by omega) ht0_T (fun j _ => by omega)
      have hout1 := hout_eq (t0 + 1) (by omega) ht0_T
      have hnn78_0 := pairFlow_nonneg hval (base + 3) (base + 4) t0 ht0_1 (by rw [hlife]; omega)
      linarith
  have hR_le_f : R T ≤ ∑ i : Fin n, f i := by
    have hmon : ∀ a b, a ≤ b → b ≤ T →
        (∀ t, a < t → t ≤ b → ∀ i < n, t ≠ 10 * (i + 1) + off ∧ t ≠ 10 * (i + 1) + off + 1) →
        R b ≤ R a := by
      intro a b hab hbT hclean
      induction b with
      | zero => rw [show a = 0 by omega]
      | succ b ih =>
        by_cases hab' : a = b + 1
        · subst hab'; exact le_rfl
        · have hih := ih (by omega) (by omega) (fun t h1 h2 => hclean t h1 (by omega))
          have hst := hR_step (b + 1) (by omega) hbT
          have hz67 := hm67_zero (b + 1) (by omega) hbT (fun i hi => (hclean (b +
            1) (by omega) le_rfl i hi).1)
          have hz12 := hm127_zero (b + 1) (by omega) hbT (fun i hi => (hclean (b +
            1) (by omega) le_rfl i hi).2)
          have hnn78 := pairFlow_nonneg hval (base + 3) (base + 4) (b + 1) (by omega)
            (by rw [hlife]; exact hbT)
          have hnn13 := pairFlow_nonneg hval (base + 9) 1 (b + 1) (by omega)
            (by rw [hlife]; exact hbT)
          dsimp only [R] at *; simp only [Nat.add_sub_cancel] at hst
          linarith
    have hind : ∀ k ≤ n,
        R (10 * k + off + 1) ≤ ∑ i : Fin n, if i.1 < k then f i else 0 := by
      intro k hk
      induction k with
      | zero =>
        have h0 : R (off + 1) ≤ R 0 := hmon 0 (off + 1) (by omega)
          (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
          (fun t h1 h2 i _ => by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
        have h0' : R (off + 1) ≤ 0 := by dsimp only [R] at h0; rw [hR0] at h0; exact h0
        simpa using h0'
      | succ k ih =>
        have hih := ih (by omega)
        have hgap : R (10 * (k + 1) + off - 1) ≤ R (10 * k + off + 1) :=
          hmon (10 * k + off + 1) (10 * (k + 1) + off - 1) (by omega)
            (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
            (fun t h1 h2 i _ => by omega)
        have hstep := hkeyA ⟨k, hk⟩
        have hsum_succ : (∑ i : Fin n, if i.1 < k + 1 then f i else 0) =
            (∑ i : Fin n, if i.1 < k then f i else 0) + f ⟨k, hk⟩ := by
          have h1 : f ⟨k, hk⟩ = ∑ i : Fin n, if i = ⟨k, hk⟩ then f i else 0 := by simp
          rw [h1, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _
          by_cases hlt : i.1 < k
          · have hne : i ≠ ⟨k, hk⟩ := fun he => by
              have := congrArg Fin.val he; dsimp only at this; omega
            simp [hlt, show i.1 < k + 1 by omega, hne]
          · by_cases heq : i.1 = k
            · have hie : i = ⟨k, hk⟩ := Fin.ext heq
              simp [hie]
            · have hne : i ≠ ⟨k, hk⟩ := fun he => heq (congrArg Fin.val he)
              simp [hlt, show ¬ i.1 < k + 1 by omega, hne]
        linarith
    have htail : R T ≤ R (10 * n + off + 1) :=
      hmon (10 * n + off + 1) T (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega) le_rfl
        (fun t h1 h2 i hi => by omega)
    have hn := hind n le_rfl
    have hfull : (∑ i : Fin n, if i.1 < n then f i else 0) = ∑ i : Fin n, f i :=
      Finset.sum_congr rfl fun i _ => by simp [i.2]
    linarith
  have hkeyB : ∀ i : Fin n,
      min (1 : ℚ) (f i) ≤
        pairFlow I σ (base + 4) 1 (10 * (i.1 + 1) + off) +
        pairFlow I σ (base + 9) 1 (10 * (i.1 + 1) + off) := by
    intro i
    set t0 := 10 * (i.1 + 1) + off
    have ht0_1 : 1 ≤ t0 := by omega
    have ht0_T : t0 ≤ T := by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hz1112 := hm1112_zero t0 ht0_1 ht0_T (fun j _ => by omega)
    have hz1516 := hm1516_zero t0 ht0_1 ht0_T (fun j _ => by omega)
    have hl := hloop_eq t0 ht0_1 ht0_T
    have ho := hout_eq t0 ht0_1 ht0_T
    have hnn13 := pairFlow_nonneg hval (base + 9) 1 t0 ht0_1 (by rw [hlife]; exact ht0_T)
    by_cases hw : (1 : ℚ) ≤ pairFlow I σ (base + 3) (base + 4) t0
    · have : min (1 : ℚ) (f i) ≤ 1 := min_le_left _ _
      linarith
    · push Not at hw
      have hd_mem : (⟨base + 3, base + 4, 1, t0, t0⟩ : Debt) ∈ I.debts := by
        rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, List.mem_append, List.mem_flatMap,
            List.mem_range, List.mem_cons]
          left; right; left; right; exact ⟨i.1, i.2, Or.inr (Or.inr (Or.inl rfl))⟩
        · simp only [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, List.mem_append, List.mem_flatMap,
            List.mem_range, List.mem_cons]
          right; left; right; exact ⟨i.1, i.2, Or.inr (Or.inr (Or.inl rfl))⟩
      obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp hd_mem
      have hzero_prev : ∀ τ ∈ Finset.Icc 1 (t0 - 1), σ idx τ = 0 := fun τ hτ =>
        hvalI.2.2.2.1 ⟨idx, hlt⟩ τ (Finset.mem_Icc.mp hτ).1
          (by rw [Fin.getElem_fin, heq]; dsimp only; have := (Finset.mem_Icc.mp hτ).2; omega)
      have hle_pf : σ idx t0 ≤ pairFlow I σ (base + 3) (base + 4) t0 := by
        let e0 : Fin I.debts.length := ⟨idx, hlt⟩
        have h1' : σ idx t0 = if I.debts[e0].debtor = base + 3 ∧
            I.debts[e0].creditor = base + 4 then σ e0.1 t0 else 0 := by
          simp only [e0, Fin.getElem_fin, heq, and_self, ↓reduceIte]
        rw [h1']
        exact Finset.single_le_sum (f := fun e' : Fin I.debts.length =>
          if I.debts[e'].debtor = base + 3 ∧
            I.debts[e'].creditor = base + 4 then σ e'.1 t0 else 0)
          (fun e' _ => by
            split_ifs
            · exact hvalI.1.nonneg e' ht0_1 (by rw [hlife]; exact ht0_T)
            · exact le_rfl) (Finset.mem_univ e0)
      have hp0 : IDMInstance.paidBy σ idx t0 < (I.debts[idx].amount : ℚ) := by
        dsimp only [IDMInstance.paidBy_eq]
        have hsp : Finset.Icc 1 t0 = insert t0 (Finset.Icc 1 (t0 - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp; omega), Finset.sum_eq_zero hzero_prev, add_zero, heq]
        dsimp only; norm_num; linarith
      have hdeb_e : I.debts[(⟨idx, hlt⟩ : Fin I.debts.length)].debtor = base + 3 := by
        rw [Fin.getElem_fin, heq]
      have hdl_e0 : I.debts[(⟨idx, hlt⟩ : Fin I.debts.length)].deadline ≤ t0 := by
        rw [Fin.getElem_fin, heq]
      have hlt_v : base + 3 < I.numNodes := by
        change base + 3 < 32; rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hc0 : I.cash σ (base + 3) t0 = 0 :=
        cash_eq_zero_of_overdue_pp_fp (I := I) (e := ⟨idx, hlt⟩) hvar hvalI hlt_v ht0_1
          (by rw [hlife]; omega) hdeb_e hdl_e0 (by rwa [Fin.getElem_fin])
      have hcprev : 0 ≤ I.cash σ (base + 3) (t0 - 1) :=
        hvalI.2.1 (base + 3) hlt_v (t0 - 1) (by rw [hlife]; omega)
      have hm7s := hm7_step t0 ht0_1 ht0_T
      have hnn12 := pairFlow_nonneg hval (base + 8) (base + 3) t0 ht0_1 (by rw [hlife]; exact ht0_T)
      have hmin_le : min (1 : ℚ) (f i) ≤ f i := min_le_right _ _
      dsimp only [f, t0] at *; linarith
  have htele : (R T + I.cash σ (base + 8) T) - (R 0 + I.cash σ (base + 8) 0) =
      ∑ τ ∈ Finset.Icc 1 T,
        (pairFlow I σ (base + 2) (base + 3) τ - pairFlow I σ (base + 4) 1 τ -
         pairFlow I σ (base + 9) 1 τ) := by
    have hsum_t : ∀ k ≤ T,
        (R k + I.cash σ (base + 8) k) - (R 0 + I.cash σ (base + 8) 0) =
          ∑ τ ∈ Finset.Icc 1 k,
            (pairFlow I σ (base + 2) (base + 3) τ - pairFlow I σ (base + 4) 1 τ -
             pairFlow I σ (base + 9) 1 τ) := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp), ← ih (by omega)]
        have hst := hRc12_step (k + 1) (by omega) hk
        dsimp only [R] at *; simp only [Nat.add_sub_cancel] at hst; linarith
    exact hsum_t T le_rfl
  have hsum_loss : (∑ i : Fin n, min (1 : ℚ) (f i)) ≤
      (∑ τ ∈ Finset.Icc 1 T, pairFlow I σ (base + 4) 1 τ) +
      (∑ τ ∈ Finset.Icc 1 T, pairFlow I σ (base + 9) 1 τ) := by
    rw [← Finset.sum_add_distrib]
    let emb : Fin n ↪ ℕ := ⟨fun i => 10 * (i.1 + 1) + off, fun i j hij => Fin.ext (by
      dsimp only at hij; omega)⟩
    have hsub : Finset.univ.map emb ⊆ Finset.Icc 1 T := by
      intro x hx; rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
      rw [Finset.mem_Icc]; change 1 ≤ 10 * (i.1 + 1) + off ∧ 10 * (i.1 + 1) + off ≤ T
      rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hmap_eq : (∑ i : Fin n, (pairFlow I σ (base + 4) 1 (10 * (i.1 + 1) + off) +
          pairFlow I σ (base + 9) 1 (10 * (i.1 + 1) + off))) =
        ∑ τ ∈ Finset.univ.map emb,
          (pairFlow I σ (base + 4) 1 τ + pairFlow I σ (base + 9) 1 τ) := by
      rw [Finset.sum_map]; rfl
    calc (∑ i : Fin n, min (1 : ℚ) (f i))
        ≤ ∑ i : Fin n, (pairFlow I σ (base + 4) 1 (10 * (i.1 + 1) + off) +
            pairFlow I σ (base + 9) 1 (10 * (i.1 + 1) + off)) :=
          Finset.sum_le_sum fun i _ => hkeyB i
      _ = ∑ τ ∈ Finset.univ.map emb,
            (pairFlow I σ (base + 4) 1 τ + pairFlow I σ (base + 9) 1 τ) := hmap_eq
      _ ≤ ∑ τ ∈ Finset.Icc 1 T,
            (pairFlow I σ (base + 4) 1 τ + pairFlow I σ (base + 9) 1 τ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun τ hτ _ =>
            add_nonneg
              (pairFlow_nonneg hval (base + 4) 1 τ (Finset.mem_Icc.mp hτ).1
                (by rw [hlife]; exact (Finset.mem_Icc.mp hτ).2))
              (pairFlow_nonneg hval (base + 9) 1 τ (Finset.mem_Icc.mp hτ).1
                (by rw [hlife]; exact (Finset.mem_Icc.mp hτ).2))
  have hc12_0 : I.cash σ (base + 8) 0 = (h : ℚ) := by
    have hi12 : I.initAsset (base + 8) = h := by
      rw [thm2PPFPRedCore_initAsset ds _
        (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)]
      rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h, n]
    simp [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq, hi12]
  have hc12_T : 0 ≤ I.cash σ (base + 8) T :=
    hvalI.2.1 (base + 8) (by change _ < 32; rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      T (by rw [hlife])
  have hR0' : R 0 = 0 := hR0
  have hRT' : (K : ℚ) ≤ R T := hRT_ge
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_f, hR0', hc12_0] at htele
  exact ⟨by linarith, by linarith⟩

/-- Main branch potential bounds: given non-bankruptcy of `m5, m9, m10, m14, m16` in branch
`(base, off)`, let `f i := pairFlow I σ (base+2) (base+3) (10*(i+1)+off)`. Then:
1. `K ≤ ∑ i < n, f i` (and if `¬ IsBankrupt m7`, then `K + h ≤ ∑ i < n, f i`);
2. If `¬ IsBankrupt m12`, then `K + ∑ i < n, min 1 (f i) ≤ h + ∑ i < n, f i`. -/
lemma thm2_branch_potential_bounds {ds : List ℕ} {variant : PaymentVariant} {σ : Schedule}
    (h2 : 2 ≤ ds.length) (hev : ds.length % 2 = 0) (hpos : ∀ a ∈ ds, 1 ≤ a)
    (hvar : variant = .PP ∨ variant = .FP)
    (hval : (thm2PPFPRedCore ds).1.IsValidSchedule variant σ)
    {base off : ℕ} (hbo : (base = 5 ∧ off = 0) ∨ (base = 18 ∧ off = 5))
    (hnb5 : ¬ (thm2PPFPRedCore ds).1.IsBankrupt σ (base + 1))
    (hnb9 : ¬ (thm2PPFPRedCore ds).1.IsBankrupt σ (base + 5))
    (hnb10 : ¬ (thm2PPFPRedCore ds).1.IsBankrupt σ (base + 6))
    (hnb14 : ¬ (thm2PPFPRedCore ds).1.IsBankrupt σ (base + 10))
    (hnb16 : ¬ (thm2PPFPRedCore ds).1.IsBankrupt σ (base + 12))
    (hdisj : ¬ (thm2PPFPRedCore ds).1.IsBankrupt σ (base + 3) ∨
             ¬ (thm2PPFPRedCore ds).1.IsBankrupt σ (base + 8)) :
    let f : Fin ds.length → ℚ := fun i =>
      pairFlow (thm2PPFPRedCore ds).1 σ (base + 2) (base + 3) (10 * (i.1 + 1) + off)
    (ds.sum : ℚ) ≤ (∑ i : Fin ds.length, f i) ∧
    (¬ (thm2PPFPRedCore ds).1.IsBankrupt σ (base + 3) →
      (ds.sum : ℚ) + ((ds.length / 2 : ℕ) : ℚ) ≤ ∑ i : Fin ds.length, f i) ∧
    (¬ (thm2PPFPRedCore ds).1.IsBankrupt σ (base + 8) →
      (ds.sum : ℚ) + (∑ i : Fin ds.length, min (1 : ℚ) (f i)) ≤
        ((ds.length / 2 : ℕ) : ℚ) + ∑ i : Fin ds.length, f i) := by
  set I := (thm2PPFPRedCore ds).1
  set n := ds.length
  set K := ds.sum
  set h := n / 2
  set T := 10 * n + 7
  have hlife : I.lifetime = T := thm2PPFPRedCore_lifetime h2
  have hred := thm2PPFPRedCore_red_nodes h2 hev hpos hvar hval
  have harcs := thm2PPFPRedCore_arcs ds
  have hm6_red := hred (base + 2) (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  have hm8_red := hred (base + 4) (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  have hm11_red := hred (base + 7) (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  have hm13_red := hred (base + 9) (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  have hm15_red := hred (base + 11) (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  have hm5_rel := relay_exact_timing hval
    (v := base + 1) (by change _ < 32; rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
    (by rw [thm2PPFPRedCore_initAsset ds _ (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl,
      rfl⟩ <;> omega)]
        rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
    hnb5 (fun t _ => thm2PPFPRedCore_relay_match ds
      (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) t)
  have hm9_rel := relay_exact_timing hval
    (v := base + 5) (by change _ < 32; rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
    (by rw [thm2PPFPRedCore_initAsset ds _ (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl,
      rfl⟩ <;> omega)]
        rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
    hnb9 (fun t _ => thm2PPFPRedCore_relay_match ds
      (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) t)
  have hm10_rel := relay_exact_timing hval
    (v := base + 6) (by change _ < 32; rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
    (by rw [thm2PPFPRedCore_initAsset ds _ (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl,
      rfl⟩ <;> omega)]
        rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
    hnb10 (fun t _ => thm2PPFPRedCore_relay_match ds
      (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) t)
  have hm14_rel := relay_exact_timing hval
    (v := base + 10) (by change _ < 32; rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
    (by rw [thm2PPFPRedCore_initAsset ds _ (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl,
      rfl⟩ <;> omega)]
        rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
    hnb14 (fun t _ => thm2PPFPRedCore_relay_match ds
      (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) t)
  -- Helper: incoming of a relay node vanishes at any time `t` not matching its incoming start
  -- times.
  have hm67_zero : ∀ t, 1 ≤ t → t ≤ T → (∀ i < n, t ≠ 10 * (i + 1) + off) →
      pairFlow I σ (base + 2) (base + 3) t = 0 := by
    intro t ht1 htT hne
    have h6in : I.incoming σ (base + 2) t = I.outgoing σ (base + 1) t := by
      rw [incoming_eq_sum_pairFlow I σ (base + 2) t [base + 1] (by simp)
        (fun d hd hcr => by
          have harc := harcs d hd; rw [hcr] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 7 → p.1 ∈ [6] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 20 → p.1 ∈ [19] by decide) _ harc rfl),
        outgoing_eq_sum_pairFlow I σ (base + 1) t [base + 2] (by simp)
        (fun d hd hdb => by
          have harc := harcs d hd; rw [hdb] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 6 → p.2 ∈ [7] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 19 → p.2 ∈ [20] by decide) _ harc rfl)]; simp
    have h6out : I.outgoing σ (base + 2) t =
        pairFlow I σ (base + 2) base t + pairFlow I σ (base + 2) (base + 3) t := by
      rw [outgoing_eq_sum_pairFlow I σ (base + 2) t [base, base + 3] (by simp)
        (fun d hd hdb => by
          have harc := harcs d hd; rw [hdb] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 7 → p.2 ∈ [5, 8] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 20 → p.2 ∈ [18, 21] by decide) _ harc rfl)]; simp
    have h5in0 : I.incoming σ (base + 1) t = 0 := by
      rw [hm5_rel.2.2 t ht1 (by rw [hlife]; exact htT),
        fin_debts_sum_eq_list_sum I (fun d => if d.creditor = base + 1 ∧
          d.start = t then (d.amount : ℚ) else 0)]
      apply List.sum_eq_zero; intro x hx
      rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
      split_ifs with hc
      · exfalso; obtain ⟨hcr, hst⟩ := hc
        simp only [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hd
        rcases hd with (((hr | ⟨j, hj, hm⟩) | ((hr | ⟨j, hj, hm⟩) | (rfl | rfl))) |
          ((hr | ⟨j, hj, hm⟩) | (rfl | rfl))) <;> rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        all_goals first
          | (rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              dsimp only at hcr hst <;> omega)
          | (rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              dsimp only at hcr hst <;> first | omega | exact hne j hj hst.symm)
          | (dsimp only at hcr hst; omega)
      · rfl
    have heq6 := hm6_red.2.2 t ht1 (by rw [hlife]; exact htT)
    have heq5 := hm5_rel.2.1 t ht1 (by rw [hlife]; exact htT)
    have hnn1 := pairFlow_nonneg hval (base + 2) base t ht1 (by rw [hlife]; exact htT)
    have hnn2 := pairFlow_nonneg hval (base + 2) (base + 3) t ht1 (by rw [hlife]; exact htT)
    linarith
  have hm1112_zero : ∀ t, 1 ≤ t → t ≤ T → (∀ i < n, t ≠ 10 * (i + 1) + off + 1) →
      pairFlow I σ (base + 7) (base + 8) t = 0 := by
    intro t ht1 htT hne
    have h11in : I.incoming σ (base + 7) t = I.outgoing σ (base + 6) t := by
      rw [incoming_eq_sum_pairFlow I σ (base + 7) t [base + 6] (by simp)
        (fun d hd hcr => by
          have harc := harcs d hd; rw [hcr] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 12 → p.1 ∈ [11] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 25 → p.1 ∈ [24] by decide) _ harc rfl),
        outgoing_eq_sum_pairFlow I σ (base + 6) t [base + 7] (by simp)
        (fun d hd hdb => by
          have harc := harcs d hd; rw [hdb] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 11 → p.2 ∈ [12] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 24 → p.2 ∈ [25] by decide) _ harc rfl)]; simp
    have h11out : I.outgoing σ (base + 7) t =
        pairFlow I σ (base + 7) (base + 4) t + pairFlow I σ (base + 7) (base + 8) t := by
      rw [outgoing_eq_sum_pairFlow I σ (base + 7) t [base + 4, base + 8] (by simp)
        (fun d hd hdb => by
          have harc := harcs d hd; rw [hdb] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 12 → p.2 ∈ [9, 13] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 25 → p.2 ∈ [22, 26] by decide) _ harc rfl)]; simp
    have h10in0 : I.incoming σ (base + 6) t = 0 := by
      rw [hm10_rel.2.2 t ht1 (by rw [hlife]; exact htT),
        fin_debts_sum_eq_list_sum I (fun d => if d.creditor = base + 6 ∧
          d.start = t then (d.amount : ℚ) else 0)]
      apply List.sum_eq_zero; intro x hx
      rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
      split_ifs with hc
      · exfalso; obtain ⟨hcr, hst⟩ := hc
        simp only [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hd
        rcases hd with (((hr | ⟨j, hj, hm⟩) | ((hr | ⟨j, hj, hm⟩) | (rfl | rfl))) |
          ((hr | ⟨j, hj, hm⟩) | (rfl | rfl))) <;> rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        all_goals first
          | (rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              dsimp only at hcr hst <;> omega)
          | (rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              dsimp only at hcr hst <;> first | omega | exact hne j hj hst.symm)
          | (dsimp only at hcr hst; omega)
      · rfl
    have heq11 := hm11_red.2.2 t ht1 (by rw [hlife]; exact htT)
    have heq10 := hm10_rel.2.1 t ht1 (by rw [hlife]; exact htT)
    have hnn1 := pairFlow_nonneg hval (base + 7) (base + 4) t ht1 (by rw [hlife]; exact htT)
    have hnn2 := pairFlow_nonneg hval (base + 7) (base + 8) t ht1 (by rw [hlife]; exact htT)
    linarith
  have hm1516_zero : ∀ t, 1 ≤ t → t ≤ T → (∀ i < n, t ≠ 10 * (i + 1) + off + 2) →
      pairFlow I σ (base + 11) (base + 12) t = 0 := by
    intro t ht1 htT hne
    have h15in : I.incoming σ (base + 11) t = I.outgoing σ (base + 10) t := by
      rw [incoming_eq_sum_pairFlow I σ (base + 11) t [base + 10] (by simp)
        (fun d hd hcr => by
          have harc := harcs d hd; rw [hcr] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 16 → p.1 ∈ [15] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 29 → p.1 ∈ [28] by decide) _ harc rfl),
        outgoing_eq_sum_pairFlow I σ (base + 10) t [base + 11] (by simp)
        (fun d hd hdb => by
          have harc := harcs d hd; rw [hdb] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 15 → p.2 ∈ [16] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 28 → p.2 ∈ [29] by decide) _ harc rfl)]; simp
    have h15out : I.outgoing σ (base + 11) t =
        pairFlow I σ (base + 11) (base + 9) t + pairFlow I σ (base + 11) (base + 12) t := by
      rw [outgoing_eq_sum_pairFlow I σ (base + 11) t [base + 9, base + 12] (by simp)
        (fun d hd hdb => by
          have harc := harcs d hd; rw [hdb] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 16 → p.2 ∈ [14, 17] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 29 → p.2 ∈ [27, 30] by decide) _ harc rfl)]; simp
    have h14in0 : I.incoming σ (base + 10) t = 0 := by
      rw [hm14_rel.2.2 t ht1 (by rw [hlife]; exact htT),
        fin_debts_sum_eq_list_sum I (fun d => if d.creditor = base + 10 ∧
          d.start = t then (d.amount : ℚ) else 0)]
      apply List.sum_eq_zero; intro x hx
      rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
      split_ifs with hc
      · exfalso; obtain ⟨hcr, hst⟩ := hc
        simp only [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hd
        rcases hd with (((hr | ⟨j, hj, hm⟩) | ((hr | ⟨j, hj, hm⟩) | (rfl | rfl))) |
          ((hr | ⟨j, hj, hm⟩) | (rfl | rfl))) <;> rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        all_goals first
          | (rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              dsimp only at hcr hst <;> omega)
          | (rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              dsimp only at hcr hst <;> first | omega | exact hne j hj hst.symm)
          | (dsimp only at hcr hst; omega)
      · rfl
    have heq15 := hm15_red.2.2 t ht1 (by rw [hlife]; exact htT)
    have heq14 := hm14_rel.2.1 t ht1 (by rw [hlife]; exact htT)
    have hnn1 := pairFlow_nonneg hval (base + 11) (base + 9) t ht1 (by rw [hlife]; exact htT)
    have hnn2 := pairFlow_nonneg hval (base + 11) (base + 12) t ht1 (by rw [hlife]; exact htT)
    linarith
  -- Stepwise flow conservation on `{m8, m9, m10, m11}` and `{m13, m14, m15}`:
  have hloop_eq : ∀ t, 1 ≤ t → t ≤ T →
      pairFlow I σ (base + 7) (base + 8) t + pairFlow I σ (base + 4) 1 t =
        pairFlow I σ (base + 3) (base + 4) t := by
    intro t ht1 htT
    have h8 := hm8_red.2.2 t ht1 (by rw [hlife]; exact htT)
    have h9 := hm9_rel.2.1 t ht1 (by rw [hlife]; exact htT)
    have h10 := hm10_rel.2.1 t ht1 (by rw [hlife]; exact htT)
    have h11 := hm11_red.2.2 t ht1 (by rw [hlife]; exact htT)
    have h8i : I.incoming σ (base + 4) t =
        pairFlow I σ (base + 3) (base + 4) t + pairFlow I σ (base + 7) (base + 4) t := by
      rw [incoming_eq_sum_pairFlow I σ (base + 4) t [base + 3, base + 7] (by simp)
        (fun d hd hcr => by
          have harc := harcs d hd; rw [hcr] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 9 → p.1 ∈ [8, 12] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 22 → p.1 ∈ [21, 25] by decide) _ harc rfl)]; simp
    have h8o : I.outgoing σ (base + 4) t =
        pairFlow I σ (base + 4) 1 t + pairFlow I σ (base + 4) (base + 5) t := by
      rw [outgoing_eq_sum_pairFlow I σ (base + 4) t [1, base + 5]
        (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
        (fun d hd hdb => by
          have harc := harcs d hd; rw [hdb] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 9 → p.2 ∈ [1, 10] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 22 → p.2 ∈ [1, 23] by decide) _ harc rfl)]; simp
    have h9i : I.incoming σ (base + 5) t = pairFlow I σ (base + 4) (base + 5) t := by
      rw [incoming_eq_sum_pairFlow I σ (base + 5) t [base + 4] (by simp)
        (fun d hd hcr => by
          have harc := harcs d hd; rw [hcr] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 10 → p.1 ∈ [9] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 23 → p.1 ∈ [22] by decide) _ harc rfl)]; simp
    have h9o : I.outgoing σ (base + 5) t = pairFlow I σ (base + 5) (base + 6) t := by
      rw [outgoing_eq_sum_pairFlow I σ (base + 5) t [base + 6] (by simp)
        (fun d hd hdb => by
          have harc := harcs d hd; rw [hdb] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 10 → p.2 ∈ [11] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 23 → p.2 ∈ [24] by decide) _ harc rfl)]; simp
    have h10i : I.incoming σ (base + 6) t = pairFlow I σ (base + 5) (base + 6) t := by
      rw [incoming_eq_sum_pairFlow I σ (base + 6) t [base + 5] (by simp)
        (fun d hd hcr => by
          have harc := harcs d hd; rw [hcr] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 11 → p.1 ∈ [10] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 24 → p.1 ∈ [23] by decide) _ harc rfl)]; simp
    have h10o : I.outgoing σ (base + 6) t = pairFlow I σ (base + 6) (base + 7) t := by
      rw [outgoing_eq_sum_pairFlow I σ (base + 6) t [base + 7] (by simp)
        (fun d hd hdb => by
          have harc := harcs d hd; rw [hdb] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 11 → p.2 ∈ [12] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 24 → p.2 ∈ [25] by decide) _ harc rfl)]; simp
    have h11i : I.incoming σ (base + 7) t = pairFlow I σ (base + 6) (base + 7) t := by
      rw [incoming_eq_sum_pairFlow I σ (base + 7) t [base + 6] (by simp)
        (fun d hd hcr => by
          have harc := harcs d hd; rw [hcr] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 12 → p.1 ∈ [11] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 25 → p.1 ∈ [24] by decide) _ harc rfl)]; simp
    have h11o : I.outgoing σ (base + 7) t =
        pairFlow I σ (base + 7) (base + 4) t + pairFlow I σ (base + 7) (base + 8) t := by
      rw [outgoing_eq_sum_pairFlow I σ (base + 7) t [base + 4, base + 8] (by simp)
        (fun d hd hdb => by
          have harc := harcs d hd; rw [hdb] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 12 → p.2 ∈ [9, 13] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 25 → p.2 ∈ [22, 26] by decide) _ harc rfl)]; simp
    linarith
  have hout_eq : ∀ t, 1 ≤ t → t ≤ T →
      pairFlow I σ (base + 11) (base + 12) t + pairFlow I σ (base + 9) 1 t =
        pairFlow I σ (base + 3) (base + 9) t := by
    intro t ht1 htT
    have h13 := hm13_red.2.2 t ht1 (by rw [hlife]; exact htT)
    have h14 := hm14_rel.2.1 t ht1 (by rw [hlife]; exact htT)
    have h15 := hm15_red.2.2 t ht1 (by rw [hlife]; exact htT)
    have h13i : I.incoming σ (base + 9) t =
        pairFlow I σ (base + 3) (base + 9) t + pairFlow I σ (base + 11) (base + 9) t := by
      rw [incoming_eq_sum_pairFlow I σ (base + 9) t [base + 3, base + 11] (by simp)
        (fun d hd hcr => by
          have harc := harcs d hd; rw [hcr] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 14 → p.1 ∈ [8, 16] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 27 → p.1 ∈ [21, 29] by decide) _ harc rfl)]; simp
    have h13o : I.outgoing σ (base + 9) t =
        pairFlow I σ (base + 9) 1 t + pairFlow I σ (base + 9) (base + 10) t := by
      rw [outgoing_eq_sum_pairFlow I σ (base + 9) t [1, base + 10]
        (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
        (fun d hd hdb => by
          have harc := harcs d hd; rw [hdb] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 14 → p.2 ∈ [1, 15] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 27 → p.2 ∈ [1, 28] by decide) _ harc rfl)]; simp
    have h14i : I.incoming σ (base + 10) t = pairFlow I σ (base + 9) (base + 10) t := by
      rw [incoming_eq_sum_pairFlow I σ (base + 10) t [base + 9] (by simp)
        (fun d hd hcr => by
          have harc := harcs d hd; rw [hcr] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 15 → p.1 ∈ [14] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 28 → p.1 ∈ [27] by decide) _ harc rfl)]; simp
    have h14o : I.outgoing σ (base + 10) t = pairFlow I σ (base + 10) (base + 11) t := by
      rw [outgoing_eq_sum_pairFlow I σ (base + 10) t [base + 11] (by simp)
        (fun d hd hdb => by
          have harc := harcs d hd; rw [hdb] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 15 → p.2 ∈ [16] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 28 → p.2 ∈ [29] by decide) _ harc rfl)]; simp
    have h15i : I.incoming σ (base + 11) t = pairFlow I σ (base + 10) (base + 11) t := by
      rw [incoming_eq_sum_pairFlow I σ (base + 11) t [base + 10] (by simp)
        (fun d hd hcr => by
          have harc := harcs d hd; rw [hcr] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 16 → p.1 ∈ [15] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 29 → p.1 ∈ [28] by decide) _ harc rfl)]; simp
    have h15o : I.outgoing σ (base + 11) t =
        pairFlow I σ (base + 11) (base + 9) t + pairFlow I σ (base + 11) (base + 12) t := by
      rw [outgoing_eq_sum_pairFlow I σ (base + 11) t [base + 9, base + 12] (by simp)
        (fun d hd hdb => by
          have harc := harcs d hd; rw [hdb] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 16 → p.2 ∈ [14, 17] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 29 → p.2 ∈ [27, 30] by decide) _ harc rfl)]; simp
    linarith
  -- Define potential `R(t) := cash(m7, t) + cash(m16, t) + ∑_{τ ≤ t} pairFlow(m16, 31, τ)`
  -- and `c12(t) := cash(m12, t)`.
  let R : ℕ → ℚ := fun t =>
    I.cash σ (base + 3) t + I.cash σ (base + 12) t +
      ∑ τ ∈ Finset.Icc 1 t, pairFlow I σ (base + 12) 31 τ
  let f : Fin n → ℚ := fun i => pairFlow I σ (base + 2) (base + 3) (10 * (i.1 + 1) + off)
  have hR0 : R 0 = 0 := by
    have hi7 : I.initAsset (base + 3) = 0 := by
      rw [thm2PPFPRedCore_initAsset ds _ (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl,
        rfl⟩ <;> omega)]
      rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have hi16 : I.initAsset (base + 12) = 0 := by
      rw [thm2PPFPRedCore_initAsset ds _ (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl,
        rfl⟩ <;> omega)]
      rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    simp [R, IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq, hi7, hi16]
  have hRT_ge : (K : ℚ) ≤ R T := by
    have hc7 := hval.2.1 (base +
      3) (by change _ < 32; rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega) T (by rw [hlife])
    have hc16 := hval.2.1 (base +
      12) (by change _ < 32; rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega) T (by rw [hlife])
    have hpaidK : (K : ℚ) ≤ ∑ τ ∈ Finset.Icc 1 T, pairFlow I σ (base + 12) 31 τ := by
      have hmem : (⟨base + 12, 31, K, T, T⟩ : Debt) ∈ I.debts := by
        rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, K, T, n]
      obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp hmem
      have hge : (K : ℚ) ≤ IDMInstance.paidBy σ idx T := by
        by_contra hltK; push Not at hltK
        exact hnb16 ⟨T, ⟨idx, hlt⟩, by simp [heq], by simp [heq], by rw [hlife],
          by simpa [heq] using hltK⟩
      calc (K : ℚ) ≤ IDMInstance.paidBy σ idx T := hge
        _ ≤ ∑ τ ∈ Finset.Icc 1 T, pairFlow I σ (base + 12) 31 τ := by
          dsimp only [IDMInstance.paidBy_eq, pairFlow_eq]
          apply Finset.sum_le_sum; intro τ hτ
          let e0 : Fin I.debts.length := ⟨idx, hlt⟩
          have h1 : σ idx τ = if I.debts[e0].debtor = base + 12 ∧
              I.debts[e0].creditor = 31 then σ e0.1 τ else 0 := by
            simp only [e0, Fin.getElem_fin, heq, and_self, ↓reduceIte]
          rw [h1]
          exact Finset.single_le_sum (f := fun e' : Fin I.debts.length =>
            if I.debts[e'].debtor = base + 12 ∧ I.debts[e'].creditor = 31 then σ e'.1 τ else 0)
            (fun e' _ => by
              split_ifs
              · exact hval.1.nonneg e' (Finset.mem_Icc.mp hτ).1
                  (by rw [hlife]; exact (Finset.mem_Icc.mp hτ).2)
              · exact le_rfl) (Finset.mem_univ e0)
    dsimp only [R]; dsimp only [IDMInstance.cash_eq] at *; linarith
  -- Stepwise identities for `ΔR(t)` and `Δ(R + cash m12)(t)`:
  have hm7_step : ∀ t, 1 ≤ t → t ≤ T →
      I.cash σ (base + 3) t - I.cash σ (base + 3) (t - 1) =
        pairFlow I σ (base + 2) (base + 3) t + pairFlow I σ (base + 8) (base + 3) t -
        pairFlow I σ (base + 3) (base + 4) t - pairFlow I σ (base + 3) (base + 9) t := by
    intro t ht1 htT
    have h7 := cash_step_eq I σ (base + 3) t ht1
    have h7i : I.incoming σ (base + 3) t =
        pairFlow I σ (base + 2) (base + 3) t + pairFlow I σ (base + 8) (base + 3) t := by
      rw [incoming_eq_sum_pairFlow I σ (base + 3) t [base + 2, base + 8] (by simp)
        (fun d hd hcr => by
          have harc := harcs d hd; rw [hcr] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 8 → p.1 ∈ [7, 13] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 21 → p.1 ∈ [20, 26] by decide) _ harc rfl)]; simp
    have h7o : I.outgoing σ (base + 3) t =
        pairFlow I σ (base + 3) (base + 4) t + pairFlow I σ (base + 3) (base + 9) t := by
      rw [outgoing_eq_sum_pairFlow I σ (base + 3) t [base + 4, base + 9] (by simp)
        (fun d hd hdb => by
          have harc := harcs d hd; rw [hdb] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 8 → p.2 ∈ [9, 14] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 21 → p.2 ∈ [22, 27] by decide) _ harc rfl)]; simp
    linarith
  have hR_step : ∀ t, 1 ≤ t → t ≤ T →
      R t - R (t - 1) =
        pairFlow I σ (base + 2) (base + 3) t + pairFlow I σ (base + 8) (base + 3) t -
        pairFlow I σ (base + 3) (base + 4) t - pairFlow I σ (base + 9) 1 t := by
    intro t ht1 htT
    have h7 := hm7_step t ht1 htT
    have h16 := cash_step_eq I σ (base + 12) t ht1
    have h16i : I.incoming σ (base + 12) t = pairFlow I σ (base + 11) (base + 12) t := by
      rw [incoming_eq_sum_pairFlow I σ (base + 12) t [base + 11] (by simp)
        (fun d hd hcr => by
          have harc := harcs d hd; rw [hcr] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 17 → p.1 ∈ [16] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 30 → p.1 ∈ [29] by decide) _ harc rfl)]; simp
    have h16o : I.outgoing σ (base + 12) t = pairFlow I σ (base + 12) 31 t := by
      rw [outgoing_eq_sum_pairFlow I σ (base + 12) t [31] (by simp)
        (fun d hd hdb => by
          have harc := harcs d hd; rw [hdb] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 17 → p.2 ∈ [31] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 30 → p.2 ∈ [31] by decide) _ harc rfl)]; simp
    have hsp : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum16 : (∑ τ ∈ Finset.Icc 1 t, pairFlow I σ (base + 12) 31 τ) -
        (∑ τ ∈ Finset.Icc 1 (t - 1), pairFlow I σ (base + 12) 31 τ) =
        pairFlow I σ (base + 12) 31 t := by
      rw [hsp, Finset.sum_insert (by simp; omega)]; ring
    have ho := hout_eq t ht1 htT
    dsimp only [R]; dsimp only [IDMInstance.cash_eq] at *; linarith
  have hRc12_step : ∀ t, 1 ≤ t → t ≤ T →
      (R t + I.cash σ (base + 8) t) - (R (t - 1) + I.cash σ (base + 8) (t - 1)) =
        pairFlow I σ (base + 2) (base + 3) t - pairFlow I σ (base + 4) 1 t -
        pairFlow I σ (base + 9) 1 t := by
    intro t ht1 htT
    have hR := hR_step t ht1 htT
    have h12 := cash_step_eq I σ (base + 8) t ht1
    have h12i : I.incoming σ (base + 8) t = pairFlow I σ (base + 7) (base + 8) t := by
      rw [incoming_eq_sum_pairFlow I σ (base + 8) t [base + 7] (by simp)
        (fun d hd hcr => by
          have harc := harcs d hd; rw [hcr] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 13 → p.1 ∈ [12] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.2 = 26 → p.1 ∈ [25] by decide) _ harc rfl)]; simp
    have h12o : I.outgoing σ (base + 8) t = pairFlow I σ (base + 8) (base + 3) t := by
      rw [outgoing_eq_sum_pairFlow I σ (base + 8) t [base + 3] (by simp)
        (fun d hd hdb => by
          have harc := harcs d hd; rw [hdb] at harc
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 13 → p.2 ∈ [8] by decide) _ harc rfl
          · exact (show ∀ p ∈ thm2Digraph, p.1 = 26 → p.2 ∈ [21] by decide) _ harc rfl)]; simp
    have hl := hloop_eq t ht1 htT
    linarith
  -- Sum of `pairFlow(m6, m7, τ)` over `[1, T]` equals `∑ i, f i`!
  have hsum_f : (∑ τ ∈ Finset.Icc 1 T, pairFlow I σ (base + 2) (base + 3) τ) =
    ∑ i : Fin n, f i := by
    let emb : Fin n ↪ ℕ := ⟨fun i => 10 * (i.1 + 1) + off, fun i j hij => Fin.ext (by
      dsimp only at hij; omega)⟩
    have hsub : Finset.univ.map emb ⊆ Finset.Icc 1 T := by
      intro x hx; rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
      rw [Finset.mem_Icc]; change 1 ≤ 10 * (i.1 + 1) + off ∧ 10 * (i.1 + 1) + off ≤ T
      rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    rw [← Finset.sum_subset hsub (fun τ hτ hnm => by
      apply hm67_zero τ (Finset.mem_Icc.mp hτ).1 (Finset.mem_Icc.mp hτ).2
      intro i hi heq; apply hnm
      exact Finset.mem_map.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, by
        change 10 * (i + 1) + off = τ; exact heq.symm⟩),
      Finset.sum_map]
    rfl
  -- Part A: if `¬ IsBankrupt m7`, then `K + h ≤ ∑ f i` (contradiction with `hnb7 ∧ hnb12`!).
  have hpartA : ¬ I.IsBankrupt σ (base + 3) → (K : ℚ) + (h : ℚ) ≤ ∑ i : Fin n, f i := by
    intro hnb7
    have hm78_at : ∀ i < n, (1 : ℚ) ≤ pairFlow I σ (base + 3) (base + 4) (10 * (i + 1) + off) := by
      intro i hi
      have hd_mem : (⟨base + 3, base + 4, 1, 10 * (i + 1) + off, 10 * (i + 1) + off⟩ : Debt) ∈
          I.debts := by
        rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, List.mem_append, List.mem_flatMap,
            List.mem_range, List.mem_cons]
          left; right; left; right; exact ⟨i, hi, Or.inr (Or.inr (Or.inl rfl))⟩
        · simp only [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, List.mem_append, List.mem_flatMap,
            List.mem_range, List.mem_cons]
          right; left; right; exact ⟨i, hi, Or.inr (Or.inr (Or.inl rfl))⟩
      obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp hd_mem
      set t0 := 10 * (i + 1) + off
      have ht0_T : t0 ≤ T := by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hpaid : (1 : ℚ) ≤ IDMInstance.paidBy σ idx t0 := by
        by_contra hlt1; push Not at hlt1
        exact hnb7 ⟨t0, ⟨idx, hlt⟩, by simp [heq], by simp [heq], by rw [hlife]; exact ht0_T,
          by simpa [heq] using hlt1⟩
      have hzero_prev : ∀ τ ∈ Finset.Icc 1 (t0 - 1), σ idx τ = 0 := fun τ hτ =>
        hval.2.2.2.1 ⟨idx, hlt⟩ τ (Finset.mem_Icc.mp hτ).1
          (by simp [heq]; have := (Finset.mem_Icc.mp hτ).2; omega)
      have hp_eq : IDMInstance.paidBy σ idx t0 = σ idx t0 := by
        dsimp only [IDMInstance.paidBy_eq]
        have hsp : Finset.Icc 1 t0 = insert t0 (Finset.Icc 1 (t0 - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp; omega), Finset.sum_eq_zero hzero_prev, add_zero]
      rw [hp_eq] at hpaid
      let e0 : Fin I.debts.length := ⟨idx, hlt⟩
      calc (1 : ℚ) ≤ σ idx t0 := hpaid
        _ = (if I.debts[e0].debtor = base + 3 ∧ I.debts[e0].creditor = base + 4
              then σ e0.1 t0 else 0) := by
                simp only [e0, Fin.getElem_fin, heq, and_self, ↓reduceIte]
        _ ≤ pairFlow I σ (base + 3) (base + 4) t0 :=
          Finset.single_le_sum (f := fun e' : Fin I.debts.length =>
            if I.debts[e'].debtor = base + 3 ∧
              I.debts[e'].creditor = base + 4 then σ e'.1 t0 else 0)
            (fun e' _ => by
              split_ifs
              · exact hval.1.nonneg e' (by omega) (by rw [hlife]; exact ht0_T)
              · exact le_rfl) (Finset.mem_univ e0)
    have hsum_m8p : (n : ℚ) ≤ ∑ τ ∈ Finset.Icc 1 T, pairFlow I σ (base + 4) 1 τ := by
      let emb : Fin n ↪ ℕ := ⟨fun i => 10 * (i.1 + 1) + off, fun i j hij => Fin.ext (by
        dsimp only at hij; omega)⟩
      have hsub : Finset.univ.map emb ⊆ Finset.Icc 1 T := by
        intro x hx; rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
        rw [Finset.mem_Icc]; change 1 ≤ 10 * (i.1 + 1) + off ∧ 10 * (i.1 + 1) + off ≤ T
        rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      calc (n : ℚ) = ∑ _i : Fin n, (1 : ℚ) := by simp
        _ ≤ ∑ i : Fin n, pairFlow I σ (base + 4) 1 (emb i) := by
          apply Finset.sum_le_sum; intro i _
          set t0 := 10 * (i.1 + 1) + off
          have ht0_T : t0 ≤ T := by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
          have hz := hm1112_zero t0 (by omega) ht0_T (fun j _ => by omega)
          have hl := hloop_eq t0 (by omega) ht0_T
          have h78 := hm78_at i.1 i.2
          change (1 : ℚ) ≤ pairFlow I σ (base + 4) 1 t0; linarith
        _ = ∑ τ ∈ Finset.univ.map emb, pairFlow I σ (base + 4) 1 τ := (Finset.sum_map _ _ _).symm
        _ ≤ ∑ τ ∈ Finset.Icc 1 T, pairFlow I σ (base + 4) 1 τ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun τ hτ _ =>
            pairFlow_nonneg hval (base + 4) 1 τ (Finset.mem_Icc.mp hτ).1
              (by rw [hlife]; exact (Finset.mem_Icc.mp hτ).2)
    have htele : (R T + I.cash σ (base + 8) T) - (R 0 + I.cash σ (base + 8) 0) =
        ∑ τ ∈ Finset.Icc 1 T,
          (pairFlow I σ (base + 2) (base + 3) τ - pairFlow I σ (base + 4) 1 τ -
           pairFlow I σ (base + 9) 1 τ) := by
      have hsum_t : ∀ k ≤ T,
          (R k + I.cash σ (base + 8) k) - (R 0 + I.cash σ (base + 8) 0) =
            ∑ τ ∈ Finset.Icc 1 k,
              (pairFlow I σ (base + 2) (base + 3) τ - pairFlow I σ (base + 4) 1 τ -
               pairFlow I σ (base + 9) 1 τ) := by
        intro k hk; induction k with
        | zero => simp
        | succ k ih =>
          have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsp, Finset.sum_insert (by simp), ← ih (by omega)]
          have hst := hRc12_step (k + 1) (by omega) hk
          simp only [Nat.add_sub_cancel] at hst; linarith
      exact hsum_t T le_rfl
    have hc12_0 : I.cash σ (base + 8) 0 = (h : ℚ) := by
      have hi12 : I.initAsset (base + 8) = h := by
        rw [thm2PPFPRedCore_initAsset ds _
          (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)]
        rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h, n]
      simp [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq, hi12]
    have hc12_T : 0 ≤ I.cash σ (base + 8) T :=
      hval.2.1 (base + 8) (by change _ < 32; rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
        T (by rw [hlife])
    have h13p_nn : 0 ≤ ∑ τ ∈ Finset.Icc 1 T, pairFlow I σ (base + 9) 1 τ :=
      Finset.sum_nonneg fun τ hτ => pairFlow_nonneg hval (base + 9) 1 τ
        (Finset.mem_Icc.mp hτ).1 (by rw [hlife]; exact (Finset.mem_Icc.mp hτ).2)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_f, hR0, hc12_0] at htele
    have h2h : (2 : ℚ) * (h : ℚ) = (n : ℚ) := by exact_mod_cast (show 2 * h = n by omega)
    linarith
  have hpartB : ¬ I.IsBankrupt σ (base + 8) →
      (K : ℚ) ≤ (∑ i : Fin n, f i) ∧
      (K : ℚ) + (∑ i : Fin n, min (1 : ℚ) (f i)) ≤ (h : ℚ) + ∑ i : Fin n, f i := by
    intro hnb12
    exact thm2_branch_partB h2 hvar hval hbo hnb12 hR0 hRT_ge hm67_zero hm1112_zero hm1516_zero
      hloop_eq hout_eq hm7_step hR_step hRc12_step hsum_f
  refine ⟨?_, hpartA, fun hnb12 => (hpartB hnb12).2⟩
  rcases hdisj with hnb7 | hnb12
  · have := hpartA hnb7; linarith [show (0 : ℚ) ≤ (h : ℚ) by positivity]
  · exact (hpartB hnb12).1

end Papers.arxiv_2403_02198
