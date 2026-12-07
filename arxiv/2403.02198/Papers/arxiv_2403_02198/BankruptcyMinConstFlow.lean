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

public import Papers.arxiv_2403_02198.BankruptcyMinConstDefs

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Theorem 2 (PP & FP) Flow Conservation, Red Nodes, and Branch Dichotomy

Flow conservation, exact-timing relay lemmas, forced bankruptcies of the 14 red nodes, and the
branch bankruptcy dichotomy for **Theorem 2** (`thm:bankminconstant`, `tcs_idm.tex:743-1030`).
-/

public section

namespace Papers.arxiv_2403_02198

/-! ### General Flow Conservation, Pair-Flow, and Exact-Timing Helpers -/

lemma cash_eq_zero_of_overdue_pp_fp {I : IDMInstance} {variant : PaymentVariant} {σ : Schedule}
    (hvar : variant = .PP ∨ variant = .FP) (hval : I.IsValidSchedule variant σ)
    {v t : ℕ} (hv : v < I.numNodes) (ht1 : 1 ≤ t) (htT : t ≤ I.lifetime)
    {e : Fin I.debts.length} (hdeb : I.debts[e].debtor = v)
    (hdl : I.debts[e].deadline ≤ t)
    (hunpaid : IDMInstance.paidBy σ e.1 t < (I.debts[e].amount : ℚ)) :
    I.cash σ v t = 0 := by
  have hnn := hval.2.1 v hv t htT
  by_contra hne
  have hpos : 0 < I.cash σ v t := lt_of_le_of_ne hnn (Ne.symm hne)
  have hwith : I.IsWithholding variant σ v t := by
    rcases hvar with rfl | rfl
    · exact ⟨ht1, htT, e, hdeb, ⟨hdl, htT, hunpaid⟩, hpos⟩
    · exact ⟨ht1, htT, e, hdeb, ⟨hdl, htT, hunpaid⟩, hpos⟩
  exact hval.2.2.2.2 v hv t hwith

lemma cash_step_eq (I : IDMInstance) (σ : Schedule) (v t : ℕ) (ht1 : 1 ≤ t) :
    I.cash σ v t = I.cash σ v (t - 1) + I.incoming σ v t - I.outgoing σ v t := by
  rw [I.cash_eq σ v t, I.cash_eq σ v (t - 1), I.cashWithBailout_eq, I.cashWithBailout_eq]
  have hsplit : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : t ∉ Finset.Icc 1 (t - 1) := by simp; omega
  rw [hsplit, Finset.sum_insert hnotmem]
  ring

lemma sum_incoming_eq_sum_outgoing {I : IDMInstance} (hwf : I.IsWellFormed) (σ : Schedule) (t : ℕ) :
    (∑ v ∈ Finset.range I.numNodes, I.incoming σ v t) =
      ∑ v ∈ Finset.range I.numNodes, I.outgoing σ v t := by
  dsimp only [IDMInstance.incoming_eq, IDMInstance.outgoing_eq]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range I.numNodes)]
  apply Finset.sum_congr rfl
  intro e _
  have hcr : I.debts[e].creditor < I.numNodes := (hwf.2 _ (List.getElem_mem e.2)).2.1
  have hdb : I.debts[e].debtor < I.numNodes := (hwf.2 _ (List.getElem_mem e.2)).1
  rw [Finset.sum_ite_eq (Finset.range I.numNodes) I.debts[e].creditor (fun _ => σ e.1 t),
    Finset.sum_ite_eq (Finset.range I.numNodes) I.debts[e].debtor (fun _ => σ e.1 t)]
  simp only [Finset.mem_range, hcr, hdb, ↓reduceIte]

lemma global_cash_sum {I : IDMInstance} (hwf : I.IsWellFormed) (σ : Schedule) (t : ℕ) :
    (∑ v ∈ Finset.range I.numNodes, I.cash σ v t) =
      ∑ v ∈ Finset.range I.numNodes, (I.initAsset v : ℚ) := by
  induction t with
  | zero =>
    apply Finset.sum_congr rfl; intro v _
    simp [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq]
  | succ t ih =>
    calc (∑ v ∈ Finset.range I.numNodes, I.cash σ v (t + 1))
        = ∑ v ∈ Finset.range I.numNodes,
            (I.cash σ v t + (I.incoming σ v (t + 1) - I.outgoing σ v (t + 1))) := by
          apply Finset.sum_congr rfl; intro v _
          have h := cash_step_eq I σ v (t + 1) (by omega)
          simp only [Nat.add_sub_cancel] at h
          linarith
      _ = (∑ v ∈ Finset.range I.numNodes, I.cash σ v t) +
            ((∑ v ∈ Finset.range I.numNodes, I.incoming σ v (t + 1)) -
             (∑ v ∈ Finset.range I.numNodes, I.outgoing σ v (t + 1))) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = ∑ v ∈ Finset.range I.numNodes, (I.initAsset v : ℚ) := by
          rw [ih, sum_incoming_eq_sum_outgoing hwf σ (t + 1), sub_self, add_zero]

lemma cash_le_total_initAssets {I : IDMInstance} {variant : PaymentVariant} {σ : Schedule}
    (hwf : I.IsWellFormed) (hval : I.IsValidSchedule variant σ)
    {v t : ℕ} (hv : v < I.numNodes) (htT : t ≤ I.lifetime) :
    I.cash σ v t ≤ ∑ u ∈ Finset.range I.numNodes, (I.initAsset u : ℚ) := by
  rw [← global_cash_sum hwf σ t]
  exact Finset.single_le_sum (fun u hu => hval.2.1 u (Finset.mem_range.mp hu) t htT)
    (Finset.mem_range.mpr hv)

lemma paidBy_le_incoming_sum {I : IDMInstance} {variant : PaymentVariant} {σ : Schedule}
    (hval : I.IsValidSchedule variant σ) {e : Fin I.debts.length} {t : ℕ} (htT : t ≤ I.lifetime) :
    IDMInstance.paidBy σ e.1 t ≤ ∑ τ ∈ Finset.Icc 1 t, I.incoming σ I.debts[e].creditor τ := by
  dsimp only [IDMInstance.paidBy_eq, IDMInstance.incoming_eq]
  apply Finset.sum_le_sum; intro τ hτ
  have hτ' := Finset.mem_Icc.mp hτ
  have h1 : σ e.1 τ = if I.debts[e].creditor = I.debts[e].creditor then σ e.1 τ else 0 := by simp
  rw [h1]
  exact Finset.single_le_sum (f := fun e' : Fin I.debts.length =>
    if I.debts[e'].creditor = I.debts[e].creditor then σ e'.1 τ else 0) (fun e' _ => by
      split_ifs
      · exact hval.1.nonneg e' hτ'.1 (by omega)
      · exact le_rfl) (Finset.mem_univ e)

lemma paidBy_le_outgoing_sum {I : IDMInstance} {variant : PaymentVariant} {σ : Schedule}
    (hval : I.IsValidSchedule variant σ) {e : Fin I.debts.length} {t : ℕ} (htT : t ≤ I.lifetime) :
    IDMInstance.paidBy σ e.1 t ≤ ∑ τ ∈ Finset.Icc 1 t, I.outgoing σ I.debts[e].debtor τ := by
  dsimp only [IDMInstance.paidBy_eq, IDMInstance.outgoing_eq]
  apply Finset.sum_le_sum; intro τ hτ
  have hτ' := Finset.mem_Icc.mp hτ
  have h1 : σ e.1 τ = if I.debts[e].debtor = I.debts[e].debtor then σ e.1 τ else 0 := by simp
  rw [h1]
  exact Finset.single_le_sum (f := fun e' : Fin I.debts.length =>
    if I.debts[e'].debtor = I.debts[e].debtor then σ e'.1 τ else 0) (fun e' _ => by
      split_ifs
      · exact hval.1.nonneg e' hτ'.1 (by omega)
      · exact le_rfl) (Finset.mem_univ e)

lemma sum_incoming_le_cap {I : IDMInstance} {variant : PaymentVariant} {σ : Schedule}
    (hval : I.IsValidSchedule variant σ) (v t : ℕ) (htT : t ≤ I.lifetime) :
    (∑ τ ∈ Finset.Icc 1 t, I.incoming σ v τ) ≤
      ∑ e : Fin I.debts.length,
        if I.debts[e].creditor = v ∧ I.debts[e].start ≤ t then (I.debts[e].amount : ℚ) else 0 := by
  dsimp only [IDMInstance.incoming_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro e _
  by_cases hcr : I.debts[e].creditor = v
  · by_cases hst : I.debts[e].start ≤ t
    · simp only [hcr, hst, and_self, ↓reduceIte]
      have hle : (∑ τ ∈ Finset.Icc 1 t, σ e.1 τ) ≤ I.totalPaid σ e := by
        dsimp only [IDMInstance.totalPaid_eq, IDMInstance.paidBy_eq]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro τ hτ; simp only [Finset.mem_Icc] at hτ ⊢; omega
        · intro τ hτ _; exact hval.1.nonneg e (Finset.mem_Icc.mp hτ).1 (Finset.mem_Icc.mp hτ).2
      exact hle.trans (hval.2.2.1 e)
    · simp only [hcr, hst, and_false, ↓reduceIte]
      have h0 : ∑ τ ∈ Finset.Icc 1 t, σ e.1 τ = 0 := Finset.sum_eq_zero fun τ hτ =>
        hval.2.2.2.1 e τ (Finset.mem_Icc.mp hτ).1 (by have := (Finset.mem_Icc.mp hτ).2; omega)
      exact le_of_eq h0
  · simp only [hcr, false_and, ↓reduceIte, Finset.sum_const_zero, le_rfl]

lemma sum_outgoing_ge_due {I : IDMInstance} {variant : PaymentVariant} {σ : Schedule}
    (hval : I.IsValidSchedule variant σ) {v t : ℕ} (hnb : ¬ I.IsBankrupt σ v)
    (htT : t ≤ I.lifetime) :
    (∑ e : Fin I.debts.length,
      if I.debts[e].debtor = v ∧ I.debts[e].deadline ≤ t then (I.debts[e].amount : ℚ) else 0) ≤
      ∑ τ ∈ Finset.Icc 1 t, I.outgoing σ v τ := by
  dsimp only [IDMInstance.outgoing_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro e _
  by_cases hdb : I.debts[e].debtor = v
  · by_cases hdl : I.debts[e].deadline ≤ t
    · simp only [hdb, hdl, and_self, ↓reduceIte]
      by_contra hlt; push Not at hlt
      exact hnb ⟨t, e, hdb, hdl, htT, hlt⟩
    · simp only [hdb, hdl, and_false, ↓reduceIte]
      exact Finset.sum_nonneg fun τ hτ =>
        hval.1.nonneg e (Finset.mem_Icc.mp hτ).1 (by have := (Finset.mem_Icc.mp hτ).2; omega)
  · simp only [hdb, false_and, ↓reduceIte, Finset.sum_const_zero, le_rfl]

/-- Total payment sent along all debts from `u` to `v` at time `t`. -/
@[expose] def pairFlow (I : IDMInstance) (σ : Schedule) (u v t : ℕ) : ℚ :=
  ∑ e : Fin I.debts.length, if I.debts[e].debtor = u ∧ I.debts[e].creditor = v then σ e.1 t else 0

lemma pairFlow_nonneg {I : IDMInstance} {variant : PaymentVariant} {σ : Schedule}
    (hval : I.IsValidSchedule variant σ) (u v t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ I.lifetime) :
    0 ≤ pairFlow I σ u v t := by
  unfold pairFlow
  exact Finset.sum_nonneg fun e _ => by
    split_ifs
    · exact hval.1.nonneg e ht1 htT
    · exact le_rfl

lemma incoming_eq_sum_pairFlow (I : IDMInstance) (σ : Schedule) (v t : ℕ) (us : List ℕ)
    (hnodup : us.Nodup) (hcover : ∀ d ∈ I.debts, d.creditor = v → d.debtor ∈ us) :
    I.incoming σ v t = (us.map fun u => pairFlow I σ u v t).sum := by
  dsimp only [IDMInstance.incoming_eq, pairFlow]
  have hlist_sum : ∀ (L : List ℕ) (g : ℕ → Fin I.debts.length → ℚ),
      (L.map fun u => ∑ e : Fin I.debts.length, g u e).sum =
        ∑ e : Fin I.debts.length, (L.map fun u => g u e).sum := by
    intro L g; induction L with
    | nil => simp
    | cons a as ih => simp [ih, Finset.sum_add_distrib]
  rw [hlist_sum]
  apply Finset.sum_congr rfl; intro e _
  by_cases hcr : I.debts[e].creditor = v
  · simp only [hcr, ↓reduceIte]
    have hmem : I.debts[e].debtor ∈ us := hcover _ (List.getElem_mem e.2) hcr
    have h1 : ∀ (L : List ℕ) (x : ℕ) (c : ℚ), L.Nodup →
        (L.map fun u => if x = u ∧ v = v then c else 0).sum = if x ∈ L then c else 0 := by
      intro L x c hnd; induction L with
      | nil => simp
      | cons a as ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.sum_cons, ih hnd.2]
        by_cases hxa : x = a
        · subst hxa; simp [hnd.1]
        · simp [hxa]
    have h2 := (h1 us I.debts[e].debtor (σ e.1 t) hnodup).symm
    simp only [hmem, ↓reduceIte] at h2
    exact h2
  · simp only [hcr, ↓reduceIte]
    symm; apply List.sum_eq_zero; intro x hx
    rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
    simp only [and_false, ↓reduceIte]

lemma outgoing_eq_sum_pairFlow (I : IDMInstance) (σ : Schedule) (u t : ℕ) (ws : List ℕ)
    (hnodup : ws.Nodup) (hcover : ∀ d ∈ I.debts, d.debtor = u → d.creditor ∈ ws) :
    I.outgoing σ u t = (ws.map fun w => pairFlow I σ u w t).sum := by
  dsimp only [IDMInstance.outgoing_eq, pairFlow]
  have hlist_sum : ∀ (L : List ℕ) (g : ℕ → Fin I.debts.length → ℚ),
      (L.map fun w => ∑ e : Fin I.debts.length, g w e).sum =
        ∑ e : Fin I.debts.length, (L.map fun w => g w e).sum := by
    intro L g; induction L with
    | nil => simp
    | cons a as ih => simp [ih, Finset.sum_add_distrib]
  rw [hlist_sum]
  apply Finset.sum_congr rfl; intro e _
  by_cases hdb : I.debts[e].debtor = u
  · simp only [hdb, ↓reduceIte]
    have hmem : I.debts[e].creditor ∈ ws := hcover _ (List.getElem_mem e.2) hdb
    have h1 : ∀ (L : List ℕ) (x : ℕ) (c : ℚ), L.Nodup →
        (L.map fun w => if u = u ∧ x = w then c else 0).sum = if x ∈ L then c else 0 := by
      intro L x c hnd; induction L with
      | nil => simp
      | cons a as ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.sum_cons, ih hnd.2]
        by_cases hxa : x = a
        · subst hxa; simp [hnd.1]
        · simp [hxa]
    have h2 := (h1 ws I.debts[e].creditor (σ e.1 t) hnodup).symm
    simp only [hmem, ↓reduceIte] at h2
    exact h2
  · simp only [hdb, ↓reduceIte]
    symm; apply List.sum_eq_zero; intro x hx
    rcases List.mem_map.mp hx with ⟨w, _, rfl⟩
    simp only [false_and, ↓reduceIte]

lemma relay_exact_timing {I : IDMInstance} {variant : PaymentVariant} {σ : Schedule}
    (hval : I.IsValidSchedule variant σ) {v : ℕ} (hv : v < I.numNodes)
    (hinit : I.initAsset v = 0) (hnb : ¬ I.IsBankrupt σ v)
    (hmatch : ∀ t ≤ I.lifetime,
      (∑ e : Fin I.debts.length,
        if I.debts[e].creditor = v ∧ I.debts[e].start ≤ t then (I.debts[e].amount : ℚ) else 0) =
      (∑ e : Fin I.debts.length,
        if I.debts[e].debtor = v ∧ I.debts[e].deadline ≤ t then (I.debts[e].amount : ℚ) else 0)) :
    (∀ t ≤ I.lifetime, I.cash σ v t = 0) ∧
    (∀ t, 1 ≤ t → t ≤ I.lifetime → I.incoming σ v t = I.outgoing σ v t) ∧
    (∀ t, 1 ≤ t → t ≤ I.lifetime →
      I.incoming σ v t =
        ∑ e : Fin I.debts.length,
          if I.debts[e].creditor = v ∧
            I.debts[e].start = t then (I.debts[e].amount : ℚ) else 0) := by
  have hcum : ∀ t ≤ I.lifetime,
      (∑ τ ∈ Finset.Icc 1 t, I.incoming σ v τ) =
        (∑ e : Fin I.debts.length,
          if I.debts[e].creditor = v ∧ I.debts[e].start ≤ t then (I.debts[e].amount : ℚ) else 0) ∧
      (∑ τ ∈ Finset.Icc 1 t, I.outgoing σ v τ) =
        (∑ e : Fin I.debts.length,
          if I.debts[e].debtor = v ∧
            I.debts[e].deadline ≤ t then (I.debts[e].amount : ℚ) else 0) := by
    intro t ht
    have hcash := hval.2.1 v hv t ht
    dsimp only [IDMInstance.cashWithBailout_eq] at hcash
    rw [hinit, Nat.cast_zero, add_zero, zero_add, Finset.sum_sub_distrib] at hcash
    have hin_le := sum_incoming_le_cap hval v t ht
    have hout_ge := sum_outgoing_ge_due hval hnb ht
    have hm := hmatch t ht
    constructor <;> linarith
  have hcash0 : ∀ t ≤ I.lifetime, I.cash σ v t = 0 := by
    intro t ht
    dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq]
    rw [hinit, Nat.cast_zero, add_zero, zero_add, Finset.sum_sub_distrib]
    obtain ⟨h1, h2⟩ := hcum t ht
    rw [h1, h2, hmatch t ht, sub_self]
  have hstep : ∀ t, 1 ≤ t → t ≤ I.lifetime → I.incoming σ v t = I.outgoing σ v t := by
    intro t ht1 htT
    have h := cash_step_eq I σ v t ht1
    rw [hcash0 t htT, hcash0 (t - 1) (by omega)] at h
    linarith
  have hin_eq : ∀ t, 1 ≤ t → t ≤ I.lifetime →
      I.incoming σ v t =
        ∑ e : Fin I.debts.length,
          if I.debts[e].creditor = v ∧
            I.debts[e].start = t then (I.debts[e].amount : ℚ) else 0 := by
    intro t ht1 htT
    have h1 := (hcum t htT).1
    have h0 := (hcum (t - 1) (by omega)).1
    have hsplit : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : t ∉ Finset.Icc 1 (t - 1) := by simp; omega
    rw [hsplit, Finset.sum_insert hnotmem, h0] at h1
    have hdiff :
        (∑ e : Fin I.debts.length,
          if I.debts[e].creditor = v ∧ I.debts[e].start ≤ t then (I.debts[e].amount : ℚ) else 0) -
        (∑ e : Fin I.debts.length,
          if I.debts[e].creditor = v ∧ I.debts[e].start ≤ t - 1 then
            (I.debts[e].amount : ℚ) else 0) =
        ∑ e : Fin I.debts.length,
          if I.debts[e].creditor = v ∧
            I.debts[e].start = t then (I.debts[e].amount : ℚ) else 0 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro e _
      by_cases hcr : I.debts[e].creditor = v
      · by_cases hlt : I.debts[e].start ≤ t - 1
        · have hle : I.debts[e].start ≤ t := by omega
          have hne : I.debts[e].start ≠ t := by omega
          simp only [hcr, hlt, hle, hne, and_self, and_false, ↓reduceIte, sub_self]
        · by_cases heq : I.debts[e].start = t
          · have hle : I.debts[e].start ≤ t := by omega
            simp only [hcr, hle, hlt, and_self, and_false, ↓reduceIte, sub_zero]
            simp only [heq, and_self, ↓reduceIte]
          · have hnle : ¬ I.debts[e].start ≤ t := by omega
            simp only [hcr, hlt, hnle, heq, and_false, ↓reduceIte, sub_self]
      · simp only [hcr, false_and, ↓reduceIte, sub_self]
    linarith
  exact ⟨hcash0, hstep, hin_eq⟩

/-! ### Structural Properties of `thm2PPFPRedCore` -/

/-- The 14 red nodes of Figure 6 that are bankrupt in every valid PP/FP schedule. -/
@[expose] def thm2RedNodes : List ℕ :=
  [2, 4, 5, 7, 9, 12, 14, 16, 18, 20, 22, 25, 27, 29]

theorem pairFlow_eq (I : IDMInstance) (σ : Schedule) (u v t : ℕ) :
    pairFlow I σ u v t =
      ∑ e : Fin I.debts.length,
        if I.debts[e].debtor = u ∧ I.debts[e].creditor = v then σ e.1 t else 0 := rfl

theorem thm2RedNodes_eq :
    thm2RedNodes = [2, 4, 5, 7, 9, 12, 14, 16, 18, 20, 22, 25, 27, 29] := rfl

lemma thm2PPFPRedCore_lifetime {ds : List ℕ} (h2 : 2 ≤ ds.length) :
    (thm2PPFPRedCore ds).1.lifetime = 10 * ds.length + 7 := by
  set I := (thm2PPFPRedCore ds).1
  set T := 10 * ds.length + 7
  have hge : T ≤ I.lifetime := by
    have hmem : (⟨17, 31, ds.sum, T, T⟩ : Debt) ∈ I.debts := by
      simp [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, T]
    exact I.le_lifetime_of_mem hmem
  have hle : I.lifetime ≤ T := by
    dsimp only [IDMInstance.lifetime_eq]
    suffices ∀ (L : List Debt) (acc : ℕ), acc ≤ T → (∀ d ∈ L, d.deadline ≤ T) →
        L.foldl (fun a d => max a d.deadline) acc ≤ T by
      refine this I.debts 0 (by omega) fun d hd => ?_
      simp only [I, thm2PPFPRedCore_eq, List.mem_append] at hd
      rcases hd with ((htr | hti) | hbA) | hbB
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at htr
        rcases htr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
      · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
          or_false] at hti
        rcases hti with ⟨i, hi, rfl | rfl | rfl | rfl | rfl⟩ <;> dsimp only <;> omega
      · simp only [thm2BranchDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap, List.mem_range] at hbA
        rcases hbA with (hr | ⟨i, hi, hi_mem⟩) | (rfl | rfl)
        · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            dsimp only <;> omega
        · rcases hi_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            dsimp only <;> omega
        · dsimp only; omega
        · dsimp only; omega
      · simp only [thm2BranchDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap, List.mem_range] at hbB
        rcases hbB with (hr | ⟨i, hi, hi_mem⟩) | (rfl | rfl)
        · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            dsimp only <;> omega
        · rcases hi_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            dsimp only <;> omega
        · dsimp only; omega
        · dsimp only; omega
    intro L; induction L with
    | nil => intro acc h _; exact h
    | cons d l ih =>
      intro acc hacc hd
      exact ih (max acc d.deadline) (max_le hacc (hd d List.mem_cons_self))
        fun x hx => hd x (List.mem_cons_of_mem _ hx)
  omega

lemma thm2PPFPRedCore_initAsset (ds : List ℕ) (v : ℕ) (hv : v < 32) :
    (thm2PPFPRedCore ds).1.initAsset v =
      if v = 0 then 2 * ds.sum else if v = 13 ∨ v = 26 then ds.length / 2 else 0 := by
  dsimp only [IDMInstance.initAsset_eq, thm2PPFPRedCore_eq]
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp

lemma thm2PPFPRedCore_total_initAssets {ds : List ℕ} (hev : ds.length % 2 = 0) :
    (∑ v ∈ Finset.range (thm2PPFPRedCore ds).1.numNodes,
      ((thm2PPFPRedCore ds).1.initAsset v : ℚ)) = (2 * ds.sum + ds.length : ℚ) := by
  have hnum : (thm2PPFPRedCore ds).1.numNodes = 32 := rfl
  rw [hnum]
  have hsum :
      (∑ v ∈ Finset.range 32, ((thm2PPFPRedCore ds).1.initAsset v : ℚ)) =
        ∑ v ∈ Finset.range 32,
          ((if v = 0 then 2 * ds.sum else if v = 13 ∨ v = 26 then ds.length / 2 else 0 : ℕ) : ℚ) :=
    Finset.sum_congr rfl fun v hv => by rw [thm2PPFPRedCore_initAsset ds v (Finset.mem_range.mp hv)]
  rw [hsum]
  have h32 : ∀ (a b : ℚ),
      (∑ v ∈ Finset.range 32, if v = 0 then a else if v = 13 ∨ v = 26 then b else 0) =
        a + b + b := by
    intro a b
    have hrest : ∀ v ∈ Finset.range 32, v ∉ ({0, 13, 26} : Finset ℕ) →
        (if v = 0 then a else if v = 13 ∨ v = 26 then b else 0) = 0 := by
      intro v _ hv; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [hv.1, hv.2.1, hv.2.2]
    rw [← Finset.sum_subset (show ({0, 13, 26} : Finset ℕ) ⊆ Finset.range 32 by decide) hrest]
    simp [Finset.sum_insert, add_assoc]
  have hcast : ∀ v : ℕ,
      ((if v = 0 then 2 * ds.sum else if v = 13 ∨ v = 26 then ds.length / 2 else 0 : ℕ) : ℚ) =
        if v = 0 then (2 * ds.sum : ℚ) else if v = 13 ∨ v = 26 then ((ds.length / 2 : ℕ) : ℚ)
        else 0 := by
    intro v; split_ifs <;> simp
  simp_rw [hcast]
  rw [h32]
  have hq : ((ds.length / 2 : ℕ) : ℚ) + ((ds.length / 2 : ℕ) : ℚ) = (ds.length : ℚ) := by
    exact_mod_cast (show ds.length / 2 + ds.length / 2 = ds.length by omega)
  linarith

lemma fin_debts_sum_eq_list_sum (I : IDMInstance) (f : Debt → ℚ) :
    (∑ e : Fin I.debts.length, f I.debts[e]) = (I.debts.map f).sum := by
  change (∑ e : Fin I.debts.length, f I.debts[e]) = (I.debts.map f).sum
  rw [Fin.sum_univ_def]
  conv_rhs => rw [← List.map_getElem_finRange (l := I.debts)]
  rw [List.map_map]
  rfl

lemma list_sum_flatMap_Q {α β : Type} (xs : List α) (g : α → List β) (f : β → ℚ) :
    ((xs.flatMap g).map f).sum = (xs.map fun a => ((g a).map f).sum).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

lemma list_sum_range_getD_Q (ds : List ℕ) :
    ((List.range ds.length).map fun i => (ds.getD i 0 : ℚ)).sum = (ds.sum : ℚ) := by
  have : ∀ k ≤ ds.length,
      ((List.range k).map fun i => (ds.getD i 0 : ℚ)).sum = ((ds.take k).sum : ℚ) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih (by omega),
        List.map_singleton, List.sum_singleton, List.take_add_one,
        List.getElem?_eq_getElem (by omega), Option.toList_some, List.sum_append,
        List.sum_singleton, List.getD_eq_getElem _ _ (by omega), Nat.cast_add]
  simpa [List.take_length] using this ds.length le_rfl

lemma list_sum_range_const_Q (n : ℕ) (c : ℚ) :
    ((List.range n).map fun _ => c).sum = (n : ℚ) * c := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
      List.sum_singleton, Nat.cast_add, Nat.cast_one]
    ring

lemma list_sum_map_mul_Q {α : Type} (xs : List α) (c : ℚ) (f : α → ℚ) :
    (xs.map fun a => c * f a).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [ih, mul_add]

lemma list_sum_map_add_Q {α : Type} (xs : List α) (f g : α → ℚ) :
    (xs.map fun a => f a + g a).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [ih]; ring

lemma thm2PPFPRedCore_arcs (ds : List ℕ) :
    ∀ d ∈ (thm2PPFPRedCore ds).1.debts, (d.debtor, d.creditor) ∈ thm2Digraph := by
  have hbranch : ∀ (base off K M T : ℕ), base = 5 ∨ base = 18 →
      ∀ d ∈ thm2BranchDebts ds base off K M T, (d.debtor, d.creditor) ∈ thm2Digraph := by
    intro base off K M T hb d hd
    simp only [thm2BranchDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range] at hd
    rcases hd with (hr | ⟨_, _, hi_mem⟩) | (rfl | rfl)
    · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl <;> dsimp only <;> decide
    · rcases hi_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl <;> dsimp only <;> decide
    · rcases hb with rfl | rfl <;> dsimp only <;> decide
    · rcases hb with rfl | rfl <;> dsimp only <;> decide
  intro d hd
  simp only [thm2PPFPRedCore_eq, List.mem_append] at hd
  rcases hd with ((htr | hti) | hbA) | hbB
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htr
    rcases htr with rfl | rfl | rfl | rfl <;> dsimp only <;> decide
  · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hti
    rcases hti with ⟨_, _, rfl | rfl | rfl | rfl | rfl⟩ <;> dsimp only <;> decide
  · exact hbranch 5 0 _ _ _ (Or.inl rfl) d hbA
  · exact hbranch 18 5 _ _ _ (Or.inr rfl) d hbB

lemma thm2PPFPRedCore_isWellFormed {ds : List ℕ} (h2 : 2 ≤ ds.length) (hpos : ∀ a ∈ ds, 1 ≤ a) :
    (thm2PPFPRedCore ds).1.IsWellFormed := by
  have hKpos : 1 ≤ ds.sum := by
    have hmem0 : ds.getD 0 0 ∈ ds := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have h0 := hpos _ hmem0
    have hle := List.le_sum_of_mem hmem0
    omega
  have hbranch : ∀ (base off : ℕ), (base = 5 ∧ off = 0) ∨ (base = 18 ∧ off = 5) →
      ∀ d ∈ thm2BranchDebts ds base off ds.sum (6 * ds.sum + 2 * ds.length + 1)
          (10 * ds.length + 7),
        d.debtor < 32 ∧ d.creditor < 32 ∧ 1 ≤ d.amount ∧ 1 ≤ d.start ∧ d.start ≤ d.deadline := by
    intro base off hbo d hd
    simp only [thm2BranchDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range] at hd
    rcases hd with (hr | ⟨i, hi, hi_mem⟩) | (rfl | rfl)
    · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp only <;> omega
    · have ha1 : 1 ≤ ds.getD i 0 := by
        rw [List.getD_eq_getElem _ _ hi]; exact hpos _ (List.getElem_mem hi)
      rcases hi_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp only <;> omega
    · rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp only <;> omega
    · rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp only <;> omega
  refine ⟨by simp [thm2PPFPRedCore_eq], fun d hd => ?_⟩
  change d.debtor < 32 ∧ d.creditor < 32 ∧ 1 ≤ d.amount ∧ 1 ≤ d.start ∧ d.start ≤ d.deadline
  simp only [thm2PPFPRedCore_eq, List.mem_append] at hd
  rcases hd with ((htr | hti) | hbA) | hbB
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htr
    rcases htr with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hti
    rcases hti with ⟨i, hi, rfl | rfl | rfl | rfl | rfl⟩ <;>
      (have ha1 : 1 ≤ ds.getD i 0 := by
         rw [List.getD_eq_getElem _ _ hi]; exact hpos _ (List.getElem_mem hi)
       dsimp only; omega)
  · exact hbranch 5 0 (Or.inl ⟨rfl, rfl⟩) d hbA
  · exact hbranch 18 5 (Or.inr ⟨rfl, rfl⟩) d hbB

/-- Every red node `u ∈ thm2RedNodes` is bankrupt, has `cash(u, t) = 0` for all `t ≤ T`, and
satisfies `incoming(u, t) = outgoing(u, t)` for all `1 ≤ t ≤ T`. -/
theorem thm2PPFPRedCore_red_nodes {ds : List ℕ} {variant : PaymentVariant} {σ : Schedule}
    (h2 : 2 ≤ ds.length) (hev : ds.length % 2 = 0) (hpos : ∀ a ∈ ds, 1 ≤ a)
    (hvar : variant = .PP ∨ variant = .FP)
    (hval : (thm2PPFPRedCore ds).1.IsValidSchedule variant σ) :
    ∀ u ∈ thm2RedNodes,
      (thm2PPFPRedCore ds).1.IsBankrupt σ u ∧
      (∀ t ≤ (thm2PPFPRedCore ds).1.lifetime, (thm2PPFPRedCore ds).1.cash σ u t = 0) ∧
      (∀ t, 1 ≤ t → t ≤ (thm2PPFPRedCore ds).1.lifetime →
        (thm2PPFPRedCore ds).1.incoming σ u t = (thm2PPFPRedCore ds).1.outgoing σ u t) := by
  set I := (thm2PPFPRedCore ds).1
  set n := ds.length
  set K := ds.sum
  set M := 6 * K + 2 * n + 1
  set T := 10 * n + 7
  have hwf : I.IsWellFormed := thm2PPFPRedCore_isWellFormed h2 hpos
  have hlife : I.lifetime = T := thm2PPFPRedCore_lifetime h2
  have htot_init := thm2PPFPRedCore_total_initAssets hev
  -- Sink `p = 1` has no outgoing debts, so `∑_{τ≤t} incoming(1, τ) = cash(1, t) ≤ 2*K + n < M`.
  have h1_out0 : ∀ τ, I.outgoing σ 1 τ = 0 := by
    intro τ; dsimp only [IDMInstance.outgoing_eq]
    apply Finset.sum_eq_zero; intro e _
    have harc := thm2PPFPRedCore_arcs ds _ (List.getElem_mem e.2)
    have hne : I.debts[e].debtor ≠ 1 := by
      have : ∀ p ∈ thm2Digraph, p.1 ≠ 1 := by decide
      exact this _ harc
    simp only [hne, ↓reduceIte]
  have h1_in_le : ∀ t ≤ T, (∑ τ ∈ Finset.Icc 1 t, I.incoming σ 1 τ) ≤ (2 * K + n : ℚ) := by
    intro t ht
    have hc := cash_le_total_initAssets hwf hval (v := 1) (t := t) (show 1 < I.numNodes by
      change 1 < 32; omega) (by rw [hlife]; exact ht)
    rw [htot_init] at hc
    dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq] at hc
    have hi1 : I.initAsset 1 = 0 := by rw [thm2PPFPRedCore_initAsset ds 1 (by decide)]; simp
    rw [hi1, Nat.cast_zero, add_zero, zero_add] at hc
    have heq : (∑ τ ∈ Finset.Icc 1 t, (I.incoming σ 1 τ - I.outgoing σ 1 τ)) =
        ∑ τ ∈ Finset.Icc 1 t, I.incoming σ 1 τ :=
      Finset.sum_congr rfl fun τ _ => by rw [h1_out0 τ, sub_zero]
    rw [heq] at hc
    exact hc
  -- Helper: if `u` has debt `⟨u, v, M, 1, 1⟩ ∈ I.debts` and `paidBy e t < M` for all `1 ≤ t ≤ T`,
  -- then `u` is bankrupt, `cash(u, t) = 0`, and `incoming(u, t) = outgoing(u, t)`.
  have hred_from_debt : ∀ u < 32, I.initAsset u = 0 →
      (∃ e : Fin I.debts.length, I.debts[e].debtor = u ∧ I.debts[e].deadline = 1 ∧
        I.debts[e].amount = M ∧ ∀ t, 1 ≤ t → t ≤ T → IDMInstance.paidBy σ e.1 t < (M : ℚ)) →
      I.IsBankrupt σ u ∧ (∀ t ≤ I.lifetime, I.cash σ u t = 0) ∧
        (∀ t, 1 ≤ t → t ≤ I.lifetime → I.incoming σ u t = I.outgoing σ u t) := by
    intro u hu hinit ⟨e, hdeb, hdl, hamt, hunp⟩
    have hcash0 : ∀ t ≤ I.lifetime, I.cash σ u t = 0 := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0; simp [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq, hinit]
      · exact cash_eq_zero_of_overdue_pp_fp hvar hval hu (by omega) ht hdeb (by omega)
          (by rw [hamt]; exact hunp t (by omega) (by omega))
    refine ⟨⟨1, e, hdeb, by omega, by omega, by rw [hamt]; exact hunp 1 le_rfl (by omega)⟩,
      hcash0, fun t ht1 htT => ?_⟩
    have hstep := cash_step_eq I σ u t ht1
    rw [hcash0 t htT, hcash0 (t - 1) (by omega)] at hstep
    linarith
  -- Case A: 7 red nodes owing `M@1` directly to sink `1`.
  have hsink_red : ∀ u < 32, I.initAsset u = 0 → (⟨u, 1, M, 1, 1⟩ : Debt) ∈ I.debts →
      I.IsBankrupt σ u ∧ (∀ t ≤ I.lifetime, I.cash σ u t = 0) ∧
        (∀ t, 1 ≤ t → t ≤ I.lifetime → I.incoming σ u t = I.outgoing σ u t) := by
    intro u hu hinit hmem
    obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp hmem
    let e0 : Fin I.debts.length := ⟨idx, hlt⟩
    refine hred_from_debt u hu hinit ⟨e0, by simp [e0, heq], by simp [e0, heq], by simp [e0, heq],
      fun t ht1 htT => ?_⟩
    have hp := paidBy_le_incoming_sum hval (e := e0) (t := t) (by omega)
    have hcr : I.debts[e0].creditor = 1 := by simp [e0, heq]
    rw [hcr] at hp
    have h1 := h1_in_le t htT
    have hltM : (2 * K + n : ℚ) < (M : ℚ) := by
      dsimp only [M]; push_cast; linarith
    linarith
  -- Case B: 7 red nodes whose total incoming debt face value is `≤ 4 * K < M`.
  have hcap_red : ∀ u < 32, I.initAsset u = 0 →
      (∃ v, (⟨u, v, M, 1, 1⟩ : Debt) ∈ I.debts) →
      (∑ e : Fin I.debts.length, if I.debts[e].creditor = u then (I.debts[e].amount : ℚ) else 0) ≤
        (4 * K + n : ℚ) →
      I.IsBankrupt σ u ∧ (∀ t ≤ I.lifetime, I.cash σ u t = 0) ∧
        (∀ t, 1 ≤ t → t ≤ I.lifetime → I.incoming σ u t = I.outgoing σ u t) := by
    intro u hu hinit ⟨v, hmem⟩ hcap
    obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp hmem
    let e0 : Fin I.debts.length := ⟨idx, hlt⟩
    refine hred_from_debt u hu hinit ⟨e0, by simp [e0, heq], by simp [e0, heq], by simp [e0, heq],
      fun t ht1 htT => ?_⟩
    have hp := paidBy_le_outgoing_sum hval (e := e0) (t := t) (by omega)
    have hdb : I.debts[e0].debtor = u := by simp [e0, heq]
    rw [hdb] at hp
    have hcash := hval.2.1 u hu t (by omega)
    dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq] at hcash
    rw [hinit, Nat.cast_zero, add_zero, zero_add, Finset.sum_sub_distrib] at hcash
    have hin_le := sum_incoming_le_cap hval u t (by omega)
    have hsub :
        (∑ e : Fin I.debts.length,
          if I.debts[e].creditor = u ∧ I.debts[e].start ≤ t then (I.debts[e].amount : ℚ) else 0) ≤
        (∑ e : Fin I.debts.length,
          if I.debts[e].creditor = u then (I.debts[e].amount : ℚ) else 0) :=
      Finset.sum_le_sum fun e _ => by
        split_ifs
        · exact le_rfl
        · omega
        · positivity
        · exact le_rfl
    have hltM : (4 * K + n : ℚ) < (M : ℚ) := by
      dsimp only [M]; push_cast; linarith
    linarith
  -- Compute incoming debt face value bound for `{4, 7, 12, 16, 20, 25, 29}` cleanly.
  have hsum_in_bound : ∀ u ∈ ([4, 7, 12, 16, 20, 25, 29] : List ℕ),
      (∑ e : Fin I.debts.length, if I.debts[e].creditor = u then (I.debts[e].amount : ℚ) else 0) ≤
        (4 * K + n : ℚ) := by
    intro u hu
    rw [fin_debts_sum_eq_list_sum I (fun d => if d.creditor = u then (d.amount : ℚ) else 0)]
    simp only [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, List.map_append, List.sum_append,
      list_sum_flatMap_Q]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    have hgetD : (List.map (fun a => ((ds[a]?.getD 0 : ℕ) : ℚ)) (List.range ds.length)).sum =
        (ds.sum : ℚ) := by
      simpa only [List.getD_eq_getElem?_getD] using list_sum_range_getD_Q ds
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          list_sum_map_mul_Q, hgetD, -Nat.cast_list_sum]
        dsimp only [K, n]
        linarith [show (0 : ℚ) ≤ (ds.sum : ℚ) by positivity,
          show (0 : ℚ) ≤ (ds.length : ℚ) by positivity]
  intro u hu
  simp only [thm2RedNodes, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hsink_red 2 (by decide) (by rw [thm2PPFPRedCore_initAsset ds 2 (by decide)]; simp)
      (by simp [I, thm2PPFPRedCore_eq, M, K, n])
  · exact hcap_red 4 (by decide) (by rw [thm2PPFPRedCore_initAsset ds 4 (by decide)]; simp)
      ⟨2, by simp [I, thm2PPFPRedCore_eq, M, K, n]⟩ (hsum_in_bound 4 (by simp))
  · exact hsink_red 5 (by decide) (by rw [thm2PPFPRedCore_initAsset ds 5 (by decide)]; simp)
      (by simp [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, M, K, n])
  · exact hcap_red 7 (by decide) (by rw [thm2PPFPRedCore_initAsset ds 7 (by decide)]; simp)
      ⟨5, by simp [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, M, K, n]⟩ (hsum_in_bound 7 (by simp))
  · exact hsink_red 9 (by decide) (by rw [thm2PPFPRedCore_initAsset ds 9 (by decide)]; simp)
      (by simp [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, M, K, n])
  · exact hcap_red 12 (by decide) (by rw [thm2PPFPRedCore_initAsset ds 12 (by decide)]; simp)
      ⟨9, by simp [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, M, K, n]⟩ (hsum_in_bound 12 (by simp))
  · exact hsink_red 14 (by decide) (by rw [thm2PPFPRedCore_initAsset ds 14 (by decide)]; simp)
      (by simp [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, M, K, n])
  · exact hcap_red 16 (by decide) (by rw [thm2PPFPRedCore_initAsset ds 16 (by decide)]; simp)
      ⟨14, by simp [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, M, K,
        n]⟩ (hsum_in_bound 16 (by simp))
  · exact hsink_red 18 (by decide) (by rw [thm2PPFPRedCore_initAsset ds 18 (by decide)]; simp)
      (by simp [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, M, K, n])
  · exact hcap_red 20 (by decide) (by rw [thm2PPFPRedCore_initAsset ds 20 (by decide)]; simp)
      ⟨18, by simp [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, M, K,
        n]⟩ (hsum_in_bound 20 (by simp))
  · exact hsink_red 22 (by decide) (by rw [thm2PPFPRedCore_initAsset ds 22 (by decide)]; simp)
      (by simp [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, M, K, n])
  · exact hcap_red 25 (by decide) (by rw [thm2PPFPRedCore_initAsset ds 25 (by decide)]; simp)
      ⟨22, by simp [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, M, K,
        n]⟩ (hsum_in_bound 25 (by simp))
  · exact hsink_red 27 (by decide) (by rw [thm2PPFPRedCore_initAsset ds 27 (by decide)]; simp)
      (by simp [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, M, K, n])
  · exact hcap_red 29 (by decide) (by rw [thm2PPFPRedCore_initAsset ds 29 (by decide)]; simp)
      ⟨27, by simp [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, M, K,
        n]⟩ (hsum_in_bound 29 (by simp))

/-! ### Branch Relay Matching, Bankruptcy Analysis, and Potential Inequalities -/

/-- Exact incoming/outgoing face-value match for every relay node `v ∈ {3, 6, 10, 11, 15, 19, 23,
24, 28}` in `thm2PPFPRedCore ds`. -/
lemma thm2PPFPRedCore_relay_match (ds : List ℕ)
    {v : ℕ} (hv : v ∈ ([3, 6, 10, 11, 15, 19, 23, 24, 28] : List ℕ)) (t : ℕ) :
    (∑ e : Fin (thm2PPFPRedCore ds).1.debts.length,
      if (thm2PPFPRedCore ds).1.debts[e].creditor = v ∧
          (thm2PPFPRedCore ds).1.debts[e].start ≤ t then
        ((thm2PPFPRedCore ds).1.debts[e].amount : ℚ) else 0) =
    (∑ e : Fin (thm2PPFPRedCore ds).1.debts.length,
      if (thm2PPFPRedCore ds).1.debts[e].debtor = v ∧
          (thm2PPFPRedCore ds).1.debts[e].deadline ≤ t then
        ((thm2PPFPRedCore ds).1.debts[e].amount : ℚ) else 0) := by
  rw [fin_debts_sum_eq_list_sum (thm2PPFPRedCore ds).1
        (fun d => if d.creditor = v ∧ d.start ≤ t then (d.amount : ℚ) else 0),
      fin_debts_sum_eq_list_sum (thm2PPFPRedCore ds).1
        (fun d => if d.debtor = v ∧ d.deadline ≤ t then (d.amount : ℚ) else 0)]
  simp only [thm2PPFPRedCore_eq, thm2BranchDebts_eq, List.map_append, List.sum_append,
    list_sum_flatMap_Q]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

/-- Helper for the elementary inequality used to eliminate fractional splitting in FP:
if `0 ≤ x`, `0 ≤ y`, and `2 ≤ x + y`, then `1 ≤ min 1 x + min 1 y`, with equality iff
`x = 0 ∨ y = 0`. -/
lemma min_one_add_min_one_ge {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 2 ≤ x + y) :
    1 ≤ min 1 x + min 1 y ∧ (min 1 x + min 1 y = 1 → x = 0 ∨ y = 0) := by
  constructor
  · by_cases hx1 : 1 ≤ x
    · have : min 1 x = 1 := min_eq_left hx1
      have : 0 ≤ min 1 y := le_min (by norm_num) hy
      linarith
    · push Not at hx1
      have hy1 : 1 ≤ y := by linarith
      have : min 1 y = 1 := min_eq_left hy1
      have : 0 ≤ min 1 x := le_min (by norm_num) hx
      linarith
  · intro heq
    by_contra hne; push Not at hne
    obtain ⟨hxp, hyp⟩ := hne
    have hxp' : 0 < x := lt_of_le_of_ne hx (Ne.symm hxp)
    have hyp' : 0 < y := lt_of_le_of_ne hy (Ne.symm hyp)
    have hmx : 0 < min 1 x := lt_min (by norm_num) hxp'
    have hmy : 0 < min 1 y := lt_min (by norm_num) hyp'
    by_cases hx1 : 1 ≤ x
    · rw [min_eq_left hx1] at heq; linarith
    · push Not at hx1
      have hy1 : 1 ≤ y := by linarith
      rw [min_eq_left hy1] at heq; linarith

/-- Branch bankruptcy and potential analysis parameterized by `(base, off) ∈ {(5, 0), (18, 5)}`. -/
lemma thm2_branch_bankrupt_dichotomy {ds : List ℕ} {variant : PaymentVariant} {σ : Schedule}
    (h2 : 2 ≤ ds.length) (hev : ds.length % 2 = 0) (hpos : ∀ a ∈ ds, 1 ≤ a)
    (hvar : variant = .PP ∨ variant = .FP)
    (hval : (thm2PPFPRedCore ds).1.IsValidSchedule variant σ)
    {base off : ℕ} (hbo : (base = 5 ∧ off = 0) ∨ (base = 18 ∧ off = 5)) :
    ((thm2PPFPRedCore ds).1.IsBankrupt σ (base + 5) →
      (thm2PPFPRedCore ds).1.IsBankrupt σ (base + 6)) ∧
    (¬ (thm2PPFPRedCore ds).1.IsBankrupt σ (base + 5) →
      ¬ (thm2PPFPRedCore ds).1.IsBankrupt σ (base + 3) →
      (thm2PPFPRedCore ds).1.IsBankrupt σ (base + 8)) := by
  set I := (thm2PPFPRedCore ds).1
  set n := ds.length
  set T := 10 * n + 7
  have hlife : I.lifetime = T := thm2PPFPRedCore_lifetime h2
  have hred := thm2PPFPRedCore_red_nodes h2 hev hpos hvar hval
  have hm8_red := hred (base + 4) (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  have hm11_red := hred (base + 7) (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  have harcs := thm2PPFPRedCore_arcs ds
  constructor
  · -- Part 1: `IsBankrupt m9 → IsBankrupt m10`.
    intro hb9
    by_contra hnb10
    have hnb10_relay := relay_exact_timing hval
      (v := base + 6) (by change base + 6 < 32; rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      (by rw [thm2PPFPRedCore_initAsset ds (base + 6)
            (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)]
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
      hnb10
      (fun t _ => thm2PPFPRedCore_relay_match ds
        (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) t)
    -- Every debt with `debtor = base + 5` has `creditor = base + 6` and `start = deadline`!
    obtain ⟨t, e, hdeb, hdl, htT, hunp⟩ := hb9
    have hcr6 : I.debts[e].creditor = base + 6 := by
      have harc := harcs _ (List.getElem_mem e.2)
      simp only [Fin.getElem_fin] at hdeb ⊢
      rw [hdeb] at harc
      rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · revert harc
          have : ∀ p ∈ thm2Digraph, p.1 = 10 → p.2 = 11 := by decide
          have : ∀ p ∈ thm2Digraph, p.1 = 23 → p.2 = 24 := by decide
          intro harc; first | exact ‹∀ p ∈ thm2Digraph, p.1 = 10 → p.2 = 11› _ harc rfl |
            exact ‹∀ p ∈ thm2Digraph, p.1 = 23 → p.2 = 24› _ harc rfl
    -- By `hnb10_relay`, cumulative incoming of `base + 6` up to `t` equals cumulative cap up to
    -- `t`!
    have hsum_eq : (∑ τ ∈ Finset.Icc 1 t, I.incoming σ (base + 6) τ) =
        ∑ e' : Fin I.debts.length,
          if I.debts[e'].creditor = base + 6 ∧ I.debts[e'].start ≤ t then
            (I.debts[e'].amount : ℚ) else 0 := by
      have h1 : (∑ τ ∈ Finset.Icc 1 t, I.incoming σ (base + 6) τ) =
          ∑ τ ∈ Finset.Icc 1 t, ∑ e' : Fin I.debts.length,
            if I.debts[e'].creditor = base + 6 ∧ I.debts[e'].start = τ then
              (I.debts[e'].amount : ℚ) else 0 :=
        Finset.sum_congr rfl fun τ hτ =>
          hnb10_relay.2.2 τ (Finset.mem_Icc.mp hτ).1 (by have := (Finset.mem_Icc.mp hτ).2; omega)
      rw [h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro e' _
      by_cases hcr' : I.debts[e'].creditor = base + 6
      · have hst1 : 1 ≤ I.debts[e'].start :=
          (thm2PPFPRedCore_isWellFormed h2 hpos).2 _ (List.getElem_mem e'.2) |>.2.2.2.1
        by_cases hst : I.debts[e'].start ≤ t
        · simp only [hcr', hst, and_self, ↓reduceIte]
          rw [Finset.sum_eq_single I.debts[e'].start]
          · simp only [and_self, ↓reduceIte]
          · intro τ _ hne; simp only [Ne.symm hne, and_false, ↓reduceIte]
          · intro hnm; exact absurd (Finset.mem_Icc.mpr ⟨hst1, hst⟩) hnm
        · simp only [hcr', hst, and_false, ↓reduceIte]
          apply Finset.sum_eq_zero; intro τ hτ
          have := (Finset.mem_Icc.mp hτ).2
          have hne : I.debts[e'].start ≠ τ := by omega
          simp only [hne, and_false, ↓reduceIte]
      · simp only [hcr', false_and, ↓reduceIte, Finset.sum_const_zero]
    -- On the other hand, `∑_{τ≤t} incoming(base+6, τ) = ∑_{e': creditor=base+6} paidBy e' t`,
    -- where every term is `≤ (if start ≤ t then amount else 0)`, and term `e` is STRICTLY `<
    -- amount`!
    have hst_le : I.debts[e].start ≤ t :=
      ((thm2PPFPRedCore_isWellFormed h2 hpos).2 _ (List.getElem_mem e.2)).2.2.2.2.trans hdl
    have hstrict : (∑ τ ∈ Finset.Icc 1 t, I.incoming σ (base + 6) τ) <
        ∑ e' : Fin I.debts.length,
          if I.debts[e'].creditor = base + 6 ∧ I.debts[e'].start ≤ t then
            (I.debts[e'].amount : ℚ) else 0 := by
      dsimp only [IDMInstance.incoming_eq]
      rw [Finset.sum_comm]
      apply Finset.sum_lt_sum
      · intro e' _
        by_cases hcr' : I.debts[e'].creditor = base + 6
        · by_cases hst' : I.debts[e'].start ≤ t
          · simp only [hcr', hst', and_self, ↓reduceIte]
            have hle : (∑ τ ∈ Finset.Icc 1 t, σ e'.1 τ) ≤ I.totalPaid σ e' := by
              dsimp only [IDMInstance.totalPaid_eq, IDMInstance.paidBy_eq]
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro τ hτ; simp only [Finset.mem_Icc] at hτ ⊢; omega
              · intro τ hτ _
                exact hval.1.nonneg e' (Finset.mem_Icc.mp hτ).1 (Finset.mem_Icc.mp hτ).2
            exact hle.trans (hval.2.2.1 e')
          · simp only [hcr', hst', and_false, ↓reduceIte]
            exact le_of_eq (Finset.sum_eq_zero fun τ hτ =>
              hval.2.2.2.1 e' τ (Finset.mem_Icc.mp hτ).1
                (by have hτ2 := (Finset.mem_Icc.mp hτ).2; omega))
        · simp only [hcr', false_and, ↓reduceIte, Finset.sum_const_zero, le_refl]
      · exact ⟨e, Finset.mem_univ e, by
          simpa only [hcr6, hst_le, and_self, ↓reduceIte, IDMInstance.paidBy_eq] using hunp⟩
    linarith
  · -- Part 2: `¬ IsBankrupt m9 → ¬ IsBankrupt m7 → IsBankrupt m12`.
    intro hnb9 hnb7
    by_contra hnb12
    have hm9_relay := relay_exact_timing hval
      (v := base + 5) (by change base + 5 < 32; rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      (by rw [thm2PPFPRedCore_initAsset ds (base + 5)
            (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)]
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
      hnb9
      (fun t _ => thm2PPFPRedCore_relay_match ds
        (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) t)
    -- 1. Total `pairFlow(m7, m8, τ)` over `[1, T]` is `≤ n`, and equals `1` at every `t0_i`!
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
      let e0 : Fin I.debts.length := ⟨idx, hlt⟩
      set t0 := 10 * (i + 1) + off
      have ht0_le : t0 ≤ T := by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hpaid : (1 : ℚ) ≤ IDMInstance.paidBy σ idx t0 := by
        by_contra hlt1; push Not at hlt1
        exact hnb7 ⟨t0, e0, by simp [e0, heq], by simp [e0, heq], by omega,
          by simpa [e0, heq] using hlt1⟩
      have hzero_prev : ∀ τ ∈ Finset.Icc 1 (t0 - 1), σ idx τ = 0 := fun τ hτ =>
        hval.2.2.2.1 e0 τ (Finset.mem_Icc.mp hτ).1
          (by simp [e0, heq]; have := (Finset.mem_Icc.mp hτ).2; omega)
      have hp_eq : IDMInstance.paidBy σ idx t0 = σ idx t0 := by
        dsimp only [IDMInstance.paidBy_eq]
        have hsp : Finset.Icc 1 t0 = insert t0 (Finset.Icc 1 (t0 - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp; omega), Finset.sum_eq_zero hzero_prev, add_zero]
      rw [hp_eq] at hpaid
      calc (1 : ℚ) ≤ σ idx t0 := hpaid
        _ = (if I.debts[e0].debtor = base + 3 ∧ I.debts[e0].creditor = base + 4
              then σ e0.1 t0 else 0) := by simp [e0, heq]
        _ ≤ pairFlow I σ (base + 3) (base + 4) t0 :=
          Finset.single_le_sum (f := fun e' : Fin I.debts.length =>
            if I.debts[e'].debtor = base + 3 ∧
              I.debts[e'].creditor = base + 4 then σ e'.1 t0 else 0)
            (fun e' _ => by
              split_ifs
              · exact hval.1.nonneg e' (by omega) (by omega)
              · exact le_rfl) (Finset.mem_univ e0)
    -- 2. At `t0_i`, `incoming(m9, t0_i) = 0`, so `pairFlow(m8, m9, t0_i) = 0`,
    --    hence `pairFlow(m8, 1, t0_i) ≥ pairFlow(m7, m8, t0_i) ≥ 1`!
    have hm8p_at : ∀ i < n, (1 : ℚ) ≤ pairFlow I σ (base + 4) 1 (10 * (i + 1) + off) := by
      intro i hi
      set t0 := 10 * (i + 1) + off
      have ht0_1 : 1 ≤ t0 := by omega
      have ht0_T : t0 ≤ T := by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hm9_in0 : I.incoming σ (base + 5) t0 = 0 := by
        rw [hm9_relay.2.2 t0 ht0_1 (by omega),
          fin_debts_sum_eq_list_sum I
            (fun d => if d.creditor = base + 5 ∧ d.start = t0 then (d.amount : ℚ) else 0)]
        simp only [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, List.map_append, List.sum_append,
          list_sum_flatMap_Q]
        have hzero_list : ∀ L : List Debt,
            (∀ d ∈ L, ¬ (d.creditor = base + 5 ∧ d.start = t0)) →
            (L.map fun d => if d.creditor = base + 5 ∧
              d.start = t0 then (d.amount : ℚ) else 0).sum =
              0 := by
          intro L hL; apply List.sum_eq_zero; intro x hx
          rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩; simp [hL d hd]
        have hall : ∀ d ∈ I.debts, ¬ (d.creditor = base + 5 ∧ d.start = t0) := by
          intro d hd ⟨hcr, hst⟩
          simp only [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hd
          rcases hd with (((hr | ⟨j, _, hm⟩) | ((hr | ⟨j, _, hm⟩) | (rfl | rfl))) |
            ((hr | ⟨j, _, hm⟩) | (rfl | rfl))) <;>
            rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          all_goals first
            | (rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                dsimp only at hcr hst <;> omega)
            | (rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                dsimp only at hcr hst <;> omega)
            | (dsimp only at hcr hst; omega)
        have : (I.debts.map fun d =>
            if d.creditor = base + 5 ∧ d.start = t0 then (d.amount : ℚ) else 0).sum = 0 :=
          hzero_list I.debts hall
        simpa only [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, List.map_append, List.sum_append,
          list_sum_flatMap_Q] using this
      have hm8_in : I.incoming σ (base + 4) t0 =
          pairFlow I σ (base + 3) (base + 4) t0 + pairFlow I σ (base + 7) (base + 4) t0 := by
        rw [incoming_eq_sum_pairFlow I σ (base + 4) t0 [base + 3, base + 7] (by simp)
          (fun d hd hcr => by
            have harc := harcs d hd; rw [hcr] at harc
            rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (show ∀ p ∈ thm2Digraph, p.2 = 9 → p.1 ∈ [8, 12] by decide) _ harc rfl
            · exact (show ∀ p ∈ thm2Digraph, p.2 = 22 → p.1 ∈ [21, 25] by decide) _ harc rfl)]
        simp
      have hm8_out : I.outgoing σ (base + 4) t0 =
          pairFlow I σ (base + 4) 1 t0 + pairFlow I σ (base + 4) (base + 5) t0 := by
        rw [outgoing_eq_sum_pairFlow I σ (base + 4) t0 [1, base + 5]
          (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
          (fun d hd hdb => by
            have harc := harcs d hd; rw [hdb] at harc
            rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (show ∀ p ∈ thm2Digraph, p.1 = 9 → p.2 ∈ [1, 10] by decide) _ harc rfl
            · exact (show ∀ p ∈ thm2Digraph, p.1 = 22 → p.2 ∈ [1, 23] by decide) _ harc rfl)]
        simp
      have hm9_in_pf : I.incoming σ (base + 5) t0 = pairFlow I σ (base + 4) (base + 5) t0 := by
        rw [incoming_eq_sum_pairFlow I σ (base + 5) t0 [base + 4] (by simp)
          (fun d hd hcr => by
            have harc := harcs d hd; rw [hcr] at harc
            rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (show ∀ p ∈ thm2Digraph, p.2 = 10 → p.1 ∈ [9] by decide) _ harc rfl
            · exact (show ∀ p ∈ thm2Digraph, p.2 = 23 → p.1 ∈ [22] by decide) _ harc rfl)]
        simp
      have heq := hm8_red.2.2 t0 ht0_1 (by change t0 ≤ I.lifetime; rw [hlife]; exact ht0_T)
      have hnn := pairFlow_nonneg hval (base + 7) (base + 4) t0 ht0_1 (by omega)
      have h78 := hm78_at i hi
      linarith
    -- 3. Sum over `t ∈ Icc 1 T`: `∑ pairFlow(m8, 1) ≥ n`, while `∑ pairFlow(m7, m8) ≤ n`!
    --    And conservation on `{m8, m9, m10, m11}` gives:
    --    `cash(m9, T) + cash(m10, T) = ∑ pairFlow(m7, m8) - ∑ pairFlow(m8, 1) - ∑ pairFlow(m11,
    -- m12)`.
    have hsum_m8p : (n : ℚ) ≤ ∑ τ ∈ Finset.Icc 1 T, pairFlow I σ (base + 4) 1 τ := by
      let emb : Fin n ↪ ℕ := ⟨fun i => 10 * (i.1 + 1) + off, fun i j hij => Fin.ext (by
        dsimp only at hij; omega)⟩
      have hsub : Finset.univ.map emb ⊆ Finset.Icc 1 T := by
        intro x hx; rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
        rw [Finset.mem_Icc]
        change 1 ≤ 10 * (i.1 + 1) + off ∧ 10 * (i.1 + 1) + off ≤ 10 * n + 7
        have hi2 : i.1 < n := i.2
        rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      calc (n : ℚ) = ∑ _i : Fin n, (1 : ℚ) := by simp
        _ ≤ ∑ i : Fin n, pairFlow I σ (base + 4) 1 (emb i) :=
          Finset.sum_le_sum fun i _ => hm8p_at i.1 i.2
        _ = ∑ τ ∈ Finset.univ.map emb, pairFlow I σ (base + 4) 1 τ := (Finset.sum_map _ _ _).symm
        _ ≤ ∑ τ ∈ Finset.Icc 1 T, pairFlow I σ (base + 4) 1 τ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun τ hτ _ =>
            pairFlow_nonneg hval (base + 4) 1 τ (Finset.mem_Icc.mp hτ).1 (by
              have := (Finset.mem_Icc.mp hτ).2; omega)
    have hsum_m78_le : (∑ τ ∈ Finset.Icc 1 T, pairFlow I σ (base + 3) (base + 4) τ) ≤ (n : ℚ) := by
      unfold pairFlow
      rw [Finset.sum_comm]
      calc (∑ e : Fin I.debts.length, ∑ τ ∈ Finset.Icc 1 T,
              if I.debts[e].debtor = base + 3 ∧ I.debts[e].creditor = base + 4 then σ e.1 τ else 0)
          ≤ ∑ e : Fin I.debts.length,
              if I.debts[e].debtor = base + 3 ∧ I.debts[e].creditor = base + 4 then
                (I.debts[e].amount : ℚ) else 0 := by
            apply Finset.sum_le_sum; intro e _
            split_ifs
            · exact (by simpa [IDMInstance.totalPaid_eq, IDMInstance.paidBy_eq,
              hlife] using hval.2.2.1 e)
            · simp
        _ = (n : ℚ) := by
            rw [fin_debts_sum_eq_list_sum I (fun d =>
              if d.debtor = base + 3 ∧ d.creditor = base + 4 then (d.amount : ℚ) else 0)]
            simp only [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, List.map_append, List.sum_append,
              list_sum_flatMap_Q]
            rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, n]
    have hcons891011 :
        I.cash σ (base + 5) T + I.cash σ (base + 6) T =
          (∑ τ ∈ Finset.Icc 1 T, pairFlow I σ (base + 3) (base + 4) τ) -
          (∑ τ ∈ Finset.Icc 1 T, pairFlow I σ (base + 4) 1 τ) -
          (∑ τ ∈ Finset.Icc 1 T, pairFlow I σ (base + 7) (base + 8) τ) := by
      have hi9 : I.initAsset (base + 5) = 0 := by
        rw [thm2PPFPRedCore_initAsset ds (base + 5)
          (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)]
        rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hi10 : I.initAsset (base + 6) = 0 := by
        rw [thm2PPFPRedCore_initAsset ds (base + 6)
          (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)]
        rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq]
      simp only [hi9, hi10, Nat.cast_zero, add_zero, zero_add]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro τ hτ
      have hτ1 := (Finset.mem_Icc.mp hτ).1
      have hτT := (Finset.mem_Icc.mp hτ).2
      have heq8 := hm8_red.2.2 τ hτ1 (by change τ ≤ I.lifetime; rw [hlife]; exact hτT)
      have heq11 := hm11_red.2.2 τ hτ1 (by change τ ≤ I.lifetime; rw [hlife]; exact hτT)
      have h8in : I.incoming σ (base + 4) τ =
          pairFlow I σ (base + 3) (base + 4) τ + pairFlow I σ (base + 7) (base + 4) τ := by
        rw [incoming_eq_sum_pairFlow I σ (base + 4) τ [base + 3, base + 7] (by simp)
          (fun d hd hcr => by
            have harc := harcs d hd; rw [hcr] at harc
            rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (show ∀ p ∈ thm2Digraph, p.2 = 9 → p.1 ∈ [8, 12] by decide) _ harc rfl
            · exact (show ∀ p ∈ thm2Digraph, p.2 = 22 → p.1 ∈ [21, 25] by decide) _ harc rfl)]; simp
      have h8out : I.outgoing σ (base + 4) τ =
          pairFlow I σ (base + 4) 1 τ + pairFlow I σ (base + 4) (base + 5) τ := by
        rw [outgoing_eq_sum_pairFlow I σ (base + 4) τ [1, base + 5]
          (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
          (fun d hd hdb => by
            have harc := harcs d hd; rw [hdb] at harc
            rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (show ∀ p ∈ thm2Digraph, p.1 = 9 → p.2 ∈ [1, 10] by decide) _ harc rfl
            · exact (show ∀ p ∈ thm2Digraph, p.1 = 22 → p.2 ∈ [1, 23] by decide) _ harc rfl)]; simp
      have h9in : I.incoming σ (base + 5) τ = pairFlow I σ (base + 4) (base + 5) τ := by
        rw [incoming_eq_sum_pairFlow I σ (base + 5) τ [base + 4] (by simp)
          (fun d hd hcr => by
            have harc := harcs d hd; rw [hcr] at harc
            rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (show ∀ p ∈ thm2Digraph, p.2 = 10 → p.1 ∈ [9] by decide) _ harc rfl
            · exact (show ∀ p ∈ thm2Digraph, p.2 = 23 → p.1 ∈ [22] by decide) _ harc rfl)]; simp
      have h9out : I.outgoing σ (base + 5) τ = pairFlow I σ (base + 5) (base + 6) τ := by
        rw [outgoing_eq_sum_pairFlow I σ (base + 5) τ [base + 6] (by simp)
          (fun d hd hdb => by
            have harc := harcs d hd; rw [hdb] at harc
            rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (show ∀ p ∈ thm2Digraph, p.1 = 10 → p.2 ∈ [11] by decide) _ harc rfl
            · exact (show ∀ p ∈ thm2Digraph, p.1 = 23 → p.2 ∈ [24] by decide) _ harc rfl)]; simp
      have h10in : I.incoming σ (base + 6) τ = pairFlow I σ (base + 5) (base + 6) τ := by
        rw [incoming_eq_sum_pairFlow I σ (base + 6) τ [base + 5] (by simp)
          (fun d hd hcr => by
            have harc := harcs d hd; rw [hcr] at harc
            rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (show ∀ p ∈ thm2Digraph, p.2 = 11 → p.1 ∈ [10] by decide) _ harc rfl
            · exact (show ∀ p ∈ thm2Digraph, p.2 = 24 → p.1 ∈ [23] by decide) _ harc rfl)]; simp
      have h10out : I.outgoing σ (base + 6) τ = pairFlow I σ (base + 6) (base + 7) τ := by
        rw [outgoing_eq_sum_pairFlow I σ (base + 6) τ [base + 7] (by simp)
          (fun d hd hdb => by
            have harc := harcs d hd; rw [hdb] at harc
            rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (show ∀ p ∈ thm2Digraph, p.1 = 11 → p.2 ∈ [12] by decide) _ harc rfl
            · exact (show ∀ p ∈ thm2Digraph, p.1 = 24 → p.2 ∈ [25] by decide) _ harc rfl)]; simp
      have h11in : I.incoming σ (base + 7) τ = pairFlow I σ (base + 6) (base + 7) τ := by
        rw [incoming_eq_sum_pairFlow I σ (base + 7) τ [base + 6] (by simp)
          (fun d hd hcr => by
            have harc := harcs d hd; rw [hcr] at harc
            rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (show ∀ p ∈ thm2Digraph, p.2 = 12 → p.1 ∈ [11] by decide) _ harc rfl
            · exact (show ∀ p ∈ thm2Digraph, p.2 = 25 → p.1 ∈ [24] by decide) _ harc rfl)]; simp
      have h11out : I.outgoing σ (base + 7) τ =
          pairFlow I σ (base + 7) (base + 4) τ + pairFlow I σ (base + 7) (base + 8) τ := by
        rw [outgoing_eq_sum_pairFlow I σ (base + 7) τ [base + 4, base + 8] (by simp)
          (fun d hd hdb => by
            have harc := harcs d hd; rw [hdb] at harc
            rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (show ∀ p ∈ thm2Digraph, p.1 = 12 → p.2 ∈ [9, 13] by decide) _ harc rfl
            · exact (show ∀ p ∈ thm2Digraph, p.1 = 25 → p.2 ∈ [22, 26] by decide) _ harc rfl)]; simp
      linarith
    have hc9 : 0 ≤ I.cash σ (base + 5) T := hval.2.1 (base + 5)
      (by change base + 5 < 32; rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega) T (by omega)
    have hc10 : 0 ≤ I.cash σ (base + 6) T := hval.2.1 (base + 6)
      (by change base + 6 < 32; rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega) T (by omega)
    have hm1112_nn : 0 ≤ ∑ τ ∈ Finset.Icc 1 T, pairFlow I σ (base + 7) (base + 8) τ :=
      Finset.sum_nonneg fun τ hτ => pairFlow_nonneg hval (base + 7) (base + 8) τ
        (Finset.mem_Icc.mp hτ).1 (by have := (Finset.mem_Icc.mp hτ).2; omega)
    have hm1112_zero : (∑ τ ∈ Finset.Icc 1 T, pairFlow I σ (base + 7) (base + 8) τ) = 0 := by
      linarith
    -- Therefore `m12` receives `0` total incoming, so its total outgoing `≤ h = n / 2 < n`,
    -- contradicting `¬ IsBankrupt m12`!
    have hm12_due : (n : ℚ) ≤ ∑ τ ∈ Finset.Icc 1 T, I.outgoing σ (base + 8) τ := by
      have hd := sum_outgoing_ge_due hval hnb12 (t := T) (by omega)
      have htot : (∑ e : Fin I.debts.length,
          if I.debts[e].debtor = base + 8 ∧ I.debts[e].deadline ≤ T then
            (I.debts[e].amount : ℚ) else 0) = (n : ℚ) := by
        have hdrop : (∑ e : Fin I.debts.length,
            if I.debts[e].debtor = base + 8 ∧ I.debts[e].deadline ≤ T then
              (I.debts[e].amount : ℚ) else 0) =
            ∑ e : Fin I.debts.length,
              if I.debts[e].debtor = base + 8 then (I.debts[e].amount : ℚ) else 0 := by
          apply Finset.sum_congr rfl; intro e _
          have hdl : I.debts[e].deadline ≤ T := by
            rw [← hlife]
            exact I.le_lifetime_of_mem (by simp [Fin.getElem_fin])
          simp only [hdl, and_true]
        rw [hdrop, fin_debts_sum_eq_list_sum I (fun d =>
          if d.debtor = base + 8 then (d.amount : ℚ) else 0)]
        simp only [I, thm2PPFPRedCore_eq, thm2BranchDebts_eq, List.map_append, List.sum_append,
          list_sum_flatMap_Q]
        rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, n]
      linarith
    have hm12_cash := hval.2.1 (base + 8)
      (by change base + 8 < 32; rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega) T (by omega)
    dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq] at hm12_cash
    rw [Finset.sum_sub_distrib, add_zero] at hm12_cash
    have hi12 : I.initAsset (base + 8) = n / 2 := by
      rw [thm2PPFPRedCore_initAsset ds (base + 8)
        (by rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)]
      rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [n]
    have hm12_in_eq : (∑ τ ∈ Finset.Icc 1 T, I.incoming σ (base + 8) τ) =
        ∑ τ ∈ Finset.Icc 1 T, pairFlow I σ (base + 7) (base + 8) τ :=
      Finset.sum_congr rfl fun τ _ => by
        rw [incoming_eq_sum_pairFlow I σ (base + 8) τ [base + 7] (by simp)
          (fun d hd hcr => by
            have harc := harcs d hd; rw [hcr] at harc
            rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (show ∀ p ∈ thm2Digraph, p.2 = 13 → p.1 ∈ [12] by decide) _ harc rfl
            · exact (show ∀ p ∈ thm2Digraph, p.2 = 26 → p.1 ∈ [25] by decide) _ harc rfl)]; simp
    rw [hi12, hm12_in_eq, hm1112_zero] at hm12_cash
    have hlt : ((n / 2 : ℕ) : ℚ) < (n : ℚ) := by exact_mod_cast (show n / 2 < n by omega)
    linarith


end Papers.arxiv_2403_02198
