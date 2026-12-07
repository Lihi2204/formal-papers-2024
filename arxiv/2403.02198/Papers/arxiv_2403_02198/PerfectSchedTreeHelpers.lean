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

public import Papers.arxiv_2403_02198.PerfectSchedTreeDefs
public import Papers.arxiv_2403_02198.PerfectSchedDAGDefs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cumulative Flow & Gadget Helpers for Theorem 4 Soundness

Helper lemmas for the soundness direction of **Theorem 4** (`thm:perfsched multiditree`,
`tcs_idm.tex:1182-1343`).
-/

public section

namespace Papers.arxiv_2403_02198

open Cslib.Logic.PL

/-! ### Cumulative Pair Flow Helpers for Theorem 4 Soundness -/

/-- Total cumulative payment sent along all debts from debtor `u` to creditor `v` by time `t`. -/
@[expose] def cumFlow (I : IDMInstance) (σ : Schedule) (u v t : ℕ) : ℚ :=
  ∑ e : Fin I.debts.length,
    if I.debts[e].debtor = u ∧ I.debts[e].creditor = v then IDMInstance.paidBy σ e.1 t else 0

theorem cumFlow_eq (I : IDMInstance) (σ : Schedule) (u v t : ℕ) :
    cumFlow I σ u v t =
      ∑ e : Fin I.debts.length,
        if I.debts[e].debtor = u ∧ I.debts[e].creditor = v then IDMInstance.paidBy σ e.1 t
        else 0 := rfl

lemma cumFlow_mono {I : IDMInstance} {variant : PaymentVariant} {σ : Schedule}
    (hval : I.IsValidSchedule variant σ) (u v : ℕ) {t1 t2 : ℕ} (h12 : t1 ≤ t2)
    (ht2 : t2 ≤ I.lifetime) : cumFlow I σ u v t1 ≤ cumFlow I σ u v t2 := by
  unfold cumFlow
  apply Finset.sum_le_sum; intro e _
  split_ifs
  · dsimp only [IDMInstance.paidBy_eq]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h12)
    intro τ hτ _
    exact hval.1.nonneg e (Finset.mem_Icc.mp hτ).1 (le_trans (Finset.mem_Icc.mp hτ).2 ht2)
  · exact le_rfl

lemma thm4_paidBy_eq_zero_of_lt_start {I : IDMInstance} {variant : PaymentVariant} {σ : Schedule}
    (hval : I.IsValidSchedule variant σ) (e : Fin I.debts.length) {t : ℕ}
    (hlt : t < I.debts[e].start) : IDMInstance.paidBy σ e.1 t = 0 := by
  dsimp only [IDMInstance.paidBy_eq]
  apply Finset.sum_eq_zero; intro τ hτ
  have h1 := (Finset.mem_Icc.mp hτ).1
  have h2 := (Finset.mem_Icc.mp hτ).2
  exact hval.2.2.2.1 e τ h1 (by omega)

lemma paidBy_eq_amount_of_ge_deadline {I : IDMInstance} {variant : PaymentVariant}
    {σ : Schedule} (hval : I.IsValidSchedule variant σ)
    (hperf : ∀ (e : Fin I.debts.length) (t : ℕ), ¬ I.IsOverdue σ e t) (e : Fin I.debts.length)
    {t : ℕ} (hge : I.debts[e].deadline ≤ t) (ht : t ≤ I.lifetime) :
    IDMInstance.paidBy σ e.1 t = (I.debts[e].amount : ℚ) := by
  have hge_amt : (I.debts[e].amount : ℚ) ≤ IDMInstance.paidBy σ e.1 t := by
    by_contra hlt; push Not at hlt
    exact hperf e t ⟨hge, ht, hlt⟩
  have hle_amt : IDMInstance.paidBy σ e.1 t ≤ (I.debts[e].amount : ℚ) := by
    calc IDMInstance.paidBy σ e.1 t
        ≤ I.totalPaid σ e := by
          dsimp only [IDMInstance.paidBy_eq, IDMInstance.totalPaid_eq]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right ht)
            fun τ hτ _ => hval.1.nonneg e (Finset.mem_Icc.mp hτ).1 (Finset.mem_Icc.mp hτ).2
      _ ≤ (I.debts[e].amount : ℚ) := hval.2.2.1 e
  linarith

lemma paidBy_mem_zero_one_of_aon_unit {I : IDMInstance} {σ : Schedule}
    (hval : I.IsValidSchedule .AoN σ) (e : Fin I.debts.length) (hunit : I.debts[e].amount = 1)
    {t : ℕ} (ht : t ≤ I.lifetime) :
    IDMInstance.paidBy σ e.1 t = 0 ∨ IDMInstance.paidBy σ e.1 t = 1 := by
  by_cases hpos : ∃ τ ∈ Finset.Icc 1 t, σ e.1 τ ≠ 0
  · right
    obtain ⟨τ0, hτ0, hne0⟩ := hpos
    have h1 := (Finset.mem_Icc.mp hτ0).1
    have h2 := (Finset.mem_Icc.mp hτ0).2
    have htau_eq : σ e.1 τ0 = 1 := by
      rcases hval.1 e τ0 h1 (le_trans h2 ht) with h0 | hfull
      · exact absurd h0 hne0
      · rw [hfull, hunit, Nat.cast_one]
    have htot := hval.2.2.1 e
    rw [hunit, Nat.cast_one] at htot
    have hle : IDMInstance.paidBy σ e.1 t ≤ 1 := by
      calc IDMInstance.paidBy σ e.1 t
          ≤ I.totalPaid σ e := by
            dsimp only [IDMInstance.paidBy_eq, IDMInstance.totalPaid_eq]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right ht)
              fun τ hτ _ => hval.1.nonneg e (Finset.mem_Icc.mp hτ).1 (Finset.mem_Icc.mp hτ).2
        _ ≤ 1 := htot
    have hge : 1 ≤ IDMInstance.paidBy σ e.1 t := by
      dsimp only [IDMInstance.paidBy_eq]
      calc (1 : ℚ) = σ e.1 τ0 := htau_eq.symm
        _ ≤ ∑ τ ∈ Finset.Icc 1 t, σ e.1 τ :=
          Finset.single_le_sum (fun τ hτ =>
            hval.1.nonneg e (Finset.mem_Icc.mp hτ).1 (le_trans (Finset.mem_Icc.mp hτ).2 ht)) hτ0
    linarith
  · left
    push Not at hpos
    exact Finset.sum_eq_zero hpos

lemma cash_eq_init_add_cumIn_sub_cumOut (I : IDMInstance) (σ : Schedule) (v t : ℕ) :
    I.cash σ v t = (I.initAsset v : ℚ) +
      (∑ e : Fin I.debts.length, if I.debts[e].creditor =
        v then IDMInstance.paidBy σ e.1 t else 0) -
      (∑ e : Fin I.debts.length, if I.debts[e].debtor =
        v then IDMInstance.paidBy σ e.1 t else 0) := by
  dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq, IDMInstance.incoming_eq,
    IDMInstance.outgoing_eq, IDMInstance.paidBy_eq]
  simp only [add_zero]
  have h1 : (∑ τ ∈ Finset.Icc 1 t,
      ∑ e : Fin I.debts.length, if I.debts[e].creditor = v then σ e.1 τ else 0) =
      ∑ e : Fin I.debts.length, if I.debts[e].creditor =
        v then ∑ τ ∈ Finset.Icc 1 t, σ e.1 τ else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _
    split_ifs <;> simp
  have h2 : (∑ τ ∈ Finset.Icc 1 t,
      ∑ e : Fin I.debts.length, if I.debts[e].debtor = v then σ e.1 τ else 0) =
      ∑ e : Fin I.debts.length, if I.debts[e].debtor =
        v then ∑ τ ∈ Finset.Icc 1 t, σ e.1 τ else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _
    split_ifs <;> simp
  rw [Finset.sum_sub_distrib, h1, h2]; ring

lemma sum_subset_cash (I : IDMInstance) (σ : Schedule) (S : Finset ℕ) (t : ℕ) :
    (∑ v ∈ S, I.cash σ v t) =
      (∑ v ∈ S, (I.initAsset v : ℚ)) +
      (∑ e : Fin I.debts.length,
        if I.debts[e].debtor ∉ S ∧ I.debts[e].creditor ∈ S then IDMInstance.paidBy σ e.1 t else 0) -
      (∑ e : Fin I.debts.length,
        if I.debts[e].debtor ∈ S ∧
          I.debts[e].creditor ∉ S then IDMInstance.paidBy σ e.1 t else 0) := by
  have hsplit : ∀ v ∈ S, I.cash σ v t = (I.initAsset v : ℚ) +
      ((∑ e : Fin I.debts.length,
          if I.debts[e].creditor = v then IDMInstance.paidBy σ e.1 t else 0) -
       (∑ e : Fin I.debts.length,
          if I.debts[e].debtor = v then IDMInstance.paidBy σ e.1 t else 0)) := fun v _ => by
    rw [cash_eq_init_add_cumIn_sub_cumOut]; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    add_sub_assoc]
  congr 1
  rw [Finset.sum_comm (s := S), Finset.sum_comm (s := S), ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro e _
  have hc : (∑ v ∈ S, if I.debts[e].creditor = v then IDMInstance.paidBy σ e.1 t else 0) =
      if I.debts[e].creditor ∈ S then IDMInstance.paidBy σ e.1 t else 0 := by
    rw [Finset.sum_ite_eq]
  have hd : (∑ v ∈ S, if I.debts[e].debtor = v then IDMInstance.paidBy σ e.1 t else 0) =
      if I.debts[e].debtor ∈ S then IDMInstance.paidBy σ e.1 t else 0 := by
    rw [Finset.sum_ite_eq]
  rw [hc, hd]
  simp only [Fin.getElem_fin]
  by_cases h1 : I.debts[e.1].debtor ∈ S <;> by_cases h2 : I.debts[e.1].creditor ∈ S <;>
    simp [h1, h2]

lemma fin_sum_debts_eq_list_sum (I : IDMInstance) (f : Debt → ℚ) :
    (∑ e : Fin I.debts.length, f I.debts[e]) = (I.debts.map f).sum := by
  change (∑ e : Fin I.debts.length, f I.debts[e]) = (I.debts.map f).sum
  rw [Fin.sum_univ_def]
  conv_rhs => rw [← List.map_getElem_finRange (l := I.debts), List.map_map]
  rfl

private lemma list_sum_flatMap_Q' {α : Type} (L : List α) (g : α → List Debt) (f : Debt → ℚ) :
    ((L.flatMap g).map f).sum = (L.map fun x => ((g x).map f).sum).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [List.map_append, List.sum_append, ih]

lemma list_sum_range_eq_fin_Q (k : ℕ) (f : ℕ → ℚ) :
    ((List.range k).map f).sum = ∑ i : Fin k, f i.1 := by
  have h1 : ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih, Finset.sum_range_succ]
  rw [h1, Fin.sum_univ_eq_sum_range]

/-! ### Theorem 4 Soundness -/

/-- For a sorted list of strictly increasing timestamps separated by `≥ 2`, if `A(s) - E(s) = 1`
at every `s ∈ S` and `A(s+1) ≤ E(s+1)` at every `s ∈ S`, with `A, E` monotone and `E ≥ 0`, then
`A(max) ≥ |S|`. -/
private lemma sorted_gap2_staircase {A E : ℕ → ℚ}
    (hA_mono : ∀ t1 t2, t1 ≤ t2 → A t1 ≤ A t2)
    (hE_mono : ∀ t1 t2, t1 ≤ t2 → E t1 ≤ E t2)
    (hE_nn : ∀ t, 0 ≤ E t) :
    ∀ (ls : List ℕ),
      (∀ i j (hi : i < ls.length) (hj : j < ls.length), i < j → ls[i] + 2 ≤ ls[j]) →
      (∀ s ∈ ls, A s - E s = 1 ∧ A (s + 1) ≤ E (s + 1)) →
      ∀ (k : ℕ) (hk : k < ls.length),
        ((k + 1 : ℕ) : ℚ) ≤ A ls[k] ∧ ((k + 1 : ℕ) : ℚ) ≤ E (ls[k] + 1) := by
  intro ls hsep hcond k
  induction k with
  | zero =>
    intro hk
    have hc := hcond ls[0] (List.getElem_mem hk)
    have hnn := hE_nn ls[0]
    have hA1 : A ls[0] ≤ A (ls[0] + 1) := hA_mono _ _ (by omega)
    constructor <;> simp <;> linarith
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hgap : ls[k] + 2 ≤ ls[k + 1] := hsep k (k + 1) (by omega) hk (by omega)
    have hE_step : E (ls[k] + 1) ≤ E ls[k + 1] := hE_mono _ _ (by omega)
    have hc := hcond ls[k + 1] (List.getElem_mem hk)
    have hA1 : A ls[k + 1] ≤ A (ls[k + 1] + 1) := hA_mono _ _ (by omega)
    have hcast : ((k + 1 + 1 : ℕ) : ℚ) = ((k + 1 : ℕ) : ℚ) + 1 := by push_cast; ring
    constructor <;> linarith

lemma thm4_var_unique_w0 (Φ : CNF3Reg) :
    ∀ i < Φ.numVars, ∃! e : Fin (thm4RedCore Φ).debts.length,
      (thm4RedCore Φ).debts[e].debtor = 1 + 3 * i + 2 ∧ (thm4RedCore Φ).debts[e].creditor = 0 := by
  set I := thm4RedCore Φ
  set n := Φ.numVars
  set m := Φ.clauses.length
  intro i hi
  have hcnt : ((I.debts.filter fun d =>
      decide (d.debtor = 1 + 3 * i + 2 ∧ d.creditor = 0)).length) = 1 := by
    have hf : ∀ {α : Type} (ls : List α) (g : α → List Debt) (p : Debt → Bool),
        ((ls.flatMap g).filter p).length = (ls.map fun x => ((g x).filter p).length).sum := by
      intro α ls g p; induction ls with
      | nil => simp
      | cons a as ih => simp [List.filter_append, ih]
    simp only [I, thm4RedCore_eq, List.filter_append, List.length_append, hf]
    have hcl0 : ((List.range m).map fun j =>
        ((thm4ClauseDebts Φ j).filter fun d =>
          decide (d.debtor = 1 + 3 * i + 2 ∧ d.creditor = 0)).length).sum = 0 := by
      apply List.sum_eq_zero; intro x hx
      rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro d hd; simp only [decide_eq_true_eq]
      simp only [thm4ClauseDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_replicate, List.mem_flatMap] at hd
      rcases hd with (((rfl | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, _, hld⟩
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · rcases hld with rfl | rfl | rfl | rfl <;> (dsimp only; omega)
    rw [hcl0, add_zero]
    have hsum_r : ∀ (k : ℕ) (g : ℕ → ℕ),
        ((List.range k).map g).sum = ∑ j ∈ Finset.range k, g j := by
      intro k g; induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, ih, Finset.sum_range_succ]
    rw [hsum_r, Finset.sum_eq_single i]
    · dsimp only [thm4VarDebts_eq]; simp
    · intro i' _ hne
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro d hd; simp only [decide_eq_true_eq]
      simp only [thm4VarDebts_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
    · intro hnm; exact absurd (Finset.mem_range.mpr hi) hnm
  have hcard : (Finset.univ.filter fun e : Fin I.debts.length =>
      I.debts[e].debtor = 1 + 3 * i + 2 ∧ I.debts[e].creditor = 0).card = 1 := by
    have h1 : ∀ (L : List Debt) (p : Debt → Prop) [DecidablePred p],
        (Finset.univ.filter fun e : Fin L.length => p L[e]).card =
          (L.filter fun d => decide (p d)).length := by
      intro L p _; induction L with
      | nil => simp
      | cons d ds ih =>
        rw [List.filter_cons]
        have hc : (Finset.univ.filter fun e : Fin (d :: ds).length => p (d :: ds)[e]).card =
            (if p d then 1 else 0) +
            (Finset.univ.filter fun e : Fin ds.length => p ds[e]).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          simp only [List.length_cons, Fin.sum_univ_succ, Fin.getElem_fin, Fin.val_zero,
            List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
          congr 1; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [hc, ih]; by_cases h : p d <;> simp [h, add_comm]
    exact (h1 I.debts (fun d => d.debtor = 1 + 3 * i + 2 ∧ d.creditor = 0)).trans hcnt
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  refine ⟨e, ?_, fun e' he' => ?_⟩
  · have : e ∈ Finset.univ.filter fun e : Fin I.debts.length =>
        I.debts[e].debtor = 1 + 3 * i + 2 ∧ I.debts[e].creditor = 0 := by rw [he]; simp
    exact (Finset.mem_filter.mp this).2
  · have : e' ∈ Finset.univ.filter fun e : Fin I.debts.length =>
        I.debts[e].debtor = 1 + 3 * i + 2 ∧ I.debts[e].creditor = 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩
    rw [he, Finset.mem_singleton] at this; exact this

lemma thm4_var_unique_0w (Φ : CNF3Reg) :
    ∀ i < Φ.numVars, ∃! e : Fin (thm4RedCore Φ).debts.length,
      (thm4RedCore Φ).debts[e].debtor = 0 ∧ (thm4RedCore Φ).debts[e].creditor = 1 + 3 * i + 2 := by
  set I := thm4RedCore Φ
  set n := Φ.numVars
  set m := Φ.clauses.length
  intro i hi
  have hcnt : ((I.debts.filter fun d =>
      decide (d.debtor = 0 ∧ d.creditor = 1 + 3 * i + 2)).length) = 1 := by
    have hf : ∀ {α : Type} (ls : List α) (g : α → List Debt) (p : Debt → Bool),
        ((ls.flatMap g).filter p).length = (ls.map fun x => ((g x).filter p).length).sum := by
      intro α ls g p; induction ls with
      | nil => simp
      | cons a as ih => simp [List.filter_append, ih]
    simp only [I, thm4RedCore_eq, List.filter_append, List.length_append, hf]
    have hcl0 : ((List.range m).map fun j =>
        ((thm4ClauseDebts Φ j).filter fun d =>
          decide (d.debtor = 0 ∧ d.creditor = 1 + 3 * i + 2)).length).sum = 0 := by
      apply List.sum_eq_zero; intro x hx
      rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro d hd; simp only [decide_eq_true_eq]
      simp only [thm4ClauseDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_replicate, List.mem_flatMap] at hd
      rcases hd with (((rfl | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, _, hld⟩
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · rcases hld with rfl | rfl | rfl | rfl <;> (dsimp only; omega)
    rw [hcl0, add_zero]
    have hsum_r : ∀ (k : ℕ) (g : ℕ → ℕ),
        ((List.range k).map g).sum = ∑ j ∈ Finset.range k, g j := by
      intro k g; induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, ih, Finset.sum_range_succ]
    rw [hsum_r, Finset.sum_eq_single i]
    · dsimp only [thm4VarDebts_eq]; simp
    · intro i' _ hne
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro d hd; simp only [decide_eq_true_eq]
      simp only [thm4VarDebts_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
    · intro hnm; exact absurd (Finset.mem_range.mpr hi) hnm
  have hcard : (Finset.univ.filter fun e : Fin I.debts.length =>
      I.debts[e].debtor = 0 ∧ I.debts[e].creditor = 1 + 3 * i + 2).card = 1 := by
    have h1 : ∀ (L : List Debt) (p : Debt → Prop) [DecidablePred p],
        (Finset.univ.filter fun e : Fin L.length => p L[e]).card =
          (L.filter fun d => decide (p d)).length := by
      intro L p _; induction L with
      | nil => simp
      | cons d ds ih =>
        rw [List.filter_cons]
        have hc : (Finset.univ.filter fun e : Fin (d :: ds).length => p (d :: ds)[e]).card =
            (if p d then 1 else 0) +
            (Finset.univ.filter fun e : Fin ds.length => p ds[e]).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          simp only [List.length_cons, Fin.sum_univ_succ, Fin.getElem_fin, Fin.val_zero,
            List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
          congr 1; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [hc, ih]; by_cases h : p d <;> simp [h, add_comm]
    exact (h1 I.debts (fun d => d.debtor = 0 ∧ d.creditor = 1 + 3 * i + 2)).trans hcnt
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  refine ⟨e, ?_, fun e' he' => ?_⟩
  · have : e ∈ Finset.univ.filter fun e : Fin I.debts.length =>
        I.debts[e].debtor = 0 ∧ I.debts[e].creditor = 1 + 3 * i + 2 := by rw [he]; simp
    exact (Finset.mem_filter.mp this).2
  · have : e' ∈ Finset.univ.filter fun e : Fin I.debts.length =>
        I.debts[e].debtor = 0 ∧ I.debts[e].creditor = 1 + 3 * i + 2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩
    rw [he, Finset.mem_singleton] at this; exact this

lemma thm4_var_L_mid_le {Φ : CNF3Reg} (hΦ : Φ.IsValid) {σ : Schedule}
    (hval : (thm4RedCore Φ).IsValidScheduleWithBailout .AoN (fun _ => 0) σ)
    (hperf : ∀ (e : Fin (thm4RedCore Φ).debts.length) (t : ℕ), ¬ (thm4RedCore Φ).IsOverdue σ e t)
    (i : ℕ) (hi : i < Φ.numVars) :
    cumFlow (thm4RedCore Φ) σ (1 + 3 * i + 2) 0 (10 * i + 4) -
      cumFlow (thm4RedCore Φ) σ 0 (1 + 3 * i + 2) (10 * i + 4) ≤ 0 := by
  set I := thm4RedCore Φ
  set n := Φ.numVars
  set m := Φ.clauses.length
  set T := 10 * n
  have hlife : I.lifetime = T := thm4RedCore_lifetime hΦ
  have hrest := thm4RedCore_restriction hΦ
  have hunit : ∀ e : Fin I.debts.length, I.debts[e].amount = 1 := fun e =>
    hrest.2.2.1 _ (List.getElem_mem e.2)
  have hfull : ∀ (e : Fin I.debts.length) (t : ℕ), I.debts[e].deadline ≤ t → t ≤ T →
      IDMInstance.paidBy σ e.1 t = 1 := fun e t hdl ht => by
    have := paidBy_eq_amount_of_ge_deadline hval hperf e hdl (by rw [hlife]; exact ht)
    rwa [hunit e, Nat.cast_one] at this
  have hzero : ∀ (e : Fin I.debts.length) (t : ℕ), t < I.debts[e].start →
      IDMInstance.paidBy σ e.1 t = 0 := fun e t hlt => thm4_paidBy_eq_zero_of_lt_start hval e hlt
  let Sv : Finset ℕ := {1 + 3 * i, 1 + 3 * i + 1, 1 + 3 * i + 2}
  have hsum := sum_subset_cash I σ Sv (10 * i + 4)
  have hinit : (∑ v ∈ Sv, (I.initAsset v : ℚ)) = 1 := by
    have h12 : (1 + 3 * i : ℕ) ≠ 1 + 3 * i + 1 := by omega
    have h13 : (1 + 3 * i : ℕ) ≠ 1 + 3 * i + 2 := by omega
    have h23 : (1 + 3 * i + 1 : ℕ) ≠ 1 + 3 * i + 2 := by omega
    simp only [Sv, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h12, h13, h23,
      or_self, not_false_eq_true, Finset.sum_singleton]
    have ha0 : I.initAsset (1 + 3 * i) = 1 := by
      rw [thm4RedCore_initAsset]; split_ifs <;> omega
    have ha1 : I.initAsset (1 + 3 * i + 1) = 0 := by
      rw [thm4RedCore_initAsset]; split_ifs <;> omega
    have ha2 : I.initAsset (1 + 3 * i + 2) = 0 := by
      rw [thm4RedCore_initAsset]; split_ifs <;> omega
    rw [ha0, ha1, ha2]; norm_num
  have hcross_in : (∑ e : Fin I.debts.length,
      if I.debts[e].debtor ∉ Sv ∧ I.debts[e].creditor ∈ Sv
      then IDMInstance.paidBy σ e.1 (10 * i + 4) else 0) =
      cumFlow I σ 0 (1 + 3 * i + 2) (10 * i + 4) := by
    unfold cumFlow; apply Finset.sum_congr rfl; intro e _
    have hiff : (I.debts[e].debtor ∉ Sv ∧ I.debts[e].creditor ∈ Sv) ↔
        (I.debts[e].debtor = 0 ∧ I.debts[e].creditor = 1 + 3 * i + 2) := by
      simp only [Sv, Finset.mem_insert, Finset.mem_singleton, not_or]
      rcases thm4RedCore_debt_cases Φ I.debts[e] (List.getElem_mem e.2) with
        ⟨i', _, hvd⟩ | ⟨j', _, hcd⟩
      · simp only [thm4VarDebts_eq, List.mem_cons, List.not_mem_nil, or_false] at hvd
        rcases hvd with h | h | h | h | h | h | h | h <;> rw [h] <;> dsimp only <;> omega
      · simp only [thm4ClauseDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_replicate, List.mem_flatMap] at hcd
        rcases hcd with (((h | h) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, _, hld⟩
        · rw [h]; dsimp only; omega
        · rw [h]; dsimp only; omega
        · rw [h]; dsimp only; omega
        · rw [h]; dsimp only; omega
        · rcases hld with h | h | h | h <;> (rw [h]; dsimp only; omega)
    simp only [hiff]
  have hcross_out : (∑ e : Fin I.debts.length,
      if I.debts[e].debtor ∈ Sv ∧ I.debts[e].creditor ∉ Sv
      then IDMInstance.paidBy σ e.1 (10 * i + 4) else 0) =
      cumFlow I σ (1 + 3 * i + 2) 0 (10 * i + 4) := by
    unfold cumFlow; apply Finset.sum_congr rfl; intro e _
    have hiff : (I.debts[e].debtor ∈ Sv ∧ I.debts[e].creditor ∉ Sv) ↔
        (I.debts[e].debtor = 1 + 3 * i + 2 ∧ I.debts[e].creditor = 0) := by
      simp only [Sv, Finset.mem_insert, Finset.mem_singleton, not_or]
      rcases thm4RedCore_debt_cases Φ I.debts[e] (List.getElem_mem e.2) with
        ⟨i', _, hvd⟩ | ⟨j', _, hcd⟩
      · simp only [thm4VarDebts_eq, List.mem_cons, List.not_mem_nil, or_false] at hvd
        rcases hvd with h | h | h | h | h | h | h | h <;> rw [h] <;> dsimp only <;> omega
      · simp only [thm4ClauseDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_replicate, List.mem_flatMap] at hcd
        rcases hcd with (((h | h) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, _, hld⟩
        · rw [h]; dsimp only; omega
        · rw [h]; dsimp only; omega
        · rw [h]; dsimp only; omega
        · rw [h]; dsimp only; omega
        · rcases hld with h | h | h | h <;> (rw [h]; dsimp only; omega)
    simp only [hiff]
  have hcu : I.cash σ (1 + 3 * i) (10 * i + 4) = 1 := by
    rw [cash_eq_init_add_cumIn_sub_cumOut]
    have ha0 : I.initAsset (1 + 3 * i) = 1 := by
      rw [thm4RedCore_initAsset]; split_ifs <;> omega
    have hinc : (∑ e : Fin I.debts.length,
        if I.debts[e].creditor = 1 + 3 * i then IDMInstance.paidBy σ e.1 (10 * i + 4) else 0) =
        (I.debts.map fun d =>
          if d.creditor = 1 + 3 * i ∧ d.start ≤ 10 * i + 4 then (1 : ℚ) else 0).sum := by
      rw [← fin_sum_debts_eq_list_sum]
      apply Finset.sum_congr rfl; intro e _
      simp only [Fin.getElem_fin]
      by_cases hcr : I.debts[e.1].creditor = 1 + 3 * i
      · rcases thm4RedCore_debt_cases Φ I.debts[e.1] (List.getElem_mem e.2) with
          ⟨i', _, hvd⟩ | ⟨j', _, hcd⟩
        · simp only [thm4VarDebts_eq, List.mem_cons, List.not_mem_nil, or_false] at hvd
          rcases hvd with h | h | h | h | h | h | h | h
          · rw [h] at hcr; dsimp only at hcr; omega
          · rw [h] at hcr; dsimp only at hcr; omega
          · have hi' : i' = i := by rw [h] at hcr; dsimp only at hcr; omega
            subst i'
            have hf1 := hfull e (10 * i + 4) (by simp only [Fin.getElem_fin]; rw [h]) (by omega)
            have hst1 : I.debts[e.1].start ≤ 10 * i + 4 := by rw [h]
            simp only [hcr, hst1, hf1, and_self, ↓reduceIte]
          · have hi' : i' = i := by rw [h] at hcr; dsimp only at hcr; omega
            subst i'
            have hz1 := hzero e (10 * i + 4)
              (by simp only [Fin.getElem_fin]; rw [h]; dsimp only; omega)
            have hst1 : ¬ I.debts[e.1].start ≤ 10 * i + 4 := by rw [h]; dsimp only; omega
            simp only [hcr, hst1, hz1, and_false, ↓reduceIte]
          · rw [h] at hcr; dsimp only at hcr; omega
          · rw [h] at hcr; dsimp only at hcr; omega
          · rw [h] at hcr; dsimp only at hcr; omega
          · rw [h] at hcr; dsimp only at hcr; omega
        · simp only [thm4ClauseDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_replicate, List.mem_flatMap] at hcd
          rcases hcd with (((h | h) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, _, hld⟩
          · rw [h] at hcr; dsimp only at hcr; omega
          · rw [h] at hcr; dsimp only at hcr; omega
          · rw [h] at hcr; dsimp only at hcr; omega
          · rw [h] at hcr; dsimp only at hcr; omega
          · rcases hld with h | h | h | h <;> (rw [h] at hcr; dsimp only at hcr; omega)
      · simp [hcr]
    have hout : (∑ e : Fin I.debts.length,
        if I.debts[e].debtor = 1 + 3 * i then IDMInstance.paidBy σ e.1 (10 * i + 4) else 0) =
        (I.debts.map fun d =>
          if d.debtor = 1 + 3 * i ∧ d.start ≤ 10 * i + 4 then (1 : ℚ) else 0).sum := by
      rw [← fin_sum_debts_eq_list_sum]
      apply Finset.sum_congr rfl; intro e _
      simp only [Fin.getElem_fin]
      by_cases hdb : I.debts[e.1].debtor = 1 + 3 * i
      · rcases thm4RedCore_debt_cases Φ I.debts[e.1] (List.getElem_mem e.2) with
          ⟨i', _, hvd⟩ | ⟨j', _, hcd⟩
        · simp only [thm4VarDebts_eq, List.mem_cons, List.not_mem_nil, or_false] at hvd
          rcases hvd with h | h | h | h | h | h | h | h
          · have hi' : i' = i := by rw [h] at hdb; dsimp only at hdb; omega
            subst i'
            have hf1 := hfull e (10 * i + 4)
              (by simp only [Fin.getElem_fin]; rw [h]; dsimp only; omega) (by omega)
            have hst1 : I.debts[e.1].start ≤ 10 * i + 4 := by rw [h]; dsimp only; omega
            simp only [hdb, hst1, hf1, and_self, ↓reduceIte]
          · have hi' : i' = i := by rw [h] at hdb; dsimp only at hdb; omega
            subst i'
            have hz1 := hzero e (10 * i + 4)
              (by simp only [Fin.getElem_fin]; rw [h]; dsimp only; omega)
            have hst1 : ¬ I.debts[e.1].start ≤ 10 * i + 4 := by rw [h]; dsimp only; omega
            simp only [hdb, hst1, hz1, and_false, ↓reduceIte]
          · rw [h] at hdb; dsimp only at hdb; omega
          · rw [h] at hdb; dsimp only at hdb; omega
          · rw [h] at hdb; dsimp only at hdb; omega
          · rw [h] at hdb; dsimp only at hdb; omega
          · rw [h] at hdb; dsimp only at hdb; omega
          · rw [h] at hdb; dsimp only at hdb; omega
        · simp only [thm4ClauseDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_replicate, List.mem_flatMap] at hcd
          rcases hcd with (((h | h) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, _, hld⟩
          · rw [h] at hdb; dsimp only at hdb; omega
          · rw [h] at hdb; dsimp only at hdb; omega
          · rw [h] at hdb; dsimp only at hdb; omega
          · rw [h] at hdb; dsimp only at hdb; omega
          · rcases hld with h | h | h | h <;> (rw [h] at hdb; dsimp only at hdb; omega)
      · simp [hdb]
    have heval_in : (I.debts.map fun d =>
        if d.creditor = 1 + 3 * i ∧ d.start ≤ 10 * i + 4 then (1 : ℚ) else 0).sum = 1 := by
      simp only [I, thm4RedCore_eq, List.map_append, List.sum_append, list_sum_flatMap_Q']
      have hcl0 : ((List.range m).map fun j =>
          ((thm4ClauseDebts Φ j).map fun d =>
            if d.creditor = 1 + 3 * i ∧
              d.start ≤ 10 * i + 4 then (1 : ℚ) else 0).sum).sum = 0 := by
        apply List.sum_eq_zero; intro x hx; rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
        apply List.sum_eq_zero; intro y hy; rcases List.mem_map.mp hy with ⟨d, hd, rfl⟩
        simp only [thm4ClauseDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_replicate, List.mem_flatMap] at hd
        rcases hd with (((rfl | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, _, hld⟩
        · dsimp only; split_ifs <;> first | rfl | (exfalso; omega)
        · dsimp only; split_ifs <;> first | rfl | (exfalso; omega)
        · dsimp only; split_ifs <;> first | rfl | (exfalso; omega)
        · dsimp only; split_ifs <;> first | rfl | (exfalso; omega)
        · rcases hld with rfl | rfl | rfl | rfl <;>
            (dsimp only; split_ifs <;> first | rfl | (exfalso; omega))
      rw [hcl0, add_zero, list_sum_range_eq_fin_Q, Finset.sum_eq_single ⟨i, hi⟩]
      · dsimp only [thm4VarDebts_eq]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          show 1 + 3 * i + 1 ≠ 1 + 3 * i by omega, show 1 + 3 * i + 2 ≠ 1 + 3 * i by omega,
          show (0 : ℕ) ≠ 1 + 3 * i by omega, show ¬ (10 * i + 9 ≤ 10 * i + 4) by omega,
          show 10 * i + 4 ≤ 10 * i + 4 by omega, false_and, and_false, and_true, ↓reduceIte]
        norm_num
      · intro i' _ hne
        have hne' : i'.1 ≠ i := fun h => hne (Fin.ext h)
        apply List.sum_eq_zero; intro y hy; rcases List.mem_map.mp hy with ⟨d, hd, rfl⟩
        simp only [thm4VarDebts_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only; split_ifs <;> first | rfl | (exfalso; omega))
      · intro hnm; exact absurd (Finset.mem_univ _) hnm
    have heval_out : (I.debts.map fun d =>
        if d.debtor = 1 + 3 * i ∧ d.start ≤ 10 * i + 4 then (1 : ℚ) else 0).sum = 1 := by
      simp only [I, thm4RedCore_eq, List.map_append, List.sum_append, list_sum_flatMap_Q']
      have hcl0 : ((List.range m).map fun j =>
          ((thm4ClauseDebts Φ j).map fun d =>
            if d.debtor = 1 + 3 * i ∧ d.start ≤ 10 * i + 4 then (1 : ℚ) else 0).sum).sum = 0 := by
        apply List.sum_eq_zero; intro x hx; rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
        apply List.sum_eq_zero; intro y hy; rcases List.mem_map.mp hy with ⟨d, hd, rfl⟩
        simp only [thm4ClauseDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_replicate, List.mem_flatMap] at hd
        rcases hd with (((rfl | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, _, hld⟩
        · dsimp only; split_ifs <;> first | rfl | (exfalso; omega)
        · dsimp only; split_ifs <;> first | rfl | (exfalso; omega)
        · dsimp only; split_ifs <;> first | rfl | (exfalso; omega)
        · dsimp only; split_ifs <;> first | rfl | (exfalso; omega)
        · rcases hld with rfl | rfl | rfl | rfl <;>
            (dsimp only; split_ifs <;> first | rfl | (exfalso; omega))
      rw [hcl0, add_zero, list_sum_range_eq_fin_Q, Finset.sum_eq_single ⟨i, hi⟩]
      · dsimp only [thm4VarDebts_eq]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          show 1 + 3 * i + 1 ≠ 1 + 3 * i by omega, show 1 + 3 * i + 2 ≠ 1 + 3 * i by omega,
          show (0 : ℕ) ≠ 1 + 3 * i by omega, show ¬ (10 * i + 6 ≤ 10 * i + 4) by omega,
          show 10 * i + 1 ≤ 10 * i + 4 by omega, false_and, and_false, and_true, ↓reduceIte]
        norm_num
      · intro i' _ hne
        have hne' : i'.1 ≠ i := fun h => hne (Fin.ext h)
        apply List.sum_eq_zero; intro y hy; rcases List.mem_map.mp hy with ⟨d, hd, rfl⟩
        simp only [thm4VarDebts_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only; split_ifs <;> first | rfl | (exfalso; omega))
      · intro hnm; exact absurd (Finset.mem_univ _) hnm
    rw [ha0, hinc, hout, heval_in, heval_out]; norm_num
  have hcy : 0 ≤ I.cash σ (1 + 3 * i + 1) (10 * i + 4) :=
    hval.2.1 (1 + 3 * i + 1) (by dsimp [I, thm4RedCore_eq]; omega) (10 * i + 4)
      (by rw [hlife]; omega)
  have hcw : 0 ≤ I.cash σ (1 + 3 * i + 2) (10 * i + 4) :=
    hval.2.1 (1 + 3 * i + 2) (by dsimp [I, thm4RedCore_eq]; omega) (10 * i + 4)
      (by rw [hlife]; omega)
  have h12 : (1 + 3 * i : ℕ) ≠ 1 + 3 * i + 1 := by omega
  have h13 : (1 + 3 * i : ℕ) ≠ 1 + 3 * i + 2 := by omega
  have h23 : (1 + 3 * i + 1 : ℕ) ≠ 1 + 3 * i + 2 := by omega
  rw [hinit, hcross_in, hcross_out] at hsum
  simp only [Sv, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h12, h13, h23,
    or_self, not_false_eq_true, Finset.sum_singleton] at hsum
  linarith

lemma thm4_cl_bd_cash {Φ : CNF3Reg} (hΦ : Φ.IsValid) {σ : Schedule}
    (hval : (thm4RedCore Φ).IsValidScheduleWithBailout .AoN (fun _ => 0) σ)
    (hperf : ∀ (e : Fin (thm4RedCore Φ).debts.length) (t : ℕ), ¬ (thm4RedCore Φ).IsOverdue σ e t)
    (j : ℕ) (hj : j < Φ.clauses.length) (t : ℕ) (ht : t ≤ 10 * Φ.numVars) :
    let b := 1 + 3 * Φ.numVars + 4 * j
    let isLit : Bool := (Φ.clauses[j]).any fun l => decide (thm4LitTime Φ j l = t)
    (thm4RedCore Φ).cash σ b t = (if isLit then 0 else 1) ∧
    (thm4RedCore Φ).cash σ (b + 3) t = (if isLit then 1 else 0) := by
  intro b isLit
  set I := thm4RedCore Φ
  set n := Φ.numVars
  set m := Φ.clauses.length
  set T := 10 * n
  have hlife : I.lifetime = T := thm4RedCore_lifetime hΦ
  have hrest := thm4RedCore_restriction hΦ
  have hunit : ∀ e : Fin I.debts.length, I.debts[e].amount = 1 := fun e =>
    hrest.2.2.1 _ (List.getElem_mem e.2)
  have hfull : ∀ (e : Fin I.debts.length) (t : ℕ), I.debts[e].deadline ≤ t → t ≤ T →
      IDMInstance.paidBy σ e.1 t = 1 := fun e t hdl ht => by
    have := paidBy_eq_amount_of_ge_deadline hval hperf e hdl (by rw [hlife]; exact ht)
    rwa [hunit e, Nat.cast_one] at this
  have hzero : ∀ (e : Fin I.debts.length) (t : ℕ), t < I.debts[e].start →
      IDMInstance.paidBy σ e.1 t = 0 := fun e t hlt => thm4_paidBy_eq_zero_of_lt_start hval e hlt
  have hcj : Φ.clauses[j] ∈ Φ.clauses := List.getElem_mem hj
  have hnodup : (Φ.clauses[j]).Nodup := List.Nodup.of_map Prod.fst (hΦ.2.2.1 _ hcj).2.1
  have hlit_eval : ∀ (ls : List (Literal ℕ)), ls.Nodup → (∀ l ∈ ls, l ∈ Φ.clauses[j]) →
      (ls.map fun l =>
        (if thm4LitTime Φ j l + 1 ≤ t then (1 : ℚ) else 0) -
        (if thm4LitTime Φ j l ≤ t then (1 : ℚ) else 0)).sum =
      -(if ls.any fun l => decide (thm4LitTime Φ j l = t) then (1 : ℚ) else 0) := by
    intro ls hnd hsub
    induction ls with
    | nil => simp
    | cons l ls ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.sum_cons, List.any_cons,
        ih hnd.2 (fun x hx => hsub x (by simp [hx]))]
      by_cases heq : thm4LitTime Φ j l = t
      · have hno : (ls.any fun l' => decide (thm4LitTime Φ j l' = t)) = false := by
          rw [List.any_eq_false]; intro l' hl'
          simp only [decide_eq_true_eq]
          have hne : l ≠ l' := fun h => hnd.1 (h ▸ hl')
          have hsep := thm4LitTime_sep hΦ hj hj (hsub l (by simp)) (hsub l' (by simp [hl']))
            (Or.inr hne)
          omega
        rw [hno]; simp [heq, show ¬ t + 1 ≤ t by omega]
      · have hterm : (if thm4LitTime Φ j l + 1 ≤ t then (1 : ℚ) else 0) -
            (if thm4LitTime Φ j l ≤ t then (1 : ℚ) else 0) = 0 := by
          by_cases hle : thm4LitTime Φ j l ≤ t
          · have hlt : thm4LitTime Φ j l + 1 ≤ t := by omega
            simp [hle, hlt]
          · have hlt : ¬ thm4LitTime Φ j l + 1 ≤ t := by omega
            simp [hle, hlt]
        rw [hterm, zero_add, decide_eq_false heq, Bool.false_or]
  have hzero_ite : ∀ (P Q : Prop) [Decidable P] [Decidable Q], ¬ P → ¬ Q →
      (if P then (1 : ℚ) else 0) - (if Q then (1 : ℚ) else 0) = 0 := fun P Q _ _ hP hQ => by
    simp [hP, hQ]
  have hterm_b : I.cash σ b t = 1 +
      ((Φ.clauses[j]).map fun l =>
        (if thm4LitTime Φ j l + 1 ≤ t then (1 : ℚ) else 0) -
        (if thm4LitTime Φ j l ≤ t then (1 : ℚ) else 0)).sum := by
    rw [cash_eq_init_add_cumIn_sub_cumOut]
    have ha : I.initAsset b = 1 := by
      rw [thm4RedCore_initAsset]; split_ifs <;> omega
    have hnet : (∑ e : Fin I.debts.length,
          if I.debts[e].creditor = b then IDMInstance.paidBy σ e.1 t else 0) -
        (∑ e : Fin I.debts.length,
          if I.debts[e].debtor = b then IDMInstance.paidBy σ e.1 t else 0) =
        (I.debts.map fun d =>
          (if d.creditor = b ∧ d.start ≤ t then (1 : ℚ) else 0) -
          (if d.debtor = b ∧ d.start ≤ t then (1 : ℚ) else 0)).sum := by
      rw [← Finset.sum_sub_distrib, ← fin_sum_debts_eq_list_sum]
      apply Finset.sum_congr rfl; intro e _
      simp only [Fin.getElem_fin]
      by_cases htouch : I.debts[e.1].creditor = b ∨ I.debts[e.1].debtor = b
      · rcases thm4RedCore_debt_cases Φ I.debts[e.1] (List.getElem_mem e.2) with
          ⟨i', _, hvd⟩ | ⟨j', hj', hcd⟩
        · simp only [thm4VarDebts_eq, List.mem_cons, List.not_mem_nil, or_false] at hvd
          rcases hvd with h | h | h | h | h | h | h | h <;>
            (rw [h] at htouch; dsimp only [b] at htouch; omega)
        · simp only [thm4ClauseDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_replicate, List.mem_flatMap] at hcd
          rcases hcd with (((h | h) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨l, hl, hld⟩
          · rw [h] at htouch; dsimp only [b] at htouch; omega
          · rw [h] at htouch; dsimp only [b] at htouch; omega
          · rw [h] at htouch; dsimp only [b] at htouch; omega
          · rw [h] at htouch; dsimp only [b] at htouch; omega
          · rcases hld with h | h | h | h
            · have hst : I.debts[e.1].start = I.debts[e.1].deadline := by rw [h]
              by_cases hle : I.debts[e.1].start ≤ t
              · simp [hfull e t (by simp only [Fin.getElem_fin]; omega) ht, hle]
              · simp [hzero e t (by simp only [Fin.getElem_fin]; omega), hle]
            · have hst : I.debts[e.1].start = I.debts[e.1].deadline := by rw [h]
              by_cases hle : I.debts[e.1].start ≤ t
              · simp [hfull e t (by simp only [Fin.getElem_fin]; omega) ht, hle]
              · simp [hzero e t (by simp only [Fin.getElem_fin]; omega), hle]
            · rw [h] at htouch; dsimp only [b] at htouch; omega
            · rw [h] at htouch; dsimp only [b] at htouch; omega
      · push Not at htouch; simp [htouch.1, htouch.2]
    rw [ha, Nat.cast_one, add_sub_assoc, hnet]
    congr 1
    simp only [I, thm4RedCore_eq, List.map_append, List.sum_append, list_sum_flatMap_Q']
    have hv0 : ((List.range n).map fun i =>
        ((thm4VarDebts i).map fun d =>
          (if d.creditor = b ∧ d.start ≤ t then (1 : ℚ) else 0) -
          (if d.debtor = b ∧ d.start ≤ t then (1 : ℚ) else 0)).sum).sum = 0 := by
      apply List.sum_eq_zero; intro x hx; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      have hi' : i < Φ.numVars := List.mem_range.mp hi
      apply List.sum_eq_zero; intro y hy; rcases List.mem_map.mp hy with ⟨d, hd, rfl⟩
      simp only [thm4VarDebts_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (apply hzero_ite <;> (dsimp only [b]; omega))
    rw [hv0, zero_add, list_sum_range_eq_fin_Q, Finset.sum_eq_single ⟨j, hj⟩]
    · dsimp only [thm4ClauseDebts_eq]
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, list_sum_flatMap_Q']
      have hr0 : ∀ (k : ℕ) (d0 : Debt), d0.creditor ≠ b → d0.debtor ≠ b →
          ((List.replicate k d0).map fun d =>
            (if d.creditor = b ∧ d.start ≤ t then (1 : ℚ) else 0) -
            (if d.debtor = b ∧ d.start ≤ t then (1 : ℚ) else 0)).sum = 0 := by
        intro k d0 h1 h2; apply List.sum_eq_zero; intro y hy
        rcases List.mem_map.mp hy with ⟨d, hd, rfl⟩
        rw [(List.mem_replicate.mp hd).2]; simp [h1, h2]
      rw [hr0 _ _ (by dsimp [b]; omega) (by dsimp [b]; omega),
        hr0 _ _ (by dsimp [b]; omega) (by dsimp [b]; omega)]
      simp only [show 1 + 3 * Φ.numVars + 4 * j + 2 ≠ b by dsimp [b]; omega,
        show (0 : ℕ) ≠ b by dsimp [b]; omega, false_and, ↓reduceIte, sub_self, add_zero, zero_add]
      rw [List.getD_eq_getElem _ _ hj]
      congr 1; apply List.map_congr_left; intro l _
      simp only [show 1 + 3 * Φ.numVars + 4 * j = b from rfl,
        show b + 1 ≠ b by omega, show b + 3 ≠ b by omega,
        true_and, false_and, ↓reduceIte]
      ring
    · intro j' _ hne
      have hne' : j'.1 ≠ j := fun h => hne (Fin.ext h)
      apply List.sum_eq_zero; intro y hy; rcases List.mem_map.mp hy with ⟨d, hd, rfl⟩
      simp only [thm4ClauseDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_replicate, List.mem_flatMap] at hd
      rcases hd with (((rfl | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, _, hld⟩
      · apply hzero_ite <;> (dsimp only [b]; omega)
      · apply hzero_ite <;> (dsimp only [b]; omega)
      · apply hzero_ite <;> (dsimp only [b]; omega)
      · apply hzero_ite <;> (dsimp only [b]; omega)
      · rcases hld with rfl | rfl | rfl | rfl <;>
          (apply hzero_ite <;> (dsimp only [b]; omega))
    · intro hnm; exact absurd (Finset.mem_univ _) hnm
  have hterm_d : I.cash σ (b + 3) t =
      -((Φ.clauses[j]).map fun l =>
        (if thm4LitTime Φ j l + 1 ≤ t then (1 : ℚ) else 0) -
        (if thm4LitTime Φ j l ≤ t then (1 : ℚ) else 0)).sum := by
    rw [cash_eq_init_add_cumIn_sub_cumOut]
    have ha : I.initAsset (b + 3) = 0 := by
      rw [thm4RedCore_initAsset]; split_ifs <;> omega
    have hnet : (∑ e : Fin I.debts.length,
          if I.debts[e].creditor = b + 3 then IDMInstance.paidBy σ e.1 t else 0) -
        (∑ e : Fin I.debts.length,
          if I.debts[e].debtor = b + 3 then IDMInstance.paidBy σ e.1 t else 0) =
        (I.debts.map fun d =>
          (if d.creditor = b + 3 ∧ d.start ≤ t then (1 : ℚ) else 0) -
          (if d.debtor = b + 3 ∧ d.start ≤ t then (1 : ℚ) else 0)).sum := by
      rw [← Finset.sum_sub_distrib, ← fin_sum_debts_eq_list_sum]
      apply Finset.sum_congr rfl; intro e _
      simp only [Fin.getElem_fin]
      by_cases htouch : I.debts[e.1].creditor = b + 3 ∨ I.debts[e.1].debtor = b + 3
      · rcases thm4RedCore_debt_cases Φ I.debts[e.1] (List.getElem_mem e.2) with
          ⟨i', _, hvd⟩ | ⟨j', hj', hcd⟩
        · simp only [thm4VarDebts_eq, List.mem_cons, List.not_mem_nil, or_false] at hvd
          rcases hvd with h | h | h | h | h | h | h | h <;>
            (rw [h] at htouch; dsimp only [b] at htouch; omega)
        · simp only [thm4ClauseDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_replicate, List.mem_flatMap] at hcd
          rcases hcd with (((h | h) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨l, hl, hld⟩
          · rw [h] at htouch; dsimp only [b] at htouch; omega
          · rw [h] at htouch; dsimp only [b] at htouch; omega
          · rw [h] at htouch; dsimp only [b] at htouch; omega
          · rw [h] at htouch; dsimp only [b] at htouch; omega
          · rcases hld with h | h | h | h
            · rw [h] at htouch; dsimp only [b] at htouch; omega
            · rw [h] at htouch; dsimp only [b] at htouch; omega
            · have hst : I.debts[e.1].start = I.debts[e.1].deadline := by rw [h]
              by_cases hle : I.debts[e.1].start ≤ t
              · simp [hfull e t (by simp only [Fin.getElem_fin]; omega) ht, hle]
              · simp [hzero e t (by simp only [Fin.getElem_fin]; omega), hle]
            · have hst : I.debts[e.1].start = I.debts[e.1].deadline := by rw [h]
              by_cases hle : I.debts[e.1].start ≤ t
              · simp [hfull e t (by simp only [Fin.getElem_fin]; omega) ht, hle]
              · simp [hzero e t (by simp only [Fin.getElem_fin]; omega), hle]
      · push Not at htouch; simp [htouch.1, htouch.2]
    rw [ha, Nat.cast_zero, add_sub_assoc, zero_add, hnet]
    simp only [I, thm4RedCore_eq, List.map_append, List.sum_append, list_sum_flatMap_Q']
    have hv0 : ((List.range n).map fun i =>
        ((thm4VarDebts i).map fun d =>
          (if d.creditor = b + 3 ∧ d.start ≤ t then (1 : ℚ) else 0) -
          (if d.debtor = b + 3 ∧ d.start ≤ t then (1 : ℚ) else 0)).sum).sum = 0 := by
      apply List.sum_eq_zero; intro x hx; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      have hi' : i < Φ.numVars := List.mem_range.mp hi
      apply List.sum_eq_zero; intro y hy; rcases List.mem_map.mp hy with ⟨d, hd, rfl⟩
      simp only [thm4VarDebts_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (apply hzero_ite <;> (dsimp only [b]; omega))
    rw [hv0, zero_add, list_sum_range_eq_fin_Q, Finset.sum_eq_single ⟨j, hj⟩]
    · dsimp only [thm4ClauseDebts_eq]
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, list_sum_flatMap_Q']
      have hr0 : ∀ (k : ℕ) (d0 : Debt), d0.creditor ≠ b + 3 → d0.debtor ≠ b + 3 →
          ((List.replicate k d0).map fun d =>
            (if d.creditor = b + 3 ∧ d.start ≤ t then (1 : ℚ) else 0) -
            (if d.debtor = b + 3 ∧ d.start ≤ t then (1 : ℚ) else 0)).sum = 0 := by
        intro k d0 h1 h2; apply List.sum_eq_zero; intro y hy
        rcases List.mem_map.mp hy with ⟨d, hd, rfl⟩
        rw [(List.mem_replicate.mp hd).2]; simp [h1, h2]
      rw [hr0 _ _ (by dsimp [b]; omega) (by dsimp [b]; omega),
        hr0 _ _ (by dsimp [b]; omega) (by dsimp [b]; omega)]
      simp only [show 1 + 3 * Φ.numVars + 4 * j + 2 ≠ b + 3 by dsimp [b]; omega,
        show (0 : ℕ) ≠ b + 3 by dsimp [b]; omega, false_and, ↓reduceIte, sub_self, add_zero,
        zero_add]
      rw [List.getD_eq_getElem _ _ hj]
      have hneg : ∀ (L : List ℚ), (L.map Neg.neg).sum = -L.sum := by
        intro L; induction L with
        | nil => simp
        | cons a as ih => simp [ih]; ring
      rw [← hneg, List.map_map]
      congr 1; apply List.map_congr_left; intro l _
      simp only [Function.comp_def, show 1 + 3 * Φ.numVars + 4 * j + 3 = b + 3 from rfl,
        show 1 + 3 * Φ.numVars + 4 * j ≠ b + 3 by dsimp [b]; omega,
        show 1 + 3 * Φ.numVars + 4 * j + 1 ≠ b + 3 by dsimp [b]; omega,
        true_and, false_and, ↓reduceIte]
      ring
    · intro j' _ hne
      have hne' : j'.1 ≠ j := fun h => hne (Fin.ext h)
      apply List.sum_eq_zero; intro y hy; rcases List.mem_map.mp hy with ⟨d, hd, rfl⟩
      simp only [thm4ClauseDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_replicate, List.mem_flatMap] at hd
      rcases hd with (((rfl | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, _, hld⟩
      · apply hzero_ite <;> (dsimp only [b]; omega)
      · apply hzero_ite <;> (dsimp only [b]; omega)
      · apply hzero_ite <;> (dsimp only [b]; omega)
      · apply hzero_ite <;> (dsimp only [b]; omega)
      · rcases hld with rfl | rfl | rfl | rfl <;>
          (apply hzero_ite <;> (dsimp only [b]; omega))
    · intro hnm; exact absurd (Finset.mem_univ _) hnm
  have hev := hlit_eval Φ.clauses[j] hnodup (fun _ h => h)
  rw [hev] at hterm_b hterm_d
  dsimp only [isLit]
  by_cases h : ((Φ.clauses[j]).any fun l => decide (thm4LitTime Φ j l = t)) = true
  · simp only [h, ↓reduceIte, neg_neg] at hterm_b hterm_d ⊢
    exact ⟨by linarith, by linarith⟩
  · simp only [h, Bool.false_eq_true, ↓reduceIte, neg_zero, add_zero] at hterm_b hterm_d ⊢
    exact ⟨by linarith, by linarith⟩

lemma thm4_cl_pos {Φ : CNF3Reg} (hΦ : Φ.IsValid) {σ : Schedule}
    (hval : (thm4RedCore Φ).IsValidScheduleWithBailout .AoN (fun _ => 0) σ)
    (hperf : ∀ (e : Fin (thm4RedCore Φ).debts.length) (t : ℕ), ¬ (thm4RedCore Φ).IsOverdue σ e t)
    (hB_eq_ae : ∀ j < Φ.clauses.length, ∀ t ≤ 10 * Φ.numVars,
      cumFlow (thm4RedCore Φ) σ 0 (1 + 3 * Φ.numVars + 4 * j + 2) t -
        cumFlow (thm4RedCore Φ) σ (1 + 3 * Φ.numVars + 4 * j + 2) 0 t =
      (thm4RedCore Φ).cash σ (1 + 3 * Φ.numVars + 4 * j + 1) t +
        (thm4RedCore Φ).cash σ (1 + 3 * Φ.numVars + 4 * j + 2) t)
    {j : ℕ} (hj : j < Φ.clauses.length) :
    ∃ l ∈ Φ.clauses[j],
      0 < cumFlow (thm4RedCore Φ) σ 0 (1 + 3 * Φ.numVars + 4 * j + 2) (thm4LitTime Φ j l) -
          cumFlow (thm4RedCore Φ) σ (1 + 3 * Φ.numVars + 4 * j + 2) 0 (thm4LitTime Φ j l) := by
  set I := thm4RedCore Φ
  set n := Φ.numVars
  set T := 10 * n
  have hlife : I.lifetime = T := thm4RedCore_lifetime hΦ
  have hrest := thm4RedCore_restriction hΦ
  have hunit : ∀ e : Fin I.debts.length, I.debts[e].amount = 1 :=
    fun e => hrest.2.2.1 _ (List.getElem_mem e.2)
  have hpaid_le1 : ∀ (e : Fin I.debts.length) (t : ℕ), t ≤ T → IDMInstance.paidBy σ e.1 t ≤ 1 := by
    intro e t ht
    rcases paidBy_mem_zero_one_of_aon_unit hval e (hunit e) (t := t) (by rw [hlife]; exact ht)
      with h0 | h1 <;> linarith
  have hpaid_nn : ∀ (e : Fin I.debts.length) (t : ℕ), t ≤ T → 0 ≤ IDMInstance.paidBy σ e.1 t := by
    intro e t ht; dsimp only [IDMInstance.paidBy_eq]
    exact Finset.sum_nonneg fun τ hτ =>
      hval.1.nonneg e (Finset.mem_Icc.mp hτ).1 ((Finset.mem_Icc.mp hτ).2.trans (hlife ▸ ht))
  have hcum_le_count : ∀ u v t, t ≤ T →
      cumFlow I σ u v t ≤
        ((I.debts.filter fun d => decide (d.debtor = u ∧ d.creditor = v)).length : ℚ) := by
    intro u v t ht
    calc cumFlow I σ u v t
        ≤ ∑ e : Fin I.debts.length,
            if I.debts[e].debtor = u ∧ I.debts[e].creditor = v then (1 : ℚ) else 0 := by
          unfold cumFlow; apply Finset.sum_le_sum; intro e _
          split_ifs
          · exact hpaid_le1 e t ht
          · exact le_rfl
      _ = (I.debts.map fun d => if d.debtor = u ∧ d.creditor = v then (1 : ℚ) else 0).sum :=
          fin_sum_debts_eq_list_sum I (fun d => if d.debtor = u ∧
            d.creditor = v then (1 : ℚ) else 0)
      _ = ((I.debts.filter fun d => decide (d.debtor = u ∧ d.creditor = v)).length : ℚ) := by
          clear hperf hval; induction I.debts with
          | nil => simp
          | cons d ds ih =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
            by_cases h : d.debtor = u ∧ d.creditor = v <;> simp [h, add_comm]
  by_contra hno; push Not at hno
  set b := 1 + 3 * n + 4 * j
  have hcj : Φ.clauses[j] ∈ Φ.clauses := List.getElem_mem hj
  have hclen := (hΦ.2.2.1 _ hcj).1
  have hnodup : (Φ.clauses[j]).Nodup := List.Nodup.of_map Prod.fst (hΦ.2.2.1 _ hcj).2.1
  have hba_eq : ∀ t ≤ T,
      I.cash σ b t + I.cash σ (b + 1) t =
        1 + cumFlow I σ (b + 2) (b + 1) t - cumFlow I σ (b + 1) (b + 2) t := by
    intro t ht
    let Sba : Finset ℕ := {b, b + 1}
    have hsum := sum_subset_cash I σ Sba t
    have hinit : (∑ v ∈ Sba, (I.initAsset v : ℚ)) = 1 := by
      simp only [Sba, Finset.sum_insert, Finset.mem_singleton, show b ≠ b + 1 by omega,
        not_false_eq_true, Finset.sum_singleton]
      have ha0 : I.initAsset b = 1 := by rw [thm4RedCore_initAsset]; split_ifs <;> omega
      have ha1 : I.initAsset (b + 1) = 0 := by rw [thm4RedCore_initAsset]; split_ifs <;> omega
      rw [ha0, ha1]; norm_num
    have hcin : (∑ e : Fin I.debts.length,
        if I.debts[e].debtor ∉ Sba ∧ I.debts[e].creditor ∈ Sba
        then IDMInstance.paidBy σ e.1 t else 0) = cumFlow I σ (b + 2) (b + 1) t := by
      unfold cumFlow; apply Finset.sum_congr rfl; intro e _
      have hiff : (I.debts[e].debtor ∉ Sba ∧ I.debts[e].creditor ∈ Sba) ↔
          (I.debts[e].debtor = b + 2 ∧ I.debts[e].creditor = b + 1) := by
        simp only [Sba, Finset.mem_insert, Finset.mem_singleton, not_or]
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
        if I.debts[e].debtor ∈ Sba ∧ I.debts[e].creditor ∉ Sba
        then IDMInstance.paidBy σ e.1 t else 0) = cumFlow I σ (b + 1) (b + 2) t := by
      unfold cumFlow; apply Finset.sum_congr rfl; intro e _
      have hiff : (I.debts[e].debtor ∈ Sba ∧ I.debts[e].creditor ∉ Sba) ↔
          (I.debts[e].debtor = b + 1 ∧ I.debts[e].creditor = b + 2) := by
        simp only [Sba, Finset.mem_insert, Finset.mem_singleton, not_or]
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
    rw [hinit, hcin, hcout] at hsum
    simp only [Sba, Finset.sum_insert, Finset.mem_singleton, show b ≠ b + 1 by omega,
      not_false_eq_true, Finset.sum_singleton] at hsum
    exact hsum
  let A : ℕ → ℚ := fun t => cumFlow I σ (b + 1) (b + 2) (min t T)
  let E : ℕ → ℚ := fun t => cumFlow I σ (b + 2) (b + 1) (min t T)
  have hA_mono : ∀ t1 t2, t1 ≤ t2 → A t1 ≤ A t2 := fun t1 t2 h12 =>
    cumFlow_mono hval _ _ (min_le_min_right T h12) (by rw [hlife]; exact Nat.min_le_right _ _)
  have hE_mono : ∀ t1 t2, t1 ≤ t2 → E t1 ≤ E t2 := fun t1 t2 h12 =>
    cumFlow_mono hval _ _ (min_le_min_right T h12) (by rw [hlife]; exact Nat.min_le_right _ _)
  have hE_nn : ∀ t, 0 ≤ E t := fun t => Finset.sum_nonneg fun e _ => by
    split_ifs
    · exact hpaid_nn e (min t T) (Nat.min_le_right _ _)
    · exact le_rfl
  have hcond_s : ∀ l ∈ Φ.clauses[j],
      A (thm4LitTime Φ j l) - E (thm4LitTime Φ j l) = 1 ∧
      A (thm4LitTime Φ j l + 1) ≤ E (thm4LitTime Φ j l + 1) := by
    intro l hl
    set s := thm4LitTime Φ j l
    have htb := thm4LitTime_bounds hΦ hj hl
    have hsT : s ≤ T := by omega
    have hs1T : s + 1 ≤ T := by omega
    have hca_nn : 0 ≤ I.cash σ (b + 1) s :=
      hval.2.1 (b + 1) (by dsimp [I, thm4RedCore_eq, b]; omega) s (by rw [hlife]; exact hsT)
    have hce_nn : 0 ≤ I.cash σ (b + 2) s :=
      hval.2.1 (b + 2) (by dsimp [I, thm4RedCore_eq, b]; omega) s (by rw [hlife]; exact hsT)
    have hae_le : I.cash σ (b + 1) s + I.cash σ (b + 2) s ≤ 0 := by
      rw [← hB_eq_ae j hj s hsT]; exact hno l hl
    have hca0 : I.cash σ (b + 1) s = 0 := by linarith
    have hcb0 : I.cash σ b s = 0 := by
      have h1 := (thm4_cl_bd_cash hΦ hval hperf j hj s hsT).1
      have hany : ((Φ.clauses[j]).any fun l' => decide (thm4LitTime Φ j l' = s)) = true :=
        List.any_eq_true.mpr ⟨l, hl, by simp [s]⟩
      simpa [hany] using h1
    have hcb1 : I.cash σ b (s + 1) = 1 := by
      have h1 := (thm4_cl_bd_cash hΦ hval hperf j hj (s + 1) hs1T).1
      have hany : ((Φ.clauses[j]).any fun l' => decide (thm4LitTime Φ j l' = s + 1)) = false := by
        rw [List.any_eq_false]; intro l' hl'; simp only [decide_eq_true_eq]
        by_cases hll' : l = l'
        · subst hll'; omega
        · have := thm4LitTime_sep hΦ hj hj hl hl' (Or.inr hll'); omega
      simpa [hany] using h1
    have hca1_nn : 0 ≤ I.cash σ (b + 1) (s + 1) :=
      hval.2.1 (b + 1) (by dsimp [I, thm4RedCore_eq, b]; omega) (s + 1) (by rw [hlife]; exact hs1T)
    have hba0 := hba_eq s hsT
    have hba1 := hba_eq (s + 1) hs1T
    dsimp only [A, E]
    rw [Nat.min_eq_left hsT, Nat.min_eq_left hs1T]
    exact ⟨by linarith, by linarith⟩
  let ts : Finset ℕ := (Φ.clauses[j].map (thm4LitTime Φ j)).toFinset
  have hts_card : ts.card = Φ.clauses[j].length := by
    rw [List.toFinset_card_of_nodup, List.length_map]
    rw [List.nodup_map_iff_inj_on hnodup]
    intro l1 hl1 l2 hl2 heq
    by_contra hne
    have := thm4LitTime_sep hΦ hj hj hl1 hl2 (Or.inr hne); omega
  let ls : List ℕ := ts.sort (· ≤ ·)
  have hls_len : ls.length = Φ.clauses[j].length := by rw [Finset.length_sort, hts_card]
  have hls_mem : ∀ s ∈ ls, ∃ l ∈ Φ.clauses[j], thm4LitTime Φ j l = s := by
    intro s hs; rw [Finset.mem_sort, List.mem_toFinset, List.mem_map] at hs; exact hs
  have hls_sep : ∀ i1 i2 (h1 : i1 < ls.length) (h2 : i2 < ls.length), i1 < i2 →
      ls[i1] + 2 ≤ ls[i2] := by
    intro i1 i2 h1 h2 h12
    have hle : ls[i1] ≤ ls[i2] :=
      List.pairwise_iff_getElem.mp (Finset.pairwise_sort ts (· ≤ ·)) i1 i2 h1 h2 h12
    have hne : ls[i1] ≠ ls[i2] :=
      (List.nodup_iff_injective_getElem.mp (Finset.sort_nodup _ _)).ne
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega :
          (⟨i1, h1⟩ : Fin _) ≠ ⟨i2, h2⟩)
    obtain ⟨l1, hl1, he1⟩ := hls_mem ls[i1] (List.getElem_mem h1)
    obtain ⟨l2, hl2, he2⟩ := hls_mem ls[i2] (List.getElem_mem h2)
    have hll : l1 ≠ l2 := fun h => hne (by rw [← he1, ← he2, h])
    have hsep := thm4LitTime_sep hΦ hj hj hl1 hl2 (Or.inr hll)
    omega
  have hls_cond : ∀ s ∈ ls, A s - E s = 1 ∧ A (s + 1) ≤ E (s + 1) := fun s hs => by
    obtain ⟨l, hl, rfl⟩ := hls_mem s hs; exact hcond_s l hl
  have hpos_len : 0 < ls.length := by omega
  have hge_k := (sorted_gap2_staircase hA_mono hE_mono hE_nn ls hls_sep hls_cond
    (ls.length - 1) (by omega)).1
  have hA_ub : A ls[ls.length - 1] ≤ ((Φ.clauses[j].length - 1 : ℕ) : ℚ) := by
    have hle := hcum_le_count (b + 1) (b + 2) (min ls[ls.length - 1] T) (Nat.min_le_right _ _)
    have hcnt : (I.debts.filter fun d =>
        decide (d.debtor = b + 1 ∧ d.creditor = b + 2)).length = Φ.clauses[j].length - 1 := by
      have hf : ∀ {α : Type} (L : List α) (g : α → List Debt) (p : Debt → Bool),
          ((L.flatMap g).filter p).length = (L.map fun x => ((g x).filter p).length).sum := by
        intro α L g p; induction L with
        | nil => simp
        | cons a as ih => simp [List.filter_append, ih]
      simp only [I, thm4RedCore_eq, List.filter_append, List.length_append, hf]
      have hv0 : ((List.range n).map fun i =>
          ((thm4VarDebts i).filter fun d =>
            decide (d.debtor = b + 1 ∧ d.creditor = b + 2)).length).sum = 0 := by
        apply List.sum_eq_zero; intro x hx; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
        have hi' := List.mem_range.mp hi
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro d hd
        simp only [decide_eq_true_eq]
        simp only [thm4VarDebts_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [b]; omega)
      rw [hv0, zero_add]
      have hsum_r : ∀ (k : ℕ) (g : ℕ → ℕ),
          ((List.range k).map g).sum = ∑ r ∈ Finset.range k, g r := by
        intro k g; induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, ih, Finset.sum_range_succ]
      rw [hsum_r, Finset.sum_eq_single j]
      · dsimp only [thm4ClauseDebts_eq]
        simp only [List.filter_append, List.length_append, hf]
        have h1 : (List.replicate ((Φ.clauses.getD j []).length - 1)
            (⟨b + 1, b + 2, 1, 1, T⟩ : Debt) |>.filter fun d =>
            decide (d.debtor = b + 1 ∧ d.creditor = b + 2)).length =
            (Φ.clauses.getD j []).length - 1 := by
          rw [List.filter_eq_self.mpr (fun d hd => by rw [(List.mem_replicate.mp hd).2]; simp),
            List.length_replicate]
        have h2 : (List.replicate ((Φ.clauses.getD j []).length - 1)
            (⟨b + 2, b + 1, 1, 1, T⟩ : Debt) |>.filter fun d =>
            decide (d.debtor = b + 1 ∧ d.creditor = b + 2)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro d hd; rw [(List.mem_replicate.mp hd).2]; simp only [decide_eq_true_eq]; omega
        have h3 : ((Φ.clauses.getD j []).map fun l =>
            (([⟨b, b + 1, 1, thm4LitTime Φ j l, thm4LitTime Φ j l⟩,
              ⟨b + 1, b, 1, thm4LitTime Φ j l + 1, thm4LitTime Φ j l + 1⟩,
              ⟨b + 2, b + 3, 1, thm4LitTime Φ j l, thm4LitTime Φ j l⟩,
              ⟨b + 3, b + 2, 1, thm4LitTime Φ j l + 1, thm4LitTime Φ j l + 1⟩] : List Debt).filter
              fun d => decide (d.debtor = b + 1 ∧ d.creditor = b + 2)).length).sum = 0 := by
          apply List.sum_eq_zero; intro x hx; rcases List.mem_map.mp hx with ⟨l, _, rfl⟩
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro d hd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl <;> (simp only [decide_eq_true_eq]; omega)
        dsimp only [b, T, n] at h1 h2 h3 ⊢
        rw [h1, h2, h3, List.getD_eq_getElem _ _ hj]
        simp
      · intro j' _ hne
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro d hd
        simp only [decide_eq_true_eq]
        simp only [thm4ClauseDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_replicate, List.mem_flatMap] at hd
        rcases hd with (((rfl | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, _, hld⟩
        · dsimp only [b]; omega
        · dsimp only [b]; omega
        · dsimp only [b]; omega
        · dsimp only [b]; omega
        · rcases hld with rfl | rfl | rfl | rfl <;> (dsimp only [b]; omega)
      · intro hnm; exact absurd (Finset.mem_range.mpr hj) hnm
    rw [hcnt] at hle; exact hle
  have hlt_cast : ((Φ.clauses[j].length - 1 : ℕ) : ℚ) < ((ls.length - 1 + 1 : ℕ) : ℚ) := by
    exact_mod_cast (show Φ.clauses[j].length - 1 < ls.length - 1 + 1 by omega)
  linarith


end Papers.arxiv_2403_02198
