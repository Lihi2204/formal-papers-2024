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

public import CslibFrontier.Computability.Complexity.Classes.NP
public import Papers.arxiv_2403_02198.Defs
public import Papers.arxiv_2403_02198.TimestampCompression

public import Papers.arxiv_2403_02198.FPSmallWitness

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma 1: Polynomial-Time Compressed Schedule Verifier

Formalizes Lemma 1 (`lem:polyverif`, `tcs_idm.tex:486`): pure natural-number verification and
bankruptcy counting for schedules and bailouts on timestamp-compressed instances `compressIDM I`.
-/

public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Finset Turing.MultiTapeTM ComputableInPolyTime
open IDMInstance (paidBy)
open scoped Nat

/-! ### Well-Formedness Check and Pure-ℕ Schedule Evaluation -/

/-- Default fallback debt for total list indexing. -/
@[expose] def defaultDebt : Debt := ⟨0, 0, 1, 1, 1⟩

/-- Polynomial-time Boolean check deciding `IDMInstance.IsWellFormed`. -/
@[expose] def isWellFormedBool (I : IDMInstance) : Bool :=
  decide (I.initAssets.length = I.numNodes) &&
    I.debts.all fun d =>
      decide (d.debtor < I.numNodes ∧ d.creditor < I.numNodes ∧
        1 ≤ d.amount ∧ 1 ≤ d.start ∧ d.start ≤ d.deadline)

lemma isWellFormedBool_eq_true_iff (I : IDMInstance) :
    isWellFormedBool I = true ↔ I.IsWellFormed := by
  change (decide (I.initAssets.length = I.numNodes) &&
      I.debts.all fun d => decide (d.debtor < I.numNodes ∧ d.creditor < I.numNodes ∧
        1 ≤ d.amount ∧ 1 ≤ d.start ∧ d.start ≤ d.deadline)) = true ↔
    I.initAssets.length = I.numNodes ∧
      ∀ d ∈ I.debts, d.debtor < I.numNodes ∧ d.creditor < I.numNodes ∧
        1 ≤ d.amount ∧ 1 ≤ d.start ∧ d.start ≤ d.deadline
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]

private lemma polyTime_idIDM :
    ComputableInPolyTime (fun I : IDMInstance => I) encIDM encIDM := by fun_prop

private lemma polyTime_initAssets :
    ComputableInPolyTime (fun I : IDMInstance => I.initAssets) encIDM (encList encNat) :=
  encIDM_initAssets_polyTime polyTime_idIDM

private lemma polyTime_debts :
    ComputableInPolyTime (fun I : IDMInstance => I.debts) encIDM (encList encDebt) :=
  encIDM_debts_polyTime polyTime_idIDM

private lemma polyTime_numNodes :
    ComputableInPolyTime (fun I : IDMInstance => I.numNodes) encIDM encNat :=
  encIDM_numNodes_polyTime polyTime_idIDM

private lemma polyTime_initAssets_len :
    ComputableInPolyTime (fun I : IDMInstance => I.initAssets.length) encIDM encUnary :=
  (ComputableInPolyTime.length_list encNat).comp polyTime_initAssets

private lemma polyTime_debts_len :
    ComputableInPolyTime (fun I : IDMInstance => I.debts.length) encIDM encUnary :=
  (ComputableInPolyTime.length_list encDebt).comp polyTime_debts

theorem computableInPolyTime_isWellFormedBool :
    ComputableInPolyTime isWellFormedBool encIDM encBool := by
  unfold isWellFormedBool
  have h1 : ComputableInPolyTime (fun I : IDMInstance => decide (I.initAssets.length = I.numNodes))
      encIDM encBool := by
    have hlen : ComputableInPolyTime (fun I : IDMInstance => I.initAssets.length) encIDM encNat :=
      unary_to_binary.comp polyTime_initAssets_len
    have hnn := polyTime_numNodes
    fun_prop
  have h2 : ComputableInPolyTime
      (fun I : IDMInstance => I.debts.all fun d =>
        decide (d.debtor < I.numNodes ∧ d.creditor < I.numNodes ∧
          1 ≤ d.amount ∧ 1 ≤ d.start ∧ d.start ≤ d.deadline))
      encIDM encBool := by
    refine ComputableInPolyTime.allWithInput polyTime_debts ?_
    have hnn : ComputableInPolyTime (fun p : IDMInstance × Debt => p.1.numNodes)
        (encPair encIDM encDebt) encNat := polyTime_numNodes.comp (fst _ _)
    have hdeb : ComputableInPolyTime (fun p : IDMInstance × Debt => p.2.debtor)
        (encPair encIDM encDebt) encNat := encDebt_debtor_polyTime (snd _ _)
    have hcred : ComputableInPolyTime (fun p : IDMInstance × Debt => p.2.creditor)
        (encPair encIDM encDebt) encNat := encDebt_creditor_polyTime (snd _ _)
    have hamt : ComputableInPolyTime (fun p : IDMInstance × Debt => p.2.amount)
        (encPair encIDM encDebt) encNat := encDebt_amount_polyTime (snd _ _)
    have hst : ComputableInPolyTime (fun p : IDMInstance × Debt => p.2.start)
        (encPair encIDM encDebt) encNat := encDebt_start_polyTime (snd _ _)
    have hdl : ComputableInPolyTime (fun p : IDMInstance × Debt => p.2.deadline)
        (encPair encIDM encDebt) encNat := encDebt_deadline_polyTime (snd _ _)
    fun_prop
  fun_prop

/-- Pure-`ℕ` cumulative numerator paid toward debt `e` over times `1, …, t`. -/
@[expose] def paidByNat (W : List (List ℕ)) (e t : ℕ) : ℕ :=
  ((List.range t).map fun τ => tableEntry W e (τ + 1)).sum

/-- Pure-`ℕ` cumulative incoming payment numerator to bank `v` over times `1, …, t`. -/
@[expose] def incomingByNat (J : IDMInstance) (W : List (List ℕ)) (v t : ℕ) : ℕ :=
  ((List.range J.debts.length).map fun e =>
    if (J.debts.getD e defaultDebt).creditor = v then paidByNat W e t else 0).sum

/-- Pure-`ℕ` cumulative outgoing payment numerator from bank `v` over times `1, …, t`. -/
@[expose] def outgoingByNat (J : IDMInstance) (W : List (List ℕ)) (v t : ℕ) : ℕ :=
  ((List.range J.debts.length).map fun e =>
    if (J.debts.getD e defaultDebt).debtor = v then paidByNat W e t else 0).sum

private lemma list_sum_map_range_eq_finset {f : ℕ → ℕ} (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

lemma paidBy_tableSchedule (d : ℕ) (W : List (List ℕ)) (e t : ℕ) :
    paidBy (tableSchedule d W) e t = (paidByNat W e t : ℚ) / (d : ℚ) := by
  dsimp only [paidBy, tableSchedule_eq, paidByNat]
  rw [list_sum_map_range_eq_finset, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_bij (fun τ hτ => τ - 1) ?_ ?_ ?_ ?_
  · intro τ hτ
    have := Finset.mem_Icc.mp hτ
    exact Finset.mem_range.mpr (by omega)
  · intro a ha b hb hab
    have ha' := Finset.mem_Icc.mp ha
    have hb' := Finset.mem_Icc.mp hb
    omega
  · intro τ hτ
    have hτ' := Finset.mem_range.mp hτ
    exact ⟨τ + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro a ha
    have ha' := Finset.mem_Icc.mp ha
    rw [Nat.sub_add_cancel ha'.1]

lemma cashWithBailout_tableSchedule (J : IDMInstance) {d : ℕ} (hd : 1 ≤ d)
    (Bnum : List ℕ) (W : List (List ℕ)) (v t : ℕ) :
    J.cashWithBailout (tableBailout d Bnum) (tableSchedule d W) v t =
      (((d * J.initAsset v + Bnum.getD v 0 + incomingByNat J W v t : ℕ) : ℚ) -
        (outgoingByNat J W v t : ℚ)) / (d : ℚ) := by
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hsum :
      J.cashWithBailout (tableBailout d Bnum) (tableSchedule d W) v t =
        (J.initAsset v : ℚ) + tableBailout d Bnum v +
        (∑ e : Fin J.debts.length,
          if J.debts[e].creditor = v then paidBy (tableSchedule d W) e.1 t else 0) -
        (∑ e : Fin J.debts.length,
          if J.debts[e].debtor = v then paidBy (tableSchedule d W) e.1 t else 0) := by
    dsimp only [IDMInstance.cashWithBailout_eq, IDMInstance.incoming_eq, IDMInstance.outgoing_eq,
      paidBy]
    have hswap : ∀ f : Fin J.debts.length → Prop, [DecidablePred f] →
        (∑ k ∈ Finset.Icc 1 t, ∑ e : Fin J.debts.length,
          if f e then tableSchedule d W e.1 k else 0) =
        ∑ e : Fin J.debts.length, if f e then
          ∑ k ∈ Finset.Icc 1 t, tableSchedule d W e.1 k else 0 := by
      intro f _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hf : f e <;> simp [hf]
    rw [Finset.sum_sub_distrib, hswap (fun e => J.debts[e].creditor = v),
      hswap (fun e => J.debts[e].debtor = v)]
    ring
  rw [hsum]
  have hinc :
      (∑ e : Fin J.debts.length,
        if J.debts[e].creditor = v then paidBy (tableSchedule d W) e.1 t else 0) =
      (incomingByNat J W v t : ℚ) / (d : ℚ) := by
    unfold incomingByNat
    rw [list_sum_map_range_eq_finset, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    rw [List.getD_eq_getElem _ _ e.2, paidBy_tableSchedule]
    by_cases hc : J.debts[e.1].creditor = v <;> simp [hc]
  have hout :
      (∑ e : Fin J.debts.length,
        if J.debts[e].debtor = v then paidBy (tableSchedule d W) e.1 t else 0) =
      (outgoingByNat J W v t : ℚ) / (d : ℚ) := by
    unfold outgoingByNat
    rw [list_sum_map_range_eq_finset, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    rw [List.getD_eq_getElem _ _ e.2, paidBy_tableSchedule]
    by_cases hd : J.debts[e.1].debtor = v <;> simp [hd]
  rw [hinc, hout, tableBailout_eq]
  push_cast
  field_simp [hdQ]

/-! ### Lemma 1: Polynomial-Time Compressed Schedule Verifier and Bankruptcy Counter -/

/-- Pure-`ℕ` polynomial-time verifier checking that `(Bnum, d, W)` represents a valid schedule
(with bailout `tableBailout d Bnum`) on `compressIDM I` in variant `variant` (Lemma 1). -/
@[expose] def verifyCompressedSchedule (variant : PaymentVariant)
    (I : IDMInstance) (Bnum : List ℕ) (d : ℕ) (W : List (List ℕ)) : Bool :=
  let J := compressIDM I
  let T := (distinctTimes I).length
  let n := I.initAssets.length
  let m := I.debts.length
  let denOk := match variant with
    | .AoN => decide (d = 1)
    | .PP => decide (d = 1)
    | .FP => decide (1 ≤ d)
  let varOk := match variant with
    | .AoN =>
      (List.range m).all fun e =>
        let a := (J.debts.getD e defaultDebt).amount
        (List.range T).all fun τ =>
          decide (tableEntry W e (τ + 1) = 0 ∨ tableEntry W e (τ + 1) = a)
    | .PP => true
    | .FP => true
  let cashOk :=
    (List.range n).all fun v =>
      (List.range T).all fun τ =>
        decide (outgoingByNat J W v (τ + 1) ≤
          d * J.initAsset v + Bnum.getD v 0 + incomingByNat J W v (τ + 1))
  let totOk :=
    (List.range m).all fun e =>
      decide (paidByNat W e T ≤ d * (J.debts.getD e defaultDebt).amount)
  let startOk :=
    (List.range m).all fun e =>
      let st := (J.debts.getD e defaultDebt).start
      (List.range T).all fun τ =>
        decide (τ + 1 < st → tableEntry W e (τ + 1) = 0)
  let withholdOk :=
    (List.range n).all fun v =>
      (List.range T).all fun τ =>
        (List.range m).all fun e =>
          let debt := J.debts.getD e defaultDebt;
          !(decide (debt.debtor = v ∧ debt.deadline ≤ τ + 1 ∧
              paidByNat W e (τ + 1) < d * debt.amount) &&
            (match variant with
            | .AoN =>
              decide (d * debt.amount + outgoingByNat J W v (τ + 1) ≤
                d * J.initAsset v + Bnum.getD v 0 + incomingByNat J W v (τ + 1))
            | .PP =>
              decide (outgoingByNat J W v (τ + 1) <
                d * J.initAsset v + Bnum.getD v 0 + incomingByNat J W v (τ + 1))
            | .FP =>
              decide (outgoingByNat J W v (τ + 1) <
                d * J.initAsset v + Bnum.getD v 0 + incomingByNat J W v (τ + 1))))
  isWellFormedBool I && denOk && varOk && cashOk && totOk && startOk && withholdOk

/-- Pure-`ℕ` polynomial-time bankruptcy counter for `(d, W)` on `compressIDM I` (Lemma 1). -/
@[expose] def countBankruptCompressed (I : IDMInstance) (d : ℕ) (W : List (List ℕ)) : ℕ :=
  let J := compressIDM I
  let T := (distinctTimes I).length
  let n := I.initAssets.length
  let m := I.debts.length
  ((List.range n).filter fun v =>
    (List.range m).any fun e =>
      let debt := J.debts.getD e defaultDebt
      decide (debt.debtor = v) &&
        (List.range T).any fun τ =>
          decide (debt.deadline ≤ τ + 1 ∧ paidByNat W e (τ + 1) < d * debt.amount)).length

/-- Pure-`ℕ` bailout budget check for `Bnum` with common denominator `d` and budget `b`. -/
@[expose] def checkBailoutBudget (I : IDMInstance) (b : ℕ) (Bnum : List ℕ) (d : ℕ) : Bool :=
  decide (((List.range I.initAssets.length).map fun v => Bnum.getD v 0).sum ≤ d * b)

lemma verifyCompressedSchedule_eq_true_iff (variant : PaymentVariant)
    (I : IDMInstance) (Bnum : List ℕ) (d : ℕ) (W : List (List ℕ)) :
    verifyCompressedSchedule variant I Bnum d W = true ↔
      I.IsWellFormed ∧
      (match variant with | .AoN => d = 1 | .PP => d = 1 | .FP => 1 ≤ d) ∧
      (compressIDM I).IsValidScheduleWithBailout variant
        (tableBailout d Bnum) (tableSchedule d W) := by
  dsimp only [verifyCompressedSchedule]
  simp only [Bool.and_eq_true, isWellFormedBool_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hI, hden⟩, hvar⟩, hcash⟩, htot⟩, hstart⟩, hwh⟩
    have hden' : (match (generalizing := false) variant with
        | .AoN => d = 1 | .PP => d = 1 | .FP => 1 ≤ d) := by
      cases variant <;> simpa using hden
    have hd1 : 1 ≤ d := by cases variant <;> simp at hden' <;> omega
    have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd1
    have hT : (compressIDM I).lifetime = (distinctTimes I).length := compressIDM_lifetime_eq I hI
    have hn : (compressIDM I).numNodes = I.initAssets.length := hI.1.symm
    have hm : (compressIDM I).debts.length = I.debts.length := List.length_map _
    refine ⟨hI, hden', ?_, ?_, ?_, ?_, ?_⟩
    · -- MeetsVariant
      intro e t ht1 ht2
      rw [hT] at ht2
      cases variant with
      | AoN =>
        simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hvar hden'
        have h := hvar e.1 (hm ▸ e.2) (t - 1) (by omega)
        rw [List.getD_eq_getElem _ _ e.2, Nat.sub_add_cancel ht1] at h
        simp only [tableSchedule_eq, hden', Nat.cast_one, div_one]
        rcases h with h0 | ha
        · left; exact_mod_cast h0
        · right; exact_mod_cast ha
      | PP =>
        simp only at hden'
        refine ⟨tableEntry W e.1 t, ?_⟩
        simp [tableSchedule_eq, hden']
      | FP =>
        dsimp only [tableSchedule_eq]
        exact div_nonneg (Nat.cast_nonneg _) hdQ.le
    · -- Nonneg cash
      intro v hv t ht
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · rw [IDMInstance.cashWithBailout_zero]
        exact add_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) hdQ.le)
      · rw [hT] at ht
        simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hcash
        have h := hcash v (hn ▸ hv) (t - 1) (by omega)
        rw [Nat.sub_add_cancel htpos] at h
        rw [cashWithBailout_tableSchedule (compressIDM I) hd1 Bnum W v t]
        have hQ : (outgoingByNat (compressIDM I) W v t : ℚ) ≤
            ((d * (compressIDM I).initAsset v + Bnum.getD v 0 +
              incomingByNat (compressIDM I) W v t : ℕ) : ℚ) := by exact_mod_cast h
        exact div_nonneg (by linarith) hdQ.le
    · -- Total paid ≤ amount
      intro e
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at htot
      have h := htot e.1 (hm ▸ e.2)
      rw [List.getD_eq_getElem _ _ e.2] at h
      dsimp only [IDMInstance.totalPaid_eq]
      rw [hT, paidBy_tableSchedule, div_le_iff₀ hdQ]
      have hQ : (paidByNat W e.1 (distinctTimes I).length : ℚ) ≤
          (d : ℚ) * ((compressIDM I).debts[e].amount : ℚ) := by exact_mod_cast h
      linarith
    · -- Zero before start
      intro e t ht1 hlt
      have ht2 : t ≤ (distinctTimes I).length := by
        have hwf := compressIDM_isWellFormed I hI
        have h1 := (hwf.2 (compressIDM I).debts[e] (List.getElem_mem e.2)).2.2.2.2
        have h2 := (compressIDM I).le_lifetime_of_mem (List.getElem_mem e.2)
        rw [hT] at h2; dsimp only [Fin.getElem_fin] at h1 hlt; omega
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hstart
      have h := hstart e.1 (hm ▸ e.2) (t - 1) (by omega)
      rw [List.getD_eq_getElem _ _ e.2, Nat.sub_add_cancel ht1] at h
      simp [tableSchedule_eq, h hlt]
    · -- Non-withholding
      intro v hv t ⟨ht1, ht2, e, hdeb, ⟨hdle, _, hpaid⟩, hcash_cond⟩
      rw [hT] at ht2
      simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true',
        Bool.and_eq_false_iff] at hwh
      have h := hwh v (hn ▸ hv) (t - 1) (by omega) e.1 (hm ▸ e.2)
      rw [List.getD_eq_getElem _ _ e.2, Nat.sub_add_cancel ht1] at h
      rw [paidBy_tableSchedule, div_lt_iff₀ hdQ] at hpaid
      have hpaidN : paidByNat W e.1 t < d * (compressIDM I).debts[e].amount := by
        have : (paidByNat W e.1 t : ℚ) < ((d * (compressIDM I).debts[e].amount : ℕ) : ℚ) := by
          push_cast; linarith
        exact_mod_cast this
      have hleft : decide ((compressIDM I).debts[e.1].debtor = v ∧
          (compressIDM I).debts[e.1].deadline ≤ t ∧
          paidByNat W e.1 t < d * (compressIDM I).debts[e.1].amount) = true :=
        decide_eq_true ⟨hdeb, hdle, hpaidN⟩
      rw [hleft] at h
      have hright : (match (generalizing := false) variant with
          | .AoN => decide (d * (compressIDM I).debts[e.1].amount +
              outgoingByNat (compressIDM I) W v t ≤
              d * (compressIDM I).initAsset v + Bnum.getD v 0 +
                incomingByNat (compressIDM I) W v t)
          | .PP => decide (outgoingByNat (compressIDM I) W v t <
              d * (compressIDM I).initAsset v + Bnum.getD v 0 +
                incomingByNat (compressIDM I) W v t)
          | .FP => decide (outgoingByNat (compressIDM I) W v t <
              d * (compressIDM I).initAsset v + Bnum.getD v 0 +
                incomingByNat (compressIDM I) W v t)) = false := by
        rcases h with h1 | h2
        · simp at h1
        · exact h2
      rw [cashWithBailout_tableSchedule (compressIDM I) hd1 Bnum W v t] at hcash_cond
      cases variant with
      | AoN =>
        dsimp only at hcash_cond
        simp only [decide_eq_false_iff_not] at hright
        rw [le_div_iff₀ hdQ] at hcash_cond
        have hN : d * (compressIDM I).debts[e.1].amount + outgoingByNat (compressIDM I) W v t ≤
            d * (compressIDM I).initAsset v + Bnum.getD v 0 +
              incomingByNat (compressIDM I) W v t := by
          have : ((d * (compressIDM I).debts[e.1].amount +
              outgoingByNat (compressIDM I) W v t : ℕ) : ℚ) ≤
              ((d * (compressIDM I).initAsset v + Bnum.getD v 0 +
                incomingByNat (compressIDM I) W v t : ℕ) : ℚ) := by
            push_cast at hcash_cond ⊢; dsimp only [Fin.getElem_fin] at hcash_cond; linarith
          exact_mod_cast this
        exact hright hN
      | PP =>
        dsimp only at hcash_cond
        simp only [decide_eq_false_iff_not] at hright
        rw [div_pos_iff_of_pos_right hdQ] at hcash_cond
        have hN : outgoingByNat (compressIDM I) W v t <
            d * (compressIDM I).initAsset v + Bnum.getD v 0 +
              incomingByNat (compressIDM I) W v t := by
          have : (outgoingByNat (compressIDM I) W v t : ℚ) <
              ((d * (compressIDM I).initAsset v + Bnum.getD v 0 +
                incomingByNat (compressIDM I) W v t : ℕ) : ℚ) := by linarith
          exact_mod_cast this
        exact hright hN
      | FP =>
        dsimp only at hcash_cond
        simp only [decide_eq_false_iff_not] at hright
        rw [div_pos_iff_of_pos_right hdQ] at hcash_cond
        have hN : outgoingByNat (compressIDM I) W v t <
            d * (compressIDM I).initAsset v + Bnum.getD v 0 +
              incomingByNat (compressIDM I) W v t := by
          have : (outgoingByNat (compressIDM I) W v t : ℚ) <
              ((d * (compressIDM I).initAsset v + Bnum.getD v 0 +
                incomingByNat (compressIDM I) W v t : ℕ) : ℚ) := by linarith
          exact_mod_cast this
        exact hright hN
  · rintro ⟨hI, hden', hval⟩
    have hd1 : 1 ≤ d := by cases variant <;> simp at hden' <;> omega
    have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd1
    have hT : (compressIDM I).lifetime = (distinctTimes I).length := compressIDM_lifetime_eq I hI
    have hn : (compressIDM I).numNodes = I.initAssets.length := hI.1.symm
    have hm : (compressIDM I).debts.length = I.debts.length := List.length_map _
    refine ⟨⟨⟨⟨⟨⟨hI, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · cases variant <;> simpa using hden'
    · cases variant with
      | AoN =>
        simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
        intro e he τ hτ
        have he' : e < (compressIDM I).debts.length := hm.symm ▸ he
        rw [List.getD_eq_getElem _ _ he']
        have hv := hval.1 ⟨e, he'⟩ (τ + 1) (by omega) (by omega)
        simp only [tableSchedule_eq, hden', Nat.cast_one, div_one] at hv
        rcases hv with h0 | ha
        · left; exact_mod_cast h0
        · right; exact_mod_cast ha
      | PP => rfl
      | FP => rfl
    · simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
      intro v hv τ hτ
      have hc := hval.2.1 v (hn.symm ▸ hv) (τ + 1) (by omega)
      rw [cashWithBailout_tableSchedule (compressIDM I) hd1 Bnum W v (τ + 1),
        div_nonneg_iff] at hc
      have hQ : (outgoingByNat (compressIDM I) W v (τ + 1) : ℚ) ≤
          ((d * (compressIDM I).initAsset v + Bnum.getD v 0 +
            incomingByNat (compressIDM I) W v (τ + 1) : ℕ) : ℚ) := by
        rcases hc with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
      exact_mod_cast hQ
    · simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
      intro e he
      have he' : e < (compressIDM I).debts.length := hm.symm ▸ he
      rw [List.getD_eq_getElem _ _ he']
      have ht := hval.2.2.1 ⟨e, he'⟩
      dsimp only [IDMInstance.totalPaid_eq] at ht
      rw [hT, paidBy_tableSchedule, div_le_iff₀ hdQ] at ht
      have hQ : (paidByNat W e (distinctTimes I).length : ℚ) ≤
          ((d * (compressIDM I).debts[e].amount : ℕ) : ℚ) := by
        rw [Nat.cast_mul, mul_comm]; exact ht
      exact_mod_cast hQ
    · simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
      intro e he τ hτ hlt
      have he' : e < (compressIDM I).debts.length := hm.symm ▸ he
      rw [List.getD_eq_getElem _ _ he'] at hlt
      have h0 := hval.2.2.2.1 ⟨e, he'⟩ (τ + 1) (by omega) hlt
      dsimp only [tableSchedule_eq] at h0
      rw [div_eq_zero_iff] at h0
      rcases h0 with h1 | h2
      · exact_mod_cast h1
      · linarith
    · simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff]
      intro v hv τ hτ e he
      have he' : e < (compressIDM I).debts.length := hm.symm ▸ he
      rw [List.getD_eq_getElem _ _ he']
      by_cases hov : (compressIDM I).debts[e].debtor = v ∧
          (compressIDM I).debts[e].deadline ≤ τ + 1 ∧
          paidByNat W e (τ + 1) < d * (compressIDM I).debts[e].amount
      · right
        have hpaidQ : paidBy (tableSchedule d W) e (τ + 1) <
            ((compressIDM I).debts[e].amount : ℚ) := by
          rw [paidBy_tableSchedule, div_lt_iff₀ hdQ]
          have : (paidByNat W e (τ + 1) : ℚ) <
              ((d * (compressIDM I).debts[e].amount : ℕ) : ℚ) := by exact_mod_cast hov.2.2
          rw [Nat.cast_mul, mul_comm] at this; exact this
        have hnotw := hval.2.2.2.2 v (hn.symm ▸ hv) (τ + 1)
        cases variant with
        | AoN =>
          rw [decide_eq_false_iff_not]
          intro hle
          apply hnotw
          refine ⟨by omega, by omega, ⟨e, he'⟩, hov.1, ⟨hov.2.1, by omega, hpaidQ⟩, ?_⟩
          rw [cashWithBailout_tableSchedule (compressIDM I) hd1 Bnum W v (τ + 1), le_div_iff₀ hdQ]
          dsimp only [Fin.getElem_fin]
          have : ((d * (compressIDM I).debts[e].amount +
              outgoingByNat (compressIDM I) W v (τ + 1) : ℕ) : ℚ) ≤
            ((d * (compressIDM I).initAsset v + Bnum.getD v 0 +
              incomingByNat (compressIDM I) W v (τ + 1) : ℕ) : ℚ) := by exact_mod_cast hle
          rw [Nat.cast_add, Nat.cast_mul, mul_comm (d : ℚ)] at this
          linarith
        | PP =>
          rw [decide_eq_false_iff_not]
          intro hlt
          apply hnotw
          refine ⟨by omega, by omega, ⟨e, he'⟩, hov.1, ⟨hov.2.1, by omega, hpaidQ⟩, ?_⟩
          rw [cashWithBailout_tableSchedule (compressIDM I) hd1 Bnum W v (τ + 1),
            div_pos_iff_of_pos_right hdQ]
          have : (outgoingByNat (compressIDM I) W v (τ + 1) : ℚ) <
              ((d * (compressIDM I).initAsset v + Bnum.getD v 0 +
                incomingByNat (compressIDM I) W v (τ + 1) : ℕ) : ℚ) := by exact_mod_cast hlt
          linarith
        | FP =>
          rw [decide_eq_false_iff_not]
          intro hlt
          apply hnotw
          refine ⟨by omega, by omega, ⟨e, he'⟩, hov.1, ⟨hov.2.1, by omega, hpaidQ⟩, ?_⟩
          rw [cashWithBailout_tableSchedule (compressIDM I) hd1 Bnum W v (τ + 1),
            div_pos_iff_of_pos_right hdQ]
          have : (outgoingByNat (compressIDM I) W v (τ + 1) : ℚ) <
              ((d * (compressIDM I).initAsset v + Bnum.getD v 0 +
                incomingByNat (compressIDM I) W v (τ + 1) : ℕ) : ℚ) := by exact_mod_cast hlt
          linarith
      · left; exact decide_eq_false hov

lemma countBankruptCompressed_eq {I : IDMInstance} (hI : I.IsWellFormed) {d : ℕ} (hd : 1 ≤ d)
    (W : List (List ℕ)) :
    countBankruptCompressed I d W = (compressIDM I).bankruptcyCount (tableSchedule d W) := by
  classical
  have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hT : (compressIDM I).lifetime = (distinctTimes I).length := compressIDM_lifetime_eq I hI
  have hn : (compressIDM I).numNodes = I.initAssets.length := hI.1.symm
  have hm : (compressIDM I).debts.length = I.debts.length := List.length_map _
  have hwf := compressIDM_isWellFormed I hI
  dsimp only [countBankruptCompressed]
  rw [IDMInstance.bankruptcyCount_eq_card, hn]
  have hnd : ((List.range I.initAssets.length).filter fun v =>
      (List.range I.debts.length).any fun e =>
        let debt := (compressIDM I).debts.getD e defaultDebt
        decide (debt.debtor = v) &&
          (List.range (distinctTimes I).length).any fun τ =>
            decide (debt.deadline ≤ τ + 1 ∧ paidByNat W e (τ + 1) < d * debt.amount)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext v
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun _ => ?_
  dsimp only [IDMInstance.IsBankrupt_eq, IDMInstance.IsBankruptAt_eq, IDMInstance.IsOverdue_eq]
  constructor
  · rintro ⟨e, he, hdeb, τ, hτ, hdle, hlt⟩
    have he' : e < (compressIDM I).debts.length := hm.symm ▸ he
    rw [List.getD_eq_getElem _ _ he'] at hdeb hdle hlt
    refine ⟨τ + 1, ⟨e, he'⟩, hdeb, hdle, by omega, ?_⟩
    rw [paidBy_tableSchedule, div_lt_iff₀ hdQ]
    dsimp only
    have : (paidByNat W e (τ + 1) : ℚ) < ((d * (compressIDM I).debts[e].amount : ℕ) : ℚ) := by
      exact_mod_cast hlt
    rw [Nat.cast_mul, mul_comm] at this; exact this
  · rintro ⟨t, e, hdeb, hdle, htT, hlt⟩
    have ht1 : 1 ≤ t := by
      have h1 := (hwf.2 (compressIDM I).debts[e] (List.getElem_mem e.2)).2.2.2.1
      have h2 := (hwf.2 (compressIDM I).debts[e] (List.getElem_mem e.2)).2.2.2.2
      omega
    refine ⟨e.1, hm ▸ e.2, ?_, t - 1, by omega, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ e.2]; exact hdeb
    · rw [List.getD_eq_getElem _ _ e.2, Nat.sub_add_cancel ht1]; exact hdle
    · rw [List.getD_eq_getElem _ _ e.2, Nat.sub_add_cancel ht1]
      rw [paidBy_tableSchedule, div_lt_iff₀ hdQ] at hlt
      have : (paidByNat W e.1 t : ℚ) < ((d * (compressIDM I).debts[e].amount : ℕ) : ℚ) := by
        rw [Nat.cast_mul, mul_comm]; exact hlt
      exact_mod_cast this

lemma checkBailoutBudget_eq_true_iff (variant : PaymentVariant) {I : IDMInstance}
    (hI : I.IsWellFormed) (b : ℕ) (Bnum : List ℕ) {d : ℕ}
    (hden : match variant with | .AoN => d = 1 | .PP => d = 1 | .FP => 1 ≤ d) :
    checkBailoutBudget I b Bnum d = true ↔
      (compressIDM I).IsValidBailout variant b (tableBailout d Bnum) := by
  have hd1 : 1 ≤ d := by cases variant <;> simp at hden <;> omega
  have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd1
  dsimp only [checkBailoutBudget, IDMInstance.IsValidBailout_eq]
  rw [decide_eq_true_eq, list_sum_map_range_eq_finset]
  have hnum : (compressIDM I).numNodes = I.initAssets.length := hI.1.symm
  rw [hnum]
  have hsum_iff : (∑ v ∈ Finset.range I.initAssets.length, Bnum.getD v 0) ≤ d * b ↔
      (∑ v ∈ Finset.range I.initAssets.length, tableBailout d Bnum v) ≤ (b : ℚ) := by
    have heq : (∑ v ∈ Finset.range I.initAssets.length, tableBailout d Bnum v) =
        ((∑ v ∈ Finset.range I.initAssets.length, Bnum.getD v 0 : ℕ) : ℚ) / (d : ℚ) := by
      dsimp only [tableBailout_eq]
      rw [Nat.cast_sum, Finset.sum_div]
    rw [heq, div_le_iff₀ hdQ]
    constructor
    · intro h
      have hQ : ((∑ v ∈ Finset.range I.initAssets.length, Bnum.getD v 0 : ℕ) : ℚ) ≤
          ((d * b : ℕ) : ℚ) := by exact_mod_cast h
      rw [Nat.cast_mul] at hQ
      linarith
    · intro h
      have hQ : ((∑ v ∈ Finset.range I.initAssets.length, Bnum.getD v 0 : ℕ) : ℚ) ≤
          ((d * b : ℕ) : ℚ) := by rw [Nat.cast_mul]; linarith
      exact_mod_cast hQ
  rw [hsum_iff]
  constructor
  · intro h
    refine ⟨fun v _ => ?_, h⟩
    cases variant with
    | AoN => exact ⟨Bnum.getD v 0, by simp [tableBailout_eq, hden]⟩
    | PP => exact ⟨Bnum.getD v 0, by simp [tableBailout_eq, hden]⟩
    | FP => exact div_nonneg (Nat.cast_nonneg _) hdQ.le
  · exact And.right

/-! ### Polynomial-Time Computability of Lemma 1 Verifier and Bankruptcy Counter -/

private lemma pt_getD {α β : Type} {encIn : α ↪ List Bool} {enc : β ↪ List Bool}
    {fl : α → List β} {fi : α → ℕ} (d : β)
    (hfl : ComputableInPolyTime fl encIn (encList enc))
    (hfi : ComputableInPolyTime fi encIn encUnary) :
    ComputableInPolyTime (fun x => (fl x).getD (fi x) d) encIn enc :=
  (ComputableInPolyTime.listGetD d).comp (hfl.prod hfi)

private lemma pt_add {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => f x + g x) enc encNat :=
  (show ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
    (encPair encNat encNat) encNat by fun_prop).comp (hf.prod hg)

private lemma pt_mul {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => f x * g x) enc encNat :=
  (show ComputableInPolyTime (fun p : ℕ × ℕ => p.1 * p.2)
    (encPair encNat encNat) encNat by fun_prop).comp (hf.prod hg)

private lemma pt_le {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) enc encBool :=
  (show ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
    (encPair encNat encNat) encBool by fun_prop).comp (hf.prod hg)

private lemma pt_lt {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => decide (f x < g x)) enc encBool :=
  (show ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))
    (encPair encNat encNat) encBool by fun_prop).comp (hf.prod hg)

private lemma pt_eq {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => decide (f x = g x)) enc encBool :=
  (show ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
    (encPair encNat encNat) encBool by fun_prop).comp (hf.prod hg)

private lemma pt_and {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x => f x && g x) enc encBool :=
  (show ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
    (encPair encBool encBool) encBool by fun_prop).comp (hf.prod hg)

private lemma pt_or {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x => f x || g x) enc encBool :=
  (show ComputableInPolyTime (fun p : Bool × Bool => p.1 || p.2)
    (encPair encBool encBool) encBool by fun_prop).comp (hf.prod hg)

private lemma pt_not {α : Type} {enc : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun x => !f x) enc encBool :=
  (show ComputableInPolyTime (fun b : Bool => !b) encBool encBool by fun_prop).comp hf

private lemma pt_succU {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun x => f x + 1) enc encUnary :=
  (show ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary by fun_prop).comp hf

private lemma pt_decide_and {α : Type} {enc : α ↪ List Bool} {P Q : α → Prop}
    [∀ x, Decidable (P x)] [∀ x, Decidable (Q x)]
    (hP : ComputableInPolyTime (fun x => decide (P x)) enc encBool)
    (hQ : ComputableInPolyTime (fun x => decide (Q x)) enc encBool) :
    ComputableInPolyTime (fun x => decide (P x ∧ Q x)) enc encBool := by
  have h := pt_and hP hQ
  rwa [show (fun x => decide (P x) && decide (Q x)) = (fun x => decide (P x ∧ Q x)) from
    funext fun x => by by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]] at h

private lemma pt_decide_or {α : Type} {enc : α ↪ List Bool} {P Q : α → Prop}
    [∀ x, Decidable (P x)] [∀ x, Decidable (Q x)]
    (hP : ComputableInPolyTime (fun x => decide (P x)) enc encBool)
    (hQ : ComputableInPolyTime (fun x => decide (Q x)) enc encBool) :
    ComputableInPolyTime (fun x => decide (P x ∨ Q x)) enc encBool := by
  have h := pt_or hP hQ
  rwa [show (fun x => decide (P x) || decide (Q x)) = (fun x => decide (P x ∨ Q x)) from
    funext fun x => by by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]] at h

private lemma pt_decide_imp {α : Type} {enc : α ↪ List Bool} {P Q : α → Prop}
    [∀ x, Decidable (P x)] [∀ x, Decidable (Q x)]
    (hP : ComputableInPolyTime (fun x => decide (P x)) enc encBool)
    (hQ : ComputableInPolyTime (fun x => decide (Q x)) enc encBool) :
    ComputableInPolyTime (fun x => decide (P x → Q x)) enc encBool := by
  have h := pt_or (pt_not hP) hQ
  rwa [show (fun x => !decide (P x) || decide (Q x)) = (fun x => decide (P x → Q x)) from
    funext fun x => by by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]] at h

private lemma computableInPolyTime_tableEntry :
    ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ => tableEntry p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encNat)) encUnary) encUnary) encNat := by
  dsimp only [tableEntry_eq]
  fun_prop

private lemma computableInPolyTime_paidByNat :
    ComputableInPolyTime (fun p : (List (List ℕ) × ℕ) × ℕ => paidByNat p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encNat)) encUnary) encUnary) encNat := by
  unfold paidByNat
  have hmap : ComputableInPolyTime
      (fun p : (List (List ℕ) × ℕ) × ℕ =>
        (List.range p.2).map fun τ => tableEntry p.1.1 p.1.2 (τ + 1))
      (encPair (encPair (encList (encList encNat)) encUnary) encUnary) (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    have hte := computableInPolyTime_tableEntry
    exact hte.comp (((fst _ _).comp (fst _ _)).prod (pt_succU (snd _ _)))
  have hsum : ComputableInPolyTime List.sum (encList encNat) encNat := by fun_prop
  exact hsum.comp hmap

private lemma pt_paidByNat {α : Type} {encIn : α ↪ List Bool}
    {fW : α → List (List ℕ)} {fe ft : α → ℕ}
    (hW : ComputableInPolyTime fW encIn (encList (encList encNat)))
    (he : ComputableInPolyTime fe encIn encUnary)
    (ht : ComputableInPolyTime ft encIn encUnary) :
    ComputableInPolyTime (fun x => paidByNat (fW x) (fe x) (ft x)) encIn encNat :=
  ((hW.prod he).prod ht).trans computableInPolyTime_paidByNat

private lemma computableInPolyTime_incomingByNat :
    ComputableInPolyTime
      (fun p : ((IDMInstance × List (List ℕ)) × ℕ) × ℕ =>
        incomingByNat p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encIDM (encList (encList encNat))) encUnary) encUnary) encNat := by
  unfold incomingByNat
  let encP := encPair (encPair (encPair encIDM (encList (encList encNat))) encUnary) encUnary
  have hrange : ComputableInPolyTime
      (fun p : ((IDMInstance × List (List ℕ)) × ℕ) × ℕ => List.range p.1.1.1.debts.length)
      encP (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (polyTime_debts_len.comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  have hmap : ComputableInPolyTime
      (fun p : ((IDMInstance × List (List ℕ)) × ℕ) × ℕ =>
        (List.range p.1.1.1.debts.length).map fun e =>
          if (p.1.1.1.debts.getD e defaultDebt).creditor = p.1.2 then
            paidByNat p.1.1.2 e p.2 else 0)
      encP (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hrange ?_
    let encQ := encPair encP encUnary
    have hdebts : ComputableInPolyTime
        (fun q : ((((IDMInstance × List (List ℕ)) × ℕ) × ℕ) × ℕ) => q.1.1.1.1.debts)
        encQ (encList encDebt) :=
      polyTime_debts.comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
    have hdebt : ComputableInPolyTime
        (fun q : ((((IDMInstance × List (List ℕ)) × ℕ) × ℕ) × ℕ) =>
          q.1.1.1.1.debts.getD q.2 defaultDebt)
        encQ encDebt :=
      pt_getD defaultDebt hdebts (snd encP encUnary)
    have hcred : ComputableInPolyTime
        (fun q : ((((IDMInstance × List (List ℕ)) × ℕ) × ℕ) × ℕ) =>
          (q.1.1.1.1.debts.getD q.2 defaultDebt).creditor)
        encQ encNat := encDebt_creditor_polyTime hdebt
    have hvB : ComputableInPolyTime
        (fun q : ((((IDMInstance × List (List ℕ)) × ℕ) × ℕ) × ℕ) => q.1.1.2)
        encQ encNat :=
      unary_to_binary.comp ((snd _ _).comp ((fst _ _).comp (fst encP encUnary)))
    have hW : ComputableInPolyTime
        (fun q : ((((IDMInstance × List (List ℕ)) × ℕ) × ℕ) × ℕ) => q.1.1.1.2)
        encQ (encList (encList encNat)) :=
      (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst encP encUnary)))
    have ht : ComputableInPolyTime
        (fun q : ((((IDMInstance × List (List ℕ)) × ℕ) × ℕ) × ℕ) => q.1.2)
        encQ encUnary :=
      (snd _ _).comp (fst encP encUnary)
    have hpb : ComputableInPolyTime
        (fun q : ((((IDMInstance × List (List ℕ)) × ℕ) × ℕ) × ℕ) =>
          paidByNat q.1.1.1.2 q.2 q.1.2)
        encQ encNat :=
      pt_paidByNat hW (snd encP encUnary) ht
    have hite := ComputableInPolyTime.ite (pt_eq hcred hvB) hpb (const 0)
    rwa [show (fun x : (((IDMInstance × List (List ℕ)) × ℕ) × ℕ) × ℕ =>
          if decide ((x.1.1.1.1.debts.getD x.2 defaultDebt).creditor = x.1.1.2) = true then
            paidByNat x.1.1.1.2 x.2 x.1.2 else 0) =
        (fun p => if (p.1.1.1.1.debts.getD p.2 defaultDebt).creditor = p.1.1.2 then
          paidByNat p.1.1.1.2 p.2 p.1.2 else 0) from
      funext fun p => by simp] at hite
  have hsum : ComputableInPolyTime List.sum (encList encNat) encNat := by fun_prop
  exact hsum.comp hmap

private lemma computableInPolyTime_outgoingByNat :
    ComputableInPolyTime
      (fun p : ((IDMInstance × List (List ℕ)) × ℕ) × ℕ =>
        outgoingByNat p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encIDM (encList (encList encNat))) encUnary) encUnary) encNat := by
  unfold outgoingByNat
  let encP := encPair (encPair (encPair encIDM (encList (encList encNat))) encUnary) encUnary
  have hrange : ComputableInPolyTime
      (fun p : ((IDMInstance × List (List ℕ)) × ℕ) × ℕ => List.range p.1.1.1.debts.length)
      encP (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (polyTime_debts_len.comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  have hmap : ComputableInPolyTime
      (fun p : ((IDMInstance × List (List ℕ)) × ℕ) × ℕ =>
        (List.range p.1.1.1.debts.length).map fun e =>
          if (p.1.1.1.debts.getD e defaultDebt).debtor = p.1.2 then
            paidByNat p.1.1.2 e p.2 else 0)
      encP (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hrange ?_
    let encQ := encPair encP encUnary
    have hdebts : ComputableInPolyTime
        (fun q : ((((IDMInstance × List (List ℕ)) × ℕ) × ℕ) × ℕ) => q.1.1.1.1.debts)
        encQ (encList encDebt) :=
      polyTime_debts.comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
    have hdebt : ComputableInPolyTime
        (fun q : ((((IDMInstance × List (List ℕ)) × ℕ) × ℕ) × ℕ) =>
          q.1.1.1.1.debts.getD q.2 defaultDebt)
        encQ encDebt :=
      pt_getD defaultDebt hdebts (snd encP encUnary)
    have hdeb : ComputableInPolyTime
        (fun q : ((((IDMInstance × List (List ℕ)) × ℕ) × ℕ) × ℕ) =>
          (q.1.1.1.1.debts.getD q.2 defaultDebt).debtor)
        encQ encNat := encDebt_debtor_polyTime hdebt
    have hvB : ComputableInPolyTime
        (fun q : ((((IDMInstance × List (List ℕ)) × ℕ) × ℕ) × ℕ) => q.1.1.2)
        encQ encNat :=
      unary_to_binary.comp ((snd _ _).comp ((fst _ _).comp (fst encP encUnary)))
    have hW : ComputableInPolyTime
        (fun q : ((((IDMInstance × List (List ℕ)) × ℕ) × ℕ) × ℕ) => q.1.1.1.2)
        encQ (encList (encList encNat)) :=
      (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst encP encUnary)))
    have ht : ComputableInPolyTime
        (fun q : ((((IDMInstance × List (List ℕ)) × ℕ) × ℕ) × ℕ) => q.1.2)
        encQ encUnary :=
      (snd _ _).comp (fst encP encUnary)
    have hpb : ComputableInPolyTime
        (fun q : ((((IDMInstance × List (List ℕ)) × ℕ) × ℕ) × ℕ) =>
          paidByNat q.1.1.1.2 q.2 q.1.2)
        encQ encNat :=
      pt_paidByNat hW (snd encP encUnary) ht
    have hite := ComputableInPolyTime.ite (pt_eq hdeb hvB) hpb (const 0)
    rwa [show (fun x : (((IDMInstance × List (List ℕ)) × ℕ) × ℕ) × ℕ =>
          if decide ((x.1.1.1.1.debts.getD x.2 defaultDebt).debtor = x.1.1.2) = true then
            paidByNat x.1.1.1.2 x.2 x.1.2 else 0) =
        (fun p => if (p.1.1.1.1.debts.getD p.2 defaultDebt).debtor = p.1.1.2 then
          paidByNat p.1.1.1.2 p.2 p.1.2 else 0) from
      funext fun p => by simp] at hite
  have hsum : ComputableInPolyTime List.sum (encList encNat) encNat := by fun_prop
  exact hsum.comp hmap

/-- Encoding of the schedule/bailout verification tuple `(I, (Bnum, (d, W)))`. -/
abbrev encVerifInput : (IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) ↪ List Bool :=
  encPair encIDM (encPair (encList encNat) (encPair encNat (encList (encList encNat))))

/-- **Lemma 1 (`lem:polyverif`, Part 1)**: schedule verification runs in polynomial time. -/
theorem computableInPolyTime_verifyCompressedSchedule (variant : PaymentVariant) :
    ComputableInPolyTime
      (fun x : IDMInstance × (List ℕ × (ℕ × List (List ℕ))) =>
        verifyCompressedSchedule variant x.1 x.2.1 x.2.2.1 x.2.2.2)
      encVerifInput encBool := by
  have hwf : ComputableInPolyTime
      (fun x : IDMInstance × (List ℕ × (ℕ × List (List ℕ))) => isWellFormedBool x.1)
      encVerifInput encBool := computableInPolyTime_isWellFormedBool.comp (fst _ _)
  have hJ : ComputableInPolyTime
      (fun x : IDMInstance × (List ℕ × (ℕ × List (List ℕ))) => compressIDM x.1)
      encVerifInput encIDM := computableInPolyTime_compressIDM.comp (fst _ _)
  have hT : ComputableInPolyTime
      (fun x : IDMInstance × (List ℕ × (ℕ × List (List ℕ))) => (distinctTimes x.1).length)
      encVerifInput encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (computableInPolyTime_distinctTimes.comp (fst _ _))
  have hrangeM : ComputableInPolyTime
      (fun x : IDMInstance × (List ℕ × (ℕ × List (List ℕ))) => List.range x.1.debts.length)
      encVerifInput (encList encUnary) :=
    ComputableInPolyTime.range.comp (polyTime_debts_len.comp (fst _ _))
  have hrangeN : ComputableInPolyTime
      (fun x : IDMInstance × (List ℕ × (ℕ × List (List ℕ))) => List.range x.1.initAssets.length)
      encVerifInput (encList encUnary) :=
    ComputableInPolyTime.range.comp (polyTime_initAssets_len.comp (fst _ _))
  have hd0 : ComputableInPolyTime
      (fun x : IDMInstance × (List ℕ × (ℕ × List (List ℕ))) => x.2.2.1) encVerifInput encNat :=
    (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hden : ComputableInPolyTime
      (fun x : IDMInstance × (List ℕ × (ℕ × List (List ℕ))) =>
        match (generalizing := false) variant with
        | .AoN => decide (x.2.2.1 = 1)
        | .PP => decide (x.2.2.1 = 1)
        | .FP => decide (1 ≤ x.2.2.1))
      encVerifInput encBool := by
    cases variant with
    | AoN => exact pt_eq hd0 (const 1)
    | PP => exact pt_eq hd0 (const 1)
    | FP => exact pt_le (const 1) hd0
  have hvar : ComputableInPolyTime
      (fun x : IDMInstance × (List ℕ × (ℕ × List (List ℕ))) =>
        match (generalizing := false) variant with
        | .AoN =>
          (List.range x.1.debts.length).all fun e =>
            let a := ((compressIDM x.1).debts.getD e defaultDebt).amount
            (List.range (distinctTimes x.1).length).all fun τ =>
              decide (tableEntry x.2.2.2 e (τ + 1) = 0 ∨ tableEntry x.2.2.2 e (τ + 1) = a)
        | .PP => true
        | .FP => true)
      encVerifInput encBool := by
    cases variant with
    | PP => exact const true
    | FP => exact const true
    | AoN =>
      refine ComputableInPolyTime.allWithInput hrangeM ?_
      refine ComputableInPolyTime.allWithInput
        (ComputableInPolyTime.range.comp (hT.comp (fst _ _))) ?_
      let encQ := encPair (encPair encVerifInput encUnary) encUnary
      have hJ' : ComputableInPolyTime
          (fun q : ((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ =>
            compressIDM q.1.1.1) encQ encIDM :=
        hJ.comp ((fst encVerifInput encUnary).comp (fst (encPair encVerifInput encUnary) encUnary))
      have hdebts' := encIDM_debts_polyTime hJ'
      have he : ComputableInPolyTime
          (fun q : ((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ => q.1.2)
          encQ encUnary := (snd encVerifInput encUnary).comp (fst _ _)
      have hdebt : ComputableInPolyTime
          (fun q : ((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ =>
            (compressIDM q.1.1.1).debts.getD q.1.2 defaultDebt) encQ encDebt :=
        pt_getD defaultDebt hdebts' he
      have ha : ComputableInPolyTime
          (fun q : ((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ =>
            ((compressIDM q.1.1.1).debts.getD q.1.2 defaultDebt).amount) encQ encNat :=
        encDebt_amount_polyTime hdebt
      have hW : ComputableInPolyTime
          (fun q : ((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ => q.1.1.2.2.2)
          encQ (encList (encList encNat)) :=
        (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))
      have hτ1 : ComputableInPolyTime
          (fun q : ((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ => q.2 + 1)
          encQ encUnary := pt_succU (snd _ _)
      have hte : ComputableInPolyTime
          (fun q : ((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ =>
            tableEntry q.1.1.2.2.2 q.1.2 (q.2 + 1)) encQ encNat :=
        computableInPolyTime_tableEntry.comp ((hW.prod he).prod hτ1)
      exact pt_decide_or (pt_eq hte (const 0)) (pt_eq hte ha)
  have hcash : ComputableInPolyTime
      (fun x : IDMInstance × (List ℕ × (ℕ × List (List ℕ))) =>
        (List.range x.1.initAssets.length).all fun v =>
          (List.range (distinctTimes x.1).length).all fun τ =>
            decide (outgoingByNat (compressIDM x.1) x.2.2.2 v (τ + 1) ≤
              x.2.2.1 * (compressIDM x.1).initAsset v + x.2.1.getD v 0 +
                incomingByNat (compressIDM x.1) x.2.2.2 v (τ + 1)))
      encVerifInput encBool := by
    refine ComputableInPolyTime.allWithInput hrangeN ?_
    refine ComputableInPolyTime.allWithInput
      (ComputableInPolyTime.range.comp (hT.comp (fst _ _))) ?_
    let encQ := encPair (encPair encVerifInput encUnary) encUnary
    have hJ' : ComputableInPolyTime
        (fun q : ((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ =>
          compressIDM q.1.1.1) encQ encIDM :=
      hJ.comp ((fst encVerifInput encUnary).comp (fst (encPair encVerifInput encUnary) encUnary))
    have hassets' := encIDM_initAssets_polyTime hJ'
    have hW : ComputableInPolyTime
        (fun q : ((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ => q.1.1.2.2.2)
        encQ (encList (encList encNat)) :=
      (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))
    have hv : ComputableInPolyTime
        (fun q : ((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ => q.1.2)
        encQ encUnary := (snd encVerifInput encUnary).comp (fst _ _)
    have hτ1 : ComputableInPolyTime
        (fun q : ((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ => q.2 + 1)
        encQ encUnary := pt_succU (snd _ _)
    have hout := computableInPolyTime_outgoingByNat.comp (((hJ'.prod hW).prod hv).prod hτ1)
    have hinc := computableInPolyTime_incomingByNat.comp (((hJ'.prod hW).prod hv).prod hτ1)
    have hinit : ComputableInPolyTime
        (fun q : ((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ =>
          (compressIDM q.1.1.1).initAsset q.1.2) encQ encNat := by
      dsimp only [IDMInstance.initAsset_eq]
      exact pt_getD 0 hassets' hv
    have hB : ComputableInPolyTime
        (fun q : ((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ => q.1.1.2.1.getD q.1.2 0)
        encQ encNat :=
      pt_getD 0 ((fst _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))) hv
    have hd : ComputableInPolyTime
        (fun q : ((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ => q.1.1.2.2.1)
        encQ encNat :=
      (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))
    exact pt_le hout (pt_add (pt_add (pt_mul hd hinit) hB) hinc)
  have htot : ComputableInPolyTime
      (fun x : IDMInstance × (List ℕ × (ℕ × List (List ℕ))) =>
        (List.range x.1.debts.length).all fun e =>
          decide (paidByNat x.2.2.2 e (distinctTimes x.1).length ≤
            x.2.2.1 * ((compressIDM x.1).debts.getD e defaultDebt).amount))
      encVerifInput encBool := by
    refine ComputableInPolyTime.allWithInput hrangeM ?_
    let encP := encPair encVerifInput encUnary
    have hJ' : ComputableInPolyTime
        (fun p : (IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ => compressIDM p.1.1)
        encP encIDM := hJ.comp (fst encVerifInput encUnary)
    have hdebts' := encIDM_debts_polyTime hJ'
    have hT' : ComputableInPolyTime
        (fun p : (IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ =>
          (distinctTimes p.1.1).length) encP encUnary := hT.comp (fst encVerifInput encUnary)
    have hW : ComputableInPolyTime
        (fun p : (IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ => p.1.2.2.2)
        encP (encList (encList encNat)) :=
      (snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst encVerifInput encUnary)))
    have hpb :=
      computableInPolyTime_paidByNat.comp ((hW.prod (snd encVerifInput encUnary)).prod hT')
    have hdebt : ComputableInPolyTime
        (fun p : (IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ =>
          (compressIDM p.1.1).debts.getD p.2 defaultDebt) encP encDebt :=
      pt_getD defaultDebt hdebts' (snd encVerifInput encUnary)
    have ha : ComputableInPolyTime
        (fun p : (IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ =>
          ((compressIDM p.1.1).debts.getD p.2 defaultDebt).amount) encP encNat :=
      encDebt_amount_polyTime hdebt
    have hd : ComputableInPolyTime
        (fun p : (IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ => p.1.2.2.1) encP encNat :=
      (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (fst encVerifInput encUnary)))
    exact pt_le hpb (pt_mul hd ha)
  have hstart : ComputableInPolyTime
      (fun x : IDMInstance × (List ℕ × (ℕ × List (List ℕ))) =>
        (List.range x.1.debts.length).all fun e =>
          let st := ((compressIDM x.1).debts.getD e defaultDebt).start
          (List.range (distinctTimes x.1).length).all fun τ =>
            decide (τ + 1 < st → tableEntry x.2.2.2 e (τ + 1) = 0))
      encVerifInput encBool := by
    refine ComputableInPolyTime.allWithInput hrangeM ?_
    refine ComputableInPolyTime.allWithInput
      (ComputableInPolyTime.range.comp (hT.comp (fst _ _))) ?_
    let encQ := encPair (encPair encVerifInput encUnary) encUnary
    have hJ' : ComputableInPolyTime
        (fun q : ((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ =>
          compressIDM q.1.1.1) encQ encIDM :=
      hJ.comp ((fst encVerifInput encUnary).comp (fst (encPair encVerifInput encUnary) encUnary))
    have hdebts' := encIDM_debts_polyTime hJ'
    have he : ComputableInPolyTime
        (fun q : ((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ => q.1.2)
        encQ encUnary := (snd encVerifInput encUnary).comp (fst _ _)
    have hdebt : ComputableInPolyTime
        (fun q : ((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ =>
          (compressIDM q.1.1.1).debts.getD q.1.2 defaultDebt) encQ encDebt :=
      pt_getD defaultDebt hdebts' he
    have hst : ComputableInPolyTime
        (fun q : ((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ =>
          ((compressIDM q.1.1.1).debts.getD q.1.2 defaultDebt).start) encQ encNat :=
      encDebt_start_polyTime hdebt
    have hτ1 : ComputableInPolyTime
        (fun q : ((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ => q.2 + 1)
        encQ encUnary := pt_succU (snd _ _)
    have hτB : ComputableInPolyTime
        (fun q : ((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ => q.2 + 1)
        encQ encNat := unary_to_binary.comp hτ1
    have hW : ComputableInPolyTime
        (fun q : ((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ => q.1.1.2.2.2)
        encQ (encList (encList encNat)) :=
      (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))
    have hte := computableInPolyTime_tableEntry.comp ((hW.prod he).prod hτ1)
    exact pt_decide_imp (pt_lt hτB hst) (pt_eq hte (const 0))
  have hwh : ComputableInPolyTime
      (fun x : IDMInstance × (List ℕ × (ℕ × List (List ℕ))) =>
        (List.range x.1.initAssets.length).all fun v =>
          (List.range (distinctTimes x.1).length).all fun τ =>
            (List.range x.1.debts.length).all fun e =>
              let debt := (compressIDM x.1).debts.getD e defaultDebt;
              !(decide (debt.debtor = v ∧ debt.deadline ≤ τ + 1 ∧
                  paidByNat x.2.2.2 e (τ + 1) < x.2.2.1 * debt.amount) &&
                (match (generalizing := false) variant with
                | .AoN =>
                  decide (x.2.2.1 * debt.amount +
                    outgoingByNat (compressIDM x.1) x.2.2.2 v (τ + 1) ≤
                    x.2.2.1 * (compressIDM x.1).initAsset v + x.2.1.getD v 0 +
                      incomingByNat (compressIDM x.1) x.2.2.2 v (τ + 1))
                | .PP =>
                  decide (outgoingByNat (compressIDM x.1) x.2.2.2 v (τ + 1) <
                    x.2.2.1 * (compressIDM x.1).initAsset v + x.2.1.getD v 0 +
                      incomingByNat (compressIDM x.1) x.2.2.2 v (τ + 1))
                | .FP =>
                  decide (outgoingByNat (compressIDM x.1) x.2.2.2 v (τ + 1) <
                    x.2.2.1 * (compressIDM x.1).initAsset v + x.2.1.getD v 0 +
                      incomingByNat (compressIDM x.1) x.2.2.2 v (τ + 1)))))
      encVerifInput encBool := by
    refine ComputableInPolyTime.allWithInput hrangeN ?_
    refine ComputableInPolyTime.allWithInput
      (ComputableInPolyTime.range.comp (hT.comp (fst _ _))) ?_
    refine ComputableInPolyTime.allWithInput
      (hrangeM.comp ((fst _ _).comp (fst _ _))) ?_
    let encR := encPair (encPair (encPair encVerifInput encUnary) encUnary) encUnary
    have hfst3 : ComputableInPolyTime
        (fun q : (((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ) × ℕ => q.1.1.1)
        encR encVerifInput :=
      (fst encVerifInput encUnary).comp ((fst _ _).comp (fst _ _))
    have hJ' : ComputableInPolyTime
        (fun q : (((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ) × ℕ =>
          compressIDM q.1.1.1.1) encR encIDM := hJ.comp hfst3
    have hdebts' := encIDM_debts_polyTime hJ'
    have hassets' := encIDM_initAssets_polyTime hJ'
    have hdebt : ComputableInPolyTime
        (fun q : (((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ) × ℕ =>
          (compressIDM q.1.1.1.1).debts.getD q.2 defaultDebt) encR encDebt :=
      pt_getD defaultDebt hdebts' (snd _ _)
    have hdeb := encDebt_debtor_polyTime hdebt
    have hdl := encDebt_deadline_polyTime hdebt
    have hamt := encDebt_amount_polyTime hdebt
    have hv : ComputableInPolyTime
        (fun q : (((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ) × ℕ => q.1.1.2)
        encR encUnary := (snd encVerifInput encUnary).comp ((fst _ _).comp (fst _ _))
    have hvB : ComputableInPolyTime
        (fun q : (((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ) × ℕ => q.1.1.2)
        encR encNat := unary_to_binary.comp hv
    have hτ1 : ComputableInPolyTime
        (fun q : (((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ) × ℕ => q.1.2 + 1)
        encR encUnary := pt_succU ((snd _ _).comp (fst _ _))
    have hτB : ComputableInPolyTime
        (fun q : (((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ) × ℕ => q.1.2 + 1)
        encR encNat := unary_to_binary.comp hτ1
    have hW : ComputableInPolyTime
        (fun q : (((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ) × ℕ => q.1.1.1.2.2.2)
        encR (encList (encList encNat)) :=
      (snd _ _).comp ((snd _ _).comp ((snd _ _).comp hfst3))
    have hd : ComputableInPolyTime
        (fun q : (((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ) × ℕ => q.1.1.1.2.2.1)
        encR encNat :=
      (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hfst3))
    have hB : ComputableInPolyTime
        (fun q : (((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ) × ℕ =>
          q.1.1.1.2.1.getD q.1.1.2 0) encR encNat :=
      pt_getD 0 ((fst _ _).comp ((snd _ _).comp hfst3)) hv
    have hpb := computableInPolyTime_paidByNat.comp ((hW.prod (snd _ _)).prod hτ1)
    have hout := computableInPolyTime_outgoingByNat.comp (((hJ'.prod hW).prod hv).prod hτ1)
    have hinc := computableInPolyTime_incomingByNat.comp (((hJ'.prod hW).prod hv).prod hτ1)
    have hinit : ComputableInPolyTime
        (fun q : (((IDMInstance × (List ℕ × (ℕ × List (List ℕ)))) × ℕ) × ℕ) × ℕ =>
          (compressIDM q.1.1.1.1).initAsset q.1.1.2) encR encNat := by
      dsimp only [IDMInstance.initAsset_eq]
      exact pt_getD 0 hassets' hv
    have hleft := pt_decide_and (pt_eq hdeb hvB)
      (pt_decide_and (pt_le hdl hτB) (pt_lt hpb (pt_mul hd hamt)))
    have hrhs := pt_add (pt_add (pt_mul hd hinit) hB) hinc
    cases variant with
    | AoN => exact pt_not (pt_and hleft (pt_le (pt_add (pt_mul hd hamt) hout) hrhs))
    | PP => exact pt_not (pt_and hleft (pt_lt hout hrhs))
    | FP => exact pt_not (pt_and hleft (pt_lt hout hrhs))
  unfold verifyCompressedSchedule
  exact pt_and (pt_and (pt_and (pt_and (pt_and (pt_and hwf hden) hvar) hcash) htot) hstart) hwh

/-- **Lemma 1 (`lem:polyverif`, Part 2)**: counting bankrupt banks runs in polynomial time. -/
theorem computableInPolyTime_countBankruptCompressed :
    ComputableInPolyTime
      (fun x : IDMInstance × (ℕ × List (List ℕ)) =>
        countBankruptCompressed x.1 x.2.1 x.2.2)
      (encPair encIDM (encPair encNat (encList (encList encNat)))) encUnary := by
  let encX := encPair encIDM (encPair encNat (encList (encList encNat)))
  have hJ : ComputableInPolyTime
      (fun x : IDMInstance × (ℕ × List (List ℕ)) => compressIDM x.1) encX encIDM :=
    computableInPolyTime_compressIDM.comp (fst _ _)
  have hT : ComputableInPolyTime
      (fun x : IDMInstance × (ℕ × List (List ℕ)) => (distinctTimes x.1).length) encX encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (computableInPolyTime_distinctTimes.comp (fst _ _))
  have hrangeN : ComputableInPolyTime
      (fun x : IDMInstance × (ℕ × List (List ℕ)) => List.range x.1.initAssets.length)
      encX (encList encUnary) :=
    ComputableInPolyTime.range.comp (polyTime_initAssets_len.comp (fst _ _))
  have hrangeM : ComputableInPolyTime
      (fun x : IDMInstance × (ℕ × List (List ℕ)) => List.range x.1.debts.length)
      encX (encList encUnary) :=
    ComputableInPolyTime.range.comp (polyTime_debts_len.comp (fst _ _))
  unfold countBankruptCompressed
  have hf : ComputableInPolyTime
      (fun x : IDMInstance × (ℕ × List (List ℕ)) =>
        (List.range x.1.initAssets.length).filter fun v =>
          (List.range x.1.debts.length).any fun e =>
            let debt := (compressIDM x.1).debts.getD e defaultDebt
            decide (debt.debtor = v) &&
              (List.range (distinctTimes x.1).length).any fun τ =>
                decide (debt.deadline ≤ τ + 1 ∧ paidByNat x.2.2 e (τ + 1) < x.2.1 * debt.amount))
      encX (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hrangeN ?_
    refine ComputableInPolyTime.anyWithInput (hrangeM.comp (fst encX encUnary)) ?_
    let encQ := encPair (encPair encX encUnary) encUnary
    have hfst2 : ComputableInPolyTime
        (fun q : ((IDMInstance × (ℕ × List (List ℕ))) × ℕ) × ℕ => q.1.1) encQ encX :=
      (fst encX encUnary).comp (fst (encPair encX encUnary) encUnary)
    have hJ' : ComputableInPolyTime
        (fun q : ((IDMInstance × (ℕ × List (List ℕ))) × ℕ) × ℕ => compressIDM q.1.1.1)
        encQ encIDM := hJ.comp hfst2
    have hdebts' := encIDM_debts_polyTime hJ'
    have hdebt : ComputableInPolyTime
        (fun q : ((IDMInstance × (ℕ × List (List ℕ))) × ℕ) × ℕ =>
          (compressIDM q.1.1.1).debts.getD q.2 defaultDebt) encQ encDebt :=
      pt_getD defaultDebt hdebts' (snd _ _)
    have hdeb := encDebt_debtor_polyTime hdebt
    have hvB : ComputableInPolyTime
        (fun q : ((IDMInstance × (ℕ × List (List ℕ))) × ℕ) × ℕ => q.1.2) encQ encNat :=
      unary_to_binary.comp ((snd encX encUnary).comp (fst _ _))
    have hany : ComputableInPolyTime
        (fun q : ((IDMInstance × (ℕ × List (List ℕ))) × ℕ) × ℕ =>
          (List.range (distinctTimes q.1.1.1).length).any fun τ =>
            decide (((compressIDM q.1.1.1).debts.getD q.2 defaultDebt).deadline ≤ τ + 1 ∧
              paidByNat q.1.1.2.2 q.2 (τ + 1) <
                q.1.1.2.1 * ((compressIDM q.1.1.1).debts.getD q.2 defaultDebt).amount))
        encQ encBool := by
      refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.range.comp (hT.comp hfst2)) ?_
      let encT := encPair encQ encUnary
      have hdebt' : ComputableInPolyTime
          (fun t : (((IDMInstance × (ℕ × List (List ℕ))) × ℕ) × ℕ) × ℕ =>
            (compressIDM t.1.1.1.1).debts.getD t.1.2 defaultDebt) encT encDebt :=
        hdebt.comp (fst encQ encUnary)
      have hdl := encDebt_deadline_polyTime hdebt'
      have hamt := encDebt_amount_polyTime hdebt'
      have hτ1 : ComputableInPolyTime
          (fun t : (((IDMInstance × (ℕ × List (List ℕ))) × ℕ) × ℕ) × ℕ => t.2 + 1)
          encT encUnary := pt_succU (snd _ _)
      have hτB : ComputableInPolyTime
          (fun t : (((IDMInstance × (ℕ × List (List ℕ))) × ℕ) × ℕ) × ℕ => t.2 + 1)
          encT encNat := unary_to_binary.comp hτ1
      have hW : ComputableInPolyTime
          (fun t : (((IDMInstance × (ℕ × List (List ℕ))) × ℕ) × ℕ) × ℕ => t.1.1.1.2.2)
          encT (encList (encList encNat)) :=
        (snd _ _).comp ((snd _ _).comp (hfst2.comp (fst encQ encUnary)))
      have he : ComputableInPolyTime
          (fun t : (((IDMInstance × (ℕ × List (List ℕ))) × ℕ) × ℕ) × ℕ => t.1.2)
          encT encUnary := (snd _ _).comp (fst encQ encUnary)
      have hd : ComputableInPolyTime
          (fun t : (((IDMInstance × (ℕ × List (List ℕ))) × ℕ) × ℕ) × ℕ => t.1.1.1.2.1)
          encT encNat :=
        (fst _ _).comp ((snd _ _).comp (hfst2.comp (fst encQ encUnary)))
      have hpb := computableInPolyTime_paidByNat.comp ((hW.prod he).prod hτ1)
      exact pt_decide_and (pt_le hdl hτB) (pt_lt hpb (pt_mul hd hamt))
    exact pt_and (pt_eq hdeb hvB) hany
  exact (ComputableInPolyTime.length_list encUnary).comp hf

theorem computableInPolyTime_checkBailoutBudget :
    ComputableInPolyTime
      (fun x : (IDMInstance × ℕ) × (List ℕ × (ℕ × List (List ℕ))) =>
        checkBailoutBudget x.1.1 x.1.2 x.2.1 x.2.2.1)
      (encPair encIDMBound (encPair (encList encNat) (encPair encNat (encList (encList encNat)))))
      encBool := by
  unfold checkBailoutBudget
  let encIn :=
    encPair encIDMBound (encPair (encList encNat) (encPair encNat (encList (encList encNat))))
  have hrangeN : ComputableInPolyTime
      (fun x : (IDMInstance × ℕ) × (List ℕ × (ℕ × List (List ℕ))) =>
        List.range x.1.1.initAssets.length) encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp (polyTime_initAssets_len.comp ((fst _ _).comp (fst _ _)))
  have hmap : ComputableInPolyTime
      (fun x : (IDMInstance × ℕ) × (List ℕ × (ℕ × List (List ℕ))) =>
        (List.range x.1.1.initAssets.length).map fun v => x.2.1.getD v 0)
      encIn (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hrangeN ?_
    have hB : ComputableInPolyTime
        (fun p : ((IDMInstance × ℕ) × (List ℕ × (ℕ × List (List ℕ)))) × ℕ => p.1.2.1)
        (encPair encIn encUnary) (encList encNat) :=
      (fst _ _).comp ((snd _ _).comp (fst encIn encUnary))
    exact pt_getD 0 hB (snd encIn encUnary)
  have hsum : ComputableInPolyTime
      (fun x : (IDMInstance × ℕ) × (List ℕ × (ℕ × List (List ℕ))) =>
        ((List.range x.1.1.initAssets.length).map fun v => x.2.1.getD v 0).sum)
      encIn encNat :=
    (show ComputableInPolyTime List.sum (encList encNat) encNat by fun_prop).comp hmap
  have hd : ComputableInPolyTime
      (fun x : (IDMInstance × ℕ) × (List ℕ × (ℕ × List (List ℕ))) => x.2.2.1) encIn encNat :=
    (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hb : ComputableInPolyTime
      (fun x : (IDMInstance × ℕ) × (List ℕ × (ℕ × List (List ℕ))) => x.1.2) encIn encNat :=
    (snd _ _).comp (fst _ _)
  exact pt_le hsum (pt_mul hd hb)

end Papers.arxiv_2403_02198
