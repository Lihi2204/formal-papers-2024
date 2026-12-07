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

public import Papers.arxiv_2403_02198.BankruptcyMinConstAoN

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Theorem 2 (`thm:bankminconstant`): AoN Completeness, Polytime, and NP-Completeness

Proves completeness (`thm2AoNRed_complete`), equivalence (`thm2AoNRed_mem_iff`), polynomial-time
computability (`computableInPolyTime_thm2AoNRed`), and NP-completeness
(`thm2_bankruptcyMinimization_aon_npComplete`) for `thm2AoNRed` on the full 47-arc `thm2Digraph`
with `k = 16`.
-/

public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Completeness on All 47 Arcs -/

private def branchPayMask : List ℕ := [1, 2, 3, 5, 7, 8, 9, 11, 12, 15, 16, 17, 19]

private def branchPay (j : Fin 40) : ℕ :=
  if j.1 % 20 ∈ branchPayMask then 1 else 0

private def branchIn (v : ℕ) : ℕ :=
  ∑ j : Fin 40,
    if (thm2AoNAllBranchDebts[j.1]'(by rw [thm2AoNAllBranchDebts_len]; exact j.2)).creditor = v
    then branchPay j else 0

private def branchOut (v : ℕ) : ℕ :=
  ∑ j : Fin 40,
    if (thm2AoNAllBranchDebts[j.1]'(by rw [thm2AoNAllBranchDebts_len]; exact j.2)).debtor = v
    then branchPay j else 0

private lemma branch_flow_decide : ∀ v : Fin 32,
    (branchIn v.1 : ℤ) - (branchOut v.1 : ℤ) =
      if v.1 = 17 ∨ v.1 = 30 then -1 else if v.1 = 31 then 2 else 0 := by
  decide

private lemma branch_unpaid_debtor_decide : ∀ j : Fin 40, branchPay j = 0 →
    (thm2AoNAllBranchDebts[j.1]'(by rw [thm2AoNAllBranchDebts_len]; exact j.2)).debtor ∈
      thm2AoNForcedDebtors ∧
    (thm2AoNAllBranchDebts[j.1]'(by rw [thm2AoNAllBranchDebts_len]; exact j.2)).debtor ∉
      ({0, 4, 17, 30, 31} : Finset ℕ) := by
  decide

private lemma branch_amount_eq_one : ∀ j : Fin 40,
    (thm2AoNAllBranchDebts[j.1]'(by rw [thm2AoNAllBranchDebts_len]; exact j.2)).amount = 1 := by
  decide

private lemma branch_start_eq_one : ∀ j : Fin 40,
    (thm2AoNAllBranchDebts[j.1]'(by rw [thm2AoNAllBranchDebts_len]; exact j.2)).start = 1 := by
  decide

private lemma branch_deadline_eq_one : ∀ j : Fin 40,
    (thm2AoNAllBranchDebts[j.1]'(by rw [thm2AoNAllBranchDebts_len]; exact j.2)).deadline = 1 := by
  decide

private def thm2AoNCompleteSched (ds' : List ℕ) (K : ℕ)
    (pick : Fin ds'.length → Bool) : Schedule := fun e t =>
  if _h0 : e = 0 then if t = 1 then (K : ℚ) else 0
  else if _h1 : e = 1 then if t = 2 then (K : ℚ) else 0
  else if h2 : e < 2 + ds'.length then
    let i : Fin ds'.length := ⟨e - 2, by omega⟩
    if (pick i ∧ t = 1) ∨ (!pick i ∧ t = 2) then (ds'[i] : ℚ) else 0
  else if e = 2 + ds'.length then if t = 1 then (K : ℚ) else 0
  else if e = 3 + ds'.length then if t = 2 then (K : ℚ) else 0
  else if e < 8 + ds'.length then 0
  else if h48 : e < 48 + ds'.length then
    if t = 1 then (branchPay ⟨e - (8 + ds'.length), by omega⟩ : ℚ) else 0
  else 0

private lemma thm2AoNCompleteSched_zero (ds' : List ℕ) (K : ℕ) (pick : Fin ds'.length → Bool)
    (t : ℕ) : thm2AoNCompleteSched ds' K pick 0 t = if t = 1 then (K : ℚ) else 0 := by
  simp [thm2AoNCompleteSched]

private lemma thm2AoNCompleteSched_one (ds' : List ℕ) (K : ℕ) (pick : Fin ds'.length → Bool)
    (t : ℕ) : thm2AoNCompleteSched ds' K pick 1 t = if t = 2 then (K : ℚ) else 0 := by
  simp [thm2AoNCompleteSched]

private lemma thm2AoNCompleteSched_three (ds' : List ℕ) (K : ℕ) (pick : Fin ds'.length → Bool)
    (t : ℕ) :
    thm2AoNCompleteSched ds' K pick (2 + ds'.length) t = if t = 1 then (K : ℚ) else 0 := by
  simp [thm2AoNCompleteSched, show 2 + ds'.length ≠ 1 by omega]

private lemma thm2AoNCompleteSched_four (ds' : List ℕ) (K : ℕ) (pick : Fin ds'.length → Bool)
    (t : ℕ) :
    thm2AoNCompleteSched ds' K pick (3 + ds'.length) t = if t = 2 then (K : ℚ) else 0 := by
  simp [thm2AoNCompleteSched, show 3 + ds'.length ≠ 1 by omega,
    show ¬ (3 + ds'.length < 2 + ds'.length) by omega]

private lemma thm2AoNCompleteSched_bridge (ds' : List ℕ) (K : ℕ) (pick : Fin ds'.length → Bool)
    (e : ℕ) (h1 : 4 + ds'.length ≤ e) (h2 : e < 8 + ds'.length) (t : ℕ) :
    thm2AoNCompleteSched ds' K pick e t = 0 := by
  have : e ≠ 0 := by omega
  have : e ≠ 1 := by omega
  have : ¬ e < 2 + ds'.length := by omega
  have : e ≠ 2 + ds'.length := by omega
  have : e ≠ 3 + ds'.length := by omega
  simp [thm2AoNCompleteSched, *]

private lemma thm2AoNCompleteSched_branch (ds' : List ℕ) (K : ℕ) (pick : Fin ds'.length → Bool)
    {e : ℕ} (j : Fin 40) (he : e = 8 + ds'.length + j.1) (t : ℕ) :
    thm2AoNCompleteSched ds' K pick e t = if t = 1 then (branchPay j : ℚ) else 0 := by
  have h0 : e ≠ 0 := by omega
  have h1 : e ≠ 1 := by omega
  have h2 : ¬ e < 2 + ds'.length := by omega
  have h3 : e ≠ 2 + ds'.length := by omega
  have h4 : e ≠ 3 + ds'.length := by omega
  have h8 : ¬ e < 8 + ds'.length := by omega
  have h48 : e < 48 + ds'.length := by omega
  have hj : (⟨e - (8 + ds'.length), by omega⟩ : Fin 40) = j := Fin.ext (by dsimp; omega)
  simp only [thm2AoNCompleteSched, h0, h1, h2, h3, h4, h8, h48, ↓reduceIte, ↓reduceDIte, hj]

private lemma thm2AoN_complete_cash (ds : List ℕ) :
    ∀ (pick : Fin (normalizePartition ds).length → Bool),
      (∑ i : Fin (normalizePartition ds).length,
        if pick i then (normalizePartition ds)[i] else 0) = (normalizePartition ds).sum / 2 →
      (∑ i : Fin (normalizePartition ds).length,
        if !pick i then (normalizePartition ds)[i] else 0) = (normalizePartition ds).sum / 2 →
      ∀ v < 32, ∀ t ≤ 3,
        (thm2AoNRed ds).1.cash
            (thm2AoNCompleteSched (normalizePartition ds) ((normalizePartition ds).sum / 2) pick)
            v t =
          if v = 0 then if t = 0 then (2 * ((normalizePartition ds).sum / 2 : ℕ) : ℚ)
            else if t = 1 then (((normalizePartition ds).sum / 2 : ℕ) : ℚ) else 0
          else if v = 4 then if t = 0 then 0
            else if t = 1 then (((normalizePartition ds).sum / 2 : ℕ) : ℚ)
            else (2 * ((normalizePartition ds).sum / 2 : ℕ) : ℚ)
          else if v = 17 ∨ v = 30 then if t = 0 then (1 : ℚ) else 0
          else if v = 31 then if t = 0 then 0 else (2 : ℚ)
          else 0 := by
  set ds' := normalizePartition ds
  set K := ds'.sum / 2
  set M := 2 * K + 1
  set I := (thm2AoNRed ds).1
  intro pick hpick_sum hpick_compl
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hlen_I : I.debts.length = 48 + ds'.length := thm2AoNRed_debts_length ds
  have hdebt_at := thm2AoNRed_debt_at ds (ds' := ds') (K := K) (M := M) (I := I)
  set σ := thm2AoNCompleteSched ds' K pick
  have hσ0 : ∀ t, σ 0 t = if t = 1 then (K : ℚ) else 0 := thm2AoNCompleteSched_zero ds' K pick
  have hσ1 : ∀ t, σ 1 t = if t = 2 then (K : ℚ) else 0 := thm2AoNCompleteSched_one ds' K pick
  have hσ3 : ∀ t, σ (2 + ds'.length) t = if t = 1 then (K : ℚ) else 0 :=
    thm2AoNCompleteSched_three ds' K pick
  have hσ4 : ∀ t, σ (3 + ds'.length) t = if t = 2 then (K : ℚ) else 0 :=
    thm2AoNCompleteSched_four ds' K pick
  have hσ_bridge : ∀ e, 4 + ds'.length ≤ e → e < 8 + ds'.length → ∀ t, σ e t = 0 :=
    thm2AoNCompleteSched_bridge ds' K pick
  have hσ_branch : ∀ (e : Fin I.debts.length) (j : Fin 40), e.1 = 8 + ds'.length + j.1 →
      ∀ t, σ e.1 t = if t = 1 then (branchPay j : ℚ) else 0 :=
    fun e j he => thm2AoNCompleteSched_branch ds' K pick j he
  have h23_sum1 : (∑ e : Fin I.debts.length,
      if 2 ≤ e.1 ∧ e.1 < 2 + ds'.length then σ e.1 1 else 0) = (K : ℚ) := by
    let emb : Fin ds'.length ↪ Fin I.debts.length :=
      ⟨fun i => ⟨2 + i.1, by omega⟩, fun i j hij => Fin.ext (by
        have := congrArg Fin.val hij; dsimp only at this; omega)⟩
    have hemb : ∀ i, (emb i).1 = 2 + i.1 := fun _ => rfl
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) (fun e _ hne => by
      split_ifs with hr
      · exfalso; apply hne
        exact Finset.mem_map.mpr ⟨⟨e.1 - 2, by omega⟩, Finset.mem_univ _,
          Fin.ext (by rw [hemb]; dsimp only; omega)⟩
      · rfl), Finset.sum_map]
    have : (∑ i : Fin ds'.length, if 2 ≤ (emb i).1 ∧
      (emb i).1 < 2 + ds'.length then σ (emb i).1 1 else 0) =
        ((∑ i : Fin ds'.length, if pick i then ds'[i] else 0 : ℕ) : ℚ) := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl; intro i _
      have hlt : 2 + i.1 < 2 + ds'.length := by omega
      have hne0 : 2 + i.1 ≠ 0 := by omega
      have hne1 : 2 + i.1 ≠ 1 := by omega
      rw [hemb]
      simp only [le_add_iff_nonneg_right, zero_le, hlt, and_self, ↓reduceIte, σ,
        thm2AoNCompleteSched, hne0, hne1, ↓reduceDIte, Nat.add_sub_cancel_left]
      cases pick i <;> simp
    rw [this]; exact_mod_cast hpick_sum
  have h23_sum2 : (∑ e : Fin I.debts.length,
      if 2 ≤ e.1 ∧ e.1 < 2 + ds'.length then σ e.1 2 else 0) = (K : ℚ) := by
    let emb : Fin ds'.length ↪ Fin I.debts.length :=
      ⟨fun i => ⟨2 + i.1, by omega⟩, fun i j hij => Fin.ext (by
        have := congrArg Fin.val hij; dsimp only at this; omega)⟩
    have hemb : ∀ i, (emb i).1 = 2 + i.1 := fun _ => rfl
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) (fun e _ hne => by
      split_ifs with hr
      · exfalso; apply hne
        exact Finset.mem_map.mpr ⟨⟨e.1 - 2, by omega⟩, Finset.mem_univ _,
          Fin.ext (by rw [hemb]; dsimp only; omega)⟩
      · rfl), Finset.sum_map]
    have : (∑ i : Fin ds'.length, if 2 ≤ (emb i).1 ∧
      (emb i).1 < 2 + ds'.length then σ (emb i).1 2 else 0) =
        ((∑ i : Fin ds'.length, if !pick i then ds'[i] else 0 : ℕ) : ℚ) := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl; intro i _
      have hlt : 2 + i.1 < 2 + ds'.length := by omega
      have hne0 : 2 + i.1 ≠ 0 := by omega
      have hne1 : 2 + i.1 ≠ 1 := by omega
      rw [hemb]
      simp only [le_add_iff_nonneg_right, zero_le, hlt, and_self, ↓reduceIte, σ,
        thm2AoNCompleteSched, hne0, hne1, ↓reduceDIte, Nat.add_sub_cancel_left]
      cases pick i <;> simp
    rw [this]; exact_mod_cast hpick_compl
  have hbr_in_sum : ∀ v : ℕ, (∑ e : Fin I.debts.length,
      if 8 + ds'.length ≤ e.1 ∧ I.debts[e].creditor = v then σ e.1 1 else 0) =
      (branchIn v : ℚ) := by
    intro v
    let emb : Fin 40 ↪ Fin I.debts.length :=
      ⟨fun j => ⟨8 + ds'.length + j.1, by omega⟩, fun i j hij => Fin.ext (by
        have := congrArg Fin.val hij; dsimp only at this; omega)⟩
    have hemb : ∀ j, (emb j).1 = 8 + ds'.length + j.1 := fun _ => rfl
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) (fun e _ hne => by
      split_ifs with hr
      · exfalso; apply hne
        exact Finset.mem_map.mpr ⟨⟨e.1 - (8 + ds'.length), by omega⟩, Finset.mem_univ _,
          Fin.ext (by rw [hemb]; dsimp only; omega)⟩
      · rfl), Finset.sum_map]
    dsimp only [branchIn]; rw [Nat.cast_sum]
    apply Finset.sum_congr rfl; intro j _
    obtain ⟨j', hj', hd⟩ := (hdebt_at (emb j)).2.2.2.2.2.2.2.2.2 (by rw [hemb]; omega)
    have hjj : j' = j := Fin.ext (by rw [hemb] at hj'; omega)
    rw [hjj] at hd
    rw [hσ_branch (emb j) j (hemb j) 1, hd]
    simp only [hemb, le_add_iff_nonneg_right, zero_le, true_and, ↓reduceIte]
    split_ifs <;> simp
  have hbr_out_sum : ∀ v : ℕ, (∑ e : Fin I.debts.length,
      if 8 + ds'.length ≤ e.1 ∧ I.debts[e].debtor = v then σ e.1 1 else 0) =
      (branchOut v : ℚ) := by
    intro v
    let emb : Fin 40 ↪ Fin I.debts.length :=
      ⟨fun j => ⟨8 + ds'.length + j.1, by omega⟩, fun i j hij => Fin.ext (by
        have := congrArg Fin.val hij; dsimp only at this; omega)⟩
    have hemb : ∀ j, (emb j).1 = 8 + ds'.length + j.1 := fun _ => rfl
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) (fun e _ hne => by
      split_ifs with hr
      · exfalso; apply hne
        exact Finset.mem_map.mpr ⟨⟨e.1 - (8 + ds'.length), by omega⟩, Finset.mem_univ _,
          Fin.ext (by rw [hemb]; dsimp only; omega)⟩
      · rfl), Finset.sum_map]
    dsimp only [branchOut]; rw [Nat.cast_sum]
    apply Finset.sum_congr rfl; intro j _
    obtain ⟨j', hj', hd⟩ := (hdebt_at (emb j)).2.2.2.2.2.2.2.2.2 (by rw [hemb]; omega)
    have hjj : j' = j := Fin.ext (by rw [hemb] at hj'; omega)
    rw [hjj] at hd
    rw [hσ_branch (emb j) j (hemb j) 1, hd]
    simp only [hemb, le_add_iff_nonneg_right, zero_le, true_and, ↓reduceIte]
    split_ifs <;> simp
  have hnet_eq : ∀ v < 32, ∀ t ∈ ({1, 2, 3} : Finset ℕ),
      I.incoming σ v t - I.outgoing σ v t =
        if t = 1 then
          (if v = 0 then -(K : ℚ)
           else if v = 4 then (K : ℚ)
           else if v = 17 ∨ v = 30 then (-1 : ℚ)
           else if v = 31 then (2 : ℚ)
           else 0)
        else if t = 2 then
          (if v = 0 then -(K : ℚ) else if v = 4 then (K : ℚ) else 0)
        else 0 := by
    intro v hv32 t ht
    have ht123 : t = 1 ∨ t = 2 ∨ t = 3 := by simpa using ht
    have hin_eq : I.incoming σ v t =
        (if v = 2 ∧ t = 1 then (K : ℚ) else 0) +
        (if v = 2 ∧ t = 2 then (K : ℚ) else 0) +
        (if v = 3 ∧ (t = 1 ∨ t = 2) then (K : ℚ) else 0) +
        (if v = 4 ∧ t = 1 then (K : ℚ) else 0) +
        (if v = 4 ∧ t = 2 then (K : ℚ) else 0) +
        (if t = 1 then (branchIn v : ℚ) else 0) := by
      dsimp only [IDMInstance.incoming_eq]
      have hterm : ∀ e : Fin I.debts.length,
          (if I.debts[e].creditor = v then σ e.1 t else 0) =
            (if e.1 = 0 ∧ v = 2 then σ e.1 t else 0) +
            (if e.1 = 1 ∧ v = 2 then σ e.1 t else 0) +
            (if (2 ≤ e.1 ∧ e.1 < 2 + ds'.length) ∧ v = 3 then σ e.1 t else 0) +
            (if e.1 = 2 + ds'.length ∧ v = 4 then σ e.1 t else 0) +
            (if e.1 = 3 + ds'.length ∧ v = 4 then σ e.1 t else 0) +
            (if 8 + ds'.length ≤ e.1 ∧ I.debts[e].creditor = v then σ e.1 t else 0) := by
        intro e
        by_cases h0 : e.1 = 0
        · rw [(hdebt_at e).1 h0]; dsimp only
          have c1 : e.1 ≠ 1 := by omega
          have c2 : ¬ (2 ≤ e.1 ∧ e.1 < 2 + ds'.length) := by omega
          have c3 : e.1 ≠ 2 + ds'.length := by omega
          have c4 : e.1 ≠ 3 + ds'.length := by omega
          have c5 : ¬ (8 + ds'.length ≤ e.1) := by omega
          simp only [c1, c2, c3, c4, c5, false_and, ↓reduceIte, add_zero]
          by_cases hv : v = 2
          · simp [h0, hv]
          · simp [hv, Ne.symm hv]
        · by_cases h1 : e.1 = 1
          · rw [(hdebt_at e).2.1 h1]; dsimp only
            have c2 : ¬ (2 ≤ e.1 ∧ e.1 < 2 + ds'.length) := by omega
            have c3 : e.1 ≠ 2 + ds'.length := by omega
            have c4 : e.1 ≠ 3 + ds'.length := by omega
            have c5 : ¬ (8 + ds'.length ≤ e.1) := by omega
            simp only [h0, c2, c3, c4, c5, false_and, ↓reduceIte, add_zero, zero_add]
            by_cases hv : v = 2
            · simp [h1, hv]
            · simp [hv, Ne.symm hv]
          · by_cases h2 : e.1 < 2 + ds'.length
            · rw [(hdebt_at e).2.2.1 (by omega) h2]; dsimp only
              have c2 : 2 ≤ e.1 ∧ e.1 < 2 + ds'.length := ⟨by omega, h2⟩
              have c3 : e.1 ≠ 2 + ds'.length := by omega
              have c4 : e.1 ≠ 3 + ds'.length := by omega
              have c5 : ¬ (8 + ds'.length ≤ e.1) := by omega
              simp only [h0, h1, c3, c4, c5, false_and, ↓reduceIte, add_zero, zero_add]
              by_cases hv : v = 3
              · simp [c2, hv]
              · simp [hv, Ne.symm hv]
            · by_cases h3 : e.1 = 2 + ds'.length
              · rw [(hdebt_at e).2.2.2.1 h3]; dsimp only
                have c2 : ¬ (2 ≤ e.1 ∧ e.1 < 2 + ds'.length) := by omega
                have c4 : e.1 ≠ 3 + ds'.length := by omega
                have c5 : ¬ (8 + ds'.length ≤ e.1) := by omega
                simp only [h0, h1, c2, c4, c5, false_and, ↓reduceIte, add_zero, zero_add]
                by_cases hv : v = 4
                · simp [h3, hv]
                · simp [hv, Ne.symm hv]
              · by_cases h4 : e.1 = 3 + ds'.length
                · rw [(hdebt_at e).2.2.2.2.1 h4]; dsimp only
                  have c2 : ¬ (2 ≤ e.1 ∧ e.1 < 2 + ds'.length) := by omega
                  have c5 : ¬ (8 + ds'.length ≤ e.1) := by omega
                  simp only [h0, h1, c2, h3, c5, false_and, ↓reduceIte, add_zero, zero_add]
                  by_cases hv : v = 4
                  · simp [h4, hv]
                  · simp [hv, Ne.symm hv]
                · by_cases h8 : e.1 < 8 + ds'.length
                  · rw [hσ_bridge e.1 (by omega) h8 t]; simp
                  · have c2 : ¬ (2 ≤ e.1 ∧ e.1 < 2 + ds'.length) := by omega
                    have c5 : 8 + ds'.length ≤ e.1 := by omega
                    simp only [h0, h1, c2, h3, h4, c5, false_and, true_and, ↓reduceIte, zero_add]
      simp_rw [hterm, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_) ?_
      · rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · dsimp only
          by_cases hv : v = 2
          · rcases ht123 with rfl | rfl | rfl <;> simp [hv, hσ0]
          · simp [hv]
        · intro e _ hne; have : e.1 ≠ 0 := fun h => hne (Fin.ext h); simp [this]
        · simp
      · rw [Finset.sum_eq_single ⟨1, by omega⟩]
        · dsimp only
          by_cases hv : v = 2
          · rcases ht123 with rfl | rfl | rfl <;> simp [hv, hσ1]
          · simp [hv]
        · intro e _ hne; have : e.1 ≠ 1 := fun h => hne (Fin.ext h); simp [this]
        · simp
      · by_cases hv3 : v = 3
        · subst hv3
          simp only [and_true]
          rcases ht123 with rfl | rfl | rfl
          · simp [h23_sum1]
          · simp [h23_sum2]
          · simp only [show (3 = 1 ∨ 3 = 2) ↔ False by decide]
            apply Finset.sum_eq_zero; intro e _
            split_ifs with hr
            · have h0 : e.1 ≠ 0 := by omega
              have h1 : e.1 ≠ 1 := by omega
              simp only [σ, thm2AoNCompleteSched, h0, h1, hr.2, ↓reduceDIte,
                show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, and_false, or_self,
                ite_false]
            · rfl
        · simp only [hv3, and_false, false_and, ↓reduceIte, Finset.sum_const_zero]
      · rw [Finset.sum_eq_single ⟨2 + ds'.length, by omega⟩]
        · dsimp only
          by_cases hv : v = 4
          · rcases ht123 with rfl | rfl | rfl <;> simp [hv, hσ3]
          · simp [hv]
        · intro e _ hne; have : e.1 ≠ 2 + ds'.length := fun h => hne (Fin.ext h); simp [this]
        · simp
      · rw [Finset.sum_eq_single ⟨3 + ds'.length, by omega⟩]
        · dsimp only
          by_cases hv : v = 4
          · rcases ht123 with rfl | rfl | rfl <;> simp [hv, hσ4]
          · simp [hv]
        · intro e _ hne; have : e.1 ≠ 3 + ds'.length := fun h => hne (Fin.ext h); simp [this]
        · simp
      · rcases ht123 with rfl | rfl | rfl
        · simp only [↓reduceIte]; exact hbr_in_sum v
        · simp only [show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
          apply Finset.sum_eq_zero; intro e _
          split_ifs with hr
          · obtain ⟨j, hj, _⟩ := (hdebt_at e).2.2.2.2.2.2.2.2.2 hr.1
            rw [hσ_branch e j hj 2]; simp
          · rfl
        · simp only [show (3 : ℕ) ≠ 1 by omega, ↓reduceIte]
          apply Finset.sum_eq_zero; intro e _
          split_ifs with hr
          · obtain ⟨j, hj, _⟩ := (hdebt_at e).2.2.2.2.2.2.2.2.2 hr.1
            rw [hσ_branch e j hj 3]; simp
          · rfl
    have hout_eq : I.outgoing σ v t =
        (if v = 0 ∧ t = 1 then (K : ℚ) else 0) +
        (if v = 0 ∧ t = 2 then (K : ℚ) else 0) +
        (if v = 2 ∧ (t = 1 ∨ t = 2) then (K : ℚ) else 0) +
        (if v = 3 ∧ t = 1 then (K : ℚ) else 0) +
        (if v = 3 ∧ t = 2 then (K : ℚ) else 0) +
        (if t = 1 then (branchOut v : ℚ) else 0) := by
      dsimp only [IDMInstance.outgoing_eq]
      have hterm : ∀ e : Fin I.debts.length,
          (if I.debts[e].debtor = v then σ e.1 t else 0) =
            (if e.1 = 0 ∧ v = 0 then σ e.1 t else 0) +
            (if e.1 = 1 ∧ v = 0 then σ e.1 t else 0) +
            (if (2 ≤ e.1 ∧ e.1 < 2 + ds'.length) ∧ v = 2 then σ e.1 t else 0) +
            (if e.1 = 2 + ds'.length ∧ v = 3 then σ e.1 t else 0) +
            (if e.1 = 3 + ds'.length ∧ v = 3 then σ e.1 t else 0) +
            (if 8 + ds'.length ≤ e.1 ∧ I.debts[e].debtor = v then σ e.1 t else 0) := by
        intro e
        by_cases h0 : e.1 = 0
        · rw [(hdebt_at e).1 h0]; dsimp only
          have c1 : e.1 ≠ 1 := by omega
          have c2 : ¬ (2 ≤ e.1 ∧ e.1 < 2 + ds'.length) := by omega
          have c3 : e.1 ≠ 2 + ds'.length := by omega
          have c4 : e.1 ≠ 3 + ds'.length := by omega
          have c5 : ¬ (8 + ds'.length ≤ e.1) := by omega
          simp only [c1, c2, c3, c4, c5, false_and, ↓reduceIte, add_zero]
          by_cases hv : v = 0
          · simp [h0, hv]
          · simp [hv, Ne.symm hv]
        · by_cases h1 : e.1 = 1
          · rw [(hdebt_at e).2.1 h1]; dsimp only
            have c2 : ¬ (2 ≤ e.1 ∧ e.1 < 2 + ds'.length) := by omega
            have c3 : e.1 ≠ 2 + ds'.length := by omega
            have c4 : e.1 ≠ 3 + ds'.length := by omega
            have c5 : ¬ (8 + ds'.length ≤ e.1) := by omega
            simp only [h0, c2, c3, c4, c5, false_and, ↓reduceIte, add_zero, zero_add]
            by_cases hv : v = 0
            · simp [h1, hv]
            · simp [hv, Ne.symm hv]
          · by_cases h2 : e.1 < 2 + ds'.length
            · rw [(hdebt_at e).2.2.1 (by omega) h2]; dsimp only
              have c2 : 2 ≤ e.1 ∧ e.1 < 2 + ds'.length := ⟨by omega, h2⟩
              have c3 : e.1 ≠ 2 + ds'.length := by omega
              have c4 : e.1 ≠ 3 + ds'.length := by omega
              have c5 : ¬ (8 + ds'.length ≤ e.1) := by omega
              simp only [h0, h1, c3, c4, c5, false_and, ↓reduceIte, add_zero, zero_add]
              by_cases hv : v = 2
              · simp [c2, hv]
              · simp [hv, Ne.symm hv]
            · by_cases h3 : e.1 = 2 + ds'.length
              · rw [(hdebt_at e).2.2.2.1 h3]; dsimp only
                have c2 : ¬ (2 ≤ e.1 ∧ e.1 < 2 + ds'.length) := by omega
                have c4 : e.1 ≠ 3 + ds'.length := by omega
                have c5 : ¬ (8 + ds'.length ≤ e.1) := by omega
                simp only [h0, h1, c2, c4, c5, false_and, ↓reduceIte, add_zero, zero_add]
                by_cases hv : v = 3
                · simp [h3, hv]
                · simp [hv, Ne.symm hv]
              · by_cases h4 : e.1 = 3 + ds'.length
                · rw [(hdebt_at e).2.2.2.2.1 h4]; dsimp only
                  have c2 : ¬ (2 ≤ e.1 ∧ e.1 < 2 + ds'.length) := by omega
                  have c5 : ¬ (8 + ds'.length ≤ e.1) := by omega
                  simp only [h0, h1, c2, h3, c5, false_and, ↓reduceIte, add_zero, zero_add]
                  by_cases hv : v = 3
                  · simp [h4, hv]
                  · simp [hv, Ne.symm hv]
                · by_cases h8 : e.1 < 8 + ds'.length
                  · rw [hσ_bridge e.1 (by omega) h8 t]; simp
                  · have c2 : ¬ (2 ≤ e.1 ∧ e.1 < 2 + ds'.length) := by omega
                    have c5 : 8 + ds'.length ≤ e.1 := by omega
                    simp only [h0, h1, c2, h3, h4, c5, false_and, true_and, ↓reduceIte, zero_add]
      simp_rw [hterm, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_) ?_
      · rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · dsimp only
          by_cases hv : v = 0
          · rcases ht123 with rfl | rfl | rfl <;> simp [hv, hσ0]
          · simp [hv]
        · intro e _ hne; have : e.1 ≠ 0 := fun h => hne (Fin.ext h); simp [this]
        · simp
      · rw [Finset.sum_eq_single ⟨1, by omega⟩]
        · dsimp only
          by_cases hv : v = 0
          · rcases ht123 with rfl | rfl | rfl <;> simp [hv, hσ1]
          · simp [hv]
        · intro e _ hne; have : e.1 ≠ 1 := fun h => hne (Fin.ext h); simp [this]
        · simp
      · by_cases hv2 : v = 2
        · subst hv2
          simp only [and_true]
          rcases ht123 with rfl | rfl | rfl
          · simp [h23_sum1]
          · simp [h23_sum2]
          · simp only [show (3 = 1 ∨ 3 = 2) ↔ False by decide]
            apply Finset.sum_eq_zero; intro e _
            split_ifs with hr
            · have h0 : e.1 ≠ 0 := by omega
              have h1 : e.1 ≠ 1 := by omega
              simp only [σ, thm2AoNCompleteSched, h0, h1, hr.2, ↓reduceDIte,
                show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, and_false, or_self,
                ite_false]
            · rfl
        · simp only [hv2, and_false, false_and, ↓reduceIte, Finset.sum_const_zero]
      · rw [Finset.sum_eq_single ⟨2 + ds'.length, by omega⟩]
        · dsimp only
          by_cases hv : v = 3
          · rcases ht123 with rfl | rfl | rfl <;> simp [hv, hσ3]
          · simp [hv]
        · intro e _ hne; have : e.1 ≠ 2 + ds'.length := fun h => hne (Fin.ext h); simp [this]
        · simp
      · rw [Finset.sum_eq_single ⟨3 + ds'.length, by omega⟩]
        · dsimp only
          by_cases hv : v = 3
          · rcases ht123 with rfl | rfl | rfl <;> simp [hv, hσ4]
          · simp [hv]
        · intro e _ hne; have : e.1 ≠ 3 + ds'.length := fun h => hne (Fin.ext h); simp [this]
        · simp
      · rcases ht123 with rfl | rfl | rfl
        · simp only [↓reduceIte]; exact hbr_out_sum v
        · simp only [show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
          apply Finset.sum_eq_zero; intro e _
          split_ifs with hr
          · obtain ⟨j, hj, _⟩ := (hdebt_at e).2.2.2.2.2.2.2.2.2 hr.1
            rw [hσ_branch e j hj 2]; simp
          · rfl
        · simp only [show (3 : ℕ) ≠ 1 by omega, ↓reduceIte]
          apply Finset.sum_eq_zero; intro e _
          split_ifs with hr
          · obtain ⟨j, hj, _⟩ := (hdebt_at e).2.2.2.2.2.2.2.2.2 hr.1
            rw [hσ_branch e j hj 3]; simp
          · rfl
    have hbr_f : (branchIn v : ℚ) - (branchOut v : ℚ) =
        if v = 17 ∨ v = 30 then (-1 : ℚ) else if v = 31 then (2 : ℚ) else 0 := by
      have hfz : (branchIn v : ℤ) - (branchOut v : ℤ) =
          if v = 17 ∨ v = 30 then -1 else if v = 31 then 2 else 0 :=
        branch_flow_decide ⟨v, hv32⟩
      exact_mod_cast hfz
    rw [hin_eq, hout_eq]
    rcases ht123 with rfl | rfl | rfl
    · simp only [↓reduceIte, show (1 : ℕ) ≠ 2 by omega, and_false, and_true, or_false]
      have : (if v = 2 then (K : ℚ) else 0) + (if v = 3 then (K : ℚ) else 0) +
          (if v = 4 then (K : ℚ) else 0) + (branchIn v : ℚ) -
          ((if v = 0 then (K : ℚ) else 0) + (if v = 2 then (K : ℚ) else 0) +
            (if v = 3 then (K : ℚ) else 0) + (branchOut v : ℚ)) =
          (if v = 4 then (K : ℚ) else 0) - (if v = 0 then (K : ℚ) else 0) +
            ((branchIn v : ℚ) - (branchOut v : ℚ)) := by ring
      simp only [add_zero] at *
      rw [this, hbr_f]
      by_cases hv0 : v = 0
      · subst hv0; simp
      · by_cases hv4 : v = 4
        · subst hv4; simp
        · by_cases hv17 : v = 17 ∨ v = 30
          · rcases hv17 with rfl | rfl <;> simp
          · by_cases hv31 : v = 31
            · subst hv31; simp
            · simp [hv0, hv4, hv17, hv31]
    · simp only [show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, and_false, and_true, or_true]
      norm_num
      by_cases hv0 : v = 0
      · subst hv0; simp
      · by_cases hv4 : v = 4
        · subst hv4; simp
        · simp [hv0, hv4]
    · simp
  intro v hv32 t ht3
  dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq]
  have hinit_v : I.initAsset v =
      if v = 0 then 2 * K else if v = 17 ∨ v = 30 then 1 else 0 := by
    change ((⟨32, _, thm2AoNInitAssets K⟩ : IDMInstance).initAsset v) = _
    exact thm2AoNRed_initAsset K v hv32
  rw [hinit_v]
  interval_cases t
  · simp only [Nat.cast_ite, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, CharP.cast_eq_zero,
      add_zero, Order.lt_one_iff, Finset.Icc_eq_empty_of_lt, Finset.sum_sub_distrib,
      Finset.sum_empty, sub_self, ↓reduceIte, ite_self]
    by_cases hv0 : v = 0
    · subst hv0; simp
    · by_cases hv4 : v = 4
      · subst hv4; simp
      · by_cases hv17 : v = 17 ∨ v = 30
        · rcases hv17 with rfl | rfl <;> simp
        · by_cases hv31 : v = 31
          · subst hv31; simp
          · simp [hv0, hv4, hv17]
  · rw [hIcc1, Finset.sum_singleton, hnet_eq v hv32 1 (by simp)]
    simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
    by_cases hv0 : v = 0
    · subst hv0; simp; ring
    · by_cases hv4 : v = 4
      · subst hv4; simp
      · by_cases hv17 : v = 17 ∨ v = 30
        · rcases hv17 with rfl | rfl <;> simp
        · by_cases hv31 : v = 31
          · subst hv31; simp
          · simp [hv0, hv4, hv17, hv31]
  · rw [hIcc2, Finset.sum_pair (by omega), hnet_eq v hv32 1 (by simp),
      hnet_eq v hv32 2 (by simp)]
    simp only [↓reduceIte, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
    by_cases hv0 : v = 0
    · subst hv0; simp; ring
    · by_cases hv4 : v = 4
      · subst hv4; simp; ring
      · by_cases hv17 : v = 17 ∨ v = 30
        · rcases hv17 with rfl | rfl <;> simp
        · by_cases hv31 : v = 31
          · subst hv31; simp
          · simp [hv0, hv4, hv17, hv31]
  · rw [hIcc3, show ∑ τ ∈ ({1, 2, 3} : Finset ℕ), (I.incoming σ v τ - I.outgoing σ v τ) =
        (I.incoming σ v 1 - I.outgoing σ v 1) +
          ((I.incoming σ v 2 - I.outgoing σ v 2) + (I.incoming σ v 3 - I.outgoing σ v 3)) by
        rw [Finset.sum_insert (by decide), Finset.sum_pair (by omega)]]
    rw [hnet_eq v hv32 1 (by simp), hnet_eq v hv32 2 (by simp), hnet_eq v hv32 3 (by simp)]
    simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 0 by omega,
      show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega]
    by_cases hv0 : v = 0
    · subst hv0; simp; ring
    · by_cases hv4 : v = 4
      · subst hv4; simp; ring
      · by_cases hv17 : v = 17 ∨ v = 30
        · rcases hv17 with rfl | rfl <;> simp
        · by_cases hv31 : v = 31
          · subst hv31; simp
          · simp [hv0, hv4, hv17, hv31]

private lemma thm2AoNRed_complete (ds : List ℕ) :
    normalizePartition ds ∈ Partition → thm2AoNRed ds ∈ BankruptcyMinimization .AoN := by
  obtain ⟨hne, hev, _⟩ := normalizePartition_valid ds
  set ds' := normalizePartition ds
  set K := ds'.sum / 2
  set M := 2 * K + 1
  have h2K : 2 * K = ds'.sum := by omega
  set I := (thm2AoNRed ds).1
  have hwf := thm2AoNRed_isWellFormed ds
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hlife : I.lifetime = 3 := thm2AoNRed_lifetime ds
  have hlen_I : I.debts.length = 48 + ds'.length := thm2AoNRed_debts_length ds
  have hdebt_at := thm2AoNRed_debt_at ds (ds' := ds') (K := K) (M := M) (I := I)
  rw [mem_Partition_iff_sublist]
  rintro ⟨s, hs, h2s⟩
  have hex_pick : ∀ {L s : List ℕ}, List.Sublist s L →
      ∃ p : Fin L.length → Bool, (∑ i : Fin L.length, if p i then L[i] else 0) = s.sum := by
    intro L s hs
    induction hs with
    | slnil => exact ⟨fun i => i.elim0, by simp⟩
    | cons a _ ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨Fin.cons false p, ?_⟩
      simpa [Fin.sum_univ_succ] using hp
    | cons_cons a _ ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨Fin.cons true p, ?_⟩
      simpa [Fin.sum_univ_succ] using hp
  obtain ⟨pick, hpick⟩ := hex_pick hs
  have hpick_sum : (∑ i : Fin ds'.length, if pick i then ds'[i] else 0) = K := by omega
  have hpick_compl : (∑ i : Fin ds'.length, if !pick i then ds'[i] else 0) = K := by
    have htot : (∑ i : Fin ds'.length, ds'[i]) = ds'.sum := by
      rw [Fin.sum_univ_def]
      conv_rhs => rw [← List.map_getElem_finRange (l := ds')]
      rfl
    have hsplit : (∑ i : Fin ds'.length, if pick i then ds'[i] else 0) +
        (∑ i : Fin ds'.length, if !pick i then ds'[i] else 0) = ∑ i : Fin ds'.length, ds'[i] := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _; cases pick i <;> simp
    omega
  set σ := thm2AoNCompleteSched ds' K pick
  have hσ0 : ∀ t, σ 0 t = if t = 1 then (K : ℚ) else 0 := thm2AoNCompleteSched_zero ds' K pick
  have hσ1 : ∀ t, σ 1 t = if t = 2 then (K : ℚ) else 0 := thm2AoNCompleteSched_one ds' K pick
  have hσ3 : ∀ t, σ (2 + ds'.length) t = if t = 1 then (K : ℚ) else 0 :=
    thm2AoNCompleteSched_three ds' K pick
  have hσ4 : ∀ t, σ (3 + ds'.length) t = if t = 2 then (K : ℚ) else 0 :=
    thm2AoNCompleteSched_four ds' K pick
  have hσ_bridge : ∀ e, 4 + ds'.length ≤ e → e < 8 + ds'.length → ∀ t, σ e t = 0 :=
    thm2AoNCompleteSched_bridge ds' K pick
  have hσ_branch : ∀ (e : Fin I.debts.length) (j : Fin 40), e.1 = 8 + ds'.length + j.1 →
      ∀ t, σ e.1 t = if t = 1 then (branchPay j : ℚ) else 0 :=
    fun e j he => thm2AoNCompleteSched_branch ds' K pick j he
  have hmv : I.MeetsVariant .AoN σ := by
    intro e t _ _
    by_cases h0 : e.1 = 0
    · rw [(hdebt_at e).1 h0, h0, hσ0]; split_ifs <;> simp
    · by_cases h1 : e.1 = 1
      · rw [(hdebt_at e).2.1 h1, h1, hσ1]; split_ifs <;> simp
      · by_cases h2 : e.1 < 2 + ds'.length
        · rw [(hdebt_at e).2.2.1 (by omega) h2]
          simp only [σ, thm2AoNCompleteSched, h0, h1, h2, ↓reduceDIte]; split_ifs <;> simp
        · by_cases h3 : e.1 = 2 + ds'.length
          · rw [(hdebt_at e).2.2.2.1 h3, h3, hσ3]; split_ifs <;> simp
          · by_cases h4 : e.1 = 3 + ds'.length
            · rw [(hdebt_at e).2.2.2.2.1 h4, h4, hσ4]; split_ifs <;> simp
            · by_cases h8 : e.1 < 8 + ds'.length
              · left; exact hσ_bridge e.1 (by omega) h8 t
              · obtain ⟨j, hj_eq, hj_d⟩ := (hdebt_at e).2.2.2.2.2.2.2.2.2 (by omega)
                rw [hσ_branch e j hj_eq t, hj_d, branch_amount_eq_one j]
                by_cases ht1 : t = 1
                · simp only [ht1, ↓reduceIte, branchPay]; split_ifs <;> simp
                · left; simp [ht1]
  have hcash_formula := thm2AoN_complete_cash ds pick hpick_sum hpick_compl
  have hbank_sub : ∀ v < 32, I.IsBankrupt σ v → v ∈ thm2AoNForcedDebtors := by
    intro v _ ⟨t, e, hdeb, hdl, htT, hlt⟩
    rw [hlife] at htT
    by_cases h0 : e.1 = 0
    · rw [(hdebt_at e).1 h0] at hdl hlt; dsimp only at hdl hlt
      have ht123 : t = 1 ∨ t = 2 ∨ t = 3 := by omega
      dsimp only [IDMInstance.paidBy_eq] at hlt
      rcases ht123 with rfl | rfl | rfl
      · rw [hIcc1, Finset.sum_singleton, h0, hσ0] at hlt; simp at hlt
      · rw [hIcc2, Finset.sum_pair (by omega), h0, hσ0, hσ0] at hlt; simp at hlt
      · rw [hIcc3, Finset.sum_insert (by decide), Finset.sum_pair (by omega), h0,
          hσ0, hσ0, hσ0] at hlt; simp at hlt
    · by_cases h1 : e.1 = 1
      · rw [(hdebt_at e).2.1 h1] at hdl hlt; dsimp only at hdl hlt
        have ht23 : t = 2 ∨ t = 3 := by omega
        dsimp only [IDMInstance.paidBy_eq] at hlt
        rcases ht23 with rfl | rfl
        · rw [hIcc2, Finset.sum_pair (by omega), h1, hσ1, hσ1] at hlt; simp at hlt
        · rw [hIcc3, Finset.sum_insert (by decide), Finset.sum_pair (by omega), h1,
            hσ1, hσ1, hσ1] at hlt; simp at hlt
      · by_cases h2 : e.1 < 2 + ds'.length
        · rw [(hdebt_at e).2.2.1 (by omega) h2] at hdl hlt; dsimp only at hdl hlt
          have ht23 : t = 2 ∨ t = 3 := by omega
          dsimp only [IDMInstance.paidBy_eq] at hlt
          have he2 : σ e.1 1 + σ e.1 2 = (ds'[e.1 - 2]'(by omega) : ℚ) := by
            simp only [σ, thm2AoNCompleteSched, h0, h1, h2, ↓reduceDIte]
            cases pick ⟨e.1 - 2, by omega⟩ <;> simp
          rcases ht23 with rfl | rfl
          · rw [hIcc2, Finset.sum_pair (by omega), he2] at hlt; simp at hlt
          · rw [hIcc3, Finset.sum_insert (by decide), Finset.sum_pair (by omega)] at hlt
            have hnn : 0 ≤ σ e.1 3 := by
              simp only [σ, thm2AoNCompleteSched, h0, h1, h2, ↓reduceDIte]; split_ifs <;> simp
            linarith
        · by_cases h3 : e.1 = 2 + ds'.length
          · rw [(hdebt_at e).2.2.2.1 h3] at hdl hlt; dsimp only at hdl hlt
            have ht123 : t = 1 ∨ t = 2 ∨ t = 3 := by omega
            dsimp only [IDMInstance.paidBy_eq] at hlt
            rcases ht123 with rfl | rfl | rfl
            · rw [hIcc1, Finset.sum_singleton, h3, hσ3] at hlt; simp at hlt
            · rw [hIcc2, Finset.sum_pair (by omega), h3, hσ3, hσ3] at hlt; simp at hlt
            · rw [hIcc3, Finset.sum_insert (by decide), Finset.sum_pair (by omega), h3,
                hσ3, hσ3, hσ3] at hlt; simp at hlt
          · by_cases h4 : e.1 = 3 + ds'.length
            · rw [(hdebt_at e).2.2.2.2.1 h4] at hdl hlt; dsimp only at hdl hlt
              have ht23 : t = 2 ∨ t = 3 := by omega
              dsimp only [IDMInstance.paidBy_eq] at hlt
              rcases ht23 with rfl | rfl
              · rw [hIcc2, Finset.sum_pair (by omega), h4, hσ4, hσ4] at hlt; simp at hlt
              · rw [hIcc3, Finset.sum_insert (by decide), Finset.sum_pair (by omega), h4,
                  hσ4, hσ4, hσ4] at hlt; simp at hlt
            · by_cases h8 : e.1 < 8 + ds'.length
              · have hcases : e.1 = 4 + ds'.length ∨ e.1 = 5 + ds'.length ∨
                    e.1 = 6 + ds'.length ∨ e.1 = 7 + ds'.length := by omega
                rcases hcases with h | h | h | h
                · rw [(hdebt_at e).2.2.2.2.2.1 h] at hdeb; rw [← hdeb]; dsimp only; decide
                · rw [(hdebt_at e).2.2.2.2.2.2.1 h] at hdeb; rw [← hdeb]; dsimp only; decide
                · rw [(hdebt_at e).2.2.2.2.2.2.2.1 h] at hdeb; rw [← hdeb]; dsimp only; decide
                · rw [(hdebt_at e).2.2.2.2.2.2.2.2.1 h] at hdeb; rw [← hdeb]; dsimp only; decide
              · obtain ⟨j, hj_eq, hj_d⟩ := (hdebt_at e).2.2.2.2.2.2.2.2.2 (by omega)
                by_cases hpj : branchPay j = 1
                · exfalso
                  rw [hj_d, branch_deadline_eq_one j] at hdl
                  rw [hj_d, branch_amount_eq_one j] at hlt
                  push_cast at hlt
                  dsimp only [IDMInstance.paidBy_eq] at hlt
                  have hp1 : σ e.1 1 = 1 := by rw [hσ_branch e j hj_eq 1]; simp [hpj]
                  have hge1 : 1 ≤ ∑ τ ∈ Finset.Icc 1 t, σ e.1 τ := by
                    calc (1 : ℚ) = σ e.1 1 := hp1.symm
                      _ ≤ ∑ τ ∈ Finset.Icc 1 t, σ e.1 τ :=
                        Finset.single_le_sum (f := fun τ => σ e.1 τ)
                          (fun τ hτ => by
                            rw [hσ_branch e j hj_eq τ]; split_ifs <;> simp)
                          (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
                  linarith
                · have hp0 : branchPay j = 0 := by
                    dsimp [branchPay] at hpj ⊢; split_ifs at hpj ⊢ <;> omega
                  have hmem := (branch_unpaid_debtor_decide j hp0).1
                  rw [hj_d] at hdeb; rwa [← hdeb]
  have hvalid : I.IsValidSchedule .AoN σ := by
    refine ⟨hmv, ?_, ?_, ?_, ?_⟩
    · intro v hv t ht
      rw [hlife] at ht
      rw [← IDMInstance.cash_eq, hcash_formula v hv t ht]
      split_ifs <;> positivity
    · intro e
      dsimp only [IDMInstance.totalPaid_eq, IDMInstance.paidBy_eq]
      rw [hlife]
      have hsum3 : ∀ f : ℕ → ℚ, ∑ τ ∈ Finset.Icc 1 3, f τ = f 1 + f 2 + f 3 := fun f => by
        rw [hIcc3, Finset.sum_insert (by decide), Finset.sum_pair (by omega)]; ring
      rw [hsum3]
      by_cases h0 : e.1 = 0
      · rw [(hdebt_at e).1 h0, h0, hσ0, hσ0, hσ0]; simp
      · by_cases h1 : e.1 = 1
        · rw [(hdebt_at e).2.1 h1, h1, hσ1, hσ1, hσ1]; simp
        · by_cases h2 : e.1 < 2 + ds'.length
          · rw [(hdebt_at e).2.2.1 (by omega) h2]
            simp only [σ, thm2AoNCompleteSched, h0, h1, h2, ↓reduceDIte]
            cases pick ⟨e.1 - 2, by omega⟩ <;> simp
          · by_cases h3 : e.1 = 2 + ds'.length
            · rw [(hdebt_at e).2.2.2.1 h3, h3, hσ3, hσ3, hσ3]; simp
            · by_cases h4 : e.1 = 3 + ds'.length
              · rw [(hdebt_at e).2.2.2.2.1 h4, h4, hσ4, hσ4, hσ4]; simp
              · by_cases h8 : e.1 < 8 + ds'.length
                · rw [hσ_bridge e.1 (by omega) h8 1, hσ_bridge e.1 (by omega) h8 2,
                    hσ_bridge e.1 (by omega) h8 3]
                  simp
                · obtain ⟨j, hj_eq, hj_d⟩ := (hdebt_at e).2.2.2.2.2.2.2.2.2 (by omega)
                  rw [hσ_branch e j hj_eq 1, hσ_branch e j hj_eq 2, hσ_branch e j hj_eq 3, hj_d]
                  rw [branch_amount_eq_one j]
                  dsimp [branchPay]; split_ifs <;> norm_num
    · intro e t ht1 hlt
      by_cases h0 : e.1 = 0
      · rw [(hdebt_at e).1 h0] at hlt; simp at hlt; omega
      · by_cases h1 : e.1 = 1
        · rw [(hdebt_at e).2.1 h1] at hlt; simp at hlt
          have : t = 1 := by omega
          subst this; rw [h1, hσ1]; simp
        · by_cases h2 : e.1 < 2 + ds'.length
          · rw [(hdebt_at e).2.2.1 (by omega) h2] at hlt; simp at hlt; omega
          · by_cases h3 : e.1 = 2 + ds'.length
            · rw [(hdebt_at e).2.2.2.1 h3] at hlt; simp at hlt; omega
            · by_cases h4 : e.1 = 3 + ds'.length
              · rw [(hdebt_at e).2.2.2.2.1 h4] at hlt; simp at hlt
                have : t = 1 := by omega
                subst this; rw [h4, hσ4]; simp
              · by_cases h8 : e.1 < 8 + ds'.length
                · exact hσ_bridge e.1 (by omega) h8 t
                · obtain ⟨j, _, hj_d⟩ := (hdebt_at e).2.2.2.2.2.2.2.2.2 (by omega)
                  rw [hj_d, branch_start_eq_one j] at hlt
                  omega
    · intro v hv t ⟨ht1, htT, e, hdeb, hov, hcas⟩
      rw [hlife] at htT
      rw [← IDMInstance.cash_eq, hcash_formula v hv t htT] at hcas
      by_cases h8 : e.1 < 8 + ds'.length
      · by_cases h4 : e.1 < 4 + ds'.length
        · exfalso
          have h0_4 : e.1 = 0 ∨ e.1 = 1 ∨ (2 ≤ e.1 ∧ e.1 < 2 + ds'.length) ∨
              e.1 = 2 + ds'.length ∨ e.1 = 3 + ds'.length := by omega
          rcases hov with ⟨hdl, _, hlt⟩
          rcases h0_4 with h0 | h1 | ⟨_, h2⟩ | h3 | h4'
          · rw [(hdebt_at e).1 h0] at hdl hlt; dsimp only at hdl hlt
            have : t = 1 ∨ t = 2 ∨ t = 3 := by omega
            dsimp only [IDMInstance.paidBy_eq] at hlt
            rcases this with rfl | rfl | rfl
            · rw [hIcc1, Finset.sum_singleton, h0, hσ0] at hlt; simp at hlt
            · rw [hIcc2, Finset.sum_pair (by omega), h0, hσ0, hσ0] at hlt; simp at hlt
            · rw [hIcc3, Finset.sum_insert (by decide), Finset.sum_pair (by omega), h0,
                hσ0, hσ0, hσ0] at hlt; simp at hlt
          · rw [(hdebt_at e).2.1 h1] at hdl hlt; dsimp only at hdl hlt
            have : t = 2 ∨ t = 3 := by omega
            dsimp only [IDMInstance.paidBy_eq] at hlt
            rcases this with rfl | rfl
            · rw [hIcc2, Finset.sum_pair (by omega), h1, hσ1, hσ1] at hlt; simp at hlt
            · rw [hIcc3, Finset.sum_insert (by decide), Finset.sum_pair (by omega), h1,
                hσ1, hσ1, hσ1] at hlt; simp at hlt
          · rw [(hdebt_at e).2.2.1 (by omega) h2] at hdl hlt; dsimp only at hdl hlt
            have h0' : e.1 ≠ 0 := by omega
            have h1' : e.1 ≠ 1 := by omega
            have he2 : σ e.1 1 + σ e.1 2 = (ds'[e.1 - 2]'(by omega) : ℚ) := by
              simp only [σ, thm2AoNCompleteSched, h0', h1', h2, ↓reduceDIte]
              cases pick ⟨e.1 - 2, by omega⟩ <;> simp
            have : t = 2 ∨ t = 3 := by omega
            rcases this with rfl | rfl
            · rw [IDMInstance.paidBy_eq, hIcc2, Finset.sum_pair (by omega), he2] at hlt; simp at hlt
            · rw [IDMInstance.paidBy_eq, hIcc3, Finset.sum_insert (by decide),
                Finset.sum_pair (by omega)] at hlt
              have hnn : 0 ≤ σ e.1 3 := by
                simp only [σ, thm2AoNCompleteSched, h0', h1', h2, ↓reduceDIte]; split_ifs <;> simp
              linarith
          · rw [(hdebt_at e).2.2.2.1 h3] at hdl hlt; dsimp only at hdl hlt
            have : t = 1 ∨ t = 2 ∨ t = 3 := by omega
            dsimp only [IDMInstance.paidBy_eq] at hlt
            rcases this with rfl | rfl | rfl
            · rw [hIcc1, Finset.sum_singleton, h3, hσ3] at hlt; simp at hlt
            · rw [hIcc2, Finset.sum_pair (by omega), h3, hσ3, hσ3] at hlt; simp at hlt
            · rw [hIcc3, Finset.sum_insert (by decide), Finset.sum_pair (by omega), h3,
                hσ3, hσ3, hσ3] at hlt; simp at hlt
          · rw [(hdebt_at e).2.2.2.2.1 h4'] at hdl hlt; dsimp only at hdl hlt
            have : t = 2 ∨ t = 3 := by omega
            dsimp only [IDMInstance.paidBy_eq] at hlt
            rcases this with rfl | rfl
            · rw [hIcc2, Finset.sum_pair (by omega), h4', hσ4, hσ4] at hlt; simp at hlt
            · rw [hIcc3, Finset.sum_insert (by decide), Finset.sum_pair (by omega), h4',
                hσ4, hσ4, hσ4] at hlt; simp at hlt
        · have hcases : e.1 = 4 + ds'.length ∨ e.1 = 5 + ds'.length ∨
              e.1 = 6 + ds'.length ∨ e.1 = 7 + ds'.length := by omega
          rcases hcases with h | h | h | h
          · rw [(hdebt_at e).2.2.2.2.2.1 h] at hdeb hcas; dsimp only at hdeb hcas
            subst hdeb; simp at hcas
          · rw [(hdebt_at e).2.2.2.2.2.2.1 h] at hdeb hcas; dsimp only at hdeb hcas
            subst hdeb
            simp only [show (4 : ℕ) ≠ 0 by omega, ↓reduceIte] at hcas
            have hM : (M : ℚ) ≤ 2 * (K : ℚ) := by split_ifs at hcas <;> linarith
            have hM2 : ((2 * K + 1 : ℕ) : ℚ) ≤ (2 * K : ℚ) := hM
            push_cast at hM2; linarith
          · rw [(hdebt_at e).2.2.2.2.2.2.2.1 h] at hdeb hcas; dsimp only at hdeb hcas
            subst hdeb
            simp only [show (4 : ℕ) ≠ 0 by omega, ↓reduceIte] at hcas
            have hM : (M : ℚ) ≤ 2 * (K : ℚ) := by split_ifs at hcas <;> linarith
            have hM2 : ((2 * K + 1 : ℕ) : ℚ) ≤ (2 * K : ℚ) := hM
            push_cast at hM2; linarith
          · rw [(hdebt_at e).2.2.2.2.2.2.2.2.1 h] at hdeb hcas; dsimp only at hdeb hcas
            subst hdeb
            simp only [show (4 : ℕ) ≠ 0 by omega, ↓reduceIte] at hcas
            have hM : (M : ℚ) ≤ 2 * (K : ℚ) := by split_ifs at hcas <;> linarith
            have hM2 : ((2 * K + 1 : ℕ) : ℚ) ≤ (2 * K : ℚ) := hM
            push_cast at hM2; linarith
      · obtain ⟨j, hj_eq, hj_d⟩ := (hdebt_at e).2.2.2.2.2.2.2.2.2 (by omega)
        by_cases hpj : branchPay j = 1
        · rcases hov with ⟨hdl, _, hlt⟩
          rw [hj_d, branch_deadline_eq_one j] at hdl
          rw [hj_d, branch_amount_eq_one j] at hlt
          push_cast at hlt
          dsimp only [IDMInstance.paidBy_eq] at hlt
          have hp1 : σ e.1 1 = 1 := by rw [hσ_branch e j hj_eq 1]; simp [hpj]
          have hge1 : 1 ≤ ∑ τ ∈ Finset.Icc 1 t, σ e.1 τ := by
            calc (1 : ℚ) = σ e.1 1 := hp1.symm
              _ ≤ ∑ τ ∈ Finset.Icc 1 t, σ e.1 τ :=
                Finset.single_le_sum (f := fun τ => σ e.1 τ)
                  (fun τ hτ => by rw [hσ_branch e j hj_eq τ]; split_ifs <;> simp)
                  (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
          linarith
        · have hp0 : branchPay j = 0 := by
            dsimp [branchPay] at hpj ⊢; split_ifs at hpj ⊢ <;> omega
          have hnot_top := (branch_unpaid_debtor_decide j hp0).2
          rw [hj_d, branch_amount_eq_one j] at hcas
          rw [← hj_d, hdeb] at hnot_top
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot_top
          rcases hnot_top with ⟨h0', h4', h17', h30', h31'⟩
          dsimp only at hcas
          simp [h0', h4', h17', h30', h31'] at hcas
          linarith
  refine ⟨hwf, σ, hvalid, ?_⟩
  classical
  rw [IDMInstance.bankruptcyCount_eq_card]
  have hsub : (Finset.range I.numNodes).filter (I.IsBankrupt σ) ⊆
      thm2AoNForcedDebtors.toFinset := by
    intro v hv
    obtain ⟨hvr, hvb⟩ := Finset.mem_filter.mp hv
    exact List.mem_toFinset.mpr (hbank_sub v (Finset.mem_range.mp hvr) hvb)
  have hcard16 : thm2AoNForcedDebtors.toFinset.card = 16 := by decide
  exact (Finset.card_le_card hsub).trans (le_of_eq hcard16)

theorem thm2AoNRed_mem_iff (ds : List ℕ) :
    thm2AoNRed ds ∈ BankruptcyMinimization .AoN ↔ ds ∈ Partition := by
  rw [← normalizePartition_mem_iff ds]
  exact ⟨thm2AoNRed_sound ds, thm2AoNRed_complete ds⟩

/-! ### Polynomial-Time Computability and AoN NP-Completeness -/

private lemma poly_cons_debt {α : Type} {enc : α ↪ List Bool}
    {f : α → Debt} {g : α → List Debt}
    (hf : ComputableInPolyTime f enc encDebt)
    (hg : ComputableInPolyTime g enc (encList encDebt)) :
    ComputableInPolyTime (fun x => f x :: g x) enc (encList encDebt) :=
  (hf.prod hg).trans (show ComputableInPolyTime (fun r : Debt × List Debt => r.1 :: r.2)
    (encPair encDebt (encList encDebt)) (encList encDebt) by fun_prop)

theorem computableInPolyTime_thm2AoNRed :
    ComputableInPolyTime thm2AoNRed (encList encNat) encIDMBound := by
  have hnorm : ComputableInPolyTime normalizePartition (encList encNat) (encList encNat) := by
    have hfilt : ComputableInPolyTime (fun ds : List ℕ => ds.filter fun x => decide (x ≠ 0))
        (encList encNat) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
      exact (show ComputableInPolyTime (fun n : ℕ => decide (n ≠ 0)) encNat encBool by
        fun_prop).comp (snd (encList encNat) encNat)
    have hsum : ComputableInPolyTime (fun ds : List ℕ => ds.sum) (encList encNat) encNat :=
      ComputableInPolyTime.binary_sum
    have hemp : ComputableInPolyTime
        (fun ds : List ℕ => (ds.filter fun x => decide (x ≠ 0)).isEmpty)
        (encList encNat) encBool :=
      (show ComputableInPolyTime (fun l : List ℕ => l.isEmpty) (encList encNat) encBool by
        fun_prop).comp hfilt
    have hidNat : ComputableInPolyTime (fun n : ℕ => n) encNat encNat := by fun_prop
    have hmod2 : ComputableInPolyTime (fun n : ℕ => decide (n % 2 = 0)) encNat encBool := by
      have h1 : ComputableInPolyTime (fun n : ℕ => decide ((n &&& 1) = 0)) encNat encBool :=
        (show ComputableInPolyTime (fun m : ℕ => decide (m = 0)) encNat encBool by fun_prop).comp
          (ComputableInPolyTime.binary_and.comp (hidNat.prod (const 1)))
      convert h1 using 1
      ext n
      rw [Nat.and_one_is_mod]
    have hev : ComputableInPolyTime
        (fun ds : List ℕ => decide ((ds.filter fun x => decide (x ≠ 0)).sum % 2 = 0))
        (encList encNat) encBool :=
      hmod2.comp (hsum.comp hfilt)
    have hite := ComputableInPolyTime.ite hemp (const [1, 1])
      (ComputableInPolyTime.ite hev hfilt (const [1, 3]))
    convert hite using 1
    ext ds
    rw [normalizePartition_eq]
    simp only [decide_eq_true_eq]
  have hcore : ComputableInPolyTime
      (fun ds' : List ℕ =>
        let K := ds'.sum / 2
        let M := 2 * K + 1
        let pathDebts : List Debt :=
          [⟨0, 2, K, 1, 1⟩, ⟨0, 2, K, 2, 2⟩] ++
          (ds'.map fun a => (⟨2, 3, a, 1, 2⟩ : Debt)) ++
          [⟨3, 4, K, 1, 1⟩, ⟨3, 4, K, 2, 2⟩]
        (⟨32, pathDebts ++ thm2AoNBridgeDebts M ++ thm2AoNAllBranchDebts,
          thm2AoNInitAssets K⟩, 16))
      (encList encNat) encIDMBound := by
    have hidNat : ComputableInPolyTime (fun n : ℕ => n) encNat encNat := by fun_prop
    have hdiv2 : ComputableInPolyTime (fun n : ℕ => n / 2) encNat encNat := by
      have hsr := ComputableInPolyTime.binary_shiftRight.comp (hidNat.prod (const 1))
      convert hsr using 1
      ext n
      simp [Nat.shiftRight_eq_div_pow]
    have hK : ComputableInPolyTime (fun ds' : List ℕ => ds'.sum / 2) (encList encNat) encNat :=
      hdiv2.comp ComputableInPolyTime.binary_sum
    have hM : ComputableInPolyTime (fun ds' : List ℕ => 2 * (ds'.sum / 2) + 1)
        (encList encNat) encNat :=
      (show ComputableInPolyTime (fun n : ℕ => 2 * n + 1) encNat encNat by fun_prop).comp hK
    have hd1 : ComputableInPolyTime
        (fun ds' : List ℕ => ([⟨0, 2, ds'.sum / 2, 1, 1⟩, ⟨0, 2, ds'.sum / 2, 2, 2⟩] : List Debt))
        (encList encNat) (encList encDebt) :=
      ((encDebt_mk_polyTime (const 0) (const 2) hK (const 1) (const 1)).prod
        (encDebt_mk_polyTime (const 0) (const 2) hK (const 2) (const 2))).trans
        (show ComputableInPolyTime (fun r : Debt × Debt => [r.1, r.2])
          (encPair encDebt encDebt) (encList encDebt) by fun_prop)
    have hd2 : ComputableInPolyTime
        (fun ds' : List ℕ => ds'.map fun a => (⟨2, 3, a, 1, 2⟩ : Debt))
        (encList encNat) (encList encDebt) := by
      refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
      exact encDebt_mk_polyTime (const 2) (const 3) (snd _ _) (const 1) (const 2)
    have hd3 : ComputableInPolyTime
        (fun ds' : List ℕ => ([⟨3, 4, ds'.sum / 2, 1, 1⟩, ⟨3, 4, ds'.sum / 2, 2, 2⟩] : List Debt))
        (encList encNat) (encList encDebt) :=
      ((encDebt_mk_polyTime (const 3) (const 4) hK (const 1) (const 1)).prod
        (encDebt_mk_polyTime (const 3) (const 4) hK (const 2) (const 2))).trans
        (show ComputableInPolyTime (fun r : Debt × Debt => [r.1, r.2])
          (encPair encDebt encDebt) (encList encDebt) by fun_prop)
    have hbg : ComputableInPolyTime
        (fun ds' : List ℕ => thm2AoNBridgeDebts (2 * (ds'.sum / 2) + 1))
        (encList encNat) (encList encDebt) :=
      poly_cons_debt (encDebt_mk_polyTime (const 2) (const 1) hM (const 3) (const 3)) <|
        poly_cons_debt (encDebt_mk_polyTime (const 4) (const 2) hM (const 3) (const 3)) <|
          poly_cons_debt (encDebt_mk_polyTime (const 4) (const 5) hM (const 3) (const 3)) <|
            poly_cons_debt (encDebt_mk_polyTime (const 4) (const 18) hM (const 3) (const 3))
              (const [])
    have hdebts := ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hd1 hd2) hd3)
        hbg)
      (const thm2AoNAllBranchDebts)
    have hassets : ComputableInPolyTime
        (fun ds' : List ℕ => thm2AoNInitAssets (ds'.sum / 2))
        (encList encNat) (encList encNat) :=
      (((show ComputableInPolyTime (fun n : ℕ => 2 * n) encNat encNat by fun_prop).comp hK).prod
        (const (List.replicate 16 0 ++ [1] ++ List.replicate 12 0 ++ [1, 0]))).trans
        (show ComputableInPolyTime (fun r : ℕ × List ℕ => r.1 :: r.2)
          (encPair encNat (encList encNat)) (encList encNat) by fun_prop)
    exact (encIDM_mk_polyTime (const 32) hdebts hassets).prod (const 16)
  exact hcore.comp hnorm

theorem thm2_bankruptcyMinimization_aon_npComplete :
    NPComplete encIDMBound (BankruptcyMinimization .AoN ∩ {p | Thm2Restriction p}) := by
  refine ⟨thm2_mem_NP .AoN, Partition_npHard.trans ⟨thm2AoNRed, computableInPolyTime_thm2AoNRed,
    ?_⟩⟩
  intro ds
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, thm2AoNRed_restriction ds, and_true]
  exact (thm2AoNRed_mem_iff ds).symm

end Papers.arxiv_2403_02198
