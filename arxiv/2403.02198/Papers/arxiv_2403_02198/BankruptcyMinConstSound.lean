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

public import Papers.arxiv_2403_02198.BankruptcyMinConstPot

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Theorem 2 (PP & FP) Soundness Theorem

Proves `thm2PPFPRed_sound`: for both `variant = .PP` and `variant = .FP`, if
`thm2PPFPRed ds ∈ BankruptcyMinimization variant`, then `ds ∈ EqualCardPartition`.
-/

public section

namespace Papers.arxiv_2403_02198

/-! ### Helper Lemmas for Top Flow & Entry Conservation -/

private lemma thm2_top_flow_le {ds' : List ℕ} (h2 : 2 ≤ ds'.length) (hev : ds'.length % 2 = 0)
    (hpos : ∀ d ∈ ds', 0 < d) {variant : PaymentVariant} (hvar : variant = .PP ∨ variant = .FP)
    {σ : Schedule} (hval : (thm2PPFPRedCore ds').1.IsValidSchedule variant σ)
    (hnb3 : ¬ (thm2PPFPRedCore ds').1.IsBankrupt σ 3)
    (hnb6 : ¬ (thm2PPFPRedCore ds').1.IsBankrupt σ 6)
    (hnb19 : ¬ (thm2PPFPRedCore ds').1.IsBankrupt σ 19)
    (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ 10 * ds'.length + 7) :
    pairFlow (thm2PPFPRedCore ds').1 σ 7 8 t + pairFlow (thm2PPFPRedCore ds').1 σ 20 21 t ≤
      pairFlow (thm2PPFPRedCore ds').1 σ 0 2 t := by
  set I := (thm2PPFPRedCore ds').1
  set T := 10 * ds'.length + 7
  have hlifeI : I.lifetime = T := thm2PPFPRedCore_lifetime h2
  have hlife : (thm2PPFPRedCore ds').1.lifetime = 10 * ds'.length + 7 :=
    thm2PPFPRedCore_lifetime h2
  have hred := thm2PPFPRedCore_red_nodes h2 hev hpos hvar hval
  have harcs := thm2PPFPRedCore_arcs ds'
  have hm2_rel := relay_exact_timing hval (v := 3) (by change 3 < 32; decide)
    (by rw [thm2PPFPRedCore_initAsset ds' 3 (by decide)]; simp) hnb3
    (fun t _ => thm2PPFPRedCore_relay_match ds' (by decide) t)
  have hm5A_rel := relay_exact_timing hval (v := 6) (by change 6 < 32; decide)
    (by rw [thm2PPFPRedCore_initAsset ds' 6 (by decide)]; simp) hnb6
    (fun t _ => thm2PPFPRedCore_relay_match ds' (by decide) t)
  have hm5B_rel := relay_exact_timing hval (v := 19) (by change 19 < 32; decide)
    (by rw [thm2PPFPRedCore_initAsset ds' 19 (by decide)]; simp) hnb19
    (fun t _ => thm2PPFPRedCore_relay_match ds' (by decide) t)
  have h1 := (hred 2 (by decide)).2.2 t ht1 (by omega)
  have h2' := hm2_rel.2.1 t ht1 (by omega)
  have h3 := (hred 4 (by decide)).2.2 t ht1 (by omega)
  have h4A := (hred 5 (by decide)).2.2 t ht1 (by omega)
  have h5A := hm5A_rel.2.1 t ht1 (by omega)
  have h6A := (hred 7 (by decide)).2.2 t ht1 (by omega)
  have h4B := (hred 18 (by decide)).2.2 t ht1 (by omega)
  have h5B := hm5B_rel.2.1 t ht1 (by omega)
  have h6B := (hred 20 (by decide)).2.2 t ht1 (by omega)
  have h1i : I.incoming σ 2 t = pairFlow I σ 0 2 t + pairFlow I σ 4 2 t := by
    rw [incoming_eq_sum_pairFlow I σ 2 t [0, 4] (by decide) (fun d hd hcr => by
      have harc := harcs d hd; rw [hcr] at harc
      exact (show ∀ p ∈ thm2Digraph, p.2 = 2 → p.1 ∈ [0, 4] by decide) _ harc rfl)]; simp
  have h1o : I.outgoing σ 2 t = pairFlow I σ 2 1 t + pairFlow I σ 2 3 t := by
    rw [outgoing_eq_sum_pairFlow I σ 2 t [1, 3] (by decide) (fun d hd hdb => by
      have harc := harcs d hd; rw [hdb] at harc
      exact (show ∀ p ∈ thm2Digraph, p.1 = 2 → p.2 ∈ [1, 3] by decide) _ harc rfl)]; simp
  have h2i : I.incoming σ 3 t = pairFlow I σ 2 3 t := by
    rw [incoming_eq_sum_pairFlow I σ 3 t [2] (by decide) (fun d hd hcr => by
      have harc := harcs d hd; rw [hcr] at harc
      exact (show ∀ p ∈ thm2Digraph, p.2 = 3 → p.1 ∈ [2] by decide) _ harc rfl)]; simp
  have h2o : I.outgoing σ 3 t = pairFlow I σ 3 4 t := by
    rw [outgoing_eq_sum_pairFlow I σ 3 t [4] (by decide) (fun d hd hdb => by
      have harc := harcs d hd; rw [hdb] at harc
      exact (show ∀ p ∈ thm2Digraph, p.1 = 3 → p.2 ∈ [4] by decide) _ harc rfl)]; simp
  have h3i : I.incoming σ 4 t = pairFlow I σ 3 4 t := by
    rw [incoming_eq_sum_pairFlow I σ 4 t [3] (by decide) (fun d hd hcr => by
      have harc := harcs d hd; rw [hcr] at harc
      exact (show ∀ p ∈ thm2Digraph, p.2 = 4 → p.1 ∈ [3] by decide) _ harc rfl)]; simp
  have h3o : I.outgoing σ 4 t =
      pairFlow I σ 4 2 t + pairFlow I σ 4 5 t + pairFlow I σ 4 18 t := by
    rw [outgoing_eq_sum_pairFlow I σ 4 t [2, 5, 18] (by decide) (fun d hd hdb => by
      have harc := harcs d hd; rw [hdb] at harc
      exact (show ∀ p ∈ thm2Digraph, p.1 = 4 → p.2 ∈ [2, 5, 18] by decide) _ harc rfl)]
    simp [add_assoc]
  have h4Ai : I.incoming σ 5 t = pairFlow I σ 4 5 t + pairFlow I σ 7 5 t := by
    rw [incoming_eq_sum_pairFlow I σ 5 t [4, 7] (by decide) (fun d hd hcr => by
      have harc := harcs d hd; rw [hcr] at harc
      exact (show ∀ p ∈ thm2Digraph, p.2 = 5 → p.1 ∈ [4, 7] by decide) _ harc rfl)]; simp
  have h4Ao : I.outgoing σ 5 t = pairFlow I σ 5 1 t + pairFlow I σ 5 6 t := by
    rw [outgoing_eq_sum_pairFlow I σ 5 t [1, 6] (by decide) (fun d hd hdb => by
      have harc := harcs d hd; rw [hdb] at harc
      exact (show ∀ p ∈ thm2Digraph, p.1 = 5 → p.2 ∈ [1, 6] by decide) _ harc rfl)]; simp
  have h5Ai : I.incoming σ 6 t = pairFlow I σ 5 6 t := by
    rw [incoming_eq_sum_pairFlow I σ 6 t [5] (by decide) (fun d hd hcr => by
      have harc := harcs d hd; rw [hcr] at harc
      exact (show ∀ p ∈ thm2Digraph, p.2 = 6 → p.1 ∈ [5] by decide) _ harc rfl)]; simp
  have h5Ao : I.outgoing σ 6 t = pairFlow I σ 6 7 t := by
    rw [outgoing_eq_sum_pairFlow I σ 6 t [7] (by decide) (fun d hd hdb => by
      have harc := harcs d hd; rw [hdb] at harc
      exact (show ∀ p ∈ thm2Digraph, p.1 = 6 → p.2 ∈ [7] by decide) _ harc rfl)]; simp
  have h6Ai : I.incoming σ 7 t = pairFlow I σ 6 7 t := by
    rw [incoming_eq_sum_pairFlow I σ 7 t [6] (by decide) (fun d hd hcr => by
      have harc := harcs d hd; rw [hcr] at harc
      exact (show ∀ p ∈ thm2Digraph, p.2 = 7 → p.1 ∈ [6] by decide) _ harc rfl)]; simp
  have h6Ao : I.outgoing σ 7 t = pairFlow I σ 7 5 t + pairFlow I σ 7 8 t := by
    rw [outgoing_eq_sum_pairFlow I σ 7 t [5, 8] (by decide) (fun d hd hdb => by
      have harc := harcs d hd; rw [hdb] at harc
      exact (show ∀ p ∈ thm2Digraph, p.1 = 7 → p.2 ∈ [5, 8] by decide) _ harc rfl)]; simp
  have h4Bi : I.incoming σ 18 t = pairFlow I σ 4 18 t + pairFlow I σ 20 18 t := by
    rw [incoming_eq_sum_pairFlow I σ 18 t [4, 20] (by decide) (fun d hd hcr => by
      have harc := harcs d hd; rw [hcr] at harc
      exact (show ∀ p ∈ thm2Digraph, p.2 = 18 → p.1 ∈ [4, 20] by decide) _ harc rfl)]; simp
  have h4Bo : I.outgoing σ 18 t = pairFlow I σ 18 1 t + pairFlow I σ 18 19 t := by
    rw [outgoing_eq_sum_pairFlow I σ 18 t [1, 19] (by decide) (fun d hd hdb => by
      have harc := harcs d hd; rw [hdb] at harc
      exact (show ∀ p ∈ thm2Digraph, p.1 = 18 → p.2 ∈ [1, 19] by decide) _ harc rfl)]; simp
  have h5Bi : I.incoming σ 19 t = pairFlow I σ 18 19 t := by
    rw [incoming_eq_sum_pairFlow I σ 19 t [18] (by decide) (fun d hd hcr => by
      have harc := harcs d hd; rw [hcr] at harc
      exact (show ∀ p ∈ thm2Digraph, p.2 = 19 → p.1 ∈ [18] by decide) _ harc rfl)]; simp
  have h5Bo : I.outgoing σ 19 t = pairFlow I σ 19 20 t := by
    rw [outgoing_eq_sum_pairFlow I σ 19 t [20] (by decide) (fun d hd hdb => by
      have harc := harcs d hd; rw [hdb] at harc
      exact (show ∀ p ∈ thm2Digraph, p.1 = 19 → p.2 ∈ [20] by decide) _ harc rfl)]; simp
  have h6Bi : I.incoming σ 20 t = pairFlow I σ 19 20 t := by
    rw [incoming_eq_sum_pairFlow I σ 20 t [19] (by decide) (fun d hd hcr => by
      have harc := harcs d hd; rw [hcr] at harc
      exact (show ∀ p ∈ thm2Digraph, p.2 = 20 → p.1 ∈ [19] by decide) _ harc rfl)]; simp
  have h6Bo : I.outgoing σ 20 t = pairFlow I σ 20 18 t + pairFlow I σ 20 21 t := by
    rw [outgoing_eq_sum_pairFlow I σ 20 t [18, 21] (by decide) (fun d hd hdb => by
      have harc := harcs d hd; rw [hdb] at harc
      exact (show ∀ p ∈ thm2Digraph, p.1 = 20 → p.2 ∈ [18, 21] by decide) _ harc rfl)]; simp
  have hp1 := pairFlow_nonneg hval 2 1 t ht1 (by omega)
  have hp4A := pairFlow_nonneg hval 5 1 t ht1 (by omega)
  have hp4B := pairFlow_nonneg hval 18 1 t ht1 (by omega)
  linarith

private lemma thm2_branch_ne0 (ds' : List ℕ) (b δ K' M' T' : ℕ) (hb : 1 ≤ b) :
    ∀ d ∈ thm2BranchDebts ds' b δ K' M' T', d.debtor ≠ 0 := by
  intro d hd
  simp only [thm2BranchDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range] at hd
  rcases hd with ((hr | ⟨_, _, hm⟩) | (rfl | rfl))
  · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> omega
  · rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> omega
  · dsimp only; omega
  · dsimp only; omega

private lemma thm2_entry_amount_sum (ds' : List ℕ) (i : Fin ds'.length) :
    (∑ e : Fin (thm2PPFPRedCore ds').1.debts.length,
      if (thm2PPFPRedCore ds').1.debts[e].debtor = 0 ∧
         (thm2PPFPRedCore ds').1.debts[e].creditor = 2 ∧
         (thm2PPFPRedCore ds').1.debts[e].start = 10 * (i.1 + 1) then
        ((thm2PPFPRedCore ds').1.debts[e].amount : ℚ) else 0) =
    2 * (ds'.getD i.1 0 : ℚ) := by
  set tA := 10 * (i.1 + 1)
  let g : Debt → ℚ := fun d =>
    if d.debtor = 0 ∧ d.creditor = 2 ∧ d.start = tA then (d.amount : ℚ) else 0
  change (∑ e : Fin (thm2PPFPRedCore ds').1.debts.length,
    g (thm2PPFPRedCore ds').1.debts[e]) = 2 * (ds'.getD i.1 0 : ℚ)
  rw [fin_debts_sum_eq_list_sum]
  have hz_list : ∀ (L : List Debt), (∀ d ∈ L, d.debtor ≠ 0) → (L.map g).sum = 0 := by
    intro L hL; apply List.sum_eq_zero; intro x hx
    rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
    simp [g, hL d hd]
  have hdebts : (thm2PPFPRedCore ds').1.debts =
      [⟨2, 1, 6 * ds'.sum + 2 * ds'.length + 1, 1, 1⟩,
       ⟨4, 2, 6 * ds'.sum + 2 * ds'.length + 1, 1, 1⟩,
       ⟨4, 5, 6 * ds'.sum + 2 * ds'.length + 1, 1, 1⟩,
       ⟨4, 18, 6 * ds'.sum + 2 * ds'.length + 1, 1, 1⟩] ++
      ((List.range ds'.length).flatMap fun j =>
        [⟨0, 2, 2 * ds'.getD j 0, 10 * (j + 1), 10 * (j + 1) + 5⟩,
         ⟨2, 3, 2 * ds'.getD j 0, 10 * (j + 1), 10 * (j + 1)⟩,
         ⟨2, 3, 2 * ds'.getD j 0, 10 * (j + 1) + 5, 10 * (j + 1) + 5⟩,
         ⟨3, 4, 2 * ds'.getD j 0, 10 * (j + 1), 10 * (j + 1)⟩,
         ⟨3, 4, 2 * ds'.getD j 0, 10 * (j + 1) + 5, 10 * (j + 1) + 5⟩]) ++
      thm2BranchDebts ds' 5 0 ds'.sum (6 * ds'.sum + 2 * ds'.length + 1) (10 * ds'.length + 7) ++
      thm2BranchDebts ds' 18 5 ds'.sum (6 * ds'.sum + 2 * ds'.length + 1) (10 * ds'.length + 7) :=
    rfl
  rw [hdebts, List.map_append, List.sum_append, List.map_append, List.sum_append,
    List.map_append, List.sum_append]
  rw [hz_list _ (thm2_branch_ne0 ds' 5 0 _ _ _ (by omega)),
    hz_list _ (thm2_branch_ne0 ds' 18 5 _ _ _ (by omega)), add_zero, add_zero]
  rw [hz_list _ (fun d hd => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> dsimp only <;> omega), zero_add, list_sum_flatMap_Q]
  have hsum_r : ∀ (k : ℕ) (f : ℕ → ℚ),
      ((List.range k).map f).sum = ∑ j ∈ Finset.range k, f j := by
    intro k f; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih, Finset.sum_range_succ]
  rw [hsum_r, Finset.sum_eq_single i.1]
  · simp [g, tA]
  · intro j _ hne; simp [g, tA, show 10 * (j + 1) ≠ 10 * (i.1 + 1) by omega]
  · intro hnm; exact absurd (Finset.mem_range.mpr i.2) hnm

private lemma thm2_debt_02_start_deadline (ds' : List ℕ) (d : Debt)
    (hd : d ∈ (thm2PPFPRedCore ds').1.debts) (hd1 : d.debtor = 0) (hd2 : d.creditor = 2) :
    ∃ j < ds'.length, d.start = 10 * (j + 1) ∧ d.deadline = 10 * (j + 1) + 5 := by
  simp only [thm2PPFPRedCore_eq, List.mem_append] at hd
  rcases hd with (((hred | hitems) | hbrA) | hbrB)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hred
    rcases hred with rfl | rfl | rfl | rfl <;> dsimp only at hd1 hd2 <;> omega
  · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hitems
    rcases hitems with ⟨j, hj, hjd⟩
    rcases hjd with rfl | rfl | rfl | rfl | rfl
    · exact ⟨j, hj, rfl, rfl⟩
    · dsimp only at hd1 hd2; omega
    · dsimp only at hd1 hd2; omega
    · dsimp only at hd1 hd2; omega
    · dsimp only at hd1 hd2; omega
  · exact absurd hd1 (thm2_branch_ne0 ds' 5 0 _ _ _ (by omega) d hbrA)
  · exact absurd hd1 (thm2_branch_ne0 ds' 18 5 _ _ _ (by omega) d hbrB)

private lemma thm2_entry_pair_sum_aux {I : IDMInstance} {n : ℕ} {target : ℚ}
    {variant : PaymentVariant} {σ : Schedule}
    (hval : I.IsValidSchedule variant σ) (hnb0 : ¬ I.IsBankrupt σ 0)
    (i : Fin n) (hlife : I.lifetime = 10 * n + 7)
    (h02 : ∀ d ∈ I.debts, d.debtor = 0 → d.creditor = 2 →
      ∃ j < n, d.start = 10 * (j + 1) ∧ d.deadline = 10 * (j + 1) + 5)
    (hsum_eq : (∑ e : Fin I.debts.length,
      if I.debts[e].debtor = 0 ∧ I.debts[e].creditor = 2 ∧
         I.debts[e].start = 10 * (i.1 + 1) then (I.debts[e].amount : ℚ) else 0) = target) :
    pairFlow I σ 0 2 (10 * (i.1 + 1)) +
      pairFlow I σ 0 2 (10 * (i.1 + 1) + 5) ≤ target := by
  set T := 10 * n + 7
  set tA := 10 * (i.1 + 1)
  set tB := 10 * (i.1 + 1) + 5
  have h02_only : ∀ t ∈ ({tA, tB} : Finset ℕ),
      ∀ e : Fin I.debts.length, I.debts[e].debtor = 0 → I.debts[e].creditor = 2 →
        I.debts[e].start ≠ tA → σ e.1 t = 0 := by
    intro t ht e hd1 hd2 hne
    have ht_cases : t = tA ∨ t = tB := by simpa using ht
    have ht_1 : 1 ≤ t := by omega
    have ht_T : t ≤ T := by rcases ht_cases with rfl | rfl <;> omega
    obtain ⟨j, hj, hstj, hdlj⟩ := h02 I.debts[e] (List.getElem_mem e.2) hd1 hd2
    by_cases hlt : t < 10 * (j + 1)
    · exact hval.2.2.2.1 e t ht_1 (by omega)
    · have hgt : 10 * (j + 1) + 5 < t := by rcases ht_cases with rfl | rfl <;> omega
      set dl := 10 * (j + 1) + 5
      have hdl_T : dl ≤ T := by omega
      have hpaid_ge : (I.debts[e].amount : ℚ) ≤ IDMInstance.paidBy σ e.1 dl := by
        by_contra hltA; push Not at hltA
        exact hnb0 ⟨dl, e, hd1, by omega, by omega, hltA⟩
      have htot_le := hval.2.2.1 e
      have hsub : insert t (Finset.Icc 1 dl) ⊆ Finset.Icc 1 I.lifetime := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_Icc] at hx ⊢
        rcases hx with rfl | ⟨h1, h2⟩ <;> omega
      have hnm : t ∉ Finset.Icc 1 dl := by simp; omega
      have hsum_le : σ e.1 t + IDMInstance.paidBy σ e.1 dl ≤ I.totalPaid σ e := by
        dsimp only [IDMInstance.totalPaid_eq, IDMInstance.paidBy_eq]
        rw [← Finset.sum_insert hnm]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun τ hτ _ =>
          hval.1.nonneg e (Finset.mem_Icc.mp hτ).1 (Finset.mem_Icc.mp hτ).2
      have hnn := hval.1.nonneg e ht_1 (by omega)
      linarith
  dsimp only [pairFlow_eq]
  rw [← Finset.sum_add_distrib, ← hsum_eq]
  apply Finset.sum_le_sum; intro e _
  by_cases hdb : I.debts[e].debtor = 0 ∧ I.debts[e].creditor = 2
  · by_cases hst : I.debts[e].start = tA
    · simp only [hdb.1, hdb.2, hst, and_self, ↓reduceIte]
      have hle : σ e.1 tA + σ e.1 tB ≤ I.totalPaid σ e := by
        dsimp only [IDMInstance.totalPaid_eq, IDMInstance.paidBy_eq]
        rw [← Finset.sum_pair (show tA ≠ tB by omega)]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hx ⊢
            rcases hx with rfl | rfl <;> omega)
          (fun τ hτ _ =>
            hval.1.nonneg e (Finset.mem_Icc.mp hτ).1 (Finset.mem_Icc.mp hτ).2)
      exact hle.trans (hval.2.2.1 e)
    · simp only [hdb.1, hdb.2, hst, and_false, and_self, ↓reduceIte]
      rw [h02_only tA (by simp) e hdb.1 hdb.2 hst,
        h02_only tB (by simp) e hdb.1 hdb.2 hst, add_zero]
  · simp only [Fin.getElem_fin] at hdb ⊢
    by_cases h1 : I.debts[e.1].debtor = 0 <;> by_cases h2 : I.debts[e.1].creditor = 2 <;>
      simp [h1, h2] at hdb ⊢

private lemma thm2_entry_pair_sum {ds' : List ℕ} (h2 : 2 ≤ ds'.length)
    {variant : PaymentVariant} {σ : Schedule}
    (hval : (thm2PPFPRedCore ds').1.IsValidSchedule variant σ)
    (hnb0 : ¬ (thm2PPFPRedCore ds').1.IsBankrupt σ 0) (i : Fin ds'.length) :
    pairFlow (thm2PPFPRedCore ds').1 σ 0 2 (10 * (i.1 + 1)) +
      pairFlow (thm2PPFPRedCore ds').1 σ 0 2 (10 * (i.1 + 1) + 5) ≤ 2 * (ds'.getD i.1 0 : ℚ) :=
  thm2_entry_pair_sum_aux hval hnb0 i (thm2PPFPRedCore_lifetime h2)
    (thm2_debt_02_start_deadline ds') (thm2_entry_amount_sum ds' i)

/-! ### Complete Soundness Theorem for PP and FP -/

/-- **Soundness of Theorem 2 (`thm:bankminconstant`, Claim 3 / FP)**:
For both `variant = .PP` and `variant = .FP`, if `thm2PPFPRed ds ∈ BankruptcyMinimization variant`,
then `ds ∈ EqualCardPartition`. -/
theorem thm2PPFPRed_sound {variant : PaymentVariant}
    (hvar : variant = .PP ∨ variant = .FP) (ds : List ℕ) :
    thm2PPFPRed ds ∈ BankruptcyMinimization variant → ds ∈ EqualCardPartition := by
  rw [← normalizeECP_mem_iff ds]
  obtain ⟨h2, hev, _, hpos⟩ := normalizeECP_valid ds
  set ds' := normalizeECP ds
  set n := ds'.length
  set h := n / 2
  set K := ds'.sum
  set T := 10 * n + 7
  set I := (thm2PPFPRedCore ds').1
  rintro ⟨_, σ, hval, hcnt⟩
  change I.IsValidSchedule variant σ at hval
  have hlife : I.lifetime = T := thm2PPFPRedCore_lifetime h2
  have hred := thm2PPFPRedCore_red_nodes h2 hev hpos hvar hval
  have hdichA := thm2_branch_bankrupt_dichotomy h2 hev hpos hvar hval (Or.inl ⟨rfl, rfl⟩)
  have hdichB := thm2_branch_bankrupt_dichotomy h2 hev hpos hvar hval (Or.inr ⟨rfl, rfl⟩)
  -- Step 1: Bankruptcy count `≤ 16` forces all non-red nodes outside `{8, 13, 21, 26}` to be
  -- non-bankrupt, and at most one of `{8, 13}` and at most one of `{21, 26}` to be bankrupt!
  classical
  rw [IDMInstance.bankruptcyCount_eq_card] at hcnt
  have hcnt16 : ((Finset.range 32).filter (I.IsBankrupt σ)).card ≤ 16 := hcnt
  set B := (Finset.range 32).filter (I.IsBankrupt σ)
  set Rset := thm2RedNodes.toFinset
  have hR_sub : Rset ⊆ B := by
    intro u hu
    have hu' := List.mem_toFinset.mp hu
    have hu32 : u < 32 := by
      simp only [thm2RedNodes_eq, List.mem_cons, List.not_mem_nil, or_false] at hu'
      rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> decide
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu32, (hred u hu').1⟩
  have hR_card : Rset.card = 14 := by decide
  set GA : Finset ℕ := {8, 10, 11, 13}
  set GB : Finset ℕ := {21, 23, 24, 26}
  have hGA_ge : 1 ≤ (B ∩ GA).card := by
    by_cases h9 : I.IsBankrupt σ 10
    · exact Finset.card_pos.mpr ⟨10, Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), h9⟩, by decide⟩⟩
    · by_cases h7 : I.IsBankrupt σ 8
      · exact Finset.card_pos.mpr ⟨8, Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), h7⟩, by decide⟩⟩
      · exact Finset.card_pos.mpr ⟨13, Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), hdichA.2 h9 h7⟩, by decide⟩⟩
  have hGB_ge : 1 ≤ (B ∩ GB).card := by
    by_cases h9 : I.IsBankrupt σ 23
    · exact Finset.card_pos.mpr ⟨23, Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), h9⟩, by decide⟩⟩
    · by_cases h7 : I.IsBankrupt σ 21
      · exact Finset.card_pos.mpr ⟨21, Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), h7⟩, by decide⟩⟩
      · exact Finset.card_pos.mpr ⟨26, Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), hdichB.2 h9 h7⟩, by decide⟩⟩
  have hdisj1 : Disjoint Rset (B ∩ GA) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 =>
      Finset.disjoint_left.mp (by decide : Disjoint Rset GA) hx1 (Finset.mem_inter.mp hx2).2
  have hdisj2 : Disjoint (Rset ∪ (B ∩ GA)) (B ∩ GB) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 => by
      have hxB := (Finset.mem_inter.mp hx2).2
      rcases Finset.mem_union.mp hx1 with hxR | hxA
      · exact Finset.disjoint_left.mp (by decide : Disjoint Rset GB) hxR hxB
      · exact Finset.disjoint_left.mp (by decide : Disjoint GA GB)
          (Finset.mem_inter.mp hxA).2 hxB
  have hsubU : Rset ∪ (B ∩ GA) ∪ (B ∩ GB) ⊆ B :=
    Finset.union_subset (Finset.union_subset hR_sub Finset.inter_subset_left)
      Finset.inter_subset_left
  have hcardU : (Rset ∪ (B ∩ GA) ∪ (B ∩ GB)).card = 14 + (B ∩ GA).card + (B ∩ GB).card := by
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1, hR_card]
  have hU_le : (Rset ∪ (B ∩ GA) ∪ (B ∩ GB)).card ≤ B.card := Finset.card_le_card hsubU
  have hGA_eq1 : (B ∩ GA).card = 1 := by omega
  have hGB_eq1 : (B ∩ GB).card = 1 := by omega
  have hB_eq : Rset ∪ (B ∩ GA) ∪ (B ∩ GB) = B :=
    Finset.eq_of_subset_of_card_le hsubU (by omega)
  have hnb_outside : ∀ v < 32, v ∉ Rset → v ∉ GA → v ∉ GB → ¬ I.IsBankrupt σ v := by
    intro v hv h1 h2 h3 hb
    have hmem : v ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, hb⟩
    rw [← hB_eq] at hmem
    rcases Finset.mem_union.mp hmem with h12 | hB'
    · rcases Finset.mem_union.mp h12 with hR' | hA'
      · exact h1 hR'
      · exact h2 (Finset.mem_inter.mp hA').2
    · exact h3 (Finset.mem_inter.mp hB').2
  have hnb9A : ¬ I.IsBankrupt σ 10 := by
    intro h9
    have h10 := hdichA.1 h9
    have hsub2 : ({10, 11} : Finset ℕ) ⊆ B ∩ GA := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), h9⟩,
        by decide⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), h10⟩,
        by decide⟩
    have hc2 := Finset.card_le_card hsub2
    have hcard2 : ({10, 11} : Finset ℕ).card = 2 := by decide
    omega
  have hnb9B : ¬ I.IsBankrupt σ 23 := by
    intro h9
    have h10 := hdichB.1 h9
    have hsub2 : ({23, 24} : Finset ℕ) ⊆ B ∩ GB := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), h9⟩,
        by decide⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), h10⟩,
        by decide⟩
    have hc2 := Finset.card_le_card hsub2
    have hcard2 : ({23, 24} : Finset ℕ).card = 2 := by decide
    omega
  have hdisjA : ¬ I.IsBankrupt σ 8 ∨ ¬ I.IsBankrupt σ 13 := by
    by_contra hboth; push Not at hboth
    have hsub2 : ({8, 13} : Finset ℕ) ⊆ B ∩ GA := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide),
        hboth.1⟩, by decide⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide),
        hboth.2⟩, by decide⟩
    have hc2 := Finset.card_le_card hsub2
    have hcard2 : ({8, 13} : Finset ℕ).card = 2 := by decide
    omega
  have hdisjB : ¬ I.IsBankrupt σ 21 ∨ ¬ I.IsBankrupt σ 26 := by
    by_contra hboth; push Not at hboth
    have hsub2 : ({21, 26} : Finset ℕ) ⊆ B ∩ GB := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide),
        hboth.1⟩, by decide⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide),
        hboth.2⟩, by decide⟩
    have hc2 := Finset.card_le_card hsub2
    have hcard2 : ({21, 26} : Finset ℕ).card = 2 := by decide
    omega
  have hnb10A : ¬ I.IsBankrupt σ 11 := by
    intro h10
    have hex : ∃ v ∈ ({8, 13} : Finset ℕ), I.IsBankrupt σ v := by
      by_cases h7 : I.IsBankrupt σ 8
      · exact ⟨8, by decide, h7⟩
      · exact ⟨13, by decide, hdichA.2 hnb9A h7⟩
    obtain ⟨v, hv, hbv⟩ := hex
    have hne : v ≠ 11 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hv; omega
    have hsub2 : ({v, 11} : Finset ℕ) ⊆ B ∩ GA := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv; omega), hbv⟩,
          by simp only [Finset.mem_insert, Finset.mem_singleton] at hv
             rcases hv with rfl | rfl <;> decide⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), h10⟩,
        by decide⟩
    have hc2 := Finset.card_le_card hsub2
    rw [Finset.card_pair hne] at hc2; omega
  have hnb10B : ¬ I.IsBankrupt σ 24 := by
    intro h10
    have hex : ∃ v ∈ ({21, 26} : Finset ℕ), I.IsBankrupt σ v := by
      by_cases h7 : I.IsBankrupt σ 21
      · exact ⟨21, by decide, h7⟩
      · exact ⟨26, by decide, hdichB.2 hnb9B h7⟩
    obtain ⟨v, hv, hbv⟩ := hex
    have hne : v ≠ 24 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hv; omega
    have hsub2 : ({v, 24} : Finset ℕ) ⊆ B ∩ GB := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv; omega), hbv⟩,
          by simp only [Finset.mem_insert, Finset.mem_singleton] at hv
             rcases hv with rfl | rfl <;> decide⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), h10⟩,
        by decide⟩
    have hc2 := Finset.card_le_card hsub2
    rw [Finset.card_pair hne] at hc2; omega
  -- Non-bankruptcy of `s = 0, m2 = 3, m5A = 6, m14A = 15, m16A = 17, m5B = 19, m14B = 28, m16B =
  -- 30`:
  have hnb0 : ¬ I.IsBankrupt σ 0 := hnb_outside 0 (by decide) (by decide) (by decide) (by decide)
  have hnb3 : ¬ I.IsBankrupt σ 3 := hnb_outside 3 (by decide) (by decide) (by decide) (by decide)
  have hnb6 : ¬ I.IsBankrupt σ 6 := hnb_outside 6 (by decide) (by decide) (by decide) (by decide)
  have hnb15 : ¬ I.IsBankrupt σ 15 := hnb_outside 15 (by decide) (by decide) (by decide) (by decide)
  have hnb17 : ¬ I.IsBankrupt σ 17 := hnb_outside 17 (by decide) (by decide) (by decide) (by decide)
  have hnb19 : ¬ I.IsBankrupt σ 19 := hnb_outside 19 (by decide) (by decide) (by decide) (by decide)
  have hnb28 : ¬ I.IsBankrupt σ 28 := hnb_outside 28 (by decide) (by decide) (by decide) (by decide)
  have hnb30 : ¬ I.IsBankrupt σ 30 := hnb_outside 30 (by decide) (by decide) (by decide) (by decide)
  -- Step 2: Top + entry conservation gives `fA i + fB i ≤ 2 * ds'.getD i.1 0` for every `i : Fin
  -- n`!
  let fA : Fin ds'.length → ℚ := fun i => pairFlow I σ 7 8 (10 * (i.1 + 1))
  let fB : Fin ds'.length → ℚ := fun i => pairFlow I σ 20 21 (10 * (i.1 + 1) + 5)
  have hf_sum_le : ∀ i : Fin ds'.length, fA i + fB i ≤ 2 * (ds'.getD i.1 0 : ℚ) := by
    intro i
    have h02_sum := thm2_entry_pair_sum h2 hval hnb0 i
    have hA_le := thm2_top_flow_le h2 hev hpos hvar hval hnb3 hnb6 hnb19
      (10 * (i.1 + 1)) (by omega) (by omega)
    have hB_le := thm2_top_flow_le h2 hev hpos hvar hval hnb3 hnb6 hnb19
      (10 * (i.1 + 1) + 5) (by omega) (by omega)
    have hnn1 := pairFlow_nonneg hval 20 21 (10 * (i.1 + 1)) (by omega) (by omega)
    have hnn2 := pairFlow_nonneg hval 7 8 (10 * (i.1 + 1) + 5) (by omega) (by omega)
    dsimp only [fA, fB]; linarith
  -- Step 3: Combine Branch A and Branch B potential bounds!
  have hpotA := thm2_branch_potential_bounds h2 hev hpos hvar hval (Or.inl ⟨rfl, rfl⟩)
    hnb6 hnb9A hnb10A hnb15 hnb17 hdisjA
  have hpotB := thm2_branch_potential_bounds h2 hev hpos hvar hval (Or.inr ⟨rfl, rfl⟩)
    hnb19 hnb9B hnb10B hnb28 hnb30 hdisjB
  have hpotA' : (K : ℚ) ≤ (∑ i : Fin n, fA i) ∧
      (¬ I.IsBankrupt σ 8 → (K : ℚ) + (h : ℚ) ≤ ∑ i : Fin n, fA i) ∧
      (¬ I.IsBankrupt σ 13 → (K : ℚ) + (∑ i : Fin n, min (1 : ℚ) (fA i)) ≤
        (h : ℚ) + ∑ i : Fin n, fA i) := by
    simpa only [add_zero] using hpotA
  have hpotB' : (K : ℚ) ≤ (∑ i : Fin n, fB i) ∧
      (¬ I.IsBankrupt σ 21 → (K : ℚ) + (h : ℚ) ≤ ∑ i : Fin n, fB i) ∧
      (¬ I.IsBankrupt σ 26 → (K : ℚ) + (∑ i : Fin n, min (1 : ℚ) (fB i)) ≤
        (h : ℚ) + ∑ i : Fin n, fB i) := hpotB
  have hsum_2ds : (∑ i : Fin n, 2 * (ds'.getD i.1 0 : ℚ)) = (2 * K : ℚ) := by
    have hsum_nat : (∑ i : Fin n, ds'.getD i.1 0) = K := by
      have heq : (∑ i : Fin n, ds'.getD i.1 0) = ∑ i : Fin n, ds'[i.1]'i.2 :=
        Finset.sum_congr rfl fun i _ => List.getD_eq_getElem ds' 0 i.2
      rw [heq, Fin.sum_univ_def]
      change ((List.finRange ds'.length).map fun i => ds'[i.1]'i.2).sum = ds'.sum
      rw [List.map_getElem_finRange]
    have : (∑ i : Fin n, 2 * (ds'.getD i.1 0 : ℚ)) =
        2 * ((∑ i : Fin n, ds'.getD i.1 0 : ℕ) : ℚ) := by
      rw [Nat.cast_sum, Finset.mul_sum]
    rw [this, hsum_nat]
  have hsum_fAB_le : (∑ i : Fin n, fA i) + (∑ i : Fin n, fB i) ≤ (2 * K : ℚ) := by
    rw [← Finset.sum_add_distrib, ← hsum_2ds]
    exact Finset.sum_le_sum fun i _ => hf_sum_le i
  have hsum_fA_eq : (∑ i : Fin n, fA i) = (K : ℚ) := by linarith [hpotA'.1, hpotB'.1]
  have hsum_fB_eq : (∑ i : Fin n, fB i) = (K : ℚ) := by linarith [hpotA'.1, hpotB'.1]
  -- Neither `m7A` nor `m7B` can be non-bankrupt (else `∑ fA + ∑ fB ≥ 2K + h > 2K`)!
  have hnb12A : ¬ I.IsBankrupt σ 13 := by
    rcases hdisjA with hnb7A | hnb12A
    · exfalso
      have hA := hpotA'.2.1 hnb7A
      have hhpos : (1 : ℚ) ≤ (h : ℚ) := by exact_mod_cast (show 1 ≤ h by omega)
      linarith
    · exact hnb12A
  have hnb12B : ¬ I.IsBankrupt σ 26 := by
    rcases hdisjB with hnb7B | hnb12B
    · exfalso
      have hB := hpotB'.2.1 hnb7B
      have hhpos : (1 : ℚ) ≤ (h : ℚ) := by exact_mod_cast (show 1 ≤ h by omega)
      linarith
    · exact hnb12B
  -- Equality on every `i : Fin n`: `fA i + fB i = 2 * ds'.getD i.1 0 ≥ 2`!
  have hf_eq : ∀ i : Fin n, fA i + fB i = 2 * (ds'.getD i.1 0 : ℚ) := by
    intro i
    by_contra hne
    have hlt : fA i + fB i < 2 * (ds'.getD i.1 0 : ℚ) := lt_of_le_of_ne (hf_sum_le i) hne
    have hstrict : (∑ j : Fin n, (fA j + fB j)) < ∑ j : Fin n, 2 * (ds'.getD j.1 0 : ℚ) :=
      Finset.sum_lt_sum (fun j _ => hf_sum_le j) ⟨i, Finset.mem_univ i, hlt⟩
    rw [Finset.sum_add_distrib, hsum_2ds] at hstrict
    linarith
  -- Key Lemma B on both branches gives `∑ min 1 (fA i) ≤ h` and `∑ min 1 (fB i) ≤ h`!
  have hminA : (∑ i : Fin n, min (1 : ℚ) (fA i)) ≤ (h : ℚ) := by
    linarith [hpotA'.2.2 hnb12A]
  have hminB : (∑ i : Fin n, min (1 : ℚ) (fB i)) ≤ (h : ℚ) := by
    linarith [hpotB'.2.2 hnb12B]
  have h2h : (2 : ℚ) * (h : ℚ) = (n : ℚ) := by exact_mod_cast (show 2 * h = n by omega)
  have hpos_getD : ∀ i : Fin n, (2 : ℚ) ≤ 2 * (ds'.getD i.1 0 : ℚ) := fun i => by
    have h1 : 1 ≤ ds'.getD i.1 0 := by
      rw [List.getD_eq_getElem ds' 0 i.2]; exact hpos _ (List.getElem_mem i.2)
    have h1q : (1 : ℚ) ≤ (ds'.getD i.1 0 : ℚ) := by exact_mod_cast h1
    linarith
  have hmin_each : ∀ i : Fin n, 1 ≤ min (1 : ℚ) (fA i) + min (1 : ℚ) (fB i) := by
    intro i
    have hge2 : (2 : ℚ) ≤ fA i + fB i := by rw [hf_eq i]; exact hpos_getD i
    exact (min_one_add_min_one_ge
      (pairFlow_nonneg hval 7 8 (10 * (i.1 + 1)) (by omega) (by omega))
      (pairFlow_nonneg hval 20 21 (10 * (i.1 + 1) + 5) (by omega) (by omega)) hge2).1
  have hmin_eq1 : ∀ i : Fin n, min (1 : ℚ) (fA i) + min (1 : ℚ) (fB i) = 1 := by
    intro i
    by_contra hne
    have hgt : 1 < min (1 : ℚ) (fA i) + min (1 : ℚ) (fB i) :=
      lt_of_le_of_ne (hmin_each i) (Ne.symm hne)
    have hstrict : (∑ _j : Fin n, (1 : ℚ)) < ∑ j : Fin n, (min (1 : ℚ) (fA j) +
      min (1 : ℚ) (fB j)) :=
      Finset.sum_lt_sum (fun j _ => hmin_each j) ⟨i, Finset.mem_univ i, hgt⟩
    rw [Finset.sum_add_distrib] at hstrict
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hstrict
    linarith
  have hzero_or : ∀ i : Fin n, fA i = 0 ∨ fB i = 0 := by
    intro i
    have hge2 : (2 : ℚ) ≤ fA i + fB i := by rw [hf_eq i]; exact hpos_getD i
    exact (min_one_add_min_one_ge
      (pairFlow_nonneg hval 7 8 (10 * (i.1 + 1)) (by omega) (by omega))
      (pairFlow_nonneg hval 20 21 (10 * (i.1 + 1) + 5) (by omega) (by omega)) hge2).2 (hmin_eq1 i)
  -- Step 4: Construct the Boolean mask `m : List Bool` witnessing `ds' ∈ EqualCardPartition`!
  let m : List Bool := (List.finRange n).map fun i => decide (fA i ≠ 0)
  have hm_len : m.length = n := by simp [m]
  have hminA_eq_h : (∑ i : Fin n, min (1 : ℚ) (fA i)) = (h : ℚ) := by
    have hsum1 : (∑ i : Fin n, (min (1 : ℚ) (fA i) + min (1 : ℚ) (fB i))) = (n : ℚ) := by
      rw [Finset.sum_congr rfl fun i _ => hmin_eq1 i]; simp
    rw [Finset.sum_add_distrib] at hsum1; linarith
  have hminA_ind : ∀ i : Fin n, min (1 : ℚ) (fA i) = if decide (fA i ≠ 0) then 1 else 0 := by
    intro i
    rcases hzero_or i with h0 | h0
    · simp [h0]
    · have heq := hf_eq i; rw [h0, add_zero] at heq
      have hge2 : (2 : ℚ) ≤ fA i := by rw [heq]; exact hpos_getD i
      have hne : fA i ≠ 0 := by linarith
      simp [hne, min_eq_left (show (1 : ℚ) ≤ fA i by linarith)]
  have hfA_ind : ∀ i : Fin n, fA i =
      if decide (fA i ≠ 0) then 2 * (ds'.getD i.1 0 : ℚ) else 0 := by
    intro i
    rcases hzero_or i with h0 | h0
    · simp [h0]
    · have heq := hf_eq i; rw [h0, add_zero] at heq
      have hge2 : (2 : ℚ) ≤ fA i := by rw [heq]; exact hpos_getD i
      have hne : fA i ≠ 0 := by linarith
      rw [decide_eq_true hne]; simp [heq]
  have hcnt_true : m.count true = h := by
    have hq : ((m.count true : ℕ) : ℚ) = (h : ℚ) := by
      rw [← hminA_eq_h]
      simp_rw [hminA_ind]
      have : ∀ (L : List Bool), ((L.count true : ℕ) : ℚ) =
        (L.map fun b => if b then (1 : ℚ) else 0).sum := by
        intro L; induction L with
        | nil => simp
        | cons b bs ih => cases b <;> simp [ih, add_comm]
      rw [this m]
      dsimp only [m]
      rw [List.map_map, Fin.sum_univ_def]
      rfl
    exact_mod_cast hq
  have hcnt_false : m.count false = h := by
    have htot : m.count true + m.count false = m.length := by
      clear hcnt_true hm_len
      induction m with
      | nil => simp
      | cons b bs ih => cases b <;> simp <;> omega
    omega
  have hmasked_true : 2 * maskedSum ds' m true = K := by
    have hq : ((2 * maskedSum ds' m true : ℕ) : ℚ) = (K : ℚ) := by
      rw [← hsum_fA_eq, Finset.sum_congr rfl fun i _ => hfA_ind i]
      have hms : ∀ (L : List ℕ) (ms : List Bool) (hm : ms.length = L.length),
          ((2 * maskedSum L ms true : ℕ) : ℚ) =
            ∑ i : Fin L.length, if ms[i.1]'(by omega) then 2 * (L.getD i.1 0 : ℚ) else 0 := by
        intro L; induction L with
        | nil => intro ms hm; cases ms <;> simp [maskedSum_nil_right] at hm ⊢
        | cons a as ih =>
          intro ms hm; cases ms with
          | nil => simp at hm
          | cons b bs =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hm
            have hsum_eq : (∑ i : Fin (a :: as).length,
                if (b :: bs)[i.1]'(by have := i.2; simp [hm] at this ⊢; omega) then
                  2 * ((a :: as).getD i.1 0 : ℚ) else 0) =
                (if b then 2 * (a : ℚ) else 0) +
                ∑ i : Fin as.length,
                  if bs[i.1]'(by omega) then 2 * (as.getD i.1 0 : ℚ) else 0 := by
              change (∑ i : Fin (as.length + 1),
                if (b :: bs)[i.1]'(by have := i.2; simp [hm]; omega) then
                  2 * ((a :: as).getD i.1 0 : ℚ) else 0) = _
              rw [Fin.sum_univ_succ]; rfl
            rw [hsum_eq, ← ih bs hm]
            cases b
            · simp only [maskedSum_cons, Bool.false_eq_true, ↓reduceIte, zero_add]
            · simp only [maskedSum_cons, ↓reduceIte]; push_cast; ring
      rw [hms ds' m hm_len]
      apply Finset.sum_congr rfl; intro i _
      have hm_get : m[i.1]'(by omega) = decide (fA i ≠ 0) := by
        simp [m]
      rw [hm_get]
    exact_mod_cast hq
  have hmasked_sum : maskedSum ds' m true + maskedSum ds' m false = K := by
    have hms : ∀ (L : List ℕ) (ms : List Bool), ms.length = L.length →
        maskedSum L ms true + maskedSum L ms false = L.sum := by
      intro L; induction L with
      | nil => intro ms hm; cases ms <;> simp [maskedSum_nil_right] at hm ⊢
      | cons a as ih =>
        intro ms hm; cases ms with
        | nil => simp at hm
        | cons b bs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hm
          have hih := ih bs hm
          cases b <;> simp [maskedSum_cons] <;> omega
    exact hms ds' m hm_len
  exact ⟨h2, hev, hpos, m, hm_len, by omega, by omega⟩

end Papers.arxiv_2403_02198
