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

public import Papers.arxiv_2403_02198.PerfectSchedDAGDefs

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Theorem 3 Soundness (`thm3RedCore_sound`)

Proves Claim `prop:psdag to sat` of Theorem 3 (`tcs_idm.tex:1120-1155`): any perfect PP (or AoN)
schedule of `thm3RedCore Φ` induces a satisfying truth assignment for `Φ.clauses`.
-/

public section

namespace Papers.arxiv_2403_02198

open Cslib.Logic.PL

/-- **Soundness (Claim `prop:psdag to sat`)**: if `thm3RedCore Φ` admits a perfect PP schedule,
then `Φ.clauses` is satisfiable. -/
theorem thm3RedCore_sound {Φ : CNF3Reg} (hΦ : Φ.IsValid)
    (hmem : thm3RedCore Φ ∈ PerfectScheduling .PP) : Φ.clauses.Satisfiable := by
  set I := thm3RedCore Φ
  set n := Φ.numVars
  set m := Φ.clauses.length
  obtain ⟨_, σ, hval, hnoov⟩ := hmem
  have hlife : I.lifetime = 3 := thm3RedCore_lifetime hΦ
  have hwf : I.IsWellFormed := thm3RedCore_isWellFormed hΦ
  have hmem_e : ∀ e : Fin I.debts.length, I.debts[e] ∈ (thm3RedCore Φ).debts := fun e =>
    List.getElem_mem e.2
  -- Every debt `e` must be paid in full by its deadline (since it is never overdue).
  have hpaid_full : ∀ e : Fin I.debts.length,
      IDMInstance.paidBy σ e.1 I.debts[e].deadline = (I.debts[e].amount : ℚ) := by
    intro e
    have hdl_le : I.debts[e].deadline ≤ 3 := by
      rw [← hlife]; exact I.le_lifetime_of_mem (hmem_e e)
    have hge : (I.debts[e].amount : ℚ) ≤ IDMInstance.paidBy σ e.1 I.debts[e].deadline := by
      by_contra hlt; push Not at hlt
      exact hnoov e I.debts[e].deadline ⟨le_rfl, by omega, hlt⟩
    have hle : IDMInstance.paidBy σ e.1 I.debts[e].deadline ≤ (I.debts[e].amount : ℚ) := by
      have hsub : Finset.Icc 1 I.debts[e].deadline ⊆ Finset.Icc 1 I.lifetime := by
        intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
      have hp : IDMInstance.paidBy σ e.1 I.debts[e].deadline ≤ I.totalPaid σ e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun τ hτ _ =>
          hval.1.nonneg e (Finset.mem_Icc.mp hτ).1 (Finset.mem_Icc.mp hτ).2
      exact hp.trans (hval.2.2.1 e)
    linarith
  have hnn : ∀ (e : Fin I.debts.length) (t : ℕ), 1 ≤ t → t ≤ 3 → 0 ≤ σ e.1 t := fun e t h1 h2 =>
    hval.1.nonneg e h1 (by omega)
  have hcash_nonneg : ∀ v < 14 * n + 2 * m, ∀ t ≤ 3, 0 ≤ I.cash σ v t := fun v hv t ht =>
    hval.2.1 v hv t (by omega)
  -- Key Claim `clm:multgadg.(a)`: for any `k < 2 * n`, if the incoming edge `a_{k/2} → m1(k)`
  -- pays `0` at times 1 and 2, then `incoming σ (2 * n + k) 1 = 0`!
  have hmult_a : ∀ k < 2 * n,
      (∀ e : Fin I.debts.length, I.debts[e].creditor = 4 * n + 5 * k + 2 →
        I.debts[e].debtor = n + k / 2 → σ e.1 1 = 0 ∧ σ e.1 2 = 0) →
      I.incoming σ (2 * n + k) 1 = 0 := by
    intro k hk ha0
    set b := 4 * n + 5 * k
    have hmem_m23 : (⟨b + 3, b + 4, 1, 1, 1⟩ : Debt) ∈ I.debts := by
      simp only [I, thm3RedCore_eq, List.mem_append]; left; left; right
      rw [List.mem_flatMap]; exact ⟨k, List.mem_range.mpr hk, by simp [b, n]⟩
    have hmem_m12 : (⟨b + 2, b + 3, 1, 1, 2⟩ : Debt) ∈ I.debts := by
      simp only [I, thm3RedCore_eq, List.mem_append]; left; left; right
      rw [List.mem_flatMap]; exact ⟨k, List.mem_range.mpr hk, by simp [b, n]⟩
    obtain ⟨i23, hlt23, heq23⟩ := List.mem_iff_getElem.mp hmem_m23
    obtain ⟨i12, hlt12, heq12⟩ := List.mem_iff_getElem.mp hmem_m12
    let e23 : Fin I.debts.length := ⟨i23, hlt23⟩
    let e12 : Fin I.debts.length := ⟨i12, hlt12⟩
    have hm1_in1 : I.incoming σ (b + 2) 1 = 0 := by
      dsimp only [IDMInstance.incoming_eq]
      apply Finset.sum_eq_zero; intro e _
      split_ifs with hcr
      · rcases thm3RedCore_debt_cases Φ I.debts[e] (hmem_e e) with
          ⟨i, hi, hdeq | hdeq | hdeq⟩ |
          ⟨k', hk', hdeq | hdeq | hdeq | hdeq | hdeq | hdeq⟩ |
          ⟨_, _, _, _, hdeq⟩ | ⟨_, _, hdeq⟩
        · rw [hdeq] at hcr; dsimp only at hcr; omega
        · have hki : i = k / 2 := by rw [hdeq] at hcr; dsimp only at hcr; omega
          exact (ha0 e hcr (by rw [hdeq]; dsimp only; omega)).1
        · have hki : i = k / 2 := by rw [hdeq] at hcr; dsimp only at hcr; omega
          exact (ha0 e hcr (by rw [hdeq]; dsimp only; omega)).1
        · rw [hdeq] at hcr; dsimp only at hcr; omega
        · rw [hdeq] at hcr; dsimp only at hcr; omega
        · exact hval.2.2.2.1 e 1 le_rfl (by rw [hdeq]; dsimp only; omega)
        · rw [hdeq] at hcr; dsimp only at hcr; omega
        · rw [hdeq] at hcr; dsimp only at hcr; omega
        · rw [hdeq] at hcr; dsimp only at hcr; omega
        · rw [hdeq] at hcr; dsimp only at hcr; omega
        · rw [hdeq] at hcr; dsimp only at hcr; omega
      · rfl
    have hm1_out1 : I.outgoing σ (b + 2) 1 = 0 := by
      have hc := hcash_nonneg (b + 2) (by omega) 1 (by decide)
      dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq] at hc
      have hi : I.initAsset (b + 2) = 0 := by
        rw [thm3RedCore_initAsset]; split_ifs <;> omega
      rw [hi, Nat.cast_zero, add_zero, zero_add, (sum_Icc_1_t_eq _).1, hm1_in1] at hc
      have hge : 0 ≤ I.outgoing σ (b + 2) 1 := by
        dsimp only [IDMInstance.outgoing_eq]
        exact Finset.sum_nonneg fun e _ => by
          split_ifs <;> first | exact hnn e 1 le_rfl (by decide) | rfl
      linarith
    have hm2_out1 : (1 : ℚ) ≤ I.outgoing σ (b + 3) 1 := by
      have hfull := hpaid_full e23
      simp only [e23, Fin.getElem_fin, heq23, IDMInstance.paidBy_eq,
        (sum_Icc_1_t_eq _).1, Nat.cast_one] at hfull
      calc (1 : ℚ) = σ i23 1 := hfull.symm
        _ = (if I.debts[e23].debtor = b + 3 then σ e23.1 1 else 0) := by
          simp [e23, heq23]
        _ ≤ I.outgoing σ (b + 3) 1 :=
          Finset.single_le_sum (f := fun e : Fin I.debts.length =>
              if I.debts[e].debtor = b + 3 then σ e.1 1 else 0)
            (fun e _ => by split_ifs <;> first | exact hnn e 1 le_rfl (by decide) | rfl)
            (Finset.mem_univ e23)
    have hm2_in1_ge : (1 : ℚ) ≤ I.incoming σ (b + 3) 1 := by
      have hc := hcash_nonneg (b + 3) (by omega) 1 (by decide)
      dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq] at hc
      have hi : I.initAsset (b + 3) = 0 := by
        rw [thm3RedCore_initAsset]; split_ifs <;> omega
      rw [hi, Nat.cast_zero, add_zero, zero_add, (sum_Icc_1_t_eq _).1] at hc
      linarith
    have hm1_in2_le : I.incoming σ (b + 2) 2 ≤
        ∑ e : Fin I.debts.length,
          if I.debts[e].debtor = b + 1 ∧ I.debts[e].creditor = b + 2 then σ e.1 2 else 0 := by
      dsimp only [IDMInstance.incoming_eq]
      apply Finset.sum_le_sum; intro e _
      by_cases hcr : I.debts[e].creditor = b + 2
      · rcases thm3RedCore_debt_cases Φ I.debts[e] (hmem_e e) with
          ⟨i, _, hdeq | hdeq | hdeq⟩ |
          ⟨k', _, hdeq | hdeq | hdeq | hdeq | hdeq | hdeq⟩ |
          ⟨_, _, _, _, hdeq⟩ | ⟨_, _, hdeq⟩
        · rw [hdeq] at hcr; dsimp only at hcr; omega
        · have h2 := (ha0 e hcr (by rw [hdeq] at hcr ⊢; dsimp only at hcr ⊢; omega)).2
          simp [h2]
        · have h2 := (ha0 e hcr (by rw [hdeq] at hcr ⊢; dsimp only at hcr ⊢; omega)).2
          simp [h2]
        · rw [hdeq] at hcr; dsimp only at hcr; omega
        · rw [hdeq] at hcr; dsimp only at hcr; omega
        · have hdb : I.debts[e].debtor = b + 1 := by
            rw [hdeq] at hcr ⊢; dsimp only at hcr ⊢; omega
          simp only [Fin.getElem_fin] at hcr hdb ⊢
          simp only [hcr, hdb, and_self, ↓reduceIte, le_refl]
        · rw [hdeq] at hcr; dsimp only at hcr; omega
        · rw [hdeq] at hcr; dsimp only at hcr; omega
        · rw [hdeq] at hcr; dsimp only at hcr; omega
        · rw [hdeq] at hcr; dsimp only at hcr; omega
        · rw [hdeq] at hcr; dsimp only at hcr; omega
      · simp only [Fin.getElem_fin] at hcr ⊢
        simp only [hcr, and_false, ↓reduceIte, le_refl]
    have hm1_in2_ge : (1 : ℚ) ≤ I.incoming σ (b + 2) 2 := by
      have hfull := hpaid_full e12
      simp only [e12, Fin.getElem_fin, heq12, IDMInstance.paidBy_eq,
        (sum_Icc_1_t_eq _).2.1, Nat.cast_one] at hfull
      have hout_ge : (1 : ℚ) ≤ I.outgoing σ (b + 2) 1 + I.outgoing σ (b + 2) 2 := by
        have h1 : σ e12.1 1 ≤ I.outgoing σ (b + 2) 1 := by
          calc σ e12.1 1 = (if I.debts[e12].debtor = b + 2 then σ e12.1 1 else 0) := by
                simp [e12, heq12]
            _ ≤ I.outgoing σ (b + 2) 1 :=
                Finset.single_le_sum (f := fun e : Fin I.debts.length =>
                    if I.debts[e].debtor = b + 2 then σ e.1 1 else 0)
                  (fun e _ => by split_ifs <;> first | exact hnn e 1 le_rfl (by decide) | rfl)
                  (Finset.mem_univ e12)
        have h2 : σ e12.1 2 ≤ I.outgoing σ (b + 2) 2 := by
          calc σ e12.1 2 = (if I.debts[e12].debtor = b + 2 then σ e12.1 2 else 0) := by
                simp [e12, heq12]
            _ ≤ I.outgoing σ (b + 2) 2 :=
                Finset.single_le_sum (f := fun e : Fin I.debts.length =>
                    if I.debts[e].debtor = b + 2 then σ e.1 2 else 0)
                  (fun e _ => by split_ifs <;> first | exact hnn e 2 (by decide) (by decide) | rfl)
                  (Finset.mem_univ e12)
        linarith
      have hc := hcash_nonneg (b + 2) (by omega) 2 (by decide)
      dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq] at hc
      have hi : I.initAsset (b + 2) = 0 := by
        rw [thm3RedCore_initAsset]; split_ifs <;> omega
      rw [hi, Nat.cast_zero, add_zero, zero_add, (sum_Icc_1_t_eq _).2.1, hm1_in1] at hc
      linarith
    have hm0_in12 : I.incoming σ (b + 1) 1 = 0 ∧ I.incoming σ (b + 1) 2 = 0 := by
      have hzero : ∀ t, 1 ≤ t → t ≤ 2 → I.incoming σ (b + 1) t = 0 := by
        intro t ht1 ht2
        dsimp only [IDMInstance.incoming_eq]
        apply Finset.sum_eq_zero; intro e _
        split_ifs with hcr
        · have hst3 : I.debts[e].start = 3 := by
            rcases thm3RedCore_debt_cases Φ I.debts[e] (hmem_e e) with
              ⟨_, _, hdeq | hdeq | hdeq⟩ |
              ⟨_, _, hdeq | hdeq | hdeq | hdeq | hdeq | hdeq⟩ |
              ⟨_, _, _, _, hdeq⟩ | ⟨_, _, hdeq⟩
            all_goals first
              | (rw [hdeq] at hcr; dsimp only at hcr; omega)
              | rw [hdeq]
          exact hval.2.2.2.1 e t ht1 (by omega)
        · rfl
      exact ⟨hzero 1 le_rfl (by decide), hzero 2 (by decide) le_rfl⟩
    have hm0_out12 : I.outgoing σ (b + 1) 1 + I.outgoing σ (b + 1) 2 ≤ 2 := by
      have hc := hcash_nonneg (b + 1) (by omega) 2 (by decide)
      dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq] at hc
      have hi : I.initAsset (b + 1) = 2 := by
        rw [thm3RedCore_initAsset]
        have hmod : (b + 1 - 4 * n) % 5 = 1 := by omega
        split_ifs <;> omega
      rw [hi, add_zero, (sum_Icc_1_t_eq _).2.1, hm0_in12.1, hm0_in12.2] at hc
      norm_num at hc ⊢
      linarith
    have hm0_out1_split :
        I.incoming σ (2 * n + k) 1 + I.incoming σ (b + 3) 1 ≤
          I.outgoing σ (b + 1) 1 + I.outgoing σ (b + 2) 1 := by
      dsimp only [IDMInstance.incoming_eq, IDMInstance.outgoing_eq]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro e _
      have hnn_e := hnn e 1 le_rfl (by decide)
      by_cases hcr1 : I.debts[e].creditor = 2 * n + k
      · have hdb : I.debts[e].debtor = b + 1 := by
          rcases thm3RedCore_debt_cases Φ I.debts[e] (hmem_e e) with
            ⟨_, _, hdeq | hdeq | hdeq⟩ |
            ⟨k', _, hdeq | hdeq | hdeq | hdeq | hdeq | hdeq⟩ |
            ⟨_, _, _, _, hdeq⟩ | ⟨_, _, hdeq⟩
          all_goals first
            | (rw [hdeq] at hcr1; dsimp only at hcr1; omega)
            | (rw [hdeq] at hcr1 ⊢; dsimp only at hcr1 ⊢; omega)
        simp only [Fin.getElem_fin] at hcr1 hdb ⊢
        simp [hcr1, hdb, show 2 * n + k ≠ b + 3 by omega]
      · simp only [Fin.getElem_fin] at hcr1 ⊢
        simp only [hcr1, ↓reduceIte, zero_add]
        by_cases hcr2 : I.debts[e].creditor = b + 3
        · have hdeb : I.debts[e].debtor = b + 1 ∨ I.debts[e].debtor = b + 2 := by
            rcases thm3RedCore_debt_cases Φ I.debts[e] (hmem_e e) with
              ⟨_, _, hdeq | hdeq | hdeq⟩ |
              ⟨k', _, hdeq | hdeq | hdeq | hdeq | hdeq | hdeq⟩ |
              ⟨_, _, _, _, hdeq⟩ | ⟨_, _, hdeq⟩
            all_goals first
              | (rw [hdeq] at hcr2; dsimp only at hcr2; omega)
              | (rw [hdeq] at hcr2 ⊢; dsimp only at hcr2 ⊢; omega)
          rcases hdeb with h1 | h2
          · simp only [Fin.getElem_fin] at hcr2 h1 ⊢
            simp [hcr2, h1]
          · simp only [Fin.getElem_fin] at hcr2 h2 ⊢
            simp [hcr2, h2]
        · simp only [Fin.getElem_fin] at hcr2 ⊢
          simp only [hcr2, ↓reduceIte]
          split_ifs <;> linarith
    have hm0_out2_ge : I.incoming σ (b + 2) 2 ≤ I.outgoing σ (b + 1) 2 := by
      refine hm1_in2_le.trans ?_
      dsimp only [IDMInstance.outgoing_eq]
      apply Finset.sum_le_sum; intro e _
      have hnn_e := hnn e 2 (by decide) (by decide)
      split_ifs <;> first | exact le_rfl | linarith | omega
    have hlit_in_nn : 0 ≤ I.incoming σ (2 * n + k) 1 := by
      dsimp only [IDMInstance.incoming_eq]
      exact Finset.sum_nonneg fun e _ => by
        split_ifs <;> first | exact hnn e 1 le_rfl (by decide) | rfl
    linarith
  have ha_excl : ∀ i < n,
      (∀ e : Fin I.debts.length, I.debts[e].creditor = 4 * n + 5 * (2 * i) + 2 →
        I.debts[e].debtor = n + i → σ e.1 1 = 0 ∧ σ e.1 2 = 0) ∨
      (∀ e : Fin I.debts.length, I.debts[e].creditor = 4 * n + 5 * (2 * i + 1) + 2 →
        I.debts[e].debtor = n + i → σ e.1 1 = 0 ∧ σ e.1 2 = 0) := by
    intro i hi
    have ha_in12 : I.incoming σ (n + i) 1 = 0 ∧ I.incoming σ (n + i) 2 = 0 := by
      have hzero : ∀ t, 1 ≤ t → t ≤ 2 → I.incoming σ (n + i) t = 0 := by
        intro t ht1 ht2
        dsimp only [IDMInstance.incoming_eq]
        apply Finset.sum_eq_zero; intro e _
        split_ifs with hcr
        · have hst3 : I.debts[e].start = 3 := by
            rcases thm3RedCore_debt_cases Φ I.debts[e] (hmem_e e) with
              ⟨_, _, hdeq | hdeq | hdeq⟩ |
              ⟨_, _, hdeq | hdeq | hdeq | hdeq | hdeq | hdeq⟩ |
              ⟨_, _, _, _, hdeq⟩ | ⟨_, _, hdeq⟩
            all_goals first
              | (rw [hdeq] at hcr; dsimp only at hcr; omega)
              | rw [hdeq]
          exact hval.2.2.2.1 e t ht1 (by omega)
        · rfl
      exact ⟨hzero 1 le_rfl (by decide), hzero 2 (by decide) le_rfl⟩
    have ha_out12 : I.outgoing σ (n + i) 1 + I.outgoing σ (n + i) 2 ≤ 1 := by
      have hc := hcash_nonneg (n + i) (by omega) 2 (by decide)
      dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq] at hc
      have hi_a : I.initAsset (n + i) = 1 := by
        rw [thm3RedCore_initAsset]; split_ifs <;> omega
      rw [hi_a, add_zero, (sum_Icc_1_t_eq _).2.1, ha_in12.1, ha_in12.2] at hc
      norm_num at hc ⊢
      linarith
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨e1, hcr1, hdb1, hnz1⟩, ⟨e2, hcr2, hdb2, hnz2⟩⟩ := hboth
    have hne : e1 ≠ e2 := by
      intro heq; subst heq; omega
    have hge1 : ∀ (e : Fin I.debts.length), (σ e.1 1 ≠ 0 ∨ σ e.1 2 ≠ 0) →
        (1 : ℚ) ≤ σ e.1 1 + σ e.1 2 := by
      intro e hne'
      obtain ⟨k1, hk1⟩ := hval.1 e 1 le_rfl (by omega)
      obtain ⟨k2, hk2⟩ := hval.1 e 2 (by decide) (by omega)
      rw [hk1, hk2] at hne' ⊢
      have : 1 ≤ k1 + k2 := by
        rcases hne' with h1 | h2
        · have : k1 ≠ 0 := fun h => h1 (by simp [h])
          omega
        · have : k2 ≠ 0 := fun h => h2 (by simp [h])
          omega
      exact_mod_cast this
    have hp1 : (1 : ℚ) ≤ σ e1.1 1 + σ e1.1 2 :=
      hge1 e1 (by by_contra h; push Not at h; exact hnz1 h.1 h.2)
    have hp2 : (1 : ℚ) ≤ σ e2.1 1 + σ e2.1 2 :=
      hge1 e2 (by by_contra h; push Not at h; exact hnz2 h.1 h.2)
    have hsum_ge : (σ e1.1 1 + σ e1.1 2) + (σ e2.1 1 + σ e2.1 2) ≤
        I.outgoing σ (n + i) 1 + I.outgoing σ (n + i) 2 := by
      dsimp only [IDMInstance.outgoing_eq]
      rw [← Finset.sum_add_distrib]
      have hpair : ∑ e ∈ ({e1, e2} : Finset (Fin I.debts.length)),
          ((if I.debts[e].debtor = n + i then σ e.1 1 else 0) +
           (if I.debts[e].debtor = n + i then σ e.1 2 else 0)) ≤
          ∑ e : Fin I.debts.length,
            ((if I.debts[e].debtor = n + i then σ e.1 1 else 0) +
             (if I.debts[e].debtor = n + i then σ e.1 2 else 0)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => by
          have := hnn e 1 le_rfl (by decide)
          have := hnn e 2 (by decide) (by decide)
          split_ifs <;> linarith
      rw [Finset.sum_pair hne] at hpair
      simp only [Fin.getElem_fin] at hdb1 hdb2
      simpa [hdb1, hdb2] using hpair
    linarith
  classical
  refine ⟨fun i => decide (0 < I.incoming σ (2 * n + 2 * i) 1), ?_⟩
  rw [CNF.eval_eq_true_iff]
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  have hmem_q : (⟨14 * n + j, 14 * n + m + j, 1, 1, 1⟩ : Debt) ∈ I.debts := by
    simp only [I, thm3RedCore_eq, List.mem_append]; right
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  obtain ⟨iq, hltq, heqq⟩ := List.mem_iff_getElem.mp hmem_q
  let eq : Fin I.debts.length := ⟨iq, hltq⟩
  have hq_out1 : (1 : ℚ) ≤ I.outgoing σ (14 * n + j) 1 := by
    have hfull := hpaid_full eq
    simp only [eq, Fin.getElem_fin, heqq, IDMInstance.paidBy_eq,
      (sum_Icc_1_t_eq _).1, Nat.cast_one] at hfull
    calc (1 : ℚ) = σ iq 1 := hfull.symm
      _ = (if I.debts[eq].debtor = 14 * n + j then σ eq.1 1 else 0) := by simp [eq, heqq]
      _ ≤ I.outgoing σ (14 * n + j) 1 :=
        Finset.single_le_sum (f := fun e : Fin I.debts.length =>
            if I.debts[e].debtor = 14 * n + j then σ e.1 1 else 0)
          (fun e _ => by split_ifs <;> first | exact hnn e 1 le_rfl (by decide) | rfl)
          (Finset.mem_univ eq)
  have hq_in1_pos : 0 < I.incoming σ (14 * n + j) 1 := by
    have hc := hcash_nonneg (14 * n + j) (by omega) 1 (by decide)
    dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq] at hc
    have hi : I.initAsset (14 * n + j) = 0 := by
      rw [thm3RedCore_initAsset]; split_ifs <;> omega
    rw [hi, Nat.cast_zero, add_zero, zero_add, (sum_Icc_1_t_eq _).1] at hc
    linarith
  have hex_e : ∃ e : Fin I.debts.length, I.debts[e].creditor = 14 * n + j ∧ 0 < σ e.1 1 := by
    by_contra hno; push Not at hno
    have hzero : I.incoming σ (14 * n + j) 1 = 0 := by
      dsimp only [IDMInstance.incoming_eq]
      apply Finset.sum_eq_zero; intro e _
      split_ifs with hcr
      · exact le_antisymm (hno e hcr) (hnn e 1 le_rfl (by decide))
      · rfl
    linarith
  obtain ⟨e, hcr, hpos⟩ := hex_e
  have hl_ex : ∃ l ∈ Φ.clauses[j], I.debts[e].debtor = 2 * n + thm3LitIdx l.1 l.2 := by
    rcases thm3RedCore_debt_cases Φ I.debts[e] (hmem_e e) with
      ⟨_, _, hdeq | hdeq | hdeq⟩ |
      ⟨_, _, hdeq | hdeq | hdeq | hdeq | hdeq | hdeq⟩ |
      ⟨j', hj', l, hlmem, hdeq⟩ | ⟨_, _, hdeq⟩
    · rw [hdeq] at hcr; dsimp only at hcr; omega
    · rw [hdeq] at hcr; dsimp only at hcr; omega
    · rw [hdeq] at hcr; dsimp only at hcr; omega
    · rw [hdeq] at hcr; dsimp only at hcr; omega
    · rw [hdeq] at hcr; dsimp only at hcr; omega
    · rw [hdeq] at hcr; dsimp only at hcr; omega
    · rw [hdeq] at hcr; dsimp only at hcr; omega
    · rw [hdeq] at hcr; dsimp only at hcr; omega
    · rw [hdeq] at hcr; dsimp only at hcr; omega
    · have hjj : j' = j := by rw [hdeq] at hcr; dsimp only at hcr; omega
      subst hjj
      rw [List.getD_eq_getElem _ _ hj'] at hlmem
      exact ⟨l, hlmem, by rw [hdeq]⟩
    · rw [hdeq] at hcr; dsimp only at hcr; omega
  obtain ⟨l, hlmem, hdb_l⟩ := hl_ex
  have hl_lt : l.1 < n := (hΦ.2.2.1 _ (List.getElem_mem hj)).2.2 l hlmem
  have hlit_in_pos : 0 < I.incoming σ (2 * n + thm3LitIdx l.1 l.2) 1 := by
    have hout_pos : 0 < I.outgoing σ (2 * n + thm3LitIdx l.1 l.2) 1 := by
      have hle : σ e.1 1 ≤ I.outgoing σ (2 * n + thm3LitIdx l.1 l.2) 1 := by
        calc σ e.1 1 =
              (if I.debts[e].debtor = 2 * n + thm3LitIdx l.1 l.2 then σ e.1 1 else 0) := by
                simp only [hdb_l, ↓reduceIte]
          _ ≤ I.outgoing σ (2 * n + thm3LitIdx l.1 l.2) 1 :=
              Finset.single_le_sum (f := fun e' : Fin I.debts.length =>
                  if I.debts[e'].debtor = 2 * n + thm3LitIdx l.1 l.2 then σ e'.1 1 else 0)
                (fun e' _ => by split_ifs <;> first | exact hnn e' 1 le_rfl (by decide) | rfl)
                (Finset.mem_univ e)
      linarith
    have hc := hcash_nonneg (2 * n + thm3LitIdx l.1 l.2)
      (by dsimp only [thm3LitIdx_eq]; cases l.2 <;> simp <;> omega) 1 (by decide)
    dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq] at hc
    have hi : I.initAsset (2 * n + thm3LitIdx l.1 l.2) = 0 := by
      rw [thm3RedCore_initAsset]
      dsimp only [thm3LitIdx_eq]
      cases l.2 <;> (simp only [↓reduceIte, Bool.false_eq_true]; split_ifs <;> omega)
    rw [hi, Nat.cast_zero, add_zero, zero_add, (sum_Icc_1_t_eq _).1] at hc
    linarith
  rw [Clause.eval_eq_true_iff]
  refine ⟨l, hlmem, ?_⟩
  rcases l with ⟨vi, pol⟩
  cases pol
  · have hzero_pos : I.incoming σ (2 * n + 2 * vi) 1 = 0 := by
      rcases ha_excl vi hl_lt with h0 | h1
      · exact hmult_a (2 * vi) (by omega)
          (by simpa [Nat.mul_div_right _ (by decide : 0 < 2)] using h0)
      · exfalso
        have hdiv : (2 * vi + 1) / 2 = vi := by omega
        have h0 := hmult_a (2 * vi + 1) (by omega) (by simpa [hdiv] using h1)
        simp only [thm3LitIdx_eq, Bool.false_eq_true, ↓reduceIte] at hlit_in_pos
        linarith
    simp [hzero_pos]
  · simp only [thm3LitIdx_eq, ↓reduceIte, add_zero] at hlit_in_pos
    simp [hlit_in_pos]

end Papers.arxiv_2403_02198
