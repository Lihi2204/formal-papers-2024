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

public import Papers.arxiv_2403_02198.OutTreeIntegralityStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Out-Tree Integrality Induction Cases 1 and 2 (Theorem 11 Support)

This module factors out the first two inductive reduction cases for
`outTree_cleanPerfect_pp_of_fp` in `OutTreeIntegrality.lean`:

1. `outTree_step1_initPos`: when the deepest non-root debtor `v` has positive initial assets,
   match `c = min (I₂.initAsset v) d_v.amount` units of initial asset directly against `v`'s
   earliest-deadline outgoing debt `d_v`.
2. `outTree_step2_prefixInsolvent`: when `I₂.initAsset v = 0` and `v` is prefix-insolvent at
   some time `t_bad`, commit `c = min deficit d_v.amount` units of bailout at `v` directly against
   `d_v`.
-/

namespace Papers.arxiv_2403_02198

open Finset

/-- Inductive step Case 1 (`I₂.initAsset v > 0`): absorb `c = min (I₂.initAsset v) d_v.amount`
units of `v`'s initial assets into its earliest-deadline outgoing debt `d_v`. -/
public lemma outTree_step1_initPos
    {P : ℕ} {I₂ : IDMInstance} {d_v : Debt} {ds : List Debt}
    {root : ℕ} {parent depth : ℕ → ℕ} {b v : ℕ}
    (ih : ∀ m < P, ∀ (I : IDMInstance) (root : ℕ) (parent depth : ℕ → ℕ) (b : ℕ),
      I.IsWellFormed → root < I.numNodes → depth root = 0 →
      (∀ w < I.numNodes, w ≠ root → parent w < I.numNodes ∧ depth (parent w) + 1 = depth w) →
      (∀ d ∈ I.debts, d.creditor ≠ root ∧ d.debtor = parent d.creditor) →
      outTreePotential depth I.debts = m → HasCleanPerfect I .FP b → HasCleanPerfect I .PP b)
    (hI₂_wf : I₂.IsWellFormed) (hroot : root < I₂.numNodes) (hdep0 : depth root = 0)
    (hpar : ∀ w < I₂.numNodes, w ≠ root → parent w < I₂.numNodes ∧ depth (parent w) + 1 = depth w)
    (hI₂_tree : ∀ d ∈ I₂.debts, d.creditor ≠ root ∧ d.debtor = parent d.creditor)
    (hI₂_pot : outTreePotential depth I₂.debts = P)
    (hI₂_debts : I₂.debts = d_v :: ds)
    (hdv_deb : d_v.debtor = v)
    (hdv_wf : d_v.debtor < I₂.numNodes ∧ d_v.creditor < I₂.numNodes ∧
      1 ≤ d_v.amount ∧ 1 ≤ d_v.start ∧ d_v.start ≤ d_v.deadline)
    (hI₂_out_ex : ∀ d ∈ I₂.debts, d.debtor = v → d.start = d.deadline)
    (hdv_ex : d_v.start = d_v.deadline)
    (hdv_min : ∀ d ∈ I₂.debts, d.debtor = v → d_v.deadline ≤ d.deadline)
    (hI₂_leaf : ∀ d ∈ I₂.debts, d.debtor = v → ∀ d' ∈ I₂.debts, d'.debtor ≠ d.creditor)
    (hdv_cred_ne : d_v.creditor ≠ v)
    (hinit_pos : 0 < I₂.initAsset v)
    (hI₂_fp : HasCleanPerfect I₂ .FP b) :
    HasCleanPerfect I₂ .PP b := by
  rcases I₂ with ⟨n, debts, A⟩
  change debts = d_v :: ds at hI₂_debts
  subst hI₂_debts
  set I₂ : IDMInstance := ⟨n, d_v :: ds, A⟩
  set c := min (I₂.initAsset v) d_v.amount
  have hc1 : 1 ≤ c := by omega
  have hcle_a : c ≤ I₂.initAsset v := min_le_left _ _
  have hcle_d : c ≤ d_v.amount := min_le_right _ _
  set I₃ : IDMInstance :=
    ⟨I₂.numNodes, shrinkHead d_v ds c,
      setInitAssets I₂.initAssets I₂.numNodes v (I₂.initAsset v - c)⟩
  have hI₃_wf : I₃.IsWellFormed := by
    refine ⟨by simp [I₃, setInitAssets_eq], fun d hd => ?_⟩
    rcases mem_shrinkHead hd with hds | ⟨hne, rfl⟩
    · exact hI₂_wf.2 d (List.mem_cons_of_mem _ hds)
    · have hlt : c < d_v.amount := lt_of_le_of_ne hcle_d hne.symm
      exact ⟨hdv_wf.1, hdv_wf.2.1, Nat.sub_pos_of_lt hlt, hdv_wf.2.2.2.1, hdv_wf.2.2.2.2⟩
  have hI₃_tree : ∀ d ∈ I₃.debts, d.creditor ≠ root ∧ d.debtor = parent d.creditor := by
    intro d hd
    rcases mem_shrinkHead hd with hds | ⟨_, rfl⟩
    · exact hI₂_tree d (List.mem_cons_of_mem _ hds)
    · exact hI₂_tree d_v (by simp [I₂])
  have hI₃_pot_lt : outTreePotential depth I₃.debts < P := by
    have h := outTreePotential_shrinkHead depth d_v ds hcle_d
    change outTreePotential depth (shrinkHead d_v ds c) + c * (depth d_v.debtor + 1) =
      outTreePotential depth I₂.debts at h
    rw [hI₂_pot] at h
    have : 0 < c * (depth d_v.debtor + 1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
    change outTreePotential depth (shrinkHead d_v ds c) < P
    omega
  let δ_v : ℕ → ℚ := fun τ => if τ = d_v.deadline then (c : ℚ) else 0
  have hδ_sum : ∀ t, ∑ τ ∈ Finset.Icc 1 t, δ_v τ =
      if d_v.deadline ≤ t then (c : ℚ) else 0 := by
    intro t; dsimp only [δ_v]; rw [Finset.sum_ite_eq']
    by_cases hle : d_v.deadline ≤ t
    · have hmem : d_v.deadline ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨by omega, hle⟩
      simp only [hmem, hle, ↓reduceIte]
    · have hnot : d_v.deadline ∉ Finset.Icc 1 t := by simp only [Finset.mem_Icc]; omega
      simp only [hnot, hle, ↓reduceIte]
  have hI₃_fp : HasCleanPerfect I₃ .FP b := by
    rcases hI₂_fp with ⟨B, σ, hB, hcl⟩
    let σ₃ := shrinkSchedule d_v c σ δ_v
    have hσ0_at : ∀ τ, σ 0 τ = if τ = d_v.deadline then (d_v.amount : ℚ) else 0 := by
      intro τ
      by_cases ht : τ = d_v.deadline
      · subst ht
        have h0 := hcl.2.2.1 ⟨0, by simp [I₂]⟩
        simp only [I₂, Fin.getElem_fin, List.getElem_cons_zero, hdv_ex,
          Finset.Icc_self, Finset.sum_singleton] at h0
        simp only [↓reduceIte]; exact h0
      · simp only [ht, ↓reduceIte]
        exact hcl.2.1 ⟨0, by simp [I₂]⟩ τ (by
          simp only [I₂, Fin.getElem_fin, List.getElem_cons_zero]; omega)
    have hbasic := shrinkSchedule_basic hcle_d (d := d_v) (ds := ds) (σ := σ) (δ := δ_v)
      hcl.1 hcl.2.1 hcl.2.2.1
      (fun t => by
        rw [hσ0_at t]; dsimp only [δ_v]; split_ifs
        · exact_mod_cast hcle_d
        · exact le_rfl)
      (fun t hout => by dsimp only [δ_v]; have hne : t ≠ d_v.deadline := (by omega); simp [hne])
      (by rw [hdv_ex, Finset.Icc_self, Finset.sum_singleton]; dsimp only [δ_v]; simp)
    refine ⟨B, σ₃, hB, hbasic.1, hbasic.2.1, hbasic.2.2, fun w hw t => ?_⟩
    rw [cashWithBailout_eq_cum]
    have hinit_w : I₃.initAsset w = if w = v then I₂.initAsset v - c else I₂.initAsset w :=
      getD_setInitAssets I₂.initAssets I₂.numNodes v (I₂.initAsset v - c) w hw
    have hin_rel := sum_shrinkHead_paidBy d_v ds c σ δ_v (fun d => d.creditor = w) Iff.rfl
      (fun heq τ => by rw [hσ0_at τ]; dsimp only [δ_v]; rw [heq]) t
    have hout_rel := sum_shrinkHead_paidBy d_v ds c σ δ_v (fun d => d.debtor = w) Iff.rfl
      (fun heq τ => by rw [hσ0_at τ]; dsimp only [δ_v]; rw [heq]) t
    have horig := hcl.2.2.2 w hw t
    rw [cashWithBailout_eq_cum] at horig
    rw [hinit_w]
    have hin_eq' : (∑ e : Fin I₃.debts.length,
        if I₃.debts[e].creditor = w then IDMInstance.paidBy σ₃ e.1 t else 0) =
        (∑ e : Fin I₂.debts.length,
          if I₂.debts[e].creditor = w then IDMInstance.paidBy σ e.1 t else 0) -
        (if d_v.creditor = w then if d_v.deadline ≤ t then (c : ℚ) else 0 else 0) := by
      rw [hδ_sum t] at hin_rel; dsimp only [I₃, I₂, σ₃] at hin_rel ⊢; linarith
    have hout_eq' : (∑ e : Fin I₃.debts.length,
        if I₃.debts[e].debtor = w then IDMInstance.paidBy σ₃ e.1 t else 0) =
        (∑ e : Fin I₂.debts.length,
          if I₂.debts[e].debtor = w then IDMInstance.paidBy σ e.1 t else 0) -
        (if d_v.debtor = w then if d_v.deadline ≤ t then (c : ℚ) else 0 else 0) := by
      rw [hδ_sum t] at hout_rel; dsimp only [I₃, I₂, σ₃] at hout_rel ⊢; linarith
    rw [hin_eq', hout_eq']
    by_cases hwv : w = v
    · subst w
      simp only [↓reduceIte, hdv_deb, hdv_cred_ne]
      by_cases hle : d_v.deadline ≤ t
      · simp only [hle, ↓reduceIte, Nat.cast_sub hcle_a]; linarith
      · simp only [hle, ↓reduceIte, sub_zero]
        have hout0 : (∑ e : Fin I₂.debts.length,
            if I₂.debts[e].debtor = v then IDMInstance.paidBy σ e.1 t else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => by
            split_ifs with hd
            · have hmin := hdv_min I₂.debts[e] (List.getElem_mem e.2) hd
              have hex := hI₂_out_ex I₂.debts[e] (List.getElem_mem e.2) hd
              exact paidBy_eq_zero_of_lt_start hcl e (by omega)
            · rfl
        have hin_nn : 0 ≤ ∑ e : Fin I₂.debts.length,
            if I₂.debts[e].creditor = v then IDMInstance.paidBy σ e.1 t else 0 :=
          Finset.sum_nonneg fun e _ => by
            split_ifs
            · exact Finset.sum_nonneg fun τ _ => hcl.1 e τ
            · exact le_rfl
        have hBnn := hB.nonneg hw
        have hInn : (0 : ℚ) ≤ ((I₂.initAsset v - c : ℕ) : ℚ) := Nat.cast_nonneg _
        linarith
    · simp only [hwv, ↓reduceIte]
      by_cases hwc : d_v.creditor = w
      · subst w
        have hout0 : (∑ e : Fin I₂.debts.length,
            if I₂.debts[e].debtor = d_v.creditor then IDMInstance.paidBy σ e.1 t else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => by
            have hne := hI₂_leaf d_v (by simp [I₂]) hdv_deb
              I₂.debts[e] (List.getElem_mem e.2)
            simp only [hne, ↓reduceIte]
        have hin_nn : 0 ≤ ∑ e : Fin I₃.debts.length,
            if I₃.debts[e].creditor = d_v.creditor then IDMInstance.paidBy σ₃ e.1 t else 0 :=
          Finset.sum_nonneg fun e _ => by
            split_ifs
            · exact Finset.sum_nonneg fun τ _ => hbasic.1 e τ
            · exact le_rfl
        rw [← hin_eq']
        have hBnn := hB.nonneg hw
        have hInn : (0 : ℚ) ≤ (I₂.initAsset d_v.creditor : ℚ) := Nat.cast_nonneg _
        have hne_deb : d_v.debtor ≠ d_v.creditor := by rw [hdv_deb]; exact hdv_cred_ne.symm
        simp only [hne_deb, ↓reduceIte, sub_zero, hout0]; linarith
      · have hne_deb : d_v.debtor ≠ w := by rw [hdv_deb]; exact Ne.symm hwv
        simp only [hwc, hne_deb, ↓reduceIte, sub_zero]; linarith
  have hI₃_pp : HasCleanPerfect I₃ .PP b :=
    ih (outTreePotential depth I₃.debts) hI₃_pot_lt I₃ root parent depth b
      hI₃_wf hroot hdep0 hpar hI₃_tree rfl hI₃_fp
  rcases hI₃_pp with ⟨B', σ₃', hB', hcl₃'⟩
  let σ₂' := unshrinkSchedule d_v c σ₃' δ_v
  have hbasic' := unshrinkSchedule_basic_pp hcle_d (d := d_v) (ds := ds) (σ' := σ₃') (δ := δ_v)
    hcl₃'.1 hcl₃'.2.1 hcl₃'.2.2.1
    (fun t => by dsimp only [δ_v]; split_ifs <;> [exact ⟨c, rfl⟩; exact ⟨0, by simp⟩])
    (fun t hout => by dsimp only [δ_v]; have hne : t ≠ d_v.deadline := (by omega); simp [hne])
    (by rw [hdv_ex, Finset.Icc_self, Finset.sum_singleton]; dsimp only [δ_v]; simp)
  refine ⟨B', σ₂', hB', hbasic'.1, hbasic'.2.1, hbasic'.2.2, fun w hw t => ?_⟩
  rw [cashWithBailout_eq_cum]
  have hinit_w : I₃.initAsset w = if w = v then I₂.initAsset v - c else I₂.initAsset w :=
    getD_setInitAssets I₂.initAssets I₂.numNodes v (I₂.initAsset v - c) w hw
  have hin_rel := sum_unshrinkHead_paidBy d_v ds c σ₃' δ_v (fun d => d.creditor = w) Iff.rfl t
  have hout_rel := sum_unshrinkHead_paidBy d_v ds c σ₃' δ_v (fun d => d.debtor = w) Iff.rfl t
  rw [hδ_sum t] at hin_rel hout_rel
  have horig := hcl₃'.2.2.2 w hw t
  rw [cashWithBailout_eq_cum, hinit_w] at horig
  change 0 ≤ (I₂.initAsset w : ℚ) + B' w +
    (∑ e : Fin (d_v :: ds).length,
      if (d_v :: ds)[e].creditor = w then IDMInstance.paidBy σ₂' e.1 t else 0) -
    (∑ e : Fin (d_v :: ds).length,
      if (d_v :: ds)[e].debtor = w then IDMInstance.paidBy σ₂' e.1 t else 0)
  rw [hin_rel, hout_rel]
  by_cases hwv : w = v
  · subst w
    simp only [↓reduceIte, hdv_deb, hdv_cred_ne] at horig ⊢
    rw [Nat.cast_sub hcle_a] at horig
    split_ifs <;> linarith [show (0 : ℚ) ≤ (c : ℚ) from Nat.cast_nonneg c]
  · simp only [hwv, ↓reduceIte] at horig ⊢
    have hne_deb : d_v.debtor ≠ w := by rw [hdv_deb]; exact Ne.symm hwv
    simp only [hne_deb, ↓reduceIte, add_zero]
    split_ifs <;> linarith [show (0 : ℚ) ≤ (c : ℚ) from Nat.cast_nonneg c]

/-- Inductive step Case 2 (`I₂.initAsset v = 0` and `v` is prefix-insolvent at `t_bad`): commit
`c = min deficit d_v.amount` units of bailout at `v` directly against `d_v`. -/
public lemma outTree_step2_prefixInsolvent
    {P : ℕ} {I₂ : IDMInstance} {d_v : Debt} {ds : List Debt}
    {root : ℕ} {parent depth : ℕ → ℕ} {b v : ℕ}
    (ih : ∀ m < P, ∀ (I : IDMInstance) (root : ℕ) (parent depth : ℕ → ℕ) (b : ℕ),
      I.IsWellFormed → root < I.numNodes → depth root = 0 →
      (∀ w < I.numNodes, w ≠ root → parent w < I.numNodes ∧ depth (parent w) + 1 = depth w) →
      (∀ d ∈ I.debts, d.creditor ≠ root ∧ d.debtor = parent d.creditor) →
      outTreePotential depth I.debts = m → HasCleanPerfect I .FP b → HasCleanPerfect I .PP b)
    (hI₂_wf : I₂.IsWellFormed) (hroot : root < I₂.numNodes) (hdep0 : depth root = 0)
    (hpar : ∀ w < I₂.numNodes, w ≠ root → parent w < I₂.numNodes ∧ depth (parent w) + 1 = depth w)
    (hI₂_tree : ∀ d ∈ I₂.debts, d.creditor ≠ root ∧ d.debtor = parent d.creditor)
    (hI₂_pot : outTreePotential depth I₂.debts = P)
    (hI₂_debts : I₂.debts = d_v :: ds)
    (hdv_deb : d_v.debtor = v)
    (hdv_wf : d_v.debtor < I₂.numNodes ∧ d_v.creditor < I₂.numNodes ∧
      1 ≤ d_v.amount ∧ 1 ≤ d_v.start ∧ d_v.start ≤ d_v.deadline)
    (hI₂_out_ex : ∀ d ∈ I₂.debts, d.debtor = v → d.start = d.deadline)
    (hdv_ex : d_v.start = d_v.deadline)
    (hdv_min : ∀ d ∈ I₂.debts, d.debtor = v → d_v.deadline ≤ d.deadline)
    (hI₂_leaf : ∀ d ∈ I₂.debts, d.debtor = v → ∀ d' ∈ I₂.debts, d'.debtor ≠ d.creditor)
    (hdv_cred_ne : d_v.creditor ≠ v)
    (hv_lt2 : v < I₂.numNodes)
    (hinit0 : I₂.initAsset v = 0)
    (hpi : ∃ t : ℕ,
      (∑ e : Fin I₂.debts.length,
        if I₂.debts[e].creditor = v ∧ I₂.debts[e].start ≤ t then I₂.debts[e].amount else 0) <
      (∑ e : Fin I₂.debts.length,
        if I₂.debts[e].debtor = v ∧ I₂.debts[e].deadline ≤ t then I₂.debts[e].amount else 0))
    (hI₂_fp : HasCleanPerfect I₂ .FP b) :
    HasCleanPerfect I₂ .PP b := by
  rcases I₂ with ⟨n, debts, A⟩
  change debts = d_v :: ds at hI₂_debts
  subst hI₂_debts
  set I₂ : IDMInstance := ⟨n, d_v :: ds, A⟩
  rcases hpi with ⟨t_bad, ht_bad⟩
  set G_bad : ℕ := ∑ e : Fin I₂.debts.length,
    if I₂.debts[e].debtor = v ∧ I₂.debts[e].deadline ≤ t_bad then I₂.debts[e].amount else 0
  set F_bad : ℕ := ∑ e : Fin I₂.debts.length,
    if I₂.debts[e].creditor = v ∧ I₂.debts[e].start ≤ t_bad then I₂.debts[e].amount else 0
  set deficit : ℕ := G_bad - F_bad
  have hdef_pos : 1 ≤ deficit := by omega
  set c := min deficit d_v.amount
  have hc1 : 1 ≤ c := by omega
  have hcle_def : c ≤ deficit := min_le_left _ _
  have hcle_d : c ≤ d_v.amount := min_le_right _ _
  rcases hI₂_fp with ⟨B, σ, hB, hcl⟩
  have hBv_ge_def : (deficit : ℚ) ≤ B v := by
    have hc := hcl.2.2.2 v hv_lt2 t_bad
    rw [cashWithBailout_eq_cum, hinit0, Nat.cast_zero, zero_add] at hc
    have hin_le : (∑ e : Fin I₂.debts.length,
        if I₂.debts[e].creditor = v then IDMInstance.paidBy σ e.1 t_bad else 0) ≤
        (F_bad : ℚ) := by
      dsimp only [F_bad]; rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      by_cases hc_e : I₂.debts[e].creditor = v
      · by_cases hs : I₂.debts[e].start ≤ t_bad
        · simp only [hc_e, hs, and_self, ↓reduceIte]
          exact paidBy_le_amount hI₂_wf hcl e t_bad
        · simp only [hc_e, hs, and_false, ↓reduceIte, Nat.cast_zero]
          rw [paidBy_eq_zero_of_lt_start hcl e (by omega)]
      · simp only [hc_e, false_and, ↓reduceIte, Nat.cast_zero, le_rfl]
    have hout_eq : (∑ e : Fin I₂.debts.length,
        if I₂.debts[e].debtor = v then IDMInstance.paidBy σ e.1 t_bad else 0) =
        (G_bad : ℚ) := by
      dsimp only [G_bad]; rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hd_e : I₂.debts[e].debtor = v
      · have hex := hI₂_out_ex I₂.debts[e] (List.getElem_mem e.2) hd_e
        by_cases hle : I₂.debts[e].deadline ≤ t_bad
        · simp only [hd_e, hle, and_self, ↓reduceIte]
          exact paidBy_eq_amount_of_ge hI₂_wf hcl e hle
        · simp only [hd_e, hle, and_false, ↓reduceIte, Nat.cast_zero]
          exact paidBy_eq_zero_of_lt_start hcl e (by omega)
      · simp only [hd_e, false_and, ↓reduceIte, Nat.cast_zero]
    have hsub : (deficit : ℚ) = (G_bad : ℚ) - (F_bad : ℚ) := Nat.cast_sub (by omega)
    linarith
  have hBv_ge_c : (c : ℚ) ≤ B v :=
    (show (c : ℚ) ≤ (deficit : ℚ) by exact_mod_cast hcle_def).trans hBv_ge_def
  have hc_le_b : c ≤ b := by
    have hBle : B v ≤ (b : ℚ) :=
      (Finset.single_le_sum (fun w hw => hB.1 w (Finset.mem_range.mp hw))
        (Finset.mem_range.mpr hv_lt2)).trans hB.2
    exact_mod_cast hBv_ge_c.trans hBle
  set I₃ : IDMInstance := ⟨I₂.numNodes, shrinkHead d_v ds c, I₂.initAssets⟩
  have hI₃_wf : I₃.IsWellFormed := by
    refine ⟨hI₂_wf.1, fun d hd => ?_⟩
    rcases mem_shrinkHead hd with hds | ⟨hne, rfl⟩
    · exact hI₂_wf.2 d (List.mem_cons_of_mem _ hds)
    · have hlt : c < d_v.amount := lt_of_le_of_ne hcle_d hne.symm
      exact ⟨hdv_wf.1, hdv_wf.2.1, Nat.sub_pos_of_lt hlt, hdv_wf.2.2.2.1, hdv_wf.2.2.2.2⟩
  have hI₃_tree : ∀ d ∈ I₃.debts, d.creditor ≠ root ∧ d.debtor = parent d.creditor := by
    intro d hd
    rcases mem_shrinkHead hd with hds | ⟨_, rfl⟩
    · exact hI₂_tree d (List.mem_cons_of_mem _ hds)
    · exact hI₂_tree d_v (by simp [I₂])
  have hI₃_pot_lt : outTreePotential depth I₃.debts < P := by
    have h := outTreePotential_shrinkHead depth d_v ds hcle_d
    change outTreePotential depth (shrinkHead d_v ds c) + c * (depth d_v.debtor + 1) =
      outTreePotential depth I₂.debts at h
    rw [hI₂_pot] at h
    have : 0 < c * (depth d_v.debtor + 1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
    change outTreePotential depth (shrinkHead d_v ds c) < P
    omega
  let δ_v : ℕ → ℚ := fun τ => if τ = d_v.deadline then (c : ℚ) else 0
  have hδ_sum : ∀ t, ∑ τ ∈ Finset.Icc 1 t, δ_v τ =
      if d_v.deadline ≤ t then (c : ℚ) else 0 := by
    intro t; dsimp only [δ_v]; rw [Finset.sum_ite_eq']
    by_cases hle : d_v.deadline ≤ t
    · have hmem : d_v.deadline ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨by omega, hle⟩
      simp only [hmem, hle, ↓reduceIte]
    · have hnot : d_v.deadline ∉ Finset.Icc 1 t := by simp only [Finset.mem_Icc]; omega
      simp only [hnot, hle, ↓reduceIte]
  let B₃ : ℕ → ℚ := fun w => if w = v then B v - (c : ℚ) else B w
  have hB₃_valid : I₃.IsValidBailout .FP (b - c) B₃ := by
    refine ⟨fun w hw => ?_, ?_⟩
    · dsimp only [B₃]; split_ifs
      · linarith
      · exact hB.1 w hw
    · have hsum : ∑ w ∈ Finset.range I₂.numNodes, B₃ w =
          (∑ w ∈ Finset.range I₂.numNodes, B w) - (c : ℚ) := by
        have hmem : v ∈ Finset.range I₂.numNodes := Finset.mem_range.mpr hv_lt2
        rw [← Finset.add_sum_erase _ _ hmem]
        symm; rw [← Finset.add_sum_erase _ _ hmem]
        dsimp only [B₃]; simp only [↓reduceIte]
        have hrest' : ∑ w ∈ (Finset.range I₂.numNodes).erase v,
            (if w = v then B v - (c : ℚ) else B w) =
            ∑ w ∈ (Finset.range I₂.numNodes).erase v, B w :=
          Finset.sum_congr rfl fun w hw => by simp [(Finset.mem_erase.mp hw).1]
        rw [hrest']; ring
      change ∑ w ∈ Finset.range I₂.numNodes, B₃ w ≤ ((b - c : ℕ) : ℚ)
      rw [hsum, Nat.cast_sub hc_le_b]
      linarith [hB.2]
  have hσ0_at : ∀ τ, σ 0 τ = if τ = d_v.deadline then (d_v.amount : ℚ) else 0 := by
    intro τ
    by_cases ht : τ = d_v.deadline
    · subst ht
      have h0 := hcl.2.2.1 ⟨0, by simp [I₂]⟩
      simp only [I₂, Fin.getElem_fin, List.getElem_cons_zero, hdv_ex,
        Finset.Icc_self, Finset.sum_singleton] at h0
      simp only [↓reduceIte]; exact h0
    · simp only [ht, ↓reduceIte]
      exact hcl.2.1 ⟨0, by simp [I₂]⟩ τ (by
        simp only [I₂, Fin.getElem_fin, List.getElem_cons_zero]; omega)
  let σ₃ := shrinkSchedule d_v c σ δ_v
  have hbasic := shrinkSchedule_basic hcle_d (d := d_v) (ds := ds) (σ := σ) (δ := δ_v)
    hcl.1 hcl.2.1 hcl.2.2.1
    (fun t => by
      rw [hσ0_at t]; dsimp only [δ_v]; split_ifs
      · exact_mod_cast hcle_d
      · exact le_rfl)
    (fun t hout => by dsimp only [δ_v]; have hne : t ≠ d_v.deadline := (by omega); simp [hne])
    (by rw [hdv_ex, Finset.Icc_self, Finset.sum_singleton]; dsimp only [δ_v]; simp)
  have hI₃_fp : HasCleanPerfect I₃ .FP (b - c) := by
    refine ⟨B₃, σ₃, hB₃_valid, hbasic.1, hbasic.2.1, hbasic.2.2, fun w hw t => ?_⟩
    rw [cashWithBailout_eq_cum]
    have hinit_eq : I₃.initAsset w = I₂.initAsset w := rfl
    rw [hinit_eq]
    have hin_rel := sum_shrinkHead_paidBy d_v ds c σ δ_v (fun d => d.creditor = w) Iff.rfl
      (fun heq τ => by rw [hσ0_at τ]; dsimp only [δ_v]; rw [heq]) t
    have hout_rel := sum_shrinkHead_paidBy d_v ds c σ δ_v (fun d => d.debtor = w) Iff.rfl
      (fun heq τ => by rw [hσ0_at τ]; dsimp only [δ_v]; rw [heq]) t
    have horig := hcl.2.2.2 w hw t
    rw [cashWithBailout_eq_cum] at horig
    have hin_eq' : (∑ e : Fin I₃.debts.length,
        if I₃.debts[e].creditor = w then IDMInstance.paidBy σ₃ e.1 t else 0) =
        (∑ e : Fin I₂.debts.length,
          if I₂.debts[e].creditor = w then IDMInstance.paidBy σ e.1 t else 0) -
        (if d_v.creditor = w then if d_v.deadline ≤ t then (c : ℚ) else 0 else 0) := by
      rw [hδ_sum t] at hin_rel; dsimp only [I₃, I₂, σ₃] at hin_rel ⊢; linarith
    have hout_eq' : (∑ e : Fin I₃.debts.length,
        if I₃.debts[e].debtor = w then IDMInstance.paidBy σ₃ e.1 t else 0) =
        (∑ e : Fin I₂.debts.length,
          if I₂.debts[e].debtor = w then IDMInstance.paidBy σ e.1 t else 0) -
        (if d_v.debtor = w then if d_v.deadline ≤ t then (c : ℚ) else 0 else 0) := by
      rw [hδ_sum t] at hout_rel; dsimp only [I₃, I₂, σ₃] at hout_rel ⊢; linarith
    rw [hin_eq', hout_eq']
    by_cases hwv : w = v
    · subst w
      dsimp only [B₃]; simp only [↓reduceIte, hdv_deb, hdv_cred_ne]
      by_cases hle : d_v.deadline ≤ t
      · simp only [hle, ↓reduceIte]; linarith
      · simp only [hle, ↓reduceIte, sub_zero]
        have hout0 : (∑ e : Fin I₂.debts.length,
            if I₂.debts[e].debtor = v then IDMInstance.paidBy σ e.1 t else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => by
            split_ifs with hd
            · have hmin := hdv_min I₂.debts[e] (List.getElem_mem e.2) hd
              have hex := hI₂_out_ex I₂.debts[e] (List.getElem_mem e.2) hd
              exact paidBy_eq_zero_of_lt_start hcl e (by omega)
            · rfl
        have hin_nn : 0 ≤ ∑ e : Fin I₂.debts.length,
            if I₂.debts[e].creditor = v then IDMInstance.paidBy σ e.1 t else 0 :=
          Finset.sum_nonneg fun e _ => by
            split_ifs
            · exact Finset.sum_nonneg fun τ _ => hcl.1 e τ
            · exact le_rfl
        have hInn : (0 : ℚ) ≤ (I₂.initAsset v : ℚ) := Nat.cast_nonneg _
        linarith
    · dsimp only [B₃]; simp only [hwv, ↓reduceIte]
      by_cases hwc : d_v.creditor = w
      · subst w
        have hout0 : (∑ e : Fin I₂.debts.length,
            if I₂.debts[e].debtor = d_v.creditor then IDMInstance.paidBy σ e.1 t else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => by
            have hne := hI₂_leaf d_v (by simp [I₂]) hdv_deb
              I₂.debts[e] (List.getElem_mem e.2)
            simp only [hne, ↓reduceIte]
        have hin_nn : 0 ≤ ∑ e : Fin I₃.debts.length,
            if I₃.debts[e].creditor = d_v.creditor then IDMInstance.paidBy σ₃ e.1 t else 0 :=
          Finset.sum_nonneg fun e _ => by
            split_ifs
            · exact Finset.sum_nonneg fun τ _ => hbasic.1 e τ
            · exact le_rfl
        rw [← hin_eq']
        have hBnn := hB.nonneg hw
        have hInn : (0 : ℚ) ≤ (I₂.initAsset d_v.creditor : ℚ) := Nat.cast_nonneg _
        have hne_deb : d_v.debtor ≠ d_v.creditor := by rw [hdv_deb]; exact hdv_cred_ne.symm
        simp only [hne_deb, ↓reduceIte, sub_zero, hout0]; linarith
      · have hne_deb : d_v.debtor ≠ w := by rw [hdv_deb]; exact Ne.symm hwv
        simp only [hwc, hne_deb, ↓reduceIte, sub_zero]; linarith
  have hI₃_pp : HasCleanPerfect I₃ .PP (b - c) :=
    ih (outTreePotential depth I₃.debts) hI₃_pot_lt I₃ root parent depth (b - c)
      hI₃_wf hroot hdep0 hpar hI₃_tree rfl hI₃_fp
  rcases hI₃_pp with ⟨B', σ₃', hB', hcl₃'⟩
  let B₂' : ℕ → ℚ := fun w => if w = v then B' v + (c : ℚ) else B' w
  have hB₂'_valid : I₂.IsValidBailout .PP b B₂' := by
    refine ⟨fun w hw => ?_, ?_⟩
    · dsimp only [B₂']; split_ifs
      · obtain ⟨k, hk⟩ := hB'.1 v hv_lt2; exact ⟨k + c, by push_cast; rw [hk]⟩
      · exact hB'.1 w hw
    · have hsum : ∑ w ∈ Finset.range I₂.numNodes, B₂' w =
          (∑ w ∈ Finset.range I₂.numNodes, B' w) + (c : ℚ) := by
        have hmem : v ∈ Finset.range I₂.numNodes := Finset.mem_range.mpr hv_lt2
        rw [← Finset.add_sum_erase _ _ hmem]
        symm; rw [← Finset.add_sum_erase _ _ hmem]
        dsimp only [B₂']; simp only [↓reduceIte]
        have hrest : ∑ w ∈ (Finset.range I₂.numNodes).erase v,
            (if w = v then B' v + (c : ℚ) else B' w) =
            ∑ w ∈ (Finset.range I₂.numNodes).erase v, B' w :=
          Finset.sum_congr rfl fun w hw => by simp [(Finset.mem_erase.mp hw).1]
        rw [hrest]; ring
      rw [hsum]
      have hle' := hB'.2
      change ∑ w ∈ Finset.range I₂.numNodes, B' w ≤ ((b - c : ℕ) : ℚ) at hle'
      rw [Nat.cast_sub hc_le_b] at hle'
      linarith
  let σ₂' := unshrinkSchedule d_v c σ₃' δ_v
  have hbasic' := unshrinkSchedule_basic_pp hcle_d (d := d_v) (ds := ds) (σ' := σ₃') (δ := δ_v)
    hcl₃'.1 hcl₃'.2.1 hcl₃'.2.2.1
    (fun t => by dsimp only [δ_v]; split_ifs <;> [exact ⟨c, rfl⟩; exact ⟨0, by simp⟩])
    (fun t hout => by dsimp only [δ_v]; have hne : t ≠ d_v.deadline := (by omega); simp [hne])
    (by rw [hdv_ex, Finset.Icc_self, Finset.sum_singleton]; dsimp only [δ_v]; simp)
  refine ⟨B₂', σ₂', hB₂'_valid, hbasic'.1, hbasic'.2.1, hbasic'.2.2, fun w hw t => ?_⟩
  rw [cashWithBailout_eq_cum]
  have hin_rel :=
    sum_unshrinkHead_paidBy d_v ds c σ₃' δ_v (fun d => d.creditor = w) Iff.rfl t
  have hout_rel :=
    sum_unshrinkHead_paidBy d_v ds c σ₃' δ_v (fun d => d.debtor = w) Iff.rfl t
  rw [hδ_sum t] at hin_rel hout_rel
  have horig := hcl₃'.2.2.2 w hw t
  rw [cashWithBailout_eq_cum] at horig
  change 0 ≤ (I₂.initAsset w : ℚ) + B' w +
    (∑ e : Fin (shrinkHead d_v ds c).length,
      if (shrinkHead d_v ds c)[e].creditor = w then IDMInstance.paidBy σ₃' e.1 t else 0) -
    (∑ e : Fin (shrinkHead d_v ds c).length,
      if (shrinkHead d_v ds c)[e].debtor = w then IDMInstance.paidBy σ₃' e.1 t else 0) at horig
  change 0 ≤ (I₂.initAsset w : ℚ) + B₂' w +
    (∑ e : Fin (d_v :: ds).length,
      if (d_v :: ds)[e].creditor = w then IDMInstance.paidBy σ₂' e.1 t else 0) -
    (∑ e : Fin (d_v :: ds).length,
      if (d_v :: ds)[e].debtor = w then IDMInstance.paidBy σ₂' e.1 t else 0)
  rw [hin_rel, hout_rel]
  by_cases hwv : w = v
  · subst w
    dsimp only [B₂']; simp only [↓reduceIte, hdv_deb, hdv_cred_ne]
    split_ifs <;> linarith [show (0 : ℚ) ≤ (c : ℚ) from Nat.cast_nonneg c]
  · dsimp only [B₂']; simp only [hwv, ↓reduceIte]
    have hne_deb : d_v.debtor ≠ w := by rw [hdv_deb]; exact Ne.symm hwv
    simp only [hne_deb, ↓reduceIte, add_zero]
    split_ifs <;> linarith [show (0 : ℚ) ≤ (c : ℚ) from Nat.cast_nonneg c]

end Papers.arxiv_2403_02198
