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

public import Papers.arxiv_2403_02198.OutTreeIntegralityCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrality of Bailout Minimization on Rooted Out-Trees (Theorem 11 Support)

This module proves that on every rooted out-tree (`IDMInstance.IsOutTree`), `BailoutMinimization`
in the Partial-Payment (`PP`, integer) variant coincides with `BailoutMinimization` in the
Fractional-Payment (`FP`, rational) variant:

  `bailoutMinimization_pp_iff_fp_of_isOutTree :`
  `  I.IsOutTree → ((I, b) ∈ BailoutMinimization .PP ↔ (I, b) ∈ BailoutMinimization .FP)`.

Combined with Theorem 9 (`BailoutMinimization .FP ∈ P`) in `PolyTimeAlgs.lean`, this yields
Theorem 11 (`thm:ptime out-tree`) unconditionally under standard Lean axioms.
-/

namespace Papers.arxiv_2403_02198

open Finset

private lemma sum_fin_cons {α : Type*} [AddCommMonoid α] {d : Debt} {l : List Debt}
    (f : Fin (d :: l).length → α) :
    (∑ e : Fin (d :: l).length, f e) = f ⟨0, by simp⟩ + ∑ e : Fin l.length, f e.succ :=
  Fin.sum_univ_succ f

private def shiftEquiv {a b : ℕ} (e : Fin a ≃ Fin b) : Fin (a + 1) ≃ Fin (b + 1) :=
  (finSuccEquiv a).trans ((Equiv.optionCongr e).trans (finSuccEquiv b).symm)

private lemma shiftEquiv_zero {a b : ℕ} (e : Fin a ≃ Fin b) : shiftEquiv e 0 = 0 := by
  simp [shiftEquiv]

private lemma shiftEquiv_succ {a b : ℕ} (e : Fin a ≃ Fin b) (i : Fin a) :
    shiftEquiv e i.succ = (e i).succ := by
  simp [shiftEquiv]

/-- Forward half of Case 3b: given a clean `.FP` schedule `σ₁` on
`I₃ = ⟨n, d_v :: d_u :: ds', A⟩` with `paidBy σ₁ 1 t_new ≥ c`, build the lower-potential out-tree
`I₄` bypassing `v` via fresh leaf `w' = n` and show `HasCleanPerfect I₄ .FP b`. -/
private lemma outTree_step3_forward
    {P n : ℕ} {d_v d_u : Debt} {ds' : List Debt} {A : List ℕ}
    {root : ℕ} {parent depth : ℕ → ℕ} {b u v : ℕ}
    {B : ℕ → ℚ} {σ₁ : Schedule}
    {curI₃ : IDMInstance} (hI₃_eq : curI₃ = ⟨n, d_v :: d_u :: ds', A⟩)
    (hI₃_wf : curI₃.IsWellFormed) (hroot : root < n) (hdep0 : depth root = 0)
    (hpar : ∀ w < n, w ≠ root → parent w < n ∧ depth (parent w) + 1 = depth w)
    (hI₃_tree : ∀ d ∈ curI₃.debts, d.creditor ≠ root ∧ d.debtor = parent d.creditor)
    (hI₃_pot : outTreePotential depth curI₃.debts = P)
    (hu_lt : u < n) (hdep_uv : depth u + 1 = depth v) (huv : u ≠ v)
    (hdv_deb : d_v.debtor = v)
    (hdv_wf : d_v.debtor < n ∧ d_v.creditor < n ∧
      1 ≤ d_v.amount ∧ 1 ≤ d_v.start ∧ d_v.start ≤ d_v.deadline)
    (hdv_ex : d_v.start = d_v.deadline)
    (hdv_cred_ne : d_v.creditor ≠ v)
    (hI₃_out_ex : ∀ d ∈ curI₃.debts, d.debtor = v → d.start = d.deadline)
    (hI₃_dv_min : ∀ d ∈ curI₃.debts, d.debtor = v → d_v.deadline ≤ d.deadline)
    (hI₃_leaf : ∀ d ∈ curI₃.debts, d.debtor = v → ∀ d' ∈ curI₃.debts, d'.debtor ≠ d.creditor)
    (hdu_cred : d_u.creditor = v) (hdu_st : d_u.start ≤ d_v.deadline)
    (hdu_deb : d_u.debtor = u)
    (hdu_wf : d_u.debtor < n ∧ d_u.creditor < n ∧
      1 ≤ d_u.amount ∧ 1 ≤ d_u.start ∧ d_u.start ≤ d_u.deadline)
    (hB_valid : curI₃.IsValidBailout .FP b B)
    (hcl₁ : IsCleanPerfect curI₃ .FP B σ₁)
    (hpaid1_ge : ((min d_u.amount d_v.amount : ℕ) : ℚ) ≤
      IDMInstance.paidBy σ₁ 1 (min d_u.deadline d_v.deadline)) :
    let c := min d_u.amount d_v.amount
    let t_new := min d_u.deadline d_v.deadline
    let d_new : Debt := ⟨u, n, c, d_u.start, t_new⟩
    let ds_u := shrinkHead d_u ds' c
    let ds_vu := shrinkHead d_v ds_u c
    let I₄ : IDMInstance := ⟨n + 1, d_new :: ds_vu, (List.range n).map curI₃.initAsset ++ [0]⟩
    let parent' : ℕ → ℕ := fun w => if w = n then u else parent w
    let depth' : ℕ → ℕ := fun w => if w = n then depth u + 1 else depth w
    I₄.IsWellFormed ∧
      (∀ w < I₄.numNodes, I₄.initAsset w = if w = n then 0 else curI₃.initAsset w) ∧
      depth' root = 0 ∧
      (∀ w < I₄.numNodes, w ≠ root →
        parent' w < I₄.numNodes ∧ depth' (parent' w) + 1 = depth' w) ∧
      (∀ d ∈ I₄.debts, d.creditor ≠ root ∧ d.debtor = parent' d.creditor) ∧
      outTreePotential depth' I₄.debts < P ∧
      HasCleanPerfect I₄ .FP b := by
  subst hI₃_eq
  set curI₃ : IDMInstance := ⟨n, d_v :: d_u :: ds', A⟩
  have hnum : curI₃.numNodes = n := rfl
  intro c t_new d_new ds_u ds_vu I₄ parent' depth'
  have hc1 : 1 ≤ c := by omega
  have hcle_du : c ≤ d_u.amount := min_le_left _ _
  have hcle_dv : c ≤ d_v.amount := min_le_right _ _
  have hst_tnew : d_u.start ≤ t_new := le_min hdu_wf.2.2.2.2 hdu_st
  have hI₄_init : ∀ w < I₄.numNodes, I₄.initAsset w = if w = n then 0 else curI₃.initAsset w := by
    intro w hw
    dsimp only [I₄] at hw
    change ((List.range n).map curI₃.initAsset ++ [0]).getD w 0 =
      if w = n then 0 else curI₃.initAsset w
    by_cases hww : w = n
    · subst w
      simp [List.getD_eq_getElem?_getD]
    · have hwlt : w < n := by omega
      simp [hww, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (show w < ((List.range n).map curI₃.initAsset).length by
          simp [hwlt]), hwlt]
  have hI₄_wf : I₄.IsWellFormed := by
    refine ⟨by simp [I₄], fun d hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hvu
    · refine ⟨by dsimp only [I₄, d_new]; omega, by dsimp only [I₄, d_new]; omega, hc1,
        hdu_wf.2.2.2.1, hst_tnew⟩
    · rcases mem_shrinkHead hvu with hu_mem | ⟨hne, rfl⟩
      · rcases mem_shrinkHead hu_mem with hds' | ⟨hne', rfl⟩
        · have h := hI₃_wf.2 d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hds'))
          exact ⟨by dsimp only [I₄]; omega, by dsimp only [I₄]; omega, h.2.2⟩
        · have hlt : c < d_u.amount := lt_of_le_of_ne hcle_du hne'.symm
          exact ⟨by dsimp only [I₄]; omega, by dsimp only [I₄]; omega, Nat.sub_pos_of_lt hlt,
            hdu_wf.2.2.2.1, hdu_wf.2.2.2.2⟩
      · have hlt : c < d_v.amount := lt_of_le_of_ne hcle_dv hne.symm
        exact ⟨by dsimp only [I₄]; omega, by dsimp only [I₄]; omega, Nat.sub_pos_of_lt hlt,
          hdv_wf.2.2.2.1, hdv_wf.2.2.2.2⟩
  have hI₄_tree : ∀ d ∈ I₄.debts, d.creditor ≠ root ∧ d.debtor = parent' d.creditor := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hvu
    · exact ⟨by dsimp only [d_new]; omega, by dsimp only [d_new, parent']; simp⟩
    · rcases mem_shrinkHead hvu with hu_mem | ⟨_, rfl⟩
      · rcases mem_shrinkHead hu_mem with hds' | ⟨_, rfl⟩
        · have hmem3 : d ∈ curI₃.debts := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hds')
          have hlt := (hI₃_wf.2 d hmem3).2.1
          have ht := hI₃_tree d hmem3
          exact ⟨ht.1, by dsimp only [parent']; simp [show d.creditor ≠ n by omega, ht.2]⟩
        · have hne : d_u.creditor ≠ n := by omega
          have ht := hI₃_tree d_u (by simp [curI₃])
          exact ⟨ht.1, by dsimp only [parent']; simp [hne, ht.2]⟩
      · have hne : d_v.creditor ≠ n := by omega
        have ht := hI₃_tree d_v (by simp [curI₃])
        exact ⟨ht.1, by dsimp only [parent']; simp [hne, ht.2]⟩
  have hI₄_par : ∀ w < I₄.numNodes, w ≠ root →
      parent' w < I₄.numNodes ∧ depth' (parent' w) + 1 = depth' w := by
    intro w hw hne
    by_cases hww : w = n
    · subst w
      have hu_ne : u ≠ n := by omega
      refine ⟨by dsimp only [parent', I₄]; simp; omega, ?_⟩
      dsimp only [parent', depth']; simp [hu_ne]
    · have hw3 : w < n := by dsimp only [I₄] at hw; omega
      have hp := hpar w hw3 hne
      have hp_ne : parent w ≠ n := by omega
      refine ⟨by dsimp only [parent', I₄]; simp [hww]; omega, ?_⟩
      dsimp only [parent', depth']; simp [hww, hp_ne, hp.2]
  have hdep'_root : depth' root = 0 := by
    have hne : root ≠ n := by omega
    dsimp only [depth']; simp [hne, hdep0]
  have hI₄_pot_lt : outTreePotential depth' I₄.debts < P := by
    have hdepth'_old : ∀ d ∈ curI₃.debts, depth' d.debtor = depth d.debtor := by
      intro d hd
      have hlt := (hI₃_wf.2 d hd).1
      dsimp only [depth']; simp [show d.debtor ≠ n by omega]
    have hpot_ds_u : outTreePotential depth' ds_u + c * (depth u + 1) =
        outTreePotential depth' (d_u :: ds') := by
      have h := outTreePotential_shrinkHead depth' d_u ds' hcle_du
      have hdu_dep : depth' d_u.debtor = depth u := by
        rw [hdepth'_old d_u (by simp [curI₃]), hdu_deb]
      rwa [hdu_dep] at h
    have hpot_ds_vu : outTreePotential depth' ds_vu + c * (depth v + 1) =
        outTreePotential depth' (d_v :: ds_u) := by
      have h := outTreePotential_shrinkHead depth' d_v ds_u hcle_dv
      have hdv_dep : depth' d_v.debtor = depth v := by
        rw [hdepth'_old d_v (by simp [curI₃]), hdv_deb]
      rwa [hdv_dep] at h
    have hpot_I₄ : outTreePotential depth' I₄.debts =
        c * (depth u + 1) + outTreePotential depth' ds_vu := by
      dsimp only [I₄, outTreePotential_eq, List.map_cons, List.sum_cons, d_new]
      have hu_ne : u ≠ n := by omega
      dsimp only [depth']; simp [hu_ne]
    have hpot_I₃ : outTreePotential depth' curI₃.debts = P := by
      rw [← hI₃_pot]
      dsimp only [outTreePotential_eq]
      congr 1
      exact List.map_congr_left fun d hd => by rw [hdepth'_old d hd]
    have hpot_3_split : outTreePotential depth' (d_v :: ds_u) + c * (depth u + 1) =
        outTreePotential depth' curI₃.debts := by
      change outTreePotential depth' (d_v :: ds_u) + c * (depth u + 1) =
        outTreePotential depth' (d_v :: d_u :: ds')
      dsimp only [outTreePotential_eq] at hpot_ds_u ⊢
      simp only [List.map_cons, List.sum_cons] at hpot_ds_u ⊢
      omega
    have hpos : 0 < c * (depth v + 1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
    omega
  -- Forward `.FP` construction on `I₄` from `(B, σ₁)`.
  set X : ℚ := IDMInstance.paidBy σ₁ 1 t_new
  have hX_ge : (c : ℚ) ≤ X := hpaid1_ge
  have hX_pos : 0 < X := (show (0 : ℚ) < (c : ℚ) by exact_mod_cast hc1).trans_le hX_ge
  let δ_u : ℕ → ℚ := fun τ => if τ ≤ t_new then ((c : ℚ) / X) * σ₁ 1 τ else 0
  let δ_v : ℕ → ℚ := fun τ => if τ = d_v.deadline then (c : ℚ) else 0
  have hδv_sum : ∀ t, ∑ τ ∈ Finset.Icc 1 t, δ_v τ =
      if d_v.deadline ≤ t then (c : ℚ) else 0 := by
    intro t; dsimp only [δ_v]; rw [Finset.sum_ite_eq']
    by_cases hle : d_v.deadline ≤ t
    · have hmem : d_v.deadline ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨by omega, hle⟩
      simp only [hmem, hle, ↓reduceIte]
    · have hnot : d_v.deadline ∉ Finset.Icc 1 t := by simp only [Finset.mem_Icc]; omega
      simp only [hnot, hle, ↓reduceIte]
  have hδu_nn : ∀ τ, 0 ≤ δ_u τ := fun τ => by
    dsimp only [δ_u]; split_ifs
    · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hX_pos.le) (hcl₁.1 ⟨1, by simp [curI₃]⟩ τ)
    · exact le_rfl
  have hδu_le : ∀ τ, δ_u τ ≤ σ₁ 1 τ := fun τ => by
    dsimp only [δ_u]; split_ifs
    · have hle1 : (c : ℚ) / X ≤ 1 := (div_le_one hX_pos).mpr hX_ge
      have hnn := hcl₁.1 ⟨1, by simp [curI₃]⟩ τ
      nlinarith
    · exact hcl₁.1 ⟨1, by simp [curI₃]⟩ τ
  have hδu_supp : ∀ τ, (τ < d_u.start ∨ t_new < τ) → δ_u τ = 0 := fun τ hout => by
    dsimp only [δ_u]; split_ifs with hle
    · have hlt : τ < d_u.start := by omega
      have h0 := hcl₁.2.1 ⟨1, by simp [curI₃]⟩ τ (by
        simp only [curI₃, Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero]
        exact Or.inl hlt)
      rw [h0, mul_zero]
    · rfl
  have hδu_tot_tnew : ∑ τ ∈ Finset.Icc d_u.start t_new, δ_u τ = (c : ℚ) := by
    have hterm : ∀ τ ∈ Finset.Icc d_u.start t_new,
        δ_u τ = ((c : ℚ) / X) * σ₁ 1 τ := fun τ hτ => by
      dsimp only [δ_u]; simp [(Finset.mem_Icc.mp hτ).2]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hX_eq : ∑ τ ∈ Finset.Icc d_u.start t_new, σ₁ 1 τ = X := by
      dsimp only [X, IDMInstance.paidBy_eq]
      refine Finset.sum_subset (fun τ hτ => by
          simp only [Finset.mem_Icc] at hτ ⊢; exact ⟨by omega, hτ.2⟩)
        (fun τ hτ hnot => by
          simp only [Finset.mem_Icc, not_and_or, not_le] at hτ hnot
          exact hcl₁.2.1 ⟨1, by simp [curI₃]⟩ τ (by
            simp only [curI₃, Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero]
            exact Or.inl (by omega)))
    rw [hX_eq, div_mul_cancel₀ _ hX_pos.ne']
  have hδu_tot_dl : ∑ τ ∈ Finset.Icc d_u.start d_u.deadline, δ_u τ = (c : ℚ) := by
    rw [← hδu_tot_tnew]
    symm
    refine Finset.sum_subset (fun τ hτ => by
        simp only [Finset.mem_Icc] at hτ ⊢; exact ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩)
      (fun τ hτ hnot => by
        simp only [Finset.mem_Icc] at hτ hnot
        exact hδu_supp τ (Or.inr (by omega)))
  have hδu_paid_ge : ∀ t, t_new ≤ t → ∑ τ ∈ Finset.Icc 1 t, δ_u τ = (c : ℚ) := by
    intro t ht
    rw [← hδu_tot_tnew]
    symm
    refine Finset.sum_subset (fun τ hτ => by
        simp only [Finset.mem_Icc] at hτ ⊢; exact ⟨by omega, hτ.2.trans ht⟩)
      (fun τ hτ hnot => by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hτ hnot
        exact hδu_supp τ (by omega))
  have hδu_full : d_u.amount = c → ∀ τ, δ_u τ = σ₁ 1 τ := by
    intro heq τ
    by_cases hin : d_u.start ≤ τ ∧ τ ≤ d_u.deadline
    · have hdiff_sum : ∑ s ∈ Finset.Icc d_u.start d_u.deadline, (σ₁ 1 s - δ_u s) = 0 := by
        rw [Finset.sum_sub_distrib, hδu_tot_dl]
        have h1 := hcl₁.2.2.1 ⟨1, by simp [curI₃]⟩
        simp only [curI₃, Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero] at h1
        rw [h1, heq, sub_self]
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => by linarith [hδu_le s])).mp
        hdiff_sum τ (Finset.mem_Icc.mpr hin)
      linarith
    · have hout : τ < d_u.start ∨ d_u.deadline < τ := by omega
      have h1 := hcl₁.2.1 ⟨1, by simp [curI₃]⟩ τ (by
        simp only [curI₃, Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero]
        exact hout)
      have h2 : δ_u τ = 0 := hδu_supp τ (by
        rcases hout with hlt | hgt
        · exact Or.inl hlt
        · exact Or.inr (by have : t_new ≤ d_u.deadline := min_le_left _ _; omega))
      rw [h1, h2]
  have hσ1_0_at : ∀ τ, σ₁ 0 τ = if τ = d_v.deadline then (d_v.amount : ℚ) else 0 := by
    intro τ
    by_cases ht : τ = d_v.deadline
    · subst ht
      have h0 := hcl₁.2.2.1 ⟨0, by simp [curI₃]⟩
      simp only [curI₃, Fin.getElem_fin, List.getElem_cons_zero, hdv_ex,
        Finset.Icc_self, Finset.sum_singleton] at h0
      simp only [↓reduceIte]; exact h0
    · simp only [ht, ↓reduceIte]
      exact hcl₁.2.1 ⟨0, by simp [curI₃]⟩ τ (by
        simp only [curI₃, Fin.getElem_fin, List.getElem_cons_zero]; omega)
  let σ_u := shrinkSchedule d_u c (fun e t => σ₁ (e + 1) t) δ_u
  let σ_pre : Schedule := fun e t => if e = 0 then σ₁ 0 t else σ_u (e - 1) t
  let σ_vu := shrinkSchedule d_v c σ_pre δ_v
  let σ₄ : Schedule := fun e t => if e = 0 then δ_u t else σ_vu (e - 1) t
  have hbu := shrinkSchedule_basic hcle_du (d := d_u) (ds := ds')
    (σ := fun e t => σ₁ (e + 1) t) (δ := δ_u)
    (fun e t => hcl₁.1 e.succ t)
    (fun e t hout => hcl₁.2.1 e.succ t hout)
    (fun e => hcl₁.2.2.1 e.succ)
    hδu_le
    (fun t hout => hδu_supp t (by
      rcases hout with hlt | hgt
      · exact Or.inl hlt
      · exact Or.inr (by have : t_new ≤ d_u.deadline := min_le_left _ _; omega)))
    hδu_tot_dl
  have hbvu := shrinkSchedule_basic hcle_dv (d := d_v) (ds := ds_u) (σ := σ_pre) (δ := δ_v)
    (fun e t => by
      rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
      · dsimp only [σ_pre]; simp only [Fin.val_zero, ↓reduceIte]
        exact hcl₁.1 ⟨0, by simp [curI₃]⟩ t
      · dsimp only [σ_pre]; simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel]; exact hbu.1 i t)
    (fun e t hout => by
      rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
      · dsimp only [σ_pre]; simp only [Fin.val_zero, ↓reduceIte]
        exact hcl₁.2.1 ⟨0, by simp [curI₃]⟩ t hout
      · dsimp only [σ_pre]; simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel]; exact hbu.2.1 i t hout)
    (fun e => by
      rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
      · have h0 := hcl₁.2.2.1 ⟨0, by simp [curI₃]⟩
        simpa [σ_pre, curI₃] using h0
      · have hi := hbu.2.2 i
        simpa [σ_pre] using hi)
    (fun t => by
      dsimp only [σ_pre, δ_v]; simp only [↓reduceIte]; rw [hσ1_0_at t]
      split_ifs <;> [exact_mod_cast hcle_dv; exact le_rfl])
    (fun t hout => by dsimp only [δ_v]; have hne : t ≠ d_v.deadline := (by omega); simp [hne])
    (by rw [hdv_ex, Finset.Icc_self, Finset.sum_singleton]; dsimp only [δ_v]; simp)
  let B₄ : ℕ → ℚ := fun w => if w = n then 0 else B w
  have hB₄_valid : I₄.IsValidBailout .FP b B₄ := by
    refine ⟨fun w hw => ?_, ?_⟩
    · dsimp only [B₄]; split_ifs
      · exact le_rfl
      · exact hB_valid.1 w (by dsimp only [I₄] at hw; omega)
    · change ∑ w ∈ Finset.range (n + 1), B₄ w ≤ (b : ℚ)
      rw [Finset.sum_range_succ]
      have hlast : B₄ n = 0 := by dsimp only [B₄]; simp
      have hrest : ∑ w ∈ Finset.range n, B₄ w = ∑ w ∈ Finset.range n, B w :=
        Finset.sum_congr rfl fun w hw => by
          dsimp only [B₄]; simp [show w ≠ n by have := Finset.mem_range.mp hw; omega]
      rw [hlast, add_zero, hrest]; exact hB_valid.2
  have hsum_I₄ : ∀ (Q : Debt → Prop) [DecidablePred Q]
      (hQu : Q ⟨d_u.debtor, d_u.creditor, d_u.amount - c, d_u.start, d_u.deadline⟩ ↔ Q d_u)
      (hQv : Q ⟨d_v.debtor, d_v.creditor, d_v.amount - c, d_v.start, d_v.deadline⟩ ↔ Q d_v)
      (t : ℕ),
      (∑ e : Fin I₄.debts.length,
        if Q I₄.debts[e] then IDMInstance.paidBy σ₄ e.1 t else 0) +
      (if Q d_v then if d_v.deadline ≤ t then (c : ℚ) else 0 else 0) +
      (if Q d_u then ∑ τ ∈ Finset.Icc 1 t, δ_u τ else 0) =
      (∑ e : Fin curI₃.debts.length,
        if Q curI₃.debts[e] then IDMInstance.paidBy σ₁ e.1 t else 0) +
      (if Q d_new then ∑ τ ∈ Finset.Icc 1 t, δ_u τ else 0) := by
    intro Q _ hQu hQv t
    have h1 := sum_shrinkHead_paidBy d_v ds_u c σ_pre δ_v Q hQv
      (fun heq τ => by dsimp only [σ_pre, δ_v]; simp only [↓reduceIte]; rw [hσ1_0_at τ, heq]) t
    have h2 := sum_shrinkHead_paidBy d_u ds' c (fun e t => σ₁ (e + 1) t) δ_u Q hQu hδu_full t
    rw [hδv_sum t] at h1
    have hσ₄_split : (∑ e : Fin I₄.debts.length,
        if Q I₄.debts[e] then IDMInstance.paidBy σ₄ e.1 t else 0) =
        (if Q d_new then ∑ τ ∈ Finset.Icc 1 t, δ_u τ else 0) +
        ∑ e : Fin ds_vu.length,
          if Q ds_vu[e] then IDMInstance.paidBy σ_vu e.1 t else 0 := by
      dsimp only [I₄]
      rw [sum_fin_cons]
      simp only [Fin.getElem_fin, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      congr 1
    have hpre_split : (∑ e : Fin (d_v :: ds_u).length,
        if Q (d_v :: ds_u)[e] then IDMInstance.paidBy σ_pre e.1 t else 0) =
        (if Q d_v then IDMInstance.paidBy σ₁ 0 t else 0) +
        ∑ e : Fin ds_u.length, if Q ds_u[e] then IDMInstance.paidBy σ_u e.1 t else 0 := by
      rw [sum_fin_cons]
      simp only [Fin.getElem_fin, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      congr 1
    have h3_split : (∑ e : Fin curI₃.debts.length,
        if Q curI₃.debts[e] then IDMInstance.paidBy σ₁ e.1 t else 0) =
        (if Q d_v then IDMInstance.paidBy σ₁ 0 t else 0) +
        ∑ e : Fin (d_u :: ds').length,
          if Q (d_u :: ds')[e] then
            IDMInstance.paidBy (fun k s => σ₁ (k + 1) s) e.1 t else 0 := by
      dsimp only [curI₃]
      rw [sum_fin_cons]
      simp only [Fin.getElem_fin, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      rfl
    rw [hσ₄_split, h3_split]
    linarith [h1, h2, hpre_split]
  have hI₄_fp : HasCleanPerfect I₄ .FP b := by
    refine ⟨B₄, σ₄, hB₄_valid, ?_, ?_, ?_, ?_⟩
    · intro e t
      rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
      · dsimp only [σ₄]; simp only [Fin.val_zero, ↓reduceIte]; exact hδu_nn t
      · dsimp only [σ₄]; simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel]; exact hbvu.1 i t
    · intro e t hout
      rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
      · dsimp only [σ₄]; simp only [Fin.val_zero, ↓reduceIte]
        exact hδu_supp t hout
      · dsimp only [σ₄]; simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel]; exact hbvu.2.1 i t hout
    · intro e
      rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
      · simpa [I₄, σ₄, d_new] using hδu_tot_tnew
      · simpa [I₄, σ₄] using hbvu.2.2 i
    · intro w hw t
      rw [cashWithBailout_eq_cum, hI₄_init w hw]
      have hin := hsum_I₄ (fun d => d.creditor = w) Iff.rfl Iff.rfl t
      have hout := hsum_I₄ (fun d => d.debtor = w) Iff.rfl Iff.rfl t
      by_cases hww : w = n
      · subst w
        have hout0 : (∑ e : Fin I₄.debts.length,
            if I₄.debts[e].debtor = n then IDMInstance.paidBy σ₄ e.1 t else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => by
            have hne : I₄.debts[e].debtor ≠ n := by
              rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
              · dsimp only [I₄, d_new]; simp; omega
              · rcases mem_shrinkHead (List.getElem_mem i.2) with hu_mem | ⟨_, heq⟩
                · rcases mem_shrinkHead hu_mem with hds' | ⟨_, heq'⟩
                  · have h := (hI₃_wf.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hds'))).1
                    dsimp only [I₄] at h ⊢; simp; omega
                  · dsimp only [I₄] at heq' ⊢; simp [heq']; omega
                · dsimp only [I₄] at heq ⊢; simp [heq]; omega
            simp only [hne, ↓reduceIte]
        have hin_nn : 0 ≤ ∑ e : Fin I₄.debts.length,
            if I₄.debts[e].creditor = n then IDMInstance.paidBy σ₄ e.1 t else 0 :=
          Finset.sum_nonneg fun e _ => by
            split_ifs
            · exact Finset.sum_nonneg fun τ _ => by
                rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
                · dsimp only [σ₄]; simp only [Fin.val_zero, ↓reduceIte]; exact hδu_nn τ
                · dsimp only [σ₄]; simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
                    Nat.add_sub_cancel]; exact hbvu.1 i τ
            · exact le_rfl
        dsimp only [B₄]; simp only [↓reduceIte, hout0]; linarith
      · have hw3 : w < n := by dsimp only [I₄] at hw; omega
        have horig := hcl₁.2.2.2 w hw3 t
        rw [cashWithBailout_eq_cum] at horig
        dsimp only [B₄]; simp only [hww, ↓reduceIte]
        have hdn_c : d_new.creditor ≠ w := fun h => hww h.symm
        simp only [hdn_c, ↓reduceIte, add_zero] at hin
        by_cases hwv : w = v
        · subst w
          have hne_u : d_u.debtor ≠ v := by rw [hdu_deb]; exact huv
          have hdn_d : d_new.debtor ≠ v := huv
          simp only [hdv_cred_ne, hdu_cred, ↓reduceIte, add_zero] at hin
          simp only [hdv_deb, hne_u, hdn_d, ↓reduceIte, add_zero] at hout
          by_cases hle : d_v.deadline ≤ t
          · have htnew_le : t_new ≤ t := (min_le_right _ _).trans hle
            rw [hδu_paid_ge t htnew_le] at hin
            simp only [hle, ↓reduceIte] at hout
            linarith
          · simp only [hle, ↓reduceIte, add_zero] at hout
            have hout0 : (∑ e : Fin curI₃.debts.length,
                if curI₃.debts[e].debtor = v then IDMInstance.paidBy σ₁ e.1 t else 0) = 0 :=
              Finset.sum_eq_zero fun e _ => by
                split_ifs with hd
                · have hmin := hI₃_dv_min curI₃.debts[e] (List.getElem_mem e.2) hd
                  have hex := hI₃_out_ex curI₃.debts[e] (List.getElem_mem e.2) hd
                  exact paidBy_eq_zero_of_lt_start hcl₁ e (by omega)
                · rfl
            have hin_nn : 0 ≤ ∑ e : Fin I₄.debts.length,
                if I₄.debts[e].creditor = v then IDMInstance.paidBy σ₄ e.1 t else 0 :=
              Finset.sum_nonneg fun e _ => by
                split_ifs
                · exact Finset.sum_nonneg fun τ _ => by
                    rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
                    · dsimp only [σ₄]; simp only [Fin.val_zero, ↓reduceIte]; exact hδu_nn τ
                    · dsimp only [σ₄]; simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
                        Nat.add_sub_cancel]; exact hbvu.1 i τ
                · exact le_rfl
            have hBnn := hB_valid.nonneg hw3
            have hInn : (0 : ℚ) ≤ (curI₃.initAsset v : ℚ) := Nat.cast_nonneg _
            linarith
        · by_cases hwu : w = u
          · subst w
            have hdv_c : d_v.creditor ≠ u := fun h => by
              have hdep := (hpar d_v.creditor hdv_wf.2.1 (hI₃_tree d_v (by simp [curI₃])).1).2
              have hpc : parent d_v.creditor = v := by
                rw [← (hI₃_tree d_v (by simp [curI₃])).2, hdv_deb]
              rw [hpc, h] at hdep; omega
            have hdu_c : d_u.creditor ≠ u := by rw [hdu_cred]; exact Ne.symm huv
            have hdv_d : d_v.debtor ≠ u := by rw [hdv_deb]; exact Ne.symm huv
            simp only [hdv_c, hdu_c, ↓reduceIte, add_zero] at hin
            simp only [hdv_d, hdu_deb, ↓reduceIte, add_zero] at hout
            have hdn_d : d_new.debtor = u := rfl
            simp only [hdn_d, ↓reduceIte] at hout
            linarith
          · by_cases hwc : d_v.creditor = w
            · subst w
              have hout0 : (∑ e : Fin curI₃.debts.length,
                  if curI₃.debts[e].debtor =
                    d_v.creditor then IDMInstance.paidBy σ₁ e.1 t else 0) = 0 :=
                Finset.sum_eq_zero fun e _ => by
                  have hne := hI₃_leaf d_v (by simp [curI₃]) hdv_deb
                    curI₃.debts[e] (List.getElem_mem e.2)
                  simp only [hne, ↓reduceIte]
              have hdv_d : d_v.debtor ≠ d_v.creditor := by rw [hdv_deb]; exact Ne.symm hwv
              have hdu_d : d_u.debtor ≠ d_v.creditor := by rw [hdu_deb]; exact Ne.symm hwu
              have hdn_d : d_new.debtor ≠ d_v.creditor := Ne.symm hwu
              simp only [hdv_d, hdu_d, hdn_d, ↓reduceIte, add_zero, hout0] at hout
              have hin_nn : 0 ≤ ∑ e : Fin I₄.debts.length,
                  if I₄.debts[e].creditor =
                    d_v.creditor then IDMInstance.paidBy σ₄ e.1 t else 0 :=
                Finset.sum_nonneg fun e _ => by
                  split_ifs
                  · exact Finset.sum_nonneg fun τ _ => by
                      rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
                      · dsimp only [σ₄]; simp only [Fin.val_zero, ↓reduceIte]; exact hδu_nn τ
                      · dsimp only [σ₄]; simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
                          Nat.add_sub_cancel]; exact hbvu.1 i τ
                  · exact le_rfl
              have hBnn := hB_valid.nonneg hw3
              have hInn : (0 : ℚ) ≤ (curI₃.initAsset d_v.creditor : ℚ) := Nat.cast_nonneg _
              linarith
            · have hdu_c : d_u.creditor ≠ w := by rw [hdu_cred]; exact Ne.symm hwv
              have hdv_d : d_v.debtor ≠ w := by rw [hdv_deb]; exact Ne.symm hwv
              have hdu_d : d_u.debtor ≠ w := by rw [hdu_deb]; exact Ne.symm hwu
              have hdn_d : d_new.debtor ≠ w := Ne.symm hwu
              simp only [hwc, hdu_c, ↓reduceIte, add_zero] at hin
              simp only [hdv_d, hdu_d, hdn_d, ↓reduceIte, add_zero] at hout
              linarith
  exact ⟨hI₄_wf, hI₄_init, hdep'_root, hI₄_par, hI₄_tree, hI₄_pot_lt, hI₄_fp⟩

/-- Backward half of Case 3b: lift a clean `.PP` solution `(B₄', σ₄')` on `I₄` back to
`I₃ = ⟨n, d_v :: d_u :: ds', A⟩`. -/
private lemma outTree_step3_backward
    {n : ℕ} {d_v d_u : Debt} {ds' : List Debt} {A : List ℕ}
    {root : ℕ} {parent depth : ℕ → ℕ} {b u v : ℕ}
    {curI₃ : IDMInstance} (hI₃_eq : curI₃ = ⟨n, d_v :: d_u :: ds', A⟩)
    (hpar : ∀ w < n, w ≠ root → parent w < n ∧ depth (parent w) + 1 = depth w)
    (hI₃_tree : ∀ d ∈ curI₃.debts, d.creditor ≠ root ∧ d.debtor = parent d.creditor)
    (hdep_uv : depth u + 1 = depth v) (huv : u ≠ v)
    (hdv_deb : d_v.debtor = v)
    (hdv_wf : d_v.debtor < n ∧ d_v.creditor < n ∧
      1 ≤ d_v.amount ∧ 1 ≤ d_v.start ∧ d_v.start ≤ d_v.deadline)
    (hdv_ex : d_v.start = d_v.deadline)
    (hdv_cred_ne : d_v.creditor ≠ v)
    (hdu_cred : d_u.creditor = v) (hdu_deb : d_u.debtor = u)
    (hI₄_wf : (⟨n + 1,
      ⟨u, n, min d_u.amount d_v.amount, d_u.start, min d_u.deadline d_v.deadline⟩ ::
        shrinkHead d_v (shrinkHead d_u ds' (min d_u.amount d_v.amount))
          (min d_u.amount d_v.amount),
      (List.range n).map curI₃.initAsset ++ [0]⟩ : IDMInstance).IsWellFormed)
    (hI₄_init : ∀ w < n + 1,
      (⟨n + 1,
        ⟨u, n, min d_u.amount d_v.amount, d_u.start, min d_u.deadline d_v.deadline⟩ ::
          shrinkHead d_v (shrinkHead d_u ds' (min d_u.amount d_v.amount))
            (min d_u.amount d_v.amount),
        (List.range n).map curI₃.initAsset ++ [0]⟩ : IDMInstance).initAsset w =
        if w = n then 0 else curI₃.initAsset w)
    (hI₄_pp : HasCleanPerfect
      ⟨n + 1,
        ⟨u, n, min d_u.amount d_v.amount, d_u.start, min d_u.deadline d_v.deadline⟩ ::
          shrinkHead d_v (shrinkHead d_u ds' (min d_u.amount d_v.amount))
            (min d_u.amount d_v.amount),
        (List.range n).map curI₃.initAsset ++ [0]⟩ .PP b) :
    HasCleanPerfect curI₃ .PP b := by
  subst hI₃_eq
  set curI₃ : IDMInstance := ⟨n, d_v :: d_u :: ds', A⟩
  have hnum : curI₃.numNodes = n := rfl
  set c := min d_u.amount d_v.amount
  set t_new := min d_u.deadline d_v.deadline
  have hcle_du : c ≤ d_u.amount := min_le_left _ _
  have hcle_dv : c ≤ d_v.amount := min_le_right _ _
  set d_new : Debt := ⟨u, n, c, d_u.start, t_new⟩
  set ds_u := shrinkHead d_u ds' c
  set ds_vu := shrinkHead d_v ds_u c
  set I₄ : IDMInstance := ⟨n + 1, d_new :: ds_vu, (List.range n).map curI₃.initAsset ++ [0]⟩
  let δ_v : ℕ → ℚ := fun τ => if τ = d_v.deadline then (c : ℚ) else 0
  have hδv_sum : ∀ t, ∑ τ ∈ Finset.Icc 1 t, δ_v τ =
      if d_v.deadline ≤ t then (c : ℚ) else 0 := by
    intro t; dsimp only [δ_v]; rw [Finset.sum_ite_eq']
    by_cases hle : d_v.deadline ≤ t
    · have hmem : d_v.deadline ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨by omega, hle⟩
      simp only [hmem, hle, ↓reduceIte]
    · have hnot : d_v.deadline ∉ Finset.Icc 1 t := by simp only [Finset.mem_Icc]; omega
      simp only [hnot, hle, ↓reduceIte]
  rcases hI₄_pp with ⟨B₄', σ₄', hB₄', hcl₄'⟩
  have hB₃'_valid : curI₃.IsValidBailout .PP b B₄' := by
    refine ⟨fun w hw => hB₄'.1 w (by dsimp only [I₄]; omega), ?_⟩
    have hle := hB₄'.2
    change ∑ w ∈ Finset.range (n + 1), B₄' w ≤ (b : ℚ) at hle
    rw [Finset.sum_range_succ] at hle
    have hnn := hB₄'.nonneg (by dsimp only [I₄]; omega : n < I₄.numNodes)
    linarith
  let δ_new : ℕ → ℚ := fun τ => σ₄' 0 τ
  let σ_vu' : Schedule := fun e τ => σ₄' (e + 1) τ
  let σ_v' := unshrinkSchedule d_v c σ_vu' δ_v
  let σ_u' := unshrinkSchedule d_u c (fun e τ => σ_v' (e + 1) τ) δ_new
  let σ₃' : Schedule := fun e τ => if e = 0 then σ_v' 0 τ else σ_u' (e - 1) τ
  have hδnew_supp : ∀ τ, (τ < d_u.start ∨ d_u.deadline < τ) → δ_new τ = 0 := fun τ hout => by
    apply hcl₄'.2.1 ⟨0, by dsimp only [I₄]; simp⟩ τ
    simp only [I₄, Fin.getElem_fin, List.getElem_cons_zero, d_new]
    rcases hout with hlt | hgt
    · exact Or.inl hlt
    · exact Or.inr (by have : t_new ≤ d_u.deadline := min_le_left _ _; omega)
  have hδnew_tot : ∑ τ ∈ Finset.Icc d_u.start d_u.deadline, δ_new τ = (c : ℚ) := by
    have h0 := hcl₄'.2.2.1 ⟨0, by dsimp only [I₄]; simp⟩
    simp only [I₄, Fin.getElem_fin, List.getElem_cons_zero, d_new] at h0
    rw [← h0]
    symm
    refine Finset.sum_subset (fun τ hτ => by
        simp only [Finset.mem_Icc] at hτ ⊢; exact ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩)
      (fun τ hτ hnot => by
        simp only [Finset.mem_Icc] at hτ hnot
        exact hcl₄'.2.1 ⟨0, by dsimp only [I₄]; simp⟩ τ (by
          simp only [I₄, Fin.getElem_fin, List.getElem_cons_zero, d_new]
          exact Or.inr (by omega)))
  have hδnew_paid_ge : ∀ t, t_new ≤ t → ∑ τ ∈ Finset.Icc 1 t, δ_new τ = (c : ℚ) := by
    intro t ht
    have hp := paidBy_eq_amount_of_ge hI₄_wf hcl₄' ⟨0, by dsimp only [I₄]; simp⟩
      (by simpa [I₄, d_new] using ht)
    simpa [I₄, d_new, δ_new, IDMInstance.paidBy_eq] using hp
  have hb_v' := unshrinkSchedule_basic_pp hcle_dv (d := d_v) (ds := ds_u) (σ' := σ_vu') (δ := δ_v)
    (fun e t => hcl₄'.1 e.succ t)
    (fun e t hout => hcl₄'.2.1 e.succ t hout)
    (fun e => hcl₄'.2.2.1 e.succ)
    (fun t => by dsimp only [δ_v]; split_ifs <;> [exact ⟨c, rfl⟩; exact ⟨0, by simp⟩])
    (fun t hout => by dsimp only [δ_v]; have hne : t ≠ d_v.deadline := (by omega); simp [hne])
    (by rw [hdv_ex, Finset.Icc_self, Finset.sum_singleton]; dsimp only [δ_v]; simp)
  have hb_u' := unshrinkSchedule_basic_pp hcle_du (d := d_u) (ds := ds')
    (σ' := fun e τ => σ_v' (e + 1) τ) (δ := δ_new)
    (fun e t => hb_v'.1 e.succ t)
    (fun e t hout => hb_v'.2.1 e.succ t hout)
    (fun e => hb_v'.2.2 e.succ)
    (fun t => hcl₄'.1 ⟨0, by dsimp only [I₄]; simp⟩ t)
    hδnew_supp
    hδnew_tot
  have hsum_I₃' : ∀ (Q : Debt → Prop) [DecidablePred Q]
      (hQu : Q ⟨d_u.debtor, d_u.creditor, d_u.amount - c, d_u.start, d_u.deadline⟩ ↔ Q d_u)
      (hQv : Q ⟨d_v.debtor, d_v.creditor, d_v.amount - c, d_v.start, d_v.deadline⟩ ↔ Q d_v)
      (t : ℕ),
      (∑ e : Fin curI₃.debts.length,
        if Q curI₃.debts[e] then IDMInstance.paidBy σ₃' e.1 t else 0) +
      (if Q d_new then ∑ τ ∈ Finset.Icc 1 t, δ_new τ else 0) =
      (∑ e : Fin I₄.debts.length,
        if Q I₄.debts[e] then IDMInstance.paidBy σ₄' e.1 t else 0) +
      (if Q d_v then if d_v.deadline ≤ t then (c : ℚ) else 0 else 0) +
      (if Q d_u then ∑ τ ∈ Finset.Icc 1 t, δ_new τ else 0) := by
    intro Q _ hQu hQv t
    have h1 := sum_unshrinkHead_paidBy d_v ds_u c σ_vu' δ_v Q hQv t
    have h2 := sum_unshrinkHead_paidBy d_u ds' c (fun e τ => σ_v' (e + 1) τ) δ_new Q hQu t
    rw [hδv_sum t] at h1
    have hI₃_sp : (∑ e : Fin curI₃.debts.length,
        if Q curI₃.debts[e] then IDMInstance.paidBy σ₃' e.1 t else 0) =
        (if Q d_v then IDMInstance.paidBy σ_v' 0 t else 0) +
        ∑ e : Fin (d_u :: ds').length,
          if Q (d_u :: ds')[e] then IDMInstance.paidBy σ_u' e.1 t else 0 := by
      dsimp only [curI₃]
      rw [sum_fin_cons]
      simp only [Fin.getElem_fin, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      congr 1
    have hI₄_sp : (∑ e : Fin I₄.debts.length,
        if Q I₄.debts[e] then IDMInstance.paidBy σ₄' e.1 t else 0) =
        (if Q d_new then ∑ τ ∈ Finset.Icc 1 t, δ_new τ else 0) +
        ∑ e : Fin ds_vu.length,
          if Q ds_vu[e] then IDMInstance.paidBy σ_vu' e.1 t else 0 := by
      dsimp only [I₄]
      rw [sum_fin_cons]
      simp only [Fin.getElem_fin, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      rfl
    have hv_sp : (∑ e : Fin (d_v :: ds_u).length,
        if Q (d_v :: ds_u)[e] then IDMInstance.paidBy σ_v' e.1 t else 0) =
        (if Q d_v then IDMInstance.paidBy σ_v' 0 t else 0) +
        ∑ e : Fin ds_u.length,
          if Q ds_u[e] then
            IDMInstance.paidBy (fun k s => σ_v' (k + 1) s) e.1 t else 0 := by
      rw [sum_fin_cons]
      simp only [Fin.getElem_fin, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      rfl
    rw [hI₃_sp, hI₄_sp]
    linarith [h1, h2, hv_sp]
  refine ⟨B₄', σ₃', hB₃'_valid, ?_, ?_, ?_, ?_⟩
  · intro e t
    rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
    · dsimp only [σ₃']; simp only [Fin.val_zero, ↓reduceIte]
      exact hb_v'.1 ⟨0, by simp⟩ t
    · dsimp only [σ₃']; simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel]; exact hb_u'.1 i t
  · intro e t hout
    rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
    · dsimp only [σ₃']; simp only [Fin.val_zero, ↓reduceIte]
      exact hb_v'.2.1 ⟨0, by simp⟩ t hout
    · dsimp only [σ₃']; simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel]; exact hb_u'.2.1 i t hout
  · intro e
    rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
    · simpa [curI₃, σ₃'] using hb_v'.2.2 ⟨0, by simp⟩
    · simpa [curI₃, σ₃'] using hb_u'.2.2 i
  · intro w hw t
    rw [cashWithBailout_eq_cum]
    have hw4 : w < I₄.numNodes := by dsimp only [I₄]; omega
    have hww' : w ≠ n := by omega
    have horig := hcl₄'.2.2.2 w hw4 t
    rw [cashWithBailout_eq_cum, hI₄_init w hw4] at horig
    simp only [hww', ↓reduceIte] at horig
    have hin := hsum_I₃' (fun d => d.creditor = w) Iff.rfl Iff.rfl t
    have hout := hsum_I₃' (fun d => d.debtor = w) Iff.rfl Iff.rfl t
    have hdn_c : d_new.creditor ≠ w := fun h => hww' h.symm
    simp only [hdn_c, ↓reduceIte, add_zero] at hin
    have hδnew_nn : 0 ≤ ∑ τ ∈ Finset.Icc 1 t, δ_new τ :=
      Finset.sum_nonneg fun τ _ => isCleanPerfect_nonneg hcl₄' ⟨0,
        by dsimp only [I₄]; simp⟩ τ
    by_cases hwv : w = v
    · subst w
      have hne_u : d_u.debtor ≠ v := by rw [hdu_deb]; exact huv
      have hdn_d : d_new.debtor ≠ v := huv
      simp only [hdv_cred_ne, hdu_cred, ↓reduceIte, add_zero] at hin
      simp only [hdv_deb, hne_u, hdn_d, ↓reduceIte, add_zero] at hout
      by_cases hle : d_v.deadline ≤ t
      · have htnew_le : t_new ≤ t := (min_le_right _ _).trans hle
        rw [hδnew_paid_ge t htnew_le] at hin
        simp only [hle, ↓reduceIte] at hout
        linarith
      · simp only [hle, ↓reduceIte, add_zero] at hout
        linarith
    · by_cases hwu : w = u
      · subst w
        have hdv_c : d_v.creditor ≠ u := fun h => by
          have hdep := (hpar d_v.creditor hdv_wf.2.1 (hI₃_tree d_v (by simp [curI₃])).1).2
          have hpc : parent d_v.creditor = v := by
            rw [← (hI₃_tree d_v (by simp [curI₃])).2, hdv_deb]
          rw [hpc, h] at hdep; omega
        have hdu_c : d_u.creditor ≠ u := by rw [hdu_cred]; exact Ne.symm huv
        have hdv_d : d_v.debtor ≠ u := by rw [hdv_deb]; exact Ne.symm huv
        have hdn_d : d_new.debtor = u := rfl
        simp only [hdv_c, hdu_c, ↓reduceIte, add_zero] at hin
        simp only [hdv_d, hdu_deb, hdn_d, ↓reduceIte, add_zero] at hout
        linarith
      · have hdu_c : d_u.creditor ≠ w := by rw [hdu_cred]; exact Ne.symm hwv
        have hdv_d : d_v.debtor ≠ w := by rw [hdv_deb]; exact Ne.symm hwv
        have hdu_d : d_u.debtor ≠ w := by rw [hdu_deb]; exact Ne.symm hwu
        have hdn_d : d_new.debtor ≠ w := Ne.symm hwu
        simp only [hdu_c, ↓reduceIte, add_zero] at hin
        simp only [hdv_d, hdu_d, hdn_d, ↓reduceIte, add_zero] at hout
        split_ifs at hin <;> linarith [show (0 : ℚ) ≤ (c : ℚ) from Nat.cast_nonneg c]

/-- Inductive step Case 3 (`I₂.initAsset v = 0` and `v` is NOT prefix-insolvent): select an
incoming debt `d_u` with `start ≤ d_v.deadline` minimizing `deadline`, move it to index 1, apply
`zero_bailout_at_nonPrefixInsolvent` and `outTree_step3a_swap`, then invoke `outTree_step3_forward`,
the strong IH, and `outTree_step3_backward`. -/
private lemma outTree_step3_nonPrefixInsolvent
    {P n : ℕ} {d_v : Debt} {ds : List Debt} {A : List ℕ}
    {root : ℕ} {parent depth : ℕ → ℕ} {b u v : ℕ}
    (ih : ∀ m < P, ∀ (I : IDMInstance) (root : ℕ) (parent depth : ℕ → ℕ) (b : ℕ),
      I.IsWellFormed → root < I.numNodes → depth root = 0 →
      (∀ w < I.numNodes, w ≠ root → parent w < I.numNodes ∧ depth (parent w) + 1 = depth w) →
      (∀ d ∈ I.debts, d.creditor ≠ root ∧ d.debtor = parent d.creditor) →
      outTreePotential depth I.debts = m → HasCleanPerfect I .FP b → HasCleanPerfect I .PP b)
    {curI₂ : IDMInstance} (hI₂_eq : curI₂ = ⟨n, d_v :: ds, A⟩)
    (hI₂_wf : curI₂.IsWellFormed) (hroot : root < n) (hdep0 : depth root = 0)
    (hpar : ∀ w < n, w ≠ root → parent w < n ∧ depth (parent w) + 1 = depth w)
    (hI₂_tree : ∀ d ∈ curI₂.debts, d.creditor ≠ root ∧ d.debtor = parent d.creditor)
    (hI₂_pot : outTreePotential depth curI₂.debts = P)
    (hv_lt : v < n) (hu_lt : u < n) (hdep_uv : depth u + 1 = depth v) (huv : u ≠ v)
    (hdv_deb : d_v.debtor = v)
    (hdv_wf : d_v.debtor < n ∧ d_v.creditor < n ∧
      1 ≤ d_v.amount ∧ 1 ≤ d_v.start ∧ d_v.start ≤ d_v.deadline)
    (hI₂_out_ex : ∀ d ∈ curI₂.debts, d.debtor = v → d.start = d.deadline)
    (hdv_ex : d_v.start = d_v.deadline)
    (hdv_min : ∀ d ∈ curI₂.debts, d.debtor = v → d_v.deadline ≤ d.deadline)
    (hI₂_leaf : ∀ d ∈ curI₂.debts, d.debtor = v → ∀ d' ∈ curI₂.debts, d'.debtor ≠ d.creditor)
    (hI₂_in_u : ∀ d ∈ curI₂.debts, d.creditor = v → d.debtor = u)
    (hdv_cred_ne : d_v.creditor ≠ v)
    (hinit0 : curI₂.initAsset v = 0)
    (hpi : ∀ t : ℕ,
      (∑ e : Fin curI₂.debts.length,
        if curI₂.debts[e].debtor = v ∧ curI₂.debts[e].deadline ≤ t then
          curI₂.debts[e].amount else 0) ≤
      (∑ e : Fin curI₂.debts.length,
        if curI₂.debts[e].creditor = v ∧ curI₂.debts[e].start ≤ t then
          curI₂.debts[e].amount else 0))
    (hI₂_fp : HasCleanPerfect curI₂ .FP b) :
    HasCleanPerfect curI₂ .PP b := by
  subst hI₂_eq
  set curI₂ : IDMInstance := ⟨n, d_v :: ds, A⟩
  have hnonpiQ : ∀ t : ℕ,
      (∑ e : Fin curI₂.debts.length,
        if curI₂.debts[e].debtor = v ∧
          curI₂.debts[e].deadline ≤ t then (curI₂.debts[e].amount : ℚ) else 0) ≤
      (∑ e : Fin curI₂.debts.length,
        if curI₂.debts[e].creditor = v ∧
          curI₂.debts[e].start ≤ t then (curI₂.debts[e].amount : ℚ) else 0) := by
    intro t
    have hnat := hpi t
    have hL : (∑ e : Fin curI₂.debts.length,
        if curI₂.debts[e].debtor = v ∧
          curI₂.debts[e].deadline ≤ t then (curI₂.debts[e].amount : ℚ) else 0) =
        ((∑ e : Fin curI₂.debts.length,
          if curI₂.debts[e].debtor = v ∧
            curI₂.debts[e].deadline ≤ t then curI₂.debts[e].amount else 0 : ℕ) : ℚ) := by
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    have hR : (∑ e : Fin curI₂.debts.length,
        if curI₂.debts[e].creditor = v ∧
          curI₂.debts[e].start ≤ t then (curI₂.debts[e].amount : ℚ) else 0) =
        ((∑ e : Fin curI₂.debts.length,
          if curI₂.debts[e].creditor = v ∧
            curI₂.debts[e].start ≤ t then curI₂.debts[e].amount else 0 : ℕ) : ℚ) := by
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    rw [hL, hR]; exact_mod_cast hnat
  have hin_ne : (Finset.univ.filter fun e : Fin ds.length =>
      ds[e].creditor = v ∧ ds[e].start ≤ d_v.deadline).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hF0 : (∑ e : Fin curI₂.debts.length,
        if curI₂.debts[e].creditor = v ∧ curI₂.debts[e].start ≤ d_v.deadline then
          curI₂.debts[e].amount else 0) = 0 := by
      dsimp only [curI₂]
      rw [sum_fin_cons]
      simp only [Fin.getElem_fin, List.getElem_cons_zero, hdv_cred_ne, false_and, ↓reduceIte,
        zero_add, Fin.val_succ, List.getElem_cons_succ]
      refine Finset.sum_eq_zero fun e _ => ?_
      have hnot : ¬(ds[e].creditor = v ∧ ds[e].start ≤ d_v.deadline) := by
        intro h
        have : e ∈ Finset.univ.filter (fun e : Fin ds.length =>
            ds[e].creditor = v ∧ ds[e].start ≤ d_v.deadline) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hempty] at this; exact Finset.notMem_empty _ this
      simp only [Fin.getElem_fin] at hnot
      simp only [hnot, ↓reduceIte]
    have hG_ge : 1 ≤ ∑ e : Fin curI₂.debts.length,
        if curI₂.debts[e].debtor = v ∧ curI₂.debts[e].deadline ≤ d_v.deadline then
          curI₂.debts[e].amount else 0 := by
      dsimp only [curI₂]
      rw [sum_fin_cons]
      simp only [Fin.getElem_fin, List.getElem_cons_zero, hdv_deb, le_rfl, and_self, ↓reduceIte]
      omega
    have := hpi d_v.deadline; omega
  obtain ⟨e_in, he_in_mem, he_in_min⟩ := Finset.exists_min_image _
    (fun e : Fin ds.length => ds[e].deadline) hin_ne
  set d_u := ds[e_in.1]
  set ds' := ds.eraseIdx e_in.1
  set I₃ : IDMInstance := ⟨n, d_v :: moveToFront ds e_in.1 e_in.2, A⟩
  have hI₃_debts : I₃.debts = d_v :: d_u :: ds' := rfl
  let eq_tail : Fin (moveToFront ds e_in.1 e_in.2).length ≃ Fin ds.length :=
    moveToFrontEquiv ds e_in.1 e_in.2
  let eq32 : Fin I₃.debts.length ≃ Fin curI₂.debts.length := shiftEquiv eq_tail
  have hI₃_equiv : ∀ i : Fin I₃.debts.length, I₃.debts[i] = curI₂.debts[eq32 i] := by
    intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨m, rfl⟩
    · simp only [eq32, shiftEquiv_zero, I₃, curI₂, Fin.getElem_fin, Fin.val_zero,
        List.getElem_cons_zero]
    · simp only [eq32, shiftEquiv_succ, I₃, curI₂, Fin.getElem_fin, Fin.val_succ,
        List.getElem_cons_succ]
      exact moveToFront_getElem_equiv ds e_in.1 e_in.2 m
  have hI₃_mem_iff : ∀ d, d ∈ I₃.debts ↔ d ∈ curI₂.debts := by
    intro d; constructor
    · intro hd
      rcases List.getElem_of_mem hd with ⟨i, hi, rfl⟩
      have h := hI₃_equiv ⟨i, hi⟩
      simp only [Fin.getElem_fin] at h; rw [h]; exact List.getElem_mem _
    · intro hd
      rcases List.getElem_of_mem hd with ⟨j, hj, rfl⟩
      have h : curI₂.debts[j] = I₃.debts[eq32.symm ⟨j, hj⟩] := by
        simpa using (hI₃_equiv (eq32.symm ⟨j, hj⟩)).symm
      rw [h]; exact List.getElem_mem _
  have hI₃_wf : I₃.IsWellFormed :=
    ⟨hI₂_wf.1, fun d hd => hI₂_wf.2 d ((hI₃_mem_iff d).mp hd)⟩
  have hI₃_tree : ∀ d ∈ I₃.debts, d.creditor ≠ root ∧ d.debtor = parent d.creditor :=
    fun d hd => hI₂_tree d ((hI₃_mem_iff d).mp hd)
  have hI₃_pot : outTreePotential depth I₃.debts = P := by
    rw [← hI₂_pot]; exact outTreePotential_of_equiv eq32 hI₃_equiv
  have hI₃_fp : HasCleanPerfect I₃ .FP b :=
    @hasCleanPerfect_of_debtEquiv curI₂ I₃ rfl rfl eq32.symm
      (fun j => by simpa using (hI₃_equiv (eq32.symm j)).symm) .FP b hI₂_fp
  suffices hI₃_pp : HasCleanPerfect I₃ .PP b from
    @hasCleanPerfect_of_debtEquiv I₃ curI₂ rfl rfl eq32 hI₃_equiv .PP b hI₃_pp
  have hI₃_nonpi : ∀ t : ℕ,
      (∑ e : Fin I₃.debts.length,
        if I₃.debts[e].debtor = v ∧
          I₃.debts[e].deadline ≤ t then (I₃.debts[e].amount : ℚ) else 0) ≤
      (∑ e : Fin I₃.debts.length,
        if I₃.debts[e].creditor = v ∧
          I₃.debts[e].start ≤ t then (I₃.debts[e].amount : ℚ) else 0) := by
    intro t
    have hL : (∑ e : Fin I₃.debts.length,
        if I₃.debts[e].debtor = v ∧
          I₃.debts[e].deadline ≤ t then (I₃.debts[e].amount : ℚ) else 0) =
        ∑ e : Fin curI₂.debts.length,
          if curI₂.debts[e].debtor = v ∧
            curI₂.debts[e].deadline ≤ t then (curI₂.debts[e].amount : ℚ) else 0 :=
      Fintype.sum_equiv eq32 _ _ fun i => by rw [hI₃_equiv i]
    have hR : (∑ e : Fin I₃.debts.length,
        if I₃.debts[e].creditor = v ∧
          I₃.debts[e].start ≤ t then (I₃.debts[e].amount : ℚ) else 0) =
        ∑ e : Fin curI₂.debts.length,
          if curI₂.debts[e].creditor = v ∧
            curI₂.debts[e].start ≤ t then (curI₂.debts[e].amount : ℚ) else 0 :=
      Fintype.sum_equiv eq32 _ _ fun i => by rw [hI₃_equiv i]
    rw [hL, hR]; exact hnonpiQ t
  have hI₃_in_u : ∀ d ∈ I₃.debts, d.creditor = v → d.debtor = u :=
    fun d hd hc => hI₂_in_u d ((hI₃_mem_iff d).mp hd) hc
  have hI₃_out_ex : ∀ d ∈ I₃.debts, d.debtor = v → d.start = d.deadline :=
    fun d hd hdv => hI₂_out_ex d ((hI₃_mem_iff d).mp hd) hdv
  have hI₃_dv_min : ∀ d ∈ I₃.debts, d.debtor = v → d_v.deadline ≤ d.deadline :=
    fun d hd hdv => hdv_min d ((hI₃_mem_iff d).mp hd) hdv
  have hI₃_leaf : ∀ d ∈ I₃.debts, d.debtor = v → ∀ d' ∈ I₃.debts, d'.debtor ≠ d.creditor :=
    fun d hd hdv d' hd' =>
      hI₂_leaf d ((hI₃_mem_iff d).mp hd) hdv d' ((hI₃_mem_iff d').mp hd')
  obtain ⟨B, σ₀, hB_valid, hcl₀, hBv0⟩ :=
    zero_bailout_at_nonPrefixInsolvent hI₃_wf hu_lt hv_lt huv hinit0
      hI₃_in_u hI₃_out_ex hI₃_nonpi hI₃_fp
  have hdu_cred : d_u.creditor = v := (Finset.mem_filter.mp he_in_mem).2.1
  have hdu_st : d_u.start ≤ d_v.deadline := (Finset.mem_filter.mp he_in_mem).2.2
  have hdu_deb : d_u.debtor = u := hI₃_in_u d_u (by rw [hI₃_debts]; simp) hdu_cred
  have hdu_wf : d_u.debtor < n ∧ d_u.creditor < n ∧
      1 ≤ d_u.amount ∧ 1 ≤ d_u.start ∧ d_u.start ≤ d_u.deadline :=
    hI₃_wf.2 d_u (by rw [hI₃_debts]; simp)
  have hdu_min : ∀ d ∈ I₃.debts, d.creditor = v → d.start ≤ d_v.deadline →
      d_u.deadline ≤ d.deadline := by
    intro d hd hc hs
    have hd2 : d ∈ d_v :: ds := (hI₃_mem_iff d).mp hd
    rcases List.mem_cons.mp hd2 with rfl | hds
    · exact absurd hc hdv_cred_ne
    · rcases List.getElem_of_mem hds with ⟨j, hj, rfl⟩
      exact he_in_min ⟨j, hj⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hs⟩)
  obtain ⟨σ₁, hcl₁, hpaid1_ge⟩ :=
    outTree_step3a_swap hI₃_wf hI₃_debts hv_lt huv hinit0 hI₃_in_u hI₃_out_ex
      hdv_deb hI₃_dv_min hdu_cred hdu_st hdu_min hcl₀ hBv0
  have hfwd := outTree_step3_forward (rfl : I₃ = ⟨n, d_v :: d_u :: ds', A⟩)
    hI₃_wf hroot hdep0 hpar hI₃_tree hI₃_pot hu_lt hdep_uv huv hdv_deb hdv_wf hdv_ex
    hdv_cred_ne hI₃_out_ex hI₃_dv_min hI₃_leaf hdu_cred hdu_st hdu_deb hdu_wf hB_valid
    hcl₁ (by push_cast; exact hpaid1_ge)
  rcases hfwd with ⟨hI₄_wf, hI₄_init, hdep'_root, hI₄_par, hI₄_tree, hI₄_pot_lt, hI₄_fp⟩
  have hI₄_pp := ih _ hI₄_pot_lt _ root _ _ b hI₄_wf (by dsimp only; omega) hdep'_root hI₄_par
    hI₄_tree rfl hI₄_fp
  exact outTree_step3_backward (rfl : I₃ = ⟨n, d_v :: d_u :: ds', A⟩)
    hpar hI₃_tree hdep_uv huv hdv_deb hdv_wf hdv_ex hdv_cred_ne hdu_cred hdu_deb
    hI₄_wf hI₄_init hI₄_pp

private lemma outTree_cleanPerfect_pp_of_fp :
    ∀ (P : ℕ) (I : IDMInstance) (root : ℕ) (parent depth : ℕ → ℕ) (b : ℕ),
      I.IsWellFormed →
      root < I.numNodes →
      depth root = 0 →
      (∀ v < I.numNodes, v ≠ root → parent v < I.numNodes ∧ depth (parent v) + 1 = depth v) →
      (∀ d ∈ I.debts, d.creditor ≠ root ∧ d.debtor = parent d.creditor) →
      outTreePotential depth I.debts = P →
      HasCleanPerfect I .FP b →
      HasCleanPerfect I .PP b := by
  intro P
  induction P using Nat.strong_induction_on with
  | ind P ih =>
    intro I root parent depth b hI hroot hdep0 hpar htree hpot hfp
    by_cases hall_root : ∀ d ∈ I.debts, d.debtor = root
    · exact outTree_base_case hI hroot (fun d hd => (htree d hd).1) hall_root hfp
    · push Not at hall_root
      -- Pick a debtor `v ≠ root` of maximum depth among all non-root debtors.
      have hne_fin : (Finset.univ.filter fun e : Fin I.debts.length =>
          I.debts[e].debtor ≠ root).Nonempty := by
        rcases hall_root with ⟨d0, hd0, hne⟩
        rcases List.getElem_of_mem hd0 with ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
      obtain ⟨e_max, he_max_mem, he_max⟩ := Finset.exists_max_image _
        (fun e : Fin I.debts.length => depth I.debts[e].debtor) hne_fin
      set v := I.debts[e_max].debtor
      have hv_ne_root : v ≠ root := (Finset.mem_filter.mp he_max_mem).2
      have hv_lt : v < I.numNodes := (hI.2 I.debts[e_max] (List.getElem_mem e_max.2)).1
      set u := parent v
      have hu_lt : u < I.numNodes := (hpar v hv_lt hv_ne_root).1
      have hdep_uv : depth u + 1 = depth v := (hpar v hv_lt hv_ne_root).2
      have huv : u ≠ v := fun h => by rw [h] at hdep_uv; omega
      have hleaf : ∀ d ∈ I.debts, d.debtor = v → ∀ d' ∈ I.debts, d'.debtor ≠ d.creditor := by
        intro d hd hdv d' hd' hEq
        have hc_lt : d.creditor < I.numNodes := (hI.2 d hd).2.1
        have hc_ne : d.creditor ≠ root := (htree d hd).1
        have hpar_c : parent d.creditor = v := by rw [← (htree d hd).2, hdv]
        have hdep_c : depth v + 1 = depth d.creditor := by
          have := (hpar d.creditor hc_lt hc_ne).2; rwa [hpar_c] at this
        rcases List.getElem_of_mem hd' with ⟨j, hj, rfl⟩
        have hle := he_max ⟨j, hj⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only [Fin.getElem_fin]; omega⟩)
        simp only [Fin.getElem_fin] at hle
        rw [hEq] at hle; omega
      -- Step A: push all outgoing debts of `v` to their deadlines.
      set I₁ := pushToDeadline I v
      have hI₁_wf : I₁.IsWellFormed := pushToDeadline_wf hI v
      have hI₁_tree : ∀ d ∈ I₁.debts, d.creditor ≠ root ∧ d.debtor = parent d.creditor := by
        intro d hd
        rcases List.mem_map.mp hd with ⟨d0, hd0, rfl⟩
        split_ifs <;> exact htree d0 hd0
      have hI₁_pot : outTreePotential depth I₁.debts = P := by
        rw [← hpot]
        dsimp only [I₁, pushToDeadline_eq, outTreePotential_eq]
        congr 1
        rw [List.map_map]
        refine List.map_congr_left fun d _ => ?_
        dsimp only [Function.comp_apply]
        split_ifs <;> rfl
      have hI₁_fp : HasCleanPerfect I₁ .FP b :=
        (hasCleanPerfect_pushToDeadline_iff hI v hleaf .FP (Or.inr rfl) b).mpr hfp
      suffices hI₁_pp : HasCleanPerfect I₁ .PP b from
        (hasCleanPerfect_pushToDeadline_iff hI v hleaf .PP (Or.inl rfl) b).mp hI₁_pp
      -- Pick outgoing debt `d_v` of `v` in `I₁` with minimum deadline, and move it to index 0.
      have hv_out_ne : (Finset.univ.filter fun e : Fin I₁.debts.length =>
          I₁.debts[e].debtor = v).Nonempty := by
        have hmem : (⟨I.debts[e_max].debtor, I.debts[e_max].creditor, I.debts[e_max].amount,
            I.debts[e_max].deadline, I.debts[e_max].deadline⟩ : Debt) ∈ I₁.debts := by
          refine List.mem_map.mpr ⟨I.debts[e_max], List.getElem_mem e_max.2, ?_⟩
          simp [v]
        rcases List.getElem_of_mem hmem with ⟨i, hi, hEq⟩
        exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hEq, v]⟩⟩
      obtain ⟨e_min, he_min_mem, he_min⟩ := Finset.exists_min_image _
        (fun e : Fin I₁.debts.length => I₁.debts[e].deadline) hv_out_ne
      set I₂ : IDMInstance := ⟨I₁.numNodes, moveToFront I₁.debts e_min.1 e_min.2, I₁.initAssets⟩
      have hI₂_equiv : ∀ i : Fin I₂.debts.length,
          I₂.debts[i] = I₁.debts[moveToFrontEquiv I₁.debts e_min.1 e_min.2 i] :=
        moveToFront_getElem_equiv I₁.debts e_min.1 e_min.2
      have hI₂_mem_iff : ∀ d, d ∈ I₂.debts ↔ d ∈ I₁.debts := by
        intro d; constructor
        · intro hd
          rcases List.getElem_of_mem hd with ⟨i, hi, rfl⟩
          have h := hI₂_equiv ⟨i, hi⟩
          simp only [Fin.getElem_fin] at h; rw [h]; exact List.getElem_mem _
        · intro hd
          rcases List.getElem_of_mem hd with ⟨j, hj, rfl⟩
          have h : I₁.debts[j] =
              I₂.debts[(moveToFrontEquiv I₁.debts e_min.1 e_min.2).symm ⟨j, hj⟩] := by
            simpa using (hI₂_equiv ((moveToFrontEquiv I₁.debts e_min.1 e_min.2).symm ⟨j, hj⟩)).symm
          rw [h]; exact List.getElem_mem _
      have hI₂_wf : I₂.IsWellFormed := ⟨hI₁_wf.1, fun d hd => hI₁_wf.2 d ((hI₂_mem_iff d).mp hd)⟩
      have hI₂_tree : ∀ d ∈ I₂.debts, d.creditor ≠ root ∧ d.debtor = parent d.creditor :=
        fun d hd => hI₁_tree d ((hI₂_mem_iff d).mp hd)
      have hI₂_pot : outTreePotential depth I₂.debts = P := by
        rw [← hI₁_pot]
        exact outTreePotential_of_equiv (moveToFrontEquiv I₁.debts e_min.1 e_min.2) hI₂_equiv
      have hI₂_fp : HasCleanPerfect I₂ .FP b :=
        @hasCleanPerfect_of_debtEquiv I₁ I₂ rfl rfl (moveToFrontEquiv I₁.debts e_min.1 e_min.2).symm
          (fun j => by
            simpa using (hI₂_equiv ((moveToFrontEquiv I₁.debts e_min.1 e_min.2).symm j)).symm)
          .FP b hI₁_fp
      suffices hI₂_pp : HasCleanPerfect I₂ .PP b from
        @hasCleanPerfect_of_debtEquiv I₂ I₁ rfl rfl (moveToFrontEquiv I₁.debts e_min.1 e_min.2)
          hI₂_equiv .PP b hI₂_pp
      -- Unpack head debt `d_v` and tail `ds` of `I₂`.
      set d_v := I₁.debts[e_min.1]
      set ds := I₁.debts.eraseIdx e_min.1
      have hI₂_debts : I₂.debts = d_v :: ds := rfl
      have hdv_deb : d_v.debtor = v := (Finset.mem_filter.mp he_min_mem).2
      have hdv_wf : d_v.debtor < I₂.numNodes ∧ d_v.creditor < I₂.numNodes ∧
          1 ≤ d_v.amount ∧ 1 ≤ d_v.start ∧ d_v.start ≤ d_v.deadline :=
        hI₂_wf.2 d_v (by rw [hI₂_debts]; simp)
      have hI₂_out_ex : ∀ d ∈ I₂.debts, d.debtor = v → d.start = d.deadline := by
        intro d hd hdv
        rcases List.mem_map.mp ((hI₂_mem_iff d).mp hd) with ⟨d0, _, rfl⟩
        split_ifs at hdv ⊢ <;> [rfl; contradiction]
      have hdv_ex : d_v.start = d_v.deadline := hI₂_out_ex d_v (by rw [hI₂_debts]; simp) hdv_deb
      have hdv_min : ∀ d ∈ I₂.debts, d.debtor = v → d_v.deadline ≤ d.deadline := by
        intro d hd hdv
        rcases List.getElem_of_mem ((hI₂_mem_iff d).mp hd) with ⟨j, hj, rfl⟩
        exact he_min ⟨j, hj⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdv⟩)
      have hI₂_leaf : ∀ d ∈ I₂.debts, d.debtor = v → ∀ d' ∈ I₂.debts, d'.debtor ≠ d.creditor := by
        intro d hd hdv d' hd'
        rcases List.mem_map.mp ((hI₂_mem_iff d).mp hd) with ⟨d0, hd0, rfl⟩
        rcases List.mem_map.mp ((hI₂_mem_iff d').mp hd') with ⟨d1, hd1, rfl⟩
        have hdv0 : d0.debtor = v := by split_ifs at hdv <;> exact hdv
        have hc0 : (if d0.debtor = v then
            ⟨d0.debtor, d0.creditor, d0.amount, d0.deadline, d0.deadline⟩ else d0).creditor =
            d0.creditor := by simp [hdv0]
        have hd1' : (if d1.debtor = v then
            ⟨d1.debtor, d1.creditor, d1.amount, d1.deadline, d1.deadline⟩ else d1).debtor =
            d1.debtor := by split_ifs <;> rfl
        rw [hc0, hd1']; exact hleaf d0 hd0 hdv0 d1 hd1
      have hI₂_in_u : ∀ d ∈ I₂.debts, d.creditor = v → d.debtor = u :=
        fun d hd hc => by rw [(hI₂_tree d hd).2, hc]
      have hdv_cred_ne : d_v.creditor ≠ v := fun hc => by
        have := hI₂_in_u d_v (by rw [hI₂_debts]; simp) hc; omega
      have hv_lt2 : v < I₂.numNodes := hv_lt
      have hu_lt2 : u < I₂.numNodes := hu_lt
      -- Case split: (1) `initAsset v > 0`, (2) `initAsset v = 0` & prefix-insolvent, (3) otherwise.
      by_cases hinit_pos : 0 < I₂.initAsset v
      · exact outTree_step1_initPos ih hI₂_wf hroot hdep0 hpar hI₂_tree hI₂_pot hI₂_debts
          hdv_deb hdv_wf hI₂_out_ex hdv_ex hdv_min hI₂_leaf hdv_cred_ne hinit_pos hI₂_fp
      · have hinit0 : I₂.initAsset v = 0 := by omega
        by_cases hpi : ∃ t : ℕ,
            (∑ e : Fin I₂.debts.length,
              if I₂.debts[e].creditor = v ∧ I₂.debts[e].start ≤ t then I₂.debts[e].amount else 0) <
            (∑ e : Fin I₂.debts.length,
              if I₂.debts[e].debtor = v ∧ I₂.debts[e].deadline ≤ t then I₂.debts[e].amount else 0)
        · exact outTree_step2_prefixInsolvent ih hI₂_wf hroot hdep0 hpar hI₂_tree hI₂_pot
            hI₂_debts hdv_deb hdv_wf hI₂_out_ex hdv_ex hdv_min hI₂_leaf hdv_cred_ne hv_lt2
            hinit0 hpi hI₂_fp
        · push Not at hpi
          exact outTree_step3_nonPrefixInsolvent ih
            (rfl : I₂ = ⟨I₁.numNodes, d_v :: ds, I₁.initAssets⟩)
            hI₂_wf hroot hdep0 hpar hI₂_tree hI₂_pot hv_lt2 hu_lt2 hdep_uv huv hdv_deb hdv_wf
            hI₂_out_ex hdv_ex hdv_min hI₂_leaf hI₂_in_u hdv_cred_ne hinit0 hpi hI₂_fp

/-! ## Headline Integrality Theorem on Out-Trees -/

/-- On every rooted out-tree (`IDMInstance.IsOutTree`), `BailoutMinimization` in the Partial
Payment (`PP`, integer) model is equivalent to `BailoutMinimization` in the Fractional Payment
(`FP`, rational) model (Theorem 11 integrality). -/
public theorem bailoutMinimization_pp_iff_fp_of_isOutTree {I : IDMInstance}
    (htree : I.IsOutTree) (b : ℕ) :
    (I, b) ∈ BailoutMinimization .PP ↔ (I, b) ∈ BailoutMinimization .FP := by
  rcases htree with ⟨hI, root, parent, depth, hroot, hdep0, hpar, hedg, _⟩
  rw [← hasCleanPerfect_iff_mem_bailoutMinimization hI .PP b,
    ← hasCleanPerfect_iff_mem_bailoutMinimization hI .FP b]
  constructor
  · rintro ⟨B, σ, hB, hcl⟩
    refine ⟨B, σ, ⟨fun w hw => hB.nonneg hw, hB.2⟩,
      fun e t => isCleanPerfect_nonneg hcl e t, hcl.2.1, hcl.2.2.1, hcl.2.2.2⟩
  · exact outTree_cleanPerfect_pp_of_fp (outTreePotential depth I.debts) I root parent depth b
      hI hroot hdep0 hpar hedg rfl

end Papers.arxiv_2403_02198
