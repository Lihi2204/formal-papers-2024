module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Bergé, Mari Chaikovskaia,
   Jean-Philippe Gayon, Alain Quilliot, "Approximation algorithms for Job Scheduling with
   reconfigurable resources", arXiv:2401.00419, https://arxiv.org/abs/2401.00419. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00419.CostModel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Array-Cell Specifications for Bottom-Up DP Table Builders

This module proves the exact array-cell recurrence characterizations (`dpFillFastM_spec_arr` and
`dpFillJLoopM_spec_arr`) and raw recovery specifications (`dpRecoverFastM_spec_raw` and
`dpRecoverJLoopM_spec_raw`) for the executable `Array`-backed DP routines defined in `CostModel`.
-/

public section

namespace Papers.arxiv_2401_00419

open Cslib.Algorithms.Lean

private def fastInvState {P K : ℕ} (cap : Fin P → Fin K → ℕ) (demand : Fin K → ℕ)
    (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P)
    (active : ℕ → ℕ → ℕ → ℕ → Prop) (st : Array (Option ℕ) × Array Bool) : Prop :=
  let sz := dpTableSize K pMax Wmax twoT
  st.1.size = sz ∧ st.2.size = sz ∧
  (∀ (k₀ : ℕ) (_hk₀ : k₀ < K) (W₀ : ℕ) (_hW₀ : W₀ ≤ Wmax) (t₀ : ℕ) (_ht₀ : t₀ ≤ twoT),
    active k₀ 0 W₀ t₀ →
    (arrGetM st.1 (dpIdx pMax Wmax twoT k₀ 0 W₀ t₀)).ret =
      match k₀ with
      | 0 => some 0
      | k' + 1 =>
        if hk' : k' < K then
          if optGe (arrGetM st.1 (dpIdx pMax Wmax twoT k' pMax W₀ t₀)).ret
              (demand ⟨k', hk'⟩)
          then some 0 else none
        else none) ∧
  (∀ (k₀ : ℕ) (hk₀ : k₀ < K) (p' : ℕ) (hp' : p' < pMax)
      (W₀ : ℕ) (_hW₀ : W₀ ≤ Wmax) (t₀ : ℕ) (_ht₀ : t₀ ≤ twoT),
    active k₀ (p' + 1) W₀ t₀ →
    let without := (arrGetM st.1 (dpIdx pMax Wmax twoT k₀ p' W₀ t₀)).ret
    let w := scaleWeight lam (p' + 1)
    let q : Fin P := ⟨p', lt_of_lt_of_le hp' hpMax⟩
    let withOne :=
      if p' + 1 ≤ W₀ ∧ w ≤ t₀ then
        ((arrGetM st.1 (dpIdx pMax Wmax twoT k₀ (p' + 1) (W₀ - (p' + 1)) (t₀ - w))).ret).map
          (· + cap q ⟨k₀, hk₀⟩)
      else none
    (arrGetM st.1 (dpIdx pMax Wmax twoT k₀ (p' + 1) W₀ t₀)).ret = maxOpt without withOne ∧
    (arrGetM st.2 (dpIdx pMax Wmax twoT k₀ (p' + 1) W₀ t₀)).ret =
      match without, withOne with
      | _, none => false
      | none, some _ => true
      | some u, some v => decide (u < v))

private def fastActK (kLim : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop := fun k₀ _ _ _ ↦ k₀ < kLim

private def fastActP (k pLim : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop :=
  fun k₀ p₀ _ _ ↦ k₀ < k ∨ (k₀ = k ∧ p₀ ≤ pLim)

private def fastActW (k p' WLim : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop :=
  fun k₀ p₀ W₀ _ ↦ k₀ < k ∨ (k₀ = k ∧ (p₀ ≤ p' ∨ (p₀ = p' + 1 ∧ W₀ < WLim)))

private def fastActT (k p' W tLim : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop :=
  fun k₀ p₀ W₀ t₀ ↦
    k₀ < k ∨ (k₀ = k ∧ (p₀ ≤ p' ∨ (p₀ = p' + 1 ∧ (W₀ < W ∨ (W₀ = W ∧ t₀ < tLim)))))

private theorem dpFillFastCell_inv {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P)
    {k : ℕ} (hk : k < K) {p' : ℕ} (hp' : p' < pMax)
    {W : ℕ} (hWle : W ≤ Wmax) {twoTau : ℕ} (htLe : twoTau ≤ twoT)
    (stT : Array (Option ℕ) × Array Bool)
    (hInvT : fastInvState cap demand lam pMax Wmax twoT hpMax
      (fastActT k p' W twoTau) stT) :
    fastInvState cap demand lam pMax Wmax twoT hpMax
      (fastActT k p' W (twoTau + 1))
      (dpFillFastCellM cap pMax Wmax twoT hpMax k p'
        (scaleWeight lam (p' + 1)) (p' + 1) W twoTau stT).ret := by
  obtain ⟨hszT1, hszT2, hBaseT, hStepT⟩ := hInvT
  have hdstLt1 : dpIdx pMax Wmax twoT k (p' + 1) W twoTau < stT.1.size := by
    rw [hszT1]
    exact dpIdx_lt_tableSize hk (Nat.succ_le_of_lt hp') hWle htLe
  have hdstLt2 : dpIdx pMax Wmax twoT k (p' + 1) W twoTau < stT.2.size := by
    rw [hszT2]; rw [hszT1] at hdstLt1; exact hdstLt1
  rw [dpFillFastCellM_ret cap lam pMax Wmax twoT hpMax hk hp' W twoTau stT]
  dsimp only
  set withoutVal := (arrGetM stT.1 (dpIdx pMax Wmax twoT k p' W twoTau)).ret
  set w := scaleWeight lam (p' + 1)
  set q : Fin P := ⟨p', lt_of_lt_of_le hp' hpMax⟩
  set withOneVal :=
    if p' + 1 ≤ W ∧ w ≤ twoTau then
      ((arrGetM stT.1
        (dpIdx pMax Wmax twoT k (p' + 1) (W - (p' + 1)) (twoTau - w))).ret).map
        (· + cap q ⟨k, hk⟩)
    else none
  set bestVal := maxOpt withoutVal withOneVal
  set takeVal : Bool :=
    match withoutVal, withOneVal with
    | _, none => false
    | none, some _ => true
    | some u, some v => decide (u < v)
  refine ⟨by simpa [arrSetM_size] using hszT1, by simpa [arrSetM_size] using hszT2, ?_, ?_⟩
  · intro k₀ hk₀ W₀ hW₀ t₀ ht₀ hact
    dsimp only
    have hneDst : dpIdx pMax Wmax twoT k (p' + 1) W twoTau ≠
        dpIdx pMax Wmax twoT k₀ 0 W₀ t₀ :=
      dpIdx_ne (Nat.succ_le_of_lt hp') hWle htLe (Nat.zero_le _) hW₀ ht₀
        (Or.inr (Or.inl (Nat.succ_ne_zero p')))
    have hlt0 : dpIdx pMax Wmax twoT k₀ 0 W₀ t₀ < stT.1.size := by
      rw [hszT1]
      exact dpIdx_lt_tableSize hk₀ (Nat.zero_le _) hW₀ ht₀
    rw [arrGetM_arrSetM_ne _ hlt0 hneDst]
    have hact' : fastActT k p' W twoTau k₀ 0 W₀ t₀ := by
      rcases hact with h | ⟨rfl, h | h⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, Or.inl (Nat.zero_le _)⟩
      · omega
    have hB := hBaseT k₀ hk₀ W₀ hW₀ t₀ ht₀ hact'
    cases k₀ with
    | zero => exact hB
    | succ k' =>
      by_cases hk' : k' < K
      · have hnePrev : dpIdx pMax Wmax twoT k (p' + 1) W twoTau ≠
            dpIdx pMax Wmax twoT k' pMax W₀ t₀ := by
          refine dpIdx_ne (Nat.succ_le_of_lt hp') hWle htLe le_rfl hW₀ ht₀ ?_
          left
          rcases hact' with h | ⟨rfl, _⟩ <;> omega
        have hltPrev : dpIdx pMax Wmax twoT k' pMax W₀ t₀ < stT.1.size := by
          rw [hszT1]
          exact dpIdx_lt_tableSize hk' le_rfl hW₀ ht₀
        simpa [hk', arrGetM_arrSetM_ne _ hltPrev hnePrev] using hB
      · simpa [hk'] using hB
  · intro k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀ hact
    dsimp only
    have hltOut : dpIdx pMax Wmax twoT k₀ (p₀ + 1) W₀ t₀ < stT.1.size := by
      rw [hszT1]
      exact dpIdx_lt_tableSize hk₀ (Nat.succ_le_of_lt hp₀) hW₀ ht₀
    have hltOut2 : dpIdx pMax Wmax twoT k₀ (p₀ + 1) W₀ t₀ < stT.2.size := by
      rw [hszT2]; rw [hszT1] at hltOut; exact hltOut
    have hltWo : dpIdx pMax Wmax twoT k₀ p₀ W₀ t₀ < stT.1.size := by
      rw [hszT1]
      exact dpIdx_lt_tableSize hk₀ (le_of_lt hp₀) hW₀ ht₀
    have hltWo1 : dpIdx pMax Wmax twoT k₀ (p₀ + 1) (W₀ - (p₀ + 1))
        (t₀ - scaleWeight lam (p₀ + 1)) < stT.1.size := by
      rw [hszT1]
      exact dpIdx_lt_tableSize hk₀ (Nat.succ_le_of_lt hp₀)
        ((Nat.sub_le _ _).trans hW₀) ((Nat.sub_le _ _).trans ht₀)
    have hneWo : dpIdx pMax Wmax twoT k (p' + 1) W twoTau ≠
        dpIdx pMax Wmax twoT k₀ p₀ W₀ t₀ := by
      refine dpIdx_ne (Nat.succ_le_of_lt hp') hWle htLe (le_of_lt hp₀) hW₀ ht₀ ?_
      rcases hact with h | ⟨rfl, h | ⟨_, _⟩⟩
      · exact Or.inl (Ne.symm (Nat.ne_of_lt h))
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inl (by omega))
    have hnePrev : p₀ + 1 ≤ W₀ →
        dpIdx pMax Wmax twoT k (p' + 1) W twoTau ≠
        dpIdx pMax Wmax twoT k₀ (p₀ + 1) (W₀ - (p₀ + 1))
          (t₀ - scaleWeight lam (p₀ + 1)) := by
      intro _
      refine dpIdx_ne (Nat.succ_le_of_lt hp') hWle htLe
        (Nat.succ_le_of_lt hp₀) ((Nat.sub_le _ _).trans hW₀)
        ((Nat.sub_le _ _).trans ht₀) ?_
      rcases hact with h | ⟨rfl, h | ⟨_, hwt⟩⟩
      · exact Or.inl (Ne.symm (Nat.ne_of_lt h))
      · exact Or.inr (Or.inl (by omega))
      · have hpEq : p₀ = p' := by omega
        subst hpEq
        rcases hwt with hw | ⟨rfl, _⟩
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inl (by omega)))
    rw [arrGetM_arrSetM_ne _ hltWo hneWo]
    have hWithOneCongr :
        (if p₀ + 1 ≤ W₀ ∧ scaleWeight lam (p₀ + 1) ≤ t₀ then
          ((arrGetM (arrSetM stT.1 (dpIdx pMax Wmax twoT k (p' + 1) W twoTau)
            bestVal).ret (dpIdx pMax Wmax twoT k₀ (p₀ + 1) (W₀ - (p₀ + 1))
            (t₀ - scaleWeight lam (p₀ + 1)))).ret).map
            (· + cap ⟨p₀, lt_of_lt_of_le hp₀ hpMax⟩ ⟨k₀, hk₀⟩)
        else none) =
        (if p₀ + 1 ≤ W₀ ∧ scaleWeight lam (p₀ + 1) ≤ t₀ then
          ((arrGetM stT.1 (dpIdx pMax Wmax twoT k₀ (p₀ + 1) (W₀ - (p₀ + 1))
            (t₀ - scaleWeight lam (p₀ + 1)))).ret).map
            (· + cap ⟨p₀, lt_of_lt_of_le hp₀ hpMax⟩ ⟨k₀, hk₀⟩)
        else none) := by
      split_ifs with hcond
      · rw [arrGetM_arrSetM_ne _ hltWo1 (hnePrev hcond.1)]
      · rfl
    rw [hWithOneCongr]
    by_cases heq : k₀ = k ∧ p₀ = p' ∧ W₀ = W ∧ t₀ = twoTau
    · obtain ⟨hkEq, hpEq, hWEq, htEq⟩ := heq
      have hIdxEq : dpIdx pMax Wmax twoT k₀ (p₀ + 1) W₀ t₀ =
          dpIdx pMax Wmax twoT k (p' + 1) W twoTau := by
        simp [hkEq, hpEq, hWEq, htEq]
      rw [hIdxEq, arrGetM_arrSetM_eq _ hdstLt1, arrGetM_arrSetM_eq _ hdstLt2]
      simp only [hkEq, hpEq, hWEq, htEq]
      exact ⟨rfl, rfl⟩
    · have hneOut : dpIdx pMax Wmax twoT k (p' + 1) W twoTau ≠
          dpIdx pMax Wmax twoT k₀ (p₀ + 1) W₀ t₀ :=
        dpIdx_ne (Nat.succ_le_of_lt hp') hWle htLe
          (Nat.succ_le_of_lt hp₀) hW₀ ht₀
          (by contrapose! heq
              exact ⟨heq.1.symm, Nat.succ_injective heq.2.1.symm, heq.2.2.1.symm, heq.2.2.2.symm⟩)
      rw [arrGetM_arrSetM_ne _ hltOut hneOut, arrGetM_arrSetM_ne _ hltOut2 hneOut]
      have hact' : fastActT k p' W twoTau k₀ (p₀ + 1) W₀ t₀ := by
        rcases hact with h | ⟨rfl, h | ⟨_, hwt⟩⟩
        · exact Or.inl h
        · exact Or.inr ⟨rfl, Or.inl (by omega)⟩
        · have hpEq : p₀ = p' := by omega
          subst hpEq
          refine Or.inr ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩
          rcases hwt with hw | ⟨rfl, ht'⟩
          · exact Or.inl hw
          · exact Or.inr ⟨rfl, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ht')
              fun h ↦ heq ⟨rfl, rfl, rfl, h⟩⟩
      exact hStepT k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀ hact'

private theorem dpFillFastWStep_inv {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P)
    {k : ℕ} (hk : k < K) {p' : ℕ} (hp' : p' < pMax) {W : ℕ} (hWle : W ≤ Wmax)
    (stW : Array (Option ℕ) × Array Bool)
    (hInvW : fastInvState cap demand lam pMax Wmax twoT hpMax (fastActW k p' W) stW) :
    fastInvState cap demand lam pMax Wmax twoT hpMax (fastActW k p' (W + 1))
      (dpFillFastWStepM cap pMax Wmax twoT hpMax k p'
        (scaleWeight lam (p' + 1)) (p' + 1) W stW).ret := by
  have hInvT0 : fastInvState cap demand lam pMax Wmax twoT hpMax (fastActT k p' W 0) stW := by
    refine ⟨hInvW.1, hInvW.2.1, ?_, ?_⟩
    · intro k₀ hk₀ W₀ hW₀ t₀ ht₀ hact
      apply hInvW.2.2.1 k₀ hk₀ W₀ hW₀ t₀ ht₀
      rcases hact with h | ⟨rfl, _⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, Or.inl (Nat.zero_le _)⟩
    · intro k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀ hact
      apply hInvW.2.2.2 k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀
      rcases hact with h | ⟨rfl, h | ⟨hpeq, hw | ⟨_, ht0⟩⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, Or.inl h⟩
      · exact Or.inr ⟨rfl, Or.inr ⟨by omega, hw⟩⟩
      · exact absurd ht0 (Nat.not_lt_zero _)
  rw [dpFillFastWStepM_ret]
  have hTloop := forNatM_ret_spec (twoT + 1) stW _
    (fun tLim stT ↦ fastInvState cap demand lam pMax Wmax twoT hpMax (fastActT k p' W tLim) stT)
    hInvT0
    (fun twoTau htwoTau stT hInvT ↦
      dpFillFastCell_inv cap demand lam pMax Wmax twoT hpMax hk hp' hWle
        (Nat.lt_succ_iff.mp htwoTau) stT hInvT)
  refine ⟨hTloop.1, hTloop.2.1, ?_, ?_⟩
  · intro k₀ hk₀ W₀ hW₀ t₀ ht₀ hact
    apply hTloop.2.2.1 k₀ hk₀ W₀ hW₀ t₀ ht₀
    rcases hact with h | ⟨rfl, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, Or.inl (Nat.zero_le _)⟩
  · intro k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀ hact
    apply hTloop.2.2.2 k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀
    rcases hact with h | ⟨rfl, h | ⟨hpeq, hw⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, Or.inl h⟩
    · refine Or.inr ⟨rfl, Or.inr ⟨hpeq, ?_⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hw with hw' | rfl
      · exact Or.inl hw'
      · exact Or.inr ⟨rfl, Nat.lt_succ_of_le ht₀⟩

private theorem dpFillFastPStep_inv {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P)
    {k : ℕ} (hk : k < K) {p' : ℕ} (hp' : p' < pMax)
    (stP : Array (Option ℕ) × Array Bool)
    (hInvP : fastInvState cap demand lam pMax Wmax twoT hpMax (fastActP k p') stP) :
    fastInvState cap demand lam pMax Wmax twoT hpMax (fastActP k (p' + 1))
      (dpFillFastPStepM cap lam pMax Wmax twoT hpMax k p' stP).ret := by
  have hInvW0 : fastInvState cap demand lam pMax Wmax twoT hpMax (fastActW k p' 0) stP := by
    refine ⟨hInvP.1, hInvP.2.1, ?_, ?_⟩
    · intro k₀ hk₀ W₀ hW₀ t₀ ht₀ hact
      apply hInvP.2.2.1 k₀ hk₀ W₀ hW₀ t₀ ht₀
      rcases hact with h | ⟨rfl, _⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, Nat.zero_le _⟩
    · intro k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀ hact
      apply hInvP.2.2.2 k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀
      rcases hact with h | ⟨rfl, h | ⟨_, hw0⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, h⟩
      · exact absurd hw0 (Nat.not_lt_zero _)
  rw [dpFillFastPStepM_ret]
  have hWloop := forNatM_ret_spec (Wmax + 1) stP _
    (fun WLim stW ↦ fastInvState cap demand lam pMax Wmax twoT hpMax (fastActW k p' WLim) stW)
    hInvW0
    (fun W hW stW hInvW ↦
      dpFillFastWStep_inv cap demand lam pMax Wmax twoT hpMax hk hp' (Nat.lt_succ_iff.mp hW)
        stW hInvW)
  refine ⟨hWloop.1, hWloop.2.1, ?_, ?_⟩
  · intro k₀ hk₀ W₀ hW₀ t₀ ht₀ hact
    apply hWloop.2.2.1 k₀ hk₀ W₀ hW₀ t₀ ht₀
    rcases hact with h | ⟨rfl, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, Or.inl (Nat.zero_le _)⟩
  · intro k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀ hact
    apply hWloop.2.2.2 k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀
    rcases hact with h | ⟨rfl, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨rfl, ?_⟩
      rcases eq_or_lt_of_le h with heq | hlt
      · exact Or.inr ⟨heq, Nat.lt_succ_of_le hW₀⟩
      · exact Or.inl (Nat.lt_succ_iff.mp hlt)

private theorem dpFillFastKStep_inv {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P)
    {k : ℕ} (hk : k < K) (st : Array (Option ℕ) × Array Bool)
    (hInvK : fastInvState cap demand lam pMax Wmax twoT hpMax (fastActK k) st) :
    fastInvState cap demand lam pMax Wmax twoT hpMax (fastActK (k + 1))
      (dpFillFastKStepM cap demand lam pMax Wmax twoT hpMax k st).ret := by
  obtain ⟨hsz1, hsz2, hBase0, hStep0⟩ := hInvK
  have hBase := dpFillBasePM_spec demand pMax Wmax twoT k hk st.1 hsz1
  set tBase := (dpFillBasePM demand pMax Wmax twoT k st.1).ret
  have hInvP0 : fastInvState cap demand lam pMax Wmax twoT hpMax (fastActP k 0) (tBase, st.2) := by
    refine ⟨hBase.1, hsz2, ?_, ?_⟩
    · intro k₀ hk₀ W₀ hW₀ t₀ ht₀ hact
      rw [hBase.2 k₀ hk₀ 0 (Nat.zero_le _) W₀ hW₀ t₀ ht₀]
      rcases hact with hk0 | ⟨hkeq, _⟩
      · have hne : k₀ ≠ k := Nat.ne_of_lt hk0
        simp only [hne, false_and, ↓reduceIte]
        rw [hBase0 k₀ hk₀ W₀ hW₀ t₀ ht₀ hk0]
        cases k₀ with
        | zero => rfl
        | succ k' =>
          by_cases hk' : k' < K
          · have hne' : k' ≠ k := by omega
            have hprev := hBase.2 k' hk' pMax le_rfl W₀ hW₀ t₀ ht₀
            simp only [hne', false_and, ↓reduceIte] at hprev
            simp only [hk', ↓reduceDIte, hprev]
          · simp only [hk', ↓reduceDIte]
      · subst hkeq
        cases k₀ with
        | zero => rfl
        | succ k' =>
          by_cases hk' : k' < K
          · have hne' : k' ≠ k' + 1 := Nat.ne_of_lt (Nat.lt_succ_self k')
            have hprev := hBase.2 k' hk' pMax le_rfl W₀ hW₀ t₀ ht₀
            simp only [hne', false_and, ↓reduceIte] at hprev
            simp only [and_self, ↓reduceIte, baseCellVal_succ, hk', ↓reduceDIte, hprev]
          · simp only [and_self, ↓reduceIte, baseCellVal_succ, hk', ↓reduceDIte]
    · intro k₀ hk₀ p' hp' W₀ hW₀ t₀ ht₀ hact
      have hk0 : k₀ < k := by
        rcases hact with h | ⟨_, h⟩
        · exact h
        · omega
      have hne0 : p' + 1 ≠ 0 := Nat.succ_ne_zero p'
      have h1 := hBase.2 k₀ hk₀ (p' + 1) (Nat.succ_le_of_lt hp') W₀ hW₀ t₀ ht₀
      have h2 := hBase.2 k₀ hk₀ p' (le_of_lt hp') W₀ hW₀ t₀ ht₀
      have h3 := hBase.2 k₀ hk₀ (p' + 1) (Nat.succ_le_of_lt hp')
        (W₀ - (p' + 1)) ((Nat.sub_le _ _).trans hW₀)
        (t₀ - scaleWeight lam (p' + 1)) ((Nat.sub_le _ _).trans ht₀)
      simp only [Nat.ne_of_lt hk0, false_and, ↓reduceIte, hne0, and_false] at h1 h2 h3
      dsimp only
      rw [h1, h2, h3]
      exact hStep0 k₀ hk₀ p' hp' W₀ hW₀ t₀ ht₀ hk0
  rw [dpFillFastKStepM_ret]
  have hPloop := forNatM_ret_spec pMax (tBase, st.2) _
    (fun pLim stP ↦ fastInvState cap demand lam pMax Wmax twoT hpMax (fastActP k pLim) stP)
    hInvP0
    (fun p' hp' stP hInvP ↦
      dpFillFastPStep_inv cap demand lam pMax Wmax twoT hpMax hk hp' stP hInvP)
  refine ⟨hPloop.1, hPloop.2.1, ?_, ?_⟩
  · intro k₀ hk₀ W₀ hW₀ t₀ ht₀ hact
    apply hPloop.2.2.1 k₀ hk₀ W₀ hW₀ t₀ ht₀
    rcases Nat.lt_succ_iff_lt_or_eq.mp hact with hlt | rfl
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, Nat.zero_le _⟩
  · intro k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀ hact
    apply hPloop.2.2.2 k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀
    rcases Nat.lt_succ_iff_lt_or_eq.mp hact with hlt | rfl
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, Nat.succ_le_of_lt hp₀⟩

/-- Exact array-cell characterization of `dpFillFastM`. -/
theorem dpFillFastM_spec_arr {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) :
    let res := (dpFillFastM cap demand lam pMax Wmax twoT hpMax).ret
    res.1.size = dpTableSize K pMax Wmax twoT ∧
    res.2.size = dpTableSize K pMax Wmax twoT ∧
    (∀ (k : ℕ) (_hk : k < K) (W : ℕ) (_hW : W ≤ Wmax) (t : ℕ) (_ht : t ≤ twoT),
      (arrGetM res.1 (dpIdx pMax Wmax twoT k 0 W t)).ret =
        match k with
        | 0 => some 0
        | k' + 1 =>
          if hk' : k' < K then
            if optGe (arrGetM res.1 (dpIdx pMax Wmax twoT k' pMax W t)).ret (demand ⟨k', hk'⟩)
            then some 0 else none
          else none) ∧
    (∀ (k : ℕ) (hk : k < K) (p' : ℕ) (hp' : p' < pMax)
        (W : ℕ) (_hW : W ≤ Wmax) (t : ℕ) (_ht : t ≤ twoT),
      let without := (arrGetM res.1 (dpIdx pMax Wmax twoT k p' W t)).ret
      let w := scaleWeight lam (p' + 1)
      let q : Fin P := ⟨p', lt_of_lt_of_le hp' hpMax⟩
      let withOne :=
        if p' + 1 ≤ W ∧ w ≤ t then
          ((arrGetM res.1 (dpIdx pMax Wmax twoT k (p' + 1) (W - (p' + 1)) (t - w))).ret).map
            (· + cap q ⟨k, hk⟩)
        else none
      (arrGetM res.1 (dpIdx pMax Wmax twoT k (p' + 1) W t)).ret = maxOpt without withOne ∧
      (arrGetM res.2 (dpIdx pMax Wmax twoT k (p' + 1) W t)).ret =
        match without, withOne with
        | _, none => false
        | none, some _ => true
        | some u, some v => decide (u < v)) := by
  rw [dpFillFastM_ret_eq]
  have h0 : fastInvState cap demand lam pMax Wmax twoT hpMax (fastActK 0)
      ((mkArrayM (dpTableSize K pMax Wmax twoT) (none : Option ℕ)).ret,
       (mkArrayM (dpTableSize K pMax Wmax twoT) false).ret) :=
    ⟨mkArrayM_size _ _, mkArrayM_size _ _,
      fun _ _ _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  have hKloop := forNatM_ret_spec K _ _
    (fun kLim st ↦ fastInvState cap demand lam pMax Wmax twoT hpMax (fastActK kLim) st)
    h0
    (fun k hk st hInvK ↦
      dpFillFastKStep_inv cap demand lam pMax Wmax twoT hpMax hk st hInvK)
  exact ⟨hKloop.1, hKloop.2.1,
    fun k hk W hW t ht ↦ hKloop.2.2.1 k hk W hW t ht hk,
    fun k hk p' hp' W hW t ht ↦ hKloop.2.2.2 k hk p' hp' W hW t ht hk⟩

private theorem dpFillJLoopInner_spec (w twoTau c m : ℕ) (fVal : ℕ → Option ℕ) :
    let best := (forNatM m ((none : Option ℕ), (none : Option ℕ))
      fun j (bestVal, bestJ) ↦
        if j * w ≤ twoTau then
          let cand := (fVal j).map (· + j * c)
          let nextVal := maxOpt bestVal cand
          let nextJ :=
            match bestVal, cand with
            | _, none => bestJ
            | none, some _ => some j
            | some u, some v => if u < v then some j else bestJ
          ⟨(nextVal, nextJ), 0⟩
        else ⟨(bestVal, bestJ), 0⟩).ret
    best.1 = (List.range m).foldl
      (fun acc j ↦ if j * w ≤ twoTau then maxOpt acc ((fVal j).map (· + j * c)) else acc) none ∧
    ∀ v, best.1 = some v →
      ∃ j < m, best.2 = some j ∧ j * w ≤ twoTau ∧
        ∃ vPrev, fVal j = some vPrev ∧ v = vPrev + j * c := by
  refine forNatM_ret_spec m ((none : Option ℕ), (none : Option ℕ)) _
    (fun r best ↦
      best.1 = (List.range r).foldl
        (fun acc j ↦ if j * w ≤ twoTau then maxOpt acc ((fVal j).map (· + j * c)) else acc) none ∧
      ∀ v, best.1 = some v →
        ∃ j < r, best.2 = some j ∧ j * w ≤ twoTau ∧
          ∃ vPrev, fVal j = some vPrev ∧ v = vPrev + j * c)
    ⟨rfl, fun _ h ↦ by simp at h⟩
    (fun j _ ⟨bestVal, bestJ⟩ ⟨hFold, hWit⟩ ↦ by
      dsimp only at hFold hWit
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hFold]
      by_cases hsc : j * w ≤ twoTau
      · simp only [hsc, ↓reduceIte]
        refine ⟨trivial, fun v hv ↦ ?_⟩
        cases hfv : fVal j with
        | none =>
          simp only [hfv, Option.map_none] at hv ⊢
          have hbe : bestVal = some v := by
            cases bestVal with
            | none => cases hv
            | some val => exact hv
          obtain ⟨j', hj', hJ, hsc', vP, hf', hv'⟩ := hWit v hbe
          exact ⟨j', Nat.lt_succ_of_lt hj', hJ, hsc', vP, hf', hv'⟩
        | some vPrev =>
          simp only [hfv, Option.map_some] at hv ⊢
          cases hbv : bestVal with
          | none =>
            simp only [hbv, maxOpt_none_left, Option.some.injEq] at hv
            exact ⟨j, Nat.lt_succ_self j, rfl, hsc, vPrev, hfv, hv.symm⟩
          | some u =>
            simp only [hbv, maxOpt_some_some, Option.some.injEq] at hv
            by_cases hlt : u < vPrev + j * c
            · have hmax : max u (vPrev + j * c) = vPrev + j * c := max_eq_right hlt.le
              simp only [hlt, ↓reduceIte, hmax] at hv ⊢
              exact ⟨j, Nat.lt_succ_self j, rfl, hsc, vPrev, hfv, hv.symm⟩
            · have hmax : max u (vPrev + j * c) = u := max_eq_left (Nat.le_of_not_gt hlt)
              simp only [hlt, ↓reduceIte, hmax] at hv ⊢
              obtain ⟨j', hj', hJ, hsc', vP, hf', hv'⟩ := hWit u hbv
              exact ⟨j', Nat.lt_succ_of_lt hj', hJ, hsc', vP, hf', hv ▸ hv'⟩
      · simp only [hsc, ↓reduceIte]
        refine ⟨trivial, fun v hv ↦ ?_⟩
        obtain ⟨j', hj', hJ, hsc', vP, hf', hv'⟩ := hWit v hv
        exact ⟨j', Nat.lt_succ_of_lt hj', hJ, hsc', vP, hf', hv'⟩)

private def jLoopFoldVal {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) (arr : Array (Option ℕ))
    (k : ℕ) (hk : k < K) (p' : ℕ) (hp' : p' < pMax) (W t : ℕ) : Option ℕ :=
  (List.range (W / (p' + 1) + 1)).foldl
    (fun acc j ↦
      if j * scaleWeight lam (p' + 1) ≤ t then
        maxOpt acc
          ((arrGetM arr (dpIdx pMax Wmax twoT k p'
            (W - j * (p' + 1)) (t - j * scaleWeight lam (p' + 1)))).ret.map
            (· + j * cap ⟨p', lt_of_lt_of_le hp' hpMax⟩ ⟨k, hk⟩))
      else acc)
    none

private def jLoopWit {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) (tArr pArr : Array (Option ℕ))
    (k : ℕ) (hk : k < K) (p' : ℕ) (hp' : p' < pMax) (W t : ℕ) : Prop :=
  ∀ v, (arrGetM tArr (dpIdx pMax Wmax twoT k (p' + 1) W t)).ret = some v →
    ∃ j ≤ W / (p' + 1),
      (arrGetM pArr (dpIdx pMax Wmax twoT k (p' + 1) W t)).ret = some j ∧
      j * scaleWeight lam (p' + 1) ≤ t ∧
      ∃ vPrev,
        (arrGetM tArr (dpIdx pMax Wmax twoT k p'
          (W - j * (p' + 1)) (t - j * scaleWeight lam (p' + 1)))).ret = some vPrev ∧
        v = vPrev + j * cap ⟨p', lt_of_lt_of_le hp' hpMax⟩ ⟨k, hk⟩

private theorem jLoopFoldVal_congr {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) (a₁ a₂ : Array (Option ℕ))
    (k : ℕ) (hk : k < K) (p' : ℕ) (hp' : p' < pMax) (W t : ℕ)
    (h : ∀ j,
      (arrGetM a₁ (dpIdx pMax Wmax twoT k p'
        (W - j * (p' + 1)) (t - j * scaleWeight lam (p' + 1)))).ret =
      (arrGetM a₂ (dpIdx pMax Wmax twoT k p'
        (W - j * (p' + 1)) (t - j * scaleWeight lam (p' + 1)))).ret) :
    jLoopFoldVal cap lam pMax Wmax twoT hpMax a₁ k hk p' hp' W t =
      jLoopFoldVal cap lam pMax Wmax twoT hpMax a₂ k hk p' hp' W t := by
  unfold jLoopFoldVal
  congr 1
  funext acc j
  rw [h j]

private def jLoopInvState {P K : ℕ} (cap : Fin P → Fin K → ℕ) (demand : Fin K → ℕ)
    (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P)
    (active : ℕ → ℕ → ℕ → ℕ → Prop) (st : Array (Option ℕ) × Array (Option ℕ)) : Prop :=
  let sz := dpTableSize K pMax Wmax twoT
  st.1.size = sz ∧ st.2.size = sz ∧
  (∀ (k₀ : ℕ) (_hk₀ : k₀ < K) (W₀ : ℕ) (_hW₀ : W₀ ≤ Wmax) (t₀ : ℕ) (_ht₀ : t₀ ≤ twoT),
    active k₀ 0 W₀ t₀ →
    (arrGetM st.1 (dpIdx pMax Wmax twoT k₀ 0 W₀ t₀)).ret =
      match k₀ with
      | 0 => some 0
      | k' + 1 =>
        if hk' : k' < K then
          if optGe (arrGetM st.1 (dpIdx pMax Wmax twoT k' pMax W₀ t₀)).ret
              (demand ⟨k', hk'⟩)
          then some 0 else none
        else none) ∧
  (∀ (k₀ : ℕ) (hk₀ : k₀ < K) (p' : ℕ) (hp' : p' < pMax)
      (W₀ : ℕ) (_hW₀ : W₀ ≤ Wmax) (t₀ : ℕ) (_ht₀ : t₀ ≤ twoT),
    active k₀ (p' + 1) W₀ t₀ →
    (arrGetM st.1 (dpIdx pMax Wmax twoT k₀ (p' + 1) W₀ t₀)).ret =
      jLoopFoldVal cap lam pMax Wmax twoT hpMax st.1 k₀ hk₀ p' hp' W₀ t₀ ∧
    jLoopWit cap lam pMax Wmax twoT hpMax st.1 st.2 k₀ hk₀ p' hp' W₀ t₀)

private def jLoopActK (kLim : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop := fun k₀ _ _ _ ↦ k₀ < kLim

private def jLoopActP (k pLim : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop :=
  fun k₀ p₀ _ _ ↦ k₀ < k ∨ (k₀ = k ∧ p₀ ≤ pLim)

private def jLoopActW (k p' WLim : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop :=
  fun k₀ p₀ W₀ _ ↦ k₀ < k ∨ (k₀ = k ∧ (p₀ ≤ p' ∨ (p₀ = p' + 1 ∧ W₀ < WLim)))

private def jLoopActT (k p' W tLim : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop :=
  fun k₀ p₀ W₀ t₀ ↦
    k₀ < k ∨ (k₀ = k ∧ (p₀ ≤ p' ∨ (p₀ = p' + 1 ∧ (W₀ < W ∨ (W₀ = W ∧ t₀ < tLim)))))

private theorem dpFillJLoopCell_inv {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P)
    {k : ℕ} (hk : k < K) {p' : ℕ} (hp' : p' < pMax)
    {W : ℕ} (hWle : W ≤ Wmax) {twoTau : ℕ} (htLe : twoTau ≤ twoT)
    (stT : Array (Option ℕ) × Array (Option ℕ))
    (hInvT : jLoopInvState cap demand lam pMax Wmax twoT hpMax
      (jLoopActT k p' W twoTau) stT) :
    jLoopInvState cap demand lam pMax Wmax twoT hpMax
      (jLoopActT k p' W (twoTau + 1))
      (dpFillJLoopCellM cap pMax Wmax twoT hpMax k p'
        (scaleWeight lam (p' + 1)) (p' + 1) W twoTau stT).ret := by
  obtain ⟨hszT1, hszT2, hBaseT, hStepT⟩ := hInvT
  have hdstLt1 : dpIdx pMax Wmax twoT k (p' + 1) W twoTau < stT.1.size := by
    rw [hszT1]
    exact dpIdx_lt_tableSize hk (Nat.succ_le_of_lt hp') hWle htLe
  have hdstLt2 : dpIdx pMax Wmax twoT k (p' + 1) W twoTau < stT.2.size := by
    rw [hszT2]; rw [hszT1] at hdstLt1; exact hdstLt1
  rw [dpFillJLoopCellM_ret cap lam pMax Wmax twoT hpMax hk hp' W twoTau stT]
  dsimp only
  set q : Fin P := ⟨p', lt_of_lt_of_le hp' hpMax⟩
  set w := scaleWeight lam (p' + 1)
  set fVal : ℕ → Option ℕ := fun j ↦
    (arrGetM stT.1 (dpIdx pMax Wmax twoT k p' (W - j * (p' + 1)) (twoTau - j * w))).ret
  set best := (forNatM (W / (p' + 1) + 1) ((none : Option ℕ), (none : Option ℕ))
    fun j (bestVal, bestJ) ↦
      if j * w ≤ twoTau then
        let cand := (fVal j).map (· + j * cap q ⟨k, hk⟩)
        let nextVal := maxOpt bestVal cand
        let nextJ :=
          match bestVal, cand with
          | _, none => bestJ
          | none, some _ => some j
          | some u, some v => if u < v then some j else bestJ
        ⟨(nextVal, nextJ), 0⟩
      else ⟨(bestVal, bestJ), 0⟩).ret
  refine ⟨by simpa [arrSetM_size] using hszT1, by simpa [arrSetM_size] using hszT2, ?_, ?_⟩
  · intro k₀ hk₀ W₀ hW₀ t₀ ht₀ hact
    have hneDst : dpIdx pMax Wmax twoT k (p' + 1) W twoTau ≠
        dpIdx pMax Wmax twoT k₀ 0 W₀ t₀ :=
      dpIdx_ne (Nat.succ_le_of_lt hp') hWle htLe (Nat.zero_le _) hW₀ ht₀
        (Or.inr (Or.inl (Nat.succ_ne_zero p')))
    have hlt0 : dpIdx pMax Wmax twoT k₀ 0 W₀ t₀ < stT.1.size := by
      rw [hszT1]
      exact dpIdx_lt_tableSize hk₀ (Nat.zero_le _) hW₀ ht₀
    rw [arrGetM_arrSetM_ne _ hlt0 hneDst]
    have hact' : jLoopActT k p' W twoTau k₀ 0 W₀ t₀ := by
      rcases hact with h | ⟨rfl, h | h⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, Or.inl (Nat.zero_le _)⟩
      · omega
    have hB := hBaseT k₀ hk₀ W₀ hW₀ t₀ ht₀ hact'
    cases k₀ with
    | zero => exact hB
    | succ k' =>
      by_cases hk' : k' < K
      · have hnePrev : dpIdx pMax Wmax twoT k (p' + 1) W twoTau ≠
            dpIdx pMax Wmax twoT k' pMax W₀ t₀ := by
          refine dpIdx_ne (Nat.succ_le_of_lt hp') hWle htLe le_rfl hW₀ ht₀ ?_
          left
          rcases hact' with h | ⟨rfl, _⟩ <;> omega
        have hltPrev : dpIdx pMax Wmax twoT k' pMax W₀ t₀ < stT.1.size := by
          rw [hszT1]
          exact dpIdx_lt_tableSize hk' le_rfl hW₀ ht₀
        simpa [hk', arrGetM_arrSetM_ne _ hltPrev hnePrev] using hB
      · simpa [hk'] using hB
  · intro k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀ hact
    dsimp (config := { zeta := false, zetaDelta := false }) only
    have hltOut : dpIdx pMax Wmax twoT k₀ (p₀ + 1) W₀ t₀ < stT.1.size := by
      rw [hszT1]
      exact dpIdx_lt_tableSize hk₀ (Nat.succ_le_of_lt hp₀) hW₀ ht₀
    have hltOut2 : dpIdx pMax Wmax twoT k₀ (p₀ + 1) W₀ t₀ < stT.2.size := by
      rw [hszT2]; rw [hszT1] at hltOut; exact hltOut
    have hneSub : ∀ j,
        dpIdx pMax Wmax twoT k (p' + 1) W twoTau ≠
        dpIdx pMax Wmax twoT k₀ p₀ (W₀ - j * (p₀ + 1)) (t₀ - j * scaleWeight lam (p₀ + 1)) := by
      intro j
      refine dpIdx_ne (Nat.succ_le_of_lt hp') hWle htLe (le_of_lt hp₀)
        ((Nat.sub_le _ _).trans hW₀) ((Nat.sub_le _ _).trans ht₀) ?_
      rcases hact with h | ⟨rfl, h | ⟨_, _⟩⟩
      · exact Or.inl (Ne.symm (Nat.ne_of_lt h))
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inl (by omega))
    have hltSub : ∀ j,
        dpIdx pMax Wmax twoT k₀ p₀ (W₀ - j * (p₀ + 1))
          (t₀ - j * scaleWeight lam (p₀ + 1)) < stT.1.size := by
      intro j
      rw [hszT1]
      exact dpIdx_lt_tableSize hk₀ (le_of_lt hp₀)
        ((Nat.sub_le _ _).trans hW₀) ((Nat.sub_le _ _).trans ht₀)
    have hSubEq : ∀ j,
        (arrGetM (arrSetM stT.1 (dpIdx pMax Wmax twoT k (p' + 1) W twoTau) best.1).ret
          (dpIdx pMax Wmax twoT k₀ p₀ (W₀ - j * (p₀ + 1))
            (t₀ - j * scaleWeight lam (p₀ + 1)))).ret =
        (arrGetM stT.1
          (dpIdx pMax Wmax twoT k₀ p₀ (W₀ - j * (p₀ + 1))
            (t₀ - j * scaleWeight lam (p₀ + 1)))).ret :=
      fun j ↦ arrGetM_arrSetM_ne _ (hltSub j) (hneSub j) _
    have hfoldCongr := jLoopFoldVal_congr cap lam pMax Wmax twoT hpMax
      (arrSetM stT.1 (dpIdx pMax Wmax twoT k (p' + 1) W twoTau) best.1).ret
      stT.1 k₀ hk₀ p₀ hp₀ W₀ t₀ hSubEq
    by_cases heq : k₀ = k ∧ p₀ = p' ∧ W₀ = W ∧ t₀ = twoTau
    · rcases heq with ⟨rfl, rfl, rfl, rfl⟩
      rw [arrGetM_arrSetM_eq _ hdstLt1]
      have hInner := dpFillJLoopInner_spec w t₀ (cap q ⟨k₀, hk⟩) (W₀ / (p₀ + 1) + 1) fVal
      dsimp only [best, fVal, w, q] at hInner hfoldCongr hSubEq ⊢
      refine ⟨?_, ?_⟩
      · calc
          _ = jLoopFoldVal cap lam pMax Wmax twoT hpMax stT.1 k₀ hk₀ p₀ hp₀ W₀ t₀ := by
            unfold jLoopFoldVal
            exact hInner.1
          _ = _ := hfoldCongr.symm
      · intro v hv
        rw [arrGetM_arrSetM_eq _ hdstLt1] at hv
        rw [arrGetM_arrSetM_eq _ hdstLt2]
        obtain ⟨j, hjLt, hJ, hsc, vPrev, hvP, hvv⟩ := hInner.2 v hv
        refine ⟨j, Nat.lt_succ_iff.mp hjLt, hJ, hsc, vPrev, ?_, hvv⟩
        exact (hSubEq j).symm ▸ hvP
    · have hneOut : dpIdx pMax Wmax twoT k (p' + 1) W twoTau ≠
          dpIdx pMax Wmax twoT k₀ (p₀ + 1) W₀ t₀ :=
        dpIdx_ne (Nat.succ_le_of_lt hp') hWle htLe
          (Nat.succ_le_of_lt hp₀) hW₀ ht₀
          (by contrapose! heq
              exact ⟨heq.1.symm, Nat.succ_injective heq.2.1.symm, heq.2.2.1.symm, heq.2.2.2.symm⟩)
      rw [arrGetM_arrSetM_ne _ hltOut hneOut]
      have hact' : jLoopActT k p' W twoTau k₀ (p₀ + 1) W₀ t₀ := by
        rcases hact with h | ⟨rfl, h | ⟨_, hwt⟩⟩
        · exact Or.inl h
        · exact Or.inr ⟨rfl, Or.inl (by omega)⟩
        · have hpEq : p₀ = p' := by omega
          subst hpEq
          refine Or.inr ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩
          rcases hwt with hw | ⟨rfl, ht'⟩
          · exact Or.inl hw
          · exact Or.inr ⟨rfl, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ht')
              fun h ↦ heq ⟨rfl, rfl, rfl, h⟩⟩
      obtain ⟨hF, hW⟩ := hStepT k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀ hact'
      refine ⟨hF.trans hfoldCongr.symm, fun v hv ↦ ?_⟩
      unfold jLoopWit at hW
      rw [arrGetM_arrSetM_ne _ hltOut hneOut] at hv
      rw [arrGetM_arrSetM_ne _ hltOut2 hneOut]
      obtain ⟨j, hj, hpk, hsc, vPrev, hvP, hvv⟩ := hW v hv
      exact ⟨j, hj, hpk, hsc, vPrev, (hSubEq j).symm ▸ hvP, hvv⟩

private theorem dpFillJLoopWStep_inv {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P)
    {k : ℕ} (hk : k < K) {p' : ℕ} (hp' : p' < pMax) {W : ℕ} (hWle : W ≤ Wmax)
    (stW : Array (Option ℕ) × Array (Option ℕ))
    (hInvW : jLoopInvState cap demand lam pMax Wmax twoT hpMax (jLoopActW k p' W) stW) :
    jLoopInvState cap demand lam pMax Wmax twoT hpMax (jLoopActW k p' (W + 1))
      (dpFillJLoopWStepM cap pMax Wmax twoT hpMax k p'
        (scaleWeight lam (p' + 1)) (p' + 1) W stW).ret := by
  have hInvT0 : jLoopInvState cap demand lam pMax Wmax twoT hpMax (jLoopActT k p' W 0) stW := by
    refine ⟨hInvW.1, hInvW.2.1, ?_, ?_⟩
    · intro k₀ hk₀ W₀ hW₀ t₀ ht₀ hact
      apply hInvW.2.2.1 k₀ hk₀ W₀ hW₀ t₀ ht₀
      rcases hact with h | ⟨rfl, _⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, Or.inl (Nat.zero_le _)⟩
    · intro k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀ hact
      apply hInvW.2.2.2 k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀
      rcases hact with h | ⟨rfl, h | ⟨hpeq, hw | ⟨_, ht0⟩⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, Or.inl h⟩
      · exact Or.inr ⟨rfl, Or.inr ⟨by omega, hw⟩⟩
      · exact absurd ht0 (Nat.not_lt_zero _)
  rw [dpFillJLoopWStepM_ret]
  have hTloop := forNatM_ret_spec (twoT + 1) stW _
    (fun tLim stT ↦ jLoopInvState cap demand lam pMax Wmax twoT hpMax (jLoopActT k p' W tLim) stT)
    hInvT0
    (fun twoTau htwoTau stT hInvT ↦
      dpFillJLoopCell_inv cap demand lam pMax Wmax twoT hpMax hk hp' hWle
        (Nat.lt_succ_iff.mp htwoTau) stT hInvT)
  refine ⟨hTloop.1, hTloop.2.1, ?_, ?_⟩
  · intro k₀ hk₀ W₀ hW₀ t₀ ht₀ hact
    apply hTloop.2.2.1 k₀ hk₀ W₀ hW₀ t₀ ht₀
    rcases hact with h | ⟨rfl, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, Or.inl (Nat.zero_le _)⟩
  · intro k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀ hact
    apply hTloop.2.2.2 k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀
    rcases hact with h | ⟨rfl, h | ⟨hpeq, hw⟩⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, Or.inl h⟩
    · refine Or.inr ⟨rfl, Or.inr ⟨hpeq, ?_⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hw with hw' | rfl
      · exact Or.inl hw'
      · exact Or.inr ⟨rfl, Nat.lt_succ_of_le ht₀⟩

private theorem dpFillJLoopPStep_inv {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P)
    {k : ℕ} (hk : k < K) {p' : ℕ} (hp' : p' < pMax)
    (stP : Array (Option ℕ) × Array (Option ℕ))
    (hInvP : jLoopInvState cap demand lam pMax Wmax twoT hpMax (jLoopActP k p') stP) :
    jLoopInvState cap demand lam pMax Wmax twoT hpMax (jLoopActP k (p' + 1))
      (dpFillJLoopPStepM cap lam pMax Wmax twoT hpMax k p' stP).ret := by
  have hInvW0 : jLoopInvState cap demand lam pMax Wmax twoT hpMax (jLoopActW k p' 0) stP := by
    refine ⟨hInvP.1, hInvP.2.1, ?_, ?_⟩
    · intro k₀ hk₀ W₀ hW₀ t₀ ht₀ hact
      apply hInvP.2.2.1 k₀ hk₀ W₀ hW₀ t₀ ht₀
      rcases hact with h | ⟨rfl, _⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, Nat.zero_le _⟩
    · intro k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀ hact
      apply hInvP.2.2.2 k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀
      rcases hact with h | ⟨rfl, h | ⟨_, hw0⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, h⟩
      · exact absurd hw0 (Nat.not_lt_zero _)
  rw [dpFillJLoopPStepM_ret]
  have hWloop := forNatM_ret_spec (Wmax + 1) stP _
    (fun WLim stW ↦ jLoopInvState cap demand lam pMax Wmax twoT hpMax (jLoopActW k p' WLim) stW)
    hInvW0
    (fun W hW stW hInvW ↦
      dpFillJLoopWStep_inv cap demand lam pMax Wmax twoT hpMax hk hp' (Nat.lt_succ_iff.mp hW)
        stW hInvW)
  refine ⟨hWloop.1, hWloop.2.1, ?_, ?_⟩
  · intro k₀ hk₀ W₀ hW₀ t₀ ht₀ hact
    apply hWloop.2.2.1 k₀ hk₀ W₀ hW₀ t₀ ht₀
    rcases hact with h | ⟨rfl, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, Or.inl (Nat.zero_le _)⟩
  · intro k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀ hact
    apply hWloop.2.2.2 k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀
    rcases hact with h | ⟨rfl, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨rfl, ?_⟩
      rcases eq_or_lt_of_le h with heq | hlt
      · exact Or.inr ⟨heq, Nat.lt_succ_of_le hW₀⟩
      · exact Or.inl (Nat.lt_succ_iff.mp hlt)

private theorem dpFillJLoopKStep_inv {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P)
    {k : ℕ} (hk : k < K) (st : Array (Option ℕ) × Array (Option ℕ))
    (hInvK : jLoopInvState cap demand lam pMax Wmax twoT hpMax (jLoopActK k) st) :
    jLoopInvState cap demand lam pMax Wmax twoT hpMax (jLoopActK (k + 1))
      (dpFillJLoopKStepM cap demand lam pMax Wmax twoT hpMax k st).ret := by
  obtain ⟨hsz1, hsz2, hBase0, hStep0⟩ := hInvK
  have hBase := dpFillBasePM_spec demand pMax Wmax twoT k hk st.1 hsz1
  set tBase := (dpFillBasePM demand pMax Wmax twoT k st.1).ret
  have hInvP0 :
      jLoopInvState cap demand lam pMax Wmax twoT hpMax (jLoopActP k 0) (tBase, st.2) := by
    refine ⟨hBase.1, hsz2, ?_, ?_⟩
    · intro k₀ hk₀ W₀ hW₀ t₀ ht₀ hact
      rw [hBase.2 k₀ hk₀ 0 (Nat.zero_le _) W₀ hW₀ t₀ ht₀]
      rcases hact with hk0 | ⟨hkeq, _⟩
      · have hne : k₀ ≠ k := Nat.ne_of_lt hk0
        simp only [hne, false_and, ↓reduceIte]
        rw [hBase0 k₀ hk₀ W₀ hW₀ t₀ ht₀ hk0]
        cases k₀ with
        | zero => rfl
        | succ k' =>
          by_cases hk' : k' < K
          · have hne' : k' ≠ k := by omega
            have hprev := hBase.2 k' hk' pMax le_rfl W₀ hW₀ t₀ ht₀
            simp only [hne', false_and, ↓reduceIte] at hprev
            simp only [hk', ↓reduceDIte, hprev]
          · simp only [hk', ↓reduceDIte]
      · subst hkeq
        cases k₀ with
        | zero => rfl
        | succ k' =>
          by_cases hk' : k' < K
          · have hne' : k' ≠ k' + 1 := Nat.ne_of_lt (Nat.lt_succ_self k')
            have hprev := hBase.2 k' hk' pMax le_rfl W₀ hW₀ t₀ ht₀
            simp only [hne', false_and, ↓reduceIte] at hprev
            simp only [and_self, ↓reduceIte, baseCellVal_succ, hk', ↓reduceDIte, hprev]
          · simp only [and_self, ↓reduceIte, baseCellVal_succ, hk', ↓reduceDIte]
    · intro k₀ hk₀ p' hp' W₀ hW₀ t₀ ht₀ hact
      have hk0 : k₀ < k := by
        rcases hact with h | ⟨_, h⟩
        · exact h
        · omega
      have h1 := hBase.2 k₀ hk₀ (p' + 1) (Nat.succ_le_of_lt hp') W₀ hW₀ t₀ ht₀
      simp only [Nat.ne_of_lt hk0, false_and, ↓reduceIte] at h1
      have hSubB : ∀ j,
          (arrGetM tBase (dpIdx pMax Wmax twoT k₀ p'
            (W₀ - j * (p' + 1)) (t₀ - j * scaleWeight lam (p' + 1)))).ret =
          (arrGetM st.1 (dpIdx pMax Wmax twoT k₀ p'
            (W₀ - j * (p' + 1)) (t₀ - j * scaleWeight lam (p' + 1)))).ret := by
        intro j
        have hj := hBase.2 k₀ hk₀ p' (le_of_lt hp')
          (W₀ - j * (p' + 1)) ((Nat.sub_le _ _).trans hW₀)
          (t₀ - j * scaleWeight lam (p' + 1)) ((Nat.sub_le _ _).trans ht₀)
        simp only [Nat.ne_of_lt hk0, false_and, ↓reduceIte] at hj
        exact hj
      have hfoldCongr :=
        jLoopFoldVal_congr cap lam pMax Wmax twoT hpMax tBase st.1 k₀ hk₀ p' hp' W₀ t₀ hSubB
      obtain ⟨hF, hW⟩ := hStep0 k₀ hk₀ p' hp' W₀ hW₀ t₀ ht₀ hk0
      refine ⟨h1.trans (hF.trans hfoldCongr.symm), fun v hv ↦ ?_⟩
      unfold jLoopWit at hW
      rw [h1] at hv
      obtain ⟨j, hj, hpk, hsc, vPrev, hvP, hvv⟩ := hW v hv
      exact ⟨j, hj, hpk, hsc, vPrev, (hSubB j).symm ▸ hvP, hvv⟩
  rw [dpFillJLoopKStepM_ret]
  have hPloop := forNatM_ret_spec pMax (tBase, st.2) _
    (fun pLim stP ↦ jLoopInvState cap demand lam pMax Wmax twoT hpMax (jLoopActP k pLim) stP)
    hInvP0
    (fun p' hp' stP hInvP ↦
      dpFillJLoopPStep_inv cap demand lam pMax Wmax twoT hpMax hk hp' stP hInvP)
  refine ⟨hPloop.1, hPloop.2.1, ?_, ?_⟩
  · intro k₀ hk₀ W₀ hW₀ t₀ ht₀ hact
    apply hPloop.2.2.1 k₀ hk₀ W₀ hW₀ t₀ ht₀
    rcases Nat.lt_succ_iff_lt_or_eq.mp hact with hlt | rfl
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, Nat.zero_le _⟩
  · intro k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀ hact
    apply hPloop.2.2.2 k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀
    rcases Nat.lt_succ_iff_lt_or_eq.mp hact with hlt | rfl
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, Nat.succ_le_of_lt hp₀⟩

/-- Exact array-cell characterization of `dpFillJLoopM`. -/
theorem dpFillJLoopM_spec_arr {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) :
    let res := (dpFillJLoopM cap demand lam pMax Wmax twoT hpMax).ret
    res.1.size = dpTableSize K pMax Wmax twoT ∧
    res.2.size = dpTableSize K pMax Wmax twoT ∧
    (∀ (k : ℕ) (_hk : k < K) (W : ℕ) (_hW : W ≤ Wmax) (t : ℕ) (_ht : t ≤ twoT),
      (arrGetM res.1 (dpIdx pMax Wmax twoT k 0 W t)).ret =
        match k with
        | 0 => some 0
        | k' + 1 =>
          if hk' : k' < K then
            if optGe (arrGetM res.1 (dpIdx pMax Wmax twoT k' pMax W t)).ret (demand ⟨k', hk'⟩)
            then some 0 else none
          else none) ∧
    (∀ (k : ℕ) (hk : k < K) (p' : ℕ) (hp' : p' < pMax)
        (W : ℕ) (_hW : W ≤ Wmax) (t : ℕ) (_ht : t ≤ twoT),
      let w := scaleWeight lam (p' + 1)
      let q : Fin P := ⟨p', lt_of_lt_of_le hp' hpMax⟩
      (arrGetM res.1 (dpIdx pMax Wmax twoT k (p' + 1) W t)).ret =
        (List.range (W / (p' + 1) + 1)).foldl
          (fun acc j ↦
            if j * w ≤ t then
              maxOpt acc
                ((arrGetM res.1
                    (dpIdx pMax Wmax twoT k p' (W - j * (p' + 1)) (t - j * w))).ret.map
                  (· + j * cap q ⟨k, hk⟩))
            else acc)
          none ∧
      ∀ v, (arrGetM res.1 (dpIdx pMax Wmax twoT k (p' + 1) W t)).ret = some v →
        ∃ j ≤ W / (p' + 1),
          (arrGetM res.2 (dpIdx pMax Wmax twoT k (p' + 1) W t)).ret = some j ∧
          j * w ≤ t ∧
          ∃ vPrev,
            (arrGetM res.1 (dpIdx pMax Wmax twoT k p' (W - j * (p' + 1)) (t - j * w))).ret =
              some vPrev ∧
            v = vPrev + j * cap q ⟨k, hk⟩) := by
  rw [dpFillJLoopM_ret_eq]
  have h0 : jLoopInvState cap demand lam pMax Wmax twoT hpMax (jLoopActK 0)
      ((mkArrayM (dpTableSize K pMax Wmax twoT) (none : Option ℕ)).ret,
       (mkArrayM (dpTableSize K pMax Wmax twoT) (none : Option ℕ)).ret) :=
    ⟨mkArrayM_size _ _, mkArrayM_size _ _,
      fun _ _ _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  have hKloop := forNatM_ret_spec K _ _
    (fun kLim st ↦ jLoopInvState cap demand lam pMax Wmax twoT hpMax (jLoopActK kLim) st)
    h0
    (fun k hk st hInvK ↦
      dpFillJLoopKStep_inv cap demand lam pMax Wmax twoT hpMax hk st hInvK)
  exact ⟨hKloop.1, hKloop.2.1,
    fun k hk W hW t ht ↦ hKloop.2.2.1 k hk W hW t ht hk,
    fun k hk p' hp' W hW t ht ↦ hKloop.2.2.2 k hk p' hp' W hW t ht hk⟩

private theorem sum_cap_packingOfArray_add {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (pMax : ℕ) (hpMax : pMax ≤ P) (sol : Array ℕ) (hsize : sol.size = pMax * K)
    {p' k : ℕ} (hp' : p' < pMax) (hk : k < K) (j : ℕ) :
    let sol' := (arrSetM sol (p' * K + k) ((arrGetM sol (p' * K + k)).ret + j)).ret
    let q0 : Fin P := ⟨p', lt_of_lt_of_le hp' hpMax⟩
    let k0 : Fin K := ⟨k, hk⟩
    (∀ k' : Fin K, k' ≠ k0 →
      ∑ q : Fin P, cap q k' * packingOfArray pMax sol' q k' =
        ∑ q : Fin P, cap q k' * packingOfArray pMax sol q k') ∧
    (∑ q : Fin P, cap q k0 * packingOfArray pMax sol' q k0 =
      (∑ q : Fin P, cap q k0 * packingOfArray pMax sol q k0) + j * cap q0 k0) := by
  have hidx : p' * K + k < sol.size := by
    rw [hsize]
    have h1 : p' * K + k < p' * K + K := Nat.add_lt_add_left hk (p' * K)
    have h2 : p' * K + K ≤ pMax * K := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right K hp'
    omega
  have hpa : packingOfArray pMax
      (arrSetM sol (p' * K + k) ((arrGetM sol (p' * K + k)).ret + j)).ret =
      fun p q ↦
        if p = ⟨p', lt_of_lt_of_le hp' hpMax⟩ ∧ q = ⟨k, hk⟩ then
          packingOfArray pMax sol p q + j
        else
          packingOfArray pMax sol p q := by
    rw [arrGetM_ret sol hidx]
    exact packingOfArray_add pMax hpMax sol hsize hp' hk j
  refine ⟨fun k' hne ↦ Finset.sum_congr rfl fun q _ ↦ ?_, ?_⟩
  · simp [hpa, hne]
  · have hsum : ∀ q : Fin P,
        cap q ⟨k, hk⟩ *
          packingOfArray pMax
            (arrSetM sol (p' * K + k) ((arrGetM sol (p' * K + k)).ret + j)).ret q ⟨k, hk⟩ =
        cap q ⟨k, hk⟩ * packingOfArray pMax sol q ⟨k, hk⟩ +
          if q = ⟨p', lt_of_lt_of_le hp' hpMax⟩ then
            j * cap ⟨p', lt_of_lt_of_le hp' hpMax⟩ ⟨k, hk⟩
          else 0 := by
      intro q
      by_cases hq : q = ⟨p', lt_of_lt_of_le hp' hpMax⟩
      · subst hq
        simp only [hpa, and_self, ↓reduceIte]
        ring
      · simp [hpa, hq]
    calc
      ∑ q : Fin P,
          cap q ⟨k, hk⟩ *
            packingOfArray pMax
              (arrSetM sol (p' * K + k) ((arrGetM sol (p' * K + k)).ret + j)).ret q ⟨k, hk⟩
        = ∑ q : Fin P, (cap q ⟨k, hk⟩ * packingOfArray pMax sol q ⟨k, hk⟩ +
            if q = ⟨p', lt_of_lt_of_le hp' hpMax⟩ then
              j * cap ⟨p', lt_of_lt_of_le hp' hpMax⟩ ⟨k, hk⟩
            else 0) := Finset.sum_congr rfl fun q _ ↦ hsum q
      _ = (∑ q : Fin P, cap q ⟨k, hk⟩ * packingOfArray pMax sol q ⟨k, hk⟩) +
            ∑ q : Fin P,
              (if q = ⟨p', lt_of_lt_of_le hp' hpMax⟩ then
                j * cap ⟨p', lt_of_lt_of_le hp' hpMax⟩ ⟨k, hk⟩
              else 0) := Finset.sum_add_distrib
      _ = (∑ q : Fin P, cap q ⟨k, hk⟩ * packingOfArray pMax sol q ⟨k, hk⟩) +
            j * cap ⟨p', lt_of_lt_of_le hp' hpMax⟩ ⟨k, hk⟩ := by
          congr 1
          rw [Finset.sum_eq_single ⟨p', lt_of_lt_of_le hp' hpMax⟩]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h

private def recInv {P K : ℕ} (hK : 0 < K) (cap : Fin P → Fin K → ℕ) (demand : Fin K → ℕ)
    (lam pMax : ℕ) (table : ℕ → ℕ → ℕ → ℕ → Option ℕ)
    (wInit twoTInit vInit : ℕ) (st : ℕ × ℕ × ℕ × ℕ × Array ℕ) : Prop :=
  let (p, k, W, twoTau, sol) := st
  let π : Packing P K := packingOfArray pMax sol
  let kLast : Fin K := ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
  sol.size = pMax * K ∧
  p ≤ pMax ∧
  k < K ∧
  W ≤ wInit ∧
  twoTau ≤ twoTInit ∧
  packingVolume π + W ≤ wInit ∧
  twiceScale lam π + twoTau ≤ twoTInit ∧
  (∀ (q : Fin P) (k' : Fin K), pMax ≤ q.val → π q k' = 0) ∧
  (∀ k' : Fin K, k < k'.val → k'.val < K - 1 → demand k' ≤ ∑ q : Fin P, cap q k' * π q k') ∧
  (k < K - 1 → ∑ q : Fin P, cap q kLast * π q kLast = vInit) ∧
  ∀ (hk : k < K), ∃ v, table p k W twoTau = some v ∧
    (k = K - 1 → (∑ q : Fin P, cap q kLast * π q kLast) + v = vInit) ∧
    (k < K - 1 → demand ⟨k, hk⟩ ≤ (∑ q : Fin P, cap q ⟨k, hk⟩ * π q ⟨k, hk⟩) + v)

private theorem recInv_init {P K : ℕ} (hK : 0 < K) (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax : ℕ) (table : ℕ → ℕ → ℕ → ℕ → Option ℕ)
    (wInit twoTInit vInit : ℕ)
    (htableInit : table pMax (K - 1) wInit twoTInit = some vInit) :
    recInv hK cap demand lam pMax table wInit twoTInit vInit
      (pMax, K - 1, wInit, twoTInit, (mkArrayM (pMax * K) 0).ret) := by
  have hpi : (packingOfArray pMax (mkArrayM (pMax * K) 0).ret : Packing P K) = fun _ _ ↦ 0 :=
    packingOfArray_mkArray pMax
  refine ⟨mkArrayM_size _ _, le_rfl, Nat.sub_lt hK Nat.one_pos, le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [packingVolume_eq_sum_swap]
    simp [hpi]
  · rw [twiceScale_eq_zero_of_forall _ _ (by simp [hpi])]
    simp
  · intro q k' _; simp [hpi]
  · intro k' hk' _; exact absurd hk' (Nat.not_lt_of_ge (Nat.le_pred_of_lt k'.isLt))
  · intro hlt; exact absurd hlt (lt_irrefl _)
  · intro _
    refine ⟨vInit, htableInit, ?_, fun hlt ↦ absurd hlt (lt_irrefl _)⟩
    intro _
    simp [hpi]

private def recPost {P K : ℕ} (hK : 0 < K) (cap : Fin P → Fin K → ℕ) (demand : Fin K → ℕ)
    (lam pMax wInit twoTInit vInit : ℕ) (π : Packing P K) : Prop :=
  (∀ (q : Fin P) (k' : Fin K), pMax ≤ q.val → π q k' = 0) ∧
  (∀ k' : Fin K, k'.val < K - 1 → demand k' ≤ ∑ q : Fin P, cap q k' * π q k') ∧
  (∑ q : Fin P, cap q ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ *
    π q ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = vInit) ∧
  packingVolume π ≤ wInit ∧
  twiceScale lam π ≤ twoTInit

private theorem recInv_finish {P K : ℕ} {hK : 0 < K} {cap : Fin P → Fin K → ℕ}
    {demand : Fin K → ℕ} {lam pMax Wmax twoT : ℕ} {table : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {wInit twoTInit vInit : ℕ} (hwInit : wInit ≤ Wmax) (htInit : twoTInit ≤ twoT)
    (hzero : ∀ W ≤ Wmax, ∀ t ≤ twoT, ∀ v, table 0 0 W t = some v → v = 0)
    {s : ℕ × ℕ × ℕ × ℕ × Array ℕ}
    (hinv : recInv hK cap demand lam pMax table wInit twoTInit vInit s)
    (hdone : s.1 = 0 ∧ s.2.1 = 0) :
    recPost hK cap demand lam pMax wInit twoTInit vInit (packingOfArray pMax s.2.2.2.2) := by
  rcases s with ⟨p, k, W, twoTau, sol⟩
  rcases hdone with ⟨rfl, rfl⟩
  rcases hinv with ⟨_, _, _, hWle, htle, hvol, hsc, hge, hgt, hlast, hcur⟩
  obtain ⟨v, htbl, hlastV, hzeroV⟩ := hcur hK
  have hv0 : v = 0 := hzero W (hWle.trans hwInit) twoTau (htle.trans htInit) v htbl
  subst hv0
  dsimp only
  refine ⟨hge, fun k' hk' ↦ ?_, ?_, by omega, by omega⟩
  · cases hk0 : k'.val with
    | zero =>
      have hkEq : k' = ⟨0, hK⟩ := Fin.ext hk0
      subst hkEq
      simpa using hzeroV hk'
    | succ m =>
      exact hgt k' (by omega) hk'
  · by_cases hK1 : 0 < K - 1
    · exact hlast hK1
    · have hk0 : 0 = K - 1 := by omega
      simpa using hlastV hk0

private theorem recInv_zero_succ {P K : ℕ} {hK : 0 < K} {cap : Fin P → Fin K → ℕ}
    {demand : Fin K → ℕ} {lam pMax Wmax twoT : ℕ} {table : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {wInit twoTInit vInit : ℕ} (hwInit : wInit ≤ Wmax) (htInit : twoTInit ≤ twoT)
    (hbase : ∀ (k' : ℕ) (hk' : k' + 1 < K) (W : ℕ), W ≤ Wmax → ∀ t, t ≤ twoT →
      ∀ v, table 0 (k' + 1) W t = some v →
        v = 0 ∧ ∃ vPrev, table pMax k' W t = some vPrev ∧
          demand ⟨k', Nat.lt_of_succ_lt hk'⟩ ≤ vPrev)
    {k' W twoTau : ℕ} {sol : Array ℕ}
    (hinv : recInv hK cap demand lam pMax table wInit twoTInit vInit (0, k' + 1, W, twoTau, sol)) :
    recInv hK cap demand lam pMax table wInit twoTInit vInit (pMax, k', W, twoTau, sol) := by
  rcases hinv with ⟨hsize, _, hkLt, hWle, htle, hvol, hsc, hge, hgt, hlast, hcur⟩
  obtain ⟨v, htbl, hlastV, hcurV⟩ := hcur hkLt
  obtain ⟨hv0, vPrev, htblPrev, hdemPrev⟩ :=
    hbase k' hkLt W (hWle.trans hwInit) twoTau (htle.trans htInit) v htbl
  subst hv0
  refine ⟨hsize, le_rfl, Nat.lt_of_succ_lt hkLt, hWle, htle, hvol, hsc, hge, ?_, ?_, ?_⟩
  · intro c hc hcLt
    rcases Nat.lt_or_eq_of_le hc with hlt' | heq
    · exact hgt c hlt' hcLt
    · have hcEq : c = ⟨k' + 1, hkLt⟩ := Fin.ext heq.symm
      subst hcEq
      simpa using hcurV hcLt
  · intro _
    by_cases hk1 : k' + 1 = K - 1
    · simpa using hlastV hk1
    · exact hlast (by omega)
  · intro _
    refine ⟨vPrev, htblPrev, fun hk1 ↦ absurd hk1 (by omega), fun _ ↦ ?_⟩
    exact le_trans hdemPrev (Nat.le_add_left _ _)

/-- Raw packing-recovery specification for `dpRecoverJLoopM`. -/
theorem dpRecoverJLoopM_spec_raw {P K : ℕ} (hK : 0 < K) (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P)
    (table : ℕ → ℕ → ℕ → ℕ → Option ℕ) (packArr : Array (Option ℕ))
    (wInit twoTInit vInit : ℕ) (hwInit : wInit ≤ Wmax) (htInit : twoTInit ≤ twoT)
    (htableInit : table pMax (K - 1) wInit twoTInit = some vInit)
    (hzero : ∀ W ≤ Wmax, ∀ t ≤ twoT, ∀ v, table 0 0 W t = some v → v = 0)
    (hbase : ∀ (k' : ℕ) (hk' : k' + 1 < K) (W : ℕ), W ≤ Wmax → ∀ t, t ≤ twoT →
      ∀ v, table 0 (k' + 1) W t = some v →
        v = 0 ∧ ∃ vPrev, table pMax k' W t = some vPrev ∧
          demand ⟨k', Nat.lt_of_succ_lt hk'⟩ ≤ vPrev)
    (hstep : ∀ (k : ℕ) (hk : k < K) (p' : ℕ) (hp' : p' < pMax) (W : ℕ), W ≤ Wmax →
      ∀ t, t ≤ twoT → ∀ v, table (p' + 1) k W t = some v →
        ∃ j ≤ W / (p' + 1),
          (arrGetM packArr (dpIdx pMax Wmax twoT k (p' + 1) W t)).ret = some j ∧
          j * scaleWeight lam (p' + 1) ≤ t ∧
          ∃ vPrev, table p' k (W - j * (p' + 1)) (t - j * scaleWeight lam (p' + 1)) = some vPrev ∧
            v = vPrev + j * cap ⟨p', lt_of_lt_of_le hp' hpMax⟩ ⟨k, hk⟩) :
    let π := (dpRecoverJLoopM P K lam pMax Wmax twoT packArr wInit twoTInit).ret
    (∀ (q : Fin P) (k' : Fin K), pMax ≤ q.val → π q k' = 0) ∧
    (∀ k' : Fin K, k'.val < K - 1 → demand k' ≤ ∑ q : Fin P, cap q k' * π q k') ∧
    (∑ q : Fin P, cap q ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ *
      π q ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = vInit) ∧
    packingVolume π ≤ wInit ∧
    twiceScale lam π ≤ twoTInit := by
  rw [dpRecoverJLoopM_ret_eq]
  let Inv := recInv hK cap demand lam pMax table wInit twoTInit vInit
  let Done : ℕ × ℕ × ℕ × ℕ × Array ℕ → Prop := fun s ↦ s.1 = 0 ∧ s.2.1 = 0
  let μ : ℕ × ℕ × ℕ × ℕ × Array ℕ → ℕ := fun (p, k, _, _, _) ↦ k * (pMax + 1) + p
  have hfuel : μ (pMax, K - 1, wInit, twoTInit, (mkArrayM (pMax * K) 0).ret) <
      K * (pMax + 1) + 1 := by
    dsimp only [μ]
    have hmul : (K - 1) * (pMax + 1) + pMax + 1 = K * (pMax + 1) := by
      calc
        (K - 1) * (pMax + 1) + pMax + 1 = (K - 1) * (pMax + 1) + (pMax + 1) := by omega
        _ = (K - 1 + 1) * (pMax + 1) := by ring
        _ = K * (pMax + 1) := by congr 1; omega
    omega
  obtain ⟨sFin, hsEq, hInvFin, hDoneFin, _⟩ := whileFuelM_spec
    (K * (pMax + 1) + 1)
    (pMax, K - 1, wInit, twoTInit, (mkArrayM (pMax * K) 0).ret)
    (dpRecoverJLoopStepM K lam pMax Wmax twoT packArr)
    Inv Done μ 21
    (recInv_init hK cap demand lam pMax table wInit twoTInit vInit htableInit)
    hfuel
    (fun ⟨p, k, W, twoTau, sol⟩ hInv ↦ by
      refine ⟨dpRecoverJLoopStepM_time_le K lam pMax Wmax twoT packArr _, ?_⟩
      cases p with
      | zero =>
        cases k with
        | zero =>
          rw [dpRecoverJLoopStepM_ret_zero_zero]
          exact ⟨rfl, rfl⟩
        | succ k' =>
          rw [dpRecoverJLoopStepM_ret_zero_succ]
          refine ⟨recInv_zero_succ hwInit htInit hbase hInv, ?_⟩
          dsimp only [μ]
          calc
            k' * (pMax + 1) + pMax < k' * (pMax + 1) + (pMax + 1) := by omega
            _ = (k' + 1) * (pMax + 1) + 0 := by ring
      | succ p' =>
        rw [dpRecoverJLoopStepM_ret_succ]
        rcases hInv with ⟨hsize, hpLe, hkLt, hWle, htle, hvol, hsc, hge, hgt, hlast, hcur⟩
        have hp' : p' < pMax := hpLe
        obtain ⟨v, htbl, hlastV, hcurV⟩ := hcur hkLt
        obtain ⟨j, hjDiv, hpack, hjSc, vPrev, htblPrev, hvEq⟩ :=
          hstep k hkLt p' hp' W (hWle.trans hwInit) twoTau (htle.trans htInit) v htbl
        rw [hpack]
        dsimp only
        have hjW : j * (p' + 1) ≤ W :=
          le_trans (Nat.mul_le_mul_right (p' + 1) hjDiv) (Nat.div_mul_le_self W (p' + 1))
        set sol' := (arrSetM sol (p' * K + k) ((arrGetM sol (p' * K + k)).ret + j)).ret
        have hsum := sum_cap_packingOfArray_add cap pMax hpMax sol hsize hp' hkLt j
        have hidx : p' * K + k < sol.size := by
          rw [hsize]
          have h1 : p' * K + k < p' * K + K := Nat.add_lt_add_left hkLt (p' * K)
          have h2 : p' * K + K ≤ pMax * K := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right K hp'
          omega
        have hpa : (packingOfArray pMax sol' : Packing P K) =
            fun p q ↦
              if p = ⟨p', lt_of_lt_of_le hp' hpMax⟩ ∧ q = ⟨k, hkLt⟩ then
                packingOfArray pMax sol p q + j
              else
                packingOfArray pMax sol p q := by
          change packingOfArray pMax
            (arrSetM sol (p' * K + k) ((arrGetM sol (p' * K + k)).ret + j)).ret = _
          rw [arrGetM_ret sol hidx]
          exact packingOfArray_add pMax hpMax sol hsize hp' hkLt j
        have hvol' : packingVolume (packingOfArray pMax sol' : Packing P K) =
            packingVolume (packingOfArray pMax sol : Packing P K) + (p' + 1) * j := by
          simpa [hpa] using packingVolume_single_add (packingOfArray pMax sol : Packing P K)
            ⟨p', lt_of_lt_of_le hp' hpMax⟩ ⟨k, hkLt⟩ j
        have hsc' : twiceScale lam (packingOfArray pMax sol' : Packing P K) =
            twiceScale lam (packingOfArray pMax sol : Packing P K) +
              scaleWeight lam (p' + 1) * j := by
          simpa [hpa] using twiceScale_single_add lam (packingOfArray pMax sol : Packing P K)
            ⟨p', lt_of_lt_of_le hp' hpMax⟩ ⟨k, hkLt⟩ j
        refine ⟨⟨?_, Nat.le_of_lt hp', hkLt, Nat.sub_le _ _ |>.trans hWle,
            Nat.sub_le _ _ |>.trans htle, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · simpa [sol', arrSetM_size] using hsize
        · have hjMul : (p' + 1) * j = j * (p' + 1) := Nat.mul_comm _ _
          omega
        · have hjScMul : scaleWeight lam (p' + 1) * j = j * scaleWeight lam (p' + 1) :=
            Nat.mul_comm _ _
          omega
        · intro q k' hq
          have hne : q ≠ ⟨p', lt_of_lt_of_le hp' hpMax⟩ := by
            intro h; have : q.val = p' := congrArg Fin.val h; omega
          simp [hpa, hne, hge q k' hq]
        · intro k' hk' hkLt'
          have hne : k' ≠ ⟨k, hkLt⟩ := by
            intro h; have : k'.val = k := congrArg Fin.val h; omega
          rw [hsum.1 k' hne]
          exact hgt k' hk' hkLt'
        · intro hk1
          have hne : (⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ : Fin K) ≠ ⟨k, hkLt⟩ := by
            intro h; have : K - 1 = k := congrArg Fin.val h; omega
          rw [hsum.1 _ hne]
          exact hlast hk1
        · intro hk'
          refine ⟨vPrev, htblPrev, fun hk1 ↦ ?_, fun hkLt1 ↦ ?_⟩
          · have hkeq : (⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ : Fin K) = ⟨k, hkLt⟩ :=
              Fin.ext hk1.symm
            rw [hkeq, hsum.2]
            have h1 := hlastV hk1
            rw [hkeq] at h1
            omega
          · have hkeq : (⟨k, hk'⟩ : Fin K) = ⟨k, hkLt⟩ := rfl
            rw [hkeq, hsum.2]
            have h1 := hcurV hkLt1
            omega
        · dsimp only [μ]; omega)
  rw [hsEq]
  exact recInv_finish hwInit htInit hzero hInvFin hDoneFin

/-- Raw packing-recovery specification for `dpRecoverFastM`. -/
theorem dpRecoverFastM_spec_raw {P K : ℕ} (hK : 0 < K) (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P)
    (table : ℕ → ℕ → ℕ → ℕ → Option ℕ) (takeArr : Array Bool)
    (wInit twoTInit vInit : ℕ) (hwInit : wInit ≤ Wmax) (htInit : twoTInit ≤ twoT)
    (htableInit : table pMax (K - 1) wInit twoTInit = some vInit)
    (hzero : ∀ W ≤ Wmax, ∀ t ≤ twoT, ∀ v, table 0 0 W t = some v → v = 0)
    (hbase : ∀ (k' : ℕ) (hk' : k' + 1 < K) (W : ℕ), W ≤ Wmax → ∀ t, t ≤ twoT →
      ∀ v, table 0 (k' + 1) W t = some v →
        v = 0 ∧ ∃ vPrev, table pMax k' W t = some vPrev ∧
          demand ⟨k', Nat.lt_of_succ_lt hk'⟩ ≤ vPrev)
    (hstep : ∀ (k : ℕ) (hk : k < K) (p' : ℕ) (hp' : p' < pMax) (W : ℕ), W ≤ Wmax →
      ∀ t, t ≤ twoT → ∀ v, table (p' + 1) k W t = some v →
        if (arrGetM takeArr (dpIdx pMax Wmax twoT k (p' + 1) W t)).ret && decide (p' + 1 ≤ W) then
          p' + 1 ≤ W ∧ scaleWeight lam (p' + 1) ≤ t ∧
          ∃ vPrev, table (p' + 1) k (W - (p' + 1)) (t - scaleWeight lam (p' + 1)) = some vPrev ∧
            v = vPrev + cap ⟨p', lt_of_lt_of_le hp' hpMax⟩ ⟨k, hk⟩
        else
          table p' k W t = some v) :
    let π := (dpRecoverFastM P K lam pMax Wmax twoT takeArr wInit twoTInit).ret
    (∀ (q : Fin P) (k' : Fin K), pMax ≤ q.val → π q k' = 0) ∧
    (∀ k' : Fin K, k'.val < K - 1 → demand k' ≤ ∑ q : Fin P, cap q k' * π q k') ∧
    (∑ q : Fin P, cap q ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ *
      π q ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = vInit) ∧
    packingVolume π ≤ wInit ∧
    twiceScale lam π ≤ twoTInit := by
  rw [dpRecoverFastM_ret_eq]
  let Inv := recInv hK cap demand lam pMax table wInit twoTInit vInit
  let Done : ℕ × ℕ × ℕ × ℕ × Array ℕ → Prop := fun s ↦ s.1 = 0 ∧ s.2.1 = 0
  let μ : ℕ × ℕ × ℕ × ℕ × Array ℕ → ℕ := fun (p, k, W, _, _) ↦ k * (pMax + 1) + p + W
  have hfuel : μ (pMax, K - 1, wInit, twoTInit, (mkArrayM (pMax * K) 0).ret) <
      K * (pMax + 1) + Wmax + 1 := by
    dsimp only [μ]
    have hmul : (K - 1) * (pMax + 1) + pMax + 1 = K * (pMax + 1) := by
      calc
        (K - 1) * (pMax + 1) + pMax + 1 = (K - 1) * (pMax + 1) + (pMax + 1) := by omega
        _ = (K - 1 + 1) * (pMax + 1) := by ring
        _ = K * (pMax + 1) := by congr 1; omega
    omega
  obtain ⟨sFin, hsEq, hInvFin, hDoneFin, _⟩ := whileFuelM_spec
    (K * (pMax + 1) + Wmax + 1)
    (pMax, K - 1, wInit, twoTInit, (mkArrayM (pMax * K) 0).ret)
    (dpRecoverFastStepM K lam pMax Wmax twoT takeArr)
    Inv Done μ 20
    (recInv_init hK cap demand lam pMax table wInit twoTInit vInit htableInit)
    hfuel
    (fun ⟨p, k, W, twoTau, sol⟩ hInv ↦ by
      refine ⟨dpRecoverFastStepM_time_le K lam pMax Wmax twoT takeArr _, ?_⟩
      cases p with
      | zero =>
        cases k with
        | zero =>
          rw [dpRecoverFastStepM_ret_zero_zero]
          exact ⟨rfl, rfl⟩
        | succ k' =>
          rw [dpRecoverFastStepM_ret_zero_succ]
          refine ⟨recInv_zero_succ hwInit htInit hbase hInv, ?_⟩
          dsimp only [μ]
          calc
            k' * (pMax + 1) + pMax + W < k' * (pMax + 1) + (pMax + 1) + W := by omega
            _ = (k' + 1) * (pMax + 1) + 0 + W := by ring
      | succ p' =>
        rw [dpRecoverFastStepM_ret_succ]
        rcases hInv with ⟨hsize, hpLe, hkLt, hWle, htle, hvol, hsc, hge, hgt, hlast, hcur⟩
        have hp' : p' < pMax := hpLe
        obtain ⟨v, htbl, hlastV, hcurV⟩ := hcur hkLt
        have hs := hstep k hkLt p' hp' W (hWle.trans hwInit) twoTau (htle.trans htInit) v htbl
        by_cases htake :
            ((arrGetM takeArr (dpIdx pMax Wmax twoT k (p' + 1) W twoTau)).ret &&
              decide (p' + 1 ≤ W)) = true
        · rw [htake] at hs ⊢
          obtain ⟨hpW, hscTau, vPrev, htblPrev, hvEq⟩ := hs
          set sol' := (arrSetM sol (p' * K + k) ((arrGetM sol (p' * K + k)).ret + 1)).ret
          have hsum := sum_cap_packingOfArray_add cap pMax hpMax sol hsize hp' hkLt 1
          have hidx : p' * K + k < sol.size := by
            rw [hsize]
            have h1 : p' * K + k < p' * K + K := Nat.add_lt_add_left hkLt (p' * K)
            have h2 : p' * K + K ≤ pMax * K := by
              rw [← Nat.succ_mul]
              exact Nat.mul_le_mul_right K hp'
            omega
          have hpa : (packingOfArray pMax sol' : Packing P K) =
              fun p q ↦
                if p = ⟨p', lt_of_lt_of_le hp' hpMax⟩ ∧ q = ⟨k, hkLt⟩ then
                  packingOfArray pMax sol p q + 1
                else
                  packingOfArray pMax sol p q := by
            change packingOfArray pMax
              (arrSetM sol (p' * K + k) ((arrGetM sol (p' * K + k)).ret + 1)).ret = _
            rw [arrGetM_ret sol hidx]
            exact packingOfArray_add pMax hpMax sol hsize hp' hkLt 1
          have hvol' : packingVolume (packingOfArray pMax sol' : Packing P K) =
              packingVolume (packingOfArray pMax sol : Packing P K) + (p' + 1) * 1 := by
            simpa [hpa] using packingVolume_single_add (packingOfArray pMax sol : Packing P K)
              ⟨p', lt_of_lt_of_le hp' hpMax⟩ ⟨k, hkLt⟩ 1
          have hsc' : twiceScale lam (packingOfArray pMax sol' : Packing P K) =
              twiceScale lam (packingOfArray pMax sol : Packing P K) +
                scaleWeight lam (p' + 1) * 1 := by
            simpa [hpa] using twiceScale_single_add lam (packingOfArray pMax sol : Packing P K)
              ⟨p', lt_of_lt_of_le hp' hpMax⟩ ⟨k, hkLt⟩ 1
          refine ⟨⟨?_, hpLe, hkLt, Nat.sub_le _ _ |>.trans hWle, Nat.sub_le _ _ |>.trans htle,
              ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
          · simpa [sol', arrSetM_size] using hsize
          · omega
          · omega
          · intro q k' hq
            have hne : q ≠ ⟨p', lt_of_lt_of_le hp' hpMax⟩ := by
              intro h; have : q.val = p' := congrArg Fin.val h; omega
            simp [hpa, hne, hge q k' hq]
          · intro k' hk' hkLt'
            have hne : k' ≠ ⟨k, hkLt⟩ := by
              intro h; have : k'.val = k := congrArg Fin.val h; omega
            rw [hsum.1 k' hne]
            exact hgt k' hk' hkLt'
          · intro hk1
            have hne : (⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ : Fin K) ≠ ⟨k, hkLt⟩ := by
              intro h; have : K - 1 = k := congrArg Fin.val h; omega
            rw [hsum.1 _ hne]
            exact hlast hk1
          · intro hk'
            refine ⟨vPrev, htblPrev, fun hk1 ↦ ?_, fun hkLt1 ↦ ?_⟩
            · have hkeq : (⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ : Fin K) = ⟨k, hkLt⟩ :=
                Fin.ext hk1.symm
              rw [hkeq, hsum.2]
              have h1 := hlastV hk1
              rw [hkeq] at h1
              omega
            · have hkeq : (⟨k, hk'⟩ : Fin K) = ⟨k, hkLt⟩ := rfl
              rw [hkeq, hsum.2]
              have h1 := hcurV hkLt1
              omega
          · dsimp only [μ]; omega
        · have htakeF :
              ((arrGetM takeArr (dpIdx pMax Wmax twoT k (p' + 1) W twoTau)).ret &&
                decide (p' + 1 ≤ W)) = false := Bool.eq_false_iff.mpr htake
          rw [htakeF] at hs ⊢
          refine ⟨⟨hsize, Nat.le_of_lt hp', hkLt, hWle, htle, hvol, hsc, hge, hgt, hlast, ?_⟩, ?_⟩
          · intro hk'
            exact ⟨v, hs, hlastV, hcurV⟩
          · dsimp only [μ]; omega)
  rw [hsEq]
  exact recInv_finish hwInit htInit hzero hInvFin hDoneFin

end Papers.arxiv_2401_00419
