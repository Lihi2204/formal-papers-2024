module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Nugent, Susana N. Gomes,
   Marie-Therese Wolfram, "Steering opinion dynamics through control of social networks",
   arXiv:2404.09849 (v1), https://arxiv.org/abs/2404.09849. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2404_09849.ControllabilityBasic

/-!
# Controllability from an Empty Initial Network (`arXiv:2404.09849v1`)

Formalizes the two-agent switching limit `F(T₁₂, T₂₁)`, Lemma A.1 (`\label{Lemma: F continuity}`,
`main.tex` lines 595–676), and Proposition 3.2
(`\label{Proposition: Controllability from empty intial network}`, `main.tex` lines 225–269) of
Nugent, Gomes, and Wolfram (`arXiv:2404.09849v1`) under standard Lean axioms.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2404_09849

/-! ### 1. Reflection Symmetry and Generic ODE Helpers -/

private def revNeg {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : ℝ := -x (Fin.rev i)
private def revMat {N : ℕ} (A : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  A (Fin.rev i) (Fin.rev j)

private lemma revNeg_revNeg {N : ℕ} (x : Fin N → ℝ) : revNeg (revNeg x) = x := by
  ext i; simp [revNeg]

private lemma revMat_revMat {N : ℕ} (A : Fin N → Fin N → ℝ) : revMat (revMat A) = A := by
  ext i j; simp [revMat]

private lemma isBoundedOpinion_revNeg {N : ℕ} {x : Fin N → ℝ} :
    IsBoundedOpinion (revNeg x) ↔ IsBoundedOpinion x := by
  simp only [isBoundedOpinion_iff, mem_Icc, revNeg]
  exact ⟨fun h i ↦ by
    have hi := h i.rev; rw [Fin.rev_rev] at hi; exact ⟨by linarith, by linarith⟩,
    fun h i ↦ ⟨by linarith [(h i.rev).2], by linarith [(h i.rev).1]⟩⟩

private lemma isNetworkWeight_revMat {N : ℕ} {w : Fin N → Fin N → ℝ} :
    IsNetworkWeight (revMat w) ↔ IsNetworkWeight w := by
  simp only [isNetworkWeight_iff, revMat]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j ↦ by simpa using h1 i.rev j.rev,
    fun i ↦ by simpa using h2 i.rev⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i j ↦ h1 _ _, fun i ↦ h2 _⟩⟩

private lemma isEmptyNetwork_revMat {N : ℕ} {w : Fin N → Fin N → ℝ} :
    IsEmptyNetwork (revMat w) ↔ IsEmptyNetwork w := by
  simp only [isEmptyNetwork_iff, revMat]
  exact ⟨fun h i j hij ↦ by simpa using h i.rev j.rev (Fin.rev_injective.ne hij),
    fun h i j hij ↦ h _ _ (Fin.rev_injective.ne hij)⟩

private lemma opinionDrift_revNeg {N : ℕ} (φ : ℝ → ℝ) (w : Fin N → Fin N → ℝ)
    (x : Fin N → ℝ) (i : Fin N) :
    opinionDrift φ (revMat w) (revNeg x) i = -opinionDrift φ w x (Fin.rev i) := by
  have hind : inDegree (revMat w) i = inDegree w (Fin.rev i) := by
    simpa [inDegree_apply, revMat] using Equiv.sum_comp (Fin.revPerm (n := N)) (w (Fin.rev i))
  simp only [opinionDrift_apply, hind, revMat, revNeg]
  have hpt : ∀ j : Fin N, w (Fin.rev i) (Fin.rev j) *
      φ |-x (Fin.rev j) - -x (Fin.rev i)| * (-x (Fin.rev j) - -x (Fin.rev i)) =
      -(w (Fin.rev i) (Fin.rev j) * φ |x (Fin.rev j) - x (Fin.rev i)| *
        (x (Fin.rev j) - x (Fin.rev i))) := fun j ↦ by
    rw [show |-x (Fin.rev j) - -x (Fin.rev i)| = |x (Fin.rev j) - x (Fin.rev i)| by
      rw [← abs_neg]; ring_nf]; ring
  have hsum : (∑ j : Fin N, w (Fin.rev i) (Fin.rev j) *
      φ |-x (Fin.rev j) - -x (Fin.rev i)| * (-x (Fin.rev j) - -x (Fin.rev i))) =
      -(∑ j : Fin N, w (Fin.rev i) j * φ |x j - x (Fin.rev i)| * (x j - x (Fin.rev i))) := by
    simp_rw [hpt, Finset.sum_neg_distrib]; congr 1
    exact Equiv.sum_comp (Fin.revPerm (n := N))
      (fun j ↦ w (Fin.rev i) j * φ |x j - x (Fin.rev i)| * (x j - x (Fin.rev i)))
  rw [hsum]; ring

private lemma isControlledODESolution_revNeg {N : ℕ} {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {u w : ℝ → Fin N → Fin N → ℝ} {x : ℝ → Fin N → ℝ}
    (hsol : IsControlledODESolution φ f u x w) :
    IsControlledODESolution φ f (fun t ↦ revMat (u t)) (fun t ↦ revNeg (x t))
      (fun t ↦ revMat (w t)) where
  valid_x t ht := isBoundedOpinion_revNeg.mpr (hsol.valid_x t ht)
  valid_w t ht := isNetworkWeight_revMat.mpr (hsol.valid_w t ht)
  cont_x i := (hsol.cont_x i.rev).neg; cont_w i j := hsol.cont_w i.rev j.rev
  deriv_x t ht i := by rw [opinionDrift_revNeg]; exact (hsol.deriv_x t ht i.rev).neg
  weight_int t ht i j hij := hsol.weight_int t ht i.rev j.rev (Fin.rev_injective.ne hij)

private lemma eq_init_of_row_weights_zero {N : ℕ} {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {u w : ℝ → Fin N → Fin N → ℝ} {x : ℝ → Fin N → ℝ}
    (hsol : IsControlledODESolution φ f u x w) (i : Fin N)
    (hw0 : ∀ r ≥ 0, ∀ j : Fin N, j ≠ i → w r i j = 0) {t : ℝ} (ht : 0 ≤ t) :
    x t i = x 0 i := by
  have hd : ∀ r ∈ Ioo (0 : ℝ) t, HasDerivWithinAt (fun s ↦ x s i) 0 (Ici 0) r := fun r hr ↦ by
    have hdrv := hsol.deriv_x r hr.1.le i
    rwa [opinionDrift_eq_sum_erase, Finset.sum_eq_zero fun j hj ↦ by
      rw [hw0 r hr.1.le j (Finset.ne_of_mem_erase hj), zero_mul, zero_mul], mul_zero] at hdrv
  have hc : ContinuousOn (fun s ↦ x s i) (Icc 0 t) := (hsol.cont_x i).mono Icc_subset_Ici_self
  linarith [sub_le_mul_of_hasDerivWithinAt_Ici le_rfl ht hc hd (fun _ _ ↦ le_rfl),
    mul_le_sub_of_hasDerivWithinAt_Ici le_rfl ht hc hd (fun _ _ ↦ le_rfl)]

private lemma tendsto_const_mul_exp_neg {A r τ : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ A * Real.exp (-r * (t - τ))) atTop (𝓝 0) :=
  (tendsto_exp_atBot.comp ((tendsto_atTop_add_const_right _ (-τ)
    tendsto_id).const_mul_atTop_of_neg (neg_neg_of_pos hr))).const_mul A |>.trans (by simp)

private lemma isControlledODESolution_const_zero_or_plus {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {s ℓ : ℝ → ℝ} {u_plus : ℝ}
    (hs0 : s 0 = 0) (hs_plus : 0 ≤ s u_plus) (hℓ_plus : ℓ u_plus ∈ Icc (0 : ℝ) 1)
    {x₀ : Fin N → ℝ} (hx₀ : IsBoundedOpinion x₀)
    {w₀ : Fin N → Fin N → ℝ} (hw₀ : IsNetworkWeight w₀)
    (u₀ : Fin N → Fin N → ℝ) (hu₀ : ∀ i j : Fin N, u₀ i j = 0 ∨ u₀ i j = u_plus) :
    let w : ℝ → Fin N → Fin N → ℝ :=
      fun t i j ↦ if i = j then 1 else constMemoryWeight s ℓ (u₀ i j) (w₀ i j) 0 t
    IsControlledODESolution φ (memoryControl s ℓ) (fun _ ↦ u₀)
      (opinionTrajectory φ w x₀) w := by
  classical
  let ℓ' : ℝ → ℝ := fun r ↦ if r = u_plus then ℓ u_plus else 0
  have hsol := isControlledODESolution_const_control hφ (s := s) (ℓ := ℓ') hx₀ hw₀ u₀
    (fun i j ↦ (hu₀ i j).elim (fun h ↦ h ▸ hs0.symm.le) (fun h ↦ h ▸ hs_plus))
    (fun i j ↦ by dsimp [ℓ']; split_ifs; exacts [hℓ_plus, ⟨le_rfl, zero_le_one⟩])
  rw [show (fun t i j ↦ if i = j then 1 else constMemoryWeight s ℓ' (u₀ i j) (w₀ i j) 0 t) =
      fun t i j ↦ if i = j then 1 else constMemoryWeight s ℓ (u₀ i j) (w₀ i j) 0 t from by
    ext t i j; by_cases hij : i = j <;> simp only [hij, ↓reduceIte]
    rcases hu₀ i j with h0 | hp
    · rw [h0, constMemoryWeight_zero _ _ _ _ _ hs0, constMemoryWeight_zero _ _ _ _ _ hs0]
    · simp [constMemoryWeight_apply, ℓ', hp]] at hsol
  have hm_eq : ∀ i j v, memoryControl s ℓ' (u₀ i j) v = memoryControl s ℓ (u₀ i j) v := by
    intro i j v; rcases hu₀ i j with h0 | hp
    · simp [memoryControl_apply, h0, hs0]
    · simp [memoryControl_apply, ℓ', hp]
  exact ⟨hsol.valid_x, hsol.valid_w, hsol.cont_x, hsol.cont_w, hsol.deriv_x,
    fun t ht i j hij ↦ by simpa only [hm_eq] using hsol.weight_int t ht i j hij⟩

private lemma isControlledODESolution_zero_control {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {s ℓ : ℝ → ℝ} {u_plus : ℝ}
    (hs0 : s 0 = 0) (hs_plus : 0 ≤ s u_plus) (hℓ_plus : ℓ u_plus ∈ Icc (0 : ℝ) 1)
    {x₀ : Fin N → ℝ} (hx₀ : IsBoundedOpinion x₀)
    {w₀ : Fin N → Fin N → ℝ} (hw₀ : IsNetworkWeight w₀) :
    IsControlledODESolution φ (memoryControl s ℓ) (fun _ _ _ ↦ 0)
      (opinionTrajectory φ (fun _ ↦ w₀) x₀) (fun _ ↦ w₀) := by
  have hsol := isControlledODESolution_const_zero_or_plus hφ hs0 hs_plus hℓ_plus hx₀ hw₀
    (fun _ _ ↦ 0) (fun _ _ ↦ Or.inl rfl)
  rwa [show (fun t (i j : Fin N) ↦ if i = j then 1 else
      constMemoryWeight s ℓ 0 (w₀ i j) 0 t) = fun _ ↦ w₀ from by
    ext t i j; by_cases hij : i = j
    · simp [hij, hw₀.diag]
    · simp only [hij, ↓reduceIte]; exact constMemoryWeight_zero _ _ _ _ _ hs0] at hsol

/-! ### 2. Two-Agent Switching Control and Asymptotic Consensus Limit `F(T₁₂, T₂₁)` -/

/-- Piecewise-constant edge-creation control for two agents, equal to `u_plus` on `(0, 1)` for
`t ≤ T₁₂`, `u_plus` on `(1, 0)` for `t ≤ T₂₁`, and `0` elsewhere. -/
noncomputable def twoAgentSwitchControl (u_plus T₁₂ T₂₁ : ℝ) (t : ℝ) (i j : Fin 2) : ℝ :=
  if i = 0 ∧ j = 1 then (if t ≤ T₁₂ then u_plus else 0)
  else if i = 1 ∧ j = 0 then (if t ≤ T₂₁ then u_plus else 0) else 0

theorem twoAgentSwitchControl_def (u_plus T₁₂ T₂₁ : ℝ) :
    twoAgentSwitchControl u_plus T₁₂ T₂₁ = fun t i j ↦
      if i = 0 ∧ j = 1 then (if t ≤ T₁₂ then u_plus else 0)
      else if i = 1 ∧ j = 0 then (if t ≤ T₂₁ then u_plus else 0) else 0 := by rfl

@[simp] theorem twoAgentSwitchControl_apply (u_plus T₁₂ T₂₁ t : ℝ) (i j : Fin 2) :
    twoAgentSwitchControl u_plus T₁₂ T₂₁ t i j =
      if i = 0 ∧ j = 1 then (if t ≤ T₁₂ then u_plus else 0)
      else if i = 1 ∧ j = 0 then (if t ≤ T₂₁ then u_plus else 0) else 0 := by rfl

theorem twoAgentSwitchControl_mem (u_plus T₁₂ T₂₁ t : ℝ) (i j : Fin 2) :
    twoAgentSwitchControl u_plus T₁₂ T₂₁ t i j = 0 ∨
      twoAgentSwitchControl u_plus T₁₂ T₂₁ t i j = u_plus := by
  rw [twoAgentSwitchControl_apply]; split_ifs <;> simp

/-- Explicit memory-weight trajectory induced by `twoAgentSwitchControl` from `w₀`. -/
noncomputable def twoAgentSwitchWeight (s ℓ : ℝ → ℝ) (u_plus T₁₂ T₂₁ : ℝ)
    (w₀ : Fin 2 → Fin 2 → ℝ) (t : ℝ) (i j : Fin 2) : ℝ :=
  if i = 0 ∧ j = 1 then constMemoryWeight s ℓ u_plus (w₀ 0 1) 0 (min t T₁₂)
  else if i = 1 ∧ j = 0 then constMemoryWeight s ℓ u_plus (w₀ 1 0) 0 (min t T₂₁) else 1

theorem twoAgentSwitchWeight_def (s ℓ : ℝ → ℝ) (u_plus T₁₂ T₂₁ : ℝ) (w₀ : Fin 2 → Fin 2 → ℝ) :
    twoAgentSwitchWeight s ℓ u_plus T₁₂ T₂₁ w₀ = fun t i j ↦
      if i = 0 ∧ j = 1 then constMemoryWeight s ℓ u_plus (w₀ 0 1) 0 (min t T₁₂)
      else if i = 1 ∧ j = 0 then constMemoryWeight s ℓ u_plus (w₀ 1 0) 0 (min t T₂₁)
      else 1 := by rfl

@[simp] theorem twoAgentSwitchWeight_apply (s ℓ : ℝ → ℝ) (u_plus T₁₂ T₂₁ : ℝ)
    (w₀ : Fin 2 → Fin 2 → ℝ) (t : ℝ) (i j : Fin 2) :
    twoAgentSwitchWeight s ℓ u_plus T₁₂ T₂₁ w₀ t i j =
      if i = 0 ∧ j = 1 then constMemoryWeight s ℓ u_plus (w₀ 0 1) 0 (min t T₁₂)
      else if i = 1 ∧ j = 0 then constMemoryWeight s ℓ u_plus (w₀ 1 0) 0 (min t T₂₁)
      else 1 := by rfl

theorem twoAgentSwitchWeight_zero {s ℓ : ℝ → ℝ} {u_plus T₁₂ T₂₁ : ℝ}
    {w₀ : Fin 2 → Fin 2 → ℝ} (hw₀ : IsNetworkWeight w₀) (hT₁₂ : 0 ≤ T₁₂) (hT₂₁ : 0 ≤ T₂₁) :
    twoAgentSwitchWeight s ℓ u_plus T₁₂ T₂₁ w₀ 0 = w₀ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [twoAgentSwitchWeight_apply, min_eq_left hT₁₂, min_eq_left hT₂₁, hw₀.diag]

private lemma switchScalar_cont_and_int (s ℓ : ℝ → ℝ) {u_plus w₀_ij T : ℝ}
    (hs0 : s 0 = 0) (hs : 0 ≤ s u_plus) (hℓ : ℓ u_plus ∈ Icc (0 : ℝ) 1)
    (hw₀ : w₀_ij ∈ Icc (0 : ℝ) 1) (hT : 0 ≤ T) :
    let g : ℝ → ℝ := fun t ↦ constMemoryWeight s ℓ u_plus w₀_ij 0 (min t T)
    let u_e : ℝ → ℝ := fun t ↦ if t ≤ T then u_plus else 0
    (∀ t ≥ 0, g t ∈ Icc (0 : ℝ) 1) ∧ ContinuousOn g (Ici 0) ∧
      ∀ t ≥ 0, IntervalIntegrable (fun r ↦ memoryControl s ℓ (u_e r) (g r)) volume 0 t ∧
        g t = g 0 + ∫ r in (0 : ℝ)..t, memoryControl s ℓ (u_e r) (g r) := by
  intro g u_e
  have hg_mem : ∀ t ≥ 0, g t ∈ Icc (0 : ℝ) 1 :=
    fun t ht ↦ constMemoryWeight_mem_Icc hs hℓ hw₀ (le_min ht hT)
  have hg_cont : Continuous g := (continuous_iff_continuousAt.mpr fun r ↦
    (hasDerivAt_constMemoryWeight s ℓ u_plus w₀_ij 0 r).continuousAt).comp
    (continuous_id.min continuous_const)
  refine ⟨hg_mem, hg_cont.continuousOn, fun t ht ↦
    intervalIntegrable_and_eq_integral_of_piecewise_hasDerivAt (bpts := [T])
      hg_cont.continuousOn ?_ ⟨s u_plus, ?_⟩ ?_ ht⟩
  · intro r _ hr; rcases lt_or_gt_of_ne (by simpa using hr : r ≠ T) with hlt | hgt
    · have hEv : g =ᶠ[𝓝 r] constMemoryWeight s ℓ u_plus w₀_ij 0 :=
        eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦ by dsimp [g]; rw [min_eq_left hy.le]
      simpa only [u_e, g, hlt.le, ↓reduceIte, min_eq_left hlt.le] using
        (hasDerivAt_constMemoryWeight s ℓ u_plus w₀_ij 0 r).congr_of_eventuallyEq hEv
    · have hEv : g =ᶠ[𝓝 r] fun _ ↦ constMemoryWeight s ℓ u_plus w₀_ij 0 T :=
        eventually_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ by dsimp [g]; rw [min_eq_right hy.le]
      simpa only [u_e, not_le.mpr hgt, ↓reduceIte, memoryControl_apply, hs0, zero_mul] using
        (hasDerivAt_const r (constMemoryWeight s ℓ u_plus w₀_ij 0 T)).congr_of_eventuallyEq hEv
  · intro r hr; dsimp [u_e]; split_ifs
    · rw [memoryControl_apply, abs_mul, abs_of_nonneg hs]
      exact mul_le_of_le_one_right hs (abs_le.mpr
        ⟨by linarith [hℓ.1, (hg_mem r hr).2], by linarith [hℓ.2, (hg_mem r hr).1]⟩)
    · simp [memoryControl_apply, hs0, hs]
  · intro a b hno; rcases le_or_gt b a with hab | hab
    · rw [Ioo_eq_empty_of_le hab]; exact continuousOn_empty _
    rcases (by by_contra h; push Not at h; exact hno T h (by simp) : T ≤ a ∨ b ≤ T) with hTa | hbT
    · exact (continuousOn_const (c := (0 : ℝ))).congr fun r hr ↦ by
        simp [u_e, not_le.mpr (hTa.trans_lt hr.1), memoryControl_apply, hs0]
    · exact (Continuous.continuousOn (by fun_prop : Continuous fun r ↦
        s u_plus * (ℓ u_plus - g r))).congr fun r hr ↦ by
          simp [u_e, hr.2.le.trans hbT, memoryControl_apply]

/-- `twoAgentSwitchWeight` and `opinionTrajectory` solve the coupled ODE system under
`twoAgentSwitchControl`. -/
theorem isControlledODESolution_twoAgentSwitch {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {s ℓ : ℝ → ℝ} {u_plus T₁₂ T₂₁ : ℝ}
    (hs0 : s 0 = 0) (hs_plus : 0 ≤ s u_plus) (hℓ_plus : ℓ u_plus ∈ Icc (0 : ℝ) 1)
    (hT₁₂ : 0 ≤ T₁₂) (hT₂₁ : 0 ≤ T₂₁) {x₀ : Fin 2 → ℝ} (hx₀ : IsBoundedOpinion x₀)
    {w₀ : Fin 2 → Fin 2 → ℝ} (hw₀ : IsNetworkWeight w₀) :
    let u := twoAgentSwitchControl u_plus T₁₂ T₂₁
    let w := twoAgentSwitchWeight s ℓ u_plus T₁₂ T₂₁ w₀
    IsControlledODESolution φ (memoryControl s ℓ) u (opinionTrajectory φ w x₀) w := by
  intro u w
  have h01 := switchScalar_cont_and_int s ℓ hs0 hs_plus hℓ_plus
    ((isNetworkWeight_iff.mp hw₀).1 0 1) hT₁₂
  have h10 := switchScalar_cont_and_int s ℓ hs0 hs_plus hℓ_plus
    ((isNetworkWeight_iff.mp hw₀).1 1 0) hT₂₁
  refine isControlledODESolution_opinionTrajectory hφ (memoryControl s ℓ) hx₀
    (fun t ht ↦ isNetworkWeight_iff.mpr ⟨fun i j ↦ ?_, fun i ↦ by fin_cases i <;> simp [w]⟩)
    (fun i j ↦ ?_) (fun t ht i j hij ↦ ?_)
  · fin_cases i <;> fin_cases j <;> simp only [w, twoAgentSwitchWeight_apply]
    exacts [⟨zero_le_one, le_rfl⟩, h01.1 t ht, h10.1 t ht, ⟨zero_le_one, le_rfl⟩]
  · fin_cases i <;> fin_cases j <;> simp only [w, twoAgentSwitchWeight_apply]
    exacts [continuousOn_const, h01.2.1, h10.2.1, continuousOn_const]
  · fin_cases i <;> fin_cases j <;>
      simp_all [u, w, twoAgentSwitchControl_apply, twoAgentSwitchWeight_apply]

/-- Asymptotic consensus limit `F(T₁₂, T₂₁) = lim_{t → ∞} x₀(t)` under `twoAgentSwitchControl`. -/
noncomputable def twoAgentLimit (φ s ℓ : ℝ → ℝ) (u_plus : ℝ) (x₀ : Fin 2 → ℝ)
    (w₀ : Fin 2 → Fin 2 → ℝ) (T₁₂ T₂₁ : ℝ) : ℝ :=
  ⨆ t : ℝ, opinionTrajectory φ (twoAgentSwitchWeight s ℓ u_plus T₁₂ T₂₁ w₀) x₀ (max 0 t) 0

theorem twoAgentLimit_def (φ s ℓ : ℝ → ℝ) (u_plus : ℝ) (x₀ : Fin 2 → ℝ)
    (w₀ : Fin 2 → Fin 2 → ℝ) (T₁₂ T₂₁ : ℝ) :
    twoAgentLimit φ s ℓ u_plus x₀ w₀ T₁₂ T₂₁ =
      ⨆ t : ℝ, opinionTrajectory φ (twoAgentSwitchWeight s ℓ u_plus T₁₂ T₂₁ w₀) x₀ (max 0 t) 0 :=
  by rfl

private lemma twoAgent_tendsto_limit {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {s ℓ : ℝ → ℝ} {u_plus T₁₂ T₂₁ : ℝ}
    (hs0 : s 0 = 0) (hs_plus : 0 ≤ s u_plus) (hℓ_plus : ℓ u_plus ∈ Icc (0 : ℝ) 1)
    (hT₁₂ : 0 ≤ T₁₂) (hT₂₁ : 0 ≤ T₂₁) {x₀ : Fin 2 → ℝ} (hx₀ : IsBoundedOpinion x₀)
    (hx₀_ord : x₀ 0 ≤ x₀ 1) {w₀ : Fin 2 → Fin 2 → ℝ} (hw₀ : IsNetworkWeight w₀) :
    let w := twoAgentSwitchWeight s ℓ u_plus T₁₂ T₂₁ w₀; let x := opinionTrajectory φ w x₀
    let L := twoAgentLimit φ s ℓ u_plus x₀ w₀ T₁₂ T₂₁
    (∀ t ≥ 0, x t 0 ≤ x t 1) ∧ MonotoneOn (fun t ↦ x t 0) (Ici 0) ∧
      AntitoneOn (fun t ↦ x t 1) (Ici 0) ∧ Tendsto (fun t ↦ x t 0) atTop (𝓝 L) ∧
      ∀ t ≥ 0, x t 0 ≤ L ∧ L ≤ x t 1 := by
  intro w x L
  have hsol := isControlledODESolution_twoAgentSwitch hφ hs0 hs_plus hℓ_plus hT₁₂ hT₂₁ hx₀ hw₀
  have hord : ∀ t ≥ 0, x t 0 ≤ x t 1 := fun t ht ↦ sub_nonpos.mp <|
    finite_barrier_le_zero (ι := Unit) (δ := 1) zero_lt_one (g := fun _ r ↦ x r 0 - x r 1)
      (t₁ := 0) (T := t) (fun _ ↦ ((hsol.cont_x 0).sub (hsol.cont_x 1)).mono Icc_subset_Ici_self)
      (fun _ ↦ sub_nonpos.mpr (by simpa [x] using hx₀_ord)) (fun r hr _ _ _ _ ↦ by
        have hwt := hsol.valid_w r hr.1.le
        have hxt := isBoundedOpinion_iff.mp (hsol.valid_x r hr.1.le)
        have hdist : |x r 0 - x r 1| ∈ Icc (0 : ℝ) 2 := ⟨abs_nonneg _, abs_le.mpr
          ⟨by linarith [(hxt 0).1, (hxt 1).2], by linarith [(hxt 0).2, (hxt 1).1]⟩⟩
        refine ⟨opinionDrift φ (w r) (x r) 0 - opinionDrift φ (w r) (x r) 1, ?_,
          ((hsol.deriv_x r hr.1.le 0).sub (hsol.deriv_x r hr.1.le 1)).mono Icc_subset_Ici_self⟩
        rw [show opinionDrift φ (w r) (x r) 0 - opinionDrift φ (w r) (x r) 1 =
            -(w r 0 1 / inDegree (w r) 0 + w r 1 0 / inDegree (w r) 1) *
              φ |x r 0 - x r 1| * (x r 0 - x r 1) by
          simp only [opinionDrift_apply, Fin.sum_univ_two, Fin.isValue, sub_self, mul_zero,
            zero_add, add_zero, abs_sub_comm (x r 1) (x r 0)]; ring]
        nlinarith [mul_nonneg (add_nonneg (div_nonneg (hwt.nonneg 0 1) (hwt.inDegree_pos 0).le)
          (div_nonneg (hwt.nonneg 1 0) (hwt.inDegree_pos 1).le)) (hφ.nonneg hdist)])
      t ⟨ht, le_rfl⟩ ()
  have hmin : ∀ t ≥ 0, minOpinion x t = x t 0 := fun t ht ↦ le_antisymm (minOpinion_le x t 0)
    (le_minOpinion_iff.mpr (Fin.forall_fin_two.mpr ⟨le_rfl, hord t ht⟩))
  have hmax : ∀ t ≥ 0, maxOpinion x t = x t 1 := fun t ht ↦ le_antisymm
    (maxOpinion_le_iff.mpr (Fin.forall_fin_two.mpr ⟨hord t ht, le_rfl⟩)) (le_maxOpinion x t 1)
  have hm : MonotoneOn (fun t ↦ x t 0) (Ici 0) := fun t₁ ht₁ t₂ ht₂ h12 ↦ by
    dsimp only; rw [← hmin t₁ ht₁, ← hmin t₂ ht₂]; exact monotoneOn_minOpinion hφ hsol ht₁ ht₂ h12
  have hM : AntitoneOn (fun t ↦ x t 1) (Ici 0) := fun t₁ ht₁ t₂ ht₂ h12 ↦ by
    dsimp only; rw [← hmax t₁ ht₁, ← hmax t₂ ht₂]; exact antitoneOn_maxOpinion hφ hsol ht₁ ht₂ h12
  have hlim : Tendsto (fun t ↦ x t 0) atTop (𝓝 L) :=
    (tendsto_atTop_ciSup (fun t₁ t₂ h12 ↦ hm (le_max_left 0 t₁) (le_max_left 0 t₂)
      (max_le_max_left 0 h12)) ⟨1, by rintro _ ⟨t, rfl⟩; exact (isBoundedOpinion_iff.mp
        (hsol.valid_x (max 0 t) (le_max_left 0 t)) 0).2⟩).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by simp [max_eq_right ht])
  exact ⟨hord, hm, hM, hlim, fun t ht ↦
    ⟨ge_of_tendsto hlim ((eventually_ge_atTop t).mono fun s hs ↦ hm ht (ht.trans hs) hs),
      le_of_tendsto hlim ((eventually_ge_atTop t).mono fun s hs ↦
        (hord s (ht.trans hs)).trans (hM ht (ht.trans hs) hs))⟩⟩

private lemma twoAgent_switch_rate_lb {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {s ℓ : ℝ → ℝ} {u_plus T₁₂ T₂₁ : ℝ}
    (hs0 : s 0 = 0) (hs_plus : 0 < s u_plus) (hℓ_plus : ℓ u_plus ∈ Ioc (0 : ℝ) 1)
    (hT₁₂ : 0 ≤ T₁₂) (hT₂₁ : 0 ≤ T₂₁) {x₀ : Fin 2 → ℝ} (hx₀ : IsBoundedOpinion x₀)
    {w₀ : Fin 2 → Fin 2 → ℝ} (hw₀ : IsNetworkWeight w₀)
    {T : ℝ} (hT : 0 < T) (h_or : T ≤ T₁₂ ∨ T ≤ T₂₁) :
    let ω₀ := ℓ u_plus * (1 - Real.exp (-s u_plus * T)) / 2
    0 < ω₀ ∧ ∀ t ≥ T,
      let w := twoAgentSwitchWeight s ℓ u_plus T₁₂ T₂₁ w₀
      ω₀ ≤ w t 0 1 / inDegree (w t) 0 + w t 1 0 / inDegree (w t) 1 := by
  intro ω₀
  have hsol := isControlledODESolution_twoAgentSwitch hφ hs0 hs_plus.le
    ⟨hℓ_plus.1.le, hℓ_plus.2⟩ hT₁₂ hT₂₁ hx₀ hw₀
  have h1e : 0 < 1 - Real.exp (-s u_plus * T) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  refine ⟨div_pos (mul_pos hℓ_plus.1 h1e) two_pos, fun t ht ↦ ?_⟩
  dsimp only [ω₀]; set w := twoAgentSwitchWeight s ℓ u_plus T₁₂ T₂₁ w₀
  have hwt := hsol.valid_w t (hT.le.trans ht)
  have hcm_lb : ∀ (w₀_ij T_ij : ℝ), 0 ≤ w₀_ij → T ≤ T_ij →
      ℓ u_plus * (1 - Real.exp (-s u_plus * T)) ≤
        constMemoryWeight s ℓ u_plus w₀_ij 0 (min t T_ij) := fun w₀_ij T_ij hw₀_nn hTT ↦ by
    rw [constMemoryWeight_apply, sub_zero, show ℓ u_plus + (w₀_ij - ℓ u_plus) *
        Real.exp (-s u_plus * min t T_ij) =
      ℓ u_plus * (1 - Real.exp (-s u_plus * min t T_ij)) +
        w₀_ij * Real.exp (-s u_plus * min t T_ij) by ring]
    have hle1 := Real.exp_le_exp.mpr (by nlinarith [le_min ht hTT] :
      -s u_plus * min t T_ij ≤ -s u_plus * T)
    nlinarith [hℓ_plus.1, mul_nonneg hw₀_nn (Real.exp_pos (-s u_plus * min t T_ij)).le]
  have h01_nn : 0 ≤ w t 0 1 / inDegree (w t) 0 :=
    div_nonneg (hwt.nonneg 0 1) (hwt.inDegree_pos 0).le
  have h10_nn : 0 ≤ w t 1 0 / inDegree (w t) 1 :=
    div_nonneg (hwt.nonneg 1 0) (hwt.inDegree_pos 1).le
  rcases h_or with hT1 | hT2
  · have hw01 : ℓ u_plus * (1 - Real.exp (-s u_plus * T)) ≤ w t 0 1 := by
      simp only [w, twoAgentSwitchWeight_apply, and_self, ↓reduceIte]
      exact hcm_lb (w₀ 0 1) T₁₂ (hw₀.nonneg 0 1) hT1
    linarith [div_le_div₀ (hw01.trans' (mul_nonneg hℓ_plus.1.le h1e.le)) hw01
      (hwt.inDegree_pos 0) (by simpa using hwt.inDegree_le_card 0)]
  · have hw10 : ℓ u_plus * (1 - Real.exp (-s u_plus * T)) ≤ w t 1 0 := by
      have hne : ¬ ((1 : Fin 2) = 0 ∧ (0 : Fin 2) = 1) := by decide
      simp only [w, twoAgentSwitchWeight_apply, hne, ↓reduceIte, and_self]
      exact hcm_lb (w₀ 1 0) T₂₁ (hw₀.nonneg 1 0) hT2
    linarith [div_le_div₀ (hw10.trans' (mul_nonneg hℓ_plus.1.le h1e.le)) hw10
      (hwt.inDegree_pos 1) (by simpa using hwt.inDegree_le_card 1)]

/-- When `x₀ 0 ≤ x₀ 1`, `x₀ 1 - x₀ 0 < rStar φ`, and `0 < T₁₂ ∨ 0 < T₂₁`, the two-agent
switching trajectory converges to consensus at `twoAgentLimit`. -/
theorem reachesConsensusAt_twoAgentSwitch {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {s ℓ : ℝ → ℝ} {u_plus T₁₂ T₂₁ : ℝ}
    (hs0 : s 0 = 0) (hs_plus : 0 < s u_plus) (hℓ_plus : ℓ u_plus ∈ Ioc (0 : ℝ) 1)
    (hT₁₂ : 0 ≤ T₁₂) (hT₂₁ : 0 ≤ T₂₁) (h_pos : 0 < T₁₂ ∨ 0 < T₂₁)
    {x₀ : Fin 2 → ℝ} (hx₀ : IsBoundedOpinion x₀) (hx₀_ord : x₀ 0 ≤ x₀ 1)
    (hx₀_gap : x₀ 1 - x₀ 0 < rStar φ) {w₀ : Fin 2 → Fin 2 → ℝ} (hw₀ : IsNetworkWeight w₀) :
    let w := twoAgentSwitchWeight s ℓ u_plus T₁₂ T₂₁ w₀
    ReachesConsensusAt (opinionTrajectory φ w x₀)
      (twoAgentLimit φ s ℓ u_plus x₀ w₀ T₁₂ T₂₁) := by
  intro w; set x := opinionTrajectory φ w x₀
  have hlim := twoAgent_tendsto_limit hφ hs0 hs_plus.le ⟨hℓ_plus.1.le, hℓ_plus.2⟩ hT₁₂ hT₂₁
    hx₀ hx₀_ord hw₀
  have hsol := isControlledODESolution_twoAgentSwitch hφ hs0 hs_plus.le
    ⟨hℓ_plus.1.le, hℓ_plus.2⟩ hT₁₂ hT₂₁ hx₀ hw₀
  set τ := max T₁₂ T₂₁; have hτ_nn : 0 ≤ τ := (lt_max_iff.mpr h_pos).le
  obtain ⟨c₀, hc₀_pos, hc₀_lb⟩ :=
    exists_pos_lower_bound_of_lt_rStar hφ (sub_nonneg.mpr hx₀_ord) hx₀_gap
  obtain ⟨hω_pos, hω_lb⟩ := twoAgent_switch_rate_lb hφ hs0 hs_plus hℓ_plus hT₁₂ hT₂₁ hx₀ hw₀
    (lt_max_iff.mpr h_pos) ((le_total T₂₁ T₁₂).imp (max_eq_left · |>.le) (max_eq_right · |>.le))
  have hdecay := twoAgent_gap_exp_bound hφ hsol hτ_nn (by
    have hm := hlim.2.1 le_rfl hτ_nn hτ_nn; have hM := hlim.2.2.1 le_rfl hτ_nn hτ_nn
    dsimp only at hm hM; rw [opinionTrajectory_zero] at hm hM; linarith)
    (hlim.1 τ hτ_nn) hc₀_pos hc₀_lb hω_pos hω_lb
  have hgap_lim : Tendsto (fun t ↦ x t 1 - x t 0) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_mul_exp_neg (mul_pos hω_pos hc₀_pos))
      ((eventually_ge_atTop τ).mono fun t ht ↦ (hdecay t ht).1)
      ((eventually_ge_atTop τ).mono fun t ht ↦ (hdecay t ht).2)
  rw [reachesConsensusAt_iff, Fin.forall_fin_two]
  exact ⟨hlim.2.2.2.1,
    ((hlim.2.2.2.1.add hgap_lim).congr fun t ↦ by ring).trans (by rw [add_zero])⟩

/-- Boundary value `F(0, T₂₁) = x₀ 0` when `w₀` is empty. -/
theorem twoAgentLimit_zero_left {φ : ℝ → ℝ} {L_φ : ℝ≥0} (hφ : IsInteractionFunction φ L_φ)
    {s ℓ : ℝ → ℝ} {u_plus T₂₁ : ℝ} (hs0 : s 0 = 0) (hs_plus : 0 ≤ s u_plus)
    (hℓ_plus : ℓ u_plus ∈ Icc (0 : ℝ) 1) {x₀ : Fin 2 → ℝ} (hx₀ : IsBoundedOpinion x₀)
    {w₀ : Fin 2 → Fin 2 → ℝ} (hw₀ : IsNetworkWeight w₀) (hemp : IsEmptyNetwork w₀)
    (hT₂₁ : 0 ≤ T₂₁) : twoAgentLimit φ s ℓ u_plus x₀ w₀ 0 T₂₁ = x₀ 0 := by
  let w := twoAgentSwitchWeight s ℓ u_plus 0 T₂₁ w₀; let x := opinionTrajectory φ w x₀
  have hsol := isControlledODESolution_twoAgentSwitch hφ hs0 hs_plus hℓ_plus le_rfl hT₂₁ hx₀ hw₀
  have hx_const : ∀ t ≥ 0, x t 0 = x₀ 0 := fun t ht ↦
    (eq_init_of_row_weights_zero hsol 0 (fun r hr j hj ↦ by
      have hj1 : j = 1 := by fin_cases j <;> simp_all
      subst hj1; simp [twoAgentSwitchWeight_apply, min_eq_right hr,
        isEmptyNetwork_iff.mp hemp 0 1 (by decide)]) ht).trans (by rw [opinionTrajectory_zero])
  rw [twoAgentLimit_def, show (fun t : ℝ ↦ x (max 0 t) 0) = fun _ ↦ x₀ 0 from
    funext fun t ↦ hx_const (max 0 t) (le_max_left 0 t), ciSup_const]

private lemma fin2_rev_zero : Fin.rev (0 : Fin 2) = 1 := by decide
private lemma fin2_rev_one : Fin.rev (1 : Fin 2) = 0 := by decide

private lemma twoAgentLimit_revNeg {φ : ℝ → ℝ} {L_φ : ℝ≥0} (hφ : IsInteractionFunction φ L_φ)
    {s ℓ : ℝ → ℝ} {u_plus T₁₂ T₂₁ : ℝ} (hs0 : s 0 = 0) (hs_plus : 0 < s u_plus)
    (hℓ_plus : ℓ u_plus ∈ Ioc (0 : ℝ) 1) (hT₁₂ : 0 ≤ T₁₂) (hT₂₁ : 0 ≤ T₂₁)
    (h_pos : 0 < T₁₂ ∨ 0 < T₂₁) {x₀ : Fin 2 → ℝ} (hx₀ : IsBoundedOpinion x₀)
    (hx₀_ord : x₀ 0 ≤ x₀ 1) (hx₀_gap : x₀ 1 - x₀ 0 < rStar φ)
    {w₀ : Fin 2 → Fin 2 → ℝ} (hw₀ : IsNetworkWeight w₀) :
    twoAgentLimit φ s ℓ u_plus x₀ w₀ T₁₂ T₂₁ =
      -twoAgentLimit φ s ℓ u_plus (revNeg x₀) (revMat w₀) T₂₁ T₁₂ := by
  let w := twoAgentSwitchWeight s ℓ u_plus T₁₂ T₂₁ w₀; let x := opinionTrajectory φ w x₀
  let w' := twoAgentSwitchWeight s ℓ u_plus T₂₁ T₁₂ (revMat w₀)
  let x' := opinionTrajectory φ w' (revNeg x₀)
  have hsol_rev := isControlledODESolution_revNeg (isControlledODESolution_twoAgentSwitch hφ hs0
    hs_plus.le ⟨hℓ_plus.1.le, hℓ_plus.2⟩ hT₁₂ hT₂₁ hx₀ hw₀)
  rw [show (fun t ↦ revMat (w t)) = w' from by
    ext t i j; fin_cases i <;> fin_cases j <;> simp [w, w', revMat, twoAgentSwitchWeight_apply]]
    at hsol_rev
  have hx1_lim := (reachesConsensusAt_iff.mp (reachesConsensusAt_twoAgentSwitch hφ hs0 hs_plus
    hℓ_plus hT₁₂ hT₂₁ h_pos hx₀ hx₀_ord hx₀_gap hw₀)) 1
  have hx'0_lim := (reachesConsensusAt_iff.mp (reachesConsensusAt_twoAgentSwitch hφ hs0 hs_plus
    hℓ_plus hT₂₁ hT₁₂ h_pos.symm (isBoundedOpinion_revNeg.mpr hx₀)
    (by simp only [revNeg, fin2_rev_zero, fin2_rev_one]; linarith)
    (by simp only [revNeg, fin2_rev_zero, fin2_rev_one]; linarith)
    (isNetworkWeight_revMat.mpr hw₀))) 0
  have hEv : (fun t ↦ -x t 1) =ᶠ[atTop] (fun t ↦ x' t 0) :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      simpa [revNeg, fin2_rev_zero, x, x'] using
        congrFun (eq_opinionTrajectory_of_isControlledODESolution hφ hsol_rev ht) 0
  linarith [tendsto_nhds_unique (hx1_lim.neg.congr' hEv) hx'0_lim]

/-- Boundary value `F(T₁₂, 0) = x₀ 1` when `w₀` is empty and `0 < T₁₂`. -/
theorem twoAgentLimit_zero_right {φ : ℝ → ℝ} {L_φ : ℝ≥0} (hφ : IsInteractionFunction φ L_φ)
    {s ℓ : ℝ → ℝ} {u_plus T₁₂ : ℝ} (hs0 : s 0 = 0) (hs_plus : 0 < s u_plus)
    (hℓ_plus : ℓ u_plus ∈ Ioc (0 : ℝ) 1) {x₀ : Fin 2 → ℝ} (hx₀ : IsBoundedOpinion x₀)
    (hx₀_ord : x₀ 0 ≤ x₀ 1) (hx₀_gap : x₀ 1 - x₀ 0 < rStar φ)
    {w₀ : Fin 2 → Fin 2 → ℝ} (hw₀ : IsNetworkWeight w₀) (hemp : IsEmptyNetwork w₀)
    (hT₁₂ : 0 < T₁₂) : twoAgentLimit φ s ℓ u_plus x₀ w₀ T₁₂ 0 = x₀ 1 := by
  rw [twoAgentLimit_revNeg hφ hs0 hs_plus hℓ_plus hT₁₂.le le_rfl (Or.inl hT₁₂) hx₀ hx₀_ord
    hx₀_gap hw₀, twoAgentLimit_zero_left hφ hs0 hs_plus.le ⟨hℓ_plus.1.le, hℓ_plus.2⟩
    (isBoundedOpinion_revNeg.mpr hx₀) (isNetworkWeight_revMat.mpr hw₀)
    (isEmptyNetwork_revMat.mpr hemp) hT₁₂.le]
  simp only [revNeg, fin2_rev_zero, neg_neg]

/-- Diagonal symmetry `F(T, T) = (x₀ 0 + x₀ 1) / 2` when `w₀` is empty and `T > 0`. -/
theorem twoAgentLimit_diag {φ : ℝ → ℝ} {L_φ : ℝ≥0} (hφ : IsInteractionFunction φ L_φ)
    {s ℓ : ℝ → ℝ} {u_plus T : ℝ} (hs0 : s 0 = 0) (hs_plus : 0 < s u_plus)
    (hℓ_plus : ℓ u_plus ∈ Ioc (0 : ℝ) 1) {x₀ : Fin 2 → ℝ} (hx₀ : IsBoundedOpinion x₀)
    (hx₀_ord : x₀ 0 ≤ x₀ 1) (hx₀_gap : x₀ 1 - x₀ 0 < rStar φ)
    {w₀ : Fin 2 → Fin 2 → ℝ} (hw₀ : IsNetworkWeight w₀) (hemp : IsEmptyNetwork w₀)
    (hT : 0 < T) : twoAgentLimit φ s ℓ u_plus x₀ w₀ T T = (x₀ 0 + x₀ 1) / 2 := by
  let w := twoAgentSwitchWeight s ℓ u_plus T T w₀; let x := opinionTrajectory φ w x₀
  have hsol := isControlledODESolution_twoAgentSwitch hφ hs0 hs_plus.le
    ⟨hℓ_plus.1.le, hℓ_plus.2⟩ hT.le hT.le hx₀ hw₀
  have hsum_deriv : ∀ r ≥ 0,
      opinionDrift φ (w r) (x r) 0 + opinionDrift φ (w r) (x r) 1 = 0 := fun r hr ↦ by
    have hsym : w r 0 1 = w r 1 0 := by
      simp [w, twoAgentSwitchWeight_apply, isEmptyNetwork_iff.mp hemp 0 1 (by decide),
        isEmptyNetwork_iff.mp hemp 1 0 (by decide)]
    have h00 : w r 0 0 = 1 := (hsol.valid_w r hr).diag 0
    have h11 : w r 1 1 = 1 := (hsol.valid_w r hr).diag 1
    simp only [opinionDrift_apply, inDegree_apply, Fin.sum_univ_two, Fin.isValue, sub_self,
      mul_zero, zero_add, add_zero, hsym, abs_sub_comm (x r 0) (x r 1)]
    rw [h00, h11]; ring
  have hsum_const : ∀ t ≥ 0, x t 0 + x t 1 = x₀ 0 + x₀ 1 := fun t ht ↦ by
    have hcont : ContinuousOn (fun s ↦ x s 0 + x s 1) (Icc 0 t) :=
      ((hsol.cont_x 0).add (hsol.cont_x 1)).mono Icc_subset_Ici_self
    have hdrv : ∀ r ∈ Ioo (0 : ℝ) t, HasDerivWithinAt (fun s ↦ x s 0 + x s 1) 0 (Ici 0) r :=
      fun r hr ↦ by
        convert (hsol.deriv_x r hr.1.le 0).add (hsol.deriv_x r hr.1.le 1) using 1
        exact (hsum_deriv r hr.1.le).symm
    have h1 := sub_le_mul_of_hasDerivWithinAt_Ici le_rfl ht hcont hdrv (fun _ _ ↦ le_rfl)
    have h2 := mul_le_sub_of_hasDerivWithinAt_Ici le_rfl ht hcont hdrv (fun _ _ ↦ le_rfl)
    have hx0 := congrFun (opinionTrajectory_zero φ w x₀) 0
    have hx1 := congrFun (opinionTrajectory_zero φ w x₀) 1
    simp only [zero_mul] at h1 h2; linarith
  have hcons := reachesConsensusAt_iff.mp (reachesConsensusAt_twoAgentSwitch hφ hs0 hs_plus
    hℓ_plus hT.le hT.le (Or.inl hT) hx₀ hx₀_ord hx₀_gap hw₀)
  linarith [tendsto_nhds_unique (((hcons 0).add (hcons 1)).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hsum_const t ht)) tendsto_const_nhds]

/-! ### 3. Lemma A.1: Continuity of `F(T₁₂, T₂₁)` and Two-Agent Controllability -/

private lemma abs_exp_neg_mul_sub_le {a : ℝ} (ha : 0 ≤ a) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-a * x) - Real.exp (-a * y)| ≤ a * |x - y| := by
  have hd : ∀ z ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ Real.exp (-a * r))
      (-a * Real.exp (-a * z)) (Ici 0) z := fun z _ ↦
    ((hasDerivWithinAt_id z (Ici 0)).const_mul (-a)).exp.congr_deriv (by dsimp; ring)
  have hb : ∀ z ∈ Ici (0 : ℝ), ‖-a * Real.exp (-a * z)‖ ≤ a := fun z hz ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg ha, abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right ha (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ici.mp hz]))
  simpa only [Real.norm_eq_abs, Real.dist_eq] using
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hy hx

private lemma abs_min_sub_min_le_right (r T₁ T₂ : ℝ) : |min r T₁ - min r T₂| ≤ |T₁ - T₂| := by
  rcases le_total r T₁ with h1 | h1 <;> rcases le_total r T₂ with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, *] <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (T₁ - T₂), neg_le_abs (T₁ - T₂)]

/-- **Lemma A.1 (`\label{Lemma: F continuity}`, first coordinate)**: for fixed `T₂₁ > 0`,
`T₁₂ ↦ twoAgentLimit φ s ℓ u_plus x₀ w₀ T₁₂ T₂₁` is continuous on `[0, ∞)`. -/
theorem continuousOn_twoAgentLimit_left {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {s ℓ : ℝ → ℝ} {u_plus T₂₁ : ℝ}
    (hs0 : s 0 = 0) (hs_plus : 0 < s u_plus) (hℓ_plus : ℓ u_plus ∈ Ioc (0 : ℝ) 1)
    (hT₂₁ : 0 < T₂₁) {x₀ : Fin 2 → ℝ} (hx₀ : IsBoundedOpinion x₀)
    (hx₀_ord : x₀ 0 ≤ x₀ 1) (hx₀_gap : x₀ 1 - x₀ 0 < rStar φ)
    {w₀ : Fin 2 → Fin 2 → ℝ} (hw₀ : IsNetworkWeight w₀) :
    ContinuousOn (fun T₁₂ ↦ twoAgentLimit φ s ℓ u_plus x₀ w₀ T₁₂ T₂₁) (Ici 0) := by
  intro T hT; rw [Metric.continuousWithinAt_iff]; intro ε hε
  let D : ℝ := x₀ 1 - x₀ 0
  obtain ⟨c₀, hc₀_pos, hc₀_lb⟩ :=
    exists_pos_lower_bound_of_lt_rStar hφ (sub_nonneg.mpr hx₀_ord) hx₀_gap
  let ω₀ := ℓ u_plus * (1 - Real.exp (-s u_plus * T₂₁)) / 2
  have hω_pos : 0 < ω₀ :=
    div_pos (mul_pos hℓ_plus.1 (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))) two_pos
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((eventually_ge_atTop T₂₁).and
    ((tendsto_const_mul_exp_neg (A := D) (τ := T₂₁) (mul_pos hω_pos hc₀_pos)).eventually
      (eventually_lt_nhds (by linarith : (0 : ℝ) < ε / 3))))
  have hT₁_ge : T₂₁ ≤ T₁ := (hT₁ T₁ le_rfl).1
  have hT₁_lt : D * Real.exp (-(ω₀ * c₀) * (T₁ - T₂₁)) < ε / 3 := (hT₁ T₁ le_rfl).2
  have hT₁_nn : 0 ≤ T₁ := hT₂₁.le.trans hT₁_ge
  have h_unif : ∀ {T₁₂ : ℝ}, 0 ≤ T₁₂ → |twoAgentLimit φ s ℓ u_plus x₀ w₀ T₁₂ T₂₁ -
      opinionTrajectory φ (twoAgentSwitchWeight s ℓ u_plus T₁₂ T₂₁ w₀) x₀ T₁ 0| < ε / 3 :=
    fun {T₁₂} hT₁₂ ↦ by
      let w := twoAgentSwitchWeight s ℓ u_plus T₁₂ T₂₁ w₀; let x := opinionTrajectory φ w x₀
      have hsol := isControlledODESolution_twoAgentSwitch hφ hs0 hs_plus.le
        ⟨hℓ_plus.1.le, hℓ_plus.2⟩ hT₁₂ hT₂₁.le hx₀ hw₀
      have hlim := twoAgent_tendsto_limit hφ hs0 hs_plus.le ⟨hℓ_plus.1.le, hℓ_plus.2⟩
        hT₁₂ hT₂₁.le hx₀ hx₀_ord hw₀
      have hrate := twoAgent_switch_rate_lb hφ hs0 hs_plus hℓ_plus hT₁₂ hT₂₁.le hx₀ hw₀
        hT₂₁ (Or.inr le_rfl)
      have hgap_τ : x T₂₁ 1 - x T₂₁ 0 ≤ D := by
        have hm := hlim.2.1 le_rfl hT₂₁.le hT₂₁.le; have hM := hlim.2.2.1 le_rfl hT₂₁.le hT₂₁.le
        dsimp only at hm hM; rw [opinionTrajectory_zero] at hm hM; linarith
      have hdecay := twoAgent_gap_exp_bound hφ hsol hT₂₁.le hgap_τ (hlim.1 T₂₁ hT₂₁.le)
        hc₀_pos hc₀_lb hrate.1 hrate.2 T₁ hT₁_ge
      have hdiff_lt : x T₁ 1 - x T₁ 0 < ε / 3 :=
        (hdecay.2.trans (mul_le_mul_of_nonneg_right hgap_τ (Real.exp_pos _).le)).trans_lt hT₁_lt
      rw [abs_of_nonneg (sub_nonneg.mpr (hlim.2.2.2.2 T₁ hT₁_nn).1)]
      linarith [(hlim.2.2.2.2 T₁ hT₁_nn).2]
  let K : ℝ := 2 * (2 * (L_φ : ℝ) + 1) * 2
  obtain ⟨η_g, hη_pos, hη_lt⟩ := Metric.continuousAt_iff.mp
    (gronwallBound_continuous_ε 0 K T₁).continuousAt (ε / 3) (by positivity)
  refine ⟨η_g / (8 * s u_plus + 1), by positivity, fun {T'} hT' hdist ↦ ?_⟩
  let w := twoAgentSwitchWeight s ℓ u_plus T T₂₁ w₀
  let w' := twoAgentSwitchWeight s ℓ u_plus T' T₂₁ w₀
  let x := opinionTrajectory φ w x₀; let x' := opinionTrajectory φ w' x₀
  have hsol := isControlledODESolution_twoAgentSwitch hφ hs0 hs_plus.le
    ⟨hℓ_plus.1.le, hℓ_plus.2⟩ hT hT₂₁.le hx₀ hw₀
  have hsol' := isControlledODESolution_twoAgentSwitch hφ hs0 hs_plus.le
    ⟨hℓ_plus.1.le, hℓ_plus.2⟩ hT' hT₂₁.le hx₀ hw₀
  let δ_w : ℝ := s u_plus * |T' - T|; have hδ_nn : 0 ≤ δ_w := mul_nonneg hs_plus.le (abs_nonneg _)
  have hw_diff : ∀ r ∈ Icc (0 : ℝ) T₁, ∀ i j : Fin 2, |w' r i j - w r i j| ≤ δ_w := by
    intro r hr i j; fin_cases i <;> fin_cases j
    · simp [w, w', hδ_nn]
    · simp only [w, w', twoAgentSwitchWeight_apply, constMemoryWeight_apply, sub_zero]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h),
        show (ℓ u_plus + (w₀ 0 1 - ℓ u_plus) * Real.exp (-s u_plus * min r T')) -
          (ℓ u_plus + (w₀ 0 1 - ℓ u_plus) * Real.exp (-s u_plus * min r T)) =
          (w₀ 0 1 - ℓ u_plus) *
            (Real.exp (-s u_plus * min r T') - Real.exp (-s u_plus * min r T)) by ring, abs_mul]
      have hw01 := (isNetworkWeight_iff.mp hw₀).1 0 1
      have hcoeff : |w₀ 0 1 - ℓ u_plus| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hw01.1, hℓ_plus.2], by linarith [hw01.2, hℓ_plus.1]⟩
      exact (mul_le_mul hcoeff ((abs_exp_neg_mul_sub_le hs_plus.le (le_min hr.1 hT')
        (le_min hr.1 hT)).trans (mul_le_mul_of_nonneg_left (abs_min_sub_min_le_right r T' T)
        hs_plus.le)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · simp [w, w', hδ_nn]
    · simp [w, w', hδ_nn]
  have hgb := norm_opinionTrajectory_sub_le hφ hsol'.valid_w hsol'.cont_w hsol.valid_w hsol.cont_w
    hT₁_nn hδ_nn hw_diff x₀ x₀ ⟨hT₁_nn, le_rfl⟩
  simp only [sub_self, norm_zero, Nat.cast_ofNat] at hgb
  have hx_diff_lt : |x' T₁ 0 - x T₁ 0| < ε / 3 := by
    have hnorm : |x' T₁ 0 - x T₁ 0| ≤ ‖x' T₁ - x T₁‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (x' T₁ - x T₁) 0
    have hεg_lt : 4 * 2 * δ_w < η_g := by
      rw [Real.dist_eq] at hdist
      calc 4 * 2 * δ_w = (8 * s u_plus) * |T' - T| := by dsimp [δ_w]; ring
        _ ≤ (8 * s u_plus) * (η_g / (8 * s u_plus + 1)) :=
            mul_le_mul_of_nonneg_left hdist.le (by positivity)
        _ < (8 * s u_plus + 1) * (η_g / (8 * s u_plus + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = η_g := by field_simp
    have hgb_lt := hη_lt (by
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 * 2) hδ_nn)]
      exact hεg_lt)
    rw [gronwallBound_ε0_δ0, Real.dist_eq, sub_zero,
      abs_of_nonneg ((norm_nonneg _).trans hgb)] at hgb_lt
    exact (hnorm.trans hgb).trans_lt hgb_lt
  have h1 := h_unif hT'; have h2 := h_unif hT; dsimp only [x, x', w, w'] at hx_diff_lt
  rw [Real.dist_eq]
  have htri : |twoAgentLimit φ s ℓ u_plus x₀ w₀ T' T₂₁ - twoAgentLimit φ s ℓ u_plus x₀ w₀ T T₂₁| ≤
      |twoAgentLimit φ s ℓ u_plus x₀ w₀ T' T₂₁ - x' T₁ 0| + |x' T₁ 0 - x T₁ 0| +
        |twoAgentLimit φ s ℓ u_plus x₀ w₀ T T₂₁ - x T₁ 0| := by
    rw [abs_sub_comm (twoAgentLimit φ s ℓ u_plus x₀ w₀ T T₂₁)]
    exact (abs_add_three _ _ _).trans_eq' (by ring_nf)
  linarith

/-- **Lemma A.1 (`\label{Lemma: F continuity}`, second coordinate)**: for fixed `T₁₂ > 0`,
`T₂₁ ↦ twoAgentLimit φ s ℓ u_plus x₀ w₀ T₁₂ T₂₁` is continuous on `[0, ∞)`. -/
theorem continuousOn_twoAgentLimit_right {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {s ℓ : ℝ → ℝ} {u_plus T₁₂ : ℝ}
    (hs0 : s 0 = 0) (hs_plus : 0 < s u_plus) (hℓ_plus : ℓ u_plus ∈ Ioc (0 : ℝ) 1)
    (hT₁₂ : 0 < T₁₂) {x₀ : Fin 2 → ℝ} (hx₀ : IsBoundedOpinion x₀)
    (hx₀_ord : x₀ 0 ≤ x₀ 1) (hx₀_gap : x₀ 1 - x₀ 0 < rStar φ)
    {w₀ : Fin 2 → Fin 2 → ℝ} (hw₀ : IsNetworkWeight w₀) :
    ContinuousOn (fun T₂₁ ↦ twoAgentLimit φ s ℓ u_plus x₀ w₀ T₁₂ T₂₁) (Ici 0) :=
  ((continuousOn_twoAgentLimit_left hφ hs0 hs_plus hℓ_plus hT₁₂ (isBoundedOpinion_revNeg.mpr hx₀)
    (by simp only [revNeg, fin2_rev_zero, fin2_rev_one]; linarith)
    (by simp only [revNeg, fin2_rev_zero, fin2_rev_one]; linarith)
    (isNetworkWeight_revMat.mpr hw₀)).neg).congr fun _ hT₂₁ ↦
    twoAgentLimit_revNeg hφ hs0 hs_plus hℓ_plus hT₁₂.le hT₂₁ (Or.inl hT₁₂) hx₀ hx₀_ord
      hx₀_gap hw₀

/-- Existence of switching times `(T₁₂, T₂₁)` steering a strict-gap empty two-agent system to
`x_star ∈ [x₀ 0, x₀ 1]`. -/
theorem exists_switchTimes_twoAgent_of_empty {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {s ℓ : ℝ → ℝ} {u_plus : ℝ}
    (hs0 : s 0 = 0) (hs_plus : 0 < s u_plus) (hℓ_plus : ℓ u_plus ∈ Ioc (0 : ℝ) 1)
    {x₀ : Fin 2 → ℝ} (hx₀ : IsBoundedOpinion x₀) (hx₀_ord : x₀ 0 < x₀ 1)
    (hx₀_gap : x₀ 1 - x₀ 0 < rStar φ) {w₀ : Fin 2 → Fin 2 → ℝ} (hw₀ : IsNetworkWeight w₀)
    (hemp : IsEmptyNetwork w₀) {x_star : ℝ} (hx_star : x_star ∈ Icc (x₀ 0) (x₀ 1)) :
    ∃ T₁₂ T₂₁ : ℝ, 0 ≤ T₁₂ ∧ 0 ≤ T₂₁ ∧ (0 < T₁₂ ∨ 0 < T₂₁) ∧
      ReachesConsensusAt (opinionTrajectory φ
        (twoAgentSwitchWeight s ℓ u_plus T₁₂ T₂₁ w₀) x₀) x_star := by
  rcases le_total x_star ((x₀ 0 + x₀ 1) / 2) with hleft | hright
  · obtain ⟨T₁₂, hT₁₂, hEq⟩ := intermediate_value_Icc zero_le_one
      ((continuousOn_twoAgentLimit_left hφ hs0 hs_plus hℓ_plus zero_lt_one hx₀ hx₀_ord.le
        hx₀_gap hw₀).mono Icc_subset_Ici_self)
      (by rw [twoAgentLimit_zero_left hφ hs0 hs_plus.le ⟨hℓ_plus.1.le, hℓ_plus.2⟩ hx₀ hw₀ hemp
            zero_le_one, twoAgentLimit_diag hφ hs0 hs_plus hℓ_plus hx₀ hx₀_ord.le hx₀_gap hw₀
            hemp zero_lt_one]; exact ⟨hx_star.1, hleft⟩)
    exact ⟨T₁₂, 1, hT₁₂.1, zero_le_one, Or.inr zero_lt_one, hEq ▸
      reachesConsensusAt_twoAgentSwitch hφ hs0 hs_plus hℓ_plus hT₁₂.1 zero_le_one
        (Or.inr zero_lt_one) hx₀ hx₀_ord.le hx₀_gap hw₀⟩
  · obtain ⟨T₂₁, hT₂₁, hEq⟩ := intermediate_value_Icc' zero_le_one
      ((continuousOn_twoAgentLimit_right hφ hs0 hs_plus hℓ_plus zero_lt_one hx₀ hx₀_ord.le
        hx₀_gap hw₀).mono Icc_subset_Ici_self)
      (by rw [twoAgentLimit_zero_right hφ hs0 hs_plus hℓ_plus hx₀ hx₀_ord.le hx₀_gap hw₀ hemp
            zero_lt_one, twoAgentLimit_diag hφ hs0 hs_plus hℓ_plus hx₀ hx₀_ord.le hx₀_gap hw₀
            hemp zero_lt_one]; exact ⟨hright, hx_star.2⟩)
    exact ⟨1, T₂₁, zero_le_one, hT₂₁.1, Or.inl zero_lt_one, hEq ▸
      reachesConsensusAt_twoAgentSwitch hφ hs0 hs_plus hℓ_plus zero_le_one hT₂₁.1
        (Or.inl zero_lt_one) hx₀ hx₀_ord.le hx₀_gap hw₀⟩

/-- Two-agent controllability from an empty initial network (`N = 2` case of Proposition 3.2). -/
theorem exists_control_reachesConsensusAt_two_of_empty {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {s ℓ : ℝ → ℝ} {u_plus : ℝ}
    (hs0 : s 0 = 0) (hs_plus : 0 < s u_plus) (hℓ_plus : ℓ u_plus ∈ Ioc (0 : ℝ) 1)
    {x₀ : Fin 2 → ℝ} (hx₀ : IsBoundedOpinion x₀) (hx₀_ord : x₀ 0 ≤ x₀ 1)
    (hx₀_gap : x₀ 1 - x₀ 0 < rStar φ) {w₀ : Fin 2 → Fin 2 → ℝ} (hw₀ : IsNetworkWeight w₀)
    (hemp : IsEmptyNetwork w₀) {x_star : ℝ} (hx_star : x_star ∈ Icc (x₀ 0) (x₀ 1)) :
    ∃ (u w : ℝ → Fin 2 → Fin 2 → ℝ) (x : ℝ → Fin 2 → ℝ),
      x 0 = x₀ ∧ w 0 = w₀ ∧ (∀ t ≥ 0, ∀ i j : Fin 2, u t i j = 0 ∨ u t i j = u_plus) ∧
      IsControlledODESolution φ (memoryControl s ℓ) u x w ∧ ReachesConsensusAt x x_star := by
  rcases eq_or_lt_of_le hx₀_ord with heq | hlt
  · have hstar_eq : x_star = x₀ 0 := le_antisymm (by linarith [hx_star.2]) hx_star.1
    have hsol := isControlledODESolution_zero_control hφ hs0 hs_plus.le
      ⟨hℓ_plus.1.le, hℓ_plus.2⟩ hx₀ hw₀
    refine ⟨fun _ _ _ ↦ 0, fun _ ↦ w₀, opinionTrajectory φ (fun _ ↦ w₀) x₀,
      opinionTrajectory_zero _ _ _, rfl, fun _ _ _ _ ↦ Or.inl rfl, hsol,
      reachesConsensusAt_iff.mpr fun i ↦ tendsto_const_nhds.congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)⟩
    have hxi := eq_init_of_row_weights_zero hsol i
      (fun _ _ j hij ↦ isEmptyNetwork_iff.mp hemp i j hij.symm) ht
    have hi0 : x₀ i = x₀ 0 := by fin_cases i <;> [rfl; exact heq.symm]
    simp [hxi, hi0, hstar_eq]
  · obtain ⟨T₁₂, T₂₁, hT₁₂, hT₂₁, _, hcons⟩ := exists_switchTimes_twoAgent_of_empty hφ hs0
      hs_plus hℓ_plus hx₀ hlt hx₀_gap hw₀ hemp hx_star
    exact ⟨twoAgentSwitchControl u_plus T₁₂ T₂₁, twoAgentSwitchWeight s ℓ u_plus T₁₂ T₂₁ w₀,
      opinionTrajectory φ (twoAgentSwitchWeight s ℓ u_plus T₁₂ T₂₁ w₀) x₀,
      opinionTrajectory_zero _ _ _, twoAgentSwitchWeight_zero hw₀ hT₁₂ hT₂₁,
      fun t _ i j ↦ twoAgentSwitchControl_mem u_plus T₁₂ T₂₁ t i j,
      isControlledODESolution_twoAgentSwitch hφ hs0 hs_plus.le ⟨hℓ_plus.1.le, hℓ_plus.2⟩ hT₁₂
        hT₂₁ hx₀ hw₀, hcons⟩

/-! ### 4. Sequential Chain Gathering and General Controllability (Proposition 3.2) -/

private lemma tendsto_of_track_node {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {f : ℝ → ℝ → ℝ} {u w : ℝ → Fin N → Fin N → ℝ}
    {x : ℝ → Fin N → ℝ} (hsol : IsControlledODESolution φ f u x w)
    {τ w_min c₀ c : ℝ} (hτ : 0 ≤ τ) (hw_pos : 0 < w_min) (hc_pos : 0 < c₀)
    {i k : Fin N} (hw_ik : ∀ s ≥ τ, w_min ≤ w s i k)
    (hphi_ik : ∀ s ≥ τ, c₀ ≤ φ |x s k - x s i|)
    (hw_other : ∀ s ≥ τ, ∀ m : Fin N, m ≠ i → m ≠ k → w s i m = 0)
    (hx_k : Tendsto (fun t ↦ x t k) atTop (𝓝 c)) : Tendsto (fun t ↦ x t i) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos i)
  let α₀ : ℝ := w_min * c₀ / N; have hα_pos : 0 < α₀ := by dsimp [α₀]; positivity
  let ε_k : ℝ := α₀ * ε / 2; have hεk_pos : 0 < ε_k := by dsimp [ε_k]; positivity
  obtain ⟨τ₁, hτ₁⟩ := eventually_atTop.mp
    ((eventually_ge_atTop τ).and (hx_k.eventually (Metric.closedBall_mem_nhds c hεk_pos)))
  have hτ₁_ge : τ ≤ τ₁ := (hτ₁ τ₁ le_rfl).1
  have htrack := agent_track_node_exp_bound hφ hsol (hτ.trans hτ₁_ge) hw_pos hc_pos le_rfl
    le_rfl le_rfl le_rfl hεk_pos.le (i := i) (k := k) (c := c)
    (fun s hs ↦ hw_ik s (hτ₁_ge.trans hs)) (fun s hs ↦ hphi_ik s (hτ₁_ge.trans hs))
    (fun s hs m hmi hmk ↦ by simp [hw_other s (hτ₁_ge.trans hs) m hmi hmk])
    (fun s hs ↦ by simpa [Real.dist_eq] using (hτ₁ s hs).2)
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_ge_atTop τ₁).and
    ((tendsto_const_mul_exp_neg (A := |x τ₁ i - c|) (τ := τ₁) hα_pos).eventually
      (eventually_lt_nhds (half_pos hε))))
  refine ⟨T, fun t ht ↦ ?_⟩
  have hbd := htrack t ((hT T le_rfl).1.trans ht); dsimp only at hbd
  have hdiv : ε_k / α₀ = ε / 2 := by dsimp [ε_k]; field_simp [hα_pos.ne']
  simp only [mul_zero, zero_mul, add_zero, zero_div] at hbd
  rw [hdiv] at hbd; rw [Real.dist_eq]; linarith [(hT t ht).2]

private lemma prefix_barrier_le {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {f : ℝ → ℝ → ℝ} {u w : ℝ → Fin N → Fin N → ℝ}
    {x : ℝ → Fin N → ℝ} (hsol : IsControlledODESolution φ f u x w)
    (a : Fin N) (σ C : ℝ) (hinit : ∀ i : Fin N, i ≤ a → σ * x 0 i ≤ C)
    (hw_cut : ∀ t ≥ 0, ∀ i j : Fin N, i ≤ a → a < j → w t i j = 0) :
    ∀ t ≥ 0, ∀ i : Fin N, i ≤ a → σ * x t i ≤ C := fun t ht i hi ↦ by
  let ι := {k : Fin N // k ≤ a}
  have hbar := finite_barrier_le_zero (ι := ι) (δ := 1) zero_lt_one
    (g := fun j s ↦ σ * x s j.1 - C) (t₁ := 0) (T := t)
    (fun j ↦ (continuousOn_const.mul ((hsol.cont_x j.1).mono Icc_subset_Ici_self)).sub
      continuousOn_const)
    (fun j ↦ sub_nonpos.mpr (hinit j.1 j.2)) (fun τ hτ j _ hmax _ ↦ by
      have hτ0 : 0 ≤ τ := hτ.1.le; have hwt := hsol.valid_w τ hτ0
      have hxt := isBoundedOpinion_iff.mp (hsol.valid_x τ hτ0)
      refine ⟨σ * opinionDrift φ (w τ) (x τ) j.1, ?_, by simpa using
        (((hsol.deriv_x τ hτ0 j.1).mono Icc_subset_Ici_self).const_mul σ).sub_const C⟩
      rw [opinionDrift_apply, mul_comm σ, mul_assoc, Finset.sum_mul]
      refine mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr (hwt.inDegree_pos j.1).le)
        (Finset.sum_nonpos fun q _ ↦ ?_)
      by_cases hq : q ≤ a
      · have hd : |x τ q - x τ j.1| ∈ Icc (0 : ℝ) 2 := ⟨abs_nonneg _, abs_le.mpr
          ⟨by linarith [(hxt q).1, (hxt j.1).2], by linarith [(hxt q).2, (hxt j.1).1]⟩⟩
        have hle := hmax ⟨q, hq⟩; dsimp at hle
        rw [mul_assoc (w τ j.1 q * φ _)]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hwt.nonneg j.1 q) (hφ.nonneg hd))
          (by linarith [hle, show (x τ q - x τ j.1) * σ = (σ * x τ q - C) - (σ * x τ j.1 - C)
            by ring])
      · rw [hw_cut τ hτ0 j.1 q j.2 (lt_of_not_ge hq)]; simp) t ⟨ht, le_rfl⟩ ⟨i, hi⟩
  linarith

private lemma prefix_interval_invariant {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {f : ℝ → ℝ → ℝ} {u w : ℝ → Fin N → Fin N → ℝ}
    {x : ℝ → Fin N → ℝ} (hsol : IsControlledODESolution φ f u x w)
    (a : Fin N) (c_lo : ℝ) (hinit : ∀ i : Fin N, i ≤ a → c_lo ≤ x 0 i ∧ x 0 i ≤ x 0 a)
    (hwa : ∀ t ≥ 0, ∀ j : Fin N, j ≠ a → w t a j = 0)
    (hw_cut : ∀ t ≥ 0, ∀ i j : Fin N, i ≤ a → a < j → w t i j = 0) :
    (∀ t ≥ 0, x t a = x 0 a) ∧
      ∀ t ≥ 0, ∀ i : Fin N, i ≤ a → c_lo ≤ x t i ∧ x t i ≤ x 0 a := by
  refine ⟨fun t ht ↦ eq_init_of_row_weights_zero hsol a hwa ht, fun t ht i hi ↦ ?_⟩
  have h1 := prefix_barrier_le hφ hsol a (-1) (-c_lo) (fun j hj ↦ by linarith [(hinit j hj).1])
    hw_cut t ht i hi
  have h2 := prefix_barrier_le hφ hsol a 1 (x 0 a) (fun j hj ↦ by linarith [(hinit j hj).2])
    hw_cut t ht i hi
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_chain_up {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {f : ℝ → ℝ → ℝ} {u w : ℝ → Fin N → Fin N → ℝ}
    {x : ℝ → Fin N → ℝ} (hsol : IsControlledODESolution φ f u x w)
    {τ c₀ c : ℝ} (hτ : 0 ≤ τ) (hc_pos : 0 < c₀) {a : Fin N}
    (hphi : ∀ s ≥ τ, ∀ i j : Fin N, i ≤ a → j ≤ a → c₀ ≤ φ |x s j - x s i|)
    (hxa : Tendsto (fun t ↦ x t a) atTop (𝓝 c))
    (hw_pos : ∀ j : ℕ, (hj : j < a.val) → ∃ w_min > 0, ∀ s ≥ τ,
      w_min ≤ w s ⟨j, by omega⟩ ⟨j + 1, by omega⟩)
    (hw_other : ∀ s ≥ τ, ∀ i : Fin N, i < a → ∀ q : Fin N,
      q ≠ i → q.val ≠ i.val + 1 → w s i q = 0) :
    ∀ d ≤ a.val, Tendsto (fun t ↦ x t ⟨a.val - d, by omega⟩) atTop (𝓝 c) := by
  intro d; induction d with
  | zero => intro _; simpa using hxa
  | succ d ih =>
    intro hd; obtain ⟨w_min, hw_min_pos, hw_lb⟩ := hw_pos (a.val - (d + 1)) (by omega)
    let i : Fin N := ⟨a.val - (d + 1), by omega⟩; let k : Fin N := ⟨a.val - d, by omega⟩
    have hki : k.val = i.val + 1 := by dsimp [i, k]; omega
    exact tendsto_of_track_node hφ hsol hτ hw_min_pos hc_pos (i := i) (k := k)
      (fun s hs ↦ by simpa [show k = ⟨i.val + 1, by omega⟩ from Fin.ext hki] using hw_lb s hs)
      (fun s hs ↦ hphi s hs i k (Fin.le_def.mpr (by dsimp [i]; omega))
        (Fin.le_def.mpr (by dsimp [k]; omega)))
      (fun s hs q hqi hqk ↦ hw_other s hs i (Fin.lt_def.mpr (by dsimp [i]; omega)) q
        hqi (fun hq ↦ hqk (Fin.ext (hq.trans hki.symm)))) (ih (Nat.le_of_succ_le hd))

private lemma tendsto_chain_down {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {f : ℝ → ℝ → ℝ} {u w : ℝ → Fin N → Fin N → ℝ}
    {x : ℝ → Fin N → ℝ} (hsol : IsControlledODESolution φ f u x w)
    {τ c₀ c : ℝ} (hτ : 0 ≤ τ) (hc_pos : 0 < c₀) {b : Fin N}
    (hphi : ∀ s ≥ τ, ∀ i j : Fin N, b ≤ i → b ≤ j → c₀ ≤ φ |x s j - x s i|)
    (hxb : Tendsto (fun t ↦ x t b) atTop (𝓝 c))
    (hw_pos : ∀ j : ℕ, b.val ≤ j → (hj1 : j + 1 < N) → ∃ w_min > 0, ∀ s ≥ τ,
      w_min ≤ w s ⟨j + 1, hj1⟩ ⟨j, by omega⟩)
    (hw_other : ∀ s ≥ τ, ∀ i : Fin N, b < i → ∀ q : Fin N,
      q ≠ i → i.val ≠ q.val + 1 → w s i q = 0) :
    ∀ d : ℕ, (hd : b.val + d < N) → Tendsto (fun t ↦ x t ⟨b.val + d, hd⟩) atTop (𝓝 c) := by
  intro d; induction d with
  | zero => intro hd; simpa using hxb
  | succ d ih =>
    intro hd; obtain ⟨w_min, hw_min_pos, hw_lb⟩ := hw_pos (b.val + d) (Nat.le_add_right _ _) hd
    let i : Fin N := ⟨b.val + d + 1, hd⟩; let k : Fin N := ⟨b.val + d, by omega⟩
    exact tendsto_of_track_node hφ hsol hτ hw_min_pos hc_pos (i := i) (k := k)
      (fun s hs ↦ by simpa [i, k] using hw_lb s hs)
      (fun s hs ↦ hphi s hs i k (Fin.le_def.mpr (by dsimp [i]; omega))
        (Fin.le_def.mpr (by dsimp [k]; omega)))
      (fun s hs q hqi hqk ↦ hw_other s hs i (Fin.lt_def.mpr (by dsimp [i]; omega)) q
        hqi (fun hq ↦ hqk (Fin.ext (by dsimp [k, i] at hq ⊢; omega)))) (ih (by omega))

private lemma gather_prefix_aux {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {s ℓ : ℝ → ℝ} {u_plus : ℝ}
    (hs0 : s 0 = 0) (hs_plus : 0 < s u_plus) (hℓ_plus : ℓ u_plus ∈ Ioc (0 : ℝ) 1)
    {x₁ : Fin N → ℝ} (hx₁ : IsBoundedOpinion x₁)
    {w₁ : Fin N → Fin N → ℝ} (hw₁ : IsNetworkWeight w₁) (m : ℕ) (hm : m < N)
    (hx₁_ord : ∀ j : ℕ, (hj : j + 1 ≤ m) → x₁ ⟨j, by omega⟩ ≤ x₁ ⟨j + 1, by omega⟩)
    (hx₁_chain : ∀ j : ℕ, (hj : j + 1 ≤ m) →
      x₁ ⟨j + 1, by omega⟩ - x₁ ⟨j, by omega⟩ < rStar φ)
    (hw₁_emp : ∀ i : Fin N, i.val ≤ m → ∀ j : Fin N, i ≠ j → w₁ i j = 0) {η : ℝ} (hη : 0 < η) :
    ∃ (T : ℝ) (u w : ℝ → Fin N → Fin N → ℝ),
      0 ≤ T ∧ w 0 = w₁ ∧
      IsControlledODESolution φ (memoryControl s ℓ) u (opinionTrajectory φ w x₁) w ∧
      (∀ t ≥ 0, ∀ i j : Fin N, u t i j = 0 ∨ u t i j = u_plus) ∧
      (∀ t ≥ 0, ∀ i j : Fin N, ¬ (i.val < m ∧ j.val = i.val + 1) →
        u t i j = 0 ∧ w t i j = w₁ i j) ∧
      (∀ j : ℕ, (hj : j < m) → 0 < w T ⟨j, by omega⟩ ⟨j + 1, by omega⟩) ∧
      (∀ i : Fin N, i.val ≤ m →
        x₁ ⟨m, hm⟩ - η ≤ opinionTrajectory φ w x₁ T i ∧
          opinionTrajectory φ w x₁ T i ≤ x₁ ⟨m, hm⟩) := by
  induction m generalizing η with
  | zero =>
    refine ⟨0, fun _ _ _ ↦ 0, fun _ ↦ w₁, le_rfl, rfl, isControlledODESolution_zero_control hφ hs0
      hs_plus.le ⟨hℓ_plus.1.le, hℓ_plus.2⟩ hx₁ hw₁, fun _ _ _ _ ↦ Or.inl rfl,
      fun _ _ _ _ _ ↦ ⟨rfl, rfl⟩, fun j hj ↦ absurd hj (Nat.not_lt_zero j), fun i hi ↦ ?_⟩
    have hi0 : i = ⟨0, hm⟩ := Fin.ext (Nat.le_zero.mp hi); subst hi0
    rw [opinionTrajectory_zero]; exact ⟨by linarith, le_rfl⟩
  | succ m ih =>
    have hm' : m < N := Nat.lt_of_succ_lt hm
    let m_fin : Fin N := ⟨m, hm'⟩; let m1_fin : Fin N := ⟨m + 1, hm⟩
    have hgap := hx₁_chain m le_rfl; have hord_m := hx₁_ord m le_rfl
    let η' : ℝ := min η ((rStar φ - (x₁ m1_fin - x₁ m_fin)) / 2)
    have hη' : 0 < η' := lt_min hη (by linarith)
    obtain ⟨T₁, u₁, w₁_t, hT₁, hw₁_0, hsol₁, hu₁_mem, hu₁_keep, hw₁_pos, hx₁_box⟩ :=
      ih hm' (fun j hj ↦ hx₁_ord j (Nat.le_succ_of_le hj))
        (fun j hj ↦ hx₁_chain j (Nat.le_succ_of_le hj))
        (fun i hi ↦ hw₁_emp i (Nat.le_succ_of_le hi)) hη'
    have hm1_fix : opinionTrajectory φ w₁_t x₁ T₁ m1_fin = x₁ m1_fin :=
      (eq_init_of_row_weights_zero hsol₁ m1_fin (fun r hr j hjm ↦
        (hu₁_keep r hr m1_fin j (fun ⟨h1, _⟩ ↦ by simp [m1_fin] at h1)).2.trans
          (hw₁_emp m1_fin le_rfl j hjm.symm)) hT₁).trans
        (congrFun (opinionTrajectory_zero φ w₁_t x₁) m1_fin)
    let u₂_mat : Fin N → Fin N → ℝ := fun i j ↦ if i = m_fin ∧ j = m1_fin then u_plus else 0
    let w₂ : ℝ → Fin N → Fin N → ℝ := fun t i j ↦
      if i = j then 1 else constMemoryWeight s ℓ (u₂_mat i j) (w₁_t T₁ i j) 0 t
    let x₂ := opinionTrajectory φ w₂ (opinionTrajectory φ w₁_t x₁ T₁)
    have hw₂_off : ∀ t i j, i ≠ j → ¬ (i = m_fin ∧ j = m1_fin) → w₂ t i j = w₁_t T₁ i j :=
      fun t i j hij hnot ↦ by
        have hu : u₂_mat i j = 0 := ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)
        dsimp [w₂]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), hu,
          constMemoryWeight_zero _ _ _ _ _ hs0]
    have hm_ne : m_fin ≠ m1_fin := Fin.ne_of_val_ne (by simp [m_fin, m1_fin])
    have hwm0 : w₁_t T₁ m_fin m1_fin = 0 :=
      (hu₁_keep T₁ hT₁ m_fin m1_fin (by simp [m_fin])).2.trans
        (hw₁_emp m_fin (Nat.le_succ m) m1_fin hm_ne)
    have hw₂_on : ∀ t, w₂ t m_fin m1_fin = constMemoryWeight s ℓ u_plus 0 0 t := fun t ↦ by
      dsimp [w₂, u₂_mat]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm_ne),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h), hwm0]
    have hw₂_step_pos : 0 < ℓ u_plus * (1 - Real.exp (-s u_plus * 1)) :=
      mul_pos hℓ_plus.1 (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
    have hw₂_step : ∀ r ≥ 1,
        ℓ u_plus * (1 - Real.exp (-s u_plus * 1)) ≤ w₂ r m_fin m1_fin := fun r hr ↦ by
      rw [hw₂_on r, constMemoryWeight_apply, sub_zero]
      have hexp := Real.exp_le_exp.mpr (by nlinarith : -s u_plus * r ≤ -s u_plus * 1)
      nlinarith [hℓ_plus.1]
    have hsol₂ := isControlledODESolution_const_zero_or_plus hφ hs0 hs_plus.le
      ⟨hℓ_plus.1.le, hℓ_plus.2⟩ (hsol₁.valid_x T₁ hT₁) (hsol₁.valid_w T₁ hT₁) u₂_mat
      fun i j ↦ by dsimp [u₂_mat]; split_ifs <;> simp
    change IsControlledODESolution φ (memoryControl s ℓ) (fun _ ↦ u₂_mat) x₂ w₂ at hsol₂
    have hw₂_0 : w₂ 0 = w₁_t T₁ := by
      ext i j; by_cases hij : i = j <;> simp [w₂, hij, (hsol₁.valid_w T₁ hT₁).diag]
    have hinv := prefix_interval_invariant hφ hsol₂ m1_fin (x₁ m_fin - η')
      (fun i hi ↦ by
        dsimp only [x₂]; rw [opinionTrajectory_zero, hm1_fix]
        rcases eq_or_lt_of_le (Fin.le_def.mp hi) with heq | hlt
        · rw [Fin.ext heq, hm1_fix]; exact ⟨by linarith, le_rfl⟩
        · have him := hx₁_box i (Nat.lt_succ_iff.mp hlt); exact ⟨him.1, him.2.trans hord_m⟩)
      (fun t _ j hjm ↦ by
        rw [hw₂_off t m1_fin j hjm.symm (fun h ↦ hm_ne h.1.symm)]
        exact (hu₁_keep T₁ hT₁ m1_fin j (by simp [m1_fin])).2.trans
          (hw₁_emp m1_fin le_rfl j hjm.symm))
      (fun t _ i j hi hj ↦ by
        have hij : i ≠ j := ne_of_lt (lt_of_le_of_lt hi hj); have hlt_j : m + 1 < j.val := hj
        rw [hw₂_off t i j hij (fun h ↦ by have : j.val = m + 1 := congrArg Fin.val h.2; omega),
          (hu₁_keep T₁ hT₁ i j (fun ⟨_, hji⟩ ↦ by omega)).2, hw₁_emp i hi j hij])
    dsimp only [x₂] at hinv; rw [opinionTrajectory_zero, hm1_fix] at hinv
    obtain ⟨c₀, hc₀_pos, hc₀_lb⟩ := exists_pos_lower_bound_of_lt_rStar hφ
      (by linarith [rStar_pos hφ] : 0 ≤ (x₁ m1_fin - x₁ m_fin + rStar φ) / 2) (by linarith)
    have hchain_lim := tendsto_chain_up hφ hsol₂ zero_le_one hc₀_pos
      (fun r hr i j hi hj ↦ hc₀_lb _ ⟨abs_nonneg _, abs_le.mpr (by
        have hbi := hinv.2 r (zero_le_one.trans hr) i hi
        have hbj := hinv.2 r (zero_le_one.trans hr) j hj
        have hη_le : η' ≤ (rStar φ - (x₁ m1_fin - x₁ m_fin)) / 2 := min_le_right _ _
        constructor <;> linarith [hbi.1, hbi.2, hbj.1, hbj.2])⟩)
      (tendsto_const_nhds.congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hinv.1 t ht).symm))
      (fun j hj ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | hjm
        · refine ⟨w₁_t T₁ ⟨j, by omega⟩ ⟨j + 1, by omega⟩, hw₁_pos j hjm, fun r _ ↦ ?_⟩
          rw [hw₂_off r ⟨j, by omega⟩ ⟨j + 1, by omega⟩ (Fin.ne_of_val_ne (by simp))
            (fun h ↦ by have : j = m := congrArg Fin.val h.1; omega)]
        · refine ⟨_, hw₂_step_pos, fun r hr ↦ ?_⟩
          rw [show (⟨j, by omega⟩ : Fin N) = m_fin from Fin.ext hjm,
            show (⟨j + 1, by omega⟩ : Fin N) = m1_fin from Fin.ext (by simp [m1_fin, hjm])]
          exact hw₂_step r hr)
      (fun r _ i hi q hqi hq1 ↦ by
        have hia : i.val < m + 1 := Fin.lt_def.mp hi
        rw [hw₂_off r i q hqi.symm (fun h ↦ hq1 (by
          have h1 := congrArg Fin.val h.1; have h2 := congrArg Fin.val h.2
          simp [m_fin, m1_fin] at h1 h2; omega)),
          (hu₁_keep T₁ hT₁ i q (fun ⟨_, hq⟩ ↦ hq1 hq)).2, hw₁_emp i (by omega) q hqi.symm])
    have h_ev_all : ∀ᶠ ΔT in atTop, ∀ i : Fin N, (hi : i.val ≤ m + 1) →
        |x₂ ΔT i - x₁ m1_fin| ≤ η := by
      filter_upwards [eventually_all.mpr fun (i : {i : Fin N // i.val ≤ m + 1}) ↦
        ((show (⟨m1_fin.val - (m1_fin.val - i.1.val), by dsimp [m1_fin]; omega⟩ : Fin N) = i.1
            from Fin.ext (by dsimp [m1_fin]; omega)) ▸ hchain_lim (m1_fin.val - i.1.val)
          (by dsimp [m1_fin]; omega)).eventually (Metric.closedBall_mem_nhds _ hη)]
        with ΔT hΔT i hi using by simpa [Real.dist_eq] using hΔT ⟨i, hi⟩
    obtain ⟨ΔT₀, hΔT_all⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℝ)).and h_ev_all)
    let ΔT := max 1 ΔT₀; have hΔT_ge : 1 ≤ ΔT := (hΔT_all ΔT (le_max_right 1 ΔT₀)).1
    have hΔT_bd := (hΔT_all ΔT (le_max_right 1 ΔT₀)).2
    have hcat := isControlledODESolution_concat hφ hT₁ hsol₁ hsol₂
      (opinionTrajectory_zero _ _ _) hw₂_0
    rw [opinionTrajectory_zero] at hcat
    let T := T₁ + ΔT; let u := concatControl T₁ u₁ (fun _ ↦ u₂_mat)
    let w := concatWeight T₁ w₁_t w₂; have hT_gt : T₁ < T := by dsimp [T]; linarith
    refine ⟨T, u, w, by linarith, by dsimp [w]; rw [concatWeight_of_le hT₁, hw₁_0], hcat.1,
      fun t ht i j ↦ ?_, fun t ht i j hnot ↦ ?_, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
    · dsimp [u]; rw [concatControl_apply]; split_ifs
      exacts [hu₁_mem t ht i j, by dsimp [u₂_mat]; split_ifs <;> simp]
    · have h1 := hu₁_keep (min t T₁) (le_min ht hT₁) i j
        (fun ⟨him, hj⟩ ↦ hnot ⟨Nat.lt_succ_of_lt him, hj⟩)
      have hu2 : u₂_mat i j = 0 := ite_eq_right_iff.mpr fun h ↦
        absurd ⟨by simp [h.1, m_fin], by simp [h.1, h.2, m_fin, m1_fin]⟩ hnot
      by_cases htT : t ≤ T₁
      · rw [min_eq_left htT] at h1
        exact ⟨by dsimp [u]; rw [concatControl_of_le htT, h1.1],
          by dsimp [w]; rw [concatWeight_of_le htT, h1.2]⟩
      · have hTt : T₁ < t := not_le.mp htT; rw [min_eq_right hTt.le] at h1
        refine ⟨by dsimp [u]; rw [concatControl_of_gt hTt, hu2], ?_⟩
        dsimp [w]; rw [concatWeight_of_gt hTt]
        by_cases hij : i = j
        · subst hij; dsimp [w₂]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          exact (hw₁.diag i).symm
        · rw [hw₂_off (t - T₁) i j hij (fun h ↦
            hnot ⟨by simp [h.1, m_fin], by simp [h.1, h.2, m_fin, m1_fin]⟩), h1.2]
    · dsimp [w]; rw [concatWeight_of_gt hT_gt, show T - T₁ = ΔT by simp [T]]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | hjm
      · rw [hw₂_off ΔT ⟨j, by omega⟩ ⟨j + 1, by omega⟩ (Fin.ne_of_val_ne (by simp))
          (fun h ↦ by have : j = m := congrArg Fin.val h.1; omega)]; exact hw₁_pos j hjm
      · rw [show (⟨j, by omega⟩ : Fin N) = m_fin from Fin.ext hjm,
          show (⟨j + 1, by omega⟩ : Fin N) = m1_fin from Fin.ext (by simp [m1_fin, hjm])]
        exact lt_of_lt_of_le hw₂_step_pos (hw₂_step ΔT hΔT_ge)
    · rw [congrFun (hcat.2.2 T (by linarith)) i, show T - T₁ = ΔT by simp [T]]
      exact ⟨by linarith [(abs_le.mp (hΔT_bd i hi)).1],
        (hinv.2 ΔT (by linarith) i (Fin.le_def.mpr hi)).2⟩

private lemma gather_prefix_aux_fix {N : ℕ} {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {u w : ℝ → Fin N → Fin N → ℝ} {x : Fin N → ℝ} (T : ℝ) (hT : 0 ≤ T)
    (hsol : IsControlledODESolution φ f u (opinionTrajectory φ w x) w) (m : ℕ)
    (hkeep : ∀ t ≥ 0, ∀ i j : Fin N, ¬ (i.val < m ∧ j.val = i.val + 1) → w t i j = w 0 i j)
    {i : Fin N} (hi : m ≤ i.val) (hw0 : ∀ j : Fin N, i ≠ j → w 0 i j = 0) :
    opinionTrajectory φ w x T i = x i :=
  (eq_init_of_row_weights_zero hsol i (fun r hr j hji ↦
    (hkeep r hr i j (fun ⟨h1, _⟩ ↦ by omega)).trans (hw0 j hji.symm)) hT).trans
    (congrFun (opinionTrajectory_zero φ w x) i)

/-- Sequential prefix gathering from an empty initial network (`m < N`, `η > 0`). -/
theorem gather_prefix_empty {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {s ℓ : ℝ → ℝ} {u_plus : ℝ}
    (hs0 : s 0 = 0) (hs_plus : 0 < s u_plus) (hℓ_plus : ℓ u_plus ∈ Ioc (0 : ℝ) 1)
    {x₀ : Fin N → ℝ} (hx₀ : IsBoundedOpinion x₀) (hx₀_ord : IsOrderedOpinion x₀)
    (hx₀_ch : IsRChain (rStar φ) x₀) {w₀ : Fin N → Fin N → ℝ} (hw₀ : IsNetworkWeight w₀)
    (hemp : IsEmptyNetwork w₀) (m : ℕ) (hm : m < N) {η : ℝ} (hη : 0 < η) :
    ∃ (T : ℝ) (u w : ℝ → Fin N → Fin N → ℝ),
      0 ≤ T ∧ w 0 = w₀ ∧
      IsControlledODESolution φ (memoryControl s ℓ) u (opinionTrajectory φ w x₀) w ∧
      (∀ t ≥ 0, ∀ i j : Fin N, u t i j = 0 ∨ u t i j = u_plus) ∧
      (∀ t ≥ 0, ∀ i j : Fin N, i ≠ j → ¬ (i.val < m ∧ j.val = i.val + 1) →
        u t i j = 0 ∧ w t i j = 0) ∧
      (∀ j : ℕ, (hj : j < m) → 0 < w T ⟨j, by omega⟩ ⟨j + 1, by omega⟩) ∧
      (∀ i : Fin N, i.val ≤ m →
        x₀ ⟨m, hm⟩ - η ≤ opinionTrajectory φ w x₀ T i ∧
          opinionTrajectory φ w x₀ T i ≤ x₀ ⟨m, hm⟩) ∧
      (∀ i : Fin N, m ≤ i.val → opinionTrajectory φ w x₀ T i = x₀ i) := by
  have hord := isOrderedOpinion_iff.mp hx₀_ord; have hch := (isRChain_iff.mp hx₀_ch).2
  obtain ⟨T, u, w, hT, hw0, hsol, hum, hkeep, hpos, hbox⟩ := gather_prefix_aux hφ hs0 hs_plus
    hℓ_plus hx₀ hw₀ m hm (fun j hj ↦ hord (Fin.mk_le_mk.mpr (Nat.le_succ j)))
    (fun j hj ↦ by
      rw [← abs_of_nonneg (sub_nonneg.mpr (hord (Fin.mk_le_mk.mpr (Nat.le_succ j))))]
      exact hch j (by omega)) (fun i _ j hij ↦ isEmptyNetwork_iff.mp hemp i j hij) hη
  refine ⟨T, u, w, hT, hw0, hsol, hum, fun t ht i j hij hnot ↦ ?_, hpos, hbox, fun i hi ↦
    gather_prefix_aux_fix T hT hsol m
      (fun t ht i j hnot ↦ (hkeep t ht i j hnot).2.trans (congrFun (congrFun hw0.symm i) j))
      hi fun j hij ↦ by rw [hw0]; exact isEmptyNetwork_iff.mp hemp i j hij⟩
  have h := hkeep t ht i j hnot; exact ⟨h.1, h.2.trans (isEmptyNetwork_iff.mp hemp i j hij)⟩

private lemma gather_suffix_aux {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {s ℓ : ℝ → ℝ} {u_plus : ℝ}
    (hs0 : s 0 = 0) (hs_plus : 0 < s u_plus) (hℓ_plus : ℓ u_plus ∈ Ioc (0 : ℝ) 1)
    {x₁ : Fin N → ℝ} (hx₁ : IsBoundedOpinion x₁)
    {w₁ : Fin N → Fin N → ℝ} (hw₁ : IsNetworkWeight w₁) (m : ℕ) (hm : m < N)
    (hx₁_ord : ∀ j : ℕ, m ≤ j → (hj1 : j + 1 < N) → x₁ ⟨j, by omega⟩ ≤ x₁ ⟨j + 1, hj1⟩)
    (hx₁_chain : ∀ j : ℕ, m ≤ j → (hj1 : j + 1 < N) →
      x₁ ⟨j + 1, hj1⟩ - x₁ ⟨j, by omega⟩ < rStar φ)
    (hw₁_emp : ∀ i : Fin N, m ≤ i.val → ∀ j : Fin N, i ≠ j → w₁ i j = 0) {η : ℝ} (hη : 0 < η) :
    ∃ (T : ℝ) (u w : ℝ → Fin N → Fin N → ℝ),
      0 ≤ T ∧ w 0 = w₁ ∧
      IsControlledODESolution φ (memoryControl s ℓ) u (opinionTrajectory φ w x₁) w ∧
      (∀ t ≥ 0, ∀ i j : Fin N, u t i j = 0 ∨ u t i j = u_plus) ∧
      (∀ t ≥ 0, ∀ i j : Fin N, ¬ (m < i.val ∧ i.val = j.val + 1) →
        u t i j = 0 ∧ w t i j = w₁ i j) ∧
      (∀ j : ℕ, m ≤ j → (hj1 : j + 1 < N) → 0 < w T ⟨j + 1, hj1⟩ ⟨j, by omega⟩) ∧
      (∀ i : Fin N, m ≤ i.val →
        x₁ ⟨m, hm⟩ ≤ opinionTrajectory φ w x₁ T i ∧
          opinionTrajectory φ w x₁ T i ≤ x₁ ⟨m, hm⟩ + η) ∧
      (∀ i : Fin N, i.val ≤ m → (∀ j : Fin N, i ≠ j → w₁ i j = 0) →
        opinionTrajectory φ w x₁ T i = x₁ i) := by
  let m' : ℕ := N - 1 - m; have hm' : m' < N := by dsimp [m']; omega
  have hrev : ∀ j (hj : j + 1 ≤ m'),
      Fin.rev (⟨j, by omega⟩ : Fin N) = ⟨N - 1 - (j + 1) + 1, by omega⟩ ∧
      Fin.rev (⟨j + 1, by omega⟩ : Fin N) = ⟨N - 1 - (j + 1), by omega⟩ := fun j hj ↦
    ⟨Fin.ext (by simp [Fin.val_rev]; omega), Fin.ext (by simp [Fin.val_rev]; omega)⟩
  obtain ⟨T, u_p, w_p, hT, hw_p0, hsol_p, hu_p_mem, hu_p_keep, hw_p_pos, hx_p_box⟩ :=
    gather_prefix_aux hφ hs0 hs_plus hℓ_plus (isBoundedOpinion_revNeg.mpr hx₁)
      (isNetworkWeight_revMat.mpr hw₁) m' hm'
      (fun j hj ↦ by
        obtain ⟨h1, h2⟩ := hrev j hj; simp only [revNeg, h1, h2]
        linarith [hx₁_ord (N - 1 - (j + 1)) (by dsimp [m'] at hj; omega) (by omega)])
      (fun j hj ↦ by
        obtain ⟨h1, h2⟩ := hrev j hj; simp only [revNeg, h1, h2]
        linarith [hx₁_chain (N - 1 - (j + 1)) (by dsimp [m'] at hj; omega) (by omega)])
      (fun i hi j hij ↦ hw₁_emp (Fin.rev i) (by simp only [Fin.val_rev]; dsimp [m'] at hi; omega)
        (Fin.rev j) (Fin.rev_injective.ne hij)) hη
  let u : ℝ → Fin N → Fin N → ℝ := fun t ↦ revMat (u_p t)
  let w : ℝ → Fin N → Fin N → ℝ := fun t ↦ revMat (w_p t)
  have hsol_rev := isControlledODESolution_revNeg hsol_p
  have hsol := isControlledODESolution_opinionTrajectory hφ (memoryControl s ℓ) hx₁
    hsol_rev.valid_w hsol_rev.cont_w hsol_rev.weight_int
  have hx_eq : ∀ t ≥ 0, opinionTrajectory φ w x₁ t =
      revNeg (opinionTrajectory φ w_p (revNeg x₁) t) := fun t ht ↦ by
    simpa [w, revNeg_revNeg, revMat_revMat] using
      (eq_opinionTrajectory_of_isControlledODESolution hφ hsol_rev ht).symm
  have hm_rev : Fin.rev ⟨m', hm'⟩ = ⟨m, hm⟩ := Fin.ext (by simp [Fin.val_rev, m']; omega)
  refine ⟨T, u, w, hT, by dsimp [w]; rw [hw_p0, revMat_revMat], hsol,
    fun t ht i j ↦ hu_p_mem t ht (Fin.rev i) (Fin.rev j), fun t ht i j hnot ↦ ?_,
    fun j hj hj1 ↦ ?_, fun i hi ↦ ?_, fun i hi hw_i ↦ ?_⟩
  · have hnot' : ¬ ((Fin.rev i).val < m' ∧ (Fin.rev j).val = (Fin.rev i).val + 1) := by
      simp only [Fin.val_rev]; dsimp [m']; intro ⟨h1, h2⟩; apply hnot; omega
    simpa [u, w, revMat] using hu_p_keep t ht (Fin.rev i) (Fin.rev j) hnot'
  · let k : ℕ := N - 1 - (j + 1); have hk : k < m' := by dsimp [k, m']; omega
    dsimp [w, revMat]; rw [show Fin.rev ⟨j + 1, hj1⟩ = ⟨k, by omega⟩ from
      Fin.ext (by simp [Fin.val_rev, k]; omega), show Fin.rev (⟨j, by omega⟩ : Fin N) =
      ⟨k + 1, by omega⟩ from Fin.ext (by simp [Fin.val_rev, k]; omega)]; exact hw_p_pos k hk
  · have hbox := hx_p_box (Fin.rev i) (by simp only [Fin.val_rev]; dsimp [m']; omega)
    have hxe := congrFun (hx_eq T hT) i; dsimp only [revNeg] at hxe hbox
    rw [hm_rev] at hbox; exact ⟨by linarith, by linarith⟩
  · have hxe := congrFun (hx_eq T hT) i; dsimp only [revNeg] at hxe
    have hfx := gather_prefix_aux_fix T hT hsol_p m'
      (fun t ht a b hnot ↦ (hu_p_keep t ht a b hnot).2.trans (congrFun (congrFun hw_p0.symm a) b))
      (i := Fin.rev i) (by simp only [Fin.val_rev]; dsimp [m']; omega)
      (fun j hij ↦ by
        have hne : i ≠ Fin.rev j := fun h ↦ hij (by rw [h, Fin.rev_rev])
        rw [hw_p0]; dsimp [revMat]; rw [Fin.rev_rev]; exact hw_i (Fin.rev j) hne)
    dsimp only [revNeg] at hfx; rw [Fin.rev_rev] at hfx; linarith

private lemma gather_left_and_right {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {s ℓ : ℝ → ℝ} {u_plus : ℝ}
    (hs0 : s 0 = 0) (hs_plus : 0 < s u_plus) (hℓ_plus : ℓ u_plus ∈ Ioc (0 : ℝ) 1)
    {x₀ : Fin N → ℝ} (hx₀_bdd : IsBoundedOpinion x₀) (hx₀_ord : IsOrderedOpinion x₀)
    (hx₀_ch : IsRChain (rStar φ) x₀) {w₀ : Fin N → Fin N → ℝ} (hw₀ : IsNetworkWeight w₀)
    (hemp : IsEmptyNetwork w₀) (a b : Fin N) (hab : a ≤ b) {η : ℝ} (hη : 0 < η) :
    ∃ (T_g : ℝ) (u₁₂ w₁₂ : ℝ → Fin N → Fin N → ℝ),
      0 ≤ T_g ∧ w₁₂ 0 = w₀ ∧
      IsControlledODESolution φ (memoryControl s ℓ) u₁₂ (opinionTrajectory φ w₁₂ x₀) w₁₂ ∧
      (∀ t ≥ 0, ∀ i j : Fin N, u₁₂ t i j = 0 ∨ u₁₂ t i j = u_plus) ∧
      opinionTrajectory φ w₁₂ x₀ T_g a = x₀ a ∧ opinionTrajectory φ w₁₂ x₀ T_g b = x₀ b ∧
      (∀ i : Fin N, i ≤ a → x₀ a - η ≤ opinionTrajectory φ w₁₂ x₀ T_g i ∧
        opinionTrajectory φ w₁₂ x₀ T_g i ≤ x₀ a) ∧
      (∀ i : Fin N, b ≤ i → x₀ b ≤ opinionTrajectory φ w₁₂ x₀ T_g i ∧
        opinionTrajectory φ w₁₂ x₀ T_g i ≤ x₀ b + η) ∧
      (∀ j : ℕ, (hj : j < a.val) → 0 < w₁₂ T_g ⟨j, by omega⟩ ⟨j + 1, by omega⟩) ∧
      (∀ j : ℕ, b.val ≤ j → (hj1 : j + 1 < N) → 0 < w₁₂ T_g ⟨j + 1, hj1⟩ ⟨j, by omega⟩) ∧
      (∀ i j : Fin N, i ≠ j → ¬ (i.val < a.val ∧ j.val = i.val + 1) →
        ¬ (b.val < i.val ∧ i.val = j.val + 1) → w₁₂ T_g i j = 0) := by
  have hord := isOrderedOpinion_iff.mp hx₀_ord; have hch := (isRChain_iff.mp hx₀_ch).2
  have hab_v : a.val ≤ b.val := Fin.le_def.mp hab
  obtain ⟨T₁, u₁, w₁, hT₁, hw₁_0, hsol₁, hu₁_mem, hu₁_keep, hw₁_pos, hx₁_box, hx₁_fix⟩ :=
    gather_prefix_empty hφ hs0 hs_plus hℓ_plus hx₀_bdd hx₀_ord hx₀_ch hw₀ hemp a.val a.isLt hη
  have hw₁_suf : ∀ i : Fin N, b.val ≤ i.val → ∀ j : Fin N, i ≠ j → w₁ T₁ i j = 0 :=
    fun i hi j hij ↦ (hu₁_keep T₁ hT₁ i j hij (fun ⟨h1, _⟩ ↦ by omega)).2
  obtain ⟨T₂, u₂, w₂, hT₂, hw₂_0, hsol₂, hu₂_mem, hu₂_keep, hw₂_pos, hx₂_box, hx₂_fix⟩ :=
    gather_suffix_aux hφ hs0 hs_plus hℓ_plus (hsol₁.valid_x T₁ hT₁) (hsol₁.valid_w T₁ hT₁)
      b.val b.isLt
      (fun j hj hj1 ↦ by
        rw [hx₁_fix ⟨j, by omega⟩ (show a.val ≤ (⟨j, by omega⟩ : Fin N).val from hab_v.trans hj),
          hx₁_fix ⟨j + 1, hj1⟩ (show a.val ≤ (⟨j + 1, hj1⟩ : Fin N).val by dsimp; omega)]
        exact hord (Fin.mk_le_mk.mpr (Nat.le_succ j)))
      (fun j hj hj1 ↦ by
        rw [hx₁_fix ⟨j, by omega⟩ (show a.val ≤ (⟨j, by omega⟩ : Fin N).val from hab_v.trans hj),
          hx₁_fix ⟨j + 1, hj1⟩ (show a.val ≤ (⟨j + 1, hj1⟩ : Fin N).val by dsimp; omega),
          ← abs_of_nonneg (sub_nonneg.mpr (hord (Fin.mk_le_mk.mpr (Nat.le_succ j))))]
        exact hch j hj1) hw₁_suf hη
  have hinv := prefix_interval_invariant hφ hsol₂ a (x₀ a - η)
    (fun i hi ↦ by rw [opinionTrajectory_zero, hx₁_fix a le_rfl]; exact hx₁_box i hi)
    (fun t ht j hja ↦ by
      rw [(hu₂_keep t ht a j (fun ⟨h1, _⟩ ↦ by omega)).2]
      exact (hu₁_keep T₁ hT₁ a j hja.symm (fun ⟨h1, _⟩ ↦ lt_irrefl _ h1)).2)
    (fun t ht i j hi hj ↦ by
      have hii : i.val ≤ a.val := Fin.le_def.mp hi; have hjj : a.val < j.val := Fin.lt_def.mp hj
      rw [(hu₂_keep t ht i j (fun ⟨h1, _⟩ ↦ by omega)).2]
      exact (hu₁_keep T₁ hT₁ i j (ne_of_lt (lt_of_le_of_lt hi hj)) (fun ⟨_, h2⟩ ↦ by omega)).2)
  have hcat := isControlledODESolution_concat hφ hT₁ hsol₁ hsol₂
    (opinionTrajectory_zero _ _ _) hw₂_0
  rw [opinionTrajectory_zero] at hcat
  let T_g := T₁ + T₂; let u₁₂ := concatControl T₁ u₁ u₂; let w₁₂ := concatWeight T₁ w₁ w₂
  have hw_cat : w₁₂ T_g = w₂ T₂ := by
    dsimp [w₁₂, T_g]; rcases eq_or_lt_of_le hT₂ with rfl | hlt
    · rw [add_zero, concatWeight_of_le le_rfl, hw₂_0]
    · rw [concatWeight_of_gt (lt_add_of_pos_right T₁ hlt), add_sub_cancel_left]
  refine ⟨T_g, u₁₂, w₁₂, add_nonneg hT₁ hT₂, by dsimp [w₁₂]; rw [concatWeight_of_le hT₁, hw₁_0],
    hcat.1, fun t ht i j ↦ ?_, ?_, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_,
    fun j hj hj1 ↦ ?_, fun i j hij hnot₁ hnot₂ ↦ ?_⟩
  · dsimp [u₁₂]; rw [concatControl_apply]; split_ifs
    exacts [hu₁_mem t ht i j, hu₂_mem (t - T₁) (by linarith) i j]
  · rw [congrFun (hcat.2.2 T_g (by linarith)) a, show T_g - T₁ = T₂ by simp [T_g]]
    have h1 := hinv.1 T₂ hT₂; rwa [opinionTrajectory_zero, hx₁_fix a le_rfl] at h1
  · rw [congrFun (hcat.2.2 T_g (by linarith)) b, show T_g - T₁ = T₂ by simp [T_g],
      hx₂_fix b le_rfl fun j hjb ↦ (hu₁_keep T₁ hT₁ b j hjb (fun ⟨h1, _⟩ ↦ by omega)).2]
    exact hx₁_fix b hab_v
  · rw [congrFun (hcat.2.2 T_g (by linarith)) i, show T_g - T₁ = T₂ by simp [T_g]]
    have h2 := hinv.2 T₂ hT₂ i hi; rwa [opinionTrajectory_zero, hx₁_fix a le_rfl] at h2
  · rw [congrFun (hcat.2.2 T_g (by linarith)) i, show T_g - T₁ = T₂ by simp [T_g]]
    have hb := hx₂_box i (Fin.le_def.mp hi); rwa [hx₁_fix b hab_v] at hb
  · rw [hw_cat, (hu₂_keep T₂ hT₂ ⟨j, by omega⟩ ⟨j + 1, by omega⟩
      (fun ⟨h1, _⟩ ↦ by simp at h1; omega)).2]; exact hw₁_pos j hj
  · rw [hw_cat]; exact hw₂_pos j hj hj1
  · rw [hw_cat, (hu₂_keep T₂ hT₂ i j hnot₂).2]; exact (hu₁_keep T₁ hT₁ i j hij hnot₁).2

private lemma finish_from_gathered {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0}
    (hφ : IsInteractionFunction φ L_φ) {s ℓ : ℝ → ℝ} {u_plus x_star : ℝ}
    {x₀ : Fin N → ℝ} {w₀ : Fin N → Fin N → ℝ} {T_g : ℝ} (hT_g : 0 ≤ T_g)
    {u₁₂ w₁₂ u₃ w₃ : ℝ → Fin N → Fin N → ℝ} (hw₁₂_0 : w₁₂ 0 = w₀)
    (hsol₁₂ : IsControlledODESolution φ (memoryControl s ℓ) u₁₂ (opinionTrajectory φ w₁₂ x₀) w₁₂)
    (hu₁₂_mem : ∀ t ≥ 0, ∀ i j : Fin N, u₁₂ t i j = 0 ∨ u₁₂ t i j = u_plus)
    (hw₃_0 : w₃ 0 = w₁₂ T_g)
    (hsol₃ : IsControlledODESolution φ (memoryControl s ℓ) u₃
      (opinionTrajectory φ w₃ (opinionTrajectory φ w₁₂ x₀ T_g)) w₃)
    (hu₃_mem : ∀ t ≥ 0, ∀ i j : Fin N, u₃ t i j = 0 ∨ u₃ t i j = u_plus)
    (a b : Fin N) (hab : a ≤ b) (hadj : b.val ≤ a.val + 1)
    (hw_l : ∀ j : ℕ, (hj : j < a.val) → 0 < w₁₂ T_g ⟨j, by omega⟩ ⟨j + 1, by omega⟩)
    (hw_r : ∀ j : ℕ, b.val ≤ j → (hj1 : j + 1 < N) → 0 < w₁₂ T_g ⟨j + 1, hj1⟩ ⟨j, by omega⟩)
    (hw_o : ∀ i j : Fin N, i ≠ j → ¬ (i.val < a.val ∧ j.val = i.val + 1) →
      ¬ (b.val < i.val ∧ i.val = j.val + 1) → w₁₂ T_g i j = 0)
    (hw₃_k : ∀ t ≥ 0, ∀ i j : Fin N, ¬ (i = a ∧ j = b) → ¬ (i = b ∧ j = a) →
      w₃ t i j = w₁₂ T_g i j)
    (hD : opinionDiameter (opinionTrajectory φ w₃ (opinionTrajectory φ w₁₂ x₀ T_g)) 0 < rStar φ)
    (hlim_a : Tendsto (fun t ↦ opinionTrajectory φ w₃ (opinionTrajectory φ w₁₂ x₀ T_g) t a)
      atTop (𝓝 x_star))
    (hlim_b : Tendsto (fun t ↦ opinionTrajectory φ w₃ (opinionTrajectory φ w₁₂ x₀ T_g) t b)
      atTop (𝓝 x_star)) :
    ∃ (u w : ℝ → Fin N → Fin N → ℝ) (x : ℝ → Fin N → ℝ),
      x 0 = x₀ ∧ w 0 = w₀ ∧ (∀ t ≥ 0, ∀ i j : Fin N, u t i j = 0 ∨ u t i j = u_plus) ∧
      IsControlledODESolution φ (memoryControl s ℓ) u x w ∧ ReachesConsensusAt x x_star := by
  have hab_v : a.val ≤ b.val := Fin.le_def.mp hab
  let x₃ := opinionTrajectory φ w₃ (opinionTrajectory φ w₁₂ x₀ T_g)
  obtain ⟨c₀, hc₀_pos, hc₀_lb⟩ :=
    exists_pos_lower_bound_of_lt_rStar hφ (opinionDiameter_nonneg x₃ 0) hD
  have hphi : ∀ t ≥ 0, ∀ i j : Fin N, c₀ ≤ φ |x₃ t j - x₃ t i| := fun t ht i j ↦ hc₀_lb _
    ⟨abs_nonneg _, (abs_sub_le_opinionDiameter x₃ t j i).trans
      (antitoneOn_opinionDiameter hφ hsol₃ le_rfl ht ht)⟩
  have hlim_up := tendsto_chain_up hφ hsol₃ le_rfl hc₀_pos (fun s hs i j _ _ ↦ hphi s hs i j)
    hlim_a (fun j hj ↦ ⟨_, hw_l j hj, fun s hs ↦ by
      rw [hw₃_k s hs _ _ (fun h ↦ by have := congrArg Fin.val h.1; simp at this; omega)
        (fun h ↦ by have := congrArg Fin.val h.1; simp at this; omega)]⟩)
    (fun s hs i hi q hqi hq1 ↦ by
      have hia : i.val < a.val := Fin.lt_def.mp hi
      rw [hw₃_k s hs i q (fun h ↦ by have := congrArg Fin.val h.1; omega)
        (fun h ↦ by have := congrArg Fin.val h.1; omega)]
      exact hw_o i q hqi.symm (fun ⟨_, h2⟩ ↦ hq1 h2) (fun ⟨h1, _⟩ ↦ by omega))
  have hlim_dn := tendsto_chain_down hφ hsol₃ le_rfl hc₀_pos (fun s hs i j _ _ ↦ hphi s hs i j)
    hlim_b (fun j hj hj1 ↦ ⟨_, hw_r j hj hj1, fun s hs ↦ by
      rw [hw₃_k s hs _ _ (fun h ↦ by have := congrArg Fin.val h.1; simp at this; omega)
        (fun h ↦ by have := congrArg Fin.val h.1; simp at this; omega)]⟩)
    (fun s hs i hi q hqi hq1 ↦ by
      have hib : b.val < i.val := Fin.lt_def.mp hi
      rw [hw₃_k s hs i q (fun h ↦ by have := congrArg Fin.val h.1; omega)
        (fun h ↦ by have := congrArg Fin.val h.1; omega)]
      exact hw_o i q hqi.symm (fun ⟨h1, _⟩ ↦ by omega) (fun ⟨_, h2⟩ ↦ hq1 h2))
  have hcat := isControlledODESolution_concat hφ hT_g hsol₁₂ hsol₃
    (opinionTrajectory_zero _ _ _) hw₃_0
  rw [opinionTrajectory_zero] at hcat
  refine ⟨concatControl T_g u₁₂ u₃, concatWeight T_g w₁₂ w₃,
    opinionTrajectory φ (concatWeight T_g w₁₂ w₃) x₀, opinionTrajectory_zero _ _ _,
    by rw [concatWeight_of_le hT_g, hw₁₂_0], fun t ht i j ↦ ?_, hcat.1,
    reachesConsensusAt_iff.mpr fun i ↦ ?_⟩
  · rw [concatControl_apply]; split_ifs
    exacts [hu₁₂_mem t ht i j, hu₃_mem (t - T_g) (by linarith) i j]
  · have hEv : (fun t ↦ opinionTrajectory φ (concatWeight T_g w₁₂ w₃) x₀ t i) =ᶠ[atTop]
        (fun t ↦ x₃ (t + -T_g) i) := (eventually_ge_atTop T_g).mono fun t ht ↦ by
      dsimp only [x₃]; rw [← sub_eq_add_neg]; exact congrFun (hcat.2.2 t ht) i
    rcases le_or_gt i a with hi | hi
    · have h1 := (hlim_up (a.val - i.val) (by omega)).comp
        (tendsto_atTop_add_const_right _ (-T_g) tendsto_id)
      dsimp only [Function.comp_def] at h1
      simp_rw [show (⟨a.val - (a.val - i.val), by omega⟩ : Fin N) = i from
        Fin.ext (by dsimp; omega)] at h1; exact h1.congr' hEv.symm
    · have hbi : b ≤ i := Fin.le_def.mpr (by have := Fin.lt_def.mp hi; omega)
      have h1 := (hlim_dn (i.val - b.val) (by omega)).comp
        (tendsto_atTop_add_const_right _ (-T_g) tendsto_id)
      dsimp only [Function.comp_def] at h1
      simp_rw [show (⟨b.val + (i.val - b.val), by omega⟩ : Fin N) = i from
        Fin.ext (by dsimp; omega)] at h1; exact h1.congr' hEv.symm

private lemma opinionDrift_embed_two {N : ℕ} (φ : ℝ → ℝ) {w : Fin N → Fin N → ℝ}
    (hw : IsNetworkWeight w) {w₂ : Fin 2 → Fin 2 → ℝ} (hw₂ : IsNetworkWeight w₂)
    {x : Fin N → ℝ} {y : Fin 2 → ℝ} {a b : Fin N} (hab : a ≠ b) {p₀ p₁ : Fin 2} (hp : p₀ ≠ p₁)
    (hw_eq : w a b = w₂ p₀ p₁) (hw0 : ∀ j : Fin N, j ≠ a → j ≠ b → w a j = 0)
    (hx0 : x a = y p₀) (hx1 : x b = y p₁) :
    opinionDrift φ w x a = opinionDrift φ w₂ y p₀ := by
  have h1 : Finset.univ.erase p₀ = {p₁} := by
    fin_cases p₀ <;> fin_cases p₁ <;> [exact absurd rfl hp; decide; decide; exact absurd rfl hp]
  rw [opinionDrift_eq_sum_erase,
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.sum_eq_zero fun j hj ↦ by
      rw [hw0 j (Finset.ne_of_mem_erase (Finset.mem_erase.mp hj).2)
        (Finset.ne_of_mem_erase hj), zero_mul, zero_mul], add_zero,
    opinionDrift_eq_sum_erase, h1, Finset.sum_singleton, inDegree_apply, inDegree_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.sum_eq_zero fun j hj ↦ hw0 j (Finset.ne_of_mem_erase (Finset.mem_erase.mp hj).2)
      (Finset.ne_of_mem_erase hj), add_zero, hw.diag a,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀), h1, Finset.sum_singleton, hw₂.diag p₀,
    hw_eq, hx0, hx1]

/-- **Proposition 3.2**:
for every `N : ℕ`, interaction function `φ`, memory control `(s, ℓ)` with `s 0 = 0`,
`0 < s u_plus`, and `ℓ u_plus ∈ (0, 1]`, admissible `(x₀, x_star)`, and empty network `w₀`,
there exists a `{0, u_plus}`-valued control steering `(x₀, w₀)` to consensus at `x_star`. -/
theorem exists_control_reachesConsensusAt_of_empty {N : ℕ}
    {φ : ℝ → ℝ} {L_φ : ℝ≥0} (hφ : IsInteractionFunction φ L_φ)
    {s ℓ : ℝ → ℝ} {u_plus : ℝ} (hs0 : s 0 = 0)
    (hs_plus : 0 < s u_plus) (hℓ_plus : ℓ u_plus ∈ Ioc (0 : ℝ) 1)
    {x₀ : Fin N → ℝ} {w₀ : Fin N → Fin N → ℝ} {x_star : ℝ}
    (hx₀ : IsAdmissibleInitial φ x₀ x_star) (hw₀ : IsNetworkWeight w₀)
    (hemp : IsEmptyNetwork w₀) :
    ∃ (u w : ℝ → Fin N → Fin N → ℝ) (x : ℝ → Fin N → ℝ),
      x 0 = x₀ ∧ w 0 = w₀ ∧ (∀ t ≥ 0, ∀ i j : Fin N, u t i j = 0 ∨ u t i j = u_plus) ∧
      IsControlledODESolution φ (memoryControl s ℓ) u x w ∧ ReachesConsensusAt x x_star := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · exact ⟨fun _ _ _ ↦ 0, fun _ ↦ w₀, opinionTrajectory φ (fun _ ↦ w₀) x₀,
      opinionTrajectory_zero _ _ _, rfl, fun _ _ i ↦ Fin.elim0 i,
      isControlledODESolution_zero_control hφ hs0 hs_plus.le ⟨hℓ_plus.1.le, hℓ_plus.2⟩
        (isAdmissibleInitial_iff.mp hx₀).1 hw₀, reachesConsensusAt_iff.mpr fun i ↦ Fin.elim0 i⟩
  have : NeZero N := ⟨hN_pos.ne'⟩
  obtain ⟨hx_bdd, hx_ord, hx_mem, hx_ch⟩ := isAdmissibleInitial_iff.mp hx₀
  have hord := isOrderedOpinion_iff.mp hx_ord; have hch := (isRChain_iff.mp hx_ch).2
  by_cases hex : ∃ i₀ : Fin N, x₀ i₀ = x_star
  · obtain ⟨i₀, hi₀⟩ := hex
    let η := rStar φ / 4; have hη : 0 < η := div_pos (rStar_pos hφ) (by norm_num)
    obtain ⟨T_g, u₁₂, w₁₂, hT_g, hw₁₂_0, hsol₁₂, hu₁₂_mem, hxa_g, _, hx_lo, hx_hi, hw_l, hw_r,
      hw_o⟩ := gather_left_and_right hφ hs0 hs_plus hℓ_plus hx_bdd hx_ord hx_ch hw₀ hemp i₀ i₀
      le_rfl hη
    let w₃ : ℝ → Fin N → Fin N → ℝ := fun _ ↦ w₁₂ T_g
    let x₃ := opinionTrajectory φ w₃ (opinionTrajectory φ w₁₂ x₀ T_g)
    have hsol₃ := isControlledODESolution_zero_control hφ hs0 hs_plus.le
      ⟨hℓ_plus.1.le, hℓ_plus.2⟩ (hsol₁₂.valid_x T_g hT_g) (hsol₁₂.valid_w T_g hT_g)
    have hx₃_i₀ : ∀ s ≥ 0, x₃ s i₀ = x_star := fun s hs ↦ by
      have h0 := eq_init_of_row_weights_zero hsol₃ i₀ (fun _ _ j hji ↦ hw_o i₀ j hji.symm
        (fun ⟨h1, _⟩ ↦ lt_irrefl _ h1) (fun ⟨h1, _⟩ ↦ lt_irrefl _ h1)) hs
      dsimp only [x₃] at h0 ⊢; rwa [opinionTrajectory_zero, hxa_g, hi₀] at h0
    have hD3 : opinionDiameter x₃ 0 < rStar φ := by
      have hm : x_star - η ≤ minOpinion x₃ 0 := le_minOpinion_iff.mpr fun i ↦ by
        dsimp only [x₃]; rw [opinionTrajectory_zero]; rcases le_or_gt i i₀ with hi | hi
        · simpa [hi₀] using (hx_lo i hi).1
        · linarith [(hx_hi i hi.le).1, hi₀]
      have hM : maxOpinion x₃ 0 ≤ x_star + η := maxOpinion_le_iff.mpr fun i ↦ by
        dsimp only [x₃]; rw [opinionTrajectory_zero]; rcases le_or_gt i i₀ with hi | hi
        · linarith [(hx_lo i hi).2, hi₀]
        · simpa [hi₀] using (hx_hi i hi.le).2
      rw [opinionDiameter_eq_sub]; linarith [rStar_pos hφ, show η = rStar φ / 4 from rfl]
    have hlim := tendsto_const_nhds.congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ (hx₃_i₀ s hs).symm)
    exact finish_from_gathered hφ hT_g hw₁₂_0 hsol₁₂ hu₁₂_mem rfl hsol₃ (fun _ _ _ _ ↦ Or.inl rfl)
      i₀ i₀ le_rfl (Nat.le_succ _) hw_l hw_r hw_o (fun _ _ _ _ _ _ ↦ rfl) hD3 hlim hlim
  · push Not at hex
    let S : Finset (Fin N) := Finset.univ.filter fun i ↦ x₀ i < x_star
    have hS_ne : S.Nonempty := by
      obtain ⟨im, him⟩ := exists_eq_vecMin x₀; refine ⟨im, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_le_of_ne (him ▸ hx_mem.1) (hex im)⟩⟩
    let a : Fin N := S.max' hS_ne
    have ha_lt_star : x₀ a < x_star := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
    have ha_succ : a.val + 1 < N := by
      by_contra hge; obtain ⟨iM, hiM⟩ := exists_eq_vecMax x₀
      linarith [hx_mem.2, hiM, hord (Fin.le_def.mpr (by omega : iM.val ≤ a.val))]
    let b : Fin N := ⟨a.val + 1, ha_succ⟩
    have hab_le : a ≤ b := Fin.mk_le_mk.mpr (Nat.le_succ _)
    have hab_ne : a ≠ b := Fin.ne_of_val_ne (by simp [b])
    have hb_gt_star : x_star < x₀ b := lt_of_le_of_ne (le_of_not_gt fun hlt ↦ by
      have hba : b.val ≤ a.val := Fin.le_def.mp (Finset.le_max' S b
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
      simp [b] at hba) (Ne.symm (hex b))
    have hgap_ab : x₀ b - x₀ a < rStar φ := by
      rw [← abs_of_nonneg (sub_nonneg.mpr (hord hab_le))]; exact hch a.val ha_succ
    let η := (rStar φ - (x₀ b - x₀ a)) / 4; have hη : 0 < η := div_pos (by linarith) (by norm_num)
    obtain ⟨T_g, u₁₂, w₁₂, hT_g, hw₁₂_0, hsol₁₂, hu₁₂_mem, hxa_g, hxb_g, hx_lo, hx_hi, hw_l,
      hw_r, hw_o⟩ := gather_left_and_right hφ hs0 hs_plus hℓ_plus hx_bdd hx_ord hx_ch hw₀ hemp
      a b hab_le hη
    let x₀₂ : Fin 2 → ℝ := ![x₀ a, x₀ b]
    let w₀₂ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
    have hx₀₂_bdd : IsBoundedOpinion x₀₂ := isBoundedOpinion_iff.mpr (Fin.forall_fin_two.mpr
      ⟨isBoundedOpinion_iff.mp hx_bdd a, isBoundedOpinion_iff.mp hx_bdd b⟩)
    have hw₀₂_val : IsNetworkWeight w₀₂ := isNetworkWeight_iff.mpr
      ⟨fun i j ↦ by dsimp [w₀₂]; split_ifs <;> norm_num, fun i ↦ by simp [w₀₂]⟩
    have hw₀₂_emp : IsEmptyNetwork w₀₂ := isEmptyNetwork_iff.mpr fun i j hij ↦ by simp [w₀₂, hij]
    obtain ⟨T_ab, T_ba, hT_ab, hT_ba, _, hcons_two⟩ := exists_switchTimes_twoAgent_of_empty hφ hs0
      hs_plus hℓ_plus hx₀₂_bdd (ha_lt_star.trans hb_gt_star) hgap_ab hw₀₂_val hw₀₂_emp
      ⟨ha_lt_star.le, hb_gt_star.le⟩
    let u_two := twoAgentSwitchControl u_plus T_ab T_ba
    let w_two := twoAgentSwitchWeight s ℓ u_plus T_ab T_ba w₀₂
    let u₃ : ℝ → Fin N → Fin N → ℝ := fun t i j ↦
      if i = a ∧ j = b then u_two t 0 1 else if i = b ∧ j = a then u_two t 1 0 else 0
    let w₃ : ℝ → Fin N → Fin N → ℝ := fun t i j ↦
      if i = a ∧ j = b then w_two t 0 1 else if i = b ∧ j = a then w_two t 1 0 else w₁₂ T_g i j
    let x₃ := opinionTrajectory φ w₃ (opinionTrajectory φ w₁₂ x₀ T_g)
    have hw_ab0 : w₁₂ T_g a b = 0 := hw_o a b hab_ne (fun ⟨h1, _⟩ ↦ lt_irrefl _ h1)
      (fun ⟨h1, _⟩ ↦ by simp [b] at h1)
    have hw_ba0 : w₁₂ T_g b a = 0 := hw_o b a hab_ne.symm (fun ⟨h1, _⟩ ↦ by simp [b] at h1)
      (fun ⟨h1, _⟩ ↦ lt_irrefl _ h1)
    have hw₃_0 : w₃ 0 = w₁₂ T_g := by
      ext i j; dsimp [w₃]; split_ifs with h1 h2
      · rw [h1.1, h1.2, hw_ab0]; dsimp [w_two]
        rw [twoAgentSwitchWeight_zero hw₀₂_val hT_ab hT_ba]; simp [w₀₂]
      · rw [h2.1, h2.2, hw_ba0]; dsimp [w_two]
        rw [twoAgentSwitchWeight_zero hw₀₂_val hT_ab hT_ba]; simp [w₀₂]
      · rfl
    have h01 := switchScalar_cont_and_int s ℓ hs0 hs_plus.le ⟨hℓ_plus.1.le, hℓ_plus.2⟩
      ((isNetworkWeight_iff.mp hw₀₂_val).1 0 1) hT_ab
    have h10 := switchScalar_cont_and_int s ℓ hs0 hs_plus.le ⟨hℓ_plus.1.le, hℓ_plus.2⟩
      ((isNetworkWeight_iff.mp hw₀₂_val).1 1 0) hT_ba
    have hsol₃ : IsControlledODESolution φ (memoryControl s ℓ) u₃ x₃ w₃ := by
      refine isControlledODESolution_opinionTrajectory hφ (memoryControl s ℓ)
        (hsol₁₂.valid_x T_g hT_g) (fun t ht ↦ isNetworkWeight_iff.mpr ⟨fun i j ↦ ?_,
          fun i ↦ ?_⟩) (fun i j ↦ ?_) (fun t ht i j hij ↦ ?_)
      · dsimp [w₃]; split_ifs
        exacts [h01.1 t ht, h10.1 t ht, (isNetworkWeight_iff.mp (hsol₁₂.valid_w T_g hT_g)).1 i j]
      · dsimp [w₃]; split_ifs with h1 h2
        exacts [absurd (h1.1.symm.trans h1.2) hab_ne, absurd (h2.1.symm.trans h2.2) hab_ne.symm,
          (hsol₁₂.valid_w T_g hT_g).diag i]
      · dsimp [w₃]; split_ifs
        exacts [by simpa [w_two] using h01.2.1, by simpa [w_two] using h10.2.1,
          continuousOn_const]
      · dsimp [w₃, u₃]; split_ifs
        · simpa [w_two, u_two, twoAgentSwitchControl_apply, twoAgentSwitchWeight_apply] using
            h01.2.2 t ht
        · simpa [w_two, u_two, twoAgentSwitchControl_apply, twoAgentSwitchWeight_apply] using
            h10.2.2 t ht
        · simp [memoryControl_apply, hs0]
    let y : ℝ → Fin 2 → ℝ := fun t ↦ ![x₃ t a, x₃ t b]
    have hsol_y : IsControlledODESolution φ (memoryControl s ℓ) u_two y w_two := by
      have hsol_2 := isControlledODESolution_twoAgentSwitch hφ hs0 hs_plus.le
        ⟨hℓ_plus.1.le, hℓ_plus.2⟩ hT_ab hT_ba hx₀₂_bdd hw₀₂_val
      refine ⟨fun t ht ↦ isBoundedOpinion_iff.mpr (Fin.forall_fin_two.mpr
        ⟨isBoundedOpinion_iff.mp (hsol₃.valid_x t ht) a,
         isBoundedOpinion_iff.mp (hsol₃.valid_x t ht) b⟩), hsol_2.valid_w,
        fun i ↦ by fin_cases i <;> [exact hsol₃.cont_x a; exact hsol₃.cont_x b],
        hsol_2.cont_w, fun t ht i ↦ ?_, hsol_2.weight_int⟩
      fin_cases i
      · change HasDerivWithinAt (fun s ↦ y s 0) (opinionDrift φ (w_two t) (y t) 0) (Ici 0) t
        rw [← opinionDrift_embed_two φ (hsol₃.valid_w t ht) (hsol_2.valid_w t ht) hab_ne
          (p₀ := 0) (p₁ := 1) (by decide)
          (by dsimp only [w₃]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h)])
          (fun j hja hjb ↦ by
            dsimp only [w₃]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hjb),
              ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hab_ne)]
            exact hw_o a j hja.symm (fun ⟨h1, _⟩ ↦ lt_irrefl _ h1)
              (fun ⟨h1, _⟩ ↦ by simp [b] at h1)) rfl rfl]
        exact hsol₃.deriv_x t ht a
      · change HasDerivWithinAt (fun s ↦ y s 1) (opinionDrift φ (w_two t) (y t) 1) (Ici 0) t
        rw [← opinionDrift_embed_two φ (hsol₃.valid_w t ht) (hsol_2.valid_w t ht) hab_ne.symm
          (p₀ := 1) (p₁ := 0) (by decide)
          (by dsimp only [w₃]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hab_ne.symm),
            ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h)])
          (fun j hjb hja ↦ by
            dsimp only [w₃]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hab_ne.symm),
              ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hja)]
            exact hw_o b j hjb.symm (fun ⟨h1, _⟩ ↦ by simp [b] at h1)
              (fun ⟨h1, _⟩ ↦ lt_irrefl _ h1)) rfl rfl]
        exact hsol₃.deriv_x t ht b
    have hy_eq : ∀ t ≥ 0, y t = opinionTrajectory φ w_two x₀₂ t := fun t ht ↦ by
      have hy0 : y 0 = x₀₂ := by
        ext i; fin_cases i <;> simp [y, x₃, opinionTrajectory_zero, hxa_g, hxb_g, x₀₂]
      simpa [hy0] using eq_opinionTrajectory_of_isControlledODESolution hφ hsol_y ht
    have hD3 : opinionDiameter x₃ 0 < rStar φ := by
      have hm : x₀ a - η ≤ minOpinion x₃ 0 := le_minOpinion_iff.mpr fun i ↦ by
        dsimp only [x₃]; rw [opinionTrajectory_zero]; rcases le_or_gt i a with hi | hi
        · exact (hx_lo i hi).1
        · have := (hx_hi i (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hi)))).1
          linarith [ha_lt_star, hb_gt_star]
      have hM : maxOpinion x₃ 0 ≤ x₀ b + η := maxOpinion_le_iff.mpr fun i ↦ by
        dsimp only [x₃]; rw [opinionTrajectory_zero]; rcases le_or_gt i a with hi | hi
        · have := (hx_lo i hi).2; linarith [ha_lt_star, hb_gt_star]
        · exact (hx_hi i (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hi)))).2
      rw [opinionDiameter_eq_sub]; linarith [show η = (rStar φ - (x₀ b - x₀ a)) / 4 from rfl]
    refine finish_from_gathered hφ hT_g hw₁₂_0 hsol₁₂ hu₁₂_mem hw₃_0 hsol₃ (fun t _ i j ↦ ?_) a b
      hab_le (by simp [b]) hw_l hw_r hw_o (fun _ _ i j h1 h2 ↦ by
        dsimp [w₃]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]) hD3 ?_ ?_
    · dsimp [u₃]; split_ifs
      exacts [twoAgentSwitchControl_mem u_plus T_ab T_ba t 0 1,
        twoAgentSwitchControl_mem u_plus T_ab T_ba t 1 0, Or.inl rfl]
    · exact (reachesConsensusAt_iff.mp hcons_two 0).congr' ((eventually_ge_atTop (0 : ℝ)).mono
        fun t ht ↦ by simpa [y] using (congrFun (hy_eq t ht) 0).symm)
    · exact (reachesConsensusAt_iff.mp hcons_two 1).congr' ((eventually_ge_atTop (0 : ℝ)).mono
        fun t ht ↦ by simpa [y] using (congrFun (hy_eq t ht) 1).symm)

/-- Concrete non-degenerate `N = 3` witness instantiating
`exists_control_reachesConsensusAt_of_empty`. -/
theorem controllability_empty_intended_witness :
    let x₀ : Fin 3 → ℝ := ![-1 / 2, 0, 1 / 2]
    let w₀ : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = j then 1 else 0
    IsAdmissibleInitial expInteraction x₀ (1 / 4) ∧
      IsNetworkWeight w₀ ∧ IsEmptyNetwork w₀ ∧
      ∃ (u w : ℝ → Fin 3 → Fin 3 → ℝ) (x : ℝ → Fin 3 → ℝ),
        x 0 = x₀ ∧ w 0 = w₀ ∧ (∀ t ≥ 0, ∀ i j : Fin 3, u t i j = 0 ∨ u t i j = 1) ∧
        IsControlledODESolution expInteraction (memoryControl (quadRate 1) linearTarget) u x w ∧
        ReachesConsensusAt x (1 / 4) := by
  intro x₀ w₀
  have hx₀_adm : IsAdmissibleInitial expInteraction x₀ (1 / 4) := by
    refine isAdmissibleInitial_iff.mpr ⟨isBoundedOpinion_iff.mpr fun i ↦ ?_,
      isOrderedOpinion_iff.mpr fun i j hij ↦ ?_, ⟨?_, ?_⟩, isRChain_iff.mpr ⟨?_, fun i hi ↦ ?_⟩⟩
    · fin_cases i <;> norm_num [x₀]
    · fin_cases i <;> fin_cases j <;> simp_all [x₀] <;> norm_num
    · exact (vecMin_le x₀ 0).trans (by norm_num [x₀])
    · exact (by norm_num [x₀] : (1 / 4 : ℝ) ≤ x₀ 2).trans (le_vecMax x₀ 2)
    · rw [rStar_expInteraction]; norm_num
    · rw [rStar_expInteraction]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> norm_num [x₀]
  have hw₀_val : IsNetworkWeight w₀ := isNetworkWeight_iff.mpr
    ⟨fun i j ↦ by dsimp [w₀]; split_ifs <;> norm_num, fun i ↦ by simp [w₀]⟩
  have hw₀_emp : IsEmptyNetwork w₀ := isEmptyNetwork_iff.mpr fun i j hij ↦ by simp [w₀, hij]
  exact ⟨hx₀_adm, hw₀_val, hw₀_emp, exists_control_reachesConsensusAt_of_empty
    isInteractionFunction_expInteraction (quadRate_zero 1) (by norm_num [quadRate_apply])
    (by rw [linearTarget_one]; exact ⟨zero_lt_one, le_rfl⟩) hx₀_adm hw₀_val hw₀_emp⟩

end Papers.arxiv_2404_09849
