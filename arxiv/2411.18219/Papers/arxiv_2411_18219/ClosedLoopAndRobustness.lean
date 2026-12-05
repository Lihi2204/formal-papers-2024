/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Eising, Florian Dörfler, "On analysis
   of open optimization algorithms", arXiv:2411.18219, https://arxiv.org/abs/2411.18219.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18219.Dissipativity
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Loop Contraction, Small-Gain Interconnection, and Noise Robustness

This module formalizes Section 5.1 and Section 5.2 of Jaap Eising and Florian Dörfler,
*"On analysis of open optimization algorithms"* (`arXiv:2411.18219`).

## Main declarations

* **Section 5.1 closed-loop interconnection**:
  `closedLoop_isExpContracting_of_isExpIncrementallyDissipative`,
  `closedLoop_isExpContracting_of_quadStorage`.
* **Section 5.2 incremental small-gain remark**:
  `closedLoop_isNonexpansive_of_smallGain`,
  `closedLoop_isNonexpansive_of_smallGain_pos`.
* **Incremental `ℓ²`-gain energy inequalities**:
  `sum_range_norm_output_sq_le_of_l2Gain`,
  `tsum_norm_output_sq_le_of_l2Gain`,
  `summable_norm_sq_of_summable_norm`.
* **Section 5.2 noise-robustness theorem**:
  `openAlg_isExpIncrementallyDissipative_l2Gain`,
  `openAlg_isIncrementallyDissipative_l2Gain`,
  `openAlg_nominal_isExpContracting`,
  `openAlg_nominal_existsUnique_stationaryPoint`,
  `openAlg_nominal_existsUnique_stationaryPoint_of_D11_eq_zero`,
  `openAlg_disturbed_output_l2_bound`,
  `openAlg_disturbed_output_l2_bound_of_summable_norm`,
  `theorem_cor_ell2`.

## Source correspondence

Read against `onlineopt.tex` (`arXiv:2411.18219`):
* Section 5.1: exponential contraction of the closed-loop
  interconnection of a nonlinear plant and an open optimization algorithm under complementary
  quadratic supply rates (`s_p` and `-s_p`).
* Section 5.2:
  non-expansiveness under the incremental `ℓ²` small-gain condition `μ_p * μ_o ≤ 1`,
  finite-horizon and infinite-horizon `ℓ²`-gain bounds, nominal contraction toward a unique
  stationary point, and disturbance-to-output `ℓ²` bounds from `bigRobustnessLMI`.
-/

public section

open Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2411_18219

/-! ### Section 5.1: Closed-loop exponential contraction (`thm: diss into cl`) -/

section ClosedLoopContraction

private lemma prod_storage_pos_of_ne_zero {n_p n_o : ℕ}
    {V_p : EuclideanSpace ℝ (Fin n_p) → ℝ}
    (hVp_pos : ∀ Δξ, Δξ ≠ 0 → 0 < V_p Δξ) (hVp_zero : V_p 0 = 0)
    {V_o : EuclideanSpace ℝ (Fin n_o) → ℝ}
    (hVo_pos : ∀ Δx, Δx ≠ 0 → 0 < V_o Δx) (hVo_zero : V_o 0 = 0)
    {c : ℝ} (hc : 0 < c)
    (w : EuclideanSpace ℝ (Fin n_p) × EuclideanSpace ℝ (Fin n_o)) (hw : w ≠ 0) :
    0 < V_p w.1 + c * V_o w.2 := by
  have hVp_nonneg : 0 ≤ V_p w.1 := by
    by_cases h1 : w.1 = 0
    · rw [h1, hVp_zero]
    · exact (hVp_pos w.1 h1).le
  have hVo_nonneg : 0 ≤ V_o w.2 := by
    by_cases h2 : w.2 = 0
    · rw [h2, hVo_zero]
    · exact (hVo_pos w.2 h2).le
  have hne : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (Prod.ext h.1 h.2)
  rcases hne with h1 | h2
  · have hpos := hVp_pos w.1 h1
    have hmul : 0 ≤ c * V_o w.2 := mul_nonneg hc.le hVo_nonneg
    linarith
  · have hpos : 0 < c * V_o w.2 := mul_pos hc (hVo_pos w.2 h2)
    linarith

/-- Lemma `thm: diss into cl`: if the nonlinear plant (`\eqref{eq:plant}`) is
`γ_p`-exponentially incrementally dissipative with supply `quadSupply S_p` and storage `V_p`,
and the open optimization algorithm (`\eqref{eq:linear system}`–`\eqref{eq:general oracles}`) is
`γ_o`-exponentially incrementally dissipative with complementary supply `-quadSupply S_p` and
storage `V_o`, then their closed-loop interconnection (`ζ_k = d_k`, `ν_k = z_k`) is
exponentially contractive with rate `max γ_p γ_o` and metric `V_p(Δξ) + V_o(Δx)`. -/
theorem closedLoop_isExpContracting_of_isExpIncrementallyDissipative
    {n_p n_o m_u p_y m_d p_z : ℕ}
    (plant : NonlinearPlant n_p p_z m_d)
    (sys : OpenLinearSystem n_o m_u p_y m_d p_z)
    (φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u))
    (S_p : Matrix (Fin m_d ⊕ Fin p_z) (Fin m_d ⊕ Fin p_z) ℝ)
    {V_p : EuclideanSpace ℝ (Fin n_p) → ℝ}
    (hVp_pos : ∀ Δξ, Δξ ≠ 0 → 0 < V_p Δξ) (hVp_zero : V_p 0 = 0)
    {γ_p : ℝ} (hγp₀ : 0 < γ_p) (hγp₁ : γ_p < 1)
    (hplant : IsExpIncrementallyDissipative plant.IsTrajectory (quadSupply S_p) V_p γ_p)
    {V_o : EuclideanSpace ℝ (Fin n_o) → ℝ}
    (hVo_pos : ∀ Δx, Δx ≠ 0 → 0 < V_o Δx) (hVo_zero : V_o 0 = 0)
    {γ_o : ℝ} (hγo₀ : 0 < γ_o) (hγo₁ : γ_o < 1)
    (halg : IsExpIncrementallyDissipative (fun x d z ↦ sys.IsExtAlgTrajectory φ x d z)
      (fun Δz Δd ↦ -quadSupply S_p Δd Δz) V_o γ_o) :
    IsExpContracting (closedLoopStateTraj plant sys φ)
      (fun w : EuclideanSpace ℝ (Fin n_p) × EuclideanSpace ℝ (Fin n_o) ↦ V_p w.1 + V_o w.2)
      (max γ_p γ_o) := by
  rw [isExpContracting_iff]
  rw [isExpIncrementallyDissipative_iff] at hplant halg
  refine ⟨(lt_min hγp₀ hγo₀).trans_le min_le_max, max_lt hγp₁ hγo₁, fun w hw ↦ ?_,
    by simp [hVp_zero, hVo_zero], fun w₁ w₂ hw₁ hw₂ k ↦ ?_⟩
  · simpa only [one_mul] using
      prod_storage_pos_of_ne_zero hVp_pos hVp_zero hVo_pos hVo_zero zero_lt_one w hw
  · rw [closedLoopStateTraj_def] at hw₁ hw₂
    obtain ⟨u₁, y₁, d₁, z₁, hcl₁⟩ := hw₁
    obtain ⟨u₂, y₂, d₂, z₂, hcl₂⟩ := hw₂
    rw [isClosedLoopPlantAlg_iff] at hcl₁ hcl₂
    have hext₁ : sys.IsExtAlgTrajectory φ (fun k ↦ (w₁ k).2) d₁ z₁ := by
      rw [OpenLinearSystem.isExtAlgTrajectory_def]
      exact ⟨u₁, y₁, hcl₁.2⟩
    have hext₂ : sys.IsExtAlgTrajectory φ (fun k ↦ (w₂ k).2) d₂ z₂ := by
      rw [OpenLinearSystem.isExtAlgTrajectory_def]
      exact ⟨u₂, y₂, hcl₂.2⟩
    have h1 := hplant.2 (fun k ↦ (w₁ k).1) z₁ d₁ (fun k ↦ (w₂ k).1) z₂ d₂ hcl₁.1 hcl₂.1 k
    have h2 := halg.2 (fun k ↦ (w₁ k).2) d₁ z₁ (fun k ↦ (w₂ k).2) d₂ z₂ hext₁ hext₂ k
    have hVp_nonneg : 0 ≤ V_p ((w₁ k).1 - (w₂ k).1) := hplant.1 _
    have hVo_nonneg : 0 ≤ V_o ((w₁ k).2 - (w₂ k).2) := halg.1 _
    have hm1 : γ_p * V_p ((w₁ k).1 - (w₂ k).1) ≤
        max γ_p γ_o * V_p ((w₁ k).1 - (w₂ k).1) :=
      mul_le_mul_of_nonneg_right (le_max_left γ_p γ_o) hVp_nonneg
    have hm2 : γ_o * V_o ((w₁ k).2 - (w₂ k).2) ≤
        max γ_p γ_o * V_o ((w₁ k).2 - (w₂ k).2) :=
      mul_le_mul_of_nonneg_right (le_max_right γ_p γ_o) hVo_nonneg
    simp only [Prod.fst_sub, Prod.snd_sub]
    linarith

/-- Specialization of Lemma `thm: diss into cl` to quadratic storage functions `quadStorage P_p`
(`P_p ≻ 0`) and `quadStorage P_o` (`P_o ≻ 0`). -/
theorem closedLoop_isExpContracting_of_quadStorage
    {n_p n_o m_u p_y m_d p_z : ℕ}
    (plant : NonlinearPlant n_p p_z m_d)
    (sys : OpenLinearSystem n_o m_u p_y m_d p_z)
    (φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u))
    (S_p : Matrix (Fin m_d ⊕ Fin p_z) (Fin m_d ⊕ Fin p_z) ℝ)
    {P_p : Matrix (Fin n_p) (Fin n_p) ℝ} (hPp : P_p.PosDef)
    {γ_p : ℝ} (hγp₀ : 0 < γ_p) (hγp₁ : γ_p < 1)
    (hplant : IsExpIncrementallyDissipative plant.IsTrajectory
      (quadSupply S_p) (quadStorage P_p) γ_p)
    {P_o : Matrix (Fin n_o) (Fin n_o) ℝ} (hPo : P_o.PosDef)
    {γ_o : ℝ} (hγo₀ : 0 < γ_o) (hγo₁ : γ_o < 1)
    (halg : IsExpIncrementallyDissipative (fun x d z ↦ sys.IsExtAlgTrajectory φ x d z)
      (fun Δz Δd ↦ -quadSupply S_p Δd Δz) (quadStorage P_o) γ_o) :
    IsExpContracting (closedLoopStateTraj plant sys φ)
      (fun w : EuclideanSpace ℝ (Fin n_p) × EuclideanSpace ℝ (Fin n_o) ↦
        quadStorage P_p w.1 + quadStorage P_o w.2)
      (max γ_p γ_o) :=
  closedLoop_isExpContracting_of_isExpIncrementallyDissipative plant sys φ S_p
    (fun _ h ↦ quadStorage_pos hPp h) (quadStorage_zero P_p) hγp₀ hγp₁ hplant
    (fun _ h ↦ quadStorage_pos hPo h) (quadStorage_zero P_o) hγo₀ hγo₁ halg

end ClosedLoopContraction

/-! ### Section 5.2: Incremental small-gain interconnection (`rem:smallgain`) -/

section SmallGain

private lemma closedLoop_isNonexpansive_of_smallGain_weight
    {n_p n_o m_u p_y m_d p_z : ℕ}
    (plant : NonlinearPlant n_p p_z m_d)
    (sys : OpenLinearSystem n_o m_u p_y m_d p_z)
    (φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u))
    {μ_p μ_o c : ℝ} (hc_pos : 0 < c)
    (hcp : μ_p ^ 2 ≤ c) (hco : c * μ_o ^ 2 ≤ 1)
    {V_p : EuclideanSpace ℝ (Fin n_p) → ℝ}
    (hVp_pos : ∀ Δξ, Δξ ≠ 0 → 0 < V_p Δξ) (hVp_zero : V_p 0 = 0)
    (hplant : IsIncrementallyDissipative plant.IsTrajectory
      (quadSupply (l2GainSupplyMatrix m_d p_z μ_p)) V_p)
    {V_o : EuclideanSpace ℝ (Fin n_o) → ℝ}
    (hVo_pos : ∀ Δx, Δx ≠ 0 → 0 < V_o Δx) (hVo_zero : V_o 0 = 0)
    (halg : IsIncrementallyDissipative (fun x d z ↦ sys.IsExtAlgTrajectory φ x d z)
      (quadSupply (l2GainSupplyMatrix p_z m_d μ_o)) V_o) :
    IsNonexpansive (closedLoopStateTraj plant sys φ)
      (fun w : EuclideanSpace ℝ (Fin n_p) × EuclideanSpace ℝ (Fin n_o) ↦
        V_p w.1 + c * V_o w.2) := by
  rw [isNonexpansive_def]
  rw [isIncrementallyDissipative_iff] at hplant halg
  refine ⟨prod_storage_pos_of_ne_zero hVp_pos hVp_zero hVo_pos hVo_zero hc_pos,
    by simp [hVp_zero, hVo_zero], fun w₁ w₂ hw₁ hw₂ k ↦ ?_⟩
  rw [closedLoopStateTraj_def] at hw₁ hw₂
  obtain ⟨u₁, y₁, d₁, z₁, hcl₁⟩ := hw₁
  obtain ⟨u₂, y₂, d₂, z₂, hcl₂⟩ := hw₂
  rw [isClosedLoopPlantAlg_iff] at hcl₁ hcl₂
  have hext₁ : sys.IsExtAlgTrajectory φ (fun k ↦ (w₁ k).2) d₁ z₁ := by
    rw [OpenLinearSystem.isExtAlgTrajectory_def]
    exact ⟨u₁, y₁, hcl₁.2⟩
  have hext₂ : sys.IsExtAlgTrajectory φ (fun k ↦ (w₂ k).2) d₂ z₂ := by
    rw [OpenLinearSystem.isExtAlgTrajectory_def]
    exact ⟨u₂, y₂, hcl₂.2⟩
  have h1 := hplant.2 (fun k ↦ (w₁ k).1) z₁ d₁ (fun k ↦ (w₂ k).1) z₂ d₂ hcl₁.1 hcl₂.1 k
  have h2 := halg.2 (fun k ↦ (w₁ k).2) d₁ z₁ (fun k ↦ (w₂ k).2) d₂ z₂ hext₁ hext₂ k
  rw [quadSupply_l2GainSupplyMatrix] at h1 h2
  have h2c : c * (V_o ((w₁ (k + 1)).2 - (w₂ (k + 1)).2) - V_o ((w₁ k).2 - (w₂ k).2)) ≤
      c * (-‖z₁ k - z₂ k‖ ^ 2 + μ_o ^ 2 * ‖d₁ k - d₂ k‖ ^ 2) :=
    mul_le_mul_of_nonneg_left h2 hc_pos.le
  have hz_term : (μ_p ^ 2 - c) * ‖z₁ k - z₂ k‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcp) (sq_nonneg _)
  have hd_term : (c * μ_o ^ 2 - 1) * ‖d₁ k - d₂ k‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hco) (sq_nonneg _)
  simp only [Prod.fst_sub, Prod.snd_sub]
  linarith

/-- Remark `rem:smallgain`: if the plant has incremental `ℓ²` gain `≤ μ_p` and the open
optimization algorithm has incremental `ℓ²` gain `≤ μ_o` with `0 ≤ μ_p`, `0 ≤ μ_o`, and
`μ_p * μ_o ≤ 1`, then their closed-loop interconnection is non-expansive with respect to the
positive-definite composite storage `V_p(Δξ) + max(μ_p², (μ_o² + 1)⁻¹) V_o(Δx)`. -/
theorem closedLoop_isNonexpansive_of_smallGain
    {n_p n_o m_u p_y m_d p_z : ℕ}
    (plant : NonlinearPlant n_p p_z m_d)
    (sys : OpenLinearSystem n_o m_u p_y m_d p_z)
    (φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u))
    {μ_p μ_o : ℝ} (hμp : 0 ≤ μ_p) (hμo : 0 ≤ μ_o) (hsg : μ_p * μ_o ≤ 1)
    {V_p : EuclideanSpace ℝ (Fin n_p) → ℝ}
    (hVp_pos : ∀ Δξ, Δξ ≠ 0 → 0 < V_p Δξ) (hVp_zero : V_p 0 = 0)
    (hplant : IsIncrementallyDissipative plant.IsTrajectory
      (quadSupply (l2GainSupplyMatrix m_d p_z μ_p)) V_p)
    {V_o : EuclideanSpace ℝ (Fin n_o) → ℝ}
    (hVo_pos : ∀ Δx, Δx ≠ 0 → 0 < V_o Δx) (hVo_zero : V_o 0 = 0)
    (halg : IsIncrementallyDissipative (fun x d z ↦ sys.IsExtAlgTrajectory φ x d z)
      (quadSupply (l2GainSupplyMatrix p_z m_d μ_o)) V_o) :
    IsNonexpansive (closedLoopStateTraj plant sys φ)
      (fun w : EuclideanSpace ℝ (Fin n_p) × EuclideanSpace ℝ (Fin n_o) ↦
        V_p w.1 + max (μ_p ^ 2) ((μ_o ^ 2 + 1)⁻¹) * V_o w.2) := by
  have hinv_pos : 0 < (μ_o ^ 2 + 1)⁻¹ := inv_pos.mpr (by positivity)
  have hco : max (μ_p ^ 2) ((μ_o ^ 2 + 1)⁻¹) * μ_o ^ 2 ≤ 1 := by
    rcases le_total (μ_p ^ 2) ((μ_o ^ 2 + 1)⁻¹) with h | h
    · rw [max_eq_right h]
      have hden : 0 < μ_o ^ 2 + 1 := by positivity
      rw [inv_mul_eq_div, div_le_one hden]
      linarith
    · rw [max_eq_left h]
      have hprod_nonneg : 0 ≤ μ_p * μ_o := mul_nonneg hμp hμo
      have hsq : (μ_p * μ_o) ^ 2 ≤ 1 := by nlinarith
      linarith [show μ_p ^ 2 * μ_o ^ 2 = (μ_p * μ_o) ^ 2 by ring]
  exact closedLoop_isNonexpansive_of_smallGain_weight plant sys φ
    (lt_max_of_lt_right hinv_pos) (le_max_left _ _) hco
    hVp_pos hVp_zero hplant hVo_pos hVo_zero halg

/-- Remark `rem:smallgain` (positive plant gain `0 < μ_p`): closed-loop non-expansiveness with
composite storage `V_p(Δξ) + μ_p² V_o(Δx)`. -/
theorem closedLoop_isNonexpansive_of_smallGain_pos
    {n_p n_o m_u p_y m_d p_z : ℕ}
    (plant : NonlinearPlant n_p p_z m_d)
    (sys : OpenLinearSystem n_o m_u p_y m_d p_z)
    (φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u))
    {μ_p μ_o : ℝ} (hμp : 0 < μ_p) (hμo : 0 ≤ μ_o) (hsg : μ_p * μ_o ≤ 1)
    {V_p : EuclideanSpace ℝ (Fin n_p) → ℝ}
    (hVp_pos : ∀ Δξ, Δξ ≠ 0 → 0 < V_p Δξ) (hVp_zero : V_p 0 = 0)
    (hplant : IsIncrementallyDissipative plant.IsTrajectory
      (quadSupply (l2GainSupplyMatrix m_d p_z μ_p)) V_p)
    {V_o : EuclideanSpace ℝ (Fin n_o) → ℝ}
    (hVo_pos : ∀ Δx, Δx ≠ 0 → 0 < V_o Δx) (hVo_zero : V_o 0 = 0)
    (halg : IsIncrementallyDissipative (fun x d z ↦ sys.IsExtAlgTrajectory φ x d z)
      (quadSupply (l2GainSupplyMatrix p_z m_d μ_o)) V_o) :
    IsNonexpansive (closedLoopStateTraj plant sys φ)
      (fun w : EuclideanSpace ℝ (Fin n_p) × EuclideanSpace ℝ (Fin n_o) ↦
        V_p w.1 + μ_p ^ 2 * V_o w.2) := by
  have hprod_nonneg : 0 ≤ μ_p * μ_o := mul_nonneg hμp.le hμo
  have hsq : (μ_p * μ_o) ^ 2 ≤ 1 := by nlinarith
  have hco : μ_p ^ 2 * μ_o ^ 2 ≤ 1 := by
    linarith [show μ_p ^ 2 * μ_o ^ 2 = (μ_p * μ_o) ^ 2 by ring]
  exact closedLoop_isNonexpansive_of_smallGain_weight plant sys φ
    (sq_pos_of_pos hμp) le_rfl hco
    hVp_pos hVp_zero hplant hVo_pos hVo_zero halg

end SmallGain

/-! ### Incremental `ℓ²`-gain energy inequalities -/

section L2GainEnergy

/-- Finite-horizon incremental `ℓ²`-gain energy inequality: for any trajectory pair `(x₁, d₁, z₁)`
and `(x₂, d₂, z₂)` of a system incrementally dissipative with respect to
`quadSupply (l2GainSupplyMatrix p_z m_d μ)` and storage `V`,
`∑_{k < N} ‖z₁ k - z₂ k‖² ≤ V(x₁ 0 - x₂ 0) + μ² ∑_{k < N} ‖d₁ k - d₂ k‖²`. -/
theorem sum_range_norm_output_sq_le_of_l2Gain {X : Type*} [Sub X] {p_z m_d : ℕ}
    {IsTraj : (ℕ → X) → (ℕ → EuclideanSpace ℝ (Fin m_d)) →
      (ℕ → EuclideanSpace ℝ (Fin p_z)) → Prop}
    {V : X → ℝ} {μ : ℝ}
    (hdiss : IsIncrementallyDissipative IsTraj
      (quadSupply (l2GainSupplyMatrix p_z m_d μ)) V)
    {x₁ x₂ : ℕ → X} {d₁ d₂ : ℕ → EuclideanSpace ℝ (Fin m_d)}
    {z₁ z₂ : ℕ → EuclideanSpace ℝ (Fin p_z)}
    (hx₁ : IsTraj x₁ d₁ z₁) (hx₂ : IsTraj x₂ d₂ z₂) (N : ℕ) :
    ∑ k ∈ Finset.range N, ‖z₁ k - z₂ k‖ ^ 2 ≤
      V (x₁ 0 - x₂ 0) + μ ^ 2 * ∑ k ∈ Finset.range N, ‖d₁ k - d₂ k‖ ^ 2 := by
  rw [isIncrementallyDissipative_iff] at hdiss
  have hind : ∀ M : ℕ,
      V (x₁ M - x₂ M) + ∑ k ∈ Finset.range M, ‖z₁ k - z₂ k‖ ^ 2 ≤
        V (x₁ 0 - x₂ 0) + μ ^ 2 * ∑ k ∈ Finset.range M, ‖d₁ k - d₂ k‖ ^ 2 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hstep := hdiss.2 x₁ d₁ z₁ x₂ d₂ z₂ hx₁ hx₂ M
      rw [quadSupply_l2GainSupplyMatrix] at hstep
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  have hnonneg : 0 ≤ V (x₁ N - x₂ N) := hdiss.1 _
  linarith [hind N]

/-- Infinite-horizon incremental `ℓ²`-gain energy inequality: when `‖d₁ k - d₂ k‖²` is summable,
`‖z₁ k - z₂ k‖²` is summable and
`∑' k, ‖z₁ k - z₂ k‖² ≤ V(x₁ 0 - x₂ 0) + μ² ∑' k, ‖d₁ k - d₂ k‖²`. -/
theorem tsum_norm_output_sq_le_of_l2Gain {X : Type*} [Sub X] {p_z m_d : ℕ}
    {IsTraj : (ℕ → X) → (ℕ → EuclideanSpace ℝ (Fin m_d)) →
      (ℕ → EuclideanSpace ℝ (Fin p_z)) → Prop}
    {V : X → ℝ} {μ : ℝ}
    (hdiss : IsIncrementallyDissipative IsTraj
      (quadSupply (l2GainSupplyMatrix p_z m_d μ)) V)
    {x₁ x₂ : ℕ → X} {d₁ d₂ : ℕ → EuclideanSpace ℝ (Fin m_d)}
    {z₁ z₂ : ℕ → EuclideanSpace ℝ (Fin p_z)}
    (hx₁ : IsTraj x₁ d₁ z₁) (hx₂ : IsTraj x₂ d₂ z₂)
    (hd : Summable (fun k ↦ ‖d₁ k - d₂ k‖ ^ 2)) :
    Summable (fun k ↦ ‖z₁ k - z₂ k‖ ^ 2) ∧
      ∑' k : ℕ, ‖z₁ k - z₂ k‖ ^ 2 ≤
        V (x₁ 0 - x₂ 0) + μ ^ 2 * ∑' k : ℕ, ‖d₁ k - d₂ k‖ ^ 2 := by
  have hbound : ∀ N : ℕ, ∑ k ∈ Finset.range N, ‖z₁ k - z₂ k‖ ^ 2 ≤
      V (x₁ 0 - x₂ 0) + μ ^ 2 * ∑' k : ℕ, ‖d₁ k - d₂ k‖ ^ 2 := by
    intro N
    have hfin := sum_range_norm_output_sq_le_of_l2Gain hdiss hx₁ hx₂ N
    have hsum_le : ∑ k ∈ Finset.range N, ‖d₁ k - d₂ k‖ ^ 2 ≤
        ∑' k : ℕ, ‖d₁ k - d₂ k‖ ^ 2 :=
      hd.sum_le_tsum (Finset.range N) (fun _ _ ↦ sq_nonneg _)
    have hmul_le : μ ^ 2 * ∑ k ∈ Finset.range N, ‖d₁ k - d₂ k‖ ^ 2 ≤
        μ ^ 2 * ∑' k : ℕ, ‖d₁ k - d₂ k‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsum_le (sq_nonneg μ)
    linarith
  exact ⟨summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hbound,
    Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) hbound⟩

/-- Any `ℓ¹`-summable sequence (`∑' k, ‖u k‖ < ∞`) is `ℓ²`-summable (`∑' k, ‖u k‖² < ∞`). -/
theorem summable_norm_sq_of_summable_norm {α : Type*} [SeminormedAddCommGroup α]
    {u : ℕ → α} (hu : Summable (fun k ↦ ‖u k‖)) :
    Summable (fun k ↦ ‖u k‖ ^ 2) := by
  have htend : Filter.Tendsto (fun k ↦ ‖u k‖) Filter.atTop (nhds 0) :=
    hu.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    ((summable_nat_add_iff N).mpr hu)
  have hlt : ‖u (k + N)‖ < 1 := by
    have hdist := hN (k + N) (Nat.le_add_left N k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
    exact hdist
  have hnonneg : 0 ≤ ‖u (k + N)‖ := norm_nonneg _
  nlinarith

end L2GainEnergy

/-! ### Section 5.2: Noise-robustness theorem (`cor:ell2`) -/

section NoiseRobustness

/-- Theorem `cor:ell2` (Bullet 1, exponential form): if `P ⪰ 0`, `0 ≤ λ`, `φ` satisfies
`quadSupply S_φ (y₁ - y₂) (φ y₁ - φ y₂) ≤ 0`, and `bigRobustnessLMI sys P S_φ γ λ μ ⪰ 0`,
then the open optimization algorithm `(sys, φ)` is `γ`-exponentially incrementally dissipative
with respect to the incremental `ℓ²`-gain supply `quadSupply (l2GainSupplyMatrix p_z m_d μ)` and
storage `quadStorage P`. -/
theorem openAlg_isExpIncrementallyDissipative_l2Gain {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    {P : Matrix (Fin n) (Fin n) ℝ}
    {S_φ : Matrix (Fin p_y ⊕ Fin m_u) (Fin p_y ⊕ Fin m_u) ℝ}
    {γ lam μ : ℝ} {φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u)}
    (hP : P.PosSemidef) (hlam : 0 ≤ lam)
    (hφ : ∀ y₁ y₂, quadSupply S_φ (y₁ - y₂) (φ y₁ - φ y₂) ≤ 0)
    (hLMI : (bigRobustnessLMI sys P S_φ γ lam μ).PosSemidef) :
    IsExpIncrementallyDissipative (fun x d z ↦ sys.IsExtAlgTrajectory φ x d z)
      (quadSupply (l2GainSupplyMatrix p_z m_d μ)) (quadStorage P) γ :=
  sys.isExpIncrementallyDissipative_of_LMI hP hlam hφ (bigRobustnessLMI_def .. ▸ hLMI)

/-- Theorem `cor:ell2` (Bullet 1, incremental `ℓ²` gain `≤ |μ|`): under the hypotheses of
`openAlg_isExpIncrementallyDissipative_l2Gain` with `γ ≤ 1`, `(sys, φ)` is incrementally
dissipative with respect to `quadSupply (l2GainSupplyMatrix p_z m_d μ)` and `quadStorage P`. -/
theorem openAlg_isIncrementallyDissipative_l2Gain {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    {P : Matrix (Fin n) (Fin n) ℝ}
    {S_φ : Matrix (Fin p_y ⊕ Fin m_u) (Fin p_y ⊕ Fin m_u) ℝ}
    {γ lam μ : ℝ} {φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u)}
    (hP : P.PosSemidef) (hγ₁ : γ ≤ 1) (hlam : 0 ≤ lam)
    (hφ : ∀ y₁ y₂, quadSupply S_φ (y₁ - y₂) (φ y₁ - φ y₂) ≤ 0)
    (hLMI : (bigRobustnessLMI sys P S_φ γ lam μ).PosSemidef) :
    IsIncrementallyDissipative (fun x d z ↦ sys.IsExtAlgTrajectory φ x d z)
      (quadSupply (l2GainSupplyMatrix p_z m_d μ)) (quadStorage P) := by
  have hexp := openAlg_isExpIncrementallyDissipative_l2Gain sys hP hlam hφ hLMI
  rw [isExpIncrementallyDissipative_iff] at hexp
  rw [isIncrementallyDissipative_iff]
  refine ⟨hexp.1, fun x₁ d₁ z₁ x₂ d₂ z₂ hx₁ hx₂ k ↦ ?_⟩
  have hstep := hexp.2 x₁ d₁ z₁ x₂ d₂ z₂ hx₁ hx₂ k
  have hnonneg : 0 ≤ quadStorage P (x₁ k - x₂ k) := quadStorage_nonneg hP _
  have hγ_le : γ * quadStorage P (x₁ k - x₂ k) ≤ quadStorage P (x₁ k - x₂ k) := by
    nlinarith
  linarith

/-- Theorem `cor:ell2` (Bullet 2, nominal exponential contraction): when `d_k = 0`, the nominal
state trajectories `sys.IsNominalStateTraj φ` are exponentially contracting with rate `γ` and
metric `quadStorage P`. -/
theorem openAlg_nominal_isExpContracting {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    {P : Matrix (Fin n) (Fin n) ℝ}
    {S_φ : Matrix (Fin p_y ⊕ Fin m_u) (Fin p_y ⊕ Fin m_u) ℝ}
    {γ lam μ : ℝ} {φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u)}
    (hP : P.PosDef) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hlam : 0 ≤ lam)
    (hφ : ∀ y₁ y₂, quadSupply S_φ (y₁ - y₂) (φ y₁ - φ y₂) ≤ 0)
    (hLMI : (bigRobustnessLMI sys P S_φ γ lam μ).PosSemidef) :
    IsExpContracting (sys.IsNominalStateTraj φ) (quadStorage P) γ := by
  have hexp := openAlg_isExpIncrementallyDissipative_l2Gain sys hP.posSemidef hlam hφ hLMI
  rw [isExpIncrementallyDissipative_iff] at hexp
  rw [isExpContracting_iff]
  refine ⟨hγ₀, hγ₁, fun _ h ↦ quadStorage_pos hP h, quadStorage_zero P,
    fun x₁ x₂ hx₁ hx₂ k ↦ ?_⟩
  rw [OpenLinearSystem.isNominalStateTraj_def] at hx₁ hx₂
  obtain ⟨u₁, y₁, z₁, h₁⟩ := hx₁
  obtain ⟨u₂, y₂, z₂, h₂⟩ := hx₂
  have hext₁ : sys.IsExtAlgTrajectory φ x₁ 0 z₁ := by
    rw [OpenLinearSystem.isExtAlgTrajectory_def]
    exact ⟨u₁, y₁, h₁⟩
  have hext₂ : sys.IsExtAlgTrajectory φ x₂ 0 z₂ := by
    rw [OpenLinearSystem.isExtAlgTrajectory_def]
    exact ⟨u₂, y₂, h₂⟩
  have hstep := hexp.2 x₁ 0 z₁ x₂ 0 z₂ hext₁ hext₂ k
  rw [quadSupply_l2GainSupplyMatrix] at hstep
  simp only [Pi.zero_apply, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero] at hstep
  linarith [sq_nonneg ‖z₁ k - z₂ k‖]

private lemma openAlg_nominal_step_quad_bounds {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    {P : Matrix (Fin n) (Fin n) ℝ}
    {S_φ : Matrix (Fin p_y ⊕ Fin m_u) (Fin p_y ⊕ Fin m_u) ℝ}
    {γ lam μ : ℝ} {φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u)}
    (hP : P.PosSemidef) (hlam : 0 ≤ lam)
    (hφ : ∀ y₁ y₂, quadSupply S_φ (y₁ - y₂) (φ y₁ - φ y₂) ≤ 0)
    (hLMI : (bigRobustnessLMI sys P S_φ γ lam μ).PosSemidef)
    {x₁ x₂ x₁' x₂' : EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : EuclideanSpace ℝ (Fin m_u)}
    {y₁ y₂ : EuclideanSpace ℝ (Fin p_y)}
    {z₁ z₂ : EuclideanSpace ℝ (Fin p_z)}
    (hx₁ : x₁'.ofLp = sys.A *ᵥ x₁.ofLp + sys.B₁ *ᵥ u₁.ofLp)
    (hy₁ : y₁.ofLp = sys.C₁ *ᵥ x₁.ofLp + sys.D₁₁ *ᵥ u₁.ofLp)
    (hz₁ : z₁.ofLp = sys.C₂ *ᵥ x₁.ofLp + sys.D₂₁ *ᵥ u₁.ofLp)
    (hu₁ : u₁ = φ y₁)
    (hx₂ : x₂'.ofLp = sys.A *ᵥ x₂.ofLp + sys.B₁ *ᵥ u₂.ofLp)
    (hy₂ : y₂.ofLp = sys.C₁ *ᵥ x₂.ofLp + sys.D₁₁ *ᵥ u₂.ofLp)
    (hz₂ : z₂.ofLp = sys.C₂ *ᵥ x₂.ofLp + sys.D₂₁ *ᵥ u₂.ofLp)
    (hu₂ : u₂ = φ y₂) :
    quadStorage P (x₁' - x₂') ≤ γ * quadStorage P (x₁ - x₂) ∧
      ‖z₁ - z₂‖ ^ 2 ≤ γ * quadStorage P (x₁ - x₂) := by
  have hx_eq : WithLp.toLp 2
      (sys.A *ᵥ (x₁ - x₂).ofLp + sys.B₁ *ᵥ (u₁ - u₂).ofLp +
        sys.B₂ *ᵥ (0 : EuclideanSpace ℝ (Fin m_d)).ofLp) = x₁' - x₂' := by
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_sub, WithLp.ofLp_zero, Matrix.mulVec_sub,
      Matrix.mulVec_zero, add_zero, hx₁, hx₂]
    abel
  have hy_eq : WithLp.toLp 2
      (sys.C₁ *ᵥ (x₁ - x₂).ofLp + sys.D₁₁ *ᵥ (u₁ - u₂).ofLp +
        sys.D₁₂ *ᵥ (0 : EuclideanSpace ℝ (Fin m_d)).ofLp) = y₁ - y₂ := by
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_sub, WithLp.ofLp_zero, Matrix.mulVec_sub,
      Matrix.mulVec_zero, add_zero, hy₁, hy₂]
    abel
  have hz_eq : WithLp.toLp 2
      (sys.C₂ *ᵥ (x₁ - x₂).ofLp + sys.D₂₁ *ᵥ (u₁ - u₂).ofLp +
        sys.D₂₂ *ᵥ (0 : EuclideanSpace ℝ (Fin m_d)).ofLp) = z₁ - z₂ := by
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_sub, WithLp.ofLp_zero, Matrix.mulVec_sub,
      Matrix.mulVec_zero, add_zero, hz₁, hz₂]
    abel
  have hnonneg := quadForm_nonneg_of_posSemidef hLMI
    (stackVec (x₁ - x₂) (stackVec (u₁ - u₂) 0))
  rw [quadForm_bigRobustnessLMI, hx_eq, hy_eq, hz_eq] at hnonneg
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero] at hnonneg
  have horacle : lam * quadSupply S_φ (y₁ - y₂) (u₁ - u₂) ≤ 0 := by
    rw [hu₁, hu₂]
    exact mul_nonpos_of_nonneg_of_nonpos hlam (hφ y₁ y₂)
  have hP_next : 0 ≤ quadStorage P (x₁' - x₂') := quadStorage_nonneg hP _
  have hz_sq : 0 ≤ ‖z₁ - z₂‖ ^ 2 := sq_nonneg _
  exact ⟨by linarith, by linarith⟩

/-- Theorem `cor:ell2` (Bullet 2, existence, uniqueness, and convergence to the nominal
stationary point): under nominal feedback well-posedness `hwp`, `(sys, φ)` admits a unique
nominal stationary point `(xStar, uStar, yStar, zStar)`, and every nominal trajectory
`sys.IsOpenAlgTrajectory φ x u y 0 z` satisfies `x k → xStar` and `z k → zStar` with
`quadStorage P (x k - xStar) ≤ γ ^ k * quadStorage P (x 0 - xStar)`. -/
theorem openAlg_nominal_existsUnique_stationaryPoint {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    {P : Matrix (Fin n) (Fin n) ℝ}
    {S_φ : Matrix (Fin p_y ⊕ Fin m_u) (Fin p_y ⊕ Fin m_u) ℝ}
    {γ lam μ : ℝ} {φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u)}
    (hP : P.PosDef) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hlam : 0 ≤ lam)
    (hφ : ∀ y₁ y₂, quadSupply S_φ (y₁ - y₂) (φ y₁ - φ y₂) ≤ 0)
    (hLMI : (bigRobustnessLMI sys P S_φ γ lam μ).PosSemidef)
    (hwp : ∀ x : EuclideanSpace ℝ (Fin n),
      ∃! y : EuclideanSpace ℝ (Fin p_y),
        y.ofLp = sys.C₁ *ᵥ x.ofLp + sys.D₁₁ *ᵥ (φ y).ofLp) :
    (∃! p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m_u) ×
        EuclideanSpace ℝ (Fin p_y) × EuclideanSpace ℝ (Fin p_z),
      sys.IsNominalStationaryPoint φ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
    ∀ x u y z xStar uStar yStar zStar,
      sys.IsOpenAlgTrajectory φ x u y 0 z →
      sys.IsNominalStationaryPoint φ xStar uStar yStar zStar →
      Filter.Tendsto x Filter.atTop (nhds xStar) ∧
      Filter.Tendsto z Filter.atTop (nhds zStar) ∧
      ∀ k : ℕ, quadStorage P (x k - xStar) ≤ γ ^ k * quadStorage P (x 0 - xStar) := by
  let yOf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p_y) :=
    fun x ↦ (hwp x).choose
  have hyOf : ∀ x, (yOf x).ofLp = sys.C₁ *ᵥ x.ofLp + sys.D₁₁ *ᵥ (φ (yOf x)).ofLp :=
    fun x ↦ (hwp x).choose_spec.1
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ WithLp.toLp 2 (sys.A *ᵥ x.ofLp + sys.B₁ *ᵥ (φ (yOf x)).ofLp)
  have hF : ∀ x₁ x₂, quadStorage P (F x₁ - F x₂) ≤ γ * quadStorage P (x₁ - x₂) := by
    intro x₁ x₂
    exact (openAlg_nominal_step_quad_bounds sys hP.posSemidef hlam hφ hLMI
      rfl (hyOf x₁) rfl rfl rfl (hyOf x₂) rfl rfl).1
  obtain ⟨⟨xStar₀, hxStar₀, hxStar_uniq⟩, -⟩ :=
    existsUnique_fixedPoint_of_quadStorage_contracting hP hγ₀.le hγ₁ hF
  let yStar₀ := yOf xStar₀
  let uStar₀ := φ yStar₀
  let zStar₀ := WithLp.toLp 2 (sys.C₂ *ᵥ xStar₀.ofLp + sys.D₂₁ *ᵥ uStar₀.ofLp)
  have hstat₀ : sys.IsNominalStationaryPoint φ xStar₀ uStar₀ yStar₀ zStar₀ := by
    rw [OpenLinearSystem.isNominalStationaryPoint_iff]
    refine ⟨?_, hyOf xStar₀, rfl, rfl⟩
    exact congrArg WithLp.ofLp hxStar₀.symm
  have huniq : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m_u) ×
      EuclideanSpace ℝ (Fin p_y) × EuclideanSpace ℝ (Fin p_z),
      sys.IsNominalStationaryPoint φ p.1 p.2.1 p.2.2.1 p.2.2.2 →
      p = (xStar₀, uStar₀, yStar₀, zStar₀) := by
    rintro ⟨x', u', y', z'⟩ hp
    rw [OpenLinearSystem.isNominalStationaryPoint_iff] at hp
    obtain ⟨hx', hy', hz', hu'⟩ := hp
    have hy'_eq : y' = yOf x' := (hwp x').unique (by rw [← hu']; exact hy') (hyOf x')
    have hu'_eq : u' = φ (yOf x') := hu'.trans (congrArg φ hy'_eq)
    have hFx' : F x' = x' := by
      apply WithLp.ofLp_injective 2
      simp only [F, ← hu'_eq, ← hx']
    have hx'_eq : x' = xStar₀ := hxStar_uniq x' hFx'
    subst hx'_eq
    have hy'_eq₀ : y' = yStar₀ := hy'_eq
    have hu'_eq₀ : u' = uStar₀ := hu'_eq
    have hz'_eq₀ : z' = zStar₀ := by
      apply WithLp.ofLp_injective 2
      change z'.ofLp = sys.C₂ *ᵥ x'.ofLp + sys.D₂₁ *ᵥ uStar₀.ofLp
      rw [hz', hu'_eq₀]
    simp only [hy'_eq₀, hu'_eq₀, hz'_eq₀]
  refine ⟨⟨(xStar₀, uStar₀, yStar₀, zStar₀), hstat₀, huniq⟩,
    fun x u y z xStar uStar yStar zStar htraj hstat ↦ ?_⟩
  have hcontr := openAlg_nominal_isExpContracting sys hP hγ₀ hγ₁ hlam hφ hLMI
  have hx_nom : sys.IsNominalStateTraj φ x := by
    rw [OpenLinearSystem.isNominalStateTraj_def]
    exact ⟨u, y, z, htraj⟩
  have hstat_nom : sys.IsNominalStateTraj φ (fun _ ↦ xStar) := by
    rw [OpenLinearSystem.isNominalStateTraj_def]
    exact ⟨fun _ ↦ uStar, fun _ ↦ yStar, fun _ ↦ zStar, hstat.isOpenAlgTrajectory_const⟩
  have hdecay := quadStorage_le_pow_mul_of_isExpContracting hP hcontr hx_nom hstat_nom
  have hx_tendsto : Filter.Tendsto x Filter.atTop (nhds xStar) := by
    have hsub := tendsto_sub_zero_of_isExpContracting hP hcontr hx_nom hstat_nom
    simpa only [sub_add_cancel, zero_add] using hsub.add_const xStar
  have hz_tendsto : Filter.Tendsto z Filter.atTop (nhds zStar) := by
    rw [OpenLinearSystem.isOpenAlgTrajectory_iff] at htraj
    rw [OpenLinearSystem.isNominalStationaryPoint_iff] at hstat
    have hz_sq_le : ∀ k : ℕ, ‖z k - zStar‖ ^ 2 ≤
        γ * (γ ^ k * quadStorage P (x 0 - xStar)) := by
      intro k
      obtain ⟨hxk, hyk, hzk⟩ := (sys.isTrajectory_iff x u y 0 z).mp htraj.1 k
      simp only [Pi.zero_apply, WithLp.ofLp_zero, Matrix.mulVec_zero, add_zero] at hxk hyk hzk
      have hb := (openAlg_nominal_step_quad_bounds sys hP.posSemidef hlam hφ hLMI
        hxk hyk hzk (htraj.2 k) hstat.1 hstat.2.1 hstat.2.2.1 hstat.2.2.2).2
      exact hb.trans (mul_le_mul_of_nonneg_left (hdecay k) hγ₀.le)
    have hpow : Filter.Tendsto (fun k ↦ γ * (γ ^ k * quadStorage P (x 0 - xStar)))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero, zero_mul] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀.le hγ₁).mul_const _).const_mul γ
    have hz_sq_tendsto : Filter.Tendsto (fun k ↦ ‖z k - zStar‖ ^ 2) Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
        (fun _ ↦ sq_nonneg _) hz_sq_le
    have hnorm_tendsto : Filter.Tendsto (fun k ↦ ‖z k - zStar‖) Filter.atTop (nhds 0) := by
      have hsqrt : Filter.Tendsto (fun k ↦ Real.sqrt (‖z k - zStar‖ ^ 2)) Filter.atTop
          (nhds (Real.sqrt 0)) :=
        (Real.continuous_sqrt.continuousAt.tendsto).comp hz_sq_tendsto
      simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
    have hsub : Filter.Tendsto (fun k ↦ z k - zStar) Filter.atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tendsto
    simpa only [sub_add_cancel, zero_add] using hsub.add_const zStar
  exact ⟨hx_tendsto, hz_tendsto, hdecay⟩

/-- Specialization of `openAlg_nominal_existsUnique_stationaryPoint` when `sys.D₁₁ = 0`
(explicit oracle output `y_k = C₁ x_k`), where nominal feedback well-posedness is automatic and
`y k → yStar` also holds. -/
theorem openAlg_nominal_existsUnique_stationaryPoint_of_D11_eq_zero
    {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    {P : Matrix (Fin n) (Fin n) ℝ}
    {S_φ : Matrix (Fin p_y ⊕ Fin m_u) (Fin p_y ⊕ Fin m_u) ℝ}
    {γ lam μ : ℝ} {φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u)}
    (hP : P.PosDef) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hlam : 0 ≤ lam)
    (hφ : ∀ y₁ y₂, quadSupply S_φ (y₁ - y₂) (φ y₁ - φ y₂) ≤ 0)
    (hLMI : (bigRobustnessLMI sys P S_φ γ lam μ).PosSemidef)
    (hD11 : sys.D₁₁ = 0) :
    (∃! p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m_u) ×
        EuclideanSpace ℝ (Fin p_y) × EuclideanSpace ℝ (Fin p_z),
      sys.IsNominalStationaryPoint φ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
    ∀ x u y z xStar uStar yStar zStar,
      sys.IsOpenAlgTrajectory φ x u y 0 z →
      sys.IsNominalStationaryPoint φ xStar uStar yStar zStar →
      Filter.Tendsto x Filter.atTop (nhds xStar) ∧
      Filter.Tendsto y Filter.atTop (nhds yStar) ∧
      Filter.Tendsto z Filter.atTop (nhds zStar) ∧
      ∀ k : ℕ, quadStorage P (x k - xStar) ≤ γ ^ k * quadStorage P (x 0 - xStar) := by
  have hwp : ∀ x : EuclideanSpace ℝ (Fin n),
      ∃! y : EuclideanSpace ℝ (Fin p_y),
        y.ofLp = sys.C₁ *ᵥ x.ofLp + sys.D₁₁ *ᵥ (φ y).ofLp := by
    intro x
    refine ⟨WithLp.toLp 2 (sys.C₁ *ᵥ x.ofLp), ?_, fun y hy ↦ ?_⟩
    · simp only [hD11, Matrix.zero_mulVec, add_zero]
    · apply WithLp.ofLp_injective 2
      simpa only [hD11, Matrix.zero_mulVec, add_zero] using hy
  obtain ⟨hex, hconv⟩ :=
    openAlg_nominal_existsUnique_stationaryPoint sys hP hγ₀ hγ₁ hlam hφ hLMI hwp
  refine ⟨hex, fun x u y z xStar uStar yStar zStar htraj hstat ↦ ?_⟩
  obtain ⟨hx_tendsto, hz_tendsto, hdecay⟩ := hconv x u y z xStar uStar yStar zStar htraj hstat
  have hy_tendsto : Filter.Tendsto y Filter.atTop (nhds yStar) := by
    let C₁_lin : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin p_y) :=
      { toFun := fun v ↦ WithLp.toLp 2 (sys.C₁ *ᵥ v.ofLp)
        map_add' := fun v w ↦ by
          apply WithLp.ofLp_injective 2
          simp [Matrix.mulVec_add]
        map_smul' := fun r v ↦ by
          apply WithLp.ofLp_injective 2
          simp [Matrix.mulVec_smul] }
    rw [OpenLinearSystem.isOpenAlgTrajectory_iff] at htraj
    rw [OpenLinearSystem.isNominalStationaryPoint_iff] at hstat
    have hy_eq : y = fun k ↦ C₁_lin (x k) := by
      funext k
      apply WithLp.ofLp_injective 2
      have hyk := ((sys.isTrajectory_iff x u y 0 z).mp htraj.1 k).2.1
      simp only [Pi.zero_apply, WithLp.ofLp_zero, hD11, Matrix.zero_mulVec,
        Matrix.mulVec_zero, add_zero] at hyk
      exact hyk
    have hyStar_eq : yStar = C₁_lin xStar := by
      apply WithLp.ofLp_injective 2
      have hyS := hstat.2.1
      simp only [hD11, Matrix.zero_mulVec, add_zero] at hyS
      exact hyS
    rw [hy_eq, hyStar_eq]
    exact (C₁_lin.continuous_of_finiteDimensional.continuousAt.tendsto).comp hx_tendsto
  exact ⟨hx_tendsto, hy_tendsto, hz_tendsto, hdecay⟩

/-- Theorem `cor:ell2` (Bullet 3, `ℓ²`-summable disturbance): for any nominal stationary point
`(xStar, uStar, yStar, zStar)` and any disturbed trajectory `(x, u, y, d, z)` with
`Summable (fun k ↦ ‖d k‖ ^ 2)`, `‖zStar - z k‖ ^ 2` is summable and
`∑' k, ‖zStar - z k‖² ≤ quadStorage P (xStar - x 0) + μ² ∑' k, ‖d k‖²`. -/
theorem openAlg_disturbed_output_l2_bound {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    {P : Matrix (Fin n) (Fin n) ℝ}
    {S_φ : Matrix (Fin p_y ⊕ Fin m_u) (Fin p_y ⊕ Fin m_u) ℝ}
    {γ lam μ : ℝ} {φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u)}
    (hP : P.PosSemidef) (hγ₁ : γ ≤ 1) (hlam : 0 ≤ lam)
    (hφ : ∀ y₁ y₂, quadSupply S_φ (y₁ - y₂) (φ y₁ - φ y₂) ≤ 0)
    (hLMI : (bigRobustnessLMI sys P S_φ γ lam μ).PosSemidef)
    {xStar : EuclideanSpace ℝ (Fin n)} {uStar : EuclideanSpace ℝ (Fin m_u)}
    {yStar : EuclideanSpace ℝ (Fin p_y)} {zStar : EuclideanSpace ℝ (Fin p_z)}
    (hstat : sys.IsNominalStationaryPoint φ xStar uStar yStar zStar)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {u : ℕ → EuclideanSpace ℝ (Fin m_u)}
    {y : ℕ → EuclideanSpace ℝ (Fin p_y)} {d : ℕ → EuclideanSpace ℝ (Fin m_d)}
    {z : ℕ → EuclideanSpace ℝ (Fin p_z)}
    (htraj : sys.IsOpenAlgTrajectory φ x u y d z)
    (hd : Summable (fun k ↦ ‖d k‖ ^ 2)) :
    Summable (fun k ↦ ‖zStar - z k‖ ^ 2) ∧
      ∑' k : ℕ, ‖zStar - z k‖ ^ 2 ≤
        quadStorage P (xStar - x 0) + μ ^ 2 * ∑' k : ℕ, ‖d k‖ ^ 2 := by
  have hdiss := openAlg_isIncrementallyDissipative_l2Gain sys hP hγ₁ hlam hφ hLMI
  have hext₁ : sys.IsExtAlgTrajectory φ (fun _ ↦ xStar) 0 (fun _ ↦ zStar) := by
    rw [OpenLinearSystem.isExtAlgTrajectory_def]
    exact ⟨fun _ ↦ uStar, fun _ ↦ yStar, hstat.isOpenAlgTrajectory_const⟩
  have hext₂ : sys.IsExtAlgTrajectory φ x d z := by
    rw [OpenLinearSystem.isExtAlgTrajectory_def]
    exact ⟨u, y, htraj⟩
  have hd_sub : (fun k ↦ ‖(0 : ℕ → EuclideanSpace ℝ (Fin m_d)) k - d k‖ ^ 2) =
      fun k ↦ ‖d k‖ ^ 2 := by
    ext k
    simp only [Pi.zero_apply, zero_sub, norm_neg]
  have hd' : Summable (fun k ↦ ‖(0 : ℕ → EuclideanSpace ℝ (Fin m_d)) k - d k‖ ^ 2) := by
    rwa [hd_sub]
  have hres := tsum_norm_output_sq_le_of_l2Gain hdiss hext₁ hext₂ hd'
  rwa [hd_sub] at hres

/-- Theorem `cor:ell2` (Bullet 3, `ℓ¹`-summable disturbance as stated in `onlineopt.tex`):
when `∑' k, ‖d k‖ < ∞`, `‖zStar - z k‖ ^ 2` is summable and
`∑' k, ‖zStar - z k‖² ≤ quadStorage P (xStar - x 0) + μ² ∑' k, ‖d k‖²`. -/
theorem openAlg_disturbed_output_l2_bound_of_summable_norm {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    {P : Matrix (Fin n) (Fin n) ℝ}
    {S_φ : Matrix (Fin p_y ⊕ Fin m_u) (Fin p_y ⊕ Fin m_u) ℝ}
    {γ lam μ : ℝ} {φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u)}
    (hP : P.PosSemidef) (hγ₁ : γ ≤ 1) (hlam : 0 ≤ lam)
    (hφ : ∀ y₁ y₂, quadSupply S_φ (y₁ - y₂) (φ y₁ - φ y₂) ≤ 0)
    (hLMI : (bigRobustnessLMI sys P S_φ γ lam μ).PosSemidef)
    {xStar : EuclideanSpace ℝ (Fin n)} {uStar : EuclideanSpace ℝ (Fin m_u)}
    {yStar : EuclideanSpace ℝ (Fin p_y)} {zStar : EuclideanSpace ℝ (Fin p_z)}
    (hstat : sys.IsNominalStationaryPoint φ xStar uStar yStar zStar)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {u : ℕ → EuclideanSpace ℝ (Fin m_u)}
    {y : ℕ → EuclideanSpace ℝ (Fin p_y)} {d : ℕ → EuclideanSpace ℝ (Fin m_d)}
    {z : ℕ → EuclideanSpace ℝ (Fin p_z)}
    (htraj : sys.IsOpenAlgTrajectory φ x u y d z)
    (hd : Summable (fun k ↦ ‖d k‖)) :
    Summable (fun k ↦ ‖zStar - z k‖ ^ 2) ∧
      ∑' k : ℕ, ‖zStar - z k‖ ^ 2 ≤
        quadStorage P (xStar - x 0) + μ ^ 2 * ∑' k : ℕ, ‖d k‖ ^ 2 :=
  openAlg_disturbed_output_l2_bound sys hP hγ₁ hlam hφ hLMI hstat htraj
    (summable_norm_sq_of_summable_norm hd)

/-- Theorem `cor:ell2`: bundled statement combining all three conclusions from feasibility of
`\eqref{eq:big LMI}` (`bigRobustnessLMI sys P S_φ γ lam μ ⪰ 0` with `P ≻ 0`, `0 < γ < 1`,
`0 ≤ λ`) and the oracle quadratic inequality `\eqref{eq:Sphi}`:
1. `(sys, φ)` is `γ`-exponentially and incrementally dissipative with respect to the
   incremental `ℓ²`-gain supply `quadSupply (l2GainSupplyMatrix p_z m_d μ)` and `quadStorage P`;
2. for `d_k = 0`, `(sys, φ)` is exponentially contractive with rate `γ` toward its unique
   nominal stationary point `(xStar, uStar, yStar, zStar)`;
3. for any `ℓ¹`-summable disturbance `d`,
   `∑' k, ‖zStar - z k‖² ≤ quadStorage P (xStar - x 0) + μ² ∑' k, ‖d k‖²`. -/
theorem theorem_cor_ell2 {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    {P : Matrix (Fin n) (Fin n) ℝ}
    {S_φ : Matrix (Fin p_y ⊕ Fin m_u) (Fin p_y ⊕ Fin m_u) ℝ}
    {γ lam μ : ℝ} {φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u)}
    (hP : P.PosDef) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hlam : 0 ≤ lam)
    (hφ : ∀ y₁ y₂, quadSupply S_φ (y₁ - y₂) (φ y₁ - φ y₂) ≤ 0)
    (hLMI : (bigRobustnessLMI sys P S_φ γ lam μ).PosSemidef)
    (hwp : ∀ x : EuclideanSpace ℝ (Fin n),
      ∃! y : EuclideanSpace ℝ (Fin p_y),
        y.ofLp = sys.C₁ *ᵥ x.ofLp + sys.D₁₁ *ᵥ (φ y).ofLp) :
    IsExpIncrementallyDissipative (fun x d z ↦ sys.IsExtAlgTrajectory φ x d z)
      (quadSupply (l2GainSupplyMatrix p_z m_d μ)) (quadStorage P) γ ∧
    IsIncrementallyDissipative (fun x d z ↦ sys.IsExtAlgTrajectory φ x d z)
      (quadSupply (l2GainSupplyMatrix p_z m_d μ)) (quadStorage P) ∧
    IsExpContracting (sys.IsNominalStateTraj φ) (quadStorage P) γ ∧
    (∃! p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m_u) ×
        EuclideanSpace ℝ (Fin p_y) × EuclideanSpace ℝ (Fin p_z),
      sys.IsNominalStationaryPoint φ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
    (∀ x u y z xStar uStar yStar zStar,
      sys.IsOpenAlgTrajectory φ x u y 0 z →
      sys.IsNominalStationaryPoint φ xStar uStar yStar zStar →
      Filter.Tendsto x Filter.atTop (nhds xStar) ∧
      Filter.Tendsto z Filter.atTop (nhds zStar) ∧
      ∀ k : ℕ, quadStorage P (x k - xStar) ≤ γ ^ k * quadStorage P (x 0 - xStar)) ∧
    (∀ x u y d z xStar uStar yStar zStar,
      sys.IsOpenAlgTrajectory φ x u y d z →
      sys.IsNominalStationaryPoint φ xStar uStar yStar zStar →
      Summable (fun k ↦ ‖d k‖) →
      Summable (fun k ↦ ‖zStar - z k‖ ^ 2) ∧
      ∑' k : ℕ, ‖zStar - z k‖ ^ 2 ≤
        quadStorage P (xStar - x 0) + μ ^ 2 * ∑' k : ℕ, ‖d k‖ ^ 2) :=
  ⟨openAlg_isExpIncrementallyDissipative_l2Gain sys hP.posSemidef hlam hφ hLMI,
   openAlg_isIncrementallyDissipative_l2Gain sys hP.posSemidef hγ₁.le hlam hφ hLMI,
   openAlg_nominal_isExpContracting sys hP hγ₀ hγ₁ hlam hφ hLMI,
   (openAlg_nominal_existsUnique_stationaryPoint sys hP hγ₀ hγ₁ hlam hφ hLMI hwp).1,
   (openAlg_nominal_existsUnique_stationaryPoint sys hP hγ₀ hγ₁ hlam hφ hLMI hwp).2,
   fun _ _ _ _ _ _ _ _ _ htraj hstat hd ↦
     openAlg_disturbed_output_l2_bound_of_summable_norm sys
       hP.posSemidef hγ₁.le hlam hφ hLMI hstat htraj hd⟩

end NoiseRobustness

end Papers.arxiv_2411_18219
