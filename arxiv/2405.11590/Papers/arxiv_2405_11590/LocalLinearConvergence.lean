module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youbang Sun, Shixiang Chen, Alfredo Garcia,
   Shahin Shahrampour, "Retraction-Free Decentralized Non-convex Optimization with Orthogonal
   Constraints", arXiv:2405.11590 (v1), https://arxiv.org/abs/2405.11590. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11590.MeritPL
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Local Linear Convergence of DRFGT under Local Riemannian PL (`arXiv:2405.11590v1`)

This module establishes the local linear convergence theory for DRFGT under the local Riemannian
Polyak-Łojasiewicz condition (`root.tex`, Section 4.3; `appendix.tex`, Section A.4), proved
entirely under standard Lean axioms:

1. **Step-size and coupling bounds**: `plCouplingConst_pos`, `localLinearStepBound_pos`, and
   branch upper bounds.
2. **Merit descent and tracking consensus**: `meritFunc_sub_fStar_step_le` (`lem:dist_V`) and
   `consensus_y_sq_step_pl_le` (`lem:bound_y_PL`).
3. **3D LTI matrix and Perron-Frobenius bound**: `localLinearState_nonneg`,
   `localLinearState_step_le`, `localLinearMatrix_isEntrywiseNonneg`,
   `localLinearMatrix_isIrreducible`, `exists_perronEigenvector_localLinearMatrix`,
   `eq_of_perronEigenvector_localLinearMatrix`, and `perronRoot_localLinearMatrix_le`.
4. **Theorem 4.11 (`thm:distributed_convergence`)**: `drfgtIter_localLinear_convergence`,
   `drfgtIter_localLinear_convergence_of_init`, and `drfgtWarmIter_localLinear_convergence`.

## Source correspondence

* `root.tex:626-639` (`lem:dist_V`), `appendix.tex:857-893`: `meritFunc_sub_fStar_step_le`.
* `root.tex:646-662` (`lem:bound_y_PL`), `appendix.tex:934-956`: `consensus_y_sq_step_pl_le`.
* `root.tex:664-690` (`thm:distributed_convergence`), `appendix.tex:961-1084`:
  `localLinearMatrix_isIrreducible`, `exists_perronEigenvector_localLinearMatrix`,
  `perronRoot_localLinearMatrix_le`, `drfgtIter_localLinear_convergence`,
  `drfgtIter_localLinear_convergence_of_init`, `drfgtWarmIter_localLinear_convergence`.

## Formalization notes

See `Papers/arxiv_2405_11590/README.md#formalization-notes` for `HasLocalBasinMinOn`
(`lem:KL-QG`, `lem:descent_lemma`, `lem:bound_y_PL`) and Algorithm 1's `k + 1` warm-start index
shift.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_11590

open Matrix Metric Set
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Coupling Constants and Step-Size Threshold Bounds -/

/-- Positivity of `plCouplingConst Lp ρ μ' C` whenever `0 < Lp`, `0 < ρ`, and `0 < μ'`. -/
theorem plCouplingConst_pos {Lp ρ μ' : ℝ} (hLp : 0 < Lp) (hρ : 0 < ρ) (hμ' : 0 < μ')
    (C : ℝ) : 0 < plCouplingConst Lp ρ μ' C := by
  rw [plCouplingConst_def]; exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

/-- Positivity of `localLinearStepBound σW Lp ρ μ' C` for `0 ≤ σW < 1` and `Lp, ρ, μ' > 0`. -/
theorem localLinearStepBound_pos {σW Lp ρ μ' : ℝ} (hσ0 : 0 ≤ σW) (hσ1 : σW < 1)
    (hLp : 0 < Lp) (hρ : 0 < ρ) (hμ' : 0 < μ') (C : ℝ) :
    0 < localLinearStepBound σW Lp ρ μ' C := by
  have h1σ : 0 < 1 - σW ^ 2 := by nlinarith
  have hΘ := mixingRatio_pos hσ0 hσ1
  have hΦ := plCouplingConst_pos hLp hρ hμ' C
  have h4th := Real.rpow_pos_of_pos (show 0 < 1 + 12 * plCouplingConst Lp ρ μ' C / ρ ^ 2 by
    positivity) (1 / 4 : ℝ)
  have hsq1 : 0 < Real.sqrt (1 - σW ^ 2) := Real.sqrt_pos.mpr h1σ
  have hsq2 : 0 < Real.sqrt (mixingRatio σW) := Real.sqrt_pos.mpr hΘ
  rw [localLinearStepBound_def]
  exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))

/-- First branch upper bound `localLinearStepBound σW Lp ρ μ' C ≤ ρ / (2 * Lp)`. -/
theorem localLinearStepBound_le_rho_div (σW Lp ρ μ' C : ℝ) :
    localLinearStepBound σW Lp ρ μ' C ≤ ρ / (2 * Lp) := by
  rw [localLinearStepBound_def]; exact (min_le_left _ _).trans (min_le_left _ _)

/-- Second branch upper bound `localLinearStepBound σW Lp ρ μ' C ≤ (1 - σW ^ 2) / (ρ * μ')`. -/
theorem localLinearStepBound_le_gap_div (σW Lp ρ μ' C : ℝ) :
    localLinearStepBound σW Lp ρ μ' C ≤ (1 - σW ^ 2) / (ρ * μ') := by
  rw [localLinearStepBound_def]; exact (min_le_left _ _).trans (min_le_right _ _)

/-- Third branch upper bound on `localLinearStepBound σW Lp ρ μ' C`. -/
theorem localLinearStepBound_le_fourth_root (σW Lp ρ μ' C : ℝ) :
    localLinearStepBound σW Lp ρ μ' C ≤ Real.sqrt (1 - σW ^ 2) /
      (4 * Lp * Real.sqrt (mixingRatio σW) *
        (1 + 12 * plCouplingConst Lp ρ μ' C / ρ ^ 2) ^ (1 / 4 : ℝ)) := by
  rw [localLinearStepBound_def]; exact (min_le_right _ _).trans (min_le_left _ _)

/-- Fourth branch upper bound `localLinearStepBound σW Lp ρ μ' C ≤ (1 - σW ^ 2) / (16 * Lp * Θ)`. -/
theorem localLinearStepBound_le_mixing (σW Lp ρ μ' C : ℝ) :
    localLinearStepBound σW Lp ρ μ' C ≤ (1 - σW ^ 2) / (16 * Lp * mixingRatio σW) := by
  rw [localLinearStepBound_def]; exact (min_le_right _ _).trans (min_le_right _ _)

private lemma one_sub_mul_div_four_pos {σW α ρ μ' : ℝ}
    (hρ : 0 < ρ) (hμ' : 0 < μ') (hα_gap : α ≤ (1 - σW ^ 2) / (ρ * μ')) :
    0 < 1 - α * ρ * μ' / 4 := by
  have hmul : α * (ρ * μ') ≤ 1 - σW ^ 2 := (le_div_iff₀ (mul_pos hρ hμ')).mp hα_gap
  nlinarith [sq_nonneg σW]

private lemma one_sub_mul_div_eight_pos {σW α ρ μ' : ℝ}
    (hρ : 0 < ρ) (hμ' : 0 < μ') (hα_gap : α ≤ (1 - σW ^ 2) / (ρ * μ')) :
    0 < 1 - α * ρ * μ' / 8 := by
  have hmul : α * (ρ * μ') ≤ 1 - σW ^ 2 := (le_div_iff₀ (mul_pos hρ hμ')).mp hα_gap
  nlinarith [sq_nonneg σW]

/-! ### 2. Merit Descent and Tracking Consensus under Local PL (`lem:dist_V`, `lem:bound_y_PL`) -/

private lemma norm_add_sq_le_two_mul_sq_add {E : Type*} [SeminormedAddCommGroup E]
    (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma frob_inner_smul_right {m p : Type*} [Fintype m] [Fintype p]
    (c : ℝ) (A B : Matrix m p ℝ) : ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, show ⟪c • B, A⟫_ℝ = c * ⟪B, A⟫_ℝ by
    simpa using Matrix.frobenius_inner_smul_left c B A, real_inner_comm]

/-- Single-step merit gap decay under the local Riemannian PL condition (`lem:dist_V`,
`root.tex:626-639`, `appendix.tex:857-893`). -/
theorem meritFunc_sub_fStar_step_le {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hnet : IsConnectedMixingNetwork G_net W)
    {L G ε lam γ μ δ fStar α : ℝ} {S : Set (Matrix (Fin d) (Fin r) ℝ)}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hsm : HasSmoothLocalObjectives L G ε f) (hhess : HasLocallyLipschitzHessian (globalObj f))
    (hpl : HasLocalRiemannianPL μ δ fStar S (globalObj f))
    (hε : ε < 3 / 4) (hlam : 0 < lam) (hγ : gammaLowerBound L lam ε (globalObj f) ≤ γ)
    (hα0 : 0 ≤ α) (hα_rho : α ≤ meritRho γ lam ε / (2 * combinedLip L γ lam ε f))
    {st : DRFGTState n d r} (hx_all : ∀ i : Fin n, st.x i ∈ safetyRegion d r ε)
    (hx_avg : netAvg st.x ∈ safetyRegion d r ε ∩ Metric.cthickening δ S)
    (hx'_avg : netAvg (drfgtStep W α lam f st).x ∈ safetyRegion d r ε)
    (hy_avg : netAvg st.y = netAvg (fun i ↦ landingField lam (f i) (st.x i))) :
    meritFunc γ (globalObj f) (netAvg (drfgtStep W α lam f st).x) - fStar ≤
      (1 - α * meritRho γ lam ε *
          plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε / 4) *
        (meritFunc γ (globalObj f) (netAvg st.x) - fStar) +
      (α ^ 2 * combinedLip L γ lam ε f ^ 2 +
          α * combinedLip L γ lam ε f *
            meritGradRatio (combinedLip L γ lam ε f) lam ε ^ 2 / meritRho γ lam ε) *
        (combinedLip L γ lam ε f / (n : ℝ) * ‖stackMat st.x - stackAvg st.x‖ ^ 2) := by
  have hn := hn_pos_of_isConnectedMixingNetwork hnet
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hW := ((isConnectedMixingNetwork_def G_net W).mp hnet).2.2.1
  have hε0 := nonneg_of_mem_safetyRegion hx_avg.1; have hε1 : ε < 1 := by linarith
  have hγ_pos := gamma_pos hsm hε hlam hγ
  have hμ := ((hasLocalRiemannianPL_def μ δ fStar S (globalObj f)).mp hpl).1
  set g := globalObj f; set Lp := combinedLip L γ lam ε f
  set hatL := gradLipBound L ε g; set ρ := meritRho γ lam ε
  set C := meritGradRatio Lp lam ε; set μ' := plMeritFactor μ Lp hatL lam ε
  set xbar := netAvg st.x; set xbar' := netAvg (drfgtStep W α lam f st).x
  set ybar := netAvg st.y; set Lam := landingField lam g xbar
  have hLp_pos : 0 < Lp := combinedLip_pos γ lam hsm
  have hρ_pos : 0 < ρ := meritRho_pos hγ_pos hlam hε0
  have hC_pos : 0 < C := by linarith [two_lt_meritGradRatio hLp_pos hlam hε1]
  have hμ'_pos : 0 < μ' := plMeritFactor_pos hμ hLp_pos hlam hε1
  have htaylor : meritFunc γ g xbar' - meritFunc γ g xbar ≤
      ⟪gradient (meritFunc γ g) xbar, xbar' - xbar⟫_ℝ + Lp / 2 * ‖xbar' - xbar‖ ^ 2 := by
    linarith [(abs_le.mp (((isSmoothOnWith_def _ _ _).mp
      (meritFunc_isSmoothOnWith_combinedLip lam hsm hhess hε0 hε1 hγ_pos.le)).2.2.2
      xbar hx_avg.1 xbar' hx'_avg)).2]
  have hstep_x : xbar' - xbar = -(α • ybar) := by
    dsimp only [xbar', xbar, ybar]; rw [netAvg_drfgtStep_x hW α lam f st]; abel
  have hybar_sq : ‖ybar‖ ^ 2 ≤ 2 * ‖ybar - Lam‖ ^ 2 + 2 * ‖Lam‖ ^ 2 := by
    conv_lhs => rw [show ybar = (ybar - Lam) + Lam by abel]
    exact norm_add_sq_le_two_mul_sq_add (ybar - Lam) Lam
  have hquad_x : Lp / 2 * ‖xbar' - xbar‖ ^ 2 ≤
      α ^ 2 * Lp * ‖ybar - Lam‖ ^ 2 + α ^ 2 * Lp * ‖Lam‖ ^ 2 := by
    rw [hstep_x, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    linarith [mul_le_mul_of_nonneg_left hybar_sq (show 0 ≤ Lp / 2 * α ^ 2 by positivity)]
  have hinner_x : ⟪gradient (meritFunc γ g) xbar, xbar' - xbar⟫_ℝ =
      -α * ⟪gradient (meritFunc γ g) xbar, Lam⟫_ℝ -
        α * ⟪gradient (meritFunc γ g) xbar, ybar - Lam⟫_ℝ := by
    rw [hstep_x, inner_neg_right, frob_inner_smul_right]
    conv_lhs => rw [show ybar = Lam + (ybar - Lam) by abel, inner_add_right]
    ring
  have halign_mul : -α * ⟪gradient (meritFunc γ g) xbar, Lam⟫_ℝ ≤ -(α * ρ) * ‖Lam‖ ^ 2 := by
    have halign : ρ * ‖Lam‖ ^ 2 ≤ ⟪gradient (meritFunc γ g) xbar, Lam⟫_ℝ := by
      rw [real_inner_comm]; exact meritRho_mul_norm_landingField_sq_le_inner hsm hε hlam hγ hx_avg.1
    nlinarith [mul_le_mul_of_nonneg_left halign hα0]
  have hyoung : -⟪gradient (meritFunc γ g) xbar, ybar - Lam⟫_ℝ ≤
      ρ / (4 * C ^ 2) * ‖gradient (meritFunc γ g) xbar‖ ^ 2 + C ^ 2 / ρ * ‖ybar - Lam‖ ^ 2 := by
    have hcs := (abs_le.mp (abs_real_inner_le_norm (gradient (meritFunc γ g) xbar)
      (ybar - Lam))).1
    have hid : ρ / (4 * C ^ 2) * ‖gradient (meritFunc γ g) xbar‖ ^ 2 +
        C ^ 2 / ρ * ‖ybar - Lam‖ ^ 2 - ‖gradient (meritFunc γ g) xbar‖ * ‖ybar - Lam‖ =
        (ρ * ‖gradient (meritFunc γ g) xbar‖ - 2 * C ^ 2 * ‖ybar - Lam‖) ^ 2 /
          (4 * ρ * C ^ 2) := by field_simp [hρ_pos.ne', hC_pos.ne']; ring
    linarith [div_nonneg (sq_nonneg
      (ρ * ‖gradient (meritFunc γ g) xbar‖ - 2 * C ^ 2 * ‖ybar - Lam‖))
      (show 0 ≤ 4 * ρ * C ^ 2 by positivity)]
  have hgrad_ratio : ‖gradient (meritFunc γ g) xbar‖ ^ 2 ≤ C ^ 2 * ‖Lam‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
      (norm_gradient_meritFunc_le_meritGradRatio hsm hhess hε1 hlam hγ_pos.le hx_avg.1) 2
  have hcross_mul : -α * ⟪gradient (meritFunc γ g) xbar, ybar - Lam⟫_ℝ ≤
      (α * ρ / 4) * ‖Lam‖ ^ 2 + (α * C ^ 2 / ρ) * ‖ybar - Lam‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hyoung hα0
    have h2 : α * (ρ / (4 * C ^ 2) * ‖gradient (meritFunc γ g) xbar‖ ^ 2) ≤
        (α * ρ / 4) * ‖Lam‖ ^ 2 :=
      ((by ring : _ = (α * ρ / (4 * C ^ 2)) * ‖gradient (meritFunc γ g) xbar‖ ^ 2).trans_le
        (mul_le_mul_of_nonneg_left hgrad_ratio (by positivity))).trans_eq
        (by field_simp [hC_pos.ne'])
    have h3 : α * (ρ / (4 * C ^ 2) * ‖gradient (meritFunc γ g) xbar‖ ^ 2 +
        C ^ 2 / ρ * ‖ybar - Lam‖ ^ 2) =
        α * (ρ / (4 * C ^ 2) * ‖gradient (meritFunc γ g) xbar‖ ^ 2) +
        (α * C ^ 2 / ρ) * ‖ybar - Lam‖ ^ 2 := by ring
    linarith
  have hαLp : α * Lp ≤ ρ / 2 := by
    linarith [(le_div_iff₀ (show 0 < 2 * Lp by positivity)).mp hα_rho]
  have hα_sq_Lp : α ^ 2 * Lp ≤ α * ρ / 2 := by linarith [mul_le_mul_of_nonneg_left hαLp hα0]
  have hlam_coeff : -(α * ρ - α ^ 2 * Lp - α * ρ / 4) * ‖Lam‖ ^ 2 ≤ -(α * ρ / 4) * ‖Lam‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hpl_dom : -(α * ρ / 4) * ‖Lam‖ ^ 2 ≤ -(α * ρ * μ' / 4) * (meritFunc γ g xbar - fStar) := by
    have hmul := mul_le_mul_of_nonneg_left
      (meritFunc_sub_le_plMeritFactor_inv_mul_landingField_sq hsm hhess hpl hε0 hε1 hlam
        hγ_pos.le hx_avg) hμ'_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hμ'_pos.ne', one_mul] at hmul
    linarith [mul_le_mul_of_nonneg_left hmul (show 0 ≤ α * ρ / 4 by positivity)]
  have herr_term : (α ^ 2 * Lp + α * C ^ 2 / ρ) * ‖ybar - Lam‖ ^ 2 ≤
      (α ^ 2 * Lp ^ 2 + α * Lp * C ^ 2 / ρ) *
        (Lp / (n : ℝ) * ‖stackMat st.x - stackAvg st.x‖ ^ 2) := by
    have hlip_y : ‖ybar - Lam‖ ^ 2 ≤ Lp ^ 2 / (n : ℝ) * ‖stackMat st.x - stackAvg st.x‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _)
        (norm_netAvg_sub_landingField_netAvg_le γ hsm hε0 hε1 hn hx_all hx_avg.1 hy_avg) 2
      rwa [mul_pow, div_pow, Real.sq_sqrt hn_pos.le] at hsq
    refine (mul_le_mul_of_nonneg_left hlip_y (by positivity)).trans_eq ?_
    field_simp [hρ_pos.ne', hn_pos.ne']
  have hlam_id : -(α * ρ) * ‖Lam‖ ^ 2 + (α * ρ / 4) * ‖Lam‖ ^ 2 + α ^ 2 * Lp * ‖Lam‖ ^ 2 =
      -(α * ρ - α ^ 2 * Lp - α * ρ / 4) * ‖Lam‖ ^ 2 := by ring
  have herr_id : α ^ 2 * Lp * ‖ybar - Lam‖ ^ 2 + (α * C ^ 2 / ρ) * ‖ybar - Lam‖ ^ 2 =
      (α ^ 2 * Lp + α * C ^ 2 / ρ) * ‖ybar - Lam‖ ^ 2 := by ring
  linarith

/-- Single-step tracking consensus bound under the local Riemannian PL condition
(`lem:bound_y_PL`, `root.tex:646-662`, `appendix.tex:934-956`). -/
theorem consensus_y_sq_step_pl_le {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hnet : IsConnectedMixingNetwork G_net W)
    {L G ε lam γ μ δ fStar : ℝ} {S : Set (Matrix (Fin d) (Fin r) ℝ)}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hsm : HasSmoothLocalObjectives L G ε f)
    (hpl : HasLocalRiemannianPL μ δ fStar S (globalObj f))
    (hbasin : HasLocalBasinMinOn δ fStar S (globalObj f)) (hε : ε < 3 / 4) (hlam : 0 < lam)
    (hγ : gammaLowerBound L lam ε (globalObj f) ≤ γ) (hδ : δ ≤ 1) (α : ℝ)
    {st : DRFGTState n d r} (hx_all : ∀ i : Fin n, st.x i ∈ safetyRegion d r ε)
    (hx'_all : ∀ i : Fin n, (drfgtStep W α lam f st).x i ∈ safetyRegion d r ε)
    (hx_avg : netAvg st.x ∈ safetyRegion d r ε ∩ Metric.cthickening δ S)
    (hy_avg : netAvg st.y = netAvg (fun i ↦ landingField lam (f i) (st.x i))) :
    ‖stackMat (drfgtStep W α lam f st).y - stackAvg (drfgtStep W α lam f st).y‖ ^ 2 ≤
      ((1 + mixingSecondSingularValue W ^ 2) / 2 +
          4 * combinedLip L γ lam ε f ^ 2 * α ^ 2 * mixingRatio (mixingSecondSingularValue W)) *
        ‖stackMat st.y - stackAvg st.y‖ ^ 2 +
      8 * combinedLip L γ lam ε f ^ 2 * mixingRatio (mixingSecondSingularValue W) *
        (1 + α ^ 2 * combinedLip L γ lam ε f ^ 2) * ‖stackMat st.x - stackAvg st.x‖ ^ 2 +
      96 * (n : ℝ) * α ^ 2 * combinedLip L γ lam ε f ^ 3 *
        mixingRatio (mixingSecondSingularValue W) / meritRho γ lam ε ^ 2 *
        (meritFunc γ (globalObj f) (netAvg st.x) - fStar) := by
  have hn := hn_pos_of_isConnectedMixingNetwork hnet
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hε0 := nonneg_of_mem_safetyRegion hx_avg.1; have hε1 : ε < 1 := by linarith
  have hσ0 := mixingSecondSingularValue_nonneg W
  have hσ1 := ((isConnectedMixingNetwork_def G_net W).mp hnet).2.2.2.2
  have hΘ0 := (mixingRatio_pos hσ0 hσ1).le
  set Lp := combinedLip L γ lam ε f; set ρ := meritRho γ lam ε
  set σW := mixingSecondSingularValue W; set Lam := landingField lam (globalObj f) (netAvg st.x)
  have hraw := consensus_y_sq_step_raw_le hnet γ hsm hε1 hx_all hx'_all
  change ‖stackMat (drfgtStep W α lam f st).y - stackAvg (drfgtStep W α lam f st).y‖ ^ 2 ≤
    (1 + σW ^ 2) / 2 * ‖stackMat st.y - stackAvg st.y‖ ^ 2 +
      8 * Lp ^ 2 * mixingRatio σW * ‖stackMat st.x - stackAvg st.x‖ ^ 2 +
      2 * Lp ^ 2 * α ^ 2 * mixingRatio σW * ‖stackMat st.y‖ ^ 2 at hraw
  have hy_split : ‖stackMat st.y‖ ^ 2 ≤
      2 * ‖stackMat st.y - stackAvg st.y‖ ^ 2 + 2 * (n : ℝ) * ‖netAvg st.y‖ ^ 2 := by
    have h1 : ‖stackMat st.y‖ ^ 2 ≤
        2 * ‖stackMat st.y - stackAvg st.y‖ ^ 2 + 2 * ‖stackAvg st.y‖ ^ 2 := by
      conv_lhs => rw [show stackMat st.y = (stackMat st.y - stackAvg st.y) + stackAvg st.y by abel]
      exact norm_add_sq_le_two_mul_sq_add (stackMat st.y - stackAvg st.y) (stackAvg st.y)
    rw [frobenius_norm_sq_stackAvg] at h1; linarith
  have hybar_split : 2 * (n : ℝ) * ‖netAvg st.y‖ ^ 2 ≤
      4 * (n : ℝ) * ‖netAvg st.y - Lam‖ ^ 2 + 4 * (n : ℝ) * ‖Lam‖ ^ 2 := by
    have h1 : ‖netAvg st.y‖ ^ 2 ≤ 2 * ‖netAvg st.y - Lam‖ ^ 2 + 2 * ‖Lam‖ ^ 2 := by
      conv_lhs => rw [show netAvg st.y = (netAvg st.y - Lam) + Lam by abel]
      exact norm_add_sq_le_two_mul_sq_add (netAvg st.y - Lam) Lam
    linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (n : ℝ) by positivity)]
  have hlip_y : 4 * (n : ℝ) * ‖netAvg st.y - Lam‖ ^ 2 ≤
      4 * Lp ^ 2 * ‖stackMat st.x - stackAvg st.x‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_netAvg_sub_landingField_netAvg_le γ hsm hε0 hε1 hn hx_all hx_avg.1 hy_avg) 2
    rw [mul_pow, div_pow, Real.sq_sqrt hn_pos.le] at hsq
    refine (mul_le_mul_of_nonneg_left hsq (show 0 ≤ 4 * (n : ℝ) by positivity)).trans_eq ?_
    dsimp only [Lp]; field_simp [hn_pos.ne']
  have hdesc : 4 * (n : ℝ) * ‖Lam‖ ^ 2 ≤
      48 * (n : ℝ) * Lp / ρ ^ 2 * (meritFunc γ (globalObj f) (netAvg st.x) - fStar) :=
    (mul_le_mul_of_nonneg_left (norm_landingField_sq_le_meritFunc_sub hsm hpl hbasin hε0 hε hlam
      hγ hδ hx_avg) (show 0 ≤ 4 * (n : ℝ) by positivity)).trans_eq (by ring)
  have hmul_y : 2 * Lp ^ 2 * α ^ 2 * mixingRatio σW * ‖stackMat st.y‖ ^ 2 ≤
      4 * Lp ^ 2 * α ^ 2 * mixingRatio σW * ‖stackMat st.y - stackAvg st.y‖ ^ 2 +
      8 * Lp ^ 4 * α ^ 2 * mixingRatio σW * ‖stackMat st.x - stackAvg st.x‖ ^ 2 +
      96 * (n : ℝ) * α ^ 2 * Lp ^ 3 * mixingRatio σW / ρ ^ 2 *
        (meritFunc γ (globalObj f) (netAvg st.x) - fStar) :=
    (mul_le_mul_of_nonneg_left (show ‖stackMat st.y‖ ^ 2 ≤
      2 * ‖stackMat st.y - stackAvg st.y‖ ^ 2 + 4 * Lp ^ 2 * ‖stackMat st.x - stackAvg st.x‖ ^ 2 +
        48 * (n : ℝ) * Lp / ρ ^ 2 * (meritFunc γ (globalObj f) (netAvg st.x) - fStar) by linarith)
      (by positivity)).trans_eq (by ring)
  exact (hraw.trans (add_le_add le_rfl hmul_y)).trans_eq (by ring)

/-! ### 3. 3D LTI State, Irreducibility, and Perron Root Bound -/

/-- Entrywise nonnegativity of `localLinearState γ Lp fStar f st` when
`netAvg st.x ∈ safetyRegion d r ε ∩ Metric.cthickening δ S`. -/
theorem localLinearState_nonneg {n d r : ℕ} {L G ε lam γ μ δ fStar : ℝ}
    {S : Set (Matrix (Fin d) (Fin r) ℝ)} {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hsm : HasSmoothLocalObjectives L G ε f)
    (hpl : HasLocalRiemannianPL μ δ fStar S (globalObj f))
    (hbasin : HasLocalBasinMinOn δ fStar S (globalObj f)) (hε34 : ε < 3 / 4) (hlam : 0 < lam)
    (hγ : gammaLowerBound L lam ε (globalObj f) ≤ γ) {st : DRFGTState n d r}
    (hx_avg : netAvg st.x ∈ safetyRegion d r ε ∩ Metric.cthickening δ S) (i : Fin 3) :
    0 ≤ localLinearState γ (combinedLip L γ lam ε f) fStar f st i := by
  have hε0 := nonneg_of_mem_safetyRegion hx_avg.1
  have hLp_pos := combinedLip_pos γ lam hsm
  have hfStar := fStar_le_meritFunc_of_mem_safetyRegion hsm hpl hbasin hε0 hε34 hlam hγ hx_avg
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, localLinearState_zero]; positivity
  · simp only [Fin.mk_one, Fin.isValue, localLinearState_one]; positivity
  · simp only [Fin.reduceFinMk, localLinearState_two]
    exact mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hfStar)

/-- Elementwise single-step 3D LTI recurrence `ξ' ≤ M *ᵥ ξ` (`thm:distributed_convergence`). -/
theorem localLinearState_step_le {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hnet : IsConnectedMixingNetwork G_net W)
    {L G ε lam γ μ δ fStar α : ℝ} {S : Set (Matrix (Fin d) (Fin r) ℝ)}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hsm : HasSmoothLocalObjectives L G ε f) (hhess : HasLocallyLipschitzHessian (globalObj f))
    (hpl : HasLocalRiemannianPL μ δ fStar S (globalObj f))
    (hbasin : HasLocalBasinMinOn δ fStar S (globalObj f)) (hε : ε < 3 / 4) (hlam : 0 < lam)
    (hγ : gammaLowerBound L lam ε (globalObj f) ≤ γ) (hδ : δ ≤ 1) (hα0 : 0 ≤ α)
    (hα_rho : α ≤ meritRho γ lam ε / (2 * combinedLip L γ lam ε f)) {st : DRFGTState n d r}
    (hx_all : ∀ i : Fin n, st.x i ∈ safetyRegion d r ε)
    (hx'_all : ∀ i : Fin n, (drfgtStep W α lam f st).x i ∈ safetyRegion d r ε)
    (hx_avg : netAvg st.x ∈ safetyRegion d r ε ∩ Metric.cthickening δ S)
    (hx'_avg : netAvg (drfgtStep W α lam f st).x ∈ safetyRegion d r ε)
    (hy_avg : netAvg st.y = netAvg (fun i ↦ landingField lam (f i) (st.x i))) (i : Fin 3) :
    let Lp := combinedLip L γ lam ε f
    let ρ := meritRho γ lam ε
    let μ' := plMeritFactor μ Lp (gradLipBound L ε (globalObj f)) lam ε
    let C := meritGradRatio Lp lam ε
    localLinearState γ Lp fStar f (drfgtStep W α lam f st) i ≤
      (localLinearMatrix (mixingSecondSingularValue W) α Lp ρ μ' C *ᵥ
        localLinearState γ Lp fStar f st) i := by
  have hn := hn_pos_of_isConnectedMixingNetwork hnet
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hε0 := nonneg_of_mem_safetyRegion hx_avg.1
  have hLp_pos := combinedLip_pos γ lam hsm
  have hρ_pos := meritRho_pos (gamma_pos hsm hε hlam hγ) hlam hε0
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, localLinearState_zero, localLinearState_one,
      localLinearState_two, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      localLinearMatrix_00, localLinearMatrix_01, localLinearMatrix_02]
    refine (div_le_div_of_nonneg_right (consensus_y_sq_step_pl_le hnet hsm hpl hbasin hε hlam hγ
      hδ α hx_all hx'_all hx_avg hy_avg) hLp_pos.le).trans_eq ?_
    field_simp [hLp_pos.ne', hρ_pos.ne']
  · simp only [Fin.mk_one, Fin.isValue, localLinearState_one, localLinearState_zero,
      localLinearState_two, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      localLinearMatrix_10, localLinearMatrix_11, localLinearMatrix_12, zero_mul, add_zero]
    refine (mul_le_mul_of_nonneg_left (consensus_x_sq_step_le hnet α lam f st)
      hLp_pos.le).trans_eq ?_
    field_simp [hLp_pos.ne']; ring
  · simp only [Fin.reduceFinMk, localLinearState_two, localLinearState_zero,
      localLinearState_one, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      localLinearMatrix_20, localLinearMatrix_21, localLinearMatrix_22, zero_mul, zero_add]
    refine (mul_le_mul_of_nonneg_left (meritFunc_sub_fStar_step_le hnet hsm hhess hpl hε hlam hγ
      hα0 hα_rho hx_all hx_avg hx'_avg hy_avg) hn_pos.le).trans_eq ?_
    field_simp [hn_pos.ne', hρ_pos.ne']; ring

/-- Entrywise nonnegativity of `localLinearMatrix σW α Lp ρ μ' C`. -/
theorem localLinearMatrix_isEntrywiseNonneg {σW α Lp ρ μ' : ℝ}
    (hσ0 : 0 ≤ σW) (hσ1 : σW < 1) (hα : 0 ≤ α) (hLp : 0 ≤ Lp) (hρ : 0 < ρ) (hμ' : 0 < μ')
    (C : ℝ) (hα_gap : α ≤ (1 - σW ^ 2) / (ρ * μ')) :
    (localLinearMatrix σW α Lp ρ μ' C).IsEntrywiseNonneg := by
  have hΘ := mixingRatio_pos hσ0 hσ1; have h22 := one_sub_mul_div_four_pos hρ hμ' hα_gap
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      localLinearMatrix_00, localLinearMatrix_01, localLinearMatrix_02,
      localLinearMatrix_10, localLinearMatrix_11, localLinearMatrix_12,
      localLinearMatrix_20, localLinearMatrix_21, localLinearMatrix_22]
  all_goals first | exact le_rfl | exact h22.le | positivity

/-- Irreducibility of `localLinearMatrix σW α Lp ρ μ' C` via primitivity with exponent `k = 2`. -/
theorem localLinearMatrix_isIrreducible {σW α Lp ρ μ' : ℝ}
    (hσ0 : 0 ≤ σW) (hσ1 : σW < 1) (hα : 0 < α) (hLp : 0 < Lp) (hρ : 0 < ρ) (hμ' : 0 < μ')
    (C : ℝ) (hα_gap : α ≤ (1 - σW ^ 2) / (ρ * μ')) :
    (localLinearMatrix σW α Lp ρ μ' C).IsIrreducible := by
  set M := localLinearMatrix σW α Lp ρ μ' C
  have hnn := localLinearMatrix_isEntrywiseNonneg hσ0 hσ1 hα.le hLp.le hρ hμ' C hα_gap
  have hΘ := mixingRatio_pos hσ0 hσ1
  have h00 : 0 < M 0 0 := by simp only [M, localLinearMatrix_00]; positivity
  have h01 : 0 < M 0 1 := by simp only [M, localLinearMatrix_01]; positivity
  have h02 : 0 < M 0 2 := by simp only [M, localLinearMatrix_02]; positivity
  have h10 : 0 < M 1 0 := by simp only [M, localLinearMatrix_10]; positivity
  have h11 : 0 < M 1 1 := by simp only [M, localLinearMatrix_11]; positivity
  have h21 : 0 < M 2 1 := by
    simp only [M, localLinearMatrix_21]
    exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have h22 : 0 < M 2 2 := by
    simp only [M, localLinearMatrix_22]; exact one_sub_mul_div_four_pos hρ hμ' hα_gap
  refine Matrix.IsPrimitive.isIrreducible ⟨fun i j ↦ hnn i j, 2, by decide, fun i j ↦ ?_⟩
  rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
  have hnn_t : ∀ a b c : Fin 3, 0 ≤ M a b * M b c := fun a b c ↦ mul_nonneg (hnn a b) (hnn b c)
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · linarith [mul_pos h00 h00, hnn_t 0 1 0, hnn_t 0 2 0]
  · linarith [mul_pos h00 h01, hnn_t 0 1 1, hnn_t 0 2 1]
  · linarith [mul_pos h00 h02, hnn_t 0 1 2, hnn_t 0 2 2]
  · linarith [mul_pos h10 h00, hnn_t 1 1 0, hnn_t 1 2 0]
  · linarith [mul_pos h11 h11, hnn_t 1 0 1, hnn_t 1 2 1]
  · linarith [mul_pos h10 h02, hnn_t 1 1 2, hnn_t 1 2 2]
  · linarith [mul_pos h21 h10, hnn_t 2 0 0, hnn_t 2 2 0]
  · linarith [mul_pos h21 h11, hnn_t 2 0 1, hnn_t 2 2 1]
  · linarith [mul_pos h22 h22, hnn_t 2 0 2, hnn_t 2 1 2]

/-- Existence of a normalized strictly positive Perron eigenvector `v : Fin 3 → ℝ` for
`localLinearMatrix σW α Lp ρ μ' C` corresponding to `Matrix.perronRoot`. -/
theorem exists_perronEigenvector_localLinearMatrix {σW α Lp ρ μ' : ℝ}
    (hσ0 : 0 ≤ σW) (hσ1 : σW < 1) (hα : 0 < α) (hLp : 0 < Lp) (hρ : 0 < ρ) (hμ' : 0 < μ')
    (C : ℝ) (hα_gap : α ≤ (1 - σW ^ 2) / (ρ * μ')) :
    let M := localLinearMatrix σW α Lp ρ μ' C
    ∃ v : Fin 3 → ℝ,
      (∀ i : Fin 3, 0 < v i) ∧ (∑ i : Fin 3, v i = 1) ∧ M *ᵥ v = Matrix.perronRoot M • v := by
  intro M
  have hM_irr := localLinearMatrix_isIrreducible hσ0 hσ1 hα hLp hρ hμ' C hα_gap
  obtain ⟨r, hr_pos, u, hu_pos, hMu⟩ := hM_irr.exists_mulVec_eq_smul
  have hr_eq := Matrix.perronRoot_eq_of_isIrreducible_mulVec hM_irr hr_pos.le hu_pos hMu
  set s : ℝ := ∑ i : Fin 3, u i
  have hs_pos : 0 < s := Finset.sum_pos (fun i _ ↦ hu_pos i) Finset.univ_nonempty
  refine ⟨s⁻¹ • u, fun i ↦ mul_pos (inv_pos.mpr hs_pos) (hu_pos i), ?_, ?_⟩
  · change ∑ i : Fin 3, s⁻¹ * u i = 1; rw [← Finset.mul_sum, inv_mul_cancel₀ hs_pos.ne']
  · rw [Matrix.mulVec_smul, hMu, hr_eq, smul_comm]

/-- Uniqueness of the normalized strictly positive Perron eigenvector of `localLinearMatrix`. -/
theorem eq_of_perronEigenvector_localLinearMatrix {σW α Lp ρ μ' : ℝ}
    (hσ0 : 0 ≤ σW) (hσ1 : σW < 1) (hα : 0 < α) (hLp : 0 < Lp) (hρ : 0 < ρ) (hμ' : 0 < μ')
    (C : ℝ) (hα_gap : α ≤ (1 - σW ^ 2) / (ρ * μ')) {u v : Fin 3 → ℝ}
    (hu_pos : ∀ i : Fin 3, 0 < u i) (hu_sum : ∑ i : Fin 3, u i = 1)
    (hu_eig : localLinearMatrix σW α Lp ρ μ' C *ᵥ u =
      Matrix.perronRoot (localLinearMatrix σW α Lp ρ μ' C) • u)
    (hv_pos : ∀ i : Fin 3, 0 < v i) (hv_sum : ∑ i : Fin 3, v i = 1)
    (hv_eig : localLinearMatrix σW α Lp ρ μ' C *ᵥ v =
      Matrix.perronRoot (localLinearMatrix σW α Lp ρ μ' C) • v) : u = v := by
  have hM_irr := localLinearMatrix_isIrreducible hσ0 hσ1 hα hLp hρ hμ' C hα_gap
  have hu0 : u ≠ 0 := fun h ↦ (hu_pos 0).ne' (congrFun h 0)
  obtain ⟨c, _, hc⟩ := hM_irr.exists_pos_eq_smul_of_mulVec_eq_smul hv_pos hv_eig
    (fun i ↦ (hu_pos i).le) hu0 hu_eig
  have hsum : ∑ i : Fin 3, u i = ∑ i : Fin 3, c * v i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hc, Pi.smul_apply, smul_eq_mul]
  rw [hu_sum, ← Finset.mul_sum, hv_sum, mul_one] at hsum; rw [hc, ← hsum, one_smul]

private lemma rpow_one_fourth_pow_four {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- Spectral radius bound `perronRoot (localLinearMatrix σW α Lp ρ μ' C) ≤ 1 - α * ρ * μ' / 8`
under `α ≤ localLinearStepBound σW Lp ρ μ' C` and `ρ ≤ 1 / 2` (`thm:distributed_convergence`). -/
theorem perronRoot_localLinearMatrix_le {σW α Lp ρ μ' : ℝ}
    (hσ0 : 0 ≤ σW) (hσ1 : σW < 1) (hLp : 0 < Lp) (hρ_pos : 0 < ρ) (hρ_half : ρ ≤ 1 / 2)
    (hμ' : 0 < μ') (hα0 : 0 ≤ α) (C : ℝ)
    (hα_lin : α ≤ localLinearStepBound σW Lp ρ μ' C) :
    Matrix.perronRoot (localLinearMatrix σW α Lp ρ μ' C) ≤ 1 - α * ρ * μ' / 8 := by
  set M := localLinearMatrix σW α Lp ρ μ' C
  set Θ := mixingRatio σW; set Φ := plCouplingConst Lp ρ μ' C
  set δ₁ : ℝ := 32 / (1 - σW ^ 2) *
    (α ^ 2 * Lp ^ 2 * Θ + Θ + 12 * α ^ 2 * Lp ^ 2 * Θ * Φ / ρ ^ 2)
  set w : Fin 3 → ℝ := ![δ₁, 1, Φ]
  have h1σ : 0 < 1 - σW ^ 2 := by nlinarith
  have h1σ_le : 1 - σW ^ 2 ≤ 1 := by linarith [sq_nonneg σW]
  have hΘ_pos := mixingRatio_pos hσ0 hσ1; have h1_le_Θ := one_le_mixingRatio hσ0 hσ1
  have hΦ_pos := plCouplingConst_pos hLp hρ_pos hμ' C
  have hδ₁_pos : 0 < δ₁ :=
    mul_pos (by positivity) (add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (by positivity) hΘ_pos) (by positivity))
  have hw_pos : ∀ i : Fin 3, 0 < w i := fun i ↦ by
    fin_cases i; exacts [by simpa [w] using hδ₁_pos, by simp [w], by simpa [w] using hΦ_pos]
  have hα_rho := hα_lin.trans (localLinearStepBound_le_rho_div σW Lp ρ μ' C)
  have hα_gap := hα_lin.trans (localLinearStepBound_le_gap_div σW Lp ρ μ' C)
  have hα_4th := hα_lin.trans (localLinearStepBound_le_fourth_root σW Lp ρ μ' C)
  have hα_mix := hα_lin.trans (localLinearStepBound_le_mixing σW Lp ρ μ' C)
  have hM_nn := localLinearMatrix_isEntrywiseNonneg hσ0 hσ1 hα0 hLp.le hρ_pos hμ' C hα_gap
  have hαLpΘ : α * Lp * Θ ≤ (1 - σW ^ 2) / 16 := by
    linarith [(le_div_iff₀ (show 0 < 16 * Lp * Θ by positivity)).mp hα_mix]
  have hα_gap_mul : α * ρ * μ' / 8 ≤ (1 - σW ^ 2) / 8 := by
    linarith [(le_div_iff₀ (mul_pos hρ_pos hμ')).mp hα_gap]
  refine perronRoot_le_of_pos_mulVec_le hM_nn hw_pos fun i ↦ ?_
  fin_cases i
  · change (M *ᵥ w) 0 ≤ (1 - α * ρ * μ' / 8) * w 0
    simp only [M, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, localLinearMatrix_00, localLinearMatrix_01,
      localLinearMatrix_02, mul_one]
    have hquad_term : 4 * Lp ^ 2 * α ^ 2 * Θ ≤ (1 - σW ^ 2) / 8 := by
      have hsq := pow_le_pow_left₀ (by positivity) hαLpΘ 2
      have h2 : 4 * Lp ^ 2 * α ^ 2 * Θ ≤ 4 * Lp ^ 2 * α ^ 2 * Θ * Θ := by
        nlinarith [show 0 ≤ 4 * Lp ^ 2 * α ^ 2 * Θ by positivity]
      have h3 : (1 - σW ^ 2) ^ 2 ≤ 1 - σW ^ 2 := by nlinarith
      linarith
    have hδ₁_eq : 8 * (1 + α ^ 2 * Lp ^ 2) * Θ +
        96 * α ^ 2 * Lp ^ 2 * Θ / ρ ^ 2 * Φ = (1 - σW ^ 2) / 4 * δ₁ := by
      simp only [δ₁, Θ, Φ]; field_simp [h1σ.ne', hρ_pos.ne']; ring
    have hmul_δ₁ := mul_le_mul_of_nonneg_right (show (1 + σW ^ 2) / 2 + 4 * Lp ^ 2 * α ^ 2 * Θ ≤
      1 - α * ρ * μ' / 8 - (1 - σW ^ 2) / 4 by linarith) hδ₁_pos.le
    linarith
  · change (M *ᵥ w) 1 ≤ (1 - α * ρ * μ' / 8) * w 1
    simp only [M, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, localLinearMatrix_10, localLinearMatrix_11,
      localLinearMatrix_12, mul_one, zero_mul, add_zero]
    have hterm1 : α ^ 4 * Lp ^ 4 * Θ ^ 2 * (1 + 12 * Φ / ρ ^ 2) ≤ (1 - σW ^ 2) ^ 2 / 256 := by
      set B : ℝ := 1 + 12 * Φ / ρ ^ 2
      have h4 := pow_le_pow_left₀ hα0 hα_4th 4
      rw [div_pow, mul_pow, mul_pow, mul_pow] at h4
      have hs1 : (Real.sqrt (1 - σW ^ 2)) ^ 4 = (1 - σW ^ 2) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt h1σ.le]
      have hs2 : (Real.sqrt Θ) ^ 4 = Θ ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hΘ_pos.le]
      rw [hs1, hs2, rpow_one_fourth_pow_four (show 0 ≤ B by positivity)] at h4
      linarith [(le_div_iff₀ (show 0 < (4 : ℝ) ^ 4 * Lp ^ 4 * Θ ^ 2 * B by positivity)).mp h4]
    have hterm2 : α ^ 2 * Lp ^ 2 * Θ ^ 2 ≤ (1 - σW ^ 2) ^ 2 / 256 := by
      linarith [pow_le_pow_left₀ (by positivity) hαLpΘ 2]
    have hδ₁_mul : α ^ 2 * Lp ^ 2 * Θ * δ₁ = 32 / (1 - σW ^ 2) *
        (α ^ 4 * Lp ^ 4 * Θ ^ 2 * (1 + 12 * Φ / ρ ^ 2) + α ^ 2 * Lp ^ 2 * Θ ^ 2) := by
      simp only [δ₁, Θ, Φ]; field_simp [h1σ.ne', hρ_pos.ne']; ring
    have hbound : α ^ 2 * Lp ^ 2 * Θ * δ₁ ≤ (1 - σW ^ 2) / 4 := by
      rw [hδ₁_mul]
      refine (mul_le_mul_of_nonneg_left (show _ ≤ (1 - σW ^ 2) ^ 2 / 128 by linarith)
        (show 0 ≤ 32 / (1 - σW ^ 2) by positivity)).trans_eq ?_
      field_simp [h1σ.ne']; norm_num
    linarith
  · change (M *ᵥ w) 2 ≤ (1 - α * ρ * μ' / 8) * w 2
    simp only [M, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, localLinearMatrix_20, localLinearMatrix_21,
      localLinearMatrix_22, zero_mul, zero_add, mul_one]
    have hαLp_half : α * Lp ≤ 1 / 2 := by
      linarith [(le_div_iff₀ (show 0 < 2 * Lp by positivity)).mp hα_rho]
    have hαLp_sq : α ^ 2 * Lp ^ 2 ≤ α * Lp / 2 := by
      linarith [mul_le_mul_of_nonneg_right hαLp_half (show 0 ≤ α * Lp by positivity)]
    have hΦ_eq : α * ρ * μ' / 8 * Φ = α * Lp / 2 + α * Lp * C ^ 2 / ρ := by
      simp only [Φ, plCouplingConst_def]; field_simp [hρ_pos.ne', hμ'.ne']; ring
    linarith

/-! ### 4. Local Linear Convergence (`thm:distributed_convergence`) -/

private lemma mem_cthickening_of_infDist_le {α : Type*} [PseudoMetricSpace α]
    {s : Set α} (hs : s.Nonempty) {δ : ℝ} {x : α} (hx : Metric.infDist x s ≤ δ) :
    x ∈ Metric.cthickening δ s := by
  rw [Metric.mem_cthickening_iff, ← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hs)]
  exact ENNReal.ofReal_le_ofReal hx

private lemma localLinear_params_pos {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {γ L G lam ε α μ δ fStar : ℝ}
    {S : Set (Matrix (Fin d) (Fin r) ℝ)} {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hnet : IsConnectedMixingNetwork G_net W) (hsm : HasSmoothLocalObjectives L G ε f)
    (hpl : HasLocalRiemannianPL μ δ fStar S (globalObj f)) (hε0 : 0 < ε) (hε34 : ε < 3 / 4)
    (hlam : 0 < lam) (hγ : gammaLowerBound L lam ε (globalObj f) ≤ γ)
    (hα_lin : α ≤ localLinearStepBound (mixingSecondSingularValue W) (combinedLip L γ lam ε f)
      (meritRho γ lam ε)
      (plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε)
      (meritGradRatio (combinedLip L γ lam ε f) lam ε)) :
    0 ≤ mixingSecondSingularValue W ∧ mixingSecondSingularValue W < 1 ∧
    0 < combinedLip L γ lam ε f ∧ 0 < meritRho γ lam ε ∧
    0 < plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε ∧
    α ≤ meritRho γ lam ε / (2 * combinedLip L γ lam ε f) ∧
    α ≤ (1 - mixingSecondSingularValue W ^ 2) / (meritRho γ lam ε *
      plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε) := by
  have hγ_pos := gamma_pos hsm hε34 hlam hγ
  have hμ := ((hasLocalRiemannianPL_def μ δ fStar S (globalObj f)).mp hpl).1
  exact ⟨mixingSecondSingularValue_nonneg W,
    ((isConnectedMixingNetwork_def G_net W).mp hnet).2.2.2.2,
    combinedLip_pos γ lam hsm, meritRho_pos hγ_pos hlam hε0.le,
    plMeritFactor_pos hμ (combinedLip_pos γ lam hsm) hlam (by linarith),
    hα_lin.trans (localLinearStepBound_le_rho_div _ _ _ _ _),
    hα_lin.trans (localLinearStepBound_le_gap_div _ _ _ _ _)⟩

private lemma lti_three_pow_le {M : Matrix (Fin 3) (Fin 3) ℝ} (hM_nn : M.IsEntrywiseNonneg)
    {v : Fin 3 → ℝ} {r c : ℝ} (hv_eig : M *ᵥ v = r • v)
    {ξ : ℕ → Fin 3 → ℝ} (hstep : ∀ k : ℕ, ∀ i : Fin 3, ξ (k + 1) i ≤ (M *ᵥ ξ k) i)
    (h0 : ∀ i : Fin 3, ξ 0 i ≤ c * v i) (k : ℕ) (i : Fin 3) : ξ k i ≤ r ^ k * (c * v i) := by
  induction k generalizing i with
  | zero => simpa using h0 i
  | succ k ih =>
    have hmul : (M *ᵥ ξ k) i ≤ ∑ j : Fin 3, M i j * (r ^ k * (c * v j)) := by
      simpa only [Matrix.mulVec, dotProduct] using
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j) (hM_nn i j)
    have hMv : ∑ j : Fin 3, M i j * (r ^ k * (c * v j)) = (r ^ k * c) * (M *ᵥ v) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have heig : (M *ᵥ v) i = r * v i := by rw [hv_eig, Pi.smul_apply, smul_eq_mul]
    calc ξ (k + 1) i ≤ (M *ᵥ ξ k) i := hstep k i
      _ ≤ (r ^ k * c) * (r * v i) := by rw [← heig, ← hMv]; exact hmul
      _ = r ^ (k + 1) * (c * v i) := by rw [pow_succ]; ring

private lemma infDist_step_le_of_localLinear {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hnet : IsConnectedMixingNetwork G_net W)
    {L G ε lam γ μ δ fStar α : ℝ} {S : Set (Matrix (Fin d) (Fin r) ℝ)}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hsm : HasSmoothLocalObjectives L G ε f) (hpl : HasLocalRiemannianPL μ δ fStar S (globalObj f))
    (hbasin : HasLocalBasinMinOn δ fStar S (globalObj f)) (hε0 : 0 < ε) (hε34 : ε < 3 / 4)
    (hlam : 0 < lam) (hγ : gammaLowerBound L lam ε (globalObj f) ≤ γ) (hα0 : 0 < α)
    (hα_rho : α ≤ meritRho γ lam ε / (2 * combinedLip L γ lam ε f)) {st : DRFGTState n d r}
    (hx_all : ∀ i : Fin n, st.x i ∈ safetyRegion d r ε)
    (hx_avg : netAvg st.x ∈ safetyRegion d r ε ∩ Metric.cthickening δ S)
    (hy_avg : netAvg st.y = netAvg (fun i ↦ landingField lam (f i) (st.x i)))
    (hmerit : meritFunc γ (globalObj f) (netAvg st.x) - fStar ≤
      plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε *
        meritRho γ lam ε ^ 2 * δ ^ 2 / 8)
    (hcons : combinedLip L γ lam ε f * ‖stackMat st.x - stackAvg st.x‖ ^ 2 ≤
      (n : ℝ) * plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε *
        meritRho γ lam ε ^ 2 * δ ^ 2 / 8) :
    Metric.infDist (netAvg (drfgtStep W α lam f st).x) S ≤ δ := by
  have hn := hn_pos_of_isConnectedMixingNetwork hnet
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hW := ((isConnectedMixingNetwork_def G_net W).mp hnet).2.2.1
  have hLp_pos := combinedLip_pos γ lam hsm; have hγ_pos := gamma_pos hsm hε34 hlam hγ
  obtain ⟨hμ, _, hS, _⟩ := (hasLocalRiemannianPL_def μ δ fStar S (globalObj f)).mp hpl
  set Lp := combinedLip L γ lam ε f; set ρ := meritRho γ lam ε
  set μ' := plMeritFactor μ Lp (gradLipBound L ε (globalObj f)) lam ε
  have hμ'_pos : 0 < μ' := plMeritFactor_pos hμ hLp_pos hlam (by linarith)
  have hρ_pos : 0 < ρ := meritRho_pos hγ_pos hlam hε0.le
  have hdist_k : Metric.infDist (netAvg st.x) S ≤ δ / Real.sqrt 2 := by
    have hqg := meritFunc_qg_on_safetyRegion hsm hpl hbasin hε0.le hε34 hlam hγ hx_avg
    change μ' * ρ ^ 2 / 4 * Metric.infDist (netAvg st.x) S ^ 2 ≤ _ at hqg
    change _ ≤ μ' * ρ ^ 2 * δ ^ 2 / 8 at hmerit
    refine (sq_le_sq₀ Metric.infDist_nonneg (by positivity)).mp ?_
    rw [div_pow, Real.sq_sqrt zero_le_two]
    exact (mul_le_mul_iff_right₀ (by positivity : 0 < μ' * ρ ^ 2 / 4)).mp (by linarith)
  have hcons_k : ‖stackMat st.x - stackAvg st.x‖ / Real.sqrt n ≤ δ / (2 * Real.sqrt 2) := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [show stackMat st.x - stackAvg st.x = 0 from Subsingleton.elim _ 0, norm_zero, zero_div]
      positivity
    · have hrd := (rank_eq_and_le_of_mem_safetyRegion (by linarith) hx_avg.1).2
      have hpl_lip := plMeritFactor_mul_meritRho_sq_le_combinedLip hsm hr hrd hμ hε0
        (by linarith) hlam hγ_pos.le
      have hμρ_le : μ' * ρ ^ 2 ≤ Lp := by change μ' * ρ ^ 2 ≤ Lp / 8 at hpl_lip; linarith
      have hle1 : Lp * ‖stackMat st.x - stackAvg st.x‖ ^ 2 ≤ Lp * ((n : ℝ) * (δ ^ 2 / 8)) := by
        have hmul := mul_le_mul_of_nonneg_left hμρ_le (show 0 ≤ (n : ℝ) * δ ^ 2 / 8 by positivity)
        change Lp * ‖stackMat st.x - stackAvg st.x‖ ^ 2 ≤ (n : ℝ) * μ' * ρ ^ 2 * δ ^ 2 / 8 at hcons
        linarith
      have hle2 := (mul_le_mul_iff_right₀ hLp_pos).mp hle1
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n), div_le_iff₀ hn_pos,
        div_pow, mul_pow, Real.sq_sqrt zero_le_two]; linarith
  have hdist_step : dist (netAvg (drfgtStep W α lam f st).x) (netAvg st.x) = α * ‖netAvg st.y‖ := by
    rw [dist_eq_norm, show netAvg (drfgtStep W α lam f st).x - netAvg st.x = -(α • netAvg st.y)
      by rw [netAvg_drfgtStep_x hW α lam f st]; abel, norm_neg, norm_smul,
      Real.norm_of_nonneg hα0.le]
  set Lam := landingField lam (globalObj f) (netAvg st.x)
  have hy_tri : ‖netAvg st.y‖ ≤ ‖netAvg st.y - Lam‖ + ‖Lam‖ := by
    simpa [sub_add_cancel] using norm_add_le (netAvg st.y - Lam) Lam
  have hlip_y := norm_netAvg_sub_landingField_netAvg_le γ hsm hε0.le (by linarith) hn
    hx_all hx_avg.1 hy_avg
  have hlip_lam := norm_landingField_le_combinedLip_mul_infDist γ lam hsm hS (by linarith) hx_avg.1
  have hαLp : α * Lp ≤ 1 / 4 := by
    linarith [(le_div_iff₀ (show 0 < 2 * Lp by positivity)).mp hα_rho, meritRho_le_half γ lam ε]
  have htri := Metric.infDist_le_infDist_add_dist
    (x := netAvg (drfgtStep W α lam f st).x) (y := netAvg st.x) (s := S)
  have h_y_bound : α * ‖netAvg st.y‖ ≤ (α * Lp) * (‖stackMat st.x - stackAvg st.x‖ / Real.sqrt n)
      + (α * Lp) * Metric.infDist (netAvg st.x) S := by
    change ‖netAvg st.y - Lam‖ ≤ Lp / Real.sqrt n * ‖stackMat st.x - stackAvg st.x‖ at hlip_y
    change ‖Lam‖ ≤ Lp * Metric.infDist (netAvg st.x) S at hlip_lam
    have hdiv_eq : Lp / Real.sqrt n * ‖stackMat st.x - stackAvg st.x‖ =
        Lp * (‖stackMat st.x - stackAvg st.x‖ / Real.sqrt n) := by ring
    exact (mul_le_mul_of_nonneg_left (show ‖netAvg st.y‖ ≤ Lp *
      (‖stackMat st.x - stackAvg st.x‖ / Real.sqrt n) + Lp * Metric.infDist (netAvg st.x) S by
      linarith) hα0.le).trans_eq (by ring)
  have hcomb2 := add_le_add (mul_le_mul (by linarith : 1 + α * Lp ≤ 5 / 4) hdist_k
    Metric.infDist_nonneg (by positivity)) (mul_le_mul hαLp hcons_k (by positivity) (by positivity))
  have hcomb3 : (5 / 4 : ℝ) * (δ / Real.sqrt 2) + (1 / 4 : ℝ) * (δ / (2 * Real.sqrt 2)) ≤ δ := by
    have h11 : 11 ≤ 8 * Real.sqrt 2 := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    rw [show (5 / 4 : ℝ) * (δ / Real.sqrt 2) + (1 / 4 : ℝ) * (δ / (2 * Real.sqrt 2)) =
      (11 * δ) / (8 * Real.sqrt 2) by ring, div_le_iff₀ (by positivity)]; nlinarith
  linarith

private lemma drfgtIter_localLinear_invariant {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {γ L G lam ε α μ δ fStar : ℝ}
    {S : Set (Matrix (Fin d) (Fin r) ℝ)} {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hnet : IsConnectedMixingNetwork G_net W) (hsm : HasSmoothLocalObjectives L G ε f)
    (hhess : HasLocallyLipschitzHessian (globalObj f))
    (hpl : HasLocalRiemannianPL μ δ fStar S (globalObj f))
    (hbasin : HasLocalBasinMinOn δ fStar S (globalObj f)) (hε0 : 0 < ε) (hε34 : ε < 3 / 4)
    (hlam : 0 < lam) (hγ : gammaLowerBound L lam ε (globalObj f) ≤ γ) (hδ1 : δ ≤ 1)
    (hα0 : 0 < α)
    (hα_safe : α ≤ safeStepSize n (mixingSecondSingularValue W) G lam ε (combinedLip L γ lam ε f))
    (hα_lin : α ≤ localLinearStepBound (mixingSecondSingularValue W) (combinedLip L γ lam ε f)
      (meritRho γ lam ε)
      (plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε)
      (meritGradRatio (combinedLip L γ lam ε f) lam ε))
    {x₀ : Matrix (Fin d) (Fin r) ℝ}
    (hx₀ : x₀ ∈ safetyRegion d r (ε / 2) ∩ Metric.cthickening δ S)
    {v : Fin 3 → ℝ} (hv_pos : ∀ i : Fin 3, 0 < v i) (hv_sum : ∑ i : Fin 3, v i = 1)
    (hv_eig : localLinearMatrix (mixingSecondSingularValue W) α (combinedLip L γ lam ε f)
        (meritRho γ lam ε)
        (plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε)
        (meritGradRatio (combinedLip L γ lam ε f) lam ε) *ᵥ v =
      Matrix.perronRoot (localLinearMatrix (mixingSecondSingularValue W) α
        (combinedLip L γ lam ε f) (meritRho γ lam ε)
        (plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε)
        (meritGradRatio (combinedLip L γ lam ε f) lam ε)) • v)
    (hξ₀ : ∀ i : Fin 3, localLinearState γ (combinedLip L γ lam ε f) fStar f
        (drfgtIter W α lam f x₀ 0) i ≤
      ((n : ℝ) * plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε *
        meritRho γ lam ε ^ 2 * δ ^ 2 / 8) * v i) (k : ℕ) :
    let Lp := combinedLip L γ lam ε f; let ρ := meritRho γ lam ε
    let μ' := plMeritFactor μ Lp (gradLipBound L ε (globalObj f)) lam ε
    netAvg (drfgtIter W α lam f x₀ k).x ∈ safetyRegion d r (ε / 2) ∩ Metric.cthickening δ S ∧
      ∀ i : Fin 3, localLinearState γ Lp fStar f (drfgtIter W α lam f x₀ k) i ≤
        ((n : ℝ) * μ' * ρ ^ 2 * δ ^ 2 / 8) * v i := by
  have hn := hn_pos_of_isConnectedMixingNetwork hnet
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hW := ((isConnectedMixingNetwork_def G_net W).mp hnet).2.2.1
  obtain ⟨hσ0, hσ1, hLp_pos, hρ_pos, hμ'_pos, hα_rho, hα_gap⟩ :=
    localLinear_params_pos hnet hsm hpl hε0 hε34 hlam hγ hα_lin
  have hS_ne := ((isLocalMinSetWithValue_def (globalObj f) S fStar).mp
    ((hasLocalRiemannianPL_def μ δ fStar S (globalObj f)).mp hpl).2.2.1).1
  set M := localLinearMatrix (mixingSecondSingularValue W) α (combinedLip L γ lam ε f)
    (meritRho γ lam ε)
    (plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε)
    (meritGradRatio (combinedLip L γ lam ε f) lam ε)
  have hM_nn := localLinearMatrix_isEntrywiseNonneg hσ0 hσ1 hα0.le hLp_pos.le hρ_pos hμ'_pos
    (meritGradRatio (combinedLip L γ lam ε f) lam ε) hα_gap
  have hperron_le := perronRoot_localLinearMatrix_le hσ0 hσ1 hLp_pos hρ_pos
    (meritRho_le_half γ lam ε) hμ'_pos hα0.le _ hα_lin
  have hperron_le_one : Matrix.perronRoot M ≤ 1 := by
    linarith [show 0 ≤ α * meritRho γ lam ε * plMeritFactor μ (combinedLip L γ lam ε f)
      (gradLipBound L ε (globalObj f)) lam ε / 8 by positivity]
  have hv_le_one : ∀ i : Fin 3, v i ≤ 1 := fun i ↦ by
    rw [← hv_sum]; exact Finset.single_le_sum (fun j _ ↦ (hv_pos j).le) (Finset.mem_univ i)
  set c₀ : ℝ := (n : ℝ) *
    plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε *
    meritRho γ lam ε ^ 2 * δ ^ 2 / 8
  have hc₀_nn : 0 ≤ c₀ := by positivity
  induction k with
  | zero =>
    refine ⟨⟨(drfgtIter_safe_all hnet hsm hε0 hε34 hlam hα0 hα_safe hx₀.1 0).1, ?_⟩, hξ₀⟩
    have hfun : (drfgtIter W α lam f x₀ 0).x = fun _ ↦ x₀ := by ext i a b; simp
    rw [hfun, netAvg_const hn x₀]; exact hx₀.2
  | succ k ih =>
    have hsafe_k := drfgtIter_safe_all hnet hsm hε0 hε34 hlam hα0 hα_safe hx₀.1 k
    have hsafe_k1 := drfgtIter_safe_all hnet hsm hε0 hε34 hlam hα0 hα_safe hx₀.1 (k + 1)
    have hx_avg_eps : netAvg (drfgtIter W α lam f x₀ k).x ∈
        safetyRegion d r ε ∩ Metric.cthickening δ S :=
      ⟨safetyRegion_mono (by linarith) ih.1.1, ih.1.2⟩
    have hx1_avg_eps : netAvg (drfgtIter W α lam f x₀ (k + 1)).x ∈ safetyRegion d r ε :=
      safetyRegion_mono (by linarith) hsafe_k1.1
    have hy_avg_k := netAvg_drfgtIter_y hW α lam f x₀ k
    have hstep_k : ∀ i : Fin 3,
        localLinearState γ (combinedLip L γ lam ε f) fStar f
            (drfgtIter W α lam f x₀ (k + 1)) i ≤
          (M *ᵥ localLinearState γ (combinedLip L γ lam ε f) fStar f
            (drfgtIter W α lam f x₀ k)) i := fun i ↦ by
      have hx1_all := hsafe_k1.2.2
      rw [drfgtIter_succ W α lam f x₀ k] at hx1_all hx1_avg_eps ⊢
      exact localLinearState_step_le hnet hsm hhess hpl hbasin hε34 hlam hγ hδ1 hα0.le hα_rho
        hsafe_k.2.2 hx1_all hx_avg_eps hx1_avg_eps hy_avg_k i
    have hξ_k1 : ∀ i : Fin 3,
        localLinearState γ (combinedLip L γ lam ε f) fStar f
            (drfgtIter W α lam f x₀ (k + 1)) i ≤ c₀ * v i := fun i ↦ by
      have hmul : (M *ᵥ localLinearState γ (combinedLip L γ lam ε f) fStar f
            (drfgtIter W α lam f x₀ k)) i ≤ ∑ j : Fin 3, M i j * (c₀ * v j) := by
        simpa only [Matrix.mulVec, dotProduct] using
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih.2 j) (hM_nn i j)
      have hMv : ∑ j : Fin 3, M i j * (c₀ * v j) = c₀ * (Matrix.perronRoot M * v i) := by
        have hid : ∑ j : Fin 3, M i j * (c₀ * v j) = c₀ * (M *ᵥ v) i := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hid, hv_eig, Pi.smul_apply, smul_eq_mul]
      exact (hstep_k i).trans ((hmul.trans_eq hMv).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hperron_le_one (hv_pos i).le)
          hc₀_nn).trans_eq (by rw [one_mul])))
    have h2 : meritFunc γ (globalObj f) (netAvg (drfgtIter W α lam f x₀ k).x) - fStar ≤
        plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε *
          meritRho γ lam ε ^ 2 * δ ^ 2 / 8 := by
      have hk2 := (ih.2 2).trans (mul_le_mul_of_nonneg_left (hv_le_one 2) hc₀_nn)
      simp only [localLinearState_two] at hk2
      exact le_of_mul_le_mul_left (hk2.trans_eq (by ring)) hn_pos
    have h1 : combinedLip L γ lam ε f * ‖stackMat (drfgtIter W α lam f x₀ k).x -
          stackAvg (drfgtIter W α lam f x₀ k).x‖ ^ 2 ≤ c₀ := by
      simpa only [localLinearState_one, mul_one] using
        (ih.2 1).trans (mul_le_mul_of_nonneg_left (hv_le_one 1) hc₀_nn)
    have hstep_dist : Metric.infDist (netAvg (drfgtIter W α lam f x₀ (k + 1)).x) S ≤ δ := by
      rw [drfgtIter_succ W α lam f x₀ k]
      exact infDist_step_le_of_localLinear hnet hsm hpl hbasin hε0 hε34 hlam hγ hα0 hα_rho
        hsafe_k.2.2 hx_avg_eps hy_avg_k h2 h1
    exact ⟨⟨hsafe_k1.1, mem_cthickening_of_infDist_le hS_ne hstep_dist⟩, hξ_k1⟩

/-- Local linear convergence of `drfgtIter` under the local Riemannian PL condition
(`thm:distributed_convergence`, `root.tex:664-690`, `appendix.tex:961-1084`). -/
theorem drfgtIter_localLinear_convergence {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {γ L G lam ε α μ δ fStar : ℝ}
    {S : Set (Matrix (Fin d) (Fin r) ℝ)} {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hnet : IsConnectedMixingNetwork G_net W) (hsm : HasSmoothLocalObjectives L G ε f)
    (hhess : HasLocallyLipschitzHessian (globalObj f))
    (hpl : HasLocalRiemannianPL μ δ fStar S (globalObj f))
    (hbasin : HasLocalBasinMinOn δ fStar S (globalObj f)) (hε0 : 0 < ε) (hε34 : ε < 3 / 4)
    (hlam : 0 < lam) (hγ : gammaLowerBound L lam ε (globalObj f) ≤ γ) (hδ1 : δ ≤ 1)
    (hα0 : 0 < α)
    (hα_safe : α ≤ safeStepSize n (mixingSecondSingularValue W) G lam ε (combinedLip L γ lam ε f))
    (hα_lin : α ≤ localLinearStepBound (mixingSecondSingularValue W) (combinedLip L γ lam ε f)
      (meritRho γ lam ε)
      (plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε)
      (meritGradRatio (combinedLip L γ lam ε f) lam ε))
    {x₀ : Matrix (Fin d) (Fin r) ℝ}
    (hx₀ : x₀ ∈ safetyRegion d r (ε / 2) ∩ Metric.cthickening δ S)
    {v : Fin 3 → ℝ} (hv_pos : ∀ i : Fin 3, 0 < v i) (hv_sum : ∑ i : Fin 3, v i = 1)
    (hv_eig : localLinearMatrix (mixingSecondSingularValue W) α (combinedLip L γ lam ε f)
        (meritRho γ lam ε)
        (plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε)
        (meritGradRatio (combinedLip L γ lam ε f) lam ε) *ᵥ v =
      Matrix.perronRoot (localLinearMatrix (mixingSecondSingularValue W) α
        (combinedLip L γ lam ε f) (meritRho γ lam ε)
        (plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε)
        (meritGradRatio (combinedLip L γ lam ε f) lam ε)) • v)
    (hξ₀ : ∀ i : Fin 3, localLinearState γ (combinedLip L γ lam ε f) fStar f
        (drfgtIter W α lam f x₀ 0) i ≤
      ((n : ℝ) * plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε *
        meritRho γ lam ε ^ 2 * δ ^ 2 / 8) * v i) :
    let Lp := combinedLip L γ lam ε f; let ρ := meritRho γ lam ε
    let μ' := plMeritFactor μ Lp (gradLipBound L ε (globalObj f)) lam ε
    let M := localLinearMatrix (mixingSecondSingularValue W) α Lp ρ μ' (meritGradRatio Lp lam ε)
    let st := drfgtIter W α lam f x₀
    (∀ k : ℕ, netAvg (st k).x ∈ safetyRegion d r (ε / 2) ∩ Metric.cthickening δ S) ∧
    (∀ k : ℕ, ∀ i : Fin 3,
      localLinearState γ Lp fStar f (st k) i ≤ ((n : ℝ) * μ' * ρ ^ 2 * δ ^ 2 / 8) * v i) ∧
    (∀ k : ℕ, ∀ i : Fin 3,
      localLinearState γ Lp fStar f (st (k + 1)) i ≤
        (M *ᵥ localLinearState γ Lp fStar f (st k)) i) ∧
    (∀ k : ℕ, ∀ i : Fin 3,
      localLinearState γ Lp fStar f (st k) i ≤
        (Matrix.perronRoot M) ^ k * (((n : ℝ) * μ' * ρ ^ 2 * δ ^ 2 / 8) * v i)) ∧
    (∀ k : ℕ, ∀ i : Fin 3,
      localLinearState γ Lp fStar f (st k) i ≤
        (1 - α * ρ * μ' / 8) ^ k * (((n : ℝ) * μ' * ρ ^ 2 * δ ^ 2 / 8) * v i)) ∧
    (∀ k : ℕ, ∑ i : Fin 3, localLinearState γ Lp fStar f (st k) i ≤
      (1 - α * ρ * μ' / 8) ^ k * ((n : ℝ) * μ' * ρ ^ 2 * δ ^ 2 / 8)) ∧
    (∀ k : ℕ, meritFunc γ (globalObj f) (netAvg (st k).x) - fStar ≤
      (1 - α * ρ * μ' / 8) ^ k * (μ' * ρ ^ 2 * δ ^ 2 / 8)) ∧
    (∀ k : ℕ, Metric.infDist (netAvg (st k).x) S ^ 2 ≤
      (1 - α * ρ * μ' / 8) ^ k * (δ ^ 2 / 2)) := by
  intro Lp ρ μ' M st
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hn_pos_of_isConnectedMixingNetwork hnet)
  have hW := ((isConnectedMixingNetwork_def G_net W).mp hnet).2.2.1
  obtain ⟨hσ0, hσ1, hLp_pos, hρ_pos, hμ'_pos, hα_rho, hα_gap⟩ :=
    localLinear_params_pos hnet hsm hpl hε0 hε34 hlam hγ hα_lin
  have hM_nn := localLinearMatrix_isEntrywiseNonneg hσ0 hσ1 hα0.le hLp_pos.le hρ_pos hμ'_pos
    (meritGradRatio Lp lam ε) hα_gap
  have hperron_le := perronRoot_localLinearMatrix_le hσ0 hσ1 hLp_pos hρ_pos
    (meritRho_le_half γ lam ε) hμ'_pos hα0.le (meritGradRatio Lp lam ε) hα_lin
  have hrate_nn := (one_sub_mul_div_eight_pos hρ_pos hμ'_pos hα_gap).le
  have hv_le_one : ∀ i : Fin 3, v i ≤ 1 := fun i ↦ by
    rw [← hv_sum]; exact Finset.single_le_sum (fun j _ ↦ (hv_pos j).le) (Finset.mem_univ i)
  set c₀ : ℝ := (n : ℝ) * μ' * ρ ^ 2 * δ ^ 2 / 8
  have hc₀_nn : 0 ≤ c₀ := by positivity
  have hinv := drfgtIter_localLinear_invariant hnet hsm hhess hpl hbasin hε0 hε34 hlam hγ hδ1 hα0
    hα_safe hα_lin hx₀ hv_pos hv_sum hv_eig hξ₀
  have hstep_all : ∀ k : ℕ, ∀ i : Fin 3,
      localLinearState γ Lp fStar f (st (k + 1)) i ≤
        (M *ᵥ localLinearState γ Lp fStar f (st k)) i := fun k i ↦ by
    have hsafe_k := drfgtIter_safe_all hnet hsm hε0 hε34 hlam hα0 hα_safe hx₀.1 k
    have hsafe_k1 := drfgtIter_safe_all hnet hsm hε0 hε34 hlam hα0 hα_safe hx₀.1 (k + 1)
    have hx_avg_eps : netAvg (st k).x ∈ safetyRegion d r ε ∩ Metric.cthickening δ S :=
      ⟨safetyRegion_mono (by linarith) (hinv k).1.1, (hinv k).1.2⟩
    have hx1_avg_eps : netAvg (st (k + 1)).x ∈ safetyRegion d r ε :=
      safetyRegion_mono (by linarith) hsafe_k1.1
    have hx1_all : ∀ i : Fin n, (st (k + 1)).x i ∈ safetyRegion d r ε := hsafe_k1.2.2
    have hstep_eq : st (k + 1) = drfgtStep W α lam f (st k) := drfgtIter_succ W α lam f x₀ k
    rw [hstep_eq] at hx1_all hx1_avg_eps ⊢
    exact localLinearState_step_le hnet hsm hhess hpl hbasin hε34 hlam hγ hδ1 hα0.le hα_rho
      hsafe_k.2.2 hx1_all hx_avg_eps hx1_avg_eps (netAvg_drfgtIter_y hW α lam f x₀ k) i
  have hpow_perron := lti_three_pow_le (ξ := fun k ↦ localLinearState γ Lp fStar f (st k))
    hM_nn hv_eig hstep_all hξ₀
  have hpow_rate : ∀ k : ℕ, ∀ i : Fin 3,
      localLinearState γ Lp fStar f (st k) i ≤ (1 - α * ρ * μ' / 8) ^ k * (c₀ * v i) :=
    fun k i ↦ (hpow_perron k i).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Matrix.perronRoot_nonneg M) hperron_le k)
      (mul_nonneg hc₀_nn (hv_pos i).le))
  have hsum_rate : ∀ k : ℕ, ∑ i : Fin 3, localLinearState γ Lp fStar f (st k) i ≤
      (1 - α * ρ * μ' / 8) ^ k * c₀ := fun k ↦ by
    calc ∑ i : Fin 3, localLinearState γ Lp fStar f (st k) i
        ≤ ∑ i : Fin 3, (1 - α * ρ * μ' / 8) ^ k * (c₀ * v i) :=
          Finset.sum_le_sum fun i _ ↦ hpow_rate k i
      _ = (1 - α * ρ * μ' / 8) ^ k * c₀ * ∑ i : Fin 3, v i := by
          simp only [← mul_assoc, ← Finset.mul_sum]
      _ = (1 - α * ρ * μ' / 8) ^ k * c₀ := by rw [hv_sum, mul_one]
  have hmerit_rate : ∀ k : ℕ, meritFunc γ (globalObj f) (netAvg (st k).x) - fStar ≤
      (1 - α * ρ * μ' / 8) ^ k * (μ' * ρ ^ 2 * δ ^ 2 / 8) := fun k ↦ by
    have h2 := (hpow_rate k 2).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hv_le_one 2) hc₀_nn) (pow_nonneg hrate_nn k))
    simp only [localLinearState_two] at h2
    exact le_of_mul_le_mul_left (h2.trans_eq (by dsimp only [c₀]; ring)) hn_pos
  have hinf_rate : ∀ k : ℕ, Metric.infDist (netAvg (st k).x) S ^ 2 ≤
      (1 - α * ρ * μ' / 8) ^ k * (δ ^ 2 / 2) := fun k ↦ by
    have hqg := meritFunc_qg_on_safetyRegion hsm hpl hbasin hε0.le hε34 hlam hγ
      ⟨safetyRegion_mono (by linarith) (hinv k).1.1, (hinv k).1.2⟩
    have hm := hmerit_rate k
    have hid : (μ' * ρ ^ 2 / 4) * ((1 - α * ρ * μ' / 8) ^ k * (δ ^ 2 / 2)) =
        (1 - α * ρ * μ' / 8) ^ k * (μ' * ρ ^ 2 * δ ^ 2 / 8) := by ring
    exact (mul_le_mul_iff_right₀ (by positivity : 0 < μ' * ρ ^ 2 / 4)).mp (by linarith)
  exact ⟨fun k ↦ (hinv k).1, fun k ↦ (hinv k).2, hstep_all, hpow_perron, hpow_rate,
    hsum_rate, hmerit_rate, hinf_rate⟩

/-- Local linear convergence of `drfgtIter` obtaining the normalized positive Perron eigenvector
directly from `exists_perronEigenvector_localLinearMatrix` (`thm:distributed_convergence`). -/
theorem drfgtIter_localLinear_convergence_of_init {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {γ L G lam ε α μ δ fStar : ℝ}
    {S : Set (Matrix (Fin d) (Fin r) ℝ)} {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hnet : IsConnectedMixingNetwork G_net W) (hsm : HasSmoothLocalObjectives L G ε f)
    (hhess : HasLocallyLipschitzHessian (globalObj f))
    (hpl : HasLocalRiemannianPL μ δ fStar S (globalObj f))
    (hbasin : HasLocalBasinMinOn δ fStar S (globalObj f)) (hε0 : 0 < ε) (hε34 : ε < 3 / 4)
    (hlam : 0 < lam) (hγ : gammaLowerBound L lam ε (globalObj f) ≤ γ) (hδ1 : δ ≤ 1)
    (hα0 : 0 < α)
    (hα_safe : α ≤ safeStepSize n (mixingSecondSingularValue W) G lam ε (combinedLip L γ lam ε f))
    (hα_lin : α ≤ localLinearStepBound (mixingSecondSingularValue W) (combinedLip L γ lam ε f)
      (meritRho γ lam ε)
      (plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε)
      (meritGradRatio (combinedLip L γ lam ε f) lam ε))
    {x₀ : Matrix (Fin d) (Fin r) ℝ}
    (hx₀ : x₀ ∈ safetyRegion d r (ε / 2) ∩ Metric.cthickening δ S)
    (hξ₀ : ∀ v : Fin 3 → ℝ, (∀ i : Fin 3, 0 < v i) → (∑ i : Fin 3, v i = 1) →
      localLinearMatrix (mixingSecondSingularValue W) α (combinedLip L γ lam ε f)
          (meritRho γ lam ε)
          (plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε)
          (meritGradRatio (combinedLip L γ lam ε f) lam ε) *ᵥ v =
        Matrix.perronRoot (localLinearMatrix (mixingSecondSingularValue W) α
          (combinedLip L γ lam ε f) (meritRho γ lam ε)
          (plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε)
          (meritGradRatio (combinedLip L γ lam ε f) lam ε)) • v →
      ∀ i : Fin 3, localLinearState γ (combinedLip L γ lam ε f) fStar f
          (drfgtIter W α lam f x₀ 0) i ≤
        ((n : ℝ) *
          plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε *
          meritRho γ lam ε ^ 2 * δ ^ 2 / 8) * v i) :
    let Lp := combinedLip L γ lam ε f; let ρ := meritRho γ lam ε
    let μ' := plMeritFactor μ Lp (gradLipBound L ε (globalObj f)) lam ε
    let M := localLinearMatrix (mixingSecondSingularValue W) α Lp ρ μ' (meritGradRatio Lp lam ε)
    let st := drfgtIter W α lam f x₀
    (∀ k : ℕ, netAvg (st k).x ∈ safetyRegion d r (ε / 2) ∩ Metric.cthickening δ S) ∧
    (∀ k : ℕ, ∀ i : Fin 3,
      localLinearState γ Lp fStar f (st (k + 1)) i ≤
        (M *ᵥ localLinearState γ Lp fStar f (st k)) i) ∧
    (∀ k : ℕ, ∑ i : Fin 3, localLinearState γ Lp fStar f (st k) i ≤
      (Matrix.perronRoot M) ^ k * ((n : ℝ) * μ' * ρ ^ 2 * δ ^ 2 / 8)) ∧
    (∀ k : ℕ, ∑ i : Fin 3, localLinearState γ Lp fStar f (st k) i ≤
      (1 - α * ρ * μ' / 8) ^ k * ((n : ℝ) * μ' * ρ ^ 2 * δ ^ 2 / 8)) ∧
    (∀ k : ℕ, meritFunc γ (globalObj f) (netAvg (st k).x) - fStar ≤
      (1 - α * ρ * μ' / 8) ^ k * (μ' * ρ ^ 2 * δ ^ 2 / 8)) ∧
    (∀ k : ℕ, Metric.infDist (netAvg (st k).x) S ^ 2 ≤
      (1 - α * ρ * μ' / 8) ^ k * (δ ^ 2 / 2)) := by
  intro Lp ρ μ' M st
  obtain ⟨hσ0, hσ1, hLp_pos, hρ_pos, hμ'_pos, _, hα_gap⟩ :=
    localLinear_params_pos hnet hsm hpl hε0 hε34 hlam hγ hα_lin
  obtain ⟨v, hv_pos, hv_sum, hv_eig⟩ :=
    exists_perronEigenvector_localLinearMatrix hσ0 hσ1 hα0 hLp_pos hρ_pos hμ'_pos _ hα_gap
  obtain ⟨h1, _, h3, h4, _, h6, h7, h8⟩ :=
    drfgtIter_localLinear_convergence hnet hsm hhess hpl hbasin hε0 hε34 hlam hγ hδ1 hα0
      hα_safe hα_lin hx₀ hv_pos hv_sum hv_eig (hξ₀ v hv_pos hv_sum hv_eig)
  refine ⟨h1, h3, fun k ↦ ?_, h6, h7, h8⟩
  calc ∑ i : Fin 3, localLinearState γ Lp fStar f (st k) i
      ≤ ∑ i : Fin 3, (Matrix.perronRoot M) ^ k * (((n : ℝ) * μ' * ρ ^ 2 * δ ^ 2 / 8) * v i) :=
        Finset.sum_le_sum fun i _ ↦ h4 k i
    _ = (Matrix.perronRoot M) ^ k * ((n : ℝ) * μ' * ρ ^ 2 * δ ^ 2 / 8) * ∑ i : Fin 3, v i := by
        simp only [← mul_assoc, ← Finset.mul_sum]
    _ = (Matrix.perronRoot M) ^ k * ((n : ℝ) * μ' * ρ ^ 2 * δ ^ 2 / 8) := by
        rw [hv_sum, mul_one]

/-- Index-shifted local linear convergence for the warm-started Algorithm 1 register trajectory
`drfgtWarmIter` at steps `k + 1` (`thm:distributed_convergence`). -/
theorem drfgtWarmIter_localLinear_convergence {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {γ L G lam ε α μ δ fStar : ℝ}
    {S : Set (Matrix (Fin d) (Fin r) ℝ)} {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hnet : IsConnectedMixingNetwork G_net W) (hsm : HasSmoothLocalObjectives L G ε f)
    (hhess : HasLocallyLipschitzHessian (globalObj f))
    (hpl : HasLocalRiemannianPL μ δ fStar S (globalObj f))
    (hbasin : HasLocalBasinMinOn δ fStar S (globalObj f)) (hε0 : 0 < ε) (hε34 : ε < 3 / 4)
    (hlam : 0 < lam) (hγ : gammaLowerBound L lam ε (globalObj f) ≤ γ) (hδ1 : δ ≤ 1)
    (hα0 : 0 < α)
    (hα_safe : α ≤ safeStepSize n (mixingSecondSingularValue W) G lam ε (combinedLip L γ lam ε f))
    (hα_lin : α ≤ localLinearStepBound (mixingSecondSingularValue W) (combinedLip L γ lam ε f)
      (meritRho γ lam ε)
      (plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε)
      (meritGradRatio (combinedLip L γ lam ε f) lam ε))
    {x₀ : Matrix (Fin d) (Fin r) ℝ}
    (hx₀ : x₀ ∈ safetyRegion d r (ε / 2) ∩ Metric.cthickening δ S)
    {v : Fin 3 → ℝ} (hv_pos : ∀ i : Fin 3, 0 < v i) (hv_sum : ∑ i : Fin 3, v i = 1)
    (hv_eig : localLinearMatrix (mixingSecondSingularValue W) α (combinedLip L γ lam ε f)
        (meritRho γ lam ε)
        (plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε)
        (meritGradRatio (combinedLip L γ lam ε f) lam ε) *ᵥ v =
      Matrix.perronRoot (localLinearMatrix (mixingSecondSingularValue W) α
        (combinedLip L γ lam ε f) (meritRho γ lam ε)
        (plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε)
        (meritGradRatio (combinedLip L γ lam ε f) lam ε)) • v)
    (hξ₁ : ∀ i : Fin 3, localLinearState γ (combinedLip L γ lam ε f) fStar f
        (drfgtWarmIter W α lam f x₀ 1).toState i ≤
      ((n : ℝ) * plMeritFactor μ (combinedLip L γ lam ε f) (gradLipBound L ε (globalObj f)) lam ε *
        meritRho γ lam ε ^ 2 * δ ^ 2 / 8) * v i) :
    let wt := drfgtWarmIter W α lam f x₀
    let Lp := combinedLip L γ lam ε f; let ρ := meritRho γ lam ε
    let μ' := plMeritFactor μ Lp (gradLipBound L ε (globalObj f)) lam ε
    let M := localLinearMatrix (mixingSecondSingularValue W) α Lp ρ μ' (meritGradRatio Lp lam ε)
    (∀ k : ℕ, netAvg (wt (k + 1)).x ∈ safetyRegion d r (ε / 2) ∩ Metric.cthickening δ S) ∧
    (∀ k : ℕ, ∀ i : Fin 3,
      localLinearState γ Lp fStar f (wt (k + 1)).toState i ≤
        ((n : ℝ) * μ' * ρ ^ 2 * δ ^ 2 / 8) * v i) ∧
    (∀ k : ℕ, ∀ i : Fin 3,
      localLinearState γ Lp fStar f (wt (k + 2)).toState i ≤
        (M *ᵥ localLinearState γ Lp fStar f (wt (k + 1)).toState) i) ∧
    (∀ k : ℕ, ∀ i : Fin 3,
      localLinearState γ Lp fStar f (wt (k + 1)).toState i ≤
        (Matrix.perronRoot M) ^ k * (((n : ℝ) * μ' * ρ ^ 2 * δ ^ 2 / 8) * v i)) ∧
    (∀ k : ℕ, ∀ i : Fin 3,
      localLinearState γ Lp fStar f (wt (k + 1)).toState i ≤
        (1 - α * ρ * μ' / 8) ^ k * (((n : ℝ) * μ' * ρ ^ 2 * δ ^ 2 / 8) * v i)) ∧
    (∀ k : ℕ, ∑ i : Fin 3, localLinearState γ Lp fStar f (wt (k + 1)).toState i ≤
      (1 - α * ρ * μ' / 8) ^ k * ((n : ℝ) * μ' * ρ ^ 2 * δ ^ 2 / 8)) ∧
    (∀ k : ℕ, meritFunc γ (globalObj f) (netAvg (wt (k + 1)).x) - fStar ≤
      (1 - α * ρ * μ' / 8) ^ k * (μ' * ρ ^ 2 * δ ^ 2 / 8)) ∧
    (∀ k : ℕ, Metric.infDist (netAvg (wt (k + 1)).x) S ^ 2 ≤
      (1 - α * ρ * μ' / 8) ^ k * (δ ^ 2 / 2)) := by
  intro wt Lp ρ μ' M
  have hW := ((isConnectedMixingNetwork_def G_net W).mp hnet).2.2.1
  have hto := drfgtWarmIter_succ_toState_eq_drfgtIter hW α lam f x₀
  have hx_eq : ∀ k : ℕ, (wt (k + 1)).x = (drfgtIter W α lam f x₀ k).x := fun k ↦ by
    rw [← DRFGTWarmState.toState_x, hto k]
  rw [hto 0] at hξ₁
  have h := drfgtIter_localLinear_convergence hnet hsm hhess hpl hbasin hε0 hε34 hlam hγ hδ1 hα0
    hα_safe hα_lin hx₀ hv_pos hv_sum hv_eig hξ₁
  simpa only [wt, hto, hx_eq] using h

end Papers.arxiv_2405_11590

end

end
