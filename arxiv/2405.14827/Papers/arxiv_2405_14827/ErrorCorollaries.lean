module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshu Wen, Matthew J. Zahr, "An augmented
   Lagrangian trust-region method with inexact gradient evaluations to accelerate constrained
   optimization problems using model hyperreduction", arXiv:2405.14827 (arXiv:2405.14827v1),
   https://arxiv.org/abs/2405.14827. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14827.ErrorEstimates
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# EQP Tolerance-Based Error Corollaries (Corollaries 1.1–1.3)

Formalization of Corollaries 1.1–1.3 (`cor:qoi_errbnd`, `cor:qoi_grad_errbnd`, `cor:both_errbnd`)
from Section 3.3 (`hyperreduction.tex` lines 485–553) and Appendix B (`appendix_B.tex` lines
120–215) of Wen & Zahr (`arXiv:2405.14827v1`).

## Main declarations

- `Papers.arxiv_2405_14827.cor_qoi_errbnd`
- `Papers.arxiv_2405_14827.cor_qoi_grad_errbnd_explicit`
- `Papers.arxiv_2405_14827.cor_qoi_grad_errbnd_repaired`
- `Papers.arxiv_2405_14827.cor_both_errbnd_repaired`

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2405_14827

noncomputable section

open Finset Set
open ContinuousLinearMap (fst snd)
open scoped InnerProductSpace Matrix RealInnerProductSpace Topology

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### Private local bridge helpers -/

private lemma romAugLag_eq (P : ParametricHDM) {n : ℕ} (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
    (y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) :
    romAugLag P Phi y μ θ τ = augLag P (matToCLM Phi y) μ θ τ := by rw [romAugLag_def]

private lemma eqpAugLag_eq (P : ParametricHDM) {n : ℕ} (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
    (y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc)) (τ : ℝ) :
    eqpAugLag P Phi y μ ρ θ τ =
      eqpAugLagLagrangian P Phi y μ ρ θ + (τ / 2) * ‖eqpSideConstraint P Phi y μ ρ‖ ^ 2 := by
  rw [eqpAugLag_def]

private lemma eqpAugLagLagrangian_eq (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne))
    (θ : E(P.Nc)) :
    eqpAugLagLagrangian P Phi y μ ρ θ =
      eqpQoi P Phi y μ ρ - ⟪θ, eqpSideConstraint P Phi y μ ρ⟫_ℝ := by
  rw [eqpAugLagLagrangian_def]

private lemma isInvertible_adjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E} (hA : A.IsInvertible) :
    (A.adjoint).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := A.inverse.adjoint) ?_ ?_
  · rw [← ContinuousLinearMap.adjoint_comp, hA.inverse_comp_self]
    exact ContinuousLinearMap.adjoint_id
  · rw [← ContinuousLinearMap.adjoint_comp, hA.self_comp_inverse]
    exact ContinuousLinearMap.adjoint_id

private lemma contDiffOn_prod_partial {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : E × F → G} {U : Set E} {D : Set F} (hU : IsOpen U) (hD : IsOpen D)
    (hΦ : ContDiffOn ℝ 1 Φ (U ×ˢ D)) {x : E} {y : F} (hx : x ∈ U) (hy : y ∈ D) :
    DifferentiableAt ℝ (fun v ↦ Φ (v, y)) x ∧ DifferentiableAt ℝ (fun ν ↦ Φ (x, ν)) y ∧
      HasFDerivAt Φ
        ((fderiv ℝ (fun v ↦ Φ (v, y)) x).comp (fst ℝ E F) +
          (fderiv ℝ (fun ν ↦ Φ (x, ν)) y).comp (snd ℝ E F)) (x, y) := by
  have hAt : ContDiffAt ℝ 1 Φ (x, y) :=
    (hΦ (x, y) ⟨hx, hy⟩).contDiffAt ((hU.prod hD).mem_nhds ⟨hx, hy⟩)
  have hDiff : DifferentiableAt ℝ Φ (x, y) := hAt.differentiableAt one_ne_zero
  set DF := fderiv ℝ Φ (x, y)
  have hDF : HasFDerivAt Φ DF (x, y) := hDiff.hasFDerivAt
  have hxF : HasFDerivAt (fun v ↦ Φ (v, y)) (DF.comp ((ContinuousLinearMap.id ℝ E).prod 0)) x :=
    hDF.comp (f := fun v ↦ (v, y)) x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))
  have hyF : HasFDerivAt (fun ν ↦ Φ (x, ν)) (DF.comp ((0 : F →L[ℝ] E).prod (.id ℝ F))) y :=
    hDF.comp (f := fun ν ↦ (x, ν)) y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
  refine ⟨hxF.differentiableAt, hyF.differentiableAt, hDF.congr_fderiv ?_⟩
  rw [hxF.fderiv, hyF.fderiv]
  refine ContinuousLinearMap.ext fun h ↦ ?_
  have hdec : h = ((h.1, (0 : F)) + ((0 : E), h.2)) := by ext <;> simp
  conv_lhs => rw [hdec, map_add]
  simp

private lemma qoi_diff_of_auglag_diff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {J L : X → ℝ} {C : X → Y} {θ : Y} {τ : ℝ}
    {x : X} (hL_eq : ∀ w, L w = (J w - ⟪θ, C w⟫_ℝ) + (τ / 2) * ‖C w‖ ^ 2)
    (hL : DifferentiableAt ℝ L x) (hC : DifferentiableAt ℝ C x) :
    DifferentiableAt ℝ J x := by
  have hJ_eq : J = fun w ↦ L w + ⟪θ, C w⟫_ℝ - (τ / 2) * ‖C w‖ ^ 2 :=
    funext fun w ↦ by rw [hL_eq w]; ring
  rw [hJ_eq]
  exact (hL.add ((innerSL ℝ θ).differentiableAt.comp x hC)).sub
    ((HasFDerivAt.norm_sq hC.hasFDerivAt).const_mul (τ / 2)).differentiableAt

/-! ### Corollaries 1.1–1.3 (`hyperreduction.tex` Section 3.3, Appendix B) -/

/-- **Corollary 1.1 (`eqn:eqp:qoi_errbnd2`)**: EQP objective error bound in terms of the LP
tolerances `δ.δrp`, `δ.δlq`, and `δ.δc`, with exact coefficient `1` on `δ.δlq`. -/
theorem cor_qoi_errbnd (P : ParametricHDM) {n : ℕ} (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
    (Rcal : Set E(P.Ne)) (Ucal : Set E(P.Nu)) (Ycal : Set E(n)) (θ : E(P.Nc)) (τ : ℝ)
    (hτ : 0 < τ) (Xi : Set E(P.Nμ)) (hXi_sub : Xi ⊆ P.Dcal)
    (uStar : E(P.Nμ) → E(P.Nu)) (yHatStar : E(P.Nμ) → E(n))
    (yTildeStar : E(P.Ne) → E(P.Nμ) → E(n))
    (hUcal_open : IsOpen Ucal) (hUcal_conv : Convex ℝ Ucal)
    (hYcal_open : IsOpen Ycal) (hYcal_conv : Convex ℝ Ycal)
    (hAH : HdmRegularity P Ucal θ τ uStar)
    (hAR : EqpRegularity P Phi Rcal Ycal θ τ yTildeStar)
    (hyHat_sol : IsUniqueRomPrimalSol P Phi yHatStar)
    (huStar_mem : ∀ μ ∈ P.Dcal, uStar μ ∈ Ucal)
    (hyHat_mem : ∀ μ ∈ Xi, yHatStar μ ∈ Ycal)
    (hyTilde_mem : ∀ ρ ∈ Rcal, ∀ μ ∈ P.Dcal, yTildeStar ρ μ ∈ Ycal)
    {δ : EqpTolerances} {ρ : E(P.Ne)} (hρ_Rcal : ρ ∈ Rcal)
    (hρ_feas : ρ ∈ eqpPrimalResSet P Phi Xi yHatStar δ.δrp ∩
      eqpLagQoiSet P Phi Xi yHatStar θ δ.δlq ∩
      eqpConstraintSet P Phi Xi yHatStar τ δ.δc) :
    ∃ c₂ > 0, ∃ c₃ > 0, ∀ μ ∈ Xi, uStar μ ∈ romBasisRange Phi →
      |reducedAugLag P uStar μ θ τ - eqpReducedAugLag P Phi (yTildeStar ρ) μ ρ θ τ| ≤
        c₂ * δ.δrp + δ.δlq + τ * c₃ * δ.δc := by
  have hARρ := (eqpRegularity_iff P Phi Rcal Ycal θ τ yTildeStar).mp hAR ρ hρ_Rcal
  obtain ⟨Lℓ, hLℓ⟩ := hAH.l_lip
  obtain ⟨MD, _, hD⟩ := hAH.D_inv_bounded
  obtain ⟨ζ1, _, _, hζ1, _, _, hcb⟩ := hAH.c_bounded
  obtain ⟨LℓT, hLℓT⟩ := hARρ.l_lip
  obtain ⟨MDT, _, hDT⟩ := hARρ.D_inv_bounded
  obtain ⟨ζ1T, _, _, hζ1T, _, _, hcbT⟩ := hARρ.c_bounded
  refine ⟨((LℓT : ℝ) * MDT + 1) * Real.sqrt n + 1, by positivity,
    (ζ1 + ζ1T) * Real.sqrt P.Nc / (2 * τ) + 1, by positivity, fun μ hμX hu_ran ↦ ?_⟩
  have hμ : μ ∈ P.Dcal := hXi_sub hμX
  obtain ⟨y₀, hy₀⟩ := (mem_romBasisRange_iff Phi (uStar μ)).mp hu_ran
  have hyHat_sol' := (isUniqueRomPrimalSol_iff P Phi).mp hyHat_sol
  have huStar_sol' := (isUniquePrimalSol_iff P).mp hAH.unique_sol_bounded.1
  have hyTilde_sol' :=
    (isUniqueEqpPrimalSol_iff P Phi ρ (yTildeStar ρ)).mp hARρ.unique_sol_bounded.1
  have hyHat_eq : y₀ = yHatStar μ := (hyHat_sol' μ hμ).2 y₀
    (by rw [romResidual_def, hy₀, (huStar_sol' μ hμ).1, map_zero])
  have hPhi_eq : matToCLM Phi (yHatStar μ) = uStar μ := by rw [← hyHat_eq, hy₀]
  have hPhi_mem : matToCLM Phi (yHatStar μ) ∈ Ucal := by rw [hPhi_eq]; exact huStar_mem μ hμ
  obtain ⟨hD_inv, hD_bnd⟩ := hD (uStar μ) (huStar_mem μ hμ) _ hPhi_mem μ hμ
  obtain ⟨hDT_inv, hDT_bnd⟩ := hDT (yTildeStar ρ μ) (hyTilde_mem ρ hρ_Rcal μ hμ) (yHatStar μ)
    (hyHat_mem μ hμX) μ hμ
  have hqoi := the_qoi_errbnd_at P Phi ρ hUcal_open hUcal_conv hYcal_open hYcal_conv
    hAH.r_contDiff hARρ.r_contDiff hμ (huStar_mem μ hμ) hPhi_mem (hyHat_mem μ hμX)
    (hyTilde_mem ρ hρ_Rcal μ hμ) (hLℓ μ hμ) (hLℓT μ hμ)
    (huStar_sol' μ hμ).1 (hyTilde_sol' μ hμ).1
    hD_inv hD_bnd hDT_inv hDT_bnd
  have hres0 : residual P (matToCLM Phi (yHatStar μ)) μ = 0 := by
    rw [hPhi_eq]; exact (huStar_sol' μ hμ).1
  rcases hρ_feas with ⟨⟨h_rp, h_lq⟩, h_c⟩
  have h_rpμ := (mem_eqpPrimalResSet_iff P Phi Xi yHatStar).mp h_rp μ hμX
  have h_lqμ := (mem_eqpLagQoiSet_iff P Phi Xi yHatStar).mp h_lq μ hμX
  have h_cμ := (mem_eqpConstraintSet_iff P Phi Xi yHatStar).mp h_c μ hμX
  have hδrp_nn : 0 ≤ δ.δrp := (linfVecNorm_nonneg _).trans h_rpμ
  have hδc_nn : 0 ≤ δ.δc :=
    (mul_nonneg ((linfVecNorm_nonneg _).trans h_cμ) hτ.le).trans_eq (div_mul_cancel₀ _ hτ.ne')
  have heqp_res : ‖eqpResidual P Phi (yHatStar μ) μ ρ‖ ≤ Real.sqrt n * δ.δrp := by
    rw [← norm_neg, ← zero_sub (eqpResidual P Phi (yHatStar μ) μ ρ), ← (hyHat_sol' μ hμ).1]
    exact (norm_le_sqrt_mul_linfVecNorm _).trans
      (mul_le_mul_of_nonneg_left h_rpμ (Real.sqrt_nonneg n))
  set cHat := romSideConstraint P Phi (yHatStar μ) μ
  set cTilde := eqpSideConstraint P Phi (yHatStar μ) μ ρ
  have hcHat_bnd : ‖cHat‖ ≤ ζ1 := by
    dsimp only [cHat]
    rw [romSideConstraint_def, hPhi_eq]; exact (hcb (uStar μ) (huStar_mem μ hμ) μ hμ).1
  have hcTilde_bnd : ‖cTilde‖ ≤ ζ1T := (hcbT (yHatStar μ) (hyHat_mem μ hμX) μ hμ).1
  have hc_diff : ‖cHat - cTilde‖ ≤ Real.sqrt P.Nc * (δ.δc / τ) :=
    (norm_le_sqrt_mul_linfVecNorm _).trans (mul_le_mul_of_nonneg_left h_cμ (Real.sqrt_nonneg _))
  have hl_diff : |romAugLag P Phi (yHatStar μ) μ θ τ -
      eqpAugLag P Phi (yHatStar μ) μ ρ θ τ| ≤
      δ.δlq + τ * ((ζ1 + ζ1T) * Real.sqrt P.Nc / (2 * τ) + 1) * δ.δc := by
    have hsq : ‖cHat‖ ^ 2 - ‖cTilde‖ ^ 2 = (‖cHat‖ - ‖cTilde‖) * (‖cHat‖ + ‖cTilde‖) := by ring
    have heq : romAugLag P Phi (yHatStar μ) μ θ τ - eqpAugLag P Phi (yHatStar μ) μ ρ θ τ =
        (romAugLagLagrangian P Phi (yHatStar μ) μ θ -
          eqpAugLagLagrangian P Phi (yHatStar μ) μ ρ θ) +
          (τ / 2) * (‖cHat‖ ^ 2 - ‖cTilde‖ ^ 2) := by
      rw [← eqpAugLag_allOnes, eqpAugLag_eq, eqpAugLagLagrangian_allOnes, eqpSideConstraint_allOnes,
        eqpAugLag_eq]; ring
    have hpen : |(τ / 2) * (‖cHat‖ ^ 2 - ‖cTilde‖ ^ 2)| ≤
        (ζ1 + ζ1T) * Real.sqrt P.Nc / 2 * δ.δc := by
      rw [abs_mul, abs_of_pos (half_pos hτ), hsq, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      calc (τ / 2) * (|‖cHat‖ - ‖cTilde‖| * (‖cHat‖ + ‖cTilde‖))
          ≤ (τ / 2) * (‖cHat - cTilde‖ * (ζ1 + ζ1T)) := by
            gcongr; exact abs_norm_sub_norm_le cHat cTilde
        _ ≤ (τ / 2) * ((Real.sqrt P.Nc * (δ.δc / τ)) * (ζ1 + ζ1T)) := by gcongr
        _ = (ζ1 + ζ1T) * Real.sqrt P.Nc / 2 * δ.δc := by field_simp [hτ.ne']
    have hτ_eq : τ * ((ζ1 + ζ1T) * Real.sqrt P.Nc / (2 * τ) + 1) =
        (ζ1 + ζ1T) * Real.sqrt P.Nc / 2 + τ := by field_simp [hτ.ne']
    rw [heq]
    have htri := abs_add_le (romAugLagLagrangian P Phi (yHatStar μ) μ θ -
      eqpAugLagLagrangian P Phi (yHatStar μ) μ ρ θ) ((τ / 2) * (‖cHat‖ ^ 2 - ‖cTilde‖ ^ 2))
    rw [hτ_eq]
    have h0τc : 0 ≤ τ * δ.δc := mul_nonneg hτ.le hδc_nn
    linarith
  have hrp_bnd : ((LℓT : ℝ) * MDT + 1) * ‖eqpResidual P Phi (yHatStar μ) μ ρ‖ ≤
      (((LℓT : ℝ) * MDT + 1) * Real.sqrt n + 1) * δ.δrp := by
    have hle := mul_le_mul_of_nonneg_left heqp_res (by positivity : 0 ≤ (LℓT : ℝ) * MDT + 1)
    linarith
  rw [hres0, norm_zero, mul_zero, zero_add] at hqoi
  linarith

/-- **Corollary 1.2 (`eqn:eqp:qoi_grad_errbnd2`), explicit-constant repaired form**:
gradient error bound in terms of the EQP tolerances `δ`, with dimensional factor `Real.sqrt P.Nμ`
on `δ.δlga` and explicit constants depending on the EQP regularity/inverse/constraint bounds. -/
theorem cor_qoi_grad_errbnd_explicit (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (ρ : E(P.Ne)) (Ucal : Set E(P.Nu)) (Ycal : Set E(n))
    (θ : E(P.Nc)) (τ : ℝ) (hτ : 0 < τ) (Xi : Set E(P.Nμ)) (hXi_sub : Xi ⊆ P.Dcal)
    (uStar : E(P.Nμ) → E(P.Nu)) (yHatStar lamHatStar yTildeStar : E(P.Nμ) → E(n))
    (hUcal_open : IsOpen Ucal) (hUcal_conv : Convex ℝ Ucal)
    (hYcal_open : IsOpen Ycal) (hYcal_conv : Convex ℝ Ycal) (hDcal_open : IsOpen P.Dcal)
    (hAH : HdmRegularity P Ucal θ τ uStar) (hB_hdm : HdmParamDerivBounded P Ucal)
    {ζ1 ζ2 ζ3 : ℝ} (hcb : ∀ u ∈ Ucal, ∀ μ ∈ P.Dcal, ‖sideConstraint P u μ‖ ≤ ζ1 ∧
      ‖fderiv ℝ (fun v ↦ sideConstraint P v μ) u‖ ≤ ζ2 ∧
      ‖fderiv ℝ (fun ν ↦ sideConstraint P u ν) μ‖ ≤ ζ3)
    (hζ2 : 0 ≤ ζ2)
    {LℓT LryT LlyT LrmuT LlmuT : NNReal} {MDT MrmuT ζ1T : ℝ}
    (hrT_cd : ContDiffOn ℝ 1 (fun p : E(n) × E(P.Nμ) ↦ eqpResidual P Phi p.1 p.2 ρ)
      (Ycal ×ˢ P.Dcal))
    (hlT_cd : ContDiffOn ℝ 1 (fun p : E(n) × E(P.Nμ) ↦ eqpAugLag P Phi p.1 p.2 ρ θ τ)
      (Ycal ×ˢ P.Dcal))
    (hcT_cd : ContDiffOn ℝ 1 (fun p : E(n) × E(P.Nμ) ↦ eqpSideConstraint P Phi p.1 p.2 ρ)
      (Ycal ×ˢ P.Dcal))
    (hLℓT : ∀ μ ∈ P.Dcal, LipschitzOnWith LℓT (fun y ↦ eqpAugLag P Phi y μ ρ θ τ) Ycal)
    (hLryT : ∀ μ ∈ P.Dcal,
      LipschitzOnWith LryT (fun y ↦ fderiv ℝ (fun w ↦ eqpResidual P Phi w μ ρ) y) Ycal)
    (hLlyT : ∀ μ ∈ P.Dcal,
      LipschitzOnWith LlyT (fun y ↦ fderiv ℝ (fun w ↦ eqpAugLag P Phi w μ ρ θ τ) y) Ycal)
    (hLrmuT : ∀ μ ∈ P.Dcal,
      LipschitzOnWith LrmuT (fun y ↦ fderiv ℝ (fun ν ↦ eqpResidual P Phi y ν ρ) μ) Ycal)
    (hLlmuT : ∀ μ ∈ P.Dcal,
      LipschitzOnWith LlmuT (fun y ↦ fderiv ℝ (fun ν ↦ eqpAugLag P Phi y ν ρ θ τ) μ) Ycal)
    (hcbT : ∀ y ∈ Ycal, ∀ μ ∈ P.Dcal, ‖eqpSideConstraint P Phi y μ ρ‖ ≤ ζ1T)
    (hζ1T : 0 ≤ ζ1T) (hMDT : 0 ≤ MDT)
    (hDT : ∀ y₁ ∈ Ycal, ∀ y₂ ∈ Ycal, ∀ μ ∈ P.Dcal,
      (eqpJacobianAvg P Phi y₁ y₂ μ ρ).IsInvertible ∧
        ‖(eqpJacobianAvg P Phi y₁ y₂ μ ρ).inverse‖ ≤ MDT)
    (hyTilde_sol : IsUniqueEqpPrimalSol P Phi ρ yTildeStar)
    (hMrmuT : ∀ y ∈ Ycal, ∀ μ ∈ P.Dcal, ‖fderiv ℝ (fun ν ↦ eqpResidual P Phi y ν ρ) μ‖ ≤ MrmuT)
    (hMrmuT_nn : 0 ≤ MrmuT) (hyHat_sol : IsUniqueRomPrimalSol P Phi yHatStar)
    (hrom_inv : ∀ μ ∈ Xi,
      ((fderiv ℝ (fun w ↦ romResidual P Phi w μ) (yHatStar μ)).adjoint).IsInvertible)
    (hlamHat : ∀ μ ∈ Xi, romAdjointResidual P Phi (lamHatStar μ) (yHatStar μ) μ θ τ = 0)
    (huStar_mem : ∀ μ ∈ P.Dcal, uStar μ ∈ Ucal)
    (hyHat_mem : ∀ μ ∈ Xi, yHatStar μ ∈ Ycal)
    (hyTilde_mem : ∀ μ ∈ P.Dcal, yTildeStar μ ∈ Ycal)
    {δ : EqpTolerances}
    (hρ_feas : ρ ∈ eqpPrimalResSet P Phi Xi yHatStar δ.δrp ∩
      eqpLagAdjResSet P Phi Xi yHatStar lamHatStar θ δ.δlra ∩
      eqpLagGradSet P Phi Xi yHatStar lamHatStar θ δ.δlga ∩
      eqpConstraintSet P Phi Xi yHatStar τ δ.δc ∩
      eqpDcdmuSet P Phi Xi yHatStar τ δ.δdcμ ∩
      eqpDcdySet P Phi Xi yHatStar τ δ.δdcy) :
    let k3 := MDT * ((LrmuT : ℝ) * (MDT * LℓT) + LlmuT) +
      MrmuT * (MDT ^ 2 * ((LryT : ℝ) * (MDT * LℓT) + LlyT)) + 1
    let k4 := MrmuT * MDT + 1
    ∀ μ ∈ Xi, uStar μ ∈ romBasisRange Phi →
      adjointSolOfInvertible P (uStar μ) μ θ τ ∈ romBasisRange Phi →
      ‖gradient (fun ν ↦ reducedAugLag P uStar ν θ τ) μ -
          gradient (fun ν ↦ eqpReducedAugLag P Phi yTildeStar ν ρ θ τ) μ‖ ≤
        (k3 * Real.sqrt n + 1) * δ.δrp + (k4 * Real.sqrt n + 1) * δ.δlra +
          Real.sqrt P.Nμ * δ.δlga +
          ((k4 * (ζ2 * ‖matToCLM Phi‖ * Real.sqrt P.Nc) + ζ3 * Real.sqrt P.Nc) / τ + 1) *
            τ * δ.δc +
          (k4 * (Real.sqrt P.Nc * ζ1T) / τ + 1) * τ * δ.δdcy +
          (ζ1T * Real.sqrt P.Nc / τ + 1) * τ * δ.δdcμ := by
  intro k3 k4 μ hμX hu_ran hlam_ran
  have hμ : μ ∈ P.Dcal := hXi_sub hμX
  have huStar_diff : DifferentiableOn ℝ uStar P.Dcal :=
    hAH.differentiableOn_uStar hUcal_open hDcal_open huStar_mem
  have hyTilde_diff : DifferentiableOn ℝ yTildeStar P.Dcal :=
    differentiableOn_yTildeStar_of_eqp P Phi ρ hYcal_open hDcal_open hrT_cd
      (fun ν hν ↦ (hDT (yTildeStar ν) (hyTilde_mem ν hν) (yTildeStar ν)
        (hyTilde_mem ν hν) ν hν).1)
      hyTilde_sol hyTilde_mem
  obtain ⟨Lℓ, hLℓ⟩ := hAH.l_lip
  obtain ⟨Lru, hLru⟩ := hAH.r_du_lip
  obtain ⟨Llu, hLlu⟩ := hAH.l_du_lip
  obtain ⟨Lrmu, hLrmu⟩ := hAH.r_dmu_lip
  obtain ⟨Llmu, hLlmu⟩ := hAH.l_dmu_lip
  obtain ⟨MD, hMD, hD⟩ := hAH.D_inv_bounded
  obtain ⟨Mrmu, _, hMrmu⟩ := (hdmParamDerivBounded_iff P Ucal).mp hB_hdm
  obtain ⟨y₀, hy₀⟩ := (mem_romBasisRange_iff Phi (uStar μ)).mp hu_ran
  have hyHat_sol' := (isUniqueRomPrimalSol_iff P Phi).mp hyHat_sol
  have huStar_sol' := (isUniquePrimalSol_iff P).mp hAH.unique_sol_bounded.1
  have hyTilde_sol' := (isUniqueEqpPrimalSol_iff P Phi ρ yTildeStar).mp hyTilde_sol
  have hyHat_eq : y₀ = yHatStar μ := (hyHat_sol' μ hμ).2 y₀
    (by rw [romResidual_def, hy₀, (huStar_sol' μ hμ).1, map_zero])
  have hPhi_eq : matToCLM Phi (yHatStar μ) = uStar μ := by rw [← hyHat_eq, hy₀]
  have hPhi_mem : matToCLM Phi (yHatStar μ) ∈ Ucal := by rw [hPhi_eq]; exact huStar_mem μ hμ
  have hD1 := hD (uStar μ) (huStar_mem μ hμ) (uStar μ) (huStar_mem μ hμ) μ hμ
  have hD1_adj : ((fderiv ℝ (fun v ↦ residual P v μ) (uStar μ)).adjoint).IsInvertible := by
    have h1 := hD1.1; rw [hdmJacobianAvg_self] at h1; exact isInvertible_adjoint h1
  set lamStar := adjointSolOfInvertible P (uStar μ) μ θ τ
  have hadj_hdm : adjointResidual P lamStar (uStar μ) μ θ τ = 0 :=
    (adjointResidual_eq_zero_iff_of_isInvertible P hD1_adj lamStar).mpr rfl
  obtain ⟨z₀, hz₀⟩ := (mem_romBasisRange_iff Phi lamStar).mp hlam_ran
  have hr_at := contDiffOn_prod_partial hUcal_open hDcal_open hAH.r_contDiff (huStar_mem μ hμ) hμ
  have hl_at := contDiffOn_prod_partial hUcal_open hDcal_open hAH.l_contDiff (huStar_mem μ hμ) hμ
  have hc_at := contDiffOn_prod_partial hUcal_open hDcal_open hAH.c_contDiff (huStar_mem μ hμ) hμ
  have hrom_adj₀ : romAdjointResidual P Phi z₀ (yHatStar μ) μ θ τ = 0 := by
    rw [romAdjointResidual_eq_proj P Phi z₀ (yHatStar μ) μ θ τ
      (by rw [hPhi_eq]; exact hr_at.1) (by rw [hPhi_eq]; exact hl_at.1), hz₀, hPhi_eq, hadj_hdm,
      map_zero]
  have hz₀_eq := (romAdjointResidual_eq_zero_iff_of_isInvertible P Phi (hrom_inv μ hμX) z₀).mp
    hrom_adj₀
  have hlamHat_eq := (romAdjointResidual_eq_zero_iff_of_isInvertible P Phi (hrom_inv μ hμX)
    (lamHatStar μ)).mp (hlamHat μ hμX)
  have hPhi_lam_eq : matToCLM Phi (lamHatStar μ) = lamStar := by
    rw [hlamHat_eq, ← hz₀_eq, hz₀]
  have hgrad := the_qoi_grad_errbnd_at P Phi ρ lamHatStar hUcal_open hUcal_conv hYcal_open
    hYcal_conv hDcal_open hAH.r_contDiff hAH.l_contDiff (hLℓ μ hμ) (hLru μ hμ) (hLlu μ hμ)
    (hLrmu μ hμ) (hLlmu μ hμ) hMD (hD (uStar μ) (huStar_mem μ hμ) _ hPhi_mem μ hμ) hD1
    (hD _ hPhi_mem _ hPhi_mem μ hμ) (hMrmu _ hPhi_mem μ hμ) hrT_cd hlT_cd (hLℓT μ hμ)
    (hLryT μ hμ) (hLlyT μ hμ) (hLrmuT μ hμ) (hLlmuT μ hμ) hMDT
    (hDT (yTildeStar μ) (hyTilde_mem μ hμ) _ (hyHat_mem μ hμX) μ hμ)
    (hDT (yTildeStar μ) (hyTilde_mem μ hμ) (yTildeStar μ) (hyTilde_mem μ hμ) μ hμ)
    (hDT (yHatStar μ) (hyHat_mem μ hμX) (yHatStar μ) (hyHat_mem μ hμX) μ hμ)
    (hMrmuT _ (hyHat_mem μ hμX) μ hμ) hμ
    (huStar_diff.differentiableAt (hDcal_open.mem_nhds hμ))
    (hyTilde_diff.differentiableAt (hDcal_open.mem_nhds hμ))
    (huStar_mem μ hμ) hPhi_mem (hyHat_mem μ hμX) (hyTilde_mem μ hμ)
    (fun ν hν ↦ (huStar_sol' ν hν).1) (fun ν hν ↦ (hyTilde_sol' ν hν).1)
  have hres_zero : residual P (matToCLM Phi (yHatStar μ)) μ = 0 := by
    rw [hPhi_eq]; exact (huStar_sol' μ hμ).1
  have hadj_zero : adjointResidual P (matToCLM Phi (lamHatStar μ))
      (matToCLM Phi (yHatStar μ)) μ θ τ = 0 := by rw [hPhi_lam_eq, hPhi_eq]; exact hadj_hdm
  rw [hres_zero, hadj_zero, norm_zero, mul_zero, mul_zero, zero_add, zero_add] at hgrad
  rcases hρ_feas with ⟨⟨⟨⟨⟨h_rp, h_lra⟩, h_lga⟩, h_c⟩, h_dcμ⟩, h_dcy⟩
  have h_rpμ := (mem_eqpPrimalResSet_iff P Phi Xi yHatStar).mp h_rp μ hμX
  have h_lraμ := (mem_eqpLagAdjResSet_iff P Phi Xi yHatStar).mp h_lra μ hμX
  have h_lgaμ := (mem_eqpLagGradSet_iff P Phi Xi yHatStar).mp h_lga μ hμX
  have h_cμ := (mem_eqpConstraintSet_iff P Phi Xi yHatStar).mp h_c μ hμX
  have h_dcμ_μ := (mem_eqpDcdmuSet_iff P Phi Xi yHatStar).mp h_dcμ μ hμX
  have h_dcy_μ := (mem_eqpDcdySet_iff P Phi Xi yHatStar).mp h_dcy μ hμX
  have hδrp_nn : 0 ≤ δ.δrp := (linfVecNorm_nonneg _).trans h_rpμ
  have hδlra_nn : 0 ≤ δ.δlra := (linfVecNorm_nonneg _).trans h_lraμ
  have hδc_nn : 0 ≤ δ.δc :=
    (mul_nonneg ((linfVecNorm_nonneg _).trans h_cμ) hτ.le).trans_eq (div_mul_cancel₀ _ hτ.ne')
  have hδdcy_nn : 0 ≤ δ.δdcy :=
    (mul_nonneg ((linfMapNorm_nonneg _).trans h_dcy_μ) hτ.le).trans_eq (div_mul_cancel₀ _ hτ.ne')
  have hδdcμ_nn : 0 ≤ δ.δdcμ :=
    (mul_nonneg ((linfMapNorm_nonneg _).trans h_dcμ_μ) hτ.le).trans_eq (div_mul_cancel₀ _ hτ.ne')
  have heqp_res : ‖eqpResidual P Phi (yHatStar μ) μ ρ‖ ≤ Real.sqrt n * δ.δrp := by
    rw [← norm_neg, ← zero_sub (eqpResidual P Phi (yHatStar μ) μ ρ), ← (hyHat_sol' μ hμ).1]
    exact (norm_le_sqrt_mul_linfVecNorm _).trans
      (mul_le_mul_of_nonneg_left h_rpμ (Real.sqrt_nonneg _))
  set cHat := romSideConstraint P Phi (yHatStar μ) μ
  set cTilde := eqpSideConstraint P Phi (yHatStar μ) μ ρ
  set dcHat_y := fderiv ℝ (fun w ↦ romSideConstraint P Phi w μ) (yHatStar μ)
  set dcTilde_y := fderiv ℝ (fun w ↦ eqpSideConstraint P Phi w μ ρ) (yHatStar μ)
  set dcHat_mu := fderiv ℝ (fun ν ↦ romSideConstraint P Phi (yHatStar μ) ν) μ
  set dcTilde_mu := fderiv ℝ (fun ν ↦ eqpSideConstraint P Phi (yHatStar μ) ν ρ) μ
  have hcTilde_bnd : ‖cTilde‖ ≤ ζ1T := hcbT (yHatStar μ) (hyHat_mem μ hμX) μ hμ
  have hc_diff : ‖cHat - cTilde‖ ≤ Real.sqrt P.Nc * (δ.δc / τ) :=
    (norm_le_sqrt_mul_linfVecNorm _).trans (mul_le_mul_of_nonneg_left h_cμ (Real.sqrt_nonneg _))
  have hdc_y_diff : ‖dcHat_y - dcTilde_y‖ ≤ Real.sqrt P.Nc * (δ.δdcy / τ) :=
    (norm_le_sqrt_mul_linfMapNorm _).trans (mul_le_mul_of_nonneg_left h_dcy_μ (Real.sqrt_nonneg _))
  have hdc_mu_diff : ‖dcHat_mu - dcTilde_mu‖ ≤ Real.sqrt P.Nc * (δ.δdcμ / τ) :=
    (norm_le_sqrt_mul_linfMapNorm _).trans (mul_le_mul_of_nonneg_left h_dcμ_μ (Real.sqrt_nonneg _))
  have hdiff_c : DifferentiableAt ℝ (fun v ↦ sideConstraint P v μ) (matToCLM Phi (yHatStar μ)) := by
    rw [hPhi_eq]; exact hc_at.1
  have hrom_c_w_eq : (fun w ↦ romSideConstraint P Phi w μ) =
      fun w ↦ sideConstraint P (matToCLM Phi w) μ :=
    funext fun w ↦ romSideConstraint_def P Phi w μ
  have hdcHat_y_bnd : ‖dcHat_y‖ ≤ ζ2 * ‖matToCLM Phi‖ := by
    have hfd := hdiff_c.hasFDerivAt.comp (yHatStar μ) (matToCLM Phi).hasFDerivAt
    have hcomp : dcHat_y = (fderiv ℝ (fun v ↦ sideConstraint P v μ) (uStar μ)).comp
        (matToCLM Phi) := by
      dsimp only [dcHat_y]
      rw [hrom_c_w_eq, ← hPhi_eq]; exact hfd.fderiv
    rw [hcomp]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hcb (uStar μ) (huStar_mem μ hμ) μ hμ).2.1 (norm_nonneg _))
  have hrom_c_mu_eq : (fun ν ↦ romSideConstraint P Phi (yHatStar μ) ν) =
      fun ν ↦ sideConstraint P (uStar μ) ν :=
    funext fun ν ↦ by rw [romSideConstraint_def, hPhi_eq]
  have hdcHat_mu_bnd : ‖dcHat_mu‖ ≤ ζ3 := by
    change ‖fderiv ℝ (fun ν ↦ romSideConstraint P Phi (yHatStar μ) ν) μ‖ ≤ ζ3
    rw [hrom_c_mu_eq]; exact (hcb (uStar μ) (huStar_mem μ hμ) μ hμ).2.2
  have hrom_c_y : DifferentiableAt ℝ (fun w ↦ romSideConstraint P Phi w μ) (yHatStar μ) := by
    rw [hrom_c_w_eq]
    exact hdiff_c.comp (yHatStar μ) (matToCLM Phi).differentiableAt
  have hrom_c_mu : DifferentiableAt ℝ (fun ν ↦ romSideConstraint P Phi (yHatStar μ) ν) μ := by
    rw [hrom_c_mu_eq]; exact hc_at.2.1
  have hrom_al_mu : DifferentiableAt ℝ (fun ν ↦ romAugLag P Phi (yHatStar μ) ν θ τ) μ := by
    rw [show (fun ν ↦ romAugLag P Phi (yHatStar μ) ν θ τ) = fun ν ↦ augLag P (uStar μ) ν θ τ from
      funext fun ν ↦ by rw [romAugLag_eq, hPhi_eq]]
    exact hl_at.2.1
  have hrom_al_y : DifferentiableAt ℝ (fun w ↦ romAugLag P Phi w μ θ τ) (yHatStar μ) := by
    rw [show (fun w ↦ romAugLag P Phi w μ θ τ) = fun w ↦ augLag P (matToCLM Phi w) μ θ τ from
      funext fun w ↦ romAugLag_eq P Phi w μ θ τ]
    exact (by rw [hPhi_eq]; exact hl_at.1 :
      DifferentiableAt ℝ (fun v ↦ augLag P v μ θ τ) (matToCLM Phi (yHatStar μ))).comp
      (yHatStar μ) (matToCLM Phi).differentiableAt
  have hrom_j_y := qoi_diff_of_auglag_diff (J := fun w ↦ romQoi P Phi w μ)
    (L := fun w ↦ romAugLag P Phi w μ θ τ) (C := fun w ↦ romSideConstraint P Phi w μ)
    (θ := θ) (τ := τ) (fun w ↦ by rw [romQoi_def, romAugLag_eq, augLag_def,
      augLagLagrangian_def, romSideConstraint_def]) hrom_al_y hrom_c_y
  have hrom_j_mu := qoi_diff_of_auglag_diff (J := fun ν ↦ romQoi P Phi (yHatStar μ) ν)
    (L := fun ν ↦ romAugLag P Phi (yHatStar μ) ν θ τ)
    (C := fun ν ↦ romSideConstraint P Phi (yHatStar μ) ν) (θ := θ) (τ := τ)
    (fun ν ↦ by rw [romQoi_def, romAugLag_eq, augLag_def, augLagLagrangian_def,
      romSideConstraint_def]) hrom_al_mu hrom_c_mu
  have hcT_at := contDiffOn_prod_partial hYcal_open hDcal_open hcT_cd (hyHat_mem μ hμX) hμ
  have hlT_at := contDiffOn_prod_partial hYcal_open hDcal_open hlT_cd (hyHat_mem μ hμX) hμ
  have heqp_j_y := qoi_diff_of_auglag_diff (J := fun w ↦ eqpQoi P Phi w μ ρ)
    (L := fun w ↦ eqpAugLag P Phi w μ ρ θ τ) (C := fun w ↦ eqpSideConstraint P Phi w μ ρ)
    (θ := θ) (τ := τ) (fun w ↦ by rw [eqpAugLag_eq, eqpAugLagLagrangian_eq])
    hlT_at.1 hcT_at.1
  have heqp_j_mu := qoi_diff_of_auglag_diff (J := fun ν ↦ eqpQoi P Phi (yHatStar μ) ν ρ)
    (L := fun ν ↦ eqpAugLag P Phi (yHatStar μ) ν ρ θ τ)
    (C := fun ν ↦ eqpSideConstraint P Phi (yHatStar μ) ν ρ) (θ := θ) (τ := τ)
    (fun ν ↦ by rw [eqpAugLag_eq, eqpAugLagLagrangian_eq]) hlT_at.2.1 hcT_at.2.1
  have heqp_adj : ‖eqpAdjointResidual P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ τ‖ ≤
      Real.sqrt n * δ.δlra + (Real.sqrt P.Nc * ζ1T) * δ.δdcy +
        (ζ2 * ‖matToCLM Phi‖ * Real.sqrt P.Nc) * δ.δc := by
    have hsplit : eqpAdjointResidual P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ τ =
        -(romAdjointLagrangian P Phi (lamHatStar μ) (yHatStar μ) μ θ -
            eqpAdjointLagrangian P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ) +
          τ • ((dcHat_y - dcTilde_y).adjoint cTilde + dcHat_y.adjoint (cHat - cTilde)) := by
      have h0 := (romAdjointResidual_eq_regroup P Phi _ _ μ θ τ hrom_j_y hrom_c_y).symm.trans
        (hlamHat μ hμX)
      rw [eqpAdjointResidual_eq_regroup P Phi _ _ μ ρ θ τ heqp_j_y hcT_at.1]
      rw [show eqpAdjointLagrangian P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ -
            τ • (fderiv ℝ (fun w ↦ eqpSideConstraint P Phi w μ ρ) (yHatStar μ)).adjoint
              (eqpSideConstraint P Phi (yHatStar μ) μ ρ) =
          (eqpAdjointLagrangian P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ -
            τ • (fderiv ℝ (fun w ↦ eqpSideConstraint P Phi w μ ρ) (yHatStar μ)).adjoint
              (eqpSideConstraint P Phi (yHatStar μ) μ ρ)) -
          (romAdjointLagrangian P Phi (lamHatStar μ) (yHatStar μ) μ θ -
            τ • (fderiv ℝ (fun w ↦ romSideConstraint P Phi w μ) (yHatStar μ)).adjoint
              (romSideConstraint P Phi (yHatStar μ) μ)) by rw [h0, sub_zero]]
      simp only [dcHat_y, dcTilde_y, cHat, cTilde, map_sub, sub_apply]
      module
    have h1 := (norm_le_sqrt_mul_linfVecNorm _).trans (mul_le_mul_of_nonneg_left h_lraμ
      (Real.sqrt_nonneg _))
    have h2 : ‖(dcHat_y - dcTilde_y).adjoint cTilde‖ ≤ Real.sqrt P.Nc * (δ.δdcy / τ) * ζ1T := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]
      exact mul_le_mul hdc_y_diff hcTilde_bnd (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hδdcy_nn hτ.le))
    have h3 : ‖dcHat_y.adjoint (cHat - cTilde)‖ ≤
        ζ2 * ‖matToCLM Phi‖ * (Real.sqrt P.Nc * (δ.δc / τ)) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]
      exact mul_le_mul hdcHat_y_bnd hc_diff (norm_nonneg _) (mul_nonneg hζ2 (norm_nonneg _))
    rw [hsplit]
    calc ‖-(romAdjointLagrangian P Phi (lamHatStar μ) (yHatStar μ) μ θ -
            eqpAdjointLagrangian P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ) +
          τ • ((dcHat_y - dcTilde_y).adjoint cTilde + dcHat_y.adjoint (cHat - cTilde))‖
        ≤ ‖romAdjointLagrangian P Phi (lamHatStar μ) (yHatStar μ) μ θ -
            eqpAdjointLagrangian P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ‖ +
          τ * (‖(dcHat_y - dcTilde_y).adjoint cTilde‖ + ‖dcHat_y.adjoint (cHat - cTilde)‖) := by
          refine (norm_add_le _ _).trans (add_le_add (by rw [norm_neg]) ?_)
          rw [norm_smul, Real.norm_of_nonneg hτ.le]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hτ.le
      _ ≤ Real.sqrt n * δ.δlra + τ * (Real.sqrt P.Nc * (δ.δdcy / τ) * ζ1T +
            ζ2 * ‖matToCLM Phi‖ * (Real.sqrt P.Nc * (δ.δc / τ))) := by gcongr
      _ = _ := by field_simp [hτ.ne']; ring
  have hgrad_rec : ‖romGradReconstruct P Phi (lamHatStar μ) (yHatStar μ) μ θ τ -
      eqpGradReconstruct P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ τ‖ ≤
      Real.sqrt P.Nμ * δ.δlga + (ζ3 * Real.sqrt P.Nc) * δ.δc + (ζ1T * Real.sqrt P.Nc) * δ.δdcμ := by
    have hsplit : romGradReconstruct P Phi (lamHatStar μ) (yHatStar μ) μ θ τ -
        eqpGradReconstruct P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ τ =
        (romGradReconstructLagrangian P Phi (lamHatStar μ) (yHatStar μ) μ θ -
          eqpGradReconstructLagrangian P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ) +
          τ • ((innerSL ℝ (cHat - cTilde)).comp dcHat_mu +
            (innerSL ℝ cTilde).comp (dcHat_mu - dcTilde_mu)) := by
      rw [romGradReconstruct_eq_regroup P Phi _ _ μ θ τ hrom_j_mu hrom_c_mu,
        eqpGradReconstruct_eq_regroup P Phi _ _ μ ρ θ τ heqp_j_mu hcT_at.2.1]
      ext v; simp; ring
    have h1 : ‖romGradReconstructLagrangian P Phi (lamHatStar μ) (yHatStar μ) μ θ -
        eqpGradReconstructLagrangian P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ‖ ≤
        Real.sqrt P.Nμ * δ.δlga := by
      rw [← (InnerProductSpace.toDual ℝ E(P.Nμ)).symm.norm_map]
      exact (norm_le_sqrt_mul_linfVecNorm _).trans
        (mul_le_mul_of_nonneg_left h_lgaμ (Real.sqrt_nonneg _))
    have hnorm_isl : ∀ w : E(P.Nc), ‖innerSL ℝ w‖ = ‖w‖ := fun w ↦ by
      rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ E(P.Nc)) w]; rfl
    have h2 : ‖(innerSL ℝ (cHat - cTilde)).comp dcHat_mu‖ ≤
        Real.sqrt P.Nc * (δ.δc / τ) * ζ3 := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_; rw [hnorm_isl]
      exact mul_le_mul hc_diff hdcHat_mu_bnd (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hδc_nn hτ.le))
    have h3 : ‖(innerSL ℝ cTilde).comp (dcHat_mu - dcTilde_mu)‖ ≤
        ζ1T * (Real.sqrt P.Nc * (δ.δdcμ / τ)) := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_; rw [hnorm_isl]
      exact mul_le_mul hcTilde_bnd hdc_mu_diff (norm_nonneg _) hζ1T
    rw [hsplit]
    calc ‖(romGradReconstructLagrangian P Phi (lamHatStar μ) (yHatStar μ) μ θ -
            eqpGradReconstructLagrangian P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ) +
          τ • ((innerSL ℝ (cHat - cTilde)).comp dcHat_mu +
            (innerSL ℝ cTilde).comp (dcHat_mu - dcTilde_mu))‖
        ≤ ‖romGradReconstructLagrangian P Phi (lamHatStar μ) (yHatStar μ) μ θ -
            eqpGradReconstructLagrangian P Phi (lamHatStar μ) (yHatStar μ) μ ρ θ‖ +
          τ * (‖(innerSL ℝ (cHat - cTilde)).comp dcHat_mu‖ +
            ‖(innerSL ℝ cTilde).comp (dcHat_mu - dcTilde_mu)‖) := by
          refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [norm_smul, Real.norm_of_nonneg hτ.le]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hτ.le
      _ ≤ Real.sqrt P.Nμ * δ.δlga + τ * (Real.sqrt P.Nc * (δ.δc / τ) * ζ3 +
            ζ1T * (Real.sqrt P.Nc * (δ.δdcμ / τ))) := by gcongr
      _ = _ := by field_simp [hτ.ne']; ring
  have hk3_nn : 0 ≤ k3 := by positivity
  have hk4_nn : 0 ≤ k4 := by positivity
  have hcomb : ‖gradient (fun ν ↦ reducedAugLag P uStar ν θ τ) μ -
      gradient (fun ν ↦ eqpReducedAugLag P Phi yTildeStar ν ρ θ τ) μ‖ ≤
      (k3 * Real.sqrt n) * δ.δrp + (k4 * Real.sqrt n) * δ.δlra + Real.sqrt P.Nμ * δ.δlga +
        (k4 * (ζ2 * ‖matToCLM Phi‖ * Real.sqrt P.Nc) + ζ3 * Real.sqrt P.Nc) * δ.δc +
        (k4 * (Real.sqrt P.Nc * ζ1T)) * δ.δdcy + (ζ1T * Real.sqrt P.Nc) * δ.δdcμ := by
    have h0 := hgrad.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left heqp_res hk3_nn)
      (mul_le_mul_of_nonneg_left heqp_adj hk4_nn)) hgrad_rec)
    linarith
  have hτ_eq : ∀ K : ℝ, (K / τ + 1) * τ = K + τ := fun K ↦ by field_simp [hτ.ne']
  rw [hτ_eq, hτ_eq, hτ_eq]
  have h0c : 0 ≤ τ * δ.δc := mul_nonneg hτ.le hδc_nn
  have h0dcy : 0 ≤ τ * δ.δdcy := mul_nonneg hτ.le hδdcy_nn
  have h0dcμ : 0 ≤ τ * δ.δdcμ := mul_nonneg hτ.le hδdcμ_nn
  linarith

/-- **Corollary 1.2 (`eqn:eqp:qoi_grad_errbnd2`), repaired**: gradient error bound in terms of
the EQP tolerances `δ`, with dimensional factor `Real.sqrt P.Nμ` on `δ.δlga`. -/
theorem cor_qoi_grad_errbnd_repaired (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (Rcal : Set E(P.Ne)) (Ucal : Set E(P.Nu))
    (Ycal : Set E(n)) (θ : E(P.Nc)) (τ : ℝ) (hτ : 0 < τ) (Xi : Set E(P.Nμ))
    (hXi_sub : Xi ⊆ P.Dcal) (uStar : E(P.Nμ) → E(P.Nu))
    (yHatStar lamHatStar : E(P.Nμ) → E(n)) (yTildeStar : E(P.Ne) → E(P.Nμ) → E(n))
    (hUcal_open : IsOpen Ucal) (hUcal_conv : Convex ℝ Ucal)
    (hYcal_open : IsOpen Ycal) (hYcal_conv : Convex ℝ Ycal) (hDcal_open : IsOpen P.Dcal)
    (hAH : HdmRegularity P Ucal θ τ uStar) (hAR : EqpRegularity P Phi Rcal Ycal θ τ yTildeStar)
    (hB_hdm : HdmParamDerivBounded P Ucal)
    (hB_eqp : ∀ ρ ∈ Rcal, EqpParamDerivBounded P Phi Ycal ρ)
    (hyHat_sol : IsUniqueRomPrimalSol P Phi yHatStar) (hones : allOnesWeights P.Ne ∈ Rcal)
    (hlamHat : ∀ μ ∈ Xi, romAdjointResidual P Phi (lamHatStar μ) (yHatStar μ) μ θ τ = 0)
    (huStar_mem : ∀ μ ∈ P.Dcal, uStar μ ∈ Ucal) (hyHat_mem : ∀ μ ∈ Xi, yHatStar μ ∈ Ycal)
    (hyTilde_mem : ∀ ρ ∈ Rcal, ∀ μ ∈ P.Dcal, yTildeStar ρ μ ∈ Ycal)
    {δ : EqpTolerances} {ρ : E(P.Ne)} (hρ_Rcal : ρ ∈ Rcal)
    (hρ_feas : ρ ∈ eqpPrimalResSet P Phi Xi yHatStar δ.δrp ∩
      eqpLagAdjResSet P Phi Xi yHatStar lamHatStar θ δ.δlra ∩
      eqpLagGradSet P Phi Xi yHatStar lamHatStar θ δ.δlga ∩
      eqpConstraintSet P Phi Xi yHatStar τ δ.δc ∩
      eqpDcdmuSet P Phi Xi yHatStar τ δ.δdcμ ∩
      eqpDcdySet P Phi Xi yHatStar τ δ.δdcy) :
    ∃ c₃' > 0, ∃ c₄' > 0, ∃ c₅' > 0, ∃ c₆' > 0, ∃ c₇' > 0,
      ∀ μ ∈ Xi, uStar μ ∈ romBasisRange Phi →
        adjointSolOfInvertible P (uStar μ) μ θ τ ∈ romBasisRange Phi →
        ‖gradient (fun ν ↦ reducedAugLag P uStar ν θ τ) μ -
            gradient (fun ν ↦ eqpReducedAugLag P Phi (yTildeStar ρ) ν ρ θ τ) μ‖ ≤
          c₃' * δ.δrp + c₄' * δ.δlra + Real.sqrt P.Nμ * δ.δlga +
            c₅' * τ * δ.δc + c₆' * τ * δ.δdcy + c₇' * τ * δ.δdcμ := by
  have hARρ := (eqpRegularity_iff P Phi Rcal Ycal θ τ yTildeStar).mp hAR ρ hρ_Rcal
  obtain ⟨ζ1, ζ2, ζ3, _, hζ2, hζ3, hcb⟩ := hAH.c_bounded
  obtain ⟨LℓT, hLℓT⟩ := hARρ.l_lip
  obtain ⟨LryT, hLryT⟩ := hARρ.r_dy_lip
  obtain ⟨LlyT, hLlyT⟩ := hARρ.l_dy_lip
  obtain ⟨LrmuT, hLrmuT⟩ := hARρ.r_dmu_lip
  obtain ⟨LlmuT, hLlmuT⟩ := hARρ.l_dmu_lip
  obtain ⟨ζ1T, _, _, hζ1T, _, _, hcbT⟩ := hARρ.c_bounded
  obtain ⟨MDT, hMDT, hDT⟩ := hARρ.D_inv_bounded
  obtain ⟨MrmuT, hMrmuT_nn, hMrmuT⟩ := (eqpParamDerivBounded_iff P Phi Ycal ρ).mp (hB_eqp ρ hρ_Rcal)
  have hrom_inv : ∀ μ ∈ Xi,
      ((fderiv ℝ (fun w ↦ romResidual P Phi w μ) (yHatStar μ)).adjoint).IsInvertible :=
    fun μ hμX ↦ romAdjoint_isInvertible_of_eqpRegularity P Phi hAR hones (hyHat_mem μ hμX)
      (hXi_sub hμX)
  refine ⟨_, by positivity, _, by positivity, _, by positivity, _, by positivity, _, by positivity,
    cor_qoi_grad_errbnd_explicit P Phi ρ Ucal Ycal θ τ hτ Xi hXi_sub uStar yHatStar lamHatStar
      (yTildeStar ρ) hUcal_open hUcal_conv hYcal_open hYcal_conv hDcal_open hAH hB_hdm hcb hζ2
      hARρ.r_contDiff hARρ.l_contDiff hARρ.c_contDiff hLℓT hLryT hLlyT hLrmuT hLlmuT
      (fun y hy μ hμ ↦ (hcbT y hy μ hμ).1) hζ1T hMDT hDT hARρ.unique_sol_bounded.1
      hMrmuT hMrmuT_nn hyHat_sol hrom_inv hlamHat
      huStar_mem hyHat_mem (hyTilde_mem ρ hρ_Rcal) hρ_feas⟩

/-- **Corollary 1.3 (`cor:both_errbnd`), repaired**: simultaneous EQP objective and gradient
error bounds combining Corollaries 1.1 and 1.2. -/
theorem cor_both_errbnd_repaired (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (Rcal : Set E(P.Ne)) (Ucal : Set E(P.Nu))
    (Ycal : Set E(n)) (θ : E(P.Nc)) (τ : ℝ) (hτ : 0 < τ) (Xi : Set E(P.Nμ))
    (hXi_sub : Xi ⊆ P.Dcal) (uStar : E(P.Nμ) → E(P.Nu))
    (yHatStar lamHatStar : E(P.Nμ) → E(n)) (yTildeStar : E(P.Ne) → E(P.Nμ) → E(n))
    (hUcal_open : IsOpen Ucal) (hUcal_conv : Convex ℝ Ucal)
    (hYcal_open : IsOpen Ycal) (hYcal_conv : Convex ℝ Ycal) (hDcal_open : IsOpen P.Dcal)
    (hAH : HdmRegularity P Ucal θ τ uStar) (hAR : EqpRegularity P Phi Rcal Ycal θ τ yTildeStar)
    (hB_hdm : HdmParamDerivBounded P Ucal)
    (hB_eqp : ∀ ρ ∈ Rcal, EqpParamDerivBounded P Phi Ycal ρ)
    (hyHat_sol : IsUniqueRomPrimalSol P Phi yHatStar) (hones : allOnesWeights P.Ne ∈ Rcal)
    (hlamHat : ∀ μ ∈ Xi, romAdjointResidual P Phi (lamHatStar μ) (yHatStar μ) μ θ τ = 0)
    (huStar_mem : ∀ μ ∈ P.Dcal, uStar μ ∈ Ucal) (hyHat_mem : ∀ μ ∈ Xi, yHatStar μ ∈ Ycal)
    (hyTilde_mem : ∀ ρ ∈ Rcal, ∀ μ ∈ P.Dcal, yTildeStar ρ μ ∈ Ycal)
    {δ : EqpTolerances} {ρ : E(P.Ne)} (hρ_Rcal : ρ ∈ Rcal)
    (hρ_feas : ρ ∈ eqpPrimalResSet P Phi Xi yHatStar δ.δrp ∩
      eqpLagAdjResSet P Phi Xi yHatStar lamHatStar θ δ.δlra ∩
      eqpLagGradSet P Phi Xi yHatStar lamHatStar θ δ.δlga ∩
      eqpConstraintSet P Phi Xi yHatStar τ δ.δc ∩
      eqpDcdmuSet P Phi Xi yHatStar τ δ.δdcμ ∩
      eqpDcdySet P Phi Xi yHatStar τ δ.δdcy ∩
      eqpLagQoiSet P Phi Xi yHatStar θ δ.δlq) :
    (∃ c₂ > 0, ∃ c₃ > 0, ∀ μ ∈ Xi, uStar μ ∈ romBasisRange Phi →
      |reducedAugLag P uStar μ θ τ - eqpReducedAugLag P Phi (yTildeStar ρ) μ ρ θ τ| ≤
        c₂ * δ.δrp + δ.δlq + τ * c₃ * δ.δc) ∧
    (∃ c₃' > 0, ∃ c₄' > 0, ∃ c₅' > 0, ∃ c₆' > 0, ∃ c₇' > 0,
      ∀ μ ∈ Xi, uStar μ ∈ romBasisRange Phi →
        adjointSolOfInvertible P (uStar μ) μ θ τ ∈ romBasisRange Phi →
        ‖gradient (fun ν ↦ reducedAugLag P uStar ν θ τ) μ -
            gradient (fun ν ↦ eqpReducedAugLag P Phi (yTildeStar ρ) ν ρ θ τ) μ‖ ≤
          c₃' * δ.δrp + c₄' * δ.δlra + Real.sqrt P.Nμ * δ.δlga +
            c₅' * τ * δ.δc + c₆' * τ * δ.δdcy + c₇' * τ * δ.δdcμ) := by
  rcases hρ_feas with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  exact ⟨cor_qoi_errbnd P Phi Rcal Ucal Ycal θ τ hτ Xi hXi_sub uStar yHatStar yTildeStar
      hUcal_open hUcal_conv hYcal_open hYcal_conv hAH hAR hyHat_sol huStar_mem hyHat_mem
      hyTilde_mem hρ_Rcal ⟨⟨h1, h7⟩, h4⟩,
    cor_qoi_grad_errbnd_repaired P Phi Rcal Ucal Ycal θ τ hτ Xi hXi_sub uStar yHatStar lamHatStar
      yTildeStar hUcal_open hUcal_conv hYcal_open hYcal_conv hDcal_open hAH hAR hB_hdm hB_eqp
      hyHat_sol hones hlamHat huStar_mem hyHat_mem hyTilde_mem hρ_Rcal
      ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩⟩

end

end Papers.arxiv_2405_14827
