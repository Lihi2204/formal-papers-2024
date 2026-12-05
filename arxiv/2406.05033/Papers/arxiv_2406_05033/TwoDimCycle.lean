/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Si Yi Meng, Antonio Orvieto, Daniel Yiming
   Cao, Christopher De Sa, "Gradient Descent on Logistic Regression with Non-Separable Data and
   Large Step Sizes", arXiv:2406.05033 (v3), https://arxiv.org/abs/2406.05033v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05033.Errata
public import Papers.arxiv_2406_05033.Setup
public import Papers.arxiv_2406_05033.TwoDimAxis
public import Papers.arxiv_2406_05033.TwoDimPerturbed
public import Papers.arxiv_2406_05033.TwoDimStepSize

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.ProperSpace
import Papers.arxiv_2406_05033.CitedAnalysis
import Papers.arxiv_2406_05033.ToyDataset
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Two-Dimensional Perturbed GD Map and Cycle Construction (`thm:2d-convergence-to-cycle`)

Formalizes the two-dimensional stable gradient descent cycle construction across `γ ∈ (0, 1]`
under standard Lean axioms, building on `Papers.arxiv_2406_05033.TwoDimStepSize`:

* `perturbedGDMap2D`, `perturbedGDJacobian2D`, `perturbed_T_differentiable_2d`: regularity and
  spatial Jacobian of the perturbed gradient descent map on `twoDimOffKink p q`.
* `two_dim_convergence_to_cycle`: convergence to a cycle of period `k > 1` for all `γ ∈ (0, 1]`.

## Source correspondence & formalization notes

Read against `sections/higher-dimensions.tex`
(`arXiv:2406.05033v3`) and `sections/appendix/app-2d-proofs.tex`:
`\label{thm:2d-convergence-to-cycle}`, `\label{lemma:perturbed-T-differentiable-2d}`.
See `Papers.arxiv_2406_05033.Errata`, `Papers.arxiv_2406_05033.ErrataPerturbed`, and
`Papers/arxiv_2406_05033/README.md` (`## Formalization Notes`) for the tilted normal
`p = (s, -1)ᵀ` and exclusion of both kink hyperplanes.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2406_05033

/-! ### 4. Perturbed Gradient Descent Map and Spatial Jacobian -/

/-- Perturbed gradient descent update `T_ε(w) = w - η_ε • ∇ L_ε(w)` on `twoDimOffKink p q`
(written explicitly via `ellEps2D_du`). -/
def perturbedGDMap2D (ℓ : ℝ → ℝ) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (y : Fin n → ℝ) (p q : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ γ ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  w - perturbedStepSize2D ℓ x y p q c₁ c₂ γ ε •
    (gradient (classificationLoss ℓ x y) w +
      c₁ • (ellEps2D_du ℓ p ε w • p) + c₂ • (ellEps2D_du ℓ q ε w • q))

theorem perturbedGDMap2D_def (ℓ : ℝ → ℝ) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (y : Fin n → ℝ) (p q : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ γ ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    perturbedGDMap2D ℓ x y p q c₁ c₂ γ ε w = w - perturbedStepSize2D ℓ x y p q c₁ c₂ γ ε •
      (gradient (classificationLoss ℓ x y) w + c₁ • (ellEps2D_du ℓ p ε w • p) +
        c₂ • (ellEps2D_du ℓ q ε w • q)) := by rfl

theorem perturbedGDMap2D_apply (ℓ : ℝ → ℝ) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (y : Fin n → ℝ) (p q : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ γ ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    perturbedGDMap2D ℓ x y p q c₁ c₂ γ ε w = w - perturbedStepSize2D ℓ x y p q c₁ c₂ γ ε •
      (gradient (classificationLoss ℓ x y) w + c₁ • (ellEps2D_du ℓ p ε w • p) +
        c₂ • (ellEps2D_du ℓ q ε w • q)) := by rfl

theorem perturbedGDMap2D_eq_gdStep {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) (y : Fin n → ℝ)
    (p q : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ γ : ℝ) {ε : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (hr : (ε, w) ∈ twoDimOffKink p q) :
    perturbedGDMap2D ℓ x y p q c₁ c₂ γ ε w =
      gdStep (perturbedLoss2D ℓ x y p q c₁ c₂ ε) (perturbedStepSize2D ℓ x y p q c₁ c₂ γ ε) w := by
  rw [perturbedGDMap2D_apply, gdStep_apply, perturbedLoss2D_gradient_eq hℓ x y p q c₁ c₂ hr]

theorem perturbedGDMap2D_eq_gdStep_of_ne_zero {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) (y : Fin n → ℝ)
    (p q : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ γ : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (w : EuclideanSpace ℝ (Fin 2)) :
    perturbedGDMap2D ℓ x y p q c₁ c₂ γ ε w =
      gdStep (perturbedLoss2D ℓ x y p q c₁ c₂ ε) (perturbedStepSize2D ℓ x y p q c₁ c₂ γ ε) w :=
  perturbedGDMap2D_eq_gdStep hℓ x y p q c₁ c₂ γ
    ((mem_twoDimOffKink_iff p q _).2 ⟨fun h ↦ hε h.1, fun h ↦ hε h.1⟩)

/-- Spatial Fréchet derivative `D_w T_ε(w)` of `perturbedGDMap2D` on `twoDimOffKink p q`. -/
def perturbedGDJacobian2D (ℓ : ℝ → ℝ) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (y : Fin n → ℝ) (p q : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ γ ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
    perturbedStepSize2D ℓ x y p q c₁ c₂ γ ε •
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (symmHessianMatrix (classificationLoss ℓ x y) w) +
        c₁ • (ellEpsHessScale ℓ ε ⟪p, w⟫_ℝ • (innerSL ℝ p).smulRight p) +
        c₂ • (ellEpsHessScale ℓ ε ⟪q, w⟫_ℝ • (innerSL ℝ q).smulRight q))

theorem perturbedGDJacobian2D_def (ℓ : ℝ → ℝ) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (y : Fin n → ℝ) (p q : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ γ ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    perturbedGDJacobian2D ℓ x y p q c₁ c₂ γ ε w =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        perturbedStepSize2D ℓ x y p q c₁ c₂ γ ε •
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (symmHessianMatrix (classificationLoss ℓ x y) w) +
            c₁ • (ellEpsHessScale ℓ ε ⟪p, w⟫_ℝ • (innerSL ℝ p).smulRight p) +
            c₂ • (ellEpsHessScale ℓ ε ⟪q, w⟫_ℝ • (innerSL ℝ q).smulRight q)) := by rfl

theorem perturbedGDJacobian2D_apply (ℓ : ℝ → ℝ) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (y : Fin n → ℝ) (p q : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ γ ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    perturbedGDJacobian2D ℓ x y p q c₁ c₂ γ ε w =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        perturbedStepSize2D ℓ x y p q c₁ c₂ γ ε •
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (symmHessianMatrix (classificationLoss ℓ x y) w) +
            c₁ • (ellEpsHessScale ℓ ε ⟪p, w⟫_ℝ • (innerSL ℝ p).smulRight p) +
            c₂ • (ellEpsHessScale ℓ ε ⟪q, w⟫_ℝ • (innerSL ℝ q).smulRight q)) := by rfl

theorem perturbedGDJacobian2D_zero {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin 2)} {y : Fin n → ℝ}
    (hn : 0 < n) (hy : IsBinaryLabels y) (hx : IsFullRankFeatures x)
    {wstar : EuclideanSpace ℝ (Fin 2)} (hmin : IsMinOn (classificationLoss ℓ x y) Set.univ wstar)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : 0 < ⟪p, wstar⟫_ℝ) (hq : 0 < ⟪q, wstar⟫_ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (γ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    perturbedGDJacobian2D ℓ x y p q c₁ c₂ γ 0 w =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        (γ / maxHessianEig zero_lt_two (classificationLoss ℓ x y) wstar) •
          Matrix.toEuclideanCLM (𝕜 := ℝ) (symmHessianMatrix (classificationLoss ℓ x y) w) := by
  rw [perturbedGDJacobian2D_apply, perturbedStepSize2D_zero hℓ hn hy hx hmin hp hq hc₁ hc₂ γ,
    ellEpsHessScale_zero, ellEpsHessScale_zero, zero_smul, zero_smul, smul_zero, smul_zero,
    add_zero, add_zero]

private lemma ellEps2D_du_smul_zero_contDiffOn (ℓ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ ellEps2D_du ℓ p 0 w • p)
      {w | ⟪p, w⟫_ℝ ≠ 0} := fun w (hw : ⟪p, w⟫_ℝ ≠ 0) ↦ by
  rcases lt_or_gt_of_ne hw with hlt | hgt
  · refine ((contDiffAt_const (c := -p)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(isOpen_lt (innerSL ℝ p).continuous continuous_const).mem_nhds hlt] with
      u hu
    rw [ellEps2D_du_apply, ellEpsDerivW_zero,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by simpa using hu : ⟪p, u⟫_ℝ < 0) h), neg_one_smul]
  · refine ((contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 2)))).congr_of_eventuallyEq
      ?_).contDiffWithinAt
    filter_upwards [(isOpen_lt continuous_const (innerSL ℝ p).continuous).mem_nhds hgt] with
      u hu
    rw [ellEps2D_du_apply, ellEpsDerivW_zero,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.2 (by simpa using hu : 0 < ⟪p, u⟫_ℝ).le)),
      zero_smul]

/-- Regularity and spatial Jacobian of `perturbedGDMap2D` on `twoDimOffKink p q`
(`lemma:perturbed-T-differentiable-2d`, `app-2d-proofs.tex:508–529`, repaired off both kink
hyperplanes). -/
theorem perturbed_T_differentiable_2d {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin 2)} {y : Fin n → ℝ}
    (hn : 0 < n) (hy : IsBinaryLabels y) (hx : IsFullRankFeatures x)
    {wstar : EuclideanSpace ℝ (Fin 2)} (hmin : IsMinOn (classificationLoss ℓ x y) Set.univ wstar)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : 0 < ⟪p, wstar⟫_ℝ) (hq : 0 < ⟪q, wstar⟫_ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) {γ : ℝ} (hγ : 0 < γ)
    (hgap : symmHessianMatrix (classificationLoss ℓ x y) wstar 1 1 <
      symmHessianMatrix (classificationLoss ℓ x y) wstar 0 0) :
    ContinuousOn (fun r : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        perturbedGDMap2D ℓ x y p q c₁ c₂ γ r.1 r.2) (twoDimOffKink p q) ∧
      (∃ δ : ℝ, 0 < δ ∧
        ContDiffOn ℝ 1 (fun r : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          perturbedGDMap2D ℓ x y p q c₁ c₂ γ r.1 r.2) {r | r.1 ≠ 0 ∧ r.1 ∈ Metric.ball 0 δ}) ∧
      ContDiffOn ℝ 2 (perturbedGDMap2D ℓ x y p q c₁ c₂ γ 0)
        {w | ⟪p, w⟫_ℝ ≠ 0 ∧ ⟪q, w⟫_ℝ ≠ 0} ∧
      (∀ r ∈ twoDimOffKink p q,
        HasFDerivAt (fun w ↦ perturbedGDMap2D ℓ x y p q c₁ c₂ γ r.1 w)
          (perturbedGDJacobian2D ℓ x y p q c₁ c₂ γ r.1 r.2) r.2) ∧
      ContinuousOn (fun r : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        perturbedGDJacobian2D ℓ x y p q c₁ c₂ γ r.1 r.2) (twoDimOffKink p q) := by
  obtain ⟨_, _, hη_cont, _, ⟨δ, hδ_pos, hη_cd⟩, _⟩ :=
    perturbed_stepsize_2d hℓ hn hy hx hmin hp hq hc₁ hc₂ hγ hgap
  have hgrad_cd := classificationLoss_gradient_contDiff_two hℓ x y
  have hT_eq : (fun r : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      perturbedGDMap2D ℓ x y p q c₁ c₂ γ r.1 r.2) = fun r ↦
      r.2 - perturbedStepSize2D ℓ x y p q c₁ c₂ γ r.1 •
        (gradient (classificationLoss ℓ x y) r.2 +
          c₁ • (ellEps2D_du ℓ p r.1 r.2 • p) + c₂ • (ellEps2D_du ℓ q r.1 r.2 • q)) :=
    funext fun r ↦ perturbedGDMap2D_apply ℓ x y p q c₁ c₂ γ r.1 r.2
  refine ⟨?_, ⟨δ, hδ_pos, ?_⟩, ?_, fun r hr ↦ ?_, ?_⟩
  · rw [hT_eq, twoDimOffKink_def]
    exact continuousOn_snd.sub ((hη_cont.comp continuous_fst).continuousOn.smul
      (((hgrad_cd.continuous.comp continuous_snd).continuousOn.add
        (((ellEps2D_du_smul_contDiffOn hℓ p).continuousOn.mono inter_subset_left).const_smul
          c₁)).add (((ellEps2D_du_smul_contDiffOn hℓ q).continuousOn.mono
          inter_subset_right).const_smul c₂)))
  · rw [hT_eq]
    have hsubp : {r : ℝ × EuclideanSpace ℝ (Fin 2) | r.1 ≠ 0 ∧ r.1 ∈ Metric.ball 0 δ} ⊆
        {r | ¬ (r.1 = 0 ∧ ⟪p, r.2⟫_ℝ = 0)} := fun _ hr h ↦ hr.1 h.1
    have hsubq : {r : ℝ × EuclideanSpace ℝ (Fin 2) | r.1 ≠ 0 ∧ r.1 ∈ Metric.ball 0 δ} ⊆
        {r | ¬ (r.1 = 0 ∧ ⟪q, r.2⟫_ℝ = 0)} := fun _ hr h ↦ hr.1 h.1
    refine contDiffOn_snd.sub ((hη_cd.comp contDiffOn_fst
      (fun _ hr ↦ ⟨hr.2, hr.1⟩ : ∀ r ∈ {r : ℝ × EuclideanSpace ℝ (Fin 2) |
        r.1 ≠ 0 ∧ r.1 ∈ Metric.ball 0 δ}, r.1 ∈ Metric.ball 0 δ \ {0})).smul
      ((((hgrad_cd.of_le (by norm_num)).comp contDiff_snd).contDiffOn.add
        (((ellEps2D_du_smul_contDiffOn hℓ p).mono hsubp).const_smul c₁)).add
        (((ellEps2D_du_smul_contDiffOn hℓ q).mono hsubq).const_smul c₂)))
  · rw [show perturbedGDMap2D ℓ x y p q c₁ c₂ γ 0 = fun w ↦ w -
      perturbedStepSize2D ℓ x y p q c₁ c₂ γ 0 • (gradient (classificationLoss ℓ x y) w +
        c₁ • (ellEps2D_du ℓ p 0 w • p) + c₂ • (ellEps2D_du ℓ q 0 w • q)) from
      funext (perturbedGDMap2D_apply ℓ x y p q c₁ c₂ γ 0)]
    have hwp : {w : EuclideanSpace ℝ (Fin 2) | ⟪p, w⟫_ℝ ≠ 0 ∧ ⟪q, w⟫_ℝ ≠ 0} ⊆
        {w | ⟪p, w⟫_ℝ ≠ 0} := fun _ h ↦ h.1
    have hwq : {w : EuclideanSpace ℝ (Fin 2) | ⟪p, w⟫_ℝ ≠ 0 ∧ ⟪q, w⟫_ℝ ≠ 0} ⊆
        {w | ⟪q, w⟫_ℝ ≠ 0} := fun _ h ↦ h.2
    exact contDiffOn_id.sub (((hgrad_cd.contDiffOn.add
      (((ellEps2D_du_smul_zero_contDiffOn ℓ p).mono hwp).const_smul c₁)).add
      (((ellEps2D_du_smul_zero_contDiffOn ℓ q).mono hwq).const_smul c₂)).const_smul
        (perturbedStepSize2D ℓ x y p q c₁ c₂ γ 0))
  · rw [show (fun w ↦ perturbedGDMap2D ℓ x y p q c₁ c₂ γ r.1 w) = fun w ↦
      w - perturbedStepSize2D ℓ x y p q c₁ c₂ γ r.1 •
        (gradient (classificationLoss ℓ x y) w +
          c₁ • (ellEps2D_du ℓ p r.1 w • p) + c₂ • (ellEps2D_du ℓ q r.1 w • q)) from
      funext (perturbedGDMap2D_apply ℓ x y p q c₁ c₂ γ r.1), perturbedGDJacobian2D_apply]
    exact (hasFDerivAt_id r.2).fun_sub ((perturbedLoss2D_hasFDerivAt_gradient_rhs hℓ x y p q c₁ c₂
      hr).const_smul (perturbedStepSize2D ℓ x y p q c₁ c₂ γ r.1))
  · have hH_cont : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (symmHessianMatrix (classificationLoss ℓ x y) w)) := by
      rw [show (fun w ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
          (symmHessianMatrix (classificationLoss ℓ x y) w)) =
        fderiv ℝ (gradient (classificationLoss ℓ x y)) from funext fun w ↦
          symmHessianMatrix_toEuclideanCLM_eq_fderiv_gradient
            (classificationLoss_contDiff_two hℓ.contDiff_two x y).contDiffAt]
      exact (hgrad_cd.fderiv_right (m := (1 : ℕ)) (by norm_num)).continuous
    rw [show (fun r : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        perturbedGDJacobian2D ℓ x y p q c₁ c₂ γ r.1 r.2) = fun r ↦
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
          perturbedStepSize2D ℓ x y p q c₁ c₂ γ r.1 •
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (symmHessianMatrix (classificationLoss ℓ x y) r.2) +
              c₁ • (ellEpsHessScale ℓ r.1 ⟪p, r.2⟫_ℝ • (innerSL ℝ p).smulRight p) +
              c₂ • (ellEpsHessScale ℓ r.1 ⟪q, r.2⟫_ℝ • (innerSL ℝ q).smulRight q)) from
      funext fun r ↦ perturbedGDJacobian2D_apply ℓ x y p q c₁ c₂ γ r.1 r.2, twoDimOffKink_def]
    exact continuousOn_const.sub ((hη_cont.comp continuous_fst).continuousOn.smul
      (((hH_cont.comp continuous_snd).continuousOn.add
        (((ellEpsHessScale_continuousOn hℓ p).mono inter_subset_left).smul
          continuousOn_const |>.const_smul c₁)).add
        (((ellEpsHessScale_continuousOn hℓ q).mono inter_subset_right).smul
          continuousOn_const |>.const_smul c₂)))

/-! ### 5. Main Two-Dimensional Cycle Theorem (`thm:2d-convergence-to-cycle`) -/

private def iterJac2D (T : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (J : ℝ → EuclideanSpace ℝ (Fin 2) →
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) :
    ℕ → ℝ × EuclideanSpace ℝ (Fin 2) →
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
  | 0, _ => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  | m + 1, r => J r.1 ((T r.1)^[m] r.2) ∘L iterJac2D T J m r

private lemma exists_cycle_open_nhds_2d
    {T : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p q : EuclideanSpace ℝ (Fin 2)} (k : ℕ) {w₀ : EuclideanSpace ℝ (Fin 2)}
    (hT_cont : ContinuousOn (fun r : ℝ × EuclideanSpace ℝ (Fin 2) ↦ T r.1 r.2)
      (twoDimOffKink p q))
    (hoff : ∀ t : ℕ, t < k → (0, (T 0)^[t] w₀) ∈ twoDimOffKink p q) :
    ∃ U : Set (ℝ × EuclideanSpace ℝ (Fin 2)), IsOpen U ∧ (0, w₀) ∈ U ∧
      (∀ t < k, ∀ r ∈ U, (r.1, (T r.1)^[t] r.2) ∈ twoDimOffKink p q) ∧
      (∀ t ≤ k, ContinuousOn (fun r : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (T r.1)^[t] r.2) U) := by
  induction k with
  | zero =>
    refine ⟨Set.univ, isOpen_univ, mem_univ _, fun t ht ↦ (Nat.not_lt_zero t ht).elim,
      fun t ht ↦ ?_⟩
    simp only [Nat.le_zero.1 ht, Function.iterate_zero_apply]; exact continuousOn_snd
  | succ m ih =>
    obtain ⟨U, hU_open, hU_mem, hU_off, hU_cont⟩ := ih fun t ht ↦ hoff t (Nat.lt_succ_of_lt ht)
    let fm : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun r ↦ (T r.1)^[m] r.2
    have hfm_cont : ContinuousOn fm U := hU_cont m le_rfl
    let V : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := U ∩ (fun r ↦ (r.1, fm r)) ⁻¹' twoDimOffKink p q
    have hV_open : IsOpen V := by
      rw [isOpen_iff_mem_nhds]; intro r hr
      exact Filter.inter_mem (hU_open.mem_nhds hr.1)
        ((continuousAt_fst.prodMk (hfm_cont.continuousAt (hU_open.mem_nhds hr.1))).preimage_mem_nhds
          ((isOpen_twoDimOffKink p q).mem_nhds hr.2))
    refine ⟨V, hV_open, ⟨hU_mem, hoff m (Nat.lt_succ_self m)⟩, fun t ht r hr ↦ ?_, fun t ht ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht' | rfl
      · exact hU_off t ht' r hr.1
      · exact hr.2
    · rcases Nat.lt_or_eq_of_le ht with ht' | rfl
      · exact (hU_cont t (Nat.lt_succ_iff.1 ht')).mono Set.inter_subset_left
      · exact (hT_cont.comp (continuousOn_fst.prodMk (hfm_cont.mono Set.inter_subset_left))
          fun _ hr ↦ hr.2).congr fun r _ ↦ Function.iterate_succ_apply' (T r.1) m r.2

private lemma iterate_hasFDerivAt_2d
    {T : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {J : ℝ → EuclideanSpace ℝ (Fin 2) →
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)}
    (hstep : ∀ r ∈ twoDimOffKink p q, HasFDerivAt (fun w ↦ T r.1 w) (J r.1 r.2) r.2)
    (m : ℕ) {ε : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (hoff : ∀ t < m, (ε, (T ε)^[t] w) ∈ twoDimOffKink p q) :
    HasFDerivAt (fun u ↦ (T ε)^[m] u) (iterJac2D T J m (ε, w)) w := by
  induction m with
  | zero => exact hasFDerivAt_id w
  | succ s ih =>
    have houter := hstep (ε, (T ε)^[s] w) (hoff s (Nat.lt_succ_self s))
    rw [show (fun u ↦ (T ε)^[s + 1] u) = fun u ↦ T ε ((T ε)^[s] u) from
      funext fun u ↦ Function.iterate_succ_apply' (T ε) s u]
    exact houter.comp w (ih fun t ht ↦ hoff t (Nat.lt_succ_of_lt ht))

private lemma iterJac2D_continuousOn
    {T : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {J : ℝ → EuclideanSpace ℝ (Fin 2) →
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} {U : Set (ℝ × EuclideanSpace ℝ (Fin 2))}
    (hJ_cont : ContinuousOn (fun r : ℝ × EuclideanSpace ℝ (Fin 2) ↦ J r.1 r.2)
      (twoDimOffKink p q))
    (m : ℕ) (hoff : ∀ t < m, ∀ r ∈ U, (r.1, (T r.1)^[t] r.2) ∈ twoDimOffKink p q)
    (hU_cont : ∀ t ≤ m, ContinuousOn (fun r : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (T r.1)^[t] r.2) U) :
    ContinuousOn (iterJac2D T J m) U := by
  induction m with
  | zero => exact continuousOn_const
  | succ s ih =>
    have h1 : ContinuousOn (fun r : ℝ × EuclideanSpace ℝ (Fin 2) ↦ J r.1 ((T r.1)^[s] r.2)) U :=
      hJ_cont.comp (continuousOn_fst.prodMk (hU_cont s (Nat.le_succ s)))
        fun r hr ↦ hoff s (Nat.lt_succ_self s) r hr
    exact h1.clm_comp (ih (fun t ht ↦ hoff t (Nat.lt_succ_of_lt ht))
      fun t ht ↦ hU_cont t (ht.trans (Nat.le_succ s)))

private lemma iterJac2D_diagonal_fin2
    {T : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {J : ℝ → EuclideanSpace ℝ (Fin 2) →
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))}
    (m : ℕ) {r : ℝ × EuclideanSpace ℝ (Fin 2)} (a b : ℕ → ℝ)
    (hJ : ∀ t < m, J r.1 ((T r.1)^[t] r.2) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![a t, b t])) :
    iterJac2D T J m r = Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.diagonal ![∏ t ∈ Finset.range m, a t, ∏ t ∈ Finset.range m, b t]) := by
  induction m with
  | zero => ext v i; fin_cases i <;> simp [iterJac2D, Matrix.mulVec_diagonal]
  | succ s ih =>
    have hcomp (a₀ a₁ b₀ b₁ : ℝ) :
        Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![a₀, a₁]) ∘L
          Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![b₀, b₁]) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![a₀ * b₀, a₁ * b₁]) := by
      ext v i; fin_cases i <;> simp [Matrix.mulVec_diagonal, mul_assoc]
    change J r.1 ((T r.1)^[s] r.2) ∘L iterJac2D T J s r = _
    rw [hJ s (Nat.lt_succ_self s), ih (fun t ht ↦ hJ t (Nat.lt_succ_of_lt ht)), hcomp,
      Finset.prod_range_succ, Finset.prod_range_succ, mul_comm (a s), mul_comm (b s)]

private lemma opNorm_toEuclideanCLM_diagonal_fin2_le {d₀ d₁ ρ : ℝ}
    (h0 : |d₀| ≤ ρ) (h1 : |d₁| ≤ ρ) (hρ : 0 ≤ ρ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![d₀, d₁])‖ ≤ ρ := by
  refine ContinuousLinearMap.opNorm_le_bound _ hρ fun v ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  have hnorm (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hsq0 : d₀ ^ 2 ≤ ρ ^ 2 := by nlinarith [sq_abs d₀, abs_nonneg d₀]
  have hsq1 : d₁ ^ 2 ≤ ρ ^ 2 := by nlinarith [sq_abs d₁, abs_nonneg d₁]
  rw [hnorm, hnorm, Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]

private lemma sum_tiled_axis2d {N_b : ℕ} (hN_b : 0 < N_b)
    (x_b : Fin N_b → EuclideanSpace ℝ (Fin 2)) (q : ℕ) (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (∑ j : Fin (q * N_b), g (x_b ⟨j.1 % N_b, Nat.mod_lt j.1 hN_b⟩)) =
      (q : ℝ) * ∑ r : Fin N_b, g (x_b r) := by
  induction q with
  | zero => simp
  | succ k ih =>
    let e : Fin ((k + 1) * N_b) ≃ Fin (k * N_b + N_b) := finCongr (Nat.succ_mul k N_b)
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_add]
    have h1 : ∀ i : Fin (k * N_b), g (x_b ⟨(e.symm (Fin.castAdd N_b i)).1 % N_b,
        Nat.mod_lt _ hN_b⟩) = g (x_b ⟨i.1 % N_b, Nat.mod_lt _ hN_b⟩) := fun i ↦ by simp [e]
    have h2 : ∀ j : Fin N_b, g (x_b ⟨(e.symm (Fin.natAdd (k * N_b) j)).1 % N_b,
        Nat.mod_lt _ hN_b⟩) = g (x_b j) := fun j ↦ by
      have hmod : (k * N_b + j.1) % N_b = j.1 := by
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      simp [e, hmod]
    simp_rw [h1, h2, ih]; push_cast; ring

private lemma maxHessianEig_const_mul_fin2 {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {α : ℝ}
    (hα : 0 < α) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hfg : ∀ w, f w = α * g w)
    (w : EuclideanSpace ℝ (Fin 2)) :
    maxHessianEig zero_lt_two f w = α * maxHessianEig zero_lt_two g w := by
  have hfeq : f = fun u ↦ α * g u := funext hfg
  have hfd1 : fderiv ℝ f = fun u ↦ α • fderiv ℝ g u := funext fun u ↦ by
    rw [hfeq]; exact ((hg.differentiable (by norm_num) u).hasFDerivAt.const_mul α).fderiv
  have hfd2 : fderiv ℝ (fderiv ℝ f) w = α • fderiv ℝ (fderiv ℝ g) w := by
    rw [hfd1]; exact (((hg.contDiffAt.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt.const_smul α).fderiv
  have hH (j k : Fin 2) : symmHessianMatrix f w j k = α * symmHessianMatrix g w j k := by
    rw [symmHessianMatrix_eq_hessianMatrix hf.contDiffAt,
      symmHessianMatrix_eq_hessianMatrix hg.contDiffAt, Optimization.hessianMatrix_apply,
      Optimization.hessianMatrix_apply, hfd2]; simp [smul_eq_mul]
  rw [maxHessianEig_def, maxHessianEig_def,
    eigenvalues₀_zero_symm_fin2 (symmHessianMatrix_isHermitian f w),
    eigenvalues₀_zero_symm_fin2 (symmHessianMatrix_isHermitian g w),
    hH 0 0, hH 1 1, hH 0 1]
  have hsq : (α * symmHessianMatrix g w 0 0 - α * symmHessianMatrix g w 1 1) ^ 2 +
      4 * (α * symmHessianMatrix g w 0 1) ^ 2 =
      α ^ 2 * ((symmHessianMatrix g w 0 0 - symmHessianMatrix g w 1 1) ^ 2 +
        4 * symmHessianMatrix g w 0 1 ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]; ring

private lemma exists_backward_seq_2d {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {K : ℕ} (hK : 0 < K) {wstar_b w_a : EuclideanSpace ℝ (Fin 2)}
    (hwstar_min : IsMinOn (classificationLoss ℓ (twoDimAxisDataset (3 * K) K 2 1) (fun _ ↦ 1))
      Set.univ wstar_b)
    (hwa_0 : wstar_b.ofLp 0 < w_a.ofLp 0) (hwa_1 : wstar_b.ofLp 1 < w_a.ofLp 1)
    (hwa_d1 : (1 / 2 : ℝ) ≤ deriv (twoDimCoordLoss ℓ 3 1) (w_a.ofLp 0))
    {η_b : ℝ} (hη_b_pos : 0 < η_b) :
    let N_b := 3 * K + K + 2 + 1
    let L_b := classificationLoss ℓ (twoDimAxisDataset (3 * K) K 2 1) (fun _ ↦ 1)
    let η_eff := η_b * (N_b : ℝ)⁻¹
    ∃ seq : ℕ → EuclideanSpace ℝ (Fin 2), seq 0 = w_a ∧
      (∀ j, wstar_b.ofLp 0 < (seq j).ofLp 0 ∧ wstar_b.ofLp 1 < (seq j).ofLp 1) ∧
      (∀ j, (seq j).ofLp 0 < (seq (j + 1)).ofLp 0 ∧ (seq j).ofLp 1 < (seq (j + 1)).ofLp 1) ∧
      (∀ j, gdStep L_b η_b (seq (j + 1)) = seq j) ∧
      (∀ j, η_eff * (K : ℝ) / 2 < (seq (j + 1)).ofLp 0 - (seq j).ofLp 0 ∧
        (seq (j + 1)).ofLp 0 - (seq j).ofLp 0 < η_eff * (K : ℝ) ∧
        0 < (seq (j + 1)).ofLp 1 - (seq j).ofLp 1 ∧
        (seq (j + 1)).ofLp 1 - (seq j).ofLp 1 < η_eff) := by
  dsimp only
  let N_b : ℕ := 3 * K + K + 2 + 1
  have hN_b : 0 < N_b := by omega
  let L_b := classificationLoss ℓ (twoDimAxisDataset (3 * K) K 2 1) (fun _ ↦ 1)
  let η_eff : ℝ := η_b * (N_b : ℝ)⁻¹
  have hη_eff_pos : 0 < η_eff := mul_pos hη_b_pos (inv_pos.2 (Nat.cast_pos.2 hN_b))
  have hstep : ∀ u : EuclideanSpace ℝ (Fin 2),
      wstar_b.ofLp 0 < u.ofLp 0 ∧ wstar_b.ofLp 1 < u.ofLp 1 →
      ∃ u' : EuclideanSpace ℝ (Fin 2),
        u.ofLp 0 < u'.ofLp 0 ∧ u.ofLp 1 < u'.ofLp 1 ∧ gdStep L_b η_b u' = u := fun u hu ↦
    two_dim_extending_gd_trajectory hℓ (by omega) hK (by decide) (by decide) hwstar_min
      hu.1 hu.2 hη_b_pos
  let next : {u : EuclideanSpace ℝ (Fin 2) //
      wstar_b.ofLp 0 < u.ofLp 0 ∧ wstar_b.ofLp 1 < u.ofLp 1} →
      {u : EuclideanSpace ℝ (Fin 2) //
        wstar_b.ofLp 0 < u.ofLp 0 ∧ wstar_b.ofLp 1 < u.ofLp 1} := fun ⟨u, hu⟩ ↦
    ⟨Classical.choose (hstep u hu),
      ⟨hu.1.trans (Classical.choose_spec (hstep u hu)).1,
        hu.2.trans (Classical.choose_spec (hstep u hu)).2.1⟩⟩
  let seqS : ℕ → {u : EuclideanSpace ℝ (Fin 2) //
      wstar_b.ofLp 0 < u.ofLp 0 ∧ wstar_b.ofLp 1 < u.ofLp 1} :=
    fun j ↦ Nat.rec ⟨w_a, hwa_0, hwa_1⟩ (fun _ cur ↦ next cur) j
  let seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun j ↦ (seqS j).1
  have hseq_gt (j : ℕ) : wstar_b.ofLp 0 < (seq j).ofLp 0 ∧ wstar_b.ofLp 1 < (seq j).ofLp 1 :=
    (seqS j).2
  have hseq_inc (j : ℕ) : (seq j).ofLp 0 < (seq (j + 1)).ofLp 0 ∧
      (seq j).ofLp 1 < (seq (j + 1)).ofLp 1 :=
    let sp := Classical.choose_spec (hstep (seqS j).1 (seqS j).2); ⟨sp.1, sp.2.1⟩
  have hseq_T (j : ℕ) : gdStep L_b η_b (seq (j + 1)) = seq j :=
    (Classical.choose_spec (hstep (seqS j).1 (seqS j).2)).2.2
  have hseq_ge_wa : ∀ j : ℕ, w_a.ofLp 0 ≤ (seq j).ofLp 0 := by
    intro j; induction j with
    | zero => exact le_rfl
    | succ m ih => exact ih.trans (hseq_inc m).1.le
  have hg₁_mono : StrictMono (deriv (twoDimCoordLoss ℓ 3 1)) :=
    (strictConvexOn_iff_strictMono_deriv fun u ↦
      (twoDimCoordLoss_hasDerivAt hℓ 3 1 u).differentiableAt.hasDerivAt).1
      (twoDimCoordLoss_strictConvex hℓ (by decide))
  have hf₂_mono : StrictMono (deriv (twoDimCoordLoss ℓ 2 1)) :=
    (strictConvexOn_iff_strictMono_deriv fun u ↦
      (twoDimCoordLoss_hasDerivAt hℓ 2 1 u).differentiableAt.hasDerivAt).1
      (twoDimCoordLoss_strictConvex hℓ (by decide))
  have hf₂_min0 : deriv (twoDimCoordLoss ℓ 2 1) (wstar_b.ofLp 1) = 0 :=
    ((twoDimAxisDataset_isMinOn_iff hℓ hN_b wstar_b).1 hwstar_min).2
  refine ⟨seq, rfl, hseq_gt, hseq_inc, hseq_T, fun j ↦ ?_⟩
  have hT := hseq_T j
  rw [twoDimAxisDataset_gdStep_eq hℓ (3 * K) K 2 1 η_b (seq (j + 1))] at hT
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hT
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hT
  simp only [vec2_zero, vec2_one] at h0 h1
  have hf₁_d (u : ℝ) : deriv (twoDimCoordLoss ℓ (3 * K) K) u =
      (K : ℝ) * deriv (twoDimCoordLoss ℓ 3 1) u := by
    rw [twoDimCoordLoss_deriv hℓ, twoDimCoordLoss_deriv hℓ]; push_cast; ring
  have hdiff0 : (seq (j + 1)).ofLp 0 - (seq j).ofLp 0 =
      η_eff * ((K : ℝ) * deriv (twoDimCoordLoss ℓ 3 1) ((seq (j + 1)).ofLp 0)) := by
    dsimp only [η_eff]; rw [← hf₁_d]; linarith
  have hdiff1 : (seq (j + 1)).ofLp 1 - (seq j).ofLp 1 =
      η_eff * deriv (twoDimCoordLoss ℓ 2 1) ((seq (j + 1)).ofLp 1) := by
    dsimp only [η_eff]; linarith
  have hg₁_ge : (1 / 2 : ℝ) < deriv (twoDimCoordLoss ℓ 3 1) ((seq (j + 1)).ofLp 0) :=
    lt_of_le_of_lt hwa_d1 (hg₁_mono ((hseq_ge_wa j).trans_lt (hseq_inc j).1))
  have hg₁_lt : deriv (twoDimCoordLoss ℓ 3 1) ((seq (j + 1)).ofLp 0) < 1 := by
    rw [twoDimCoordLoss_deriv hℓ 3 1]; norm_num
    linarith [hℓ.deriv_lt_one ((seq (j + 1)).ofLp 0), hℓ.deriv_pos (-(seq (j + 1)).ofLp 0)]
  have hf₂_pos : 0 < deriv (twoDimCoordLoss ℓ 2 1) ((seq (j + 1)).ofLp 1) := by
    rw [← hf₂_min0]; exact hf₂_mono (hseq_gt (j + 1)).2
  have hf₂_lt : deriv (twoDimCoordLoss ℓ 2 1) ((seq (j + 1)).ofLp 1) < 1 := by
    rw [twoDimCoordLoss_deriv hℓ 2 1]; norm_num
    linarith [hℓ.deriv_lt_one ((seq (j + 1)).ofLp 1), hℓ.deriv_pos (-(seq (j + 1)).ofLp 1)]
  rw [hdiff0, hdiff1]
  refine ⟨?_, ?_, mul_pos hη_eff_pos hf₂_pos, (mul_lt_iff_lt_one_right hη_eff_pos).2 hf₂_lt⟩
  · have := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hg₁_ge (Nat.cast_pos.2 hK)) hη_eff_pos
    linarith
  · have := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hg₁_lt (Nat.cast_pos.2 hK)) hη_eff_pos
    linarith

private lemma exists_base_cycle_2d {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1) :
    ∃ (K M r : ℕ) (wstar_b p q w₀ : EuclideanSpace ℝ (Fin 2)),
      0 < K ∧ 0 < M ∧
        let N_b := 3 * K + K + 2 + 1
        let x_b := twoDimAxisDataset (3 * K) K 2 1
        let y_b : Fin N_b → ℝ := fun _ ↦ 1
        let L_b := classificationLoss ℓ x_b y_b
        let η_b := γ / maxHessianEig zero_lt_two L_b wstar_b
        let c₁ := (M : ℝ) / η_b
        let c₂ := 1 / η_b
        let T := perturbedGDMap2D ℓ x_b y_b p q c₁ c₂ γ
        let J := perturbedGDJacobian2D ℓ x_b y_b p q c₁ c₂ γ
        IsMinOn L_b Set.univ wstar_b ∧
          symmHessianMatrix L_b wstar_b 1 1 < symmHessianMatrix L_b wstar_b 0 0 ∧
          0 < ⟪p, wstar_b⟫_ℝ ∧ 0 < ⟪q, wstar_b⟫_ℝ ∧ 0 < η_b ∧
          (T 0)^[r + 3] w₀ = w₀ ∧
          (∀ t < r + 3, (0, (T 0)^[t] w₀) ∈ twoDimOffKink p q) ∧
          Function.Injective (fun t : Fin (r + 3) ↦ (T 0)^[t.1] w₀) ∧
          ‖iterJac2D T J (r + 3) (0, w₀)‖ < 1 := by
  obtain ⟨K, hK, wstar_b, hwstar_min, hwstar_1_pos, hwstar_1_lt_0, hhess_gap, hK_sep,
    w_a, hwa_0, hwa_1, hwa_div, hwa_d1, _, hwb_0, hwb_1, hwb_div, hwc_0, hwc_1⟩ :=
    two_dim_cross_over_strong hℓ hγ
  let N_b : ℕ := 3 * K + K + 2 + 1
  have hN_b : 0 < N_b := by omega
  let x_b := twoDimAxisDataset (3 * K) K 2 1
  let y_b : Fin N_b → ℝ := fun _ ↦ 1
  have hy_b : IsBinaryLabels y_b := twoDimAxisDataset_binaryLabels (3 * K) K 2 1
  have hx_b : IsFullRankFeatures x_b := twoDimAxisDataset_fullRank (by omega) (by decide)
  let L_b := classificationLoss ℓ x_b y_b
  let η_b : ℝ := γ / maxHessianEig zero_lt_two L_b wstar_b
  let w_b := gdStep L_b η_b w_a
  let w_c := gdStep L_b η_b w_b
  let f₁ := twoDimCoordLoss ℓ (3 * K) K
  let f₂ := twoDimCoordLoss ℓ 2 1
  let g₁ := twoDimCoordLoss ℓ 3 1
  have hwstar_0_pos : 0 < wstar_b.ofLp 0 := hwstar_1_pos.trans hwstar_1_lt_0
  have hwa_0_pos : 0 < w_a.ofLp 0 := hwstar_0_pos.trans hwa_0
  have hwb_0_pos : 0 < w_b.ofLp 0 := hwstar_0_pos.trans hwb_0
  have hf₂_lt_f₁ : deriv (deriv f₂) (wstar_b.ofLp 1) < deriv (deriv f₁) (wstar_b.ofLp 0) := by
    have hg : symmHessianMatrix L_b wstar_b 1 1 < symmHessianMatrix L_b wstar_b 0 0 := hhess_gap
    rw [twoDimAxisDataset_symmHessianMatrix_eq hℓ (3 * K) K 2 1 wstar_b] at hg
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    exact (mul_lt_mul_iff_right₀ (inv_pos.2 (Nat.cast_pos.2 hN_b))).1 hg
  have hmax_b : maxHessianEig zero_lt_two L_b wstar_b =
      (N_b : ℝ)⁻¹ * deriv (deriv f₁) (wstar_b.ofLp 0) := by
    rw [twoDimAxisDataset_maxHessianEig_eq hℓ (3 * K) K 2 1 wstar_b, max_eq_left hf₂_lt_f₁.le]
  have hf₁_d2_pos : 0 < deriv (deriv f₁) (wstar_b.ofLp 0) :=
    twoDimCoordLoss_deriv2_pos hℓ (by omega) _
  have hη_b_pos : 0 < η_b := div_pos hγ.1 (by rw [hmax_b]; positivity)
  let η_eff : ℝ := η_b * (N_b : ℝ)⁻¹
  have hη_eff_pos : 0 < η_eff := mul_pos hη_b_pos (inv_pos.2 (Nat.cast_pos.2 hN_b))
  have hη_eff_f₁ : η_eff * deriv (deriv f₁) (wstar_b.ofLp 0) = γ := by
    dsimp only [η_eff, η_b]; rw [hmax_b]; field_simp [(Nat.cast_pos.2 hN_b).ne', hf₁_d2_pos.ne']
  let s : ℝ := (wstar_b.ofLp 1 / wstar_b.ofLp 0 + w_b.ofLp 1 / w_b.ofLp 0) / 2
  let p : EuclideanSpace ℝ (Fin 2) := vec2 s (-1)
  have hs_gt_star : wstar_b.ofLp 1 / wstar_b.ofLp 0 < s := by dsimp only [s]; linarith
  have hs_lt_b : s < w_b.ofLp 1 / w_b.ofLp 0 := by dsimp only [s]; linarith
  have hs_pos : 0 < s := (div_pos hwstar_1_pos hwstar_0_pos).trans hs_gt_star
  have hsK_gt2 : (2 : ℝ) < s * (K : ℝ) :=
    hK_sep.trans (mul_lt_mul_of_pos_right hs_gt_star (Nat.cast_pos.2 hK))
  have hp_wstar : 0 < ⟪p, wstar_b⟫_ℝ := by
    rw [eq_vec2_ofLp wstar_b]
    exact (tilted_normal_separates_ray hwstar_0_pos hwb_0_pos hs_gt_star hs_lt_b).1
  have hp_wb : ⟪p, w_b⟫_ℝ < 0 := by
    rw [eq_vec2_ofLp w_b]
    exact (tilted_normal_separates_ray hwstar_0_pos hwb_0_pos hs_gt_star hs_lt_b).2
  have hp_wa : 0 < ⟪p, w_a⟫_ℝ := by
    rw [eq_vec2_ofLp w_a, inner_vec2]
    have h1 : w_a.ofLp 1 < s * w_a.ofLp 0 := (div_lt_iff₀ hwa_0_pos).1 (hwa_div.trans hs_gt_star)
    linarith
  obtain ⟨seq, hseq0, hseq_gt, hseq_inc, hseq_T, hseq_diff⟩ :=
    exists_backward_seq_2d hℓ hK hwstar_min hwa_0 hwa_1 hwa_d1 hη_b_pos
  have hseq_ge_wa1 : ∀ j : ℕ, w_a.ofLp 1 ≤ (seq j).ofLp 1 := by
    intro j; induction j with
    | zero => rw [hseq0]
    | succ m ih => exact ih.trans (hseq_inc m).2.le
  have hp_seq : ∀ j : ℕ, 0 < ⟪p, seq j⟫_ℝ := fun j ↦ by
    induction j with
    | zero => rw [hseq0]; exact hp_wa
    | succ m ih =>
      obtain ⟨hd0, _, _, hd1⟩ := hseq_diff m
      have heq : ⟪p, seq (m + 1)⟫_ℝ - ⟪p, seq m⟫_ℝ =
          s * ((seq (m + 1)).ofLp 0 - (seq m).ofLp 0) -
            ((seq (m + 1)).ofLp 1 - (seq m).ofLp 1) := by
        simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, p, vec2_zero, vec2_one]
        ring
      have hmul : η_eff < s * ((seq (m + 1)).ofLp 0 - (seq m).ofLp 0) := by
        have h1 : s * (η_eff * (K : ℝ) / 2) < s * ((seq (m + 1)).ofLp 0 - (seq m).ofLp 0) :=
          mul_lt_mul_of_pos_left hd0 hs_pos
        have h2 : η_eff < s * (η_eff * (K : ℝ) / 2) := by
          have h3 : 1 < s * (K : ℝ) / 2 := by linarith
          nlinarith [mul_lt_mul_of_pos_left h3 hη_eff_pos]
        exact h2.trans h1
      linarith
  have hf₂_d2_bot : Tendsto (deriv (deriv f₂)) atBot (𝓝 0) := by
    rw [show deriv (deriv f₂) = fun u ↦ (2 : ℝ) * deriv (deriv ℓ) (-u) +
        (1 : ℝ) * deriv (deriv ℓ) u from funext fun u ↦ by
      dsimp only [f₂]; rw [twoDimCoordLoss_deriv2 hℓ 2 1 u]; norm_num]
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul
      ((deriv2_tendsto_atTop hℓ).comp tendsto_neg_atBot_atTop)).add
      ((tendsto_const_nhds (x := (1 : ℝ))).mul (deriv2_tendsto_atBot hℓ))
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.1 (hf₂_d2_bot.eventually (Iio_mem_nhds hf₁_d2_pos))
  let A : ℝ := 2 * η_eff * (K : ℝ) * s + w_c.ofLp 1 - (w_a.ofLp 1 - w_c.ofLp 1 - 2 * η_eff)
  let B : ℝ := 2 * η_eff * (K : ℝ) * w_c.ofLp 0 + (w_a.ofLp 1 - w_c.ofLp 1 - 2 * η_eff) * w_c.ofLp 1
  obtain ⟨M, hM⟩ := exists_nat_gt (max (max (max 1 (w_c.ofLp 1 - R₂))
      (max (w_c.ofLp 1) (2 * η_eff + w_c.ofLp 1 - w_a.ofLp 1)))
    (max ((w_a.ofLp 0 - w_c.ofLp 0) / s) (max (-⟪p, w_c⟫_ℝ / (s ^ 2 + 1)) (|A| + |B| + 1))))
  simp only [max_lt_iff] at hM
  obtain ⟨⟨⟨hM1, hM_R₂⟩, ⟨hM_wc1, hM_q1⟩⟩, ⟨hM_wa0, ⟨hM_pwc, hM_quad⟩⟩⟩ := hM
  have hM_pos : 0 < M := Nat.cast_pos.1 (zero_lt_one.trans hM1)
  let w_kink : EuclideanSpace ℝ (Fin 2) := w_c + (M : ℝ) • p
  have hwk_0 : w_kink.ofLp 0 = w_c.ofLp 0 + (M : ℝ) * s := by simp [w_kink, p]
  have hwk_1 : w_kink.ofLp 1 = w_c.ofLp 1 - (M : ℝ) := by simp [w_kink, p]; ring
  have hwk_1_neg : w_kink.ofLp 1 < 0 := by linarith
  have hwk_0_gt_wa : w_a.ofLp 0 < w_kink.ofLp 0 := by linarith [(div_lt_iff₀ hs_pos).1 hM_wa0]
  have hwk_0_gt_star : wstar_b.ofLp 0 < w_kink.ofLp 0 := hwa_0.trans hwk_0_gt_wa
  have hwk_d2 : deriv (deriv f₂) (w_kink.ofLp 1) < deriv (deriv f₁) (wstar_b.ofLp 0) :=
    hR₂ _ (by linarith)
  have hp_wk : 0 < ⟪p, w_kink⟫_ℝ := by
    have hpp : ⟪p, p⟫_ℝ = s ^ 2 + 1 := by simp only [p, inner_vec2]; ring
    rw [show w_kink = w_c + (M : ℝ) • p from rfl, inner_add_right, real_inner_smul_right, hpp]
    linarith [(div_lt_iff₀ (by positivity : 0 < s ^ 2 + 1)).1 hM_pwc]
  have hquad_neg : (2 * η_eff * (K : ℝ)) * w_kink.ofLp 0 +
      ((M : ℝ) + w_a.ofLp 1 - w_c.ofLp 1 - 2 * η_eff) * w_kink.ofLp 1 < 0 := by
    have hid : (2 * η_eff * (K : ℝ)) * w_kink.ofLp 0 +
        ((M : ℝ) + w_a.ofLp 1 - w_c.ofLp 1 - 2 * η_eff) * w_kink.ofLp 1 =
        -((M : ℝ) ^ 2) + A * (M : ℝ) + B := by rw [hwk_0, hwk_1]; dsimp only [A, B]; ring
    rw [hid]
    have hAM := mul_le_mul_of_nonneg_right (le_abs_self A) (Nat.cast_nonneg M)
    have hBM := (le_abs_self B).trans (le_mul_of_one_le_right (abs_nonneg B) hM1.le)
    have hABM : (|A| + |B|) * (M : ℝ) < (M : ℝ) ^ 2 := by
      rw [sq]; exact mul_lt_mul_of_pos_right (by linarith) (Nat.cast_pos.2 hM_pos)
    linarith
  have hex_r : ∃ j : ℕ, w_kink.ofLp 0 ≤ (seq j).ofLp 0 := by
    have hlow : ∀ j : ℕ, w_a.ofLp 0 + (j : ℝ) * (η_eff * (K : ℝ) / 2) ≤ (seq j).ofLp 0 := by
      intro j; induction j with
      | zero => rw [hseq0]; simp
      | succ m ih => push_cast; linarith [(hseq_diff m).1]
    obtain ⟨j, hj⟩ := exists_nat_gt ((w_kink.ofLp 0 - w_a.ofLp 0) / (η_eff * (K : ℝ) / 2))
    exact ⟨j, by linarith [(div_lt_iff₀ (by positivity)).1 hj, hlow j]⟩
  obtain ⟨r, hr_spec, hr_pos, hw₀_ub⟩ : ∃ r : ℕ, w_kink.ofLp 0 ≤ (seq r).ofLp 0 ∧
      0 < r ∧ (seq r).ofLp 0 - w_kink.ofLp 0 < η_eff * (K : ℝ) := by
    classical
    refine ⟨Nat.find hex_r, Nat.find_spec hex_r, Nat.pos_of_ne_zero fun hr0 ↦ ?_, ?_⟩
    · have := Nat.find_spec hex_r; rw [hr0, hseq0] at this; linarith
    · have hpos : 0 < Nat.find hex_r := Nat.pos_of_ne_zero fun hr0 ↦ by
        have := Nat.find_spec hex_r; rw [hr0, hseq0] at this; linarith
      have hprev : (seq (Nat.find hex_r - 1)).ofLp 0 < w_kink.ofLp 0 := by
        by_contra hnot; push Not at hnot
        exact Nat.find_min hex_r (Nat.sub_lt hpos one_pos) hnot
      have hd := (hseq_diff (Nat.find hex_r - 1)).2.1
      rw [Nat.sub_add_cancel hpos] at hd; linarith
  let q : EuclideanSpace ℝ (Fin 2) := seq r - gdStep L_b η_b w_kink
  have hq0 : 0 < q.ofLp 0 ∧ q.ofLp 0 < 2 * η_eff * (K : ℝ) := by
    have hstep_wk := twoDimAxisDataset_gdStep_eq hℓ (3 * K) K 2 1 η_b w_kink
    have hf₁_d (u : ℝ) : deriv f₁ u = (K : ℝ) * deriv g₁ u := by
      dsimp only [f₁, g₁]; rw [twoDimCoordLoss_deriv hℓ, twoDimCoordLoss_deriv hℓ]; push_cast; ring
    have hq0_eq : q.ofLp 0 = ((seq r).ofLp 0 - w_kink.ofLp 0) +
        η_eff * ((K : ℝ) * deriv g₁ (w_kink.ofLp 0)) := by
      dsimp only [q, η_eff]; rw [PiLp.sub_apply, hstep_wk, vec2_zero, hf₁_d]; ring
    have hg₁_mono : StrictMono (deriv g₁) := (strictConvexOn_iff_strictMono_deriv fun u ↦
      (twoDimCoordLoss_hasDerivAt hℓ 3 1 u).differentiableAt.hasDerivAt).1
      (twoDimCoordLoss_strictConvex hℓ (by decide))
    have hg₁_pos : 0 < deriv g₁ (w_kink.ofLp 0) :=
      lt_of_le_of_lt (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (lt_of_le_of_lt hwa_d1 (hg₁_mono hwk_0_gt_wa))
    have hg₁_lt : deriv g₁ (w_kink.ofLp 0) < 1 := by
      dsimp only [g₁]; rw [twoDimCoordLoss_deriv hℓ 3 1]; norm_num
      linarith [hℓ.deriv_lt_one (w_kink.ofLp 0), hℓ.deriv_pos (-w_kink.ofLp 0)]
    have hmul_pos : 0 < η_eff * ((K : ℝ) * deriv g₁ (w_kink.ofLp 0)) :=
      mul_pos hη_eff_pos (mul_pos (Nat.cast_pos.2 hK) hg₁_pos)
    have hmul_lt : η_eff * ((K : ℝ) * deriv g₁ (w_kink.ofLp 0)) < η_eff * (K : ℝ) := by
      have := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hg₁_lt (Nat.cast_pos.2 hK)) hη_eff_pos
      linarith
    rw [hq0_eq]; exact ⟨by linarith, by linarith⟩
  have hq1_lb : (M : ℝ) + w_a.ofLp 1 - w_c.ofLp 1 - 2 * η_eff < q.ofLp 1 := by
    have hstep_wk := twoDimAxisDataset_gdStep_eq hℓ (3 * K) K 2 1 η_b w_kink
    have hq1_eq : q.ofLp 1 = ((seq r).ofLp 1 - w_kink.ofLp 1) +
        η_eff * deriv f₂ (w_kink.ofLp 1) := by
      dsimp only [q, η_eff]; rw [PiLp.sub_apply, hstep_wk, vec2_one]; ring
    have hf₂_gt : (-2 : ℝ) < deriv f₂ (w_kink.ofLp 1) := by
      dsimp only [f₂]; rw [twoDimCoordLoss_deriv hℓ 2 1]; norm_num
      linarith [hℓ.deriv_pos (w_kink.ofLp 1), hℓ.deriv_lt_one (-w_kink.ofLp 1)]
    have hmul_gt : -2 * η_eff < η_eff * deriv f₂ (w_kink.ofLp 1) := by
      calc -2 * η_eff = η_eff * (-2) := by ring
        _ < η_eff * deriv f₂ (w_kink.ofLp 1) := mul_lt_mul_of_pos_left hf₂_gt hη_eff_pos
    have hwa1_le := hseq_ge_wa1 r
    rw [hwk_1] at hmul_gt
    rw [hq1_eq, hwk_1]; linarith only [hwa1_le, hmul_gt]
  have hq1_pos : 0 < q.ofLp 1 := by linarith
  have hq_pos_vec (u : EuclideanSpace ℝ (Fin 2)) (hu0 : 0 < u.ofLp 0) (hu1 : 0 < u.ofLp 1) :
      0 < ⟪q, u⟫_ℝ := by
    rw [eq_vec2_ofLp q, eq_vec2_ofLp u, inner_vec2]
    exact add_pos (mul_pos hq0.1 hu0) (mul_pos hq1_pos hu1)
  have hq_wstar : 0 < ⟪q, wstar_b⟫_ℝ := hq_pos_vec wstar_b hwstar_0_pos hwstar_1_pos
  have hq_seq (j : ℕ) : 0 < ⟪q, seq j⟫_ℝ :=
    hq_pos_vec (seq j) (hwstar_0_pos.trans (hseq_gt j).1) (hwstar_1_pos.trans (hseq_gt j).2)
  have hq_wb : 0 < ⟪q, w_b⟫_ℝ := hq_pos_vec w_b hwb_0_pos (hwstar_1_pos.trans hwb_1)
  have hq_wk : ⟪q, w_kink⟫_ℝ < 0 := by
    rw [eq_vec2_ofLp q, eq_vec2_ofLp w_kink, inner_vec2]
    have h0' := mul_lt_mul_of_pos_right hq0.2 (hwstar_0_pos.trans hwk_0_gt_star)
    have h1' := mul_lt_mul_of_neg_right hq1_lb hwk_1_neg
    linarith
  let c₁ : ℝ := (M : ℝ) / η_b; let c₂ : ℝ := 1 / η_b
  have hc₁ : 0 < c₁ := div_pos (Nat.cast_pos.2 hM_pos) hη_b_pos
  have hc₂ : 0 < c₂ := div_pos zero_lt_one hη_b_pos
  let T := perturbedGDMap2D ℓ x_b y_b p q c₁ c₂ γ
  let J := perturbedGDJacobian2D ℓ x_b y_b p q c₁ c₂ γ
  have hη0 : perturbedStepSize2D ℓ x_b y_b p q c₁ c₂ γ 0 = η_b :=
    perturbedStepSize2D_zero hℓ hN_b hy_b hx_b hwstar_min hp_wstar hq_wstar hc₁.le hc₂.le γ
  have hT0_eq (u : EuclideanSpace ℝ (Fin 2)) : T 0 u = gdStep L_b η_b u -
      (η_b * c₁ * ellEpsDerivW ℓ 0 ⟪p, u⟫_ℝ) • p -
      (η_b * c₂ * ellEpsDerivW ℓ 0 ⟪q, u⟫_ℝ) • q := by
    dsimp only [T, L_b]
    rw [perturbedGDMap2D_apply, hη0, ellEps2D_du_apply, ellEps2D_du_apply, gdStep_apply]
    simp only [smul_add, smul_smul, mul_assoc]; abel
  have hT0_pp (u : EuclideanSpace ℝ (Fin 2)) (hpu : 0 < ⟪p, u⟫_ℝ) (hqu : 0 < ⟪q, u⟫_ℝ) :
      T 0 u = gdStep L_b η_b u := by
    rw [hT0_eq, ellEpsDerivW_zero, ellEpsDerivW_zero,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hpu)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hqu))]; simp
  have hT0_np (u : EuclideanSpace ℝ (Fin 2)) (hpu : ⟪p, u⟫_ℝ < 0) (hqu : 0 < ⟪q, u⟫_ℝ) :
      T 0 u = gdStep L_b η_b u + (M : ℝ) • p := by
    rw [hT0_eq, ellEpsDerivW_zero, ellEpsDerivW_zero,
      ite_eq_left_iff.mpr (fun h ↦ absurd hpu h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hqu)),
      show η_b * c₁ = (M : ℝ) from mul_div_cancel₀ _ hη_b_pos.ne']
    simp
  have hT0_pn (u : EuclideanSpace ℝ (Fin 2)) (hpu : 0 < ⟪p, u⟫_ℝ) (hqu : ⟪q, u⟫_ℝ < 0) :
      T 0 u = gdStep L_b η_b u + q := by
    rw [hT0_eq, ellEpsDerivW_zero, ellEpsDerivW_zero,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hpu)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hqu h),
      show η_b * c₂ = 1 from mul_div_cancel₀ _ hη_b_pos.ne']
    simp
  let w₀ : EuclideanSpace ℝ (Fin 2) := seq r
  have horb_le : ∀ t : ℕ, t ≤ r → (T 0)^[t] w₀ = seq (r - t) := by
    intro t ht; induction t with
    | zero => simp [w₀]
    | succ m ih =>
      have hm : m ≤ r := Nat.le_of_succ_le ht
      have hsub : r - m = (r - (m + 1)) + 1 := by omega
      rw [Function.iterate_succ_apply', ih hm, hT0_pp _ (hp_seq _) (hq_seq _), hsub, hseq_T]
  have horb_r1 : (T 0)^[r + 1] w₀ = w_b := by
    rw [Function.iterate_succ_apply', horb_le r le_rfl, Nat.sub_self, hseq0,
      hT0_pp _ hp_wa (by rw [← hseq0]; exact hq_seq 0)]
  have horb_r2 : (T 0)^[r + 2] w₀ = w_kink := by
    rw [show r + 2 = (r + 1) + 1 from rfl, Function.iterate_succ_apply', horb_r1,
      hT0_np _ hp_wb hq_wb]
  have horb_k : (T 0)^[r + 3] w₀ = w₀ := by
    rw [show r + 3 = (r + 2) + 1 from rfl, Function.iterate_succ_apply', horb_r2,
      hT0_pn _ hp_wk hq_wk]
    dsimp only [w₀, q]; abel
  have horb_off (t : ℕ) (ht : t < r + 3) : (0, (T 0)^[t] w₀) ∈ twoDimOffKink p q := by
    rw [mem_twoDimOffKink_iff]
    rcases lt_trichotomy t (r + 1) with ht1 | rfl | ht1
    · rw [horb_le t (Nat.lt_succ_iff.1 ht1)]
      exact ⟨fun h ↦ (hp_seq _).ne' h.2, fun h ↦ (hq_seq _).ne' h.2⟩
    · rw [horb_r1]; exact ⟨fun h ↦ hp_wb.ne h.2, fun h ↦ hq_wb.ne' h.2⟩
    · have ht2 : t = r + 2 := by omega
      rw [ht2, horb_r2]; exact ⟨fun h ↦ hp_wk.ne' h.2, fun h ↦ hq_wk.ne h.2⟩
  have horb_inj : Function.Injective (fun t : Fin (r + 3) ↦ (T 0)^[t.1] w₀) := by
    have hlt_ne : ∀ a b : ℕ, a < b → b < r + 3 → (T 0)^[a] w₀ ≠ (T 0)^[b] w₀ :=
      fun a b hab hb heq ↦ by
        rcases lt_trichotomy b (r + 1) with hb1 | hb1 | hb1
        · rw [horb_le a (by omega), horb_le b (Nat.lt_succ_iff.1 hb1)] at heq
          have hlt_seq : (seq (r - b)).ofLp 0 < (seq (r - a)).ofLp 0 :=
            strictMono_nat_of_lt_succ (fun m ↦ (hseq_inc m).1) (by omega)
          exact hlt_seq.ne (congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq.symm)
        · rw [hb1, horb_r1, horb_le a (by omega)] at heq
          linarith [hp_seq (r - a), congr_arg (fun v ↦ ⟪p, v⟫_ℝ) heq]
        · have h2 : b = r + 2 := by omega
          rw [h2, horb_r2] at heq
          have hpos1 : 0 < ((T 0)^[a] w₀).ofLp 1 := by
            rcases lt_or_eq_of_le (by omega : a ≤ r + 1) with ha1 | ha1
            · rw [horb_le a (Nat.lt_succ_iff.1 ha1)]; exact hwstar_1_pos.trans (hseq_gt _).2
            · rw [ha1, horb_r1]; exact hwstar_1_pos.trans hwb_1
          linarith [congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq]
    intro t₁ t₂ heq; dsimp only at heq
    rcases lt_trichotomy t₁.1 t₂.1 with hlt | heqv | hgt
    · exact absurd heq (hlt_ne t₁.1 t₂.1 hlt t₂.isLt)
    · exact Fin.ext heqv
    · exact absurd heq.symm (hlt_ne t₂.1 t₁.1 hgt t₁.isLt)
  let d₀ : ℕ → ℝ := fun t ↦ 1 - η_eff * deriv (deriv f₁) (((T 0)^[t] w₀).ofLp 0)
  let d₁ : ℕ → ℝ := fun t ↦ 1 - η_eff * deriv (deriv f₂) (((T 0)^[t] w₀).ofLp 1)
  have hJ_diag : ∀ t < r + 3, J 0 ((T 0)^[t] w₀) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![d₀ t, d₁ t]) := fun t _ ↦ by
    dsimp only [J]
    rw [perturbedGDJacobian2D_zero hℓ hN_b hy_b hx_b hwstar_min hp_wstar hq_wstar hc₁.le hc₂.le γ,
      twoDimAxisDataset_symmHessianMatrix_eq hℓ (3 * K) K 2 1]
    ext v i; fin_cases i <;>
      · dsimp only [d₀, d₁, η_eff, η_b, N_b, f₁, f₂]
        simp [Matrix.mulVec_diagonal]
        ring
  have hd_bd (t : ℕ) (ht : t < r + 3) : |d₀ t| < 1 ∧ |d₁ t| < 1 := by
    have hx0 : wstar_b.ofLp 0 < ((T 0)^[t] w₀).ofLp 0 := by
      rcases lt_trichotomy t (r + 1) with ht1 | rfl | ht1
      · rw [horb_le t (Nat.lt_succ_iff.1 ht1)]; exact (hseq_gt _).1
      · rw [horb_r1]; exact hwb_0
      · have h2 : t = r + 2 := by omega
        rw [h2, horb_r2]; exact hwk_0_gt_star
    have hd1_pos : 0 < deriv (deriv f₁) (((T 0)^[t] w₀).ofLp 0) :=
      twoDimCoordLoss_deriv2_pos hℓ (m := 3 * K) (n := K) (by omega) (((T 0)^[t] w₀).ofLp 0)
    have hd1_le : deriv (deriv f₁) (((T 0)^[t] w₀).ofLp 0) ≤ deriv (deriv f₁) (wstar_b.ofLp 0) :=
      twoDimCoordLoss_deriv2_antitoneOn_Ici hℓ (3 * K) K hwstar_0_pos.le
        (hwstar_0_pos.le.trans hx0.le) hx0.le
    have hmul0_pos := mul_pos hη_eff_pos hd1_pos
    have hmul0_le : η_eff * deriv (deriv f₁) (((T 0)^[t] w₀).ofLp 0) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hd1_le hη_eff_pos.le; linarith [hγ.2]
    have hd2_pos : 0 < deriv (deriv f₂) (((T 0)^[t] w₀).ofLp 1) :=
      twoDimCoordLoss_deriv2_pos hℓ (m := 2) (n := 1) (by decide) (((T 0)^[t] w₀).ofLp 1)
    have hd2_lt : deriv (deriv f₂) (((T 0)^[t] w₀).ofLp 1) < deriv (deriv f₁) (wstar_b.ofLp 0) := by
      rcases lt_trichotomy t (r + 1) with ht1 | rfl | ht1
      · rw [horb_le t (Nat.lt_succ_iff.1 ht1)]
        exact (twoDimCoordLoss_deriv2_antitoneOn_Ici hℓ 2 1 hwstar_1_pos.le
          (hwstar_1_pos.le.trans (hseq_gt _).2.le) (hseq_gt _).2.le).trans_lt hf₂_lt_f₁
      · rw [horb_r1]
        exact (twoDimCoordLoss_deriv2_antitoneOn_Ici hℓ 2 1 hwstar_1_pos.le
          (hwstar_1_pos.le.trans hwb_1.le) hwb_1.le).trans_lt hf₂_lt_f₁
      · have h2 : t = r + 2 := by omega
        rw [h2, horb_r2]; exact hwk_d2
    have hmul1_pos := mul_pos hη_eff_pos hd2_pos
    have hmul1_lt : η_eff * deriv (deriv f₂) (((T 0)^[t] w₀).ofLp 1) < 1 := by
      have := mul_lt_mul_of_pos_left hd2_lt hη_eff_pos; linarith [hγ.2]
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  have hprod_lt : ∀ f : ℕ → ℝ, (∀ t < r + 3, |f t| < 1) →
      |∏ t ∈ Finset.range (r + 3), f t| < 1 := fun f hf ↦ by
    rw [Finset.abs_prod, Finset.prod_range_succ]
    have h1 : (∏ t ∈ Finset.range (r + 2), |f t|) ≤ 1 := Finset.prod_le_one₀
      (fun _ _ ↦ abs_nonneg _) fun t ht ↦ (hf t (lt_trans (Finset.mem_range.1 ht)
      (Nat.lt_succ_self _))).le
    have h2 : |f (r + 2)| < 1 := hf (r + 2) (by omega)
    calc (∏ t ∈ Finset.range (r + 2), |f t|) * |f (r + 2)|
        ≤ 1 * |f (r + 2)| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ < 1 := by linarith
  have hJk_norm_lt1 : ‖iterJac2D T J (r + 3) (0, w₀)‖ < 1 := by
    rw [iterJac2D_diagonal_fin2 (r + 3) d₀ d₁ hJ_diag]
    exact (opNorm_toEuclideanCLM_diagonal_fin2_le (le_max_left _ _) (le_max_right _ _)
      (by positivity)).trans_lt
      (max_lt (hprod_lt d₀ fun t ht ↦ (hd_bd t ht).1) (hprod_lt d₁ fun t ht ↦ (hd_bd t ht).2))
  exact ⟨K, M, r, wstar_b, p, q, w₀, hK, hM_pos, hwstar_min, hhess_gap, hp_wstar, hq_wstar,
    hη_b_pos, horb_k, horb_off, horb_inj, hJk_norm_lt1⟩

private lemma exists_eps_cycle_of_hyperbolic_2d {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {N_b : ℕ} (hN_b : 0 < N_b) {x_b : Fin N_b → EuclideanSpace ℝ (Fin 2)} {y_b : Fin N_b → ℝ}
    (hy_b : IsBinaryLabels y_b) (hx_b : IsFullRankFeatures x_b)
    {wstar_b p q w₀ : EuclideanSpace ℝ (Fin 2)}
    (hwstar_min : IsMinOn (classificationLoss ℓ x_b y_b) Set.univ wstar_b)
    (hhess_gap : symmHessianMatrix (classificationLoss ℓ x_b y_b) wstar_b 1 1 <
      symmHessianMatrix (classificationLoss ℓ x_b y_b) wstar_b 0 0)
    (hp_wstar : 0 < ⟪p, wstar_b⟫_ℝ) (hq_wstar : 0 < ⟪q, wstar_b⟫_ℝ)
    {c₁ c₂ γ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hγ_pos : 0 < γ)
    {k : ℕ} (hk_gt1 : 1 < k) :
    let T := perturbedGDMap2D ℓ x_b y_b p q c₁ c₂ γ
    let J := perturbedGDJacobian2D ℓ x_b y_b p q c₁ c₂ γ
    let η_b := γ / maxHessianEig zero_lt_two (classificationLoss ℓ x_b y_b) wstar_b
    0 < η_b → (T 0)^[k] w₀ = w₀ →
    (∀ t < k, (0, (T 0)^[t] w₀) ∈ twoDimOffKink p q) →
    Function.Injective (fun t : Fin k ↦ (T 0)^[t.1] w₀) →
    ‖iterJac2D T J k (0, w₀)‖ < 1 →
    ∃ (q_int : ℕ) (w_ε w_init : EuclideanSpace ℝ (Fin 2)), 0 < q_int ∧
      let ε₀ := Real.sqrt (η_b / ((q_int : ℝ) * (N_b : ℝ)))
      ConvergesToCycle (T ε₀) w_init (fun t : Fin k ↦ (T ε₀)^[t.1] w_ε) := by
  dsimp only
  intro hη_b_pos hfp0 hoff0 hinj0 hnorm0
  let T := perturbedGDMap2D ℓ x_b y_b p q c₁ c₂ γ
  let J := perturbedGDJacobian2D ℓ x_b y_b p q c₁ c₂ γ
  let η_b := γ / maxHessianEig zero_lt_two (classificationLoss ℓ x_b y_b) wstar_b
  obtain ⟨hT_cont, _, _, hT_fderiv, hJ_cont⟩ := perturbed_T_differentiable_2d hℓ hN_b hy_b hx_b
    hwstar_min hp_wstar hq_wstar hc₁ hc₂ hγ_pos hhess_gap
  obtain ⟨U, hU_open, hU_mem, hU_off, hU_cont⟩ := exists_cycle_open_nhds_2d k hT_cont hoff0
  let G : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun r ↦ (T r.1)^[k] r.2 - r.2
  let J_G : ℝ × EuclideanSpace ℝ (Fin 2) →
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := fun r ↦
    iterJac2D T J k r - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hG_cont : ContinuousOn G U := (hU_cont k le_rfl).sub continuousOn_snd
  have hG_fderiv : ∀ r ∈ U, HasFDerivAt (fun w ↦ G (r.1, w)) (J_G r) r.2 := fun r hr ↦
    (iterate_hasFDerivAt_2d (fun r' hr' ↦ hT_fderiv r' hr') k
      (fun t ht ↦ hU_off t ht r hr)).fun_sub (hasFDerivAt_id r.2)
  have hJk_cont : ContinuousOn (iterJac2D T J k) U :=
    iterJac2D_continuousOn hJ_cont k hU_off hU_cont
  have hJG_cont : ContinuousAt J_G (0, w₀) :=
    (hJk_cont.continuousAt (hU_open.mem_nhds hU_mem)).sub continuousAt_const
  have hA_inj : Function.Injective (J_G (0, w₀)) := fun u v huv ↦ by_contra fun hne ↦ by
    have h1 : J_G (0, w₀) (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have h2 : iterJac2D T J k (0, w₀) (u - v) = u - v :=
      sub_eq_zero.1 (by simpa [J_G] using h1)
    have hle := ContinuousLinearMap.le_opNorm (iterJac2D T J k (0, w₀)) (u - v)
    rw [h2] at hle; nlinarith [norm_pos_iff.2 (sub_ne_zero.2 hne)]
  let A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofBijective (J_G (0, w₀)).toLinearMap
      ⟨hA_inj, (J_G (0, w₀)).toLinearMap.injective_iff_surjective.1 hA_inj⟩).toContinuousLinearEquiv
  obtain ⟨I, _, ω, hI_open, h0I, _, hω0, hω_cont, hω_sol, _⟩ :=
    continuous_implicit_function_banach A hU_open hU_mem hG_cont hG_fderiv hJG_cont
      (by dsimp only [G]; rw [hfp0, sub_self]) (by ext v; rfl)
  let ρ : ℝ := (‖iterJac2D T J k (0, w₀)‖ + 1) / 2
  have hρ_nn : 0 ≤ ρ := by positivity
  have hρ_lt1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hev_contr : ∀ᶠ r : ℝ × EuclideanSpace ℝ (Fin 2) in 𝓝 (0, w₀),
      r ∈ U ∧ ‖iterJac2D T J k r‖ ≤ ρ := Filter.inter_mem (hU_open.mem_nhds hU_mem)
    (((hJk_cont.continuousAt (hU_open.mem_nhds hU_mem)).norm.eventually
      (Iio_mem_nhds (by dsimp only [ρ]; linarith))).mono fun _ h ↦ h.le)
  have hev_inj : ∀ᶠ r : ℝ × EuclideanSpace ℝ (Fin 2) in 𝓝 (0, w₀),
      ∀ t₁ t₂ : Fin k, t₁ ≠ t₂ → (T r.1)^[t₁.1] r.2 ≠ (T r.1)^[t₂.1] r.2 := by
    rw [eventually_all]; intro t₁; rw [eventually_all]; intro t₂
    by_cases hne : t₁ = t₂
    · exact Eventually.of_forall fun _ h ↦ absurd hne h
    · have hcont_sub : ContinuousAt (fun r : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          (T r.1)^[t₁.1] r.2 - (T r.1)^[t₂.1] r.2) (0, w₀) :=
        ((hU_cont t₁.1 t₁.isLt.le).continuousAt (hU_open.mem_nhds hU_mem)).sub
          ((hU_cont t₂.1 t₂.isLt.le).continuousAt (hU_open.mem_nhds hU_mem))
      exact (hcont_sub.eventually_ne (sub_ne_zero.2 (hinj0.ne hne))).mono
        fun _ hr _ ↦ sub_ne_zero.1 hr
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.1 (hev_contr.and hev_inj)
  let δ_w : ℝ := r₁ / 2; have hδ_w_pos : 0 < δ_w := half_pos hr₁_pos
  have hev_ε : ∀ᶠ ε in 𝓝 (0 : ℝ), ε ∈ I ∧ |ε| < r₁ ∧ dist (ω ε) w₀ < δ_w := by
    have hω_at : ContinuousAt ω 0 := hω_cont.continuousAt (hI_open.mem_nhds h0I)
    have hev_ω : ∀ᶠ ε in 𝓝 (0 : ℝ), dist (ω ε) w₀ < δ_w := by
      simpa [hω0] using Metric.tendsto_nhds.1 hω_at.tendsto δ_w hδ_w_pos
    exact Filter.inter_mem (hI_open.mem_nhds h0I) (Filter.inter_mem
      (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hr₁_pos) fun _ h ↦ by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h; exact h)
      hev_ω)
  obtain ⟨δ_ε, hδ_ε_pos, hδ_ε⟩ := Metric.eventually_nhds_iff.1 hev_ε
  obtain ⟨q_pred, hq_lt⟩ := exists_nat_one_div_lt
    (mul_pos (div_pos (Nat.cast_pos.2 hN_b) hη_b_pos) (sq_pos_of_pos hδ_ε_pos))
  let q_int : ℕ := q_pred + 1; have hq_pos : 0 < q_int := Nat.succ_pos q_pred
  let ε₀ : ℝ := Real.sqrt (η_b / ((q_int : ℝ) * (N_b : ℝ)))
  have hε₀_pos : 0 < ε₀ := Real.sqrt_pos.2 (by positivity)
  have hε₀_lt : ε₀ < δ_ε := by
    rw [← Real.sqrt_sq hδ_ε_pos.le]; refine Real.sqrt_lt_sqrt (by positivity) ?_
    have h1 : (1 : ℝ) / (q_int : ℝ) < (N_b : ℝ) / η_b * δ_ε ^ 2 := by simpa [q_int] using hq_lt
    rw [div_lt_iff₀ (by positivity : 0 < (q_int : ℝ) * (N_b : ℝ))]
    have hmul2 := mul_lt_mul_of_pos_left ((div_lt_iff₀ (Nat.cast_pos.2 hq_pos)).1 h1) hη_b_pos
    have hη_ne : η_b ≠ 0 := hη_b_pos.ne'
    have hcancel : η_b * ((N_b : ℝ) / η_b * δ_ε ^ 2 * (q_int : ℝ)) =
        δ_ε ^ 2 * ((q_int : ℝ) * (N_b : ℝ)) := by field_simp [hη_ne]
    linarith
  obtain ⟨hε₀I, hε₀_r₁, hω_close⟩ := hδ_ε (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε₀_pos]; exact hε₀_lt)
  have hball_sub : ∀ w ∈ Metric.closedBall (ω ε₀) δ_w, dist (ε₀, w) (0, w₀) < r₁ := fun w hw ↦ by
    rw [Metric.mem_closedBall] at hw; rw [Prod.dist_eq, Real.dist_eq, sub_zero]
    dsimp only [δ_w] at hw hω_close
    exact max_lt hε₀_r₁ ((dist_triangle w (ω ε₀) w₀).trans_lt (by linarith))
  have hfp : (T ε₀)^[k] (ω ε₀) = ω ε₀ := by
    have hsol := (hω_sol ε₀ hε₀I).2; dsimp only [G] at hsol; exact sub_eq_zero.1 hsol
  have hinj : Function.Injective (fun t : Fin k ↦ (T ε₀)^[t.1] (ω ε₀)) :=
    fun t₁ t₂ heq ↦ by_contra fun hne ↦
      (hr₁ (hball_sub (ω ε₀) (Metric.mem_closedBall_self hδ_w_pos.le))).2 t₁ t₂ hne heq
  have hcontr : ∀ w ∈ Metric.closedBall (ω ε₀) δ_w,
      dist ((T ε₀)^[k] w) (ω ε₀) ≤ ρ * dist w (ω ε₀) := fun w hw ↦ by
    have hdiff : ∀ u ∈ Metric.closedBall (ω ε₀) δ_w,
        DifferentiableAt ℝ (fun z ↦ (T ε₀)^[k] z) u := fun u hu ↦
      (iterate_hasFDerivAt_2d (fun r' hr' ↦ hT_fderiv r' hr') k
        (fun t ht ↦ hU_off t ht (ε₀, u) (hr₁ (hball_sub u hu)).1.1)).differentiableAt
    have hbd : ∀ u ∈ Metric.closedBall (ω ε₀) δ_w,
        ‖fderiv ℝ (fun z ↦ (T ε₀)^[k] z) u‖ ≤ ρ := fun u hu ↦ by
      rw [(iterate_hasFDerivAt_2d (fun r' hr' ↦ hT_fderiv r' hr') k
        (fun t ht ↦ hU_off t ht (ε₀, u) (hr₁ (hball_sub u hu)).1.1)).fderiv]
      exact (hr₁ (hball_sub u hu)).1.2
    simpa [dist_eq_norm, hfp] using Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd
      (convex_closedBall (ω ε₀) δ_w) (Metric.mem_closedBall_self hδ_w_pos.le) hw
  have hTε₀_cont : Continuous (T ε₀) :=
    (hT_cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun w ↦ (mem_twoDimOffKink_iff p q _).2
        ⟨fun h ↦ hε₀_pos.ne' h.1, fun h ↦ hε₀_pos.ne' h.1⟩)
  let w_init : EuclideanSpace ℝ (Fin 2) := ω ε₀ + vec2 (δ_w / 2) 0
  have hw_init : w_init ∈ Metric.closedBall (ω ε₀) δ_w := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have hn : ‖vec2 (δ_w / 2) 0‖ = δ_w / 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.norm_of_nonneg (half_pos hδ_w_pos).le, Real.sqrt_sq (half_pos hδ_w_pos).le]
    rw [hn]; linarith
  exact ⟨q_int, ω ε₀, w_init, hq_pos, convergesToCycle_of_contracting_iterate hk_gt1 hfp hinj
    (fun i ↦ (hTε₀_cont.iterate i.1).continuousAt) hδ_w_pos hρ_nn hρ_lt1 hcontr hw_init⟩

/-- Main 2D cycle theorem (`thm:2d-convergence-to-cycle`, `higher-dimensions.tex:17–26`,
`app-2d-proofs.tex:7–227`): for any `ℓ` satisfying `IndividualLossAssumption` and any
`γ ∈ (0, 1]`, there exists a 2D full-rank non-separable binary classification dataset `(x, y)`
with finite global minimizer `wstar` and initialization `w_init` whose GD orbit under
`η = γ / λ_max(∇² L(wstar))` converges to a genuine cycle of period `k > 1`. -/
theorem two_dim_convergence_to_cycle {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1) :
    ∃ (N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) (y : Fin N → ℝ)
      (wstar w_init : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
      (cycle : Fin k → EuclideanSpace ℝ (Fin 2)),
      0 < N ∧ IsBinaryLabels y ∧ IsNonSeparable x y ∧ IsFullRankFeatures x ∧
        IsMinOn (classificationLoss ℓ x y) Set.univ wstar ∧
        let L := classificationLoss ℓ x y
        let η := γ / maxHessianEig zero_lt_two L wstar
        ConvergesToCycle (gdStep L η) w_init cycle := by
  obtain ⟨K, M, r, wstar_b, p, q, w₀, hK, hM_pos, hwstar_min, hhess_gap, hp_wstar, hq_wstar,
    hη_b_pos, hfp0, hoff0, hinj0, hnorm0⟩ := exists_base_cycle_2d hℓ hγ
  let N_b : ℕ := 3 * K + K + 2 + 1; have hN_b : 0 < N_b := by omega
  let x_b := twoDimAxisDataset (3 * K) K 2 1; let y_b : Fin N_b → ℝ := fun _ ↦ 1
  have hy_b : IsBinaryLabels y_b := twoDimAxisDataset_binaryLabels (3 * K) K 2 1
  have hx_b : IsFullRankFeatures x_b := twoDimAxisDataset_fullRank (by omega) (by decide)
  let η_b : ℝ := γ / maxHessianEig zero_lt_two (classificationLoss ℓ x_b y_b) wstar_b
  let c₁ : ℝ := (M : ℝ) / η_b; let c₂ : ℝ := 1 / η_b
  have hc₁ : 0 ≤ c₁ := (div_pos (Nat.cast_pos.2 hM_pos) hη_b_pos).le
  have hc₂ : 0 ≤ c₂ := (div_pos zero_lt_one hη_b_pos).le
  let k : ℕ := r + 3; have hk_gt1 : 1 < k := by omega
  obtain ⟨q_int, w_ε, w_init, hq_pos, hconv⟩ := exists_eps_cycle_of_hyperbolic_2d hℓ hN_b hy_b hx_b
    hwstar_min hhess_gap hp_wstar hq_wstar hc₁ hc₂ hγ.1 hk_gt1 hη_b_pos hfp0 hoff0 hinj0 hnorm0
  let ε₀ : ℝ := Real.sqrt (η_b / ((q_int : ℝ) * (N_b : ℝ)))
  have hε₀_sq : ε₀ ^ 2 = η_b / ((q_int : ℝ) * (N_b : ℝ)) := Real.sq_sqrt (by positivity)
  have hε₀_pos : 0 < ε₀ := Real.sqrt_pos.2 (by positivity)
  let N : ℕ := q_int * N_b + M + 1
  let x : Fin N → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if i.1 < q_int * N_b then x_b ⟨i.1 % N_b, Nat.mod_lt i.1 hN_b⟩
    else if i.1 < q_int * N_b + M then (ε₀ ^ 2)⁻¹ • p else (ε₀ ^ 2)⁻¹ • q
  let y : Fin N → ℝ := fun _ ↦ 1
  have hN_pos : 0 < N := by omega
  have hy_bin : IsBinaryLabels y := fun _ ↦ Or.inl rfl
  have hx_nonsep : IsNonSeparable x y := by
    rw [isNonSeparable_iff]; intro w
    obtain ⟨j, hj⟩ := (isNonSeparable_iff x_b (fun _ ↦ 1)).1
      (twoDimAxisDataset_nonSeparable (by omega) hK (by decide) (by decide)) w
    have hlt : j.1 < q_int * N_b := Nat.lt_of_lt_of_le j.isLt (Nat.le_mul_of_pos_left N_b hq_pos)
    have hmod : j.1 % N_b = j.1 := Nat.mod_eq_of_lt j.isLt
    exact ⟨⟨j.1, by omega⟩, by simpa [x, y, hlt, hmod] using hj⟩
  have hx_full : IsFullRankFeatures x := by
    rw [isFullRankFeatures_iff, eq_top_iff, ← (isFullRankFeatures_iff x_b).1 hx_b]
    refine Submodule.span_mono ?_; rintro v ⟨j, rfl⟩
    have hlt : j.1 < q_int * N_b := Nat.lt_of_lt_of_le j.isLt (Nat.le_mul_of_pos_left N_b hq_pos)
    have hmod : j.1 % N_b = j.1 := Nat.mod_eq_of_lt j.isLt
    exact ⟨⟨j.1, by omega⟩, by simp [x, hlt, hmod]⟩
  let α : ℝ := ((q_int * N_b : ℕ) : ℝ) / (N : ℝ); have hα_pos : 0 < α := by positivity
  have hL_eq : classificationLoss ℓ x y =
      fun w ↦ α * perturbedLoss2D ℓ x_b y_b p q c₁ c₂ ε₀ w := by
    ext w; rw [classificationLoss_apply, Fin.sum_univ_add, Fin.sum_univ_add]
    have h1 : (∑ i : Fin (q_int * N_b),
        ℓ (-y (Fin.castAdd 1 (Fin.castAdd M i)) * ⟪w, x (Fin.castAdd 1 (Fin.castAdd M i))⟫_ℝ)) =
        (q_int : ℝ) * ∑ j : Fin N_b, ℓ (-1 * ⟪w, x_b j⟫_ℝ) := by
      rw [show (fun i : Fin (q_int * N_b) ↦ ℓ (-y (Fin.castAdd 1 (Fin.castAdd M i)) *
          ⟪w, x (Fin.castAdd 1 (Fin.castAdd M i))⟫_ℝ)) =
          fun i ↦ ℓ (-1 * ⟪w, x_b ⟨i.1 % N_b, Nat.mod_lt i.1 hN_b⟩⟫_ℝ) from
        funext fun i ↦ by simp [x, y, i.isLt]]
      exact sum_tiled_axis2d hN_b x_b q_int (fun v ↦ ℓ (-1 * ⟪w, v⟫_ℝ))
    have h2 : (∑ i : Fin M, ℓ (-y (Fin.castAdd 1 (Fin.natAdd (q_int * N_b) i)) *
        ⟪w, x (Fin.castAdd 1 (Fin.natAdd (q_int * N_b) i))⟫_ℝ)) =
        (M : ℝ) * ℓ (-⟪p, w⟫_ℝ / ε₀ ^ 2) := by
      rw [show (fun i : Fin M ↦ ℓ (-y (Fin.castAdd 1 (Fin.natAdd (q_int * N_b) i)) *
          ⟪w, x (Fin.castAdd 1 (Fin.natAdd (q_int * N_b) i))⟫_ℝ)) =
          fun _ ↦ ℓ (-⟪p, w⟫_ℝ / ε₀ ^ 2) from funext fun i ↦ by
        have h1' : ¬ (q_int * N_b + i.1 < q_int * N_b) := by omega
        have h2' : q_int * N_b + i.1 < q_int * N_b + M := by omega
        simp only [x, y, Fin.val_castAdd, Fin.val_natAdd, h1', ite_false, h2', ite_true,
          real_inner_smul_right, real_inner_comm w p, div_eq_mul_inv]; congr 1; ring]
      simp
    have h3 : (∑ i : Fin 1, ℓ (-y (Fin.natAdd (q_int * N_b + M) i) *
        ⟪w, x (Fin.natAdd (q_int * N_b + M) i)⟫_ℝ)) = ℓ (-⟪q, w⟫_ℝ / ε₀ ^ 2) := by
      rw [Fin.sum_univ_one]
      have h1' : ¬ (q_int * N_b + M + 0 < q_int * N_b) := by omega
      have h2' : ¬ (q_int * N_b + M + 0 < q_int * N_b + M) := by omega
      simp only [x, y, Fin.val_natAdd, Fin.val_zero, h1', ite_false, h2',
        real_inner_smul_right, real_inner_comm w q, div_eq_mul_inv]; congr 1; ring
    rw [h1, h2, h3, perturbedLoss2D_apply, ellEps2D_of_ne_zero ℓ p hε₀_pos.ne',
      ellEps2D_of_ne_zero ℓ q hε₀_pos.ne', classificationLoss_apply]
    have hη_ne : η_b ≠ 0 := hη_b_pos.ne'
    have hc1e : c₁ * ε₀ ^ 2 = (M : ℝ) / ((q_int : ℝ) * (N_b : ℝ)) := by
      dsimp only [c₁]; rw [hε₀_sq]; field_simp [hη_ne]
    have hc2e : c₂ * ε₀ ^ 2 = 1 / ((q_int : ℝ) * (N_b : ℝ)) := by
      dsimp only [c₂]; rw [hε₀_sq]; field_simp [hη_ne]
    have hqN_ne : (q_int : ℝ) * (N_b : ℝ) ≠ 0 := by positivity
    have hNb_ne : (N_b : ℝ) ≠ 0 := by positivity
    calc (N : ℝ)⁻¹ * ((q_int : ℝ) * ∑ j : Fin N_b, ℓ (-1 * ⟪w, x_b j⟫_ℝ) +
            (M : ℝ) * ℓ (-⟪p, w⟫_ℝ / ε₀ ^ 2) + ℓ (-⟪q, w⟫_ℝ / ε₀ ^ 2))
        = (((q_int : ℝ) * (N_b : ℝ)) / (N : ℝ)) *
            ((N_b : ℝ)⁻¹ * ∑ j : Fin N_b, ℓ (-y_b j * ⟪w, x_b j⟫_ℝ) +
              (c₁ * ε₀ ^ 2) * ℓ (-⟪p, w⟫_ℝ / ε₀ ^ 2) +
              (c₂ * ε₀ ^ 2) * ℓ (-⟪q, w⟫_ℝ / ε₀ ^ 2)) := by
            rw [hc1e, hc2e]; dsimp only [y_b]; field_simp [hqN_ne, hNb_ne]
      _ = α * ((N_b : ℝ)⁻¹ * ∑ j : Fin N_b, ℓ (-y_b j * ⟪w, x_b j⟫_ℝ) +
            c₁ * (ε₀ ^ 2 * ℓ (-⟪p, w⟫_ℝ / ε₀ ^ 2)) +
            c₂ * (ε₀ ^ 2 * ℓ (-⟪q, w⟫_ℝ / ε₀ ^ 2))) := by dsimp only [α]; push_cast; ring
  let L_ε := perturbedLoss2D ℓ x_b y_b p q c₁ c₂ ε₀
  have hL_ε_cd : ContDiff ℝ 2 L_ε := by
    rw [show L_ε = fun w ↦ classificationLoss ℓ x_b y_b w +
        c₁ * ellEps2D ℓ p ε₀ w + c₂ * ellEps2D ℓ q ε₀ w from
      funext (perturbedLoss2D_apply ℓ x_b y_b p q c₁ c₂ ε₀)]
    exact ((classificationLoss_contDiff_two hℓ.contDiff_two x_b y_b).add (contDiff_const.mul
      ((ellEps2D_contDiff_of_ne_zero hℓ p hε₀_pos.ne').of_le (by norm_num)))).add
      (contDiff_const.mul ((ellEps2D_contDiff_of_ne_zero hℓ q hε₀_pos.ne').of_le (by norm_num)))
  let wstar := perturbedMinimizer2D ℓ x_b y_b p q c₁ c₂ ε₀
  have hmin : IsMinOn (classificationLoss ℓ x y) Set.univ wstar := fun w _ ↦ by
    change classificationLoss ℓ x y wstar ≤ classificationLoss ℓ x y w
    rw [hL_eq]; exact mul_le_mul_of_nonneg_left (perturbedMinimizer2D_isMinOn hℓ hN_b hy_b hx_b
      hwstar_min p q hc₁ hc₂ ε₀ (mem_univ w)) hα_pos.le
  have hmax_ε_pos : 0 < maxHessianEig zero_lt_two L_ε wstar :=
    perturbedLoss2D_maxHessianEig_pos hℓ hN_b hy_b hx_b p q hc₁ hc₂
      ((mem_twoDimOffKink_iff p q _).2 ⟨fun h ↦ hε₀_pos.ne' h.1, fun h ↦ hε₀_pos.ne' h.1⟩)
  have hgd_eq : gdStep (classificationLoss ℓ x y)
      (γ / maxHessianEig zero_lt_two (classificationLoss ℓ x y) wstar) =
      perturbedGDMap2D ℓ x_b y_b p q c₁ c₂ γ ε₀ := by
    ext w
    have hgrad : gradient (classificationLoss ℓ x y) w = α • gradient L_ε w := by
      have hg := (hL_ε_cd.differentiable (by norm_num) w).hasGradientAt
      have hfd := (hasGradientAt_iff_hasFDerivAt.mp hg).const_mul α
      have hmul_g : HasGradientAt (fun u ↦ α * L_ε u) (α • gradient L_ε w) w :=
        hasGradientAt_iff_hasFDerivAt.mpr (hfd.congr_fderiv (by
          ext v; simp))
      rw [← hL_eq] at hmul_g; exact hmul_g.gradient
    have hmax : maxHessianEig zero_lt_two (classificationLoss ℓ x y) wstar =
        α * maxHessianEig zero_lt_two L_ε wstar :=
      maxHessianEig_const_mul_fin2 hα_pos (classificationLoss_contDiff_two hℓ.contDiff_two x y)
        hL_ε_cd (fun u ↦ congrFun hL_eq u) wstar
    rw [gdStep_apply, hgrad, hmax, smul_smul,
      show (γ / (α * maxHessianEig zero_lt_two L_ε wstar)) * α =
        γ / maxHessianEig zero_lt_two L_ε wstar by field_simp [hα_pos.ne', hmax_ε_pos.ne'],
      ← gdStep_apply, ← perturbedStepSize2D_apply,
      ← perturbedGDMap2D_eq_gdStep_of_ne_zero hℓ x_b y_b p q c₁ c₂ γ hε₀_pos.ne' w]
  refine ⟨N, x, y, wstar, w_init, k,
    fun t : Fin k ↦ (perturbedGDMap2D ℓ x_b y_b p q c₁ c₂ γ ε₀)^[t.1] w_ε,
    hN_pos, hy_bin, hx_nonsep, hx_full, hmin, ?_⟩
  dsimp only; rw [hgd_eq]; exact hconv

end Papers.arxiv_2406_05033
