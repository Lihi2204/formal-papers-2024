/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lahcen El Bourkhissi, Ion Necoara,
   "Complexity of linearized quadratic penalty for optimization with nonlinear equality
   constraints", arXiv:2402.15639 (v2), https://arxiv.org/abs/2402.15639, DOI:
   https://doi.org/10.1007/s10898-024-01456-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.WeaklyConvex
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Papers.arxiv_2402_15639.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Linearized Quadratic Penalty Method: Smoothness, Descent, and Boundedness

Formalization of `arXiv:2402.15639v2` (`revision4_corrected.tex`): penalty smoothness on `S`
(`deltaF`, `lipschitzPenaltyConst`, `isLipschitzGradOn_penaltyFn`,
`penaltyFn_quadratic_upper_bound`), Taylor residual and feasibility energy bounds
(`norm_taylor_residual_F_le_half`, `rho_mul_norm_F_le`), adaptive descent Lemma 2 (`\label{lemma3}`,
`lqp_descent_of_quad_upper_bound`, `lqp_descent_of_ge_adaptiveBeta`), Algorithm 2 backtracking
(`\label{backtracking}`, `\eqref{bar_gamma}`, `BacktrackAccepts`, `backtrack_terminates`,
`backtrack_seq_le_betaBar`), Lyapunov boundedness (`\eqref{ine10}`, `\eqref{important}`,
`penaltyFn_init_le`, `lyapunov_bounded`, `rho_half_mul_norm_F_sq_le`), Lemma 3 gradient bounds
(`\label{bounded_gradient}`, `norm_penaltyGrad_succ_le_quad`, `norm_penaltyGrad_succ_le`),
LICQ/normal-cone bounds (`\label{remark_LICQ}`, `exists_pos_licq_const`,
`exists_pos_licq_norm_F_le`, `normalCone_univ_eq_singleton_zero`,
`infDist_neg_adjoint_normalCone_univ`), and Case-1 counterexamples `assumption2Raw_not_lemma3`,
`assumption2Raw_not_bounded_gradient` (see `README.md` `## Formalization Notes`).
-/

public section

namespace TauCeti
export PaperLib.Optimization (IsLipschitzGradOn)
end TauCeti

namespace Papers.arxiv_2402_15639

open Filter Metric Set Topology
open scoped RealInnerProductSpace

noncomputable section

section Constants

/-- Supremum `\Delta_F = \sup_{x \in S} \|F(x)\|` of the constraint norm over `S`. -/
@[expose] def deltaF {E G : Type*} [Norm G] (F : E → G) (S : Set E) : ℝ :=
  sSup ((fun x ↦ ‖F x‖) '' S)

theorem deltaF_def {E G : Type*} [Norm G] (F : E → G) (S : Set E) :
    deltaF F S = sSup ((fun x ↦ ‖F x‖) '' S) := rfl

/-- Penalty gradient Lipschitz constant `L_f + ρ * (L_F * Δ_F + M_F^2)` on compact convex `S`. -/
@[expose] def lipschitzPenaltyConst (M_F L_f L_F ρ Δ_F : ℝ) : ℝ :=
  L_f + ρ * (L_F * Δ_F + M_F ^ 2)

theorem lipschitzPenaltyConst_def (M_F L_f L_F ρ Δ_F : ℝ) :
    lipschitzPenaltyConst M_F L_f L_F ρ Δ_F = L_f + ρ * (L_F * Δ_F + M_F ^ 2) := rfl

@[simp] theorem lipschitzPenaltyConst_apply (M_F L_f L_F ρ Δ_F : ℝ) :
    lipschitzPenaltyConst M_F L_f L_F ρ Δ_F = L_f + ρ * (L_F * Δ_F + M_F ^ 2) := rfl

theorem deltaF_nonneg {E G : Type*} [SeminormedAddCommGroup G] (F : E → G) (S : Set E) :
    0 ≤ deltaF F S :=
  Real.sSup_nonneg fun _ ⟨x, _, hx⟩ ↦ hx ▸ norm_nonneg (F x)

theorem norm_apply_le_deltaF {E G : Type*} [TopologicalSpace E] [SeminormedAddCommGroup G]
    {F : E → G} {S : Set E} (hS : IsCompact S) (hF : Continuous F) {x : E} (hx : x ∈ S) :
    ‖F x‖ ≤ deltaF F S :=
  le_csSup (hS.image hF.norm).bddAbove ⟨x, hx, rfl⟩

theorem lipschitzPenaltyConst_pos {M_F L_f L_F ρ Δ_F : ℝ}
    (hM : 0 < M_F) (hLf : 0 < L_f) (hLF : 0 < L_F) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δ_F) :
    0 < lipschitzPenaltyConst M_F L_f L_F ρ Δ_F := by
  have h1 : 0 ≤ ρ * (L_F * Δ_F + M_F ^ 2) := by positivity
  rw [lipschitzPenaltyConst_apply]; linarith

end Constants

section ConstraintEnergyBound

/-- Adaptive constraint norm bound `\rho \|F(x)\| \le \sqrt{2\rho}\sqrt{P_\rho(x) - \bar{f}}`
under `Assumption1` (`revision4_corrected.tex:1703-1710`). -/
theorem rho_mul_norm_F_le {E G : Type*} [TopologicalSpace E] [Nonempty E]
    [SeminormedAddCommGroup G] {f : E → ℝ} {F : E → G} {ρ : ℝ}
    (hf : Continuous f) (h1 : Assumption1 f) (hρ : 0 ≤ ρ) (x : E) :
    ρ * ‖F x‖ ≤ Real.sqrt (2 * ρ) * Real.sqrt (penaltyFn f F ρ x - fInf f) := by
  have hfinf : fInf f ≤ f x := fInf_le hf h1 x
  have hpen : (ρ / 2) * ‖F x‖ ^ 2 ≤ penaltyFn f F ρ x - fInf f := by
    rw [penaltyFn_apply]; linarith
  have hsq : (ρ * ‖F x‖) ^ 2 ≤ (2 * ρ) * (penaltyFn f F ρ x - fInf f) :=
    (show (ρ * ‖F x‖) ^ 2 = (2 * ρ) * ((ρ / 2) * ‖F x‖ ^ 2) by ring) ▸
      mul_le_mul_of_nonneg_left hpen (by linarith)
  calc ρ * ‖F x‖ = Real.sqrt ((ρ * ‖F x‖) ^ 2) :=
        (Real.sqrt_sq (mul_nonneg hρ (norm_nonneg _))).symm
    _ ≤ Real.sqrt ((2 * ρ) * (penaltyFn f F ρ x - fInf f)) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (2 * ρ) * Real.sqrt (penaltyFn f F ρ x - fInf f) := Real.sqrt_mul (by linarith) _

end ConstraintEnergyBound

section SmoothnessAndDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

private theorem norm_adjoint_apply_le (A : E →L[ℝ] G) (v : G) :
    ‖A.adjoint v‖ ≤ ‖A‖ * ‖v‖ := by
  have h := ContinuousLinearMap.le_opNorm A.adjoint v
  rwa [ContinuousLinearMap.adjoint.norm_map] at h

/-- Mean-value Lipschitz bound `‖F x - F y‖ ≤ M_F * ‖x - y‖` on convex `S`. -/
theorem norm_F_sub_le_of_assumption2 {f : E → ℝ} {F : E → G} {S : Set E} {M_F L_f L_F : ℝ}
    (h2 : Assumption2 f F S M_F L_f L_F) (hF : Differentiable ℝ F)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖F x - F y‖ ≤ M_F * ‖x - y‖ := by
  rcases h2 with ⟨hconv, _, _, _, _, _, hMF, _, _⟩
  exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hF z).hasFDerivAt.hasFDerivWithinAt) (fun z hz ↦ hMF z hz) hy hx

/-- Quadratic Taylor residual bound `‖F y - F x - J_F(x)(y - x)‖ ≤ (L_F / 2) * ‖y - x‖^2` on
convex `S` (`revision4_corrected.tex:1617, 1701`). -/
theorem norm_taylor_residual_F_le_half {f : E → ℝ} {F : E → G} {S : Set E} {M_F L_f L_F : ℝ}
    (h2 : Assumption2 f F S M_F L_f L_F) (hF : Differentiable ℝ F)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖F y - F x - fderiv ℝ F x (y - x)‖ ≤ (L_F / 2) * ‖y - x‖ ^ 2 := by
  rcases h2 with ⟨hconv, _, _, _, hLF_pos, _, _, hJF, _⟩
  let r : G := F y - F x - fderiv ℝ F x (y - x)
  by_cases hr : r = 0
  · change ‖r‖ ≤ (L_F / 2) * ‖y - x‖ ^ 2; rw [hr, norm_zero]; positivity
  · have hr_pos : 0 < ‖r‖ := norm_pos_iff.2 hr
    let u : G := (‖r‖⁻¹) • r
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
    have hu_inner : ⟪u, r⟫ = ‖r‖ := by
      simp [u, real_inner_smul_left, sq, ← mul_assoc, inv_mul_cancel₀ hr_pos.ne']
    let g : ℝ → G := fun s ↦ F (x + s • (y - x)) - F x - s • fderiv ℝ F x (y - x)
    let φ : ℝ → ℝ := fun t ↦ ⟪u, g t⟫ - (L_F / 2) * ‖y - x‖ ^ 2 * t ^ 2
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
        (⟪u, fderiv ℝ F (x + t • (y - x)) (y - x) - fderiv ℝ F x (y - x)⟫ -
          L_F * ‖y - x‖ ^ 2 * t) t := fun t ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
        simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
      have hlin : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ F x (y - x)) (fderiv ℝ F x (y - x)) t := by
        simpa using (hasDerivAt_id t).smul_const (fderiv ℝ F x (y - x))
      have hinner := (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt t
        ((((hF (x + t • (y - x))).hasFDerivAt.comp_hasDerivAt t hline).sub_const (F x)).sub hlin)
      have hquad : HasDerivAt (fun s : ℝ ↦ (L_F / 2) * ‖y - x‖ ^ 2 * s ^ 2)
          (L_F * ‖y - x‖ ^ 2 * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul ((L_F / 2) * ‖y - x‖ ^ 2) using 1; ring
      exact hinner.sub hquad
    have hφ_nonpos : ∀ t ∈ interior (Icc (0 : ℝ) 1), deriv φ t ≤ 0 := fun t ht ↦ by
      have ht_icc := interior_subset ht
      have hseg : x + t • (y - x) ∈ S := by
        rw [show x + t • (y - x) = (1 - t) • x + t • y by module]
        exact hconv hx hy (sub_nonneg.2 ht_icc.2) ht_icc.1 (by ring)
      rw [show deriv φ t = ⟪u, (fderiv ℝ F (x + t • (y - x)) - fderiv ℝ F x) (y - x)⟫ -
          L_F * ‖y - x‖ ^ 2 * t by simpa [sub_apply] using (hφ_deriv t).deriv]
      have hcs : ⟪u, (fderiv ℝ F (x + t • (y - x)) - fderiv ℝ F x) (y - x)⟫ ≤
          ‖(fderiv ℝ F (x + t • (y - x)) - fderiv ℝ F x) (y - x)‖ := by
        simpa [hu_norm] using real_inner_le_norm u _
      have hmul := (ContinuousLinearMap.le_opNorm
        (fderiv ℝ F (x + t • (y - x)) - fderiv ℝ F x) (y - x)).trans
        (mul_le_mul_of_nonneg_right ((hJF _ hseg x hx).trans_eq (by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_icc.1])) (norm_nonneg _))
      nlinarith
    have hle := antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt) hφ_nonpos
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
    have hφ0 : φ 0 = 0 := by simp [φ, g]
    have hφ1 : φ 1 = ‖r‖ - (L_F / 2) * ‖y - x‖ ^ 2 := by
      dsimp only [φ]
      rw [show g 1 = r by dsimp only [g, r]; rw [one_smul, one_smul, add_sub_cancel], hu_inner]
      simp
    linarith

/-- Under `Assumption2` on `S` and `0 ≤ ρ`, `penaltyGrad` is `L_{P_ρ}`-Lipschitz on `S`. -/
theorem norm_penaltyGrad_sub_le {f : E → ℝ} {F : E → G} {S : Set E} {M_F L_f L_F ρ : ℝ}
    (h2 : Assumption2 f F S M_F L_f L_F) (hF : Differentiable ℝ F)
    (hρ : 0 ≤ ρ) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖penaltyGrad f F ρ x - penaltyGrad f F ρ y‖ ≤
      lipschitzPenaltyConst M_F L_f L_F ρ (deltaF F S) * ‖x - y‖ := by
  rcases h2.2 with ⟨hcomp, hMF_pos, _, hLF_pos, hgrad, hMF, hJF, _⟩
  have hFx_le := norm_apply_le_deltaF hcomp hF.continuous hx
  have hFy_sub := norm_F_sub_le_of_assumption2 h2 hF hx hy
  have hsplit : penaltyGrad f F ρ x - penaltyGrad f F ρ y =
      (gradient f x - gradient f y) +
      ρ • ((fderiv ℝ F x - fderiv ℝ F y).adjoint (F x)) +
      ρ • ((fderiv ℝ F y).adjoint (F x - F y)) := by
    simp only [penaltyGrad_apply, map_sub, sub_apply, smul_sub]; abel
  have t1 := hgrad x hx y hy
  have t2 : ‖ρ • ((fderiv ℝ F x - fderiv ℝ F y).adjoint (F x))‖ ≤
      ρ * (L_F * deltaF F S) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg hρ]
    nlinarith [mul_le_mul_of_nonneg_left ((norm_adjoint_apply_le _ (F x)).trans
      (mul_le_mul (hJF x hx y hy) hFx_le (norm_nonneg _)
        (mul_nonneg hLF_pos.le (norm_nonneg _)))) hρ]
  have t3 : ‖ρ • ((fderiv ℝ F y).adjoint (F x - F y))‖ ≤ ρ * M_F ^ 2 * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg hρ]
    nlinarith [mul_le_mul_of_nonneg_left ((norm_adjoint_apply_le _ (F x - F y)).trans
      (mul_le_mul (hMF y hy) hFy_sub (norm_nonneg _) hMF_pos.le)) hρ]
  have htri : ‖penaltyGrad f F ρ x - penaltyGrad f F ρ y‖ ≤ ‖gradient f x - gradient f y‖ +
      ‖ρ • ((fderiv ℝ F x - fderiv ℝ F y).adjoint (F x))‖ +
      ‖ρ • ((fderiv ℝ F y).adjoint (F x - F y))‖ := hsplit ▸ norm_add₃_le
  rw [lipschitzPenaltyConst_apply]; nlinarith [t1, t2, t3, htri]

/-- Smoothness of `penaltyFn` on `S` packaged as `TauCeti.IsLipschitzGradOn`. -/
theorem isLipschitzGradOn_penaltyFn {f : E → ℝ} {F : E → G} {S : Set E} {M_F L_f L_F ρ : ℝ}
    (h2 : Assumption2 f F S M_F L_f L_F) (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hρ : 0 ≤ ρ) :
    TauCeti.IsLipschitzGradOn (lipschitzPenaltyConst M_F L_f L_F ρ (deltaF F S))
      (penaltyFn f F ρ) (penaltyGrad f F ρ) S := by
  rw [PaperLib.Optimization.isLipschitzGradOn_def]
  exact ⟨(lipschitzPenaltyConst_pos h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1 hρ (deltaF_nonneg F S)).le,
    fun x _ ↦ (hasGradientAt_penaltyFn (hf x) (hF x)).hasFDerivAt,
    fun _ hx _ hy ↦ norm_penaltyGrad_sub_le h2 hF hρ hx hy⟩

/-- Quadratic smoothness upper bound for `penaltyFn` on convex compact `S`. -/
theorem penaltyFn_quadratic_upper_bound {f : E → ℝ} {F : E → G} {S : Set E}
    {M_F L_f L_F ρ : ℝ} (h2 : Assumption2 f F S M_F L_f L_F)
    (hf : Differentiable ℝ f) (hF : Differentiable ℝ F) (hρ : 0 ≤ ρ)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    penaltyFn f F ρ y ≤ penaltyFn f F ρ x + ⟪penaltyGrad f F ρ x, y - x⟫ +
      (lipschitzPenaltyConst M_F L_f L_F ρ (deltaF F S) / 2) * ‖y - x‖ ^ 2 :=
  (isLipschitzGradOn_penaltyFn h2 hf hF hρ).apply_le_add_inner_add_div_norm_sq h2.1 hx hy

/-- Descent `\eqref{decrease}` from any quadratic majorization bound with parameter `β > 0`. -/
theorem lqp_descent_of_quad_upper_bound [FiniteDimensional ℝ E]
    {f : E → ℝ} {F : E → G} {ρ β : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 < β) {x : E}
    (hquad : penaltyFn f F ρ (lqpStep f F ρ β x) ≤
      penaltyFn f F ρ x + ⟪penaltyGrad f F ρ x, lqpStep f F ρ β x - x⟫ +
        (β / 2) * ‖lqpStep f F ρ β x - x‖ ^ 2) :
    penaltyFn f F ρ (lqpStep f F ρ β x) ≤
      penaltyFn f F ρ x - (β / 2) * ‖lqpStep f F ρ β x - x‖ ^ 2 := by
  have hinner := inner_penaltyGrad_lqpStep_sub (f := f) (F := F) hρ hβ x
  have hnonneg : 0 ≤ ρ * ‖fderiv ℝ F x (lqpStep f F ρ β x - x)‖ ^ 2 := by positivity
  linarith

private theorem lqp_init_decrease [FiniteDimensional ℝ E]
    {f : E → ℝ} {F : E → G} {ρ β : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 < β) (x : E) :
    linearizedPenalty f F ρ (lqpStep f F ρ β x) x ≤
      penaltyFn f F ρ x - β * ‖lqpStep f F ρ β x - x‖ ^ 2 := by
  have hrx : regLinearizedPenalty f F ρ β x x = penaltyFn f F ρ x := by
    simp [regLinearizedPenalty_apply, linearizedPenalty_apply, penaltyFn_apply]
  have hrx1 : regLinearizedPenalty f F ρ β (lqpStep f F ρ β x) x =
      linearizedPenalty f F ρ (lqpStep f F ρ β x) x + (β / 2) * ‖lqpStep f F ρ β x - x‖ ^ 2 := by
    simp [regLinearizedPenalty_apply]
  have hnn : 0 ≤ (ρ / 2) * ‖fderiv ℝ F x (x - lqpStep f F ρ β x)‖ ^ 2 := by positivity
  have hexp := regLinearizedPenalty_sub_lqpStep (f := f) (F := F) hρ hβ x x
  rw [hrx, hrx1, norm_sub_rev x (lqpStep f F ρ β x)] at hexp; linarith

/-- **Lemma 2 (`\label{lemma3}`, `revision4_corrected.tex:376-380`, proof `1593-1662`)**:
under `Assumption1` and `Assumption2`, any `β ≥ adaptiveBetaBound L_f L_F ρ (fInf f) (P_ρ(x))`
with `x, lqpStep f F ρ β x ∈ S` satisfies `\eqref{decrease}`. -/
theorem lqp_descent_of_ge_adaptiveBeta [FiniteDimensional ℝ E]
    {f : E → ℝ} {F : E → G} {S : Set E}
    {M_F L_f L_F ρ β : ℝ} (h1 : Assumption1 f) (h2 : Assumption2 f F S M_F L_f L_F)
    (hf : Differentiable ℝ f) (hF : Differentiable ℝ F) (hρ : 0 ≤ ρ) (hβ : 0 < β) {x : E}
    (hβ_ge : adaptiveBetaBound L_f L_F ρ (fInf f) (penaltyFn f F ρ x) ≤ β)
    (hx : x ∈ S) (hx_next : lqpStep f F ρ β x ∈ S) :
    penaltyFn f F ρ (lqpStep f F ρ β x) ≤
      penaltyFn f F ρ x - (β / 2) * ‖lqpStep f F ρ β x - x‖ ^ 2 := by
  let x1 := lqpStep f F ρ β x
  let d := x1 - x
  let lF := linCon F x1 x
  rcases h2.2 with ⟨_, _, hLf_pos, hLF_pos, hgrad, _, _, _⟩
  have hf_lip : TauCeti.IsLipschitzGradOn L_f f (gradient f) S := by
    rw [PaperLib.Optimization.isLipschitzGradOn_def]
    exact ⟨hLf_pos.le, fun z _ ↦ (hf z).hasGradientAt.hasFDerivAt, hgrad⟩
  have hf_quad : f x1 ≤ linObj f x1 x + (L_f / 2) * ‖d‖ ^ 2 := by
    simpa [linObj_apply, d] using hf_lip.apply_le_add_inner_add_div_norm_sq h2.1 hx hx_next
  have hinit_dec := lqp_init_decrease (f := f) (F := F) hρ hβ x
  change linearizedPenalty f F ρ x1 x ≤ penaltyFn f F ρ x - β * ‖d‖ ^ 2 at hinit_dec
  have hfx1_ge : fInf f ≤ f x1 := fInf_le hf.continuous h1 x1
  have hPx_ge : 0 ≤ penaltyFn f F ρ x - fInf f := by
    rw [penaltyFn_apply]
    linarith [fInf_le hf.continuous h1 x, show 0 ≤ (ρ / 2) * ‖F x‖ ^ 2 by positivity]
  have hL_f_le : L_f ≤ β := by
    have : 0 ≤ L_F * Real.sqrt (2 * ρ) * Real.sqrt (penaltyFn f F ρ x - fInf f) := by positivity
    rw [adaptiveBetaBound_apply] at hβ_ge; linarith
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · change penaltyFn f F 0 x1 ≤ penaltyFn f F 0 x - (β / 2) * ‖d‖ ^ 2
    simp only [penaltyFn_apply, linearizedPenalty_eq_linObj_linCon, zero_div, zero_mul,
      add_zero] at hinit_dec ⊢
    nlinarith [sq_nonneg ‖d‖]
  · rcases eq_or_lt_of_le hL_f_le with hβ_eq | hL_f_lt
    · have hsqrt_le : L_F * Real.sqrt (2 * ρ) * Real.sqrt (penaltyFn f F ρ x - fInf f) ≤ 0 := by
        rw [adaptiveBetaBound_apply] at hβ_ge; linarith
      have hrt0 := le_antisymm (nonpos_of_mul_nonpos_right hsqrt_le
        (mul_pos hLF_pos (Real.sqrt_pos.2 (by linarith)))) (Real.sqrt_nonneg _)
      have hPx_eq : penaltyFn f F ρ x = fInf f := sub_eq_zero.1 ((Real.sqrt_eq_zero hPx_ge).1 hrt0)
      have hlF_nn : 0 ≤ (ρ / 2) * ‖linCon F x1 x‖ ^ 2 := by positivity
      rw [hβ_eq] at hf_quad; rw [linearizedPenalty_eq_linObj_linCon] at hinit_dec
      have hd0 := le_antisymm (nonpos_of_mul_nonpos_right (by linarith) (half_pos hβ))
        (sq_nonneg ‖d‖)
      have hx_eq : x1 = x := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hd0))
      change penaltyFn f F ρ x1 ≤ penaltyFn f F ρ x - (β / 2) * ‖x1 - x‖ ^ 2
      rw [hx_eq, sub_self, norm_zero]; norm_num
    · have hdiff_pos : 0 < β - L_f := sub_pos.2 hL_f_lt
      have hres_F : ‖F x1 - lF‖ ≤ (L_F / 2) * ‖d‖ ^ 2 := by
        simpa only [lF, linCon_apply, sub_add_eq_sub_sub] using
          norm_taylor_residual_F_le_half h2 hF hx hx_next
      have hfeas_le : (ρ / 2) * ‖F x1‖ ^ 2 - (ρ / 2) * ‖lF‖ ^ 2 ≤
          ρ * ‖lF‖ * ((L_F / 2) * ‖d‖ ^ 2) + (ρ / 2) * ((L_F / 2) * ‖d‖ ^ 2) ^ 2 := by
        have hnsq : ‖F x1‖ ^ 2 = ‖lF‖ ^ 2 + 2 * ⟪lF, F x1 - lF⟫ + ‖F x1 - lF‖ ^ 2 := by
          calc ‖F x1‖ ^ 2 = ‖lF + (F x1 - lF)‖ ^ 2 := by rw [add_sub_cancel]
            _ = _ := norm_add_sq_real _ _
        have hinner := (real_inner_le_norm lF (F x1 - lF)).trans
          (mul_le_mul_of_nonneg_left hres_F (norm_nonneg _))
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hres_F 2, hρ_pos.le]
      have hrho_lF : ρ * ‖lF‖ ≤ (β - L_f) / L_F - L_F * ρ * ‖d‖ ^ 2 := by
        have hden : 0 < 2 * L_F * (β - L_f) := by positivity
        have hamgm : ρ * ‖lF‖ - (β - L_f) / (2 * L_F) ≤
            (L_F * ρ / (β - L_f)) * ((ρ / 2) * ‖lF‖ ^ 2) := by
          have hgap : (L_F * ρ / (β - L_f)) * ((ρ / 2) * ‖lF‖ ^ 2) -
              (ρ * ‖lF‖ - (β - L_f) / (2 * L_F)) =
              (L_F * ρ * ‖lF‖ - (β - L_f)) ^ 2 / (2 * L_F * (β - L_f)) := by field_simp; ring
          linarith [div_nonneg (sq_nonneg (L_F * ρ * ‖lF‖ - (β - L_f))) hden.le]
        have hlF_sq : (ρ / 2) * ‖lF‖ ^ 2 ≤ (penaltyFn f F ρ x - fInf f) - (β - L_f) * ‖d‖ ^ 2 := by
          have : linearizedPenalty f F ρ x1 x = linObj f x1 x + (ρ / 2) * ‖lF‖ ^ 2 := rfl
          nlinarith [sq_nonneg ‖d‖]
        have hmul := mul_le_mul_of_nonneg_left hlF_sq (show 0 ≤ L_F * ρ / (β - L_f) by positivity)
        have hcancel : (L_F * ρ / (β - L_f)) * ((β - L_f) * ‖d‖ ^ 2) = L_F * ρ * ‖d‖ ^ 2 := by
          field_simp [hdiff_pos.ne']
        have hbeta : (L_F * ρ / (β - L_f)) * (penaltyFn f F ρ x - fInf f) ≤
            (β - L_f) / (2 * L_F) := by
          rw [adaptiveBetaBound_apply] at hβ_ge
          have h1' : L_F * Real.sqrt (2 * ρ) * Real.sqrt (penaltyFn f F ρ x - fInf f) ≤
              β - L_f := by linarith
          have hpow := pow_le_pow_left₀ (by positivity) h1' 2
          rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hPx_ge] at hpow
          have hgap : (β - L_f) / (2 * L_F) -
              (L_F * ρ / (β - L_f)) * (penaltyFn f F ρ x - fInf f) =
              ((β - L_f) ^ 2 - L_F ^ 2 * (2 * ρ) * (penaltyFn f F ρ x - fInf f)) /
                (2 * L_F * (β - L_f)) := by field_simp
          linarith [div_nonneg (sub_nonneg.2 hpow) hden.le]
        linarith [show (β - L_f) / (2 * L_F) + (β - L_f) / (2 * L_F) = (β - L_f) / L_F by ring]
      have hfeas_final : (ρ / 2) * ‖F x1‖ ^ 2 - (ρ / 2) * ‖lF‖ ^ 2 ≤ ((β - L_f) / 2) * ‖d‖ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hrho_lF (show 0 ≤ (L_F / 2) * ‖d‖ ^ 2 by positivity)
        have hrew : ((β - L_f) / L_F - L_F * ρ * ‖d‖ ^ 2) * ((L_F / 2) * ‖d‖ ^ 2) =
            ((β - L_f) / 2) * ‖d‖ ^ 2 - (ρ * L_F ^ 2 / 2) * ‖d‖ ^ 4 := by field_simp [hLF_pos.ne']
        have hnn : 0 ≤ (3 * ρ * L_F ^ 2 / 8) * ‖d‖ ^ 4 := by positivity
        nlinarith [show (ρ / 2) * ((L_F / 2) * ‖d‖ ^ 2) ^ 2 = (ρ * L_F ^ 2 / 8) * ‖d‖ ^ 4 by ring]
      have hpen_diff : penaltyFn f F ρ x1 - linearizedPenalty f F ρ x1 x =
          (f x1 - linObj f x1 x) + ((ρ / 2) * ‖F x1‖ ^ 2 - (ρ / 2) * ‖lF‖ ^ 2) := by
        simp only [penaltyFn_apply, linearizedPenalty_eq_linObj_linCon, lF]; ring
      change penaltyFn f F ρ x1 ≤ penaltyFn f F ρ x - (β / 2) * ‖d‖ ^ 2; linarith

end SmoothnessAndDescent

section Backtracking

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Acceptance predicate `\eqref{decrease}` for Algorithm 2. -/
@[expose] def BacktrackAccepts (f : E → ℝ) (F : E → G) (ρ β : ℝ) (x : E) : Prop :=
  penaltyFn f F ρ (lqpStep f F ρ β x) ≤
    penaltyFn f F ρ x - (β / 2) * ‖lqpStep f F ρ β x - x‖ ^ 2

theorem backtrackAccepts_def (f : E → ℝ) (F : E → G) (ρ β : ℝ) (x : E) :
    BacktrackAccepts f F ρ β x =
      (penaltyFn f F ρ (lqpStep f F ρ β x) ≤
        penaltyFn f F ρ x - (β / 2) * ‖lqpStep f F ρ β x - x‖ ^ 2) := rfl

@[simp] theorem backtrackAccepts_iff {f : E → ℝ} {F : E → G} {ρ β : ℝ} {x : E} :
    BacktrackAccepts f F ρ β x ↔
      penaltyFn f F ρ (lqpStep f F ρ β x) ≤
        penaltyFn f F ρ x - (β / 2) * ‖lqpStep f F ρ β x - x‖ ^ 2 := Iff.rfl

/-- **Algorithm 2 termination & bound**: geometric backtracking with
`μ > 1` and `β₀ > 0` terminates at a least `i₀ : ℕ` satisfying `BacktrackAccepts` and
`μ ^ i₀ * β₀ ≤ max β₀ (μ * adaptiveBetaBound L_f L_F ρ (fInf f) (penaltyFn f F ρ x))`. -/
theorem backtrack_terminates {f : E → ℝ} {F : E → G} {S : Set E}
    {M_F L_f L_F ρ μ β₀ : ℝ} (h1 : Assumption1 f) (h2 : Assumption2 f F S M_F L_f L_F)
    (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hρ : 0 ≤ ρ) (hμ : 1 < μ) (hβ₀ : 0 < β₀) {x : E} (hx : x ∈ S)
    (hstay : ∀ i : ℕ, lqpStep f F ρ (μ ^ i * β₀) x ∈ S) :
    ∃ i₀ : ℕ, BacktrackAccepts f F ρ (μ ^ i₀ * β₀) x ∧
      (∀ j < i₀, ¬ BacktrackAccepts f F ρ (μ ^ j * β₀) x) ∧
      μ ^ i₀ * β₀ ≤
        max β₀ (μ * adaptiveBetaBound L_f L_F ρ (fInf f) (penaltyFn f F ρ x)) := by
  let L := adaptiveBetaBound L_f L_F ρ (fInf f) (penaltyFn f F ρ x)
  have hex : ∃ i : ℕ, BacktrackAccepts f F ρ (μ ^ i * β₀) x := by
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (L / β₀) hμ
    have hge : L ≤ μ ^ i * β₀ := by
      have := mul_le_mul_of_nonneg_right hi.le hβ₀.le; rwa [div_mul_cancel₀ L hβ₀.ne'] at this
    exact ⟨i, lqp_descent_of_ge_adaptiveBeta h1 h2 hf hF hρ
      (mul_pos (pow_pos (zero_lt_one.trans hμ) i) hβ₀) hge hx (hstay i)⟩
  classical
  let i₀ := Nat.find hex
  refine ⟨i₀, Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj, ?_⟩
  rcases Nat.eq_zero_or_pos i₀ with hi0 | hipos
  · simp only [hi0, pow_zero, one_mul]; exact le_max_left _ _
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
    have hfail := Nat.find_min hex (by omega : j < i₀)
    have hj_lt : μ ^ j * β₀ < L := by
      by_contra hge; push Not at hge
      exact hfail (lqp_descent_of_ge_adaptiveBeta h1 h2 hf hF hρ
        (mul_pos (pow_pos (zero_lt_one.trans hμ) j) hβ₀) hge hx (hstay j))
    rw [show μ ^ i₀ * β₀ = μ * (μ ^ j * β₀) by rw [hj, pow_succ', mul_assoc]]
    exact (mul_le_mul_of_nonneg_left hj_lt.le (zero_lt_one.trans hμ).le).trans (le_max_right _ _)

end Backtracking

section BacktrackingSeqBound

/-- **Equation `\eqref{bar_gamma}` (`revision4_corrected.tex:473-477`)**: uniform upper bound
`β k ≤ μ * adaptiveBetaBound L_f L_F ρ (fInf f) α` for all `k ≥ 1`. -/
theorem backtrack_seq_le_betaBar {E G : Type*} [Norm G]
    {f : E → ℝ} {F : E → G} {L_f L_F ρ α μ βUnder : ℝ} {x : ℕ → E} {β : ℕ → ℝ}
    (hμ : 1 < μ) (hβUnder : 0 < βUnder) (hLF : 0 ≤ L_F)
    (hP : ∀ k : ℕ, penaltyFn f F ρ (x k) ≤ α)
    (hunder : βUnder ≤ μ * adaptiveBetaBound L_f L_F ρ (fInf f) α)
    (hβ₀ : β 0 ≤ μ * (μ * adaptiveBetaBound L_f L_F ρ (fInf f) α))
    (hstep : ∀ k : ℕ, β (k + 1) ≤ max (max (β k / μ) βUnder)
      (μ * adaptiveBetaBound L_f L_F ρ (fInf f) (penaltyFn f F ρ (x k)))) :
    ∀ k ≥ 1, β k ≤ μ * adaptiveBetaBound L_f L_F ρ (fInf f) α := by
  let βBar := μ * adaptiveBetaBound L_f L_F ρ (fInf f) α
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  have hβBar_pos : 0 < βBar := hβUnder.trans_le hunder
  have hbound : ∀ k : ℕ, μ * adaptiveBetaBound L_f L_F ρ (fInf f) (penaltyFn f F ρ (x k)) ≤ βBar :=
    fun k ↦ mul_le_mul_of_nonneg_left (adaptiveBetaBound_mono hLF (hP k)) hμ_pos.le
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact (hstep 0).trans (max_le (max_le ((div_le_iff₀ hμ_pos).2
      (by simpa [βBar, mul_comm] using hβ₀)) hunder) (hbound 0))
  | succ m _ ih => exact (hstep m).trans (max_le (max_le
      ((div_le_div_of_nonneg_right ih hμ_pos.le).trans (div_le_self hβBar_pos.le hμ.le)) hunder)
      (hbound m))

end BacktrackingSeqBound

section InitBound

/-- Initial penalty bound `\eqref{ine10}`: under Assumption 3, `ρ > 0`, and
`\eqref{eq4}` (`‖F(x₀)‖^2 ≤ min 1 (2 c₀ / ρ)`), we have `P_ρ(x₀) ≤ αBar + c₀`. -/
theorem penaltyFn_init_le {E G : Type*} [SeminormedAddCommGroup G]
    {f : E → ℝ} {F : E → G} {alphaBar c₀ ρ : ℝ}
    (h3 : Assumption3 f F alphaBar) (hρ : 0 < ρ) {x₀ : E}
    (hx₀ : ‖F x₀‖ ^ 2 ≤ min 1 (2 * c₀ / ρ)) :
    penaltyFn f F ρ x₀ ≤ alphaBar + c₀ := by
  have hle1 : ‖F x₀‖ ^ 2 ≤ 1 := hx₀.trans (min_le_left _ _)
  have hf_le : f x₀ ≤ alphaBar := h3 x₀ (by nlinarith [norm_nonneg (F x₀)])
  have hle2 : ‖F x₀‖ ^ 2 ≤ 2 * c₀ / ρ := hx₀.trans (min_le_right _ _)
  have hpen : (ρ / 2) * ‖F x₀‖ ^ 2 ≤ c₀ :=
    (mul_le_mul_of_nonneg_left hle2 (half_pos hρ).le).trans_eq (by field_simp [hρ.ne'])
  rw [penaltyFn_apply]; linarith

end InitBound

section LyapunovAndGradientBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- **Equation `\eqref{important}` (`revision4_corrected.tex:450-453`)**: for any LQP sequence
starting from `x₀` satisfying `\eqref{eq4}` with `ρ > 0`, `penaltyInf f F ρ ≤ P_ρ(x_k) ≤ αBar + c₀`
for all `k : ℕ`. -/
theorem lyapunov_bounded {f : E → ℝ} {F : E → G} {alphaBar c₀ ρ βUnder : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ}
    (hf : Continuous f) (h1 : Assumption1 f) (h3 : Assumption3 f F alphaBar)
    (hρ : 0 < ρ) (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β) (k : ℕ) :
    penaltyInf f F ρ ≤ penaltyFn f F ρ (x k) ∧ penaltyFn f F ρ (x k) ≤ alphaBar + c₀ := by
  have hdec_all : ∀ m : ℕ, penaltyFn f F ρ (x m) ≤ penaltyFn f F ρ (x 0) := fun m ↦ by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have hβpos : 0 ≤ β (m + 1) :=
        (hlqp.2.1.trans_le (hlqp.2.2.1 (m + 1) (Nat.le_add_left 1 m))).le
      have hnn : 0 ≤ (β (m + 1) / 2) * ‖x (m + 1) - x m‖ ^ 2 := by positivity
      linarith [hlqp.2.2.2.2 m]
  exact ⟨penaltyInf_le hf h1 hρ.le (x k), (hdec_all k).trans (penaltyFn_init_le h3 hρ hx₀)⟩

/-- Uniform feasibility-residual bound `(ρ / 2) * ‖F (x k)‖^2 ≤ (alphaBar + c₀) - fInf f`
along any LQP sequence under `Assumption1`, `Assumption3`, and `0 < ρ`. -/
theorem rho_half_mul_norm_F_sq_le {f : E → ℝ} {F : E → G} {alphaBar c₀ ρ βUnder : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ}
    (hf : Continuous f) (h1 : Assumption1 f) (h3 : Assumption3 f F alphaBar)
    (hρ : 0 < ρ) (hx₀ : ‖F (x 0)‖ ^ 2 ≤ min 1 (2 * c₀ / ρ))
    (hlqp : IsLQPSequence f F ρ βUnder x β) (k : ℕ) :
    (ρ / 2) * ‖F (x k)‖ ^ 2 ≤ (alphaBar + c₀) - fInf f := by
  have hbound := (lyapunov_bounded hf h1 h3 hρ hx₀ hlqp k).2
  have hinf := fInf_le hf h1 (x k)
  rw [penaltyFn_apply] at hbound; linarith

private theorem norm_penaltyGrad_succ_aux {f : E → ℝ} {F : E → G} {S : Set E}
    {M_F L_f L_F ρ βUnder : ℝ} {x : ℕ → E} {β : ℕ → ℝ}
    (h1 : Assumption1 f) (h2 : Assumption2 f F S M_F L_f L_F) (hf : Differentiable ℝ f)
    (hlqp : IsLQPSequence f F ρ βUnder x β) (hxS : ∀ k : ℕ, x k ∈ S) (k : ℕ) :
    ‖penaltyGrad f F ρ (x (k + 1))‖ ≤
      (adaptiveBetaBound L_f L_F ρ (fInf f) (penaltyFn f F ρ (x k)) + β (k + 1)) *
        ‖x (k + 1) - x k‖ +
      ρ * M_F * ‖F (x (k + 1)) - (F (x k) + fderiv ℝ F (x k) (x (k + 1) - x k))‖ := by
  rcases (isLQPSequence_iff.1 hlqp) with ⟨hρ, hβU, hβ_ge, hstep, hdec⟩
  have hβ : 0 < β (k + 1) := hβU.trans_le (hβ_ge (k + 1) (Nat.le_add_left 1 k))
  rcases h2.2 with ⟨_, _, _, _, hgrad, hMF, hJF, _⟩
  let d := x (k + 1) - x k
  let lF := F (x k) + fderiv ℝ F (x k) d
  have hopt := lqpStep_optimality (f := f) (F := F) hρ.le hβ (x k)
  rw [← hstep k] at hopt
  have hgrad_eq : penaltyGrad f F ρ (x (k + 1)) =
      (gradient f (x (k + 1)) - gradient f (x k)) +
      ρ • ((fderiv ℝ F (x (k + 1)) - fderiv ℝ F (x k)).adjoint (F (x (k + 1)))) -
      β (k + 1) • d + ρ • ((fderiv ℝ F (x k)).adjoint (F (x (k + 1)) - lF)) := by
    simp only [penaltyGrad_apply, map_sub, sub_apply, smul_sub]
    rw [show gradient f (x (k + 1)) + ρ • (fderiv ℝ F (x (k + 1))).adjoint (F (x (k + 1))) =
      gradient f (x (k + 1)) + ρ • (fderiv ℝ F (x (k + 1))).adjoint (F (x (k + 1))) -
        (gradient f (x k) + ρ • (fderiv ℝ F (x k)).adjoint lF + β (k + 1) • d) by
      rw [hopt, sub_zero]]
    abel
  have t1 := hgrad (x (k + 1)) (hxS (k + 1)) (x k) (hxS k)
  have hP_dec : penaltyFn f F ρ (x (k + 1)) ≤ penaltyFn f F ρ (x k) := by
    have hnn : 0 ≤ (β (k + 1) / 2) * ‖d‖ ^ 2 := by positivity
    linarith [hdec k]
  have hρF_le : ρ * ‖F (x (k + 1))‖ ≤
      Real.sqrt (2 * ρ) * Real.sqrt (penaltyFn f F ρ (x k) - fInf f) :=
    (rho_mul_norm_F_le hf.continuous h1 hρ.le (x (k + 1))).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _))
  have t2 : ‖ρ • ((fderiv ℝ F (x (k + 1)) - fderiv ℝ F (x k)).adjoint (F (x (k + 1))))‖ ≤
      (L_F * Real.sqrt (2 * ρ) * Real.sqrt (penaltyFn f F ρ (x k) - fInf f)) * ‖d‖ := by
    rw [norm_smul, Real.norm_of_nonneg hρ.le]
    have hna := norm_adjoint_apply_le (fderiv ℝ F (x (k + 1)) - fderiv ℝ F (x k)) (F (x (k + 1)))
    have hm := mul_le_mul hρF_le (hJF (x (k + 1)) (hxS (k + 1)) (x k) (hxS k))
      (norm_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hna hρ.le]
  have t3 : ‖β (k + 1) • d‖ = β (k + 1) * ‖d‖ := by rw [norm_smul, Real.norm_of_nonneg hβ.le]
  have t4 : ‖ρ • ((fderiv ℝ F (x k)).adjoint (F (x (k + 1)) - lF))‖ ≤
      ρ * M_F * ‖F (x (k + 1)) - lF‖ := by
    rw [norm_smul, Real.norm_of_nonneg hρ.le]
    nlinarith [mul_le_mul_of_nonneg_left
      ((norm_adjoint_apply_le (fderiv ℝ F (x k)) (F (x (k + 1)) - lF)).trans
        (mul_le_mul_of_nonneg_right (hMF (x k) (hxS k)) (norm_nonneg _))) hρ.le]
  have htri : ‖penaltyGrad f F ρ (x (k + 1))‖ ≤ ‖gradient f (x (k + 1)) - gradient f (x k)‖ +
      ‖ρ • ((fderiv ℝ F (x (k + 1)) - fderiv ℝ F (x k)).adjoint (F (x (k + 1))))‖ +
      ‖β (k + 1) • d‖ + ‖ρ • ((fderiv ℝ F (x k)).adjoint (F (x (k + 1)) - lF))‖ :=
    hgrad_eq ▸ (norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  rw [adaptiveBetaBound_apply]; linarith

/-- **Lemma 3, bound `\eqref{bounde_gradient1}`
(`revision4_corrected.tex:459-462`)**: quadratic-step gradient estimate for LQP iterates in `S`. -/
theorem norm_penaltyGrad_succ_le_quad {f : E → ℝ} {F : E → G} {S : Set E}
    {M_F L_f L_F ρ βUnder : ℝ} {x : ℕ → E} {β : ℕ → ℝ}
    (h1 : Assumption1 f) (h2 : Assumption2 f F S M_F L_f L_F)
    (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hlqp : IsLQPSequence f F ρ βUnder x β) (hxS : ∀ k : ℕ, x k ∈ S) (k : ℕ) :
    ‖penaltyGrad f F ρ (x (k + 1))‖ ≤
      (adaptiveBetaBound L_f L_F ρ (fInf f) (penaltyFn f F ρ (x k)) + β (k + 1)) *
        ‖x (k + 1) - x k‖ +
      (ρ * M_F * L_F / 2) * ‖x (k + 1) - x k‖ ^ 2 := by
  have hres : ‖F (x (k + 1)) - (F (x k) + fderiv ℝ F (x k) (x (k + 1) - x k))‖ ≤
      (L_F / 2) * ‖x (k + 1) - x k‖ ^ 2 := by
    simpa only [sub_add_eq_sub_sub] using
      norm_taylor_residual_F_le_half h2 hF (hxS k) (hxS (k + 1))
  linarith [norm_penaltyGrad_succ_aux h1 h2 hf hlqp hxS k,
    mul_le_mul_of_nonneg_left hres (mul_nonneg hlqp.1.le h2.2.2.1.le)]

/-- **Lemma 3, bound `\eqref{bounde_gradient}`
(`revision4_corrected.tex:464-466`)**: linear-step gradient estimate with `gammaBoundV2`. -/
theorem norm_penaltyGrad_succ_le {f : E → ℝ} {F : E → G} {S : Set E}
    {M_F L_f L_F ρ βUnder : ℝ} {x : ℕ → E} {β : ℕ → ℝ}
    (h1 : Assumption1 f) (h2 : Assumption2 f F S M_F L_f L_F)
    (hf : Differentiable ℝ f) (hF : Differentiable ℝ F)
    (hlqp : IsLQPSequence f F ρ βUnder x β) (hxS : ∀ k : ℕ, x k ∈ S) (k : ℕ) :
    ‖penaltyGrad f F ρ (x (k + 1))‖ ≤
      gammaBoundV2 L_f L_F M_F ρ (fInf f) (penaltyFn f F ρ (x k)) (β (k + 1)) *
        ‖x (k + 1) - x k‖ := by
  have hFlF : ‖F (x (k + 1)) - (F (x k) + fderiv ℝ F (x k) (x (k + 1) - x k))‖ ≤
      2 * M_F * ‖x (k + 1) - x k‖ := by
    rw [sub_add_eq_sub_sub]
    have hF_lip := norm_F_sub_le_of_assumption2 h2 hF (hxS (k + 1)) (hxS k)
    have hJ := (ContinuousLinearMap.le_opNorm (fderiv ℝ F (x k)) (x (k + 1) - x k)).trans
      (mul_le_mul_of_nonneg_right (h2.2.2.2.2.2.2.1 (x k) (hxS k)) (norm_nonneg _))
    linarith [norm_sub_le (F (x (k + 1)) - F (x k)) (fderiv ℝ F (x k) (x (k + 1) - x k))]
  have hmul := mul_le_mul_of_nonneg_left hFlF (mul_nonneg hlqp.1.le h2.2.2.1.le)
  rw [gammaBoundV2_apply]; linarith [norm_penaltyGrad_succ_aux h1 h2 hf hlqp hxS k]

end LyapunovAndGradientBounds

section LICQUniformBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [CompleteSpace G] [FiniteDimensional ℝ G]

/-- **Uniform singular-value lower bound from LICQ on compact `S`**:
there exists `σ > 0` such that `σ * ‖lam‖ ≤ ‖(fderiv ℝ F x).adjoint lam‖` for all `x ∈ S`. -/
theorem exists_pos_licq_const {F : E → G} {S : Set E}
    (hS : IsCompact S) (hJF : ContinuousOn (fderiv ℝ F) S)
    (hlicq : ∀ x ∈ S, Function.Injective (fderiv ℝ F x).adjoint) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ x ∈ S, ∀ lam : G, σ * ‖lam‖ ≤ ‖(fderiv ℝ F x).adjoint lam‖ := by
  by_cases hG : Nontrivial G
  · by_cases hSne : S.Nonempty
    · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : G)
      have hSph_ne : (Metric.sphere (0 : G) 1).Nonempty :=
        ⟨(‖v₀‖⁻¹) • v₀, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀)]⟩
      let φ : E × G → ℝ := fun p ↦ ‖(fderiv ℝ F p.1).adjoint p.2‖
      have hcont_φ : ContinuousOn φ (S ×ˢ Metric.sphere (0 : G) 1) :=
        (((ContinuousLinearMap.adjoint.continuous.comp_continuousOn hJF).comp
          continuousOn_fst fun _ hp ↦ (Set.mem_prod.1 hp).1).clm_apply continuousOn_snd).norm
      obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
        (hS.prod (isCompact_sphere 0 1)).exists_isMinOn (hSne.prod hSph_ne) hcont_φ
      have hσ_pos : 0 < φ p₀ := by
        have hp2_ne : p₀.2 ≠ 0 := fun h0 ↦ by simpa [h0] using hp₀_mem.2
        exact norm_pos_iff.2 fun h0 ↦ hp2_ne ((hlicq p₀.1 hp₀_mem.1) (by simpa using h0))
      refine ⟨φ p₀, hσ_pos, fun x hx lam ↦ ?_⟩
      by_cases hlam : lam = 0
      · simp [hlam]
      · have hlam_norm : 0 < ‖lam‖ := norm_pos_iff.2 hlam
        let u : G := (‖lam‖⁻¹) • lam
        have hmin_u : φ p₀ ≤ φ (x, u) := hp₀_min
          ⟨hx, by simp [u, norm_smul, inv_mul_cancel₀ hlam_norm.ne']⟩
        have hscale : φ (x, u) = (‖lam‖⁻¹) * ‖(fderiv ℝ F x).adjoint lam‖ := by
          simp only [φ, u, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam_norm.le)]
        calc φ p₀ * ‖lam‖ = ‖lam‖ * φ p₀ := mul_comm _ _
          _ ≤ ‖lam‖ * (‖lam‖⁻¹ * ‖(fderiv ℝ F x).adjoint lam‖) :=
              mul_le_mul_of_nonneg_left (hscale ▸ hmin_u) hlam_norm.le
          _ = ‖(fderiv ℝ F x).adjoint lam‖ := by
              rw [← mul_assoc, mul_inv_cancel₀ hlam_norm.ne', one_mul]
    · exact ⟨1, zero_lt_one, fun x hx ↦ (hSne ⟨x, hx⟩).elim⟩
  · rw [not_nontrivial_iff_subsingleton] at hG
    exact ⟨1, zero_lt_one, fun _ _ lam ↦ by simp [Subsingleton.elim lam 0]⟩

/-- **Equation `\eqref{licq_SIGMA}` (`revision4_corrected.tex:914-916`)**: uniform lower bound
`σ * ‖F x‖ ≤ ‖(fderiv ℝ F x).adjoint (F x)‖` on compact `S` under LICQ. -/
theorem exists_pos_licq_norm_F_le {F : E → G} {S : Set E}
    (hS : IsCompact S) (hJF : ContinuousOn (fderiv ℝ F) S)
    (hlicq : ∀ x ∈ S, Function.Injective (fderiv ℝ F x).adjoint) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ x ∈ S, σ * ‖F x‖ ≤ ‖(fderiv ℝ F x).adjoint (F x)‖ :=
  let ⟨σ, hσ, h⟩ := exists_pos_licq_const hS hJF hlicq
  ⟨σ, hσ, fun x hx ↦ h x hx (F x)⟩

omit [CompleteSpace E] [CompleteSpace G] [FiniteDimensional ℝ G] in
/-- Normal cone of the ambient space (`\label{licq_SIGMA}`, `revision4_corrected.tex:925`):
`Optimization.normalCone Set.univ x = {0}`. -/
theorem normalCone_univ_eq_singleton_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x : H) :
    Optimization.normalCone Set.univ x = ({0} : Set H) := by
  ext v
  simp only [Optimization.mem_normalCone_iff, Set.mem_univ, true_and, Set.mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun hv _ _ ↦ by simp [hv]⟩
  have h0 : ⟪v, (x + v) - x⟫ ≤ 0 := hv (x + v) trivial
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h0
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h0 (sq_nonneg _)))

omit [FiniteDimensional ℝ G] in
/-- Specialization of the constrained LICQ distance condition to `X = Set.univ`
(`\label{licq_SIGMA}`, `revision4_corrected.tex:923-926`). -/
theorem infDist_neg_adjoint_normalCone_univ (F : E → G) (x : E) :
    Metric.infDist (-((fderiv ℝ F x).adjoint (F x))) (Optimization.normalCone Set.univ x) =
      ‖(fderiv ℝ F x).adjoint (F x)‖ := by
  rw [normalCone_univ_eq_singleton_zero, Metric.infDist_singleton, dist_zero_right, norm_neg]

end LICQUniformBound

section Case1Counterexample

private theorem nonconvex_witness_exists :
    ∃ (f F : ℝ → ℝ) (S : Set ℝ) (M_F L_f L_F ρ alphaBar : ℝ) (x β : ℕ → ℝ),
      ContDiff ℝ 1 f ∧ ContDiff ℝ 1 F ∧ 0 < ρ ∧ (∃ z : ℝ, F z = 0) ∧
      Assumption1 f ∧ Assumption2Raw f F S M_F L_f L_F ∧
      Assumption3 f F alphaBar ∧ (∀ k : ℕ, x k ∈ S) ∧
      (∀ k : ℕ, x (k + 1) = lqpStep f F ρ (β (k + 1)) (x k)) ∧
      (∀ k : ℕ, adaptiveBetaBound L_f L_F ρ (fInf f) (penaltyFn f F ρ (x k)) ≤ β (k + 1)) ∧
      M_F = 1 ∧ L_f = 1 ∧ L_F = 1 / 100 ∧ ρ = 1 ∧
      x 0 = 0 ∧ x 1 = 1 ∧ β 1 = 2 ∧
      penaltyFn f F ρ (x 0) = 9 / 2 ∧ penaltyFn f F ρ (x 1) = 4802 ∧
      adaptiveBetaBound L_f L_F ρ (fInf f) (penaltyFn f F ρ (x 0)) = 103 / 100 ∧
      penaltyGrad f F ρ (x 1) = 98 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 * (x - 1) ^ 2
  let F : ℝ → ℝ := fun x ↦ 100 * x ^ 2 * (3 - 2 * x) + x - 3
  let S : Set ℝ := {0, 1}
  let x : ℕ → ℝ := fun k ↦ if k % 2 = 0 then 0 else 1
  let β : ℕ → ℝ := fun k ↦ if k % 2 = 1 then 2 else 97
  have hf_c1 : ContDiff ℝ 1 f := (contDiff_id.pow 2).mul ((contDiff_id.sub contDiff_const).pow 2)
  have hF_c1 : ContDiff ℝ 1 F := (((contDiff_const.mul (contDiff_id.pow 2)).mul
    (contDiff_const.sub (contDiff_const.mul contDiff_id))).add contDiff_id).sub contDiff_const
  have ⟨hf0, hf1, hF0, hF1⟩ : f 0 = 0 ∧ f 1 = 0 ∧ F 0 = -3 ∧ F 1 = 98 := by norm_num [f, F]
  have hf_poly : f = fun s : ℝ ↦ s ^ 4 - 2 * s ^ 3 + s ^ 2 := funext fun s ↦ by dsimp [f]; ring
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (4 * t ^ 3 - 6 * t ^ 2 + 2 * t) t := fun t ↦ by
    rw [hf_poly]
    convert ((hasDerivAt_pow 4 t).sub ((hasDerivAt_pow 3 t).const_mul 2)).add
      (hasDerivAt_pow 2 t) using 1
    ring
  have hgrad0 : gradient f 0 = 0 := by simpa using (hf_deriv 0).hasGradientAt'.gradient
  have hgrad1 : gradient f 1 = 0 := by norm_num [(hf_deriv 1).hasGradientAt'.gradient]
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (600 * t * (1 - t) + 1) t := fun t ↦ by
    have hd := ((((hasDerivAt_pow 2 t).const_mul 300).sub
      ((hasDerivAt_pow 3 t).const_mul 200)).add (hasDerivAt_id t)).sub_const 3
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun s ↦ by dsimp [F]; ring)).congr_deriv (by ring)
  have hfderiv0 : fderiv ℝ F 0 = ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext_ring (by simp [(hF_deriv 0).hasFDerivAt.fderiv])
  have hfderiv1 : fderiv ℝ F 1 = ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext_ring (by simp [(hF_deriv 1).hasFDerivAt.fderiv])
  have h1 : Assumption1 f := by
    refine assumption1_of_sublevel_subset_closedBall hf_c1.continuous fun α ↦
      ⟨max 2 (|α| + 2), fun y hy ↦ ?_⟩
    by_contra hgt; push Not at hgt; rw [Real.norm_eq_abs] at hgt
    have h2y := lt_of_le_of_lt (le_max_left _ _) hgt
    have hαy := lt_of_le_of_lt (le_max_right _ _) hgt
    have hsub1 : |y| - 1 ≤ |y - 1| := by simpa using abs_sub_abs_le_abs_sub y 1
    have hsq1 : 4 ≤ y ^ 2 := by nlinarith [sq_abs y]
    have hsq2 : |α| + 1 ≤ (y - 1) ^ 2 := by
      have := show (|α| + 1) ^ 2 ≤ |y - 1| ^ 2 by nlinarith [abs_nonneg α]
      rw [sq_abs] at this; nlinarith [abs_nonneg α]
    exact absurd (show α < y ^ 2 * (y - 1) ^ 2 by
      nlinarith [le_abs_self α, sq_nonneg y, sq_nonneg (y - 1)]) (not_lt.2 hy)
  have hfInf : fInf f = 0 := le_antisymm (hf0 ▸ fInf_le hf_c1.continuous h1 0)
    (le_csInf (Set.range_nonempty f) (by rintro _ ⟨y, rfl⟩; dsimp [f]; positivity))
  have hadap_even : ∀ k : ℕ, k % 2 = 0 →
      adaptiveBetaBound 1 (1 / 100) 1 (fInf f) (penaltyFn f F 1 (x k)) = 103 / 100 := by
    intro k hk
    have hP0 : penaltyFn f F 1 (x k) = 9 / 2 := by
      simp [x, hk, penaltyFn_apply, hf0, hF0]; norm_num
    have hrt : Real.sqrt (2 * 1) * Real.sqrt (9 / 2 - 0) = 3 := by
      rw [← Real.sqrt_mul (by norm_num),
        show (2 * 1) * (9 / 2 - 0 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hfInf, adaptiveBetaBound_apply, hP0, mul_assoc (1 / 100 : ℝ), hrt]
    norm_num
  refine ⟨f, F, S, 1, 1, 1 / 100, 1, 144, x, β, hf_c1, hF_c1, zero_lt_one, ?_, h1, ?_, ?_,
    fun k ↦ by rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [x, S, hk],
    ?_, ?_, rfl, rfl, rfl, rfl, by simp [x], by simp [x], by simp [β], ?_, ?_,
    hadap_even 0 rfl, ?_⟩
  · obtain ⟨z, _, hz⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      hF_c1.continuous.continuousOn (show (0 : ℝ) ∈ Icc (F 0) (F 1) by norm_num [hF0, hF1])
    exact ⟨z, hz⟩
  · refine ⟨by simp [S], one_pos, one_pos, by norm_num, ?_, ?_, ?_, ?_⟩
    · intro a ha b hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hgrad0, hgrad1]
    · intro a ha; rcases ha with rfl | rfl <;> simp [hfderiv0, hfderiv1]
    · intro a ha b hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hfderiv0, hfderiv1]
    · intro a ha; rcases ha with rfl | rfl <;>
        simp [hfderiv0, hfderiv1, ContinuousLinearMap.adjoint_id, Function.injective_id]
  · intro y hy; rw [Real.norm_eq_abs, abs_le] at hy
    have hle4 : y ≤ 4 := by
      by_contra hgt; push Not at hgt
      have hfac : F y + 1 = -(y - 4) * (200 * y ^ 2 + 500 * y + 1999) - 7998 := by dsimp [F]; ring
      linarith [mul_pos (sub_pos.2 hgt) (show 0 < 200 * y ^ 2 + 500 * y + 1999 by nlinarith)]
    have hge_neg3 : -3 ≤ y := by
      by_contra hlt'; push Not at hlt'
      have hfac : F y - 1 = (-3 - y) * (200 * y ^ 2 - 900 * y + 2699) + 8093 := by dsimp [F]; ring
      linarith [mul_pos (show 0 < -3 - y by linarith)
        (show 0 < 200 * y ^ 2 - 900 * y + 2699 by nlinarith)]
    have hdiff : 144 - f y = (4 - y) * (y + 3) * ((y - 1 / 2) ^ 2 + 47 / 4) := by dsimp [f]; ring
    linarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hle4) (show 0 ≤ y + 3 by linarith))
      (show 0 ≤ (y - 1 / 2) ^ 2 + 47 / 4 by positivity)]
  · have hstep_eq : ∀ {b x₀ x₁ : ℝ}, 0 < b →
        lqpOp F 1 b x₀ (x₁ - x₀) = -penaltyGrad f F 1 x₀ → lqpStep f F 1 b x₀ = x₁ := by
      intro b x₀ x₁ hb h
      have hopt := lqpOp_lqpStep_sub (f := f) (F := F) zero_le_one hb x₀
      linarith [lqpOp_injective (F := F) zero_le_one hb x₀ (hopt.trans h.symm)]
    have hstep0 : lqpStep f F 1 2 0 = 1 := hstep_eq (by norm_num) (by
      simp [lqpOp_apply, penaltyGrad_apply, hgrad0, hfderiv0, ContinuousLinearMap.adjoint_id, hF0]
      norm_num)
    have hstep1 : lqpStep f F 1 97 1 = 0 := hstep_eq (by norm_num) (by
      simp [lqpOp_apply, penaltyGrad_apply, hgrad1, hfderiv1, ContinuousLinearMap.adjoint_id, hF1]
      norm_num)
    intro k; rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · simp [x, β, hk, show (k + 1) % 2 = 1 by omega, hstep0]
    · simp [x, β, hk, show (k + 1) % 2 = 0 by omega, hstep1]
  · intro k
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · rw [hadap_even k hk]; simp [β, show (k + 1) % 2 = 1 by omega]; norm_num
    · rw [hfInf, adaptiveBetaBound_apply]
      have hP1 : penaltyFn f F 1 (x k) = 4802 := by
        simp [x, hk, penaltyFn_apply, hf1, hF1]; norm_num
      have hrt : Real.sqrt (2 * 1) * Real.sqrt (4802 - 0) = 98 := by
        rw [← Real.sqrt_mul (by norm_num),
          show (2 * 1) * (4802 - 0 : ℝ) = 98 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hP1, mul_assoc (1 / 100 : ℝ), hrt]
      simp [β, show (k + 1) % 2 = 0 by omega]; norm_num
  · simp [x, penaltyFn_apply, hf0, hF0]; norm_num
  · simp [x, penaltyFn_apply, hf1, hF1]; norm_num
  · simp [x, penaltyGrad_apply, hgrad1, hfderiv1, ContinuousLinearMap.adjoint_id, hF1]

/-- **Case-1 Counterexample to Lemma 2 without convexity of `S`**: on
`S = {0, 1} ⊂ ℝ` with `f(x) = x^2 (x - 1)^2` and `F(x) = 100 x^2 (3 - 2x) + x - 3`, all of
`Assumption1`, `Assumption2Raw` (`M_F = 1`, `L_f = 1`, `L_F = 1/100`), `Assumption3`
(`alphaBar = 144`), and `\eqref{eq_assu}` hold along `x_k ∈ S` (`β_{2m+1} = 2`, `β_{2m+2} = 97`),
yet `P_1(x_1) > P_1(x_0) - (β_1 / 2) ‖x_1 - x_0‖^2`. -/
theorem assumption2Raw_not_lemma3 :
    ∃ (f F : ℝ → ℝ) (S : Set ℝ) (M_F L_f L_F ρ alphaBar : ℝ) (x β : ℕ → ℝ),
      ContDiff ℝ 1 f ∧ ContDiff ℝ 1 F ∧ 0 < ρ ∧ (∃ z : ℝ, F z = 0) ∧
      Assumption1 f ∧ Assumption2Raw f F S M_F L_f L_F ∧
      Assumption3 f F alphaBar ∧ (∀ k : ℕ, x k ∈ S) ∧
      (∀ k : ℕ, x (k + 1) = lqpStep f F ρ (β (k + 1)) (x k)) ∧
      (∀ k : ℕ, adaptiveBetaBound L_f L_F ρ (fInf f) (penaltyFn f F ρ (x k)) ≤ β (k + 1)) ∧
      penaltyFn f F ρ (x 0) - (β 1 / 2) * ‖x 1 - x 0‖ ^ 2 < penaltyFn f F ρ (x 1) := by
  obtain ⟨f, F, S, M_F, L_f, L_F, ρ, alphaBar, x, β,
      hf, hF, hρ, hroot, h1, h2, h3, hxS, hstep, hβ,
      _, _, _, _, hx0, hx1, hβ1, hP0, hP1, _, _⟩ := nonconvex_witness_exists
  refine ⟨f, F, S, M_F, L_f, L_F, ρ, alphaBar, x, β,
    hf, hF, hρ, hroot, h1, h2, h3, hxS, hstep, hβ, ?_⟩
  rw [hP0, hP1, hβ1, hx1, hx0, sub_zero, norm_one]
  norm_num

/-- **Case-1 Counterexample to Lemma 3 without convexity of `S`**:
for the same nonconvex witness on `S = {0, 1} ⊂ ℝ` (`M_F = 1`, `L_f = 1`, `L_F = 1/100`, `ρ = 1`,
`alphaBar = 144`, `x_0 = 0`, `x_1 = 1`, `β_1 = 2`), both gradient bounds `\eqref{bounde_gradient1}`
(`3.035 < 98`) and `\eqref{bounde_gradient}` (`5.03 < 98`) fail at `k = 0`, where
`‖∇ P_1(x_1)‖ = 98`. -/
theorem assumption2Raw_not_bounded_gradient :
    ∃ (f F : ℝ → ℝ) (S : Set ℝ) (M_F L_f L_F ρ alphaBar : ℝ) (x β : ℕ → ℝ),
      ContDiff ℝ 1 f ∧ ContDiff ℝ 1 F ∧ 0 < ρ ∧ (∃ z : ℝ, F z = 0) ∧
      Assumption1 f ∧ Assumption2Raw f F S M_F L_f L_F ∧
      Assumption3 f F alphaBar ∧ (∀ k : ℕ, x k ∈ S) ∧
      (∀ k : ℕ, x (k + 1) = lqpStep f F ρ (β (k + 1)) (x k)) ∧
      (∀ k : ℕ, adaptiveBetaBound L_f L_F ρ (fInf f) (penaltyFn f F ρ (x k)) ≤ β (k + 1)) ∧
      (adaptiveBetaBound L_f L_F ρ (fInf f) (penaltyFn f F ρ (x 0)) + β 1) * ‖x 1 - x 0‖ +
          (ρ * M_F * L_F / 2) * ‖x 1 - x 0‖ ^ 2 < ‖penaltyGrad f F ρ (x 1)‖ ∧
      gammaBoundV2 L_f L_F M_F ρ (fInf f) (penaltyFn f F ρ (x 0)) (β 1) * ‖x 1 - x 0‖ <
        ‖penaltyGrad f F ρ (x 1)‖ := by
  obtain ⟨f, F, S, M_F, L_f, L_F, ρ, alphaBar, x, β,
      hf, hF, hρ, hroot, h1, h2, h3, hxS, hstep, hβ,
      hMF, _, hLF, hρ1, hx0, hx1, hβ1, _, _, hadap, hgrad1⟩ := nonconvex_witness_exists
  have hnorm_dx : ‖x 1 - x 0‖ = 1 := by rw [hx1, hx0, sub_zero, norm_one]
  have hnorm_grad : ‖penaltyGrad f F ρ (x 1)‖ = 98 := by
    rw [hgrad1, Real.norm_of_nonneg (by norm_num)]
  refine ⟨f, F, S, M_F, L_f, L_F, ρ, alphaBar, x, β,
    hf, hF, hρ, hroot, h1, h2, h3, hxS, hstep, hβ, ?_, ?_⟩
  · rw [hnorm_grad, hadap, hβ1, hnorm_dx, hρ1, hMF, hLF]
    norm_num
  · rw [gammaBoundV2_apply, hnorm_grad, hadap, hβ1, hρ1, hMF, hnorm_dx]
    norm_num

end Case1Counterexample

end

end Papers.arxiv_2402_15639
