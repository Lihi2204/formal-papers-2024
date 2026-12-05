module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bodhinanda Chandra, Ryota Hashimoto, Ken
   Kamrin, Kenichi Soga, "Mixed material point method formulation, stabilization, and validation
   for a unified analysis of free-surface and seepage flow", arXiv:2402.11719 (v1),
   https://arxiv.org/abs/2402.11719, DOI: https://doi.org/10.1016/j.jcp.2024.113457. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11719.DiscreteMixedSystem
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Variational Multiscale Stabilization, Saddle-Point Well-Posedness, and Newton Criteria

This module formalizes the variational multiscale (VMS) algebraic sub-grid scale (ASGS)
stabilization, discrete stabilized residuals and Jacobian blocks, saddle-point well-posedness,
free-fluid Navier–Stokes VMS reduction, and Newton–Raphson convergence criteria in
`arXiv:2402.11719v1` (Chandra, Hashimoto, Kamrin, and Soga) under standard Lean axioms:

1. **VMS two-scale weak form and ASGS stabilization**: two-scale velocity and pressure splits,
   combined two-scale continuum VMS weak residual and its zero-subscale Galerkin consistency,
   strong-form resolved momentum and mass residuals, quasi-static ASGS subscale projections,
   positivity, reciprocity $\tau_1 \tau_2 = h_\#^2 / c_1$, and drag monotonicity of
   $(\tau_1, \tau_2)$, simplified continuum VMS weak form, and discrete VMS residuals and
   pressure–displacement Jacobian block $\widehat{\boldsymbol{K}}_{pu}$.
2. **Coercivity, full VMS saddle-point solvability, free-fluid limit, and Newton criteria**:
   outer-product factorization and positive semi-definiteness of $\widehat{\boldsymbol{K}}_{uu}$,
   strict coercivity of $\boldsymbol{K}_{uu} + \widehat{\boldsymbol{K}}_{uu}$, symmetry and
   `Matrix.PosDef` positive definiteness of $\widehat{\boldsymbol{K}}_{pp}$, combined residual
   `vmsCombinedResidual` and full modified VMS linear operator `vmsModifiedLinearOp` (including
   the asymmetric PSPG block $\boldsymbol{K}_{pu} + \widehat{\boldsymbol{K}}_{pu}$), exact
   weighted VMS energy identity, unique solvability under off-diagonal PSPG absorption (with a
   non-degenerate two-node, two-particle 1D witness where $\widehat{\boldsymbol{K}}_{pu} \neq 0$
   and the $\widehat{\boldsymbol{K}}_{pu} = 0$ pure grad-div specialization), exact free-fluid
   Navier–Stokes VMS reduction, and relative-residual and algorithmic-energy Newton criteria.

## Main declarations

* `vmsDecomposeVel`, `vmsDecomposePress`, `vmsTwoScaleWeakResidual`,
  `vmsTwoScaleWeakResidual_zero_subscales`, `vmsStrongMomResidual`, `vmsStrongMassResidual`,
  `vmsSubscaleVel`, `vmsSubscalePress`, `vmsTau1`, `vmsTau2`, `vmsTau1_pos`, `vmsTau2_pos`,
  `vmsTau1_mul_vmsTau2`, `vmsTau1_anti_drag`, `vmsTau2_mono_drag`, `vmsSimplifiedWeakResidual`
* `vmsDiscreteMomResidual`, `vmsDiscreteMassResidual`, `vmsJacobianKuu`, `vmsJacobianKpu`,
  `vmsJacobianKpp`, `vmsJacobianKuu_quadForm_eq`, `jacobianKuu_add_vmsJacobianKuu_pos`,
  `vmsJacobianKpp_quadForm_eq`, `vmsJacobianKpp_posDef`
* `vmsCombinedResidual`, `stabilizedSaddleLinearMap`, `vmsModifiedLinearOp`,
  `vmsSaddleLinearMap_energy_eq`, `vmsModifiedLinearOp_energy_eq`,
  `stabilizedSaddleLinearMap_energy_eq_zero_pspg`, `vmsSaddleLinearMap_existsUnique`,
  `vmsModifiedLinearOp_existsUnique`, `stabilizedSaddleLinearMap_existsUnique_zero_pspg`,
  `vmsModifiedLinearOp_nonvacuous_witness`, `vms_freeFluid_limit`
* `newtonRelCriterion`, `newtonRelCriterion_nonneg_and_eq_zero_iff`, `newtonEnergyCriterion`,
  `newtonEnergyCriterion_of_vms_step`, `newtonEnergyCriterion_of_zero_pspg_step`

## Source correspondence

Corresponds to `article.tex` (`arXiv:2402.11719v1`):
* `\label{eq:vms_fields}`, `\label{eq:velocity_vms}`, `\label{eq:weak_form_vms_1}` —
  `vmsDecomposeVel`, `vmsDecomposePress`, `vmsTwoScaleWeakResidual`,
  `vmsTwoScaleWeakResidual_zero_subscales`.
* `\label{eq:vms_subscale_displacement}`, `\label{eq:vms_subscale_pressure}`,
  `\label{eq:vms_subscale_residuals}`, `\label{eq:stabilization_coefficients}`,
  `\label{eq:weak_form_vms_2}` — `vmsStrongMomResidual`,
  `vmsStrongMomResidual_eq_neg_unifiedEquilibriumResidual`, `vmsStrongMassResidual`,
  `vmsSubscaleVel`, `vmsSubscalePress`, `vmsTau1`, `vmsTau2`, `vmsTau1_pos`, `vmsTau2_pos`,
  `vmsTau1_mul_vmsTau2`, `vmsTau1_anti_drag`, `vmsTau2_mono_drag`, `vmsSimplifiedWeakResidual`,
  `vmsSimplifiedWeakResidual_zero_tau`.
* `\label{eq:mod_lin_sys_equation}`, `\label{eq:vms_mom_res}`, `\label{eq:vms_mass_res}`,
  `\label{eq:vms_kuu}`, `\label{eq:vms_kpu}`, `\label{eq:vms_kpp}` — `vmsDiscreteMomResidual`,
  `vmsDiscreteMassResidual`, `vmsJacobianKuu`, `vmsJacobianKpu`, `vmsJacobianKpp`,
  `vmsJacobianKuu_quadForm_eq`, `jacobianKuu_add_vmsJacobianKuu_pos`, `vmsJacobianKpp_posDef`,
  `vmsCombinedResidual`, `stabilizedSaddleLinearMap`, `vmsModifiedLinearOp`,
  `vmsSaddleLinearMap_energy_eq`, `vmsModifiedLinearOp_energy_eq`,
  `stabilizedSaddleLinearMap_energy_eq_zero_pspg`, `vmsSaddleLinearMap_existsUnique`,
  `vmsModifiedLinearOp_existsUnique`, `stabilizedSaddleLinearMap_existsUnique_zero_pspg`,
  `vmsModifiedLinearOp_nonvacuous_witness`, `vms_freeFluid_limit`.
* `\label{eq:convergence_criteria}` — `newtonRelCriterion`,
  `newtonRelCriterion_nonneg_and_eq_zero_iff`, `newtonEnergyCriterion`,
  `newtonEnergyCriterion_of_vms_step`, `newtonEnergyCriterion_of_zero_pspg_step`.

-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2402_11719

private lemma sum_comm_triple {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (∑ i : α, ∑ j : β, ∑ k : γ, f i j k) = ∑ k : γ, ∑ i : α, ∑ j : β, f i j k :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private lemma dotProduct_outer_mulVec {d : ℕ} (u v x y : EuclideanSpace ℝ (Fin d)) :
    dotProduct x.ofLp ((Matrix.of fun i j ↦ u i * v j) *ᵥ y.ofLp) = ⟪u, x⟫_ℝ * ⟪v, y⟫_ℝ := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### Variational Multiscale (VMS) ASGS Stabilization and Parameter Properties -/

section VariationalMultiscaleStabilization

variable {d n_n n_p : ℕ}

/-- Two-scale VMS velocity decomposition $\dot{\boldsymbol{u}} = \dot{\boldsymbol{u}}_h +
\dot{\boldsymbol{u}}_s$. -/
def vmsDecomposeVel (v_h v_s : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := v_h + v_s
theorem vmsDecomposeVel_def : vmsDecomposeVel (d := d) = fun v_h v_s ↦ v_h + v_s := by rfl
@[simp, grind =] theorem vmsDecomposeVel_apply (v_h v_s : EuclideanSpace ℝ (Fin d)) :
    vmsDecomposeVel v_h v_s = v_h + v_s := by rfl

/-- Two-scale VMS pressure decomposition $p = p_h + p_s$. -/
def vmsDecomposePress (p_h p_s : ℝ) : ℝ := p_h + p_s
theorem vmsDecomposePress_def : vmsDecomposePress = fun p_h p_s ↦ p_h + p_s := by rfl
@[simp, grind =] theorem vmsDecomposePress_apply (p_h p_s : ℝ) :
    vmsDecomposePress p_h p_s = p_h + p_s := by rfl

section TwoScaleWeak
variable (Ω : Set (EuclideanSpace ℝ (Fin d)))
  (θ μ_tilde A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
  (u_ddot_h u_ddot_s b u_dot_h u_dot_s δu_h :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (p_h p_s δp_h : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Combined two-scale continuum VMS weak residual
$\widehat{R}(\boldsymbol{u}_h, p_h, \boldsymbol{u}_s, p_s, \delta\boldsymbol{u}_h, \delta p_h)$
over $\Omega \subseteq \mathbb{R}^d$ obtained by substituting the resolved-plus-subscale splits
into the momentum and mass weak forms under zero boundary traction and vanishing subscale boundary
integrals. -/
def vmsTwoScaleWeakResidual : ℝ :=
  (∫ x in Ω, (θ x * ρ) * ⟪u_ddot_h x + u_ddot_s x - b x, δu_h x⟫_ℝ) -
    (∫ x in Ω, (p_h x + p_s x) *
      (θ x * MeasureTheory.fderivDivergence δu_h x + ⟪gradient θ x, δu_h x⟫_ℝ)) +
    (∫ x in Ω, 2 * μ_tilde x *
      ⟪strainRateMatrix (fun y ↦ vmsDecomposeVel (u_dot_h y) (u_dot_s y)) x,
        strainRateMatrix δu_h x⟫_ℝ) +
    (∫ x in Ω, θ x * ρ *
      ⟪forchheimerDragFactor (A_tilde x) (B_tilde x)
          (vmsDecomposeVel (u_dot_h x) (u_dot_s x)), δu_h x⟫_ℝ) +
    (∫ x in Ω, continuityResidual θ (fun y ↦ vmsDecomposeVel (u_dot_h y) (u_dot_s y)) x * δp_h x)
theorem vmsTwoScaleWeakResidual_def :
    vmsTwoScaleWeakResidual Ω θ μ_tilde A_tilde B_tilde ρ
        u_ddot_h u_ddot_s b u_dot_h u_dot_s δu_h p_h p_s δp_h =
      (∫ x in Ω, (θ x * ρ) * ⟪u_ddot_h x + u_ddot_s x - b x, δu_h x⟫_ℝ) -
        (∫ x in Ω, (p_h x + p_s x) *
          (θ x * MeasureTheory.fderivDivergence δu_h x + ⟪gradient θ x, δu_h x⟫_ℝ)) +
        (∫ x in Ω, 2 * μ_tilde x *
          ⟪strainRateMatrix (fun y ↦ vmsDecomposeVel (u_dot_h y) (u_dot_s y)) x,
            strainRateMatrix δu_h x⟫_ℝ) +
        (∫ x in Ω, θ x * ρ *
          ⟪forchheimerDragFactor (A_tilde x) (B_tilde x)
              (vmsDecomposeVel (u_dot_h x) (u_dot_s x)), δu_h x⟫_ℝ) +
        (∫ x in Ω, continuityResidual θ (fun y ↦ vmsDecomposeVel (u_dot_h y) (u_dot_s y)) x *
          δp_h x) := by rfl
@[grind =] theorem vmsTwoScaleWeakResidual_apply :
    vmsTwoScaleWeakResidual Ω θ μ_tilde A_tilde B_tilde ρ
        u_ddot_h u_ddot_s b u_dot_h u_dot_s δu_h p_h p_s δp_h =
      (∫ x in Ω, (θ x * ρ) * ⟪u_ddot_h x + u_ddot_s x - b x, δu_h x⟫_ℝ) -
        (∫ x in Ω, (p_h x + p_s x) *
          (θ x * MeasureTheory.fderivDivergence δu_h x + ⟪gradient θ x, δu_h x⟫_ℝ)) +
        (∫ x in Ω, 2 * μ_tilde x *
          ⟪strainRateMatrix (fun y ↦ vmsDecomposeVel (u_dot_h y) (u_dot_s y)) x,
            strainRateMatrix δu_h x⟫_ℝ) +
        (∫ x in Ω, θ x * ρ *
          ⟪forchheimerDragFactor (A_tilde x) (B_tilde x)
              (vmsDecomposeVel (u_dot_h x) (u_dot_s x)), δu_h x⟫_ℝ) +
        (∫ x in Ω, continuityResidual θ (fun y ↦ vmsDecomposeVel (u_dot_h y) (u_dot_s y)) x *
          δp_h x) := by rfl
end TwoScaleWeak

/-- Zero-subscale Galerkin consistency of `vmsTwoScaleWeakResidual`: when
$\ddot{\boldsymbol{u}}_s = 0$, $\dot{\boldsymbol{u}}_s = 0$, and $p_s = 0$ on a measurable domain
$\Omega$ where $\theta$ and $\dot{\boldsymbol{u}}_h$ are differentiable, all subscale fluctuations
vanish and `vmsTwoScaleWeakResidual` reduces to the resolved Galerkin momentum and mass weak
residuals. -/
theorem vmsTwoScaleWeakResidual_zero_subscales
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ : ∀ x ∈ Ω, DifferentiableAt ℝ θ x)
    (μ_tilde A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u_ddot_h b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {u_dot_h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ x ∈ Ω, DifferentiableAt ℝ u_dot_h x)
    (δu_h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p_h δp_h : EuclideanSpace ℝ (Fin d) → ℝ) :
    vmsTwoScaleWeakResidual Ω θ μ_tilde A_tilde B_tilde ρ
        u_ddot_h 0 b u_dot_h 0 δu_h p_h 0 δp_h =
      (∫ x in Ω, (θ x * ρ) * ⟪u_ddot_h x - b x, δu_h x⟫_ℝ) -
        (∫ x in Ω, p_h x *
          (θ x * MeasureTheory.fderivDivergence δu_h x + ⟪gradient θ x, δu_h x⟫_ℝ)) +
        (∫ x in Ω, 2 * μ_tilde x * ⟪strainRateMatrix u_dot_h x, strainRateMatrix δu_h x⟫_ℝ) +
        (∫ x in Ω, θ x * ρ *
          ⟪forchheimerDragFactor (A_tilde x) (B_tilde x) (u_dot_h x), δu_h x⟫_ℝ) +
        (∫ x in Ω,
          (θ x * MeasureTheory.fderivDivergence u_dot_h x + ⟪u_dot_h x, gradient θ x⟫_ℝ) *
            δp_h x) := by
  have hvel : (fun y ↦ vmsDecomposeVel (u_dot_h y)
      ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) y)) = u_dot_h :=
    funext fun y ↦ by simp [vmsDecomposeVel_apply]
  have hmass : (∫ x in Ω, continuityResidual θ u_dot_h x * δp_h x) = ∫ x in Ω,
      (θ x * MeasureTheory.fderivDivergence u_dot_h x + ⟪u_dot_h x, gradient θ x⟫_ℝ) * δp_h x :=
    MeasureTheory.setIntegral_congr_fun hΩ fun x hx ↦ by
      rw [continuityResidual_eq_add (hθ x hx) (hu x hx)]
  rw [vmsTwoScaleWeakResidual_apply, hvel, hmass]
  simp only [Pi.zero_apply, vmsDecomposeVel_apply, add_zero]

section StrongRes
variable (θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
  (b u_ddot_h u_dot_h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (p_h μ_tilde A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Strong-form resolved momentum residual $\widetilde{\boldsymbol{R}}^{\mathrm{mom}}$ driving the
ASGS velocity subscale. -/
def vmsStrongMomResidual (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (θ x * ρ) • b x - (θ x * ρ) • u_ddot_h x - θ x • gradient p_h x +
    tensorDiv (fun y ↦ brinkmanShearStress (μ_tilde y) u_dot_h y) x -
    (θ x * ρ * (A_tilde x + B_tilde x * ‖u_dot_h x‖)) • u_dot_h x
theorem vmsStrongMomResidual_def :
    vmsStrongMomResidual θ ρ b u_ddot_h u_dot_h p_h μ_tilde A_tilde B_tilde = fun x ↦
      (θ x * ρ) • b x - (θ x * ρ) • u_ddot_h x - θ x • gradient p_h x +
        tensorDiv (fun y ↦ brinkmanShearStress (μ_tilde y) u_dot_h y) x -
        (θ x * ρ * (A_tilde x + B_tilde x * ‖u_dot_h x‖)) • u_dot_h x := by rfl
@[simp, grind =] theorem vmsStrongMomResidual_apply (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    vmsStrongMomResidual θ ρ b u_ddot_h u_dot_h p_h μ_tilde A_tilde B_tilde x i =
      (θ x * ρ) * b x i - (θ x * ρ) * u_ddot_h x i - θ x * gradient p_h x i +
        tensorDiv (fun y ↦ brinkmanShearStress (μ_tilde y) u_dot_h y) x i -
        (θ x * ρ * (A_tilde x + B_tilde x * ‖u_dot_h x‖)) * u_dot_h x i := by
  simp [vmsStrongMomResidual_def]

/-- `vmsStrongMomResidual` equals the negation of `unifiedEquilibriumResidual`. -/
theorem vmsStrongMomResidual_eq_neg_unifiedEquilibriumResidual (x : EuclideanSpace ℝ (Fin d)) :
    vmsStrongMomResidual θ ρ b u_ddot_h u_dot_h p_h μ_tilde A_tilde B_tilde x =
      -unifiedEquilibriumResidual θ ρ u_ddot_h b u_dot_h p_h
        (fun y ↦ brinkmanShearStress (μ_tilde y) u_dot_h y) A_tilde B_tilde x := by
  ext i; rw [vmsStrongMomResidual_apply, PiLp.neg_apply, unifiedEquilibriumResidual_apply]; ring
end StrongRes

/-- Strong-form resolved mass residual $\widetilde{R}^{\mathrm{mass}} = -\nabla \cdot (\theta
\dot{\boldsymbol{u}}_h)$. -/
def vmsStrongMassResidual (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u_dot_h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := -continuityResidual θ u_dot_h x
theorem vmsStrongMassResidual_def (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u_dot_h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    vmsStrongMassResidual θ u_dot_h = fun x ↦ -continuityResidual θ u_dot_h x := by rfl
@[simp, grind =] theorem vmsStrongMassResidual_apply (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u_dot_h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    vmsStrongMassResidual θ u_dot_h x = -continuityResidual θ u_dot_h x := by rfl

/-- Quasi-static ASGS subscale velocity projection $\dot{\boldsymbol{u}}_s = \tau_1
\widetilde{\boldsymbol{R}}^{\mathrm{mom}}$. -/
def vmsSubscaleVel (τ_1 : ℝ) (R_mom_tilde : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := τ_1 • R_mom_tilde
theorem vmsSubscaleVel_def :
    vmsSubscaleVel (d := d) = fun τ_1 R_mom_tilde ↦ τ_1 • R_mom_tilde := by rfl
@[simp, grind =] theorem vmsSubscaleVel_apply (τ_1 : ℝ) (R_mom_tilde : EuclideanSpace ℝ (Fin d)) :
    vmsSubscaleVel τ_1 R_mom_tilde = τ_1 • R_mom_tilde := by rfl

/-- Quasi-static ASGS subscale pressure projection
$p_s = \tau_2 \widetilde{R}^{\mathrm{mass}}$. -/
def vmsSubscalePress (τ_2 R_mass_tilde : ℝ) : ℝ := τ_2 * R_mass_tilde
theorem vmsSubscalePress_def :
    vmsSubscalePress = fun τ_2 R_mass_tilde ↦ τ_2 * R_mass_tilde := by rfl
@[simp, grind =] theorem vmsSubscalePress_apply (τ_2 R_mass_tilde : ℝ) :
    vmsSubscalePress τ_2 R_mass_tilde = τ_2 * R_mass_tilde := by rfl

/-- Drag-modified momentum VMS stabilization coefficient $\tau_1$. -/
def vmsTau1 (θ_bar ρ τ_dyn Δt c₁ c₂ h_cell μ_tilde v_norm A_bar B_bar : ℝ) : ℝ :=
  (θ_bar * ρ * τ_dyn / Δt + c₂ * θ_bar * ρ * v_norm / h_cell +
    c₁ * μ_tilde / h_cell ^ 2 + θ_bar * ρ * (A_bar + B_bar * v_norm))⁻¹
theorem vmsTau1_def : vmsTau1 = fun θ_bar ρ τ_dyn Δt c₁ c₂ h_cell μ_tilde v_norm A_bar B_bar ↦
    (θ_bar * ρ * τ_dyn / Δt + c₂ * θ_bar * ρ * v_norm / h_cell +
      c₁ * μ_tilde / h_cell ^ 2 + θ_bar * ρ * (A_bar + B_bar * v_norm))⁻¹ := by rfl
@[grind =] theorem vmsTau1_apply (θ_bar ρ τ_dyn Δt c₁ c₂ h_cell μ_tilde v_norm A_bar B_bar : ℝ) :
    vmsTau1 θ_bar ρ τ_dyn Δt c₁ c₂ h_cell μ_tilde v_norm A_bar B_bar =
      (θ_bar * ρ * τ_dyn / Δt + c₂ * θ_bar * ρ * v_norm / h_cell +
        c₁ * μ_tilde / h_cell ^ 2 + θ_bar * ρ * (A_bar + B_bar * v_norm))⁻¹ := by rfl

/-- Mass-balance grad-div VMS stabilization coefficient $\tau_2 = h_\#^2 / (c_1 \tau_1)$. -/
def vmsTau2 (h_cell c₁ τ₁ : ℝ) : ℝ := h_cell ^ 2 / (c₁ * τ₁)
theorem vmsTau2_def : vmsTau2 = fun h_cell c₁ τ₁ ↦ h_cell ^ 2 / (c₁ * τ₁) := by rfl
@[grind =] theorem vmsTau2_apply (h_cell c₁ τ₁ : ℝ) :
    vmsTau2 h_cell c₁ τ₁ = h_cell ^ 2 / (c₁ * τ₁) := by rfl

/-- Strict positivity of `vmsTau2` for $h_\# > 0$, $c_1 > 0$, and $\tau_1 > 0$. -/
theorem vmsTau2_pos {h_cell c₁ τ₁ : ℝ} (hh : 0 < h_cell) (hc₁ : 0 < c₁) (hτ₁ : 0 < τ₁) :
    0 < vmsTau2 h_cell c₁ τ₁ := by
  rw [vmsTau2_apply]; exact div_pos (pow_pos hh 2) (mul_pos hc₁ hτ₁)

section VmsTauProps
variable {θ_bar ρ τ_dyn Δt c₁ c₂ h_cell μ_tilde v_norm : ℝ}
  (hθ : 0 ≤ θ_bar) (hρ : 0 ≤ ρ) (hτd : 0 ≤ τ_dyn) (hΔt : 0 < Δt) (hc₁ : 0 < c₁)
  (hc₂ : 0 ≤ c₂) (hh : 0 < h_cell) (hμ : 0 < μ_tilde) (hv : 0 ≤ v_norm)
include hθ hρ hτd hΔt hc₁ hc₂ hh hμ hv

/-- Strict positivity of `vmsTau1` for positive $\Delta t$, $h_\#$, $c_1$, $\widetilde{\mu}$ and
nonnegative remaining material parameters. -/
theorem vmsTau1_pos {A_bar B_bar : ℝ} (hA : 0 ≤ A_bar) (hB : 0 ≤ B_bar) :
    0 < vmsTau1 θ_bar ρ τ_dyn Δt c₁ c₂ h_cell μ_tilde v_norm A_bar B_bar := by
  rw [vmsTau1_apply, inv_pos]
  linarith [div_nonneg (mul_nonneg (mul_nonneg hθ hρ) hτd) hΔt.le,
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc₂ hθ) hρ) hv) hh.le,
    div_pos (mul_pos hc₁ hμ) (pow_pos hh 2),
    mul_nonneg (mul_nonneg hθ hρ) (add_nonneg hA (mul_nonneg hB hv))]

/-- Exact reciprocal product relation $\tau_1 \tau_2 = h_\#^2 / c_1$. -/
theorem vmsTau1_mul_vmsTau2 {A_bar B_bar : ℝ} (hA : 0 ≤ A_bar) (hB : 0 ≤ B_bar) :
    let τ₁ := vmsTau1 θ_bar ρ τ_dyn Δt c₁ c₂ h_cell μ_tilde v_norm A_bar B_bar
    τ₁ * vmsTau2 h_cell c₁ τ₁ = h_cell ^ 2 / c₁ := by
  intro τ₁; have hτ₁ : 0 < τ₁ := vmsTau1_pos hθ hρ hτd hΔt hc₁ hc₂ hh hμ hv hA hB
  rw [vmsTau2_apply]; field_simp [hc₁.ne', hτ₁.ne']

/-- Increasing Darcy–Forchheimer drag coefficients $(\overline{\widetilde{A}},
\overline{\widetilde{B}})$ decreases `vmsTau1`. -/
theorem vmsTau1_anti_drag {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁) (hA : A₁ ≤ A₂)
    (hB : B₁ ≤ B₂) :
    vmsTau1 θ_bar ρ τ_dyn Δt c₁ c₂ h_cell μ_tilde v_norm A₂ B₂ ≤
      vmsTau1 θ_bar ρ τ_dyn Δt c₁ c₂ h_cell μ_tilde v_norm A₁ B₁ := by
  have hpos := vmsTau1_pos hθ hρ hτd hΔt hc₁ hc₂ hh hμ hv hA₁ hB₁
  rw [vmsTau1_apply, inv_pos] at hpos; rw [vmsTau1_apply, vmsTau1_apply]; refine inv_anti₀ hpos ?_
  linarith [mul_le_mul_of_nonneg_left (add_le_add hA (mul_le_mul_of_nonneg_right hB hv))
    (mul_nonneg hθ hρ)]

/-- Increasing Darcy–Forchheimer drag coefficients $(\overline{\widetilde{A}},
\overline{\widetilde{B}})$ increases `vmsTau2`. -/
theorem vmsTau2_mono_drag {A₁ A₂ B₁ B₂ : ℝ} (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁) (hA : A₁ ≤ A₂)
    (hB : B₁ ≤ B₂) :
    vmsTau2 h_cell c₁ (vmsTau1 θ_bar ρ τ_dyn Δt c₁ c₂ h_cell μ_tilde v_norm A₁ B₁) ≤
      vmsTau2 h_cell c₁ (vmsTau1 θ_bar ρ τ_dyn Δt c₁ c₂ h_cell μ_tilde v_norm A₂ B₂) := by
  have hτ₂_pos := vmsTau1_pos hθ hρ hτd hΔt hc₁ hc₂ hh hμ hv (hA₁.trans hA) (hB₁.trans hB)
  have hanti := vmsTau1_anti_drag hθ hρ hτd hΔt hc₁ hc₂ hh hμ hv hA₁ hB₁ hA hB
  rw [vmsTau2_apply, vmsTau2_apply]
  exact div_le_div_of_nonneg_left (pow_pos hh 2).le (mul_pos hc₁ hτ₂_pos)
    (mul_le_mul_of_nonneg_left hanti hc₁.le)
end VmsTauProps

section WeakVMS
variable (Ω : Set (EuclideanSpace ℝ (Fin d))) (R_mom_weak R_mass_weak : ℝ)
  (τ_1 τ_2 θ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
  (u_ddot_h u_dot_h b δu_h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (p_h δp_h A_tilde B_tilde : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Simplified continuum VMS weak residual
$\widehat{R}(\boldsymbol{u}_h, p_h, \delta\boldsymbol{u}_h, \delta p_h)$ over
$\Omega \subseteq \mathbb{R}^d$. -/
def vmsSimplifiedWeakResidual : ℝ :=
  R_mom_weak + R_mass_weak +
    (∫ x in Ω, τ_2 x *
      (θ x * MeasureTheory.fderivDivergence u_dot_h x + ⟪u_dot_h x, gradient θ x⟫_ℝ) *
      (θ x * MeasureTheory.fderivDivergence δu_h x + ⟪gradient θ x, δu_h x⟫_ℝ)) +
    (∫ x in Ω, τ_1 x * (θ x) ^ 2 * ρ *
      ⟪gradient δp_h x, u_ddot_h x - b x + (1 / ρ) • gradient p_h x +
        forchheimerDragFactor (A_tilde x) (B_tilde x) (u_dot_h x)⟫_ℝ)
theorem vmsSimplifiedWeakResidual_def :
    vmsSimplifiedWeakResidual Ω R_mom_weak R_mass_weak τ_1 τ_2 θ ρ u_ddot_h u_dot_h b δu_h
      p_h δp_h A_tilde B_tilde = R_mom_weak + R_mass_weak +
        (∫ x in Ω, τ_2 x *
          (θ x * MeasureTheory.fderivDivergence u_dot_h x + ⟪u_dot_h x, gradient θ x⟫_ℝ) *
          (θ x * MeasureTheory.fderivDivergence δu_h x + ⟪gradient θ x, δu_h x⟫_ℝ)) +
        (∫ x in Ω, τ_1 x * (θ x) ^ 2 * ρ *
          ⟪gradient δp_h x, u_ddot_h x - b x + (1 / ρ) • gradient p_h x +
            forchheimerDragFactor (A_tilde x) (B_tilde x) (u_dot_h x)⟫_ℝ) := by rfl
@[grind =] theorem vmsSimplifiedWeakResidual_apply :
    vmsSimplifiedWeakResidual Ω R_mom_weak R_mass_weak τ_1 τ_2 θ ρ u_ddot_h u_dot_h b δu_h
      p_h δp_h A_tilde B_tilde = R_mom_weak + R_mass_weak +
        (∫ x in Ω, τ_2 x *
          (θ x * MeasureTheory.fderivDivergence u_dot_h x + ⟪u_dot_h x, gradient θ x⟫_ℝ) *
          (θ x * MeasureTheory.fderivDivergence δu_h x + ⟪gradient θ x, δu_h x⟫_ℝ)) +
        (∫ x in Ω, τ_1 x * (θ x) ^ 2 * ρ *
          ⟪gradient δp_h x, u_ddot_h x - b x + (1 / ρ) • gradient p_h x +
            forchheimerDragFactor (A_tilde x) (B_tilde x) (u_dot_h x)⟫_ℝ) := by rfl
@[simp] theorem vmsSimplifiedWeakResidual_zero_tau :
    vmsSimplifiedWeakResidual Ω R_mom_weak R_mass_weak (fun _ ↦ 0) (fun _ ↦ 0) θ ρ
      u_ddot_h u_dot_h b δu_h p_h δp_h A_tilde B_tilde = R_mom_weak + R_mass_weak := by
  simp [vmsSimplifiedWeakResidual_apply]
end WeakVMS

section VmsMomRes
variable (τ_2 θ_k eps_v_dot : Fin n_p → ℝ)
  (u_dot_p gradθ_n : Fin n_p → EuclideanSpace ℝ (Fin d)) (S : Fin n_n → Fin n_p → ℝ)
  (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d)) (V_k : Fin n_p → ℝ)

/-- Discrete VMS momentum stabilization residual
$\widehat{\boldsymbol{R}}^{\mathrm{mom},k}_I$. -/
def vmsDiscreteMomResidual (I : Fin n_n) : EuclideanSpace ℝ (Fin d) :=
  ∑ p : Fin n_p, (τ_2 p * (θ_k p * eps_v_dot p + ⟪u_dot_p p, gradθ_n p⟫_ℝ) * V_k p) •
    (θ_k p • gradS I p + S I p • gradθ_n p)
theorem vmsDiscreteMomResidual_def :
    vmsDiscreteMomResidual τ_2 θ_k eps_v_dot u_dot_p gradθ_n S gradS V_k = fun I ↦
      ∑ p : Fin n_p, (τ_2 p * (θ_k p * eps_v_dot p + ⟪u_dot_p p, gradθ_n p⟫_ℝ) * V_k p) •
        (θ_k p • gradS I p + S I p • gradθ_n p) := by rfl
@[simp, grind =] theorem vmsDiscreteMomResidual_apply (I : Fin n_n) :
    vmsDiscreteMomResidual τ_2 θ_k eps_v_dot u_dot_p gradθ_n S gradS V_k I =
      ∑ p : Fin n_p, (τ_2 p * (θ_k p * eps_v_dot p + ⟪u_dot_p p, gradθ_n p⟫_ℝ) * V_k p) •
        (θ_k p • gradS I p + S I p • gradθ_n p) := by rfl
end VmsMomRes

section VmsMassRes
variable (τ_1 θ_k : Fin n_p → ℝ) (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d))
  (u_ddot_p u_dot_p : Fin n_p → EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin d))
  (A_tilde B_tilde m_p V_k : Fin n_p → ℝ) (p_k : Fin n_n → ℝ)

/-- Discrete VMS mass stabilization residual $\widehat{R}^{\mathrm{mass},k}_I$. -/
def vmsDiscreteMassResidual (I : Fin n_n) : ℝ :=
  (∑ p : Fin n_p, τ_1 p * θ_k p *
    ⟪gradS I p, u_ddot_p p - b + forchheimerDragFactor (A_tilde p) (B_tilde p) (u_dot_p p)⟫_ℝ *
      m_p p) +
    ∑ J : Fin n_n, (∑ p : Fin n_p, τ_1 p * (θ_k p) ^ 2 * ⟪gradS I p, gradS J p⟫_ℝ * V_k p) * p_k J
theorem vmsDiscreteMassResidual_def :
    vmsDiscreteMassResidual τ_1 θ_k gradS u_ddot_p u_dot_p b A_tilde B_tilde m_p V_k p_k = fun I ↦
      (∑ p : Fin n_p, τ_1 p * θ_k p * ⟪gradS I p,
        u_ddot_p p - b + forchheimerDragFactor (A_tilde p) (B_tilde p) (u_dot_p p)⟫_ℝ * m_p p) +
        ∑ J : Fin n_n, (∑ p : Fin n_p,
          τ_1 p * (θ_k p) ^ 2 * ⟪gradS I p, gradS J p⟫_ℝ * V_k p) * p_k J := by rfl
@[grind =] theorem vmsDiscreteMassResidual_apply (I : Fin n_n) :
    vmsDiscreteMassResidual τ_1 θ_k gradS u_ddot_p u_dot_p b A_tilde B_tilde m_p V_k p_k I =
      (∑ p : Fin n_p, τ_1 p * θ_k p * ⟪gradS I p,
        u_ddot_p p - b + forchheimerDragFactor (A_tilde p) (B_tilde p) (u_dot_p p)⟫_ℝ * m_p p) +
        ∑ J : Fin n_n, (∑ p : Fin n_p,
          τ_1 p * (θ_k p) ^ 2 * ⟪gradS I p, gradS J p⟫_ℝ * V_k p) * p_k J := by rfl
end VmsMassRes

section VmsKpuBlock
variable (γ_N β_N Δt : ℝ) (τ_1 θ_k : Fin n_p → ℝ) (S : Fin n_n → Fin n_p → ℝ)
  (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d)) (A_tilde B_tilde m_p : Fin n_p → ℝ)
  (u_dot_k : Fin n_p → EuclideanSpace ℝ (Fin d))

/-- Discrete VMS pressure–displacement stabilization Jacobian block
$(\widehat{\boldsymbol{K}}^k_{pu})_{IJ} \in \mathbb{R}^d$. -/
def vmsJacobianKpu (I J : Fin n_n) : EuclideanSpace ℝ (Fin d) :=
  ∑ p : Fin n_p, (τ_1 p * θ_k p * S J p * m_p p) •
    ((1 / (β_N * Δt ^ 2) + (γ_N / (β_N * Δt)) * (A_tilde p + B_tilde p * ‖u_dot_k p‖)) •
      gradS I p + ((γ_N / (β_N * Δt)) * B_tilde p) •
        WithLp.toLp 2 (dyadicNormVel (u_dot_k p) *ᵥ (gradS I p).ofLp))
theorem vmsJacobianKpu_def :
    vmsJacobianKpu γ_N β_N Δt τ_1 θ_k S gradS A_tilde B_tilde m_p u_dot_k = fun I J ↦
      ∑ p : Fin n_p, (τ_1 p * θ_k p * S J p * m_p p) •
        ((1 / (β_N * Δt ^ 2) + (γ_N / (β_N * Δt)) * (A_tilde p + B_tilde p * ‖u_dot_k p‖)) •
          gradS I p + ((γ_N / (β_N * Δt)) * B_tilde p) •
            WithLp.toLp 2 (dyadicNormVel (u_dot_k p) *ᵥ (gradS I p).ofLp)) := by rfl
@[simp, grind =] theorem vmsJacobianKpu_apply (I J : Fin n_n) :
    vmsJacobianKpu γ_N β_N Δt τ_1 θ_k S gradS A_tilde B_tilde m_p u_dot_k I J =
      ∑ p : Fin n_p, (τ_1 p * θ_k p * S J p * m_p p) •
        ((1 / (β_N * Δt ^ 2) + (γ_N / (β_N * Δt)) * (A_tilde p + B_tilde p * ‖u_dot_k p‖)) •
          gradS I p + ((γ_N / (β_N * Δt)) * B_tilde p) •
            WithLp.toLp 2 (dyadicNormVel (u_dot_k p) *ᵥ (gradS I p).ofLp)) := by rfl
end VmsKpuBlock

end VariationalMultiscaleStabilization

/-! ### Stabilization Coercivity, Saddle-Point Solvability, Free-Fluid Limit & Newton Criteria -/

section CoercivitySaddlePointAndLimits

variable {d m n_n n_p : ℕ}

section VmsKuuBlock
variable (γ_N β_N Δt : ℝ) (τ_2 θ_k : Fin n_p → ℝ)
  (gradθ_n : Fin n_p → EuclideanSpace ℝ (Fin d)) (S : Fin n_n → Fin n_p → ℝ)
  (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d)) (V_k : Fin n_p → ℝ)

/-- Discrete VMS displacement–displacement stabilization Jacobian block
$(\widehat{\boldsymbol{K}}^k_{uu})_{IJ} \in \mathbb{R}^{d \times d}$. -/
def vmsJacobianKuu (I J : Fin n_n) : Matrix (Fin d) (Fin d) ℝ :=
  (γ_N / (β_N * Δt)) • ∑ p : Fin n_p, (τ_2 p * V_k p) • Matrix.of fun i j ↦
    (θ_k p) ^ 2 * gradS I p i * gradS J p j + θ_k p * gradS I p i * S J p * gradθ_n p j +
      θ_k p * S I p * gradθ_n p i * gradS J p j + S I p * S J p * gradθ_n p i * gradθ_n p j
theorem vmsJacobianKuu_def :
    vmsJacobianKuu γ_N β_N Δt τ_2 θ_k gradθ_n S gradS V_k = fun I J ↦
      (γ_N / (β_N * Δt)) • ∑ p : Fin n_p, (τ_2 p * V_k p) • Matrix.of fun i j ↦
        (θ_k p) ^ 2 * gradS I p i * gradS J p j + θ_k p * gradS I p i * S J p * gradθ_n p j +
          θ_k p * S I p * gradθ_n p i * gradS J p j +
          S I p * S J p * gradθ_n p i * gradθ_n p j := by rfl
@[grind =] theorem vmsJacobianKuu_apply (I J : Fin n_n) :
    vmsJacobianKuu γ_N β_N Δt τ_2 θ_k gradθ_n S gradS V_k I J =
      (γ_N / (β_N * Δt)) • ∑ p : Fin n_p, (τ_2 p * V_k p) • Matrix.of fun i j ↦
        (θ_k p) ^ 2 * gradS I p i * gradS J p j + θ_k p * gradS I p i * S J p * gradθ_n p j +
          θ_k p * S I p * gradθ_n p i * gradS J p j +
          S I p * S J p * gradθ_n p i * gradθ_n p j := by rfl

/-- Entrywise rank-one outer-product factorization of `vmsJacobianKuu`. -/
theorem vmsJacobianKuu_entry_factor (I J : Fin n_n) (i j : Fin d) :
    vmsJacobianKuu γ_N β_N Δt τ_2 θ_k gradθ_n S gradS V_k I J i j =
      (γ_N / (β_N * Δt)) * ∑ p : Fin n_p, τ_2 p * V_k p *
        (θ_k p * gradS I p i + S I p * gradθ_n p i) *
        (θ_k p * gradS J p j + S J p * gradθ_n p j) := by
  rw [vmsJacobianKuu_apply]
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- Block-transpose symmetry $(\widehat{\boldsymbol{K}}_{uu})_{IJ}^{\mathsf{T}} =
(\widehat{\boldsymbol{K}}_{uu})_{JI}$. -/
theorem vmsJacobianKuu_transpose (I J : Fin n_n) :
    (vmsJacobianKuu γ_N β_N Δt τ_2 θ_k gradθ_n S gradS V_k I J).transpose =
      vmsJacobianKuu γ_N β_N Δt τ_2 θ_k gradθ_n S gradS V_k J I := by
  ext i j; rw [Matrix.transpose_apply, vmsJacobianKuu_entry_factor, vmsJacobianKuu_entry_factor]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- Global quadratic form identity for `vmsJacobianKuu`. -/
theorem vmsJacobianKuu_quadForm_eq (w : Fin n_n → EuclideanSpace ℝ (Fin d)) :
    (∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (w I).ofLp
        (vmsJacobianKuu γ_N β_N Δt τ_2 θ_k gradθ_n S gradS V_k I J *ᵥ (w J).ofLp)) =
      (γ_N / (β_N * Δt)) * ∑ p : Fin n_p, τ_2 p * V_k p *
        (∑ I : Fin n_n, ⟪θ_k p • gradS I p + S I p • gradθ_n p, w I⟫_ℝ) ^ 2 := by
  have hmat (I J : Fin n_n) : vmsJacobianKuu γ_N β_N Δt τ_2 θ_k gradθ_n S gradS V_k I J =
      (γ_N / (β_N * Δt)) • ∑ p : Fin n_p, (τ_2 p * V_k p) • Matrix.of fun i j ↦
        (θ_k p • gradS I p + S I p • gradθ_n p) i *
          (θ_k p • gradS J p + S J p • gradθ_n p) j := by
    ext i j; rw [vmsJacobianKuu_entry_factor]
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ by ring
  simp_rw [hmat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Finset.mul_sum,
    Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_outer_mulVec]
  congr 1; rw [sum_comm_triple]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
end VmsKuuBlock

/-- Global positive semi-definiteness of `vmsJacobianKuu` for
$0 \le \gamma_N / (\beta_N \Delta t)$, $0 \le \tau_2$, and $0 \le V_k$. -/
theorem vmsJacobianKuu_quadForm_nonneg {γ_N β_N Δt : ℝ} (hc : 0 ≤ γ_N / (β_N * Δt))
    {τ_2 θ_k : Fin n_p → ℝ} (hτ : ∀ p, 0 ≤ τ_2 p) (gradθ_n : Fin n_p → EuclideanSpace ℝ (Fin d))
    (S : Fin n_n → Fin n_p → ℝ) (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d))
    {V_k : Fin n_p → ℝ} (hV : ∀ p, 0 ≤ V_k p) (w : Fin n_n → EuclideanSpace ℝ (Fin d)) :
    0 ≤ ∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (w I).ofLp
      (vmsJacobianKuu γ_N β_N Δt τ_2 θ_k gradθ_n S gradS V_k I J *ᵥ (w J).ofLp) := by
  rw [vmsJacobianKuu_quadForm_eq]
  exact mul_nonneg hc (Finset.sum_nonneg fun p _ ↦
    mul_nonneg (mul_nonneg (hτ p) (hV p)) (sq_nonneg _))

section VmsKppBlock
variable (τ_1 θ_k : Fin n_p → ℝ) (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d))
  (V_k : Fin n_p → ℝ)

/-- Discrete VMS pressure–pressure stabilization matrix
$(\widehat{\boldsymbol{K}}^k_{pp})_{IJ} = \sum_p \tau_1^k (\theta_p^k)^2 \langle \nabla S_{Ip},
\nabla S_{Jp} \rangle V_p^k$. -/
def vmsJacobianKpp : Matrix (Fin n_n) (Fin n_n) ℝ :=
  Matrix.of fun I J ↦ ∑ p : Fin n_p, τ_1 p * (θ_k p) ^ 2 * ⟪gradS I p, gradS J p⟫_ℝ * V_k p
theorem vmsJacobianKpp_def : vmsJacobianKpp τ_1 θ_k gradS V_k = Matrix.of fun I J ↦
    ∑ p : Fin n_p, τ_1 p * (θ_k p) ^ 2 * ⟪gradS I p, gradS J p⟫_ℝ * V_k p := by rfl
@[simp, grind =] theorem vmsJacobianKpp_apply (I J : Fin n_n) :
    vmsJacobianKpp τ_1 θ_k gradS V_k I J =
      ∑ p : Fin n_p, τ_1 p * (θ_k p) ^ 2 * ⟪gradS I p, gradS J p⟫_ℝ * V_k p := by rfl

/-- Symmetry of `vmsJacobianKpp`. -/
theorem vmsJacobianKpp_isSymm : (vmsJacobianKpp τ_1 θ_k gradS V_k).IsSymm := by
  refine Matrix.IsSymm.ext fun I J ↦ ?_
  simp only [vmsJacobianKpp_apply]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [real_inner_comm]

/-- Exact quadratic-form identity for `vmsJacobianKpp`:
$\sum_{I, J} q_I (\widehat{\boldsymbol{K}}_{pp})_{IJ} q_J = \sum_p \tau_1^k (\theta_p^k)^2 V_p^k
\|\sum_I q_I \nabla S_{Ip}\|^2$. -/
theorem vmsJacobianKpp_quadForm_eq (q : Fin n_n → ℝ) :
    (∑ I : Fin n_n, ∑ J : Fin n_n, q I * vmsJacobianKpp τ_1 θ_k gradS V_k I J * q J) =
      ∑ p : Fin n_p, τ_1 p * (θ_k p) ^ 2 * V_k p * ‖∑ I : Fin n_n, q I • gradS I p‖ ^ 2 := by
  have hnorm (p : Fin n_p) : ‖∑ I : Fin n_n, q I • gradS I p‖ ^ 2 =
      ∑ I : Fin n_n, ∑ J : Fin n_n, q I * q J * ⟪gradS I p, gradS J p⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  simp_rw [vmsJacobianKpp_apply, Finset.mul_sum, Finset.sum_mul, hnorm]
  rw [sum_comm_triple]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ by ring

private lemma star_dot_vmsJacobianKpp (q : Fin n_n → ℝ) :
    star q ⬝ᵥ (vmsJacobianKpp τ_1 θ_k gradS V_k *ᵥ q) =
      ∑ p : Fin n_p, τ_1 p * (θ_k p) ^ 2 * V_k p * ‖∑ I : Fin n_n, q I • gradS I p‖ ^ 2 := by
  rw [← vmsJacobianKpp_quadForm_eq]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ by ring
end VmsKppBlock

/-- Positive semi-definiteness of `vmsJacobianKpp` for $0 \le \tau_1$ and $0 \le V_k$. -/
theorem vmsJacobianKpp_posSemidef {τ_1 : Fin n_p → ℝ} (hτ : ∀ p, 0 ≤ τ_1 p) (θ_k : Fin n_p → ℝ)
    (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d)) {V_k : Fin n_p → ℝ}
    (hV : ∀ p, 0 ≤ V_k p) : (vmsJacobianKpp τ_1 θ_k gradS V_k).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simpa using vmsJacobianKpp_isSymm τ_1 θ_k gradS V_k, fun q ↦ ?_⟩
  rw [star_dot_vmsJacobianKpp]
  exact Finset.sum_nonneg fun p _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (hτ p) (sq_nonneg _)) (hV p)) (sq_nonneg _)

/-- Strict positive definiteness (`Matrix.PosDef`) of `vmsJacobianKpp` when $\tau_1^k > 0$,
$\theta_p^k > 0$, $V_p^k > 0$, and $q \mapsto (p \mapsto \sum_I q_I \nabla S_{Ip})$ has trivial
kernel. -/
theorem vmsJacobianKpp_posDef {τ_1 θ_k : Fin n_p → ℝ} (hτ : ∀ p, 0 < τ_1 p) (hθ : ∀ p, 0 < θ_k p)
    {gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d)} {V_k : Fin n_p → ℝ}
    (hV : ∀ p, 0 < V_k p)
    (hker : ∀ q : Fin n_n → ℝ, (∀ p : Fin n_p, ∑ I : Fin n_n, q I • gradS I p = 0) → q = 0) :
    (vmsJacobianKpp τ_1 θ_k gradS V_k).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by simpa using vmsJacobianKpp_isSymm τ_1 θ_k gradS V_k) fun q hq_ne ↦ ?_
  rw [star_dot_vmsJacobianKpp]
  obtain ⟨p₀, hp₀⟩ : ∃ p : Fin n_p, ∑ I : Fin n_n, q I • gradS I p ≠ 0 := by
    by_contra hall; push Not at hall; exact hq_ne (hker q hall)
  exact Finset.sum_pos' (fun p _ ↦ mul_nonneg
    (mul_nonneg (mul_nonneg (hτ p).le (sq_nonneg _)) (hV p).le) (sq_nonneg _))
    ⟨p₀, Finset.mem_univ p₀, mul_pos (mul_pos (mul_pos (hτ p₀) (pow_pos (hθ p₀) 2)) (hV p₀))
      (pow_pos (norm_pos_iff.mpr hp₀) 2)⟩

/-- Strict coercivity of the combined displacement Jacobian $\boldsymbol{K}_{uu} +
\widehat{\boldsymbol{K}}_{uu}$ for positive nodal masses and nonnegative material parameters. -/
theorem jacobianKuu_add_vmsJacobianKuu_pos {β_N γ_N Δt : ℝ} (hβ : 0 < β_N) (hγ : 0 ≤ γ_N)
    (hΔt : 0 < Δt) {m_nodal : Fin n_n → ℝ} (hm_nodal : ∀ I, 0 < m_nodal I)
    (B : Fin n_n → Fin n_p → Matrix (Fin m) (Fin d) ℝ)
    {C_mat : Fin n_p → Matrix (Fin m) (Fin m) ℝ} (hC : ∀ p, (C_mat p).PosSemidef)
    {V_k A_tilde B_tilde m_p τ_2 : Fin n_p → ℝ} (hV : ∀ p, 0 ≤ V_k p) (hA : ∀ p, 0 ≤ A_tilde p)
    (hB : ∀ p, 0 ≤ B_tilde p) (hm_p : ∀ p, 0 ≤ m_p p) (hτ₂ : ∀ p, 0 ≤ τ_2 p)
    (θ_k : Fin n_p → ℝ) (gradθ_n u_dot_k : Fin n_p → EuclideanSpace ℝ (Fin d))
    {S : Fin n_n → Fin n_p → ℝ} (hS : ∀ I p, 0 ≤ S I p)
    (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d))
    {u : Fin n_n → EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    0 < ∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (u I).ofLp
      ((jacobianKuu β_N γ_N Δt m_nodal B C_mat V_k A_tilde B_tilde m_p u_dot_k S I J +
        vmsJacobianKuu γ_N β_N Δt τ_2 θ_k gradθ_n S gradS V_k I J) *ᵥ (u J).ofLp) := by
  have hc : 0 ≤ γ_N / (β_N * Δt) := div_nonneg hγ (mul_pos hβ hΔt).le
  have hβt2 : 0 < β_N * Δt ^ 2 := mul_pos hβ (pow_pos hΔt 2)
  simp_rw [Matrix.add_mulVec, dotProduct_add, Finset.sum_add_distrib]
  refine add_pos_of_pos_of_nonneg ?_ (vmsJacobianKuu_quadForm_nonneg hc hτ₂ gradθ_n S gradS hV u)
  simp_rw [jacobianKuu_apply, Matrix.add_mulVec, dotProduct_add, Finset.sum_add_distrib]
  obtain ⟨I₀, hI₀⟩ : ∃ I₀ : Fin n_n, u I₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hu (funext hall)
  have hmass : 0 < ∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (u I).ofLp
      ((if I = J then (m_nodal J / (β_N * Δt ^ 2)) • (1 : Matrix (Fin d) (Fin d) ℝ)
        else 0) *ᵥ (u J).ofLp) := by
    have hdiag (I : Fin n_n) : ∑ J : Fin n_n, dotProduct (u I).ofLp
        ((if I = J then (m_nodal J / (β_N * Δt ^ 2)) • (1 : Matrix (Fin d) (Fin d) ℝ)
          else 0) *ᵥ (u J).ofLp) = (m_nodal I / (β_N * Δt ^ 2)) * ‖u I‖ ^ 2 := by
      rw [Finset.sum_eq_single I]
      · simp only [↓reduceIte]; rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
          smul_eq_mul, ← real_inner_self_eq_norm_sq]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      · intro J _ hJI; simp [Ne.symm hJI]
      · intro hmem; exact absurd (Finset.mem_univ I) hmem
    simp_rw [hdiag]
    exact Finset.sum_pos'
      (fun I _ ↦ mul_nonneg (div_nonneg (hm_nodal I).le hβt2.le) (sq_nonneg _))
      ⟨I₀, Finset.mem_univ I₀,
        mul_pos (div_pos (hm_nodal I₀) hβt2) (pow_pos (norm_pos_iff.mpr hI₀) 2)⟩
  have hvisc : 0 ≤ ∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (u I).ofLp
      ((∑ p : Fin n_p, ((γ_N / (β_N * Δt)) * V_k p) •
        ((B I p).transpose * C_mat p * B J p)) *ᵥ (u J).ofLp) := by
    simp_rw [Matrix.sum_mulVec, dotProduct_sum]; rw [sum_comm_triple]
    refine Finset.sum_nonneg fun p _ ↦ ?_
    have hp : (∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (u I).ofLp
        ((((γ_N / (β_N * Δt)) * V_k p) • ((B I p).transpose * C_mat p * B J p)) *ᵥ (u J).ofLp)) =
        ((γ_N / (β_N * Δt)) * V_k p) * dotProduct (∑ I : Fin n_n, B I p *ᵥ (u I).ofLp)
          (C_mat p *ᵥ (∑ J : Fin n_n, B J p *ᵥ (u J).ofLp)) := by
      rw [Matrix.mulVec_sum, dotProduct_sum, Finset.mul_sum]
      simp_rw [sum_dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; congr 1
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
    rw [hp]; refine mul_nonneg (mul_nonneg hc (hV p)) ?_
    simpa using (hC p).dotProduct_mulVec_nonneg (∑ I : Fin n_n, B I p *ᵥ (u I).ofLp)
  have hdrag_diag : 0 ≤ ∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (u I).ofLp
      ((if I = J then ((γ_N / (β_N * Δt)) *
          ∑ p : Fin n_p, (A_tilde p + B_tilde p * ‖u_dot_k p‖) * S J p * m_p p) •
          (1 : Matrix (Fin d) (Fin d) ℝ) else 0) *ᵥ (u J).ofLp) := by
    refine Finset.sum_nonneg fun I _ ↦ Finset.sum_nonneg fun J _ ↦ ?_
    by_cases hIJ : I = J
    · subst hIJ
      simp only [↓reduceIte, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (mul_nonneg hc (Finset.sum_nonneg fun p _ ↦
        mul_nonneg (mul_nonneg (add_nonneg (hA p)
          (mul_nonneg (hB p) (norm_nonneg _))) (hS I p)) (hm_p p)))
        (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u I i))
    · simp [hIJ]
  have hdrag_dyad : 0 ≤ ∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (u I).ofLp
      (((γ_N / (β_N * Δt)) • ∑ p : Fin n_p, (B_tilde p * S I p * S J p * m_p p) •
        dyadicNormVel (u_dot_k p)) *ᵥ (u J).ofLp) := by
    simp_rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Finset.mul_sum,
      Matrix.sum_mulVec, dotProduct_sum]
    rw [sum_comm_triple]; refine mul_nonneg hc (Finset.sum_nonneg fun p _ ↦ ?_)
    have hp : (∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (u I).ofLp
        (((B_tilde p * S I p * S J p * m_p p) • dyadicNormVel (u_dot_k p)) *ᵥ (u J).ofLp)) =
        B_tilde p * m_p p * dotProduct (∑ I : Fin n_n, S I p • (u I).ofLp)
          (dyadicNormVel (u_dot_k p) *ᵥ (∑ J : Fin n_n, S J p • (u J).ofLp)) := by
      rw [Matrix.mulVec_sum, dotProduct_sum, Finset.mul_sum]
      simp_rw [sum_dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun I _ ↦ ?_
      simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      ring
    rw [hp]; refine mul_nonneg (mul_nonneg (hB p) (hm_p p)) ?_
    simpa using (dyadicNormVel_posSemidef (u_dot_k p)).dotProduct_mulVec_nonneg
      (∑ I : Fin n_n, S I p • (u I).ofLp)
  linarith

/-- Combined unstabilized-plus-VMS momentum and mass residual pair
$(\boldsymbol{R}^{\mathrm{mom},k} + \widehat{\boldsymbol{R}}^{\mathrm{mom},k},\;
R^{\mathrm{mass},k} + \widehat{R}^{\mathrm{mass},k})$ on the right-hand side of the modified
Newton linear system. -/
def vmsCombinedResidual (R_mom R_mom_hat : Fin n_n → EuclideanSpace ℝ (Fin d))
    (R_mass R_mass_hat : Fin n_n → ℝ) :
    (Fin n_n → EuclideanSpace ℝ (Fin d)) × (Fin n_n → ℝ) :=
  (R_mom + R_mom_hat, R_mass + R_mass_hat)
theorem vmsCombinedResidual_def :
    vmsCombinedResidual (n_n := n_n) (d := d) =
      fun R_mom R_mom_hat R_mass R_mass_hat ↦ (R_mom + R_mom_hat, R_mass + R_mass_hat) := by rfl
@[simp, grind =] theorem vmsCombinedResidual_apply
    (R_mom R_mom_hat : Fin n_n → EuclideanSpace ℝ (Fin d))
    (R_mass R_mass_hat : Fin n_n → ℝ) :
    vmsCombinedResidual R_mom R_mom_hat R_mass R_mass_hat =
      (R_mom + R_mom_hat, R_mass + R_mass_hat) := by rfl

section SaddleMap
variable (A : Fin n_n → Fin n_n → Matrix (Fin d) (Fin d) ℝ)
  (K_up K_pu : Fin n_n → Fin n_n → EuclideanSpace ℝ (Fin d)) (D : Matrix (Fin n_n) (Fin n_n) ℝ)

/-- Stabilized mixed saddle-point linear map
$(u, p) \mapsto (A u + \boldsymbol{K}_{up} p,\; \boldsymbol{K}_{pu} u + D p)$. -/
def stabilizedSaddleLinearMap :
    ((Fin n_n → EuclideanSpace ℝ (Fin d)) × (Fin n_n → ℝ)) →ₗ[ℝ]
      ((Fin n_n → EuclideanSpace ℝ (Fin d)) × (Fin n_n → ℝ)) where
  toFun sol :=
    (fun I ↦ (∑ J : Fin n_n, WithLp.toLp 2 (A I J *ᵥ (sol.1 J).ofLp)) +
        ∑ J : Fin n_n, sol.2 J • K_up I J,
      fun I ↦ (∑ J : Fin n_n, ⟪K_pu I J, sol.1 J⟫_ℝ) + (D *ᵥ sol.2) I)
  map_add' x y := Prod.ext
    (funext fun I ↦ by ext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, PiLp.add_apply,
      WithLp.ofLp_sum, WithLp.ofLp_add, WithLp.ofLp_smul, Finset.sum_apply, Matrix.mulVec_add,
      add_smul, Finset.sum_add_distrib]; ring)
    (funext fun I ↦ by
      change (∑ J : Fin n_n, ⟪K_pu I J, x.1 J + y.1 J⟫_ℝ) + (D *ᵥ (x.2 + y.2)) I =
        ((∑ J : Fin n_n, ⟪K_pu I J, x.1 J⟫_ℝ) + (D *ᵥ x.2) I) +
          ((∑ J : Fin n_n, ⟪K_pu I J, y.1 J⟫_ℝ) + (D *ᵥ y.2) I)
      simp only [inner_add_right, Finset.sum_add_distrib, Matrix.mulVec_add, Pi.add_apply]; ring)
  map_smul' r x := Prod.ext
    (funext fun I ↦ by ext i; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      PiLp.smul_apply, PiLp.add_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Matrix.mulVec_smul, RingHom.id_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc])
    (funext fun I ↦ by
      change (∑ J : Fin n_n, ⟪K_pu I J, r • x.1 J⟫_ℝ) + (D *ᵥ (r • x.2)) I =
        r * ((∑ J : Fin n_n, ⟪K_pu I J, x.1 J⟫_ℝ) + (D *ᵥ x.2) I)
      simp only [inner_smul_right, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.mul_sum])
theorem stabilizedSaddleLinearMap_def
    (sol : (Fin n_n → EuclideanSpace ℝ (Fin d)) × (Fin n_n → ℝ)) :
    stabilizedSaddleLinearMap A K_up K_pu D sol =
      (fun I ↦ (∑ J : Fin n_n, WithLp.toLp 2 (A I J *ᵥ (sol.1 J).ofLp)) +
          ∑ J : Fin n_n, sol.2 J • K_up I J,
        fun I ↦ (∑ J : Fin n_n, ⟪K_pu I J, sol.1 J⟫_ℝ) + (D *ᵥ sol.2) I) := by rfl
@[simp, grind =] theorem stabilizedSaddleLinearMap_apply
    (sol : (Fin n_n → EuclideanSpace ℝ (Fin d)) × (Fin n_n → ℝ)) :
    stabilizedSaddleLinearMap A K_up K_pu D sol =
      (fun I ↦ (∑ J : Fin n_n, WithLp.toLp 2 (A I J *ᵥ (sol.1 J).ofLp)) +
          ∑ J : Fin n_n, sol.2 J • K_up I J,
        fun I ↦ (∑ J : Fin n_n, ⟪K_pu I J, sol.1 J⟫_ℝ) + (D *ᵥ sol.2) I) := by rfl
end SaddleMap

section ModifiedOp
variable (β_N γ_N Δt : ℝ) (m_nodal : Fin n_n → ℝ)
  (B : Fin n_n → Fin n_p → Matrix (Fin m) (Fin d) ℝ)
  (C_mat : Fin n_p → Matrix (Fin m) (Fin m) ℝ)
  (τ_1 τ_2 θ_k V_k A_tilde B_tilde m_p : Fin n_p → ℝ)
  (gradθ_n u_dot_k : Fin n_p → EuclideanSpace ℝ (Fin d)) (S : Fin n_n → Fin n_p → ℝ)
  (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d))

/-- Full VMS-modified mixed Newton linear operator assembling the $(1, 1)$ block
$\boldsymbol{K}^k_{uu} + \widehat{\boldsymbol{K}}^k_{uu}$, the $(1, 2)$ block
$\boldsymbol{K}^k_{up}$, the $(2, 1)$ block $\boldsymbol{K}^k_{pu} +
\widehat{\boldsymbol{K}}^k_{pu}$, and the $(2, 2)$ block $\widehat{\boldsymbol{K}}^k_{pp}$. -/
def vmsModifiedLinearOp :
    ((Fin n_n → EuclideanSpace ℝ (Fin d)) × (Fin n_n → ℝ)) →ₗ[ℝ]
      ((Fin n_n → EuclideanSpace ℝ (Fin d)) × (Fin n_n → ℝ)) :=
  stabilizedSaddleLinearMap
    (fun I J ↦ jacobianKuu β_N γ_N Δt m_nodal B C_mat V_k A_tilde B_tilde m_p u_dot_k S I J +
      vmsJacobianKuu γ_N β_N Δt τ_2 θ_k gradθ_n S gradS V_k I J)
    (jacobianKup θ_k gradθ_n S gradS V_k)
    (fun I J ↦ jacobianKpu γ_N β_N Δt θ_k gradθ_n S gradS V_k I J +
      vmsJacobianKpu γ_N β_N Δt τ_1 θ_k S gradS A_tilde B_tilde m_p u_dot_k I J)
    (vmsJacobianKpp τ_1 θ_k gradS V_k)
theorem vmsModifiedLinearOp_def :
    vmsModifiedLinearOp β_N γ_N Δt m_nodal B C_mat τ_1 τ_2 θ_k V_k A_tilde B_tilde m_p
        gradθ_n u_dot_k S gradS =
      stabilizedSaddleLinearMap
        (fun I J ↦ jacobianKuu β_N γ_N Δt m_nodal B C_mat V_k A_tilde B_tilde m_p u_dot_k S I J +
          vmsJacobianKuu γ_N β_N Δt τ_2 θ_k gradθ_n S gradS V_k I J)
        (jacobianKup θ_k gradθ_n S gradS V_k)
        (fun I J ↦ jacobianKpu γ_N β_N Δt θ_k gradθ_n S gradS V_k I J +
          vmsJacobianKpu γ_N β_N Δt τ_1 θ_k S gradS A_tilde B_tilde m_p u_dot_k I J)
        (vmsJacobianKpp τ_1 θ_k gradS V_k) := by rfl
@[simp, grind =] theorem vmsModifiedLinearOp_apply
    (sol : (Fin n_n → EuclideanSpace ℝ (Fin d)) × (Fin n_n → ℝ)) :
    vmsModifiedLinearOp β_N γ_N Δt m_nodal B C_mat τ_1 τ_2 θ_k V_k A_tilde B_tilde m_p
        gradθ_n u_dot_k S gradS sol =
      stabilizedSaddleLinearMap
        (fun I J ↦ jacobianKuu β_N γ_N Δt m_nodal B C_mat V_k A_tilde B_tilde m_p u_dot_k S I J +
          vmsJacobianKuu γ_N β_N Δt τ_2 θ_k gradθ_n S gradS V_k I J)
        (jacobianKup θ_k gradθ_n S gradS V_k)
        (fun I J ↦ jacobianKpu γ_N β_N Δt θ_k gradθ_n S gradS V_k I J +
          vmsJacobianKpu γ_N β_N Δt τ_1 θ_k S gradS A_tilde B_tilde m_p u_dot_k I J)
        (vmsJacobianKpp τ_1 θ_k gradS V_k) sol := by rfl
end ModifiedOp

/-- Exact weighted energy identity for the full VMS mixed saddle-point system: testing row 1 with
$c \boldsymbol{u}$ ($c = \gamma_N / (\beta_N \Delta t)$) and row 2 with $p$ cancels the
unstabilized $(\boldsymbol{K}_{up}, \boldsymbol{K}_{pu})$ pair identically and equals
$c \langle \boldsymbol{u}, A \boldsymbol{u} \rangle + \sum_{I, J} p_I \langle
(\widehat{\boldsymbol{K}}_{pu})_{IJ}, \boldsymbol{u}_J \rangle + \langle p, D p \rangle$. -/
theorem vmsSaddleLinearMap_energy_eq (A : Fin n_n → Fin n_n → Matrix (Fin d) (Fin d) ℝ)
    (γ_N β_N Δt : ℝ) (θ_k : Fin n_p → ℝ) (gradθ_n : Fin n_p → EuclideanSpace ℝ (Fin d))
    (S : Fin n_n → Fin n_p → ℝ) (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d))
    (V_k : Fin n_p → ℝ) (K_pu_hat : Fin n_n → Fin n_n → EuclideanSpace ℝ (Fin d))
    (D : Matrix (Fin n_n) (Fin n_n) ℝ)
    (u : Fin n_n → EuclideanSpace ℝ (Fin d)) (p : Fin n_n → ℝ) :
    let K_up := jacobianKup θ_k gradθ_n S gradS V_k
    let K_pu := jacobianKpu γ_N β_N Δt θ_k gradθ_n S gradS V_k
    let res := stabilizedSaddleLinearMap A K_up (fun I J ↦ K_pu I J + K_pu_hat I J) D (u, p)
    (γ_N / (β_N * Δt)) * (∑ I : Fin n_n, ⟪u I, res.1 I⟫_ℝ) + (∑ I : Fin n_n, p I * res.2 I) =
      (γ_N / (β_N * Δt)) *
          (∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (u I).ofLp (A I J *ᵥ (u J).ofLp)) +
        (∑ I : Fin n_n, ∑ J : Fin n_n, p I * ⟪K_pu_hat I J, u J⟫_ℝ) +
        dotProduct p (D *ᵥ p) := by
  intro K_up K_pu res; set c := γ_N / (β_N * Δt)
  have h1 : ∑ I : Fin n_n, ⟪u I, res.1 I⟫_ℝ =
      (∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (u I).ofLp (A I J *ᵥ (u J).ofLp)) +
        ∑ I : Fin n_n, ∑ J : Fin n_n, p J * ⟪u I, K_up I J⟫_ℝ := by
    simp only [res, stabilizedSaddleLinearMap_apply, inner_add_right, inner_sum, inner_smul_right,
      Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have h2 : ∑ I : Fin n_n, p I * res.2 I =
      -c * (∑ I : Fin n_n, ∑ J : Fin n_n, p J * ⟪u I, K_up I J⟫_ℝ) +
        (∑ I : Fin n_n, ∑ J : Fin n_n, p I * ⟪K_pu_hat I J, u J⟫_ℝ) +
        dotProduct p (D *ᵥ p) := by
    simp only [res, stabilizedSaddleLinearMap_apply, inner_add_left, Finset.sum_add_distrib,
      mul_add, dotProduct]
    have hpair : (∑ I : Fin n_n, p I * ∑ J : Fin n_n, ⟪K_pu I J, u J⟫_ℝ) =
        -c * ∑ I : Fin n_n, ∑ J : Fin n_n, p J * ⟪u I, K_up I J⟫_ℝ := by
      calc ∑ I : Fin n_n, p I * ∑ J : Fin n_n, ⟪K_pu I J, u J⟫_ℝ
          = ∑ I : Fin n_n, ∑ J : Fin n_n, p I * (-c * ⟪K_up J I, u J⟫_ℝ) := by
            refine Finset.sum_congr rfl fun I _ ↦ ?_; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun J _ ↦ ?_
            rw [show K_pu I J = -c • K_up J I from
              jacobianKpu_eq_neg_smul_jacobianKup_transpose γ_N β_N Δt θ_k gradθ_n S gradS
                V_k I J, inner_smul_left, RCLike.conj_to_real]
        _ = ∑ J : Fin n_n, ∑ I : Fin n_n, p I * (-c * ⟪K_up J I, u J⟫_ℝ) := Finset.sum_comm
        _ = -c * ∑ J : Fin n_n, ∑ I : Fin n_n, p I * ⟪u J, K_up J I⟫_ℝ := by
            simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ ↦
              Finset.sum_congr rfl fun I _ ↦ by rw [real_inner_comm]; ring
    have hhat : (∑ I : Fin n_n, p I * ∑ J : Fin n_n, ⟪K_pu_hat I J, u J⟫_ℝ) =
        ∑ I : Fin n_n, ∑ J : Fin n_n, p I * ⟪K_pu_hat I J, u J⟫_ℝ :=
      Finset.sum_congr rfl fun I _ ↦ Finset.mul_sum _ _ _
    rw [hpair, hhat]
  rw [h1, h2]; ring

/-- Exact weighted energy identity instantiated directly on the concrete modified VMS linear
operator `vmsModifiedLinearOp`. -/
theorem vmsModifiedLinearOp_energy_eq (β_N γ_N Δt : ℝ) (m_nodal : Fin n_n → ℝ)
    (B : Fin n_n → Fin n_p → Matrix (Fin m) (Fin d) ℝ)
    (C_mat : Fin n_p → Matrix (Fin m) (Fin m) ℝ)
    (τ_1 τ_2 θ_k V_k A_tilde B_tilde m_p : Fin n_p → ℝ)
    (gradθ_n u_dot_k : Fin n_p → EuclideanSpace ℝ (Fin d)) (S : Fin n_n → Fin n_p → ℝ)
    (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d))
    (u : Fin n_n → EuclideanSpace ℝ (Fin d)) (p : Fin n_n → ℝ) :
    let res := vmsModifiedLinearOp β_N γ_N Δt m_nodal B C_mat τ_1 τ_2 θ_k V_k A_tilde B_tilde m_p
      gradθ_n u_dot_k S gradS (u, p)
    let K_uu_tot := fun I J ↦
      jacobianKuu β_N γ_N Δt m_nodal B C_mat V_k A_tilde B_tilde m_p u_dot_k S I J +
        vmsJacobianKuu γ_N β_N Δt τ_2 θ_k gradθ_n S gradS V_k I J
    let K_pu_hat := vmsJacobianKpu γ_N β_N Δt τ_1 θ_k S gradS A_tilde B_tilde m_p u_dot_k
    let K_pp_hat := vmsJacobianKpp τ_1 θ_k gradS V_k
    (γ_N / (β_N * Δt)) * (∑ I : Fin n_n, ⟪u I, res.1 I⟫_ℝ) + (∑ I : Fin n_n, p I * res.2 I) =
      (γ_N / (β_N * Δt)) *
          (∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (u I).ofLp (K_uu_tot I J *ᵥ (u J).ofLp)) +
        (∑ I : Fin n_n, ∑ J : Fin n_n, p I * ⟪K_pu_hat I J, u J⟫_ℝ) +
        dotProduct p (K_pp_hat *ᵥ p) := by
  simpa [vmsModifiedLinearOp_def] using
    vmsSaddleLinearMap_energy_eq _ γ_N β_N Δt θ_k gradθ_n S gradS V_k _ _ u p

/-- Symmetric-saddle specialization ($\widehat{\boldsymbol{K}}_{pu} = 0$, corresponding to the
$\tau_1 = 0$ pure grad-div limit) of `vmsSaddleLinearMap_energy_eq`: testing row 1 with
$c \boldsymbol{u}$ ($c = \gamma_N / (\beta_N \Delta t)$) and row 2 with $p$ leaves
$c \langle \boldsymbol{u}, A \boldsymbol{u} \rangle + \langle p, D p \rangle$. -/
theorem stabilizedSaddleLinearMap_energy_eq_zero_pspg
    (A : Fin n_n → Fin n_n → Matrix (Fin d) (Fin d) ℝ)
    (γ_N β_N Δt : ℝ) (θ_k : Fin n_p → ℝ) (gradθ_n : Fin n_p → EuclideanSpace ℝ (Fin d))
    (S : Fin n_n → Fin n_p → ℝ) (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d))
    (V_k : Fin n_p → ℝ) (D : Matrix (Fin n_n) (Fin n_n) ℝ)
    (u : Fin n_n → EuclideanSpace ℝ (Fin d)) (p : Fin n_n → ℝ) :
    let K_up := jacobianKup θ_k gradθ_n S gradS V_k
    let K_pu := jacobianKpu γ_N β_N Δt θ_k gradθ_n S gradS V_k
    let res := stabilizedSaddleLinearMap A K_up K_pu D (u, p)
    (γ_N / (β_N * Δt)) * (∑ I : Fin n_n, ⟪u I, res.1 I⟫_ℝ) + (∑ I : Fin n_n, p I * res.2 I) =
      (γ_N / (β_N * Δt)) *
          (∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (u I).ofLp (A I J *ᵥ (u J).ofLp)) +
        dotProduct p (D *ᵥ p) := by
  simpa using vmsSaddleLinearMap_energy_eq A γ_N β_N Δt θ_k gradθ_n S gradS V_k 0 D u p

/-- Unique solvability of the full VMS-stabilized mixed linear system when
$\gamma_N / (\beta_N \Delta t) > 0$, $A$ is strictly coercive, $D$ is `Matrix.PosDef`, and the
asymmetric PSPG coupling block $\widehat{\boldsymbol{K}}_{pu}$ satisfies the Cauchy–Schwarz /
Young off-diagonal absorption bound with respect to $c A$ and $D$. -/
theorem vmsSaddleLinearMap_existsUnique
    {A : Fin n_n → Fin n_n → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ u : Fin n_n → EuclideanSpace ℝ (Fin d), u ≠ 0 →
      0 < ∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (u I).ofLp (A I J *ᵥ (u J).ofLp))
    {γ_N β_N Δt : ℝ} (hc : 0 < γ_N / (β_N * Δt)) (θ_k : Fin n_p → ℝ)
    (gradθ_n : Fin n_p → EuclideanSpace ℝ (Fin d)) (S : Fin n_n → Fin n_p → ℝ)
    (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d)) (V_k : Fin n_p → ℝ)
    {K_pu_hat : Fin n_n → Fin n_n → EuclideanSpace ℝ (Fin d)}
    {D : Matrix (Fin n_n) (Fin n_n) ℝ} (hD : D.PosDef)
    (hpspg : ∀ (u : Fin n_n → EuclideanSpace ℝ (Fin d)) (p : Fin n_n → ℝ),
      |∑ I : Fin n_n, ∑ J : Fin n_n, p I * ⟪K_pu_hat I J, u J⟫_ℝ| ≤
        (1 / 2) * ((γ_N / (β_N * Δt)) *
          (∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (u I).ofLp (A I J *ᵥ (u J).ofLp)) +
          dotProduct p (D *ᵥ p)))
    (rhs : (Fin n_n → EuclideanSpace ℝ (Fin d)) × (Fin n_n → ℝ)) :
    ∃! sol : (Fin n_n → EuclideanSpace ℝ (Fin d)) × (Fin n_n → ℝ),
      stabilizedSaddleLinearMap A (jacobianKup θ_k gradθ_n S gradS V_k)
        (fun I J ↦ jacobianKpu γ_N β_N Δt θ_k gradθ_n S gradS V_k I J + K_pu_hat I J) D sol =
          rhs := by
  let L := stabilizedSaddleLinearMap A (jacobianKup θ_k gradθ_n S gradS V_k)
    (fun I J ↦ jacobianKpu γ_N β_N Δt θ_k gradθ_n S gradS V_k I J + K_pu_hat I J) D
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨u, p⟩ hker
    have hzero : L (u, p) = 0 := hker
    have hen :=
      vmsSaddleLinearMap_energy_eq A γ_N β_N Δt θ_k gradθ_n S gradS V_k K_pu_hat D u p
    change (γ_N / (β_N * Δt)) * (∑ I : Fin n_n, ⟪u I, (L (u, p)).1 I⟫_ℝ) +
      (∑ I : Fin n_n, p I * (L (u, p)).2 I) = _ at hen
    rw [hzero] at hen
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, inner_zero_right, mul_zero,
      Finset.sum_const_zero] at hen
    have hlow := neg_le_of_abs_le (hpspg u p)
    have hA_nn :
        0 ≤ ∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (u I).ofLp (A I J *ᵥ (u J).ofLp) := by
      by_cases hu : u = 0; · subst hu; simp
      · exact (hA u hu).le
    have hu_eq : u = 0 := by
      by_contra hu
      linarith [mul_pos hc (hA u hu),
        show 0 ≤ dotProduct p (D *ᵥ p) by simpa using hD.posSemidef.dotProduct_mulVec_nonneg p]
    have hp_eq : p = 0 := by
      by_contra hp
      linarith [show 0 < dotProduct p (D *ᵥ p) by simpa using hD.dotProduct_mulVec_pos hp,
        mul_nonneg hc.le hA_nn]
    exact Prod.ext hu_eq hp_eq
  exact Function.Bijective.existsUnique ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩ rhs

/-- Unique solvability of the concrete modified VMS Newton linear system `vmsModifiedLinearOp` for
positive Newmark parameters, nodal masses, $\tau_1^k$, porosity, and particle volumes, nonnegative
remaining material parameters, trivial discrete pressure-gradient kernel, and off-diagonal PSPG
absorption. -/
theorem vmsModifiedLinearOp_existsUnique
    {β_N γ_N Δt : ℝ} (hβ : 0 < β_N) (hγ : 0 < γ_N) (hΔt : 0 < Δt)
    {m_nodal : Fin n_n → ℝ} (hm_nodal : ∀ I, 0 < m_nodal I)
    (B : Fin n_n → Fin n_p → Matrix (Fin m) (Fin d) ℝ)
    {C_mat : Fin n_p → Matrix (Fin m) (Fin m) ℝ} (hC : ∀ p, (C_mat p).PosSemidef)
    {τ_1 τ_2 θ_k V_k A_tilde B_tilde m_p : Fin n_p → ℝ}
    (hτ₁ : ∀ p, 0 < τ_1 p) (hτ₂ : ∀ p, 0 ≤ τ_2 p) (hθ : ∀ p, 0 < θ_k p)
    (hV : ∀ p, 0 < V_k p) (hA : ∀ p, 0 ≤ A_tilde p) (hB : ∀ p, 0 ≤ B_tilde p)
    (hm_p : ∀ p, 0 ≤ m_p p) (gradθ_n u_dot_k : Fin n_p → EuclideanSpace ℝ (Fin d))
    {S : Fin n_n → Fin n_p → ℝ} (hS : ∀ I p, 0 ≤ S I p)
    {gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d)}
    (hker : ∀ q : Fin n_n → ℝ, (∀ p : Fin n_p, ∑ I : Fin n_n, q I • gradS I p = 0) → q = 0)
    (hpspg : ∀ (u : Fin n_n → EuclideanSpace ℝ (Fin d)) (p : Fin n_n → ℝ),
      |∑ I : Fin n_n, ∑ J : Fin n_n, p I *
          ⟪vmsJacobianKpu γ_N β_N Δt τ_1 θ_k S gradS A_tilde B_tilde m_p u_dot_k I J, u J⟫_ℝ| ≤
        (1 / 2) * ((γ_N / (β_N * Δt)) *
          (∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (u I).ofLp
            ((jacobianKuu β_N γ_N Δt m_nodal B C_mat V_k A_tilde B_tilde m_p u_dot_k S I J +
              vmsJacobianKuu γ_N β_N Δt τ_2 θ_k gradθ_n S gradS V_k I J) *ᵥ (u J).ofLp)) +
          dotProduct p (vmsJacobianKpp τ_1 θ_k gradS V_k *ᵥ p)))
    (rhs : (Fin n_n → EuclideanSpace ℝ (Fin d)) × (Fin n_n → ℝ)) :
    ∃! sol : (Fin n_n → EuclideanSpace ℝ (Fin d)) × (Fin n_n → ℝ),
      vmsModifiedLinearOp β_N γ_N Δt m_nodal B C_mat τ_1 τ_2 θ_k V_k A_tilde B_tilde m_p
        gradθ_n u_dot_k S gradS sol = rhs := by
  rw [vmsModifiedLinearOp_def]
  exact vmsSaddleLinearMap_existsUnique
    (fun _ hu ↦ jacobianKuu_add_vmsJacobianKuu_pos hβ hγ.le hΔt hm_nodal B hC
      (fun p ↦ (hV p).le) hA hB hm_p hτ₂ θ_k gradθ_n u_dot_k hS gradS hu)
    (div_pos hγ (mul_pos hβ hΔt)) θ_k gradθ_n S gradS V_k
    (vmsJacobianKpp_posDef hτ₁ hθ hV hker) hpspg rhs

/-- Symmetric-saddle specialization ($\widehat{\boldsymbol{K}}_{pu} = 0$, corresponding to the
$\tau_1 = 0$ pure grad-div limit) of `vmsSaddleLinearMap_existsUnique`: unique solvability of the
zero-PSPG linear saddle-point system when $\gamma_N / (\beta_N \Delta t) > 0$, $A$ is strictly
coercive, and $D$ is `Matrix.PosDef`. -/
theorem stabilizedSaddleLinearMap_existsUnique_zero_pspg
    {A : Fin n_n → Fin n_n → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ u : Fin n_n → EuclideanSpace ℝ (Fin d), u ≠ 0 →
      0 < ∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (u I).ofLp (A I J *ᵥ (u J).ofLp))
    {γ_N β_N Δt : ℝ} (hc : 0 < γ_N / (β_N * Δt)) (θ_k : Fin n_p → ℝ)
    (gradθ_n : Fin n_p → EuclideanSpace ℝ (Fin d)) (S : Fin n_n → Fin n_p → ℝ)
    (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d)) (V_k : Fin n_p → ℝ)
    {D : Matrix (Fin n_n) (Fin n_n) ℝ} (hD : D.PosDef)
    (rhs : (Fin n_n → EuclideanSpace ℝ (Fin d)) × (Fin n_n → ℝ)) :
    ∃! sol : (Fin n_n → EuclideanSpace ℝ (Fin d)) × (Fin n_n → ℝ),
      stabilizedSaddleLinearMap A (jacobianKup θ_k gradθ_n S gradS V_k)
        (jacobianKpu γ_N β_N Δt θ_k gradθ_n S gradS V_k) D sol = rhs := by
  simpa using vmsSaddleLinearMap_existsUnique (K_pu_hat := 0) hA hc θ_k gradθ_n S gradS V_k hD
    (fun u p ↦ by
      simp only [Pi.zero_apply, inner_zero_left, mul_zero, Finset.sum_const_zero, abs_zero]
      have hA_nn :
          0 ≤ ∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (u I).ofLp (A I J *ᵥ (u J).ofLp) := by
        by_cases hu : u = 0; · subst hu; simp
        · exact (hA u hu).le
      exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hc.le hA_nn)
        (by simpa using hD.posSemidef.dotProduct_mulVec_nonneg p))) rhs

/-- Concrete non-degenerate two-node, two-particle 1D MPM configuration ($n_n = 2$, $n_p = 2$,
$d = 1$) with Newmark parameters $\beta_N = 1/4$, $\gamma_N = 1/2$, $\Delta t = 1$, positive
stabilization $\tau_1 = 1/32$, $\theta_k = 1$, $V_k = 1$, $m_p = 1$, and $m_{\mathrm{nodal}} = 4$,
witnessing simultaneously: (1) a nontrivial asymmetric PSPG coupling block
$\widehat{\boldsymbol{K}}_{pu} \neq 0$, (2) the global Cauchy–Schwarz / Young PSPG absorption
bound for all $(\boldsymbol{u}, p)$, and (3) unique solvability of `vmsModifiedLinearOp` for every
right-hand side. -/
theorem vmsModifiedLinearOp_nonvacuous_witness :
    let S : Fin 2 → Fin 2 → ℝ := fun I p ↦ if I = p then 1 / 2 else 0
    let gradS : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun I p ↦ if I = p then EuclideanSpace.single 0 1 else 0
    let m_nodal : Fin 2 → ℝ := fun _ ↦ 4
    let τ_1 : Fin 2 → ℝ := fun _ ↦ 1 / 32
    let ones : Fin 2 → ℝ := fun _ ↦ 1
    let B : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := 0
    vmsJacobianKpu (1 / 2) (1 / 4) 1 τ_1 ones S gradS 0 0 ones 0 ≠ 0 ∧
      (∀ (u : Fin 2 → EuclideanSpace ℝ (Fin 1)) (p : Fin 2 → ℝ),
        |∑ I : Fin 2, ∑ J : Fin 2, p I *
            ⟪vmsJacobianKpu (1 / 2) (1 / 4) 1 τ_1 ones S gradS 0 0 ones 0 I J, u J⟫_ℝ| ≤
          (1 / 2) * (((1 / 2 : ℝ) / ((1 / 4) * 1)) *
            (∑ I : Fin 2, ∑ J : Fin 2, dotProduct (u I).ofLp
              ((jacobianKuu (1 / 4) (1 / 2) 1 m_nodal B 0 ones 0 0 ones 0 S I J +
                vmsJacobianKuu (1 / 2) (1 / 4) 1 0 ones 0 S gradS ones I J) *ᵥ (u J).ofLp)) +
            dotProduct p (vmsJacobianKpp τ_1 ones gradS ones *ᵥ p))) ∧
      (∀ rhs : (Fin 2 → EuclideanSpace ℝ (Fin 1)) × (Fin 2 → ℝ),
        ∃! sol : (Fin 2 → EuclideanSpace ℝ (Fin 1)) × (Fin 2 → ℝ),
          vmsModifiedLinearOp (1 / 4) (1 / 2) 1 m_nodal B 0 τ_1 0 ones ones 0 0 ones 0 0
            S gradS sol = rhs) := by
  intro S gradS m_nodal τ_1 ones B
  have hkpu_ne : vmsJacobianKpu (1 / 2) (1 / 4) 1 τ_1 ones S gradS 0 0 ones 0 ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun f ↦ f 0 0 0) h0
    simp [S, gradS, τ_1, ones] at hval
  have hpspg : ∀ (u : Fin 2 → EuclideanSpace ℝ (Fin 1)) (p : Fin 2 → ℝ),
      |∑ I : Fin 2, ∑ J : Fin 2, p I *
          ⟪vmsJacobianKpu (1 / 2) (1 / 4) 1 τ_1 ones S gradS 0 0 ones 0 I J, u J⟫_ℝ| ≤
        (1 / 2) * (((1 / 2 : ℝ) / ((1 / 4) * 1)) *
          (∑ I : Fin 2, ∑ J : Fin 2, dotProduct (u I).ofLp
            ((jacobianKuu (1 / 4) (1 / 2) 1 m_nodal B 0 ones 0 0 ones 0 S I J +
              vmsJacobianKuu (1 / 2) (1 / 4) 1 0 ones 0 S gradS ones I J) *ᵥ (u J).ofLp)) +
          dotProduct p (vmsJacobianKpp τ_1 ones gradS ones *ᵥ p)) := fun u p ↦ by
    have hcross : (∑ I : Fin 2, ∑ J : Fin 2, p I *
        ⟪vmsJacobianKpu (1 / 2) (1 / 4) 1 τ_1 ones S gradS 0 0 ones 0 I J, u J⟫_ℝ) =
        (1 / 16) * (p 0 * u 0 0 + p 1 * u 1 0) := by
      simp [Fin.sum_univ_two, PiLp.inner_apply, S, gradS, τ_1, ones]; ring
    have huu : (∑ I : Fin 2, ∑ J : Fin 2, dotProduct (u I).ofLp
        ((jacobianKuu (1 / 4) (1 / 2) 1 m_nodal B 0 ones 0 0 ones 0 S I J +
          vmsJacobianKuu (1 / 2) (1 / 4) 1 0 ones 0 S gradS ones I J) *ᵥ (u J).ofLp)) =
        16 * ((u 0 0) ^ 2 + (u 1 0) ^ 2) := by
      simp [Fin.sum_univ_two, jacobianKuu_apply, vmsJacobianKuu_apply, dotProduct, Matrix.mulVec,
        S, gradS, m_nodal, B, ones]
      ring
    have hpp : dotProduct p (vmsJacobianKpp τ_1 ones gradS ones *ᵥ p) =
        (1 / 32) * ((p 0) ^ 2 + (p 1) ^ 2) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, PiLp.inner_apply, τ_1, ones, gradS]; ring
    rw [hcross, huu, hpp, show ((1 / 2 : ℝ) / ((1 / 4) * 1)) = 2 by norm_num, abs_le]
    constructor <;> nlinarith [sq_nonneg (4 * u 0 0 - (1 / 128) * p 0),
      sq_nonneg (4 * u 0 0 + (1 / 128) * p 0), sq_nonneg (4 * u 1 0 - (1 / 128) * p 1),
      sq_nonneg (4 * u 1 0 + (1 / 128) * p 1), sq_nonneg (p 0), sq_nonneg (p 1)]
  refine ⟨hkpu_ne, hpspg, fun rhs ↦ vmsModifiedLinearOp_existsUnique (by norm_num) (by norm_num)
    (by norm_num) (fun _ ↦ by norm_num [m_nodal]) B (fun _ ↦ Matrix.PosSemidef.zero)
    (fun _ ↦ by norm_num [τ_1]) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num [ones])
    (fun _ ↦ by norm_num [ones]) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num [ones]) 0 0 (fun I p ↦ by fin_cases I <;> fin_cases p <;> norm_num [S])
    (fun q hq ↦ ?_) hpspg rhs⟩
  funext I; fin_cases I
  · simpa [gradS] using congrArg (fun v ↦ v 0) (hq 0)
  · simpa [gradS] using congrArg (fun v ↦ v 0) (hq 1)

/-- Free-fluid reduction of `vmsDiscreteMomResidual` ($\theta_k = 1$, $\nabla \theta_n = 0$). -/
@[grind =] theorem vmsDiscreteMomResidual_freeFluid (τ_2 eps_v_dot : Fin n_p → ℝ)
    (u_dot_p : Fin n_p → EuclideanSpace ℝ (Fin d)) (S : Fin n_n → Fin n_p → ℝ)
    (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d)) (V_k : Fin n_p → ℝ) (I : Fin n_n) :
    vmsDiscreteMomResidual τ_2 (fun _ ↦ 1) eps_v_dot u_dot_p (fun _ ↦ 0) S gradS V_k I =
      ∑ p : Fin n_p, (τ_2 p * eps_v_dot p * V_k p) • gradS I p := by
  simp [vmsDiscreteMomResidual_apply]

/-- Free-fluid reduction of `vmsDiscreteMassResidual` ($\theta_k = 1$, $\widetilde{A} =
\widetilde{B} = 0$). -/
@[simp, grind =] theorem vmsDiscreteMassResidual_freeFluid (τ_1 : Fin n_p → ℝ)
    (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d))
    (u_ddot_p u_dot_p : Fin n_p → EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin d))
    (m_p V_k : Fin n_p → ℝ) (p_k : Fin n_n → ℝ) (I : Fin n_n) :
    vmsDiscreteMassResidual τ_1 (fun _ ↦ 1) gradS u_ddot_p u_dot_p b
        (fun _ ↦ 0) (fun _ ↦ 0) m_p V_k p_k I =
      (∑ p : Fin n_p, τ_1 p * ⟪gradS I p, u_ddot_p p - b⟫_ℝ * m_p p) +
        ∑ J : Fin n_n, (∑ p : Fin n_p, τ_1 p * ⟪gradS I p, gradS J p⟫_ℝ * V_k p) * p_k J := by
  simp [vmsDiscreteMassResidual_apply]

/-- Free-fluid reduction of `vmsJacobianKuu` ($\theta_k = 1$, $\nabla \theta_n = 0$). -/
@[simp, grind =] theorem vmsJacobianKuu_freeFluid (γ_N β_N Δt : ℝ) (τ_2 : Fin n_p → ℝ)
    (S : Fin n_n → Fin n_p → ℝ) (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d))
    (V_k : Fin n_p → ℝ) (I J : Fin n_n) :
    vmsJacobianKuu γ_N β_N Δt τ_2 (fun _ ↦ 1) (fun _ ↦ 0) S gradS V_k I J =
      (γ_N / (β_N * Δt)) • ∑ p : Fin n_p, (τ_2 p * V_k p) •
        Matrix.of fun i j ↦ gradS I p i * gradS J p j := by ext i j; simp [vmsJacobianKuu_apply]

/-- Free-fluid reduction of `vmsJacobianKpu` ($\theta_k = 1$, $\widetilde{A} = \widetilde{B} =
0$). -/
@[grind =] theorem vmsJacobianKpu_freeFluid (γ_N β_N Δt : ℝ) (τ_1 : Fin n_p → ℝ)
    (S : Fin n_n → Fin n_p → ℝ) (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d))
    (m_p : Fin n_p → ℝ) (u_dot_k : Fin n_p → EuclideanSpace ℝ (Fin d)) (I J : Fin n_n) :
    vmsJacobianKpu γ_N β_N Δt τ_1 (fun _ ↦ 1) S gradS (fun _ ↦ 0) (fun _ ↦ 0) m_p u_dot_k I J =
      ∑ p : Fin n_p, ((τ_1 p * S J p * m_p p) / (β_N * Δt ^ 2)) • gradS I p := by
  rw [vmsJacobianKpu_apply]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [mul_one, zero_mul, mul_zero, add_zero, zero_smul, smul_smul]; congr 1; ring

/-- Free-fluid reduction of `vmsJacobianKpp` ($\theta_k = 1$). -/
@[grind =] theorem vmsJacobianKpp_freeFluid (τ_1 : Fin n_p → ℝ)
    (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d)) (V_k : Fin n_p → ℝ) (I J : Fin n_n) :
    vmsJacobianKpp τ_1 (fun _ ↦ 1) gradS V_k I J =
      ∑ p : Fin n_p, τ_1 p * ⟪gradS I p, gradS J p⟫_ℝ * V_k p := by simp [vmsJacobianKpp_apply]

/-- Unified free-fluid Navier–Stokes VMS limit theorem: when $\theta_p^k = 1$,
$\nabla \theta_p^n = 0$, and $\widetilde{A}_p = \widetilde{B}_p = 0$, all five discrete VMS
residuals and Jacobian blocks reduce algebraically to incompressible Newtonian VMS operators. -/
theorem vms_freeFluid_limit (γ_N β_N Δt : ℝ) (τ_1 τ_2 eps_v_dot m_p V_k : Fin n_p → ℝ)
    (u_ddot_p u_dot_p : Fin n_p → EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin d))
    (S : Fin n_n → Fin n_p → ℝ) (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d))
    (p_k : Fin n_n → ℝ) (I J : Fin n_n) :
    vmsDiscreteMomResidual τ_2 (fun _ ↦ 1) eps_v_dot u_dot_p (fun _ ↦ 0) S gradS V_k I =
        (∑ p : Fin n_p, (τ_2 p * eps_v_dot p * V_k p) • gradS I p) ∧
      vmsDiscreteMassResidual τ_1 (fun _ ↦ 1) gradS u_ddot_p u_dot_p b
          (fun _ ↦ 0) (fun _ ↦ 0) m_p V_k p_k I =
        ((∑ p : Fin n_p, τ_1 p * ⟪gradS I p, u_ddot_p p - b⟫_ℝ * m_p p) +
          ∑ K : Fin n_n, (∑ p : Fin n_p, τ_1 p * ⟪gradS I p, gradS K p⟫_ℝ * V_k p) * p_k K) ∧
      vmsJacobianKuu γ_N β_N Δt τ_2 (fun _ ↦ 1) (fun _ ↦ 0) S gradS V_k I J =
        ((γ_N / (β_N * Δt)) • ∑ p : Fin n_p, (τ_2 p * V_k p) •
          Matrix.of fun i j ↦ gradS I p i * gradS J p j) ∧
      vmsJacobianKpu γ_N β_N Δt τ_1 (fun _ ↦ 1) S gradS (fun _ ↦ 0) (fun _ ↦ 0)
          m_p u_dot_p I J =
        (∑ p : Fin n_p, ((τ_1 p * S J p * m_p p) / (β_N * Δt ^ 2)) • gradS I p) ∧
      vmsJacobianKpp τ_1 (fun _ ↦ 1) gradS V_k I J =
        ∑ p : Fin n_p, τ_1 p * ⟪gradS I p, gradS J p⟫_ℝ * V_k p := by
  exact ⟨vmsDiscreteMomResidual_freeFluid τ_2 eps_v_dot u_dot_p S gradS V_k I,
    vmsDiscreteMassResidual_freeFluid τ_1 gradS u_ddot_p u_dot_p b m_p V_k p_k I,
    vmsJacobianKuu_freeFluid γ_N β_N Δt τ_2 S gradS V_k I J,
    vmsJacobianKpu_freeFluid γ_N β_N Δt τ_1 S gradS m_p u_dot_p I J,
    vmsJacobianKpp_freeFluid τ_1 gradS V_k I J⟩

section NewtonRelSec
variable (R_mom_k : Fin n_n → EuclideanSpace ℝ (Fin d)) (R_mass_k : Fin n_n → ℝ)
  (R_mom_0 : Fin n_n → EuclideanSpace ℝ (Fin d)) (R_mass_0 : Fin n_n → ℝ)

/-- Newton–Raphson relative residual criterion
$\mathcal{C}^{\mathrm{rel}} = \|\boldsymbol{R}^k\| / \|\boldsymbol{R}^0\|$. -/
def newtonRelCriterion : ℝ :=
  Real.sqrt ((∑ I : Fin n_n, ‖R_mom_k I‖ ^ 2) + ∑ I : Fin n_n, (R_mass_k I) ^ 2) /
    Real.sqrt ((∑ I : Fin n_n, ‖R_mom_0 I‖ ^ 2) + ∑ I : Fin n_n, (R_mass_0 I) ^ 2)
theorem newtonRelCriterion_def : newtonRelCriterion R_mom_k R_mass_k R_mom_0 R_mass_0 =
    Real.sqrt ((∑ I : Fin n_n, ‖R_mom_k I‖ ^ 2) + ∑ I : Fin n_n, (R_mass_k I) ^ 2) /
      Real.sqrt ((∑ I : Fin n_n, ‖R_mom_0 I‖ ^ 2) + ∑ I : Fin n_n, (R_mass_0 I) ^ 2) := by rfl
@[grind =] theorem newtonRelCriterion_apply :
    newtonRelCriterion R_mom_k R_mass_k R_mom_0 R_mass_0 =
      Real.sqrt ((∑ I : Fin n_n, ‖R_mom_k I‖ ^ 2) + ∑ I : Fin n_n, (R_mass_k I) ^ 2) /
        Real.sqrt ((∑ I : Fin n_n, ‖R_mom_0 I‖ ^ 2) + ∑ I : Fin n_n, (R_mass_0 I) ^ 2) := by rfl
end NewtonRelSec

private lemma combined_norm_eq_zero_iff (R_mom : Fin n_n → EuclideanSpace ℝ (Fin d))
    (R_mass : Fin n_n → ℝ) :
    Real.sqrt ((∑ I : Fin n_n, ‖R_mom I‖ ^ 2) + ∑ I : Fin n_n, (R_mass I) ^ 2) = 0 ↔
      R_mom = 0 ∧ R_mass = 0 := by
  have h1 : 0 ≤ ∑ I : Fin n_n, ‖R_mom I‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ I : Fin n_n, (R_mass I) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.sqrt_eq_zero (add_nonneg h1 h2), add_eq_zero_iff_of_nonneg h1 h2,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

/-- Nonnegativity of `newtonRelCriterion` and zero-residual equivalence for nonzero initial
residual. -/
theorem newtonRelCriterion_nonneg_and_eq_zero_iff (R_mom_k : Fin n_n → EuclideanSpace ℝ (Fin d))
    (R_mass_k : Fin n_n → ℝ) {R_mom_0 : Fin n_n → EuclideanSpace ℝ (Fin d)}
    {R_mass_0 : Fin n_n → ℝ} (h0 : R_mom_0 ≠ 0 ∨ R_mass_0 ≠ 0) :
    0 ≤ newtonRelCriterion R_mom_k R_mass_k R_mom_0 R_mass_0 ∧
      (newtonRelCriterion R_mom_k R_mass_k R_mom_0 R_mass_0 = 0 ↔
        R_mom_k = 0 ∧ R_mass_k = 0) := by
  have hnorm0_ne :
      Real.sqrt ((∑ I : Fin n_n, ‖R_mom_0 I‖ ^ 2) + ∑ I : Fin n_n, (R_mass_0 I) ^ 2) ≠ 0 := by
    rwa [ne_eq, combined_norm_eq_zero_iff, not_and_or]
  rw [newtonRelCriterion_apply]
  exact ⟨div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), by
    rw [div_eq_zero_iff, or_iff_left hnorm0_ne, combined_norm_eq_zero_iff]⟩

section NewtonEnSec
variable (γ_N β_N Δt : ℝ) (R_mom_k Δu : Fin n_n → EuclideanSpace ℝ (Fin d))
  (R_mass_k Δp : Fin n_n → ℝ)

/-- Newton–Raphson algorithmic-energy criterion
$\mathcal{C}^{\mathrm{en}} = \sqrt{-\boldsymbol{R}^{\mathrm{mom},k} \cdot \frac{\gamma_N}{\beta_N
\Delta t} \Delta \boldsymbol{u}^{k+1} - R^{\mathrm{mass},k} \cdot \Delta p^{k+1}}$. -/
def newtonEnergyCriterion : ℝ :=
  Real.sqrt (-(γ_N / (β_N * Δt)) * (∑ I : Fin n_n, ⟪R_mom_k I, Δu I⟫_ℝ) -
    ∑ I : Fin n_n, R_mass_k I * Δp I)
theorem newtonEnergyCriterion_def : newtonEnergyCriterion γ_N β_N Δt R_mom_k Δu R_mass_k Δp =
    Real.sqrt (-(γ_N / (β_N * Δt)) * (∑ I : Fin n_n, ⟪R_mom_k I, Δu I⟫_ℝ) -
      ∑ I : Fin n_n, R_mass_k I * Δp I) := by rfl
@[grind =] theorem newtonEnergyCriterion_apply :
    newtonEnergyCriterion γ_N β_N Δt R_mom_k Δu R_mass_k Δp =
      Real.sqrt (-(γ_N / (β_N * Δt)) * (∑ I : Fin n_n, ⟪R_mom_k I, Δu I⟫_ℝ) -
        ∑ I : Fin n_n, R_mass_k I * Δp I) := by rfl
@[simp] theorem newtonEnergyCriterion_zero_residual :
    newtonEnergyCriterion γ_N β_N Δt (fun _ ↦ 0) Δu (fun _ ↦ 0) Δp = 0 := by
  simp [newtonEnergyCriterion_apply]
end NewtonEnSec

/-- Along any Newton increment $(\Delta \boldsymbol{u}, \Delta p)$ solving the full VMS-stabilized
saddle-point step against total residual $(-\boldsymbol{R}^{\mathrm{mom}}_{\mathrm{tot}},
-R^{\mathrm{mass}}_{\mathrm{tot}})$, the radicand of `newtonEnergyCriterion` is bounded below by
$\frac{1}{2} (c \langle \Delta\boldsymbol{u}, A \Delta\boldsymbol{u} \rangle + \langle \Delta p,
D \Delta p \rangle) \ge 0$ (hence nonnegative), and `(newtonEnergyCriterion ...)^2` equals the
exact weighted VMS quadratic form $c \langle \Delta\boldsymbol{u}, A \Delta\boldsymbol{u} \rangle
+ \sum_{I, J} \Delta p_I \langle (\widehat{\boldsymbol{K}}_{pu})_{IJ}, \Delta\boldsymbol{u}_J
\rangle + \langle \Delta p, D \Delta p \rangle$. -/
theorem newtonEnergyCriterion_of_vms_step {A : Fin n_n → Fin n_n → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ u : Fin n_n → EuclideanSpace ℝ (Fin d),
      0 ≤ ∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (u I).ofLp (A I J *ᵥ (u J).ofLp))
    {γ_N β_N Δt : ℝ} (hc : 0 ≤ γ_N / (β_N * Δt)) (θ_k : Fin n_p → ℝ)
    (gradθ_n : Fin n_p → EuclideanSpace ℝ (Fin d)) (S : Fin n_n → Fin n_p → ℝ)
    (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d)) (V_k : Fin n_p → ℝ)
    {K_pu_hat : Fin n_n → Fin n_n → EuclideanSpace ℝ (Fin d)}
    {D : Matrix (Fin n_n) (Fin n_n) ℝ} (hD : D.PosSemidef)
    (hpspg : ∀ (u : Fin n_n → EuclideanSpace ℝ (Fin d)) (p : Fin n_n → ℝ),
      |∑ I : Fin n_n, ∑ J : Fin n_n, p I * ⟪K_pu_hat I J, u J⟫_ℝ| ≤
        (1 / 2) * ((γ_N / (β_N * Δt)) *
          (∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (u I).ofLp (A I J *ᵥ (u J).ofLp)) +
          dotProduct p (D *ᵥ p)))
    {R_mom_tot Δu : Fin n_n → EuclideanSpace ℝ (Fin d)} {R_mass_tot Δp : Fin n_n → ℝ}
    (hstep : stabilizedSaddleLinearMap A (jacobianKup θ_k gradθ_n S gradS V_k)
      (fun I J ↦ jacobianKpu γ_N β_N Δt θ_k gradθ_n S gradS V_k I J + K_pu_hat I J) D (Δu, Δp) =
        (-R_mom_tot, -R_mass_tot)) :
    (1 / 2) * ((γ_N / (β_N * Δt)) *
          (∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (Δu I).ofLp (A I J *ᵥ (Δu J).ofLp)) +
        dotProduct Δp (D *ᵥ Δp)) ≤
        -(γ_N / (β_N * Δt)) * (∑ I : Fin n_n, ⟪R_mom_tot I, Δu I⟫_ℝ) -
          ∑ I : Fin n_n, R_mass_tot I * Δp I ∧
      0 ≤ -(γ_N / (β_N * Δt)) * (∑ I : Fin n_n, ⟪R_mom_tot I, Δu I⟫_ℝ) -
          ∑ I : Fin n_n, R_mass_tot I * Δp I ∧
      (newtonEnergyCriterion γ_N β_N Δt R_mom_tot Δu R_mass_tot Δp) ^ 2 =
        (γ_N / (β_N * Δt)) *
            (∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (Δu I).ofLp (A I J *ᵥ (Δu J).ofLp)) +
          (∑ I : Fin n_n, ∑ J : Fin n_n, Δp I * ⟪K_pu_hat I J, Δu J⟫_ℝ) +
          dotProduct Δp (D *ᵥ Δp) := by
  have hen := vmsSaddleLinearMap_energy_eq A γ_N β_N Δt θ_k gradθ_n S gradS V_k K_pu_hat D Δu Δp
  change (γ_N / (β_N * Δt)) * (∑ I : Fin n_n,
      ⟪Δu I, (stabilizedSaddleLinearMap A _ _ D (Δu, Δp)).1 I⟫_ℝ) +
      (∑ I : Fin n_n, Δp I * (stabilizedSaddleLinearMap A _ _ D (Δu, Δp)).2 I) = _ at hen
  rw [hstep] at hen
  have hrad : -(γ_N / (β_N * Δt)) * (∑ I : Fin n_n, ⟪R_mom_tot I, Δu I⟫_ℝ) -
      (∑ I : Fin n_n, R_mass_tot I * Δp I) = (γ_N / (β_N * Δt)) *
        (∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (Δu I).ofLp (A I J *ᵥ (Δu J).ofLp)) +
        (∑ I : Fin n_n, ∑ J : Fin n_n, Δp I * ⟪K_pu_hat I J, Δu J⟫_ℝ) +
        dotProduct Δp (D *ᵥ Δp) := by
    rw [← hen]; simp only [Pi.neg_apply, inner_neg_right, Finset.sum_neg_distrib, mul_neg]
    rw [show ∑ I : Fin n_n, ⟪R_mom_tot I, Δu I⟫_ℝ = ∑ I : Fin n_n, ⟪Δu I, R_mom_tot I⟫_ℝ from
      Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _,
      show ∑ I : Fin n_n, R_mass_tot I * Δp I = ∑ I : Fin n_n, Δp I * R_mass_tot I from
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    ring
  have hlow := neg_le_of_abs_le (hpspg Δu Δp)
  have hD_nn : 0 ≤ dotProduct Δp (D *ᵥ Δp) := by simpa using hD.dotProduct_mulVec_nonneg Δp
  have hrad_lb : (1 / 2) * ((γ_N / (β_N * Δt)) *
        (∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (Δu I).ofLp (A I J *ᵥ (Δu J).ofLp)) +
      dotProduct Δp (D *ᵥ Δp)) ≤
      -(γ_N / (β_N * Δt)) * (∑ I : Fin n_n, ⟪R_mom_tot I, Δu I⟫_ℝ) -
        ∑ I : Fin n_n, R_mass_tot I * Δp I := by linarith
  have hrad_nn : 0 ≤ -(γ_N / (β_N * Δt)) * (∑ I : Fin n_n, ⟪R_mom_tot I, Δu I⟫_ℝ) -
      ∑ I : Fin n_n, R_mass_tot I * Δp I := by linarith [mul_nonneg hc (hA Δu)]
  refine ⟨hrad_lb, hrad_nn, ?_⟩
  rw [newtonEnergyCriterion_apply, Real.sq_sqrt hrad_nn, hrad]

/-- Symmetric-saddle specialization ($\widehat{\boldsymbol{K}}_{pu} = 0$, corresponding to the
$\tau_1 = 0$ pure grad-div limit) of `newtonEnergyCriterion_of_vms_step`: along any Newton
increment $(\Delta \boldsymbol{u}, \Delta p)$ solving the zero-PSPG saddle-point step, the
radicand of `newtonEnergyCriterion` is nonnegative and its square equals
$\frac{\gamma_N}{\beta_N \Delta t} \langle \Delta\boldsymbol{u}, A \Delta\boldsymbol{u} \rangle +
\langle \Delta p, D \Delta p \rangle$. -/
theorem newtonEnergyCriterion_of_zero_pspg_step {A : Fin n_n → Fin n_n → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ u : Fin n_n → EuclideanSpace ℝ (Fin d),
      0 ≤ ∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (u I).ofLp (A I J *ᵥ (u J).ofLp))
    {γ_N β_N Δt : ℝ} (hc : 0 ≤ γ_N / (β_N * Δt)) (θ_k : Fin n_p → ℝ)
    (gradθ_n : Fin n_p → EuclideanSpace ℝ (Fin d)) (S : Fin n_n → Fin n_p → ℝ)
    (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d)) (V_k : Fin n_p → ℝ)
    {D : Matrix (Fin n_n) (Fin n_n) ℝ} (hD : D.PosSemidef)
    {R_mom_k Δu : Fin n_n → EuclideanSpace ℝ (Fin d)} {R_mass_k Δp : Fin n_n → ℝ}
    (hstep : stabilizedSaddleLinearMap A (jacobianKup θ_k gradθ_n S gradS V_k)
      (jacobianKpu γ_N β_N Δt θ_k gradθ_n S gradS V_k) D (Δu, Δp) = (-R_mom_k, -R_mass_k)) :
    0 ≤ -(γ_N / (β_N * Δt)) * (∑ I : Fin n_n, ⟪R_mom_k I, Δu I⟫_ℝ) -
        ∑ I : Fin n_n, R_mass_k I * Δp I ∧
      (newtonEnergyCriterion γ_N β_N Δt R_mom_k Δu R_mass_k Δp) ^ 2 =
        (γ_N / (β_N * Δt)) *
            (∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (Δu I).ofLp (A I J *ᵥ (Δu J).ofLp)) +
          dotProduct Δp (D *ᵥ Δp) := by
  have hpspg : ∀ (u : Fin n_n → EuclideanSpace ℝ (Fin d)) (p : Fin n_n → ℝ),
      |∑ I : Fin n_n, ∑ J : Fin n_n,
          p I * ⟪(0 : Fin n_n → Fin n_n → EuclideanSpace ℝ (Fin d)) I J, u J⟫_ℝ| ≤
        (1 / 2) * ((γ_N / (β_N * Δt)) *
          (∑ I : Fin n_n, ∑ J : Fin n_n, dotProduct (u I).ofLp (A I J *ᵥ (u J).ofLp)) +
          dotProduct p (D *ᵥ p)) := fun u p ↦ by
    simp only [Pi.zero_apply, inner_zero_left, mul_zero, Finset.sum_const_zero, abs_zero]
    exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hc (hA u))
      (by simpa using hD.dotProduct_mulVec_nonneg p))
  have hfull := newtonEnergyCriterion_of_vms_step hA hc θ_k gradθ_n S gradS V_k hD hpspg
    (by simpa using hstep)
  exact ⟨hfull.2.1, by simpa using hfull.2.2⟩

end CoercivitySaddlePointAndLimits

end Papers.arxiv_2402_11719
