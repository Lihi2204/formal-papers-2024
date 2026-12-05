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

public import Papers.arxiv_2402_11719.KernelCorrection

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Discretized Mixed MPM System, Voigt Constitutive Law, and Newmark-β Linearization

This module formalizes the spatially discretized mixed finite-element / material-point balance
residuals, 3D Voigt viscous constitutive law, implicit Newmark-$\beta$ kinematic updates and
linearization, Forchheimer drag linearization, and unstabilized discrete Jacobian blocks in
`arXiv:2402.11719v1` (Chandra, Hashimoto, Kamrin, and Soga) under standard Lean axioms:

1. **Discrete residuals and 3D Voigt constitutive law**: nodal momentum and mass-balance residuals
   over `Fin n_n` and `Fin n_p`, particle-quadrature factorization of mass continuity, 3D Voigt
   engineering strain-rate vector, isotropic viscous constitutive matrix
   $\mathbb{C} = \mathrm{diag}(2,2,2,1,1,1)\widetilde{\mu}$, exact Voigt-to-tensor viscous energy
   equivalence, and symmetry / positive definiteness of $\mathbb{C}$.
2. **Newmark-$\beta$ kinematics, Forchheimer linearization, and discrete Jacobian coupling**:
   implicit Newmark acceleration and velocity updates and their Fréchet derivatives, bottom-plate
   displacement increment enforcing prescribed boundary velocity on a reset MPM grid, Fréchet
   derivative of $(\widetilde{A} + \widetilde{B}\|\boldsymbol{v}\|)\boldsymbol{v}$ at
   $\boldsymbol{v} \neq 0$, symmetric positive semi-definite dyadic tangent
   $\boldsymbol{w} \otimes \dot{\boldsymbol{u}}$, off-diagonal Jacobian block scaling
   $\boldsymbol{K}_{pu} = -\gamma_N (\beta_N \Delta t)^{-1} \boldsymbol{K}_{up}^{\mathsf{T}}$,
   and singularity of the unstabilized saddle-point operator on nontrivial $\boldsymbol{K}_{up}$
   pressure nullmodes (including a concrete 1D checkerboard mode).

## Main declarations

* `particleVelDiv`, `discreteMomResidual`, `discreteMassResidual`,
  `discreteMassResidual_eq_particle_sum`, `voigtStrainVec`, `voigtConstitutiveMat`,
  `voigtStrainVec_constitutive_energy_eq`, `voigtConstitutiveMat_posSemidef`,
  `voigtConstitutiveMat_posDef`
* `newmarkAcc`, `newmarkVel`, `newmarkBottomDispBC`, `fderiv_newmarkAcc`, `fderiv_newmarkVel`,
  `newmarkVel_newmarkBottomDispBC`, `forchheimerDragFactor`, `dyadicNormVel`,
  `hasFDerivAt_forchheimerDragFactor`, `dyadicNormVel_isSymm`, `dyadicNormVel_posSemidef`
* `jacobianKuu`, `jacobianKuu_transpose`, `jacobianKup`, `jacobianKpu`,
  `jacobianKpu_eq_neg_smul_jacobianKup_transpose`, `unstabilizedLinearOp`,
  `unstabilizedLinearOp_not_injective_of_kup_kernel`, `jacobianKup_sum_const_pressure`,
  `unstabilized_checkerboard_nullmode_1d`

## Source correspondence

Corresponds to `article.tex` (`arXiv:2402.11719v1`):
* `\label{eq:momentum_balance_discrete_residual}`, `\label{eq:mass_balance_discrete_residual}`,
  `\label{eq:iterative_porosity}` — `particleVelDiv`, `discreteMomResidual`,
  `discreteMassResidual`, `discreteMassResidual_eq_particle_sum`, `voigtStrainVec`,
  `voigtConstitutiveMat`, `voigtStrainVec_constitutive_energy_eq` (with iterative Taylor porosity
  update given by `taylorPorosityUpdate` in `KernelCorrection`).
* `\label{eq:linearization_kinematics}`, `\label{subsec:couette_flow_composite}` — `newmarkAcc`,
  `newmarkVel`, `newmarkBottomDispBC`, `fderiv_newmarkAcc`, `fderiv_newmarkVel`,
  `newmarkVel_newmarkBottomDispBC`, `forchheimerDragFactor`, `dyadicNormVel`,
  `hasFDerivAt_forchheimerDragFactor`.
* `\label{eq:lin_sys_equation}`, `\label{eq:LHS_matrix_uu}`, `\label{eq:LHS_matrix_up}`,
  `\label{eq:LHS_matrix_pu}` — `jacobianKuu`, `jacobianKup`, `jacobianKpu`,
  `jacobianKpu_eq_neg_smul_jacobianKup_transpose`, `unstabilizedLinearOp`,
  `unstabilizedLinearOp_not_injective_of_kup_kernel`, `unstabilized_checkerboard_nullmode_1d`.

-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2402_11719

/-! ### Discrete Galerkin–MPM Residuals and 3D Voigt Constitutive Law -/

section DiscreteResidualsAndVoigt

variable {d m n_n n_p : ℕ}

/-- Discrete velocity divergence $(\dot{\varepsilon}_v)_p = \sum_I \langle \nabla S_{Ip},
\dot{\boldsymbol{u}}_I \rangle$ at material point $p$. -/
def particleVelDiv (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d))
    (u_dot : Fin n_n → EuclideanSpace ℝ (Fin d)) (p : Fin n_p) : ℝ :=
  ∑ I : Fin n_n, ⟪gradS I p, u_dot I⟫_ℝ

theorem particleVelDiv_def (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d))
    (u_dot : Fin n_n → EuclideanSpace ℝ (Fin d)) :
    particleVelDiv gradS u_dot = fun p ↦ ∑ I : Fin n_n, ⟪gradS I p, u_dot I⟫_ℝ := by rfl

@[simp, grind =]
theorem particleVelDiv_apply (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d))
    (u_dot : Fin n_n → EuclideanSpace ℝ (Fin d)) (p : Fin n_p) :
    particleVelDiv gradS u_dot p = ∑ I : Fin n_n, ⟪gradS I p, u_dot I⟫_ℝ := by rfl

section MomRes
variable (m_nodal : Fin n_n → ℝ) (u_ddot u_dot : Fin n_n → EuclideanSpace ℝ (Fin d))
  (u_dot_p : Fin n_p → EuclideanSpace ℝ (Fin d)) (p_nodal : Fin n_n → ℝ)
  (B : Fin n_n → Fin n_p → Matrix (Fin m) (Fin d) ℝ) (s_p : Fin n_p → Fin m → ℝ)
  (θ_p ρ_p V_p m_p A_tilde B_tilde : Fin n_p → ℝ) (gradθ_p : Fin n_p → EuclideanSpace ℝ (Fin d))
  (b : EuclideanSpace ℝ (Fin d)) (S : Fin n_n → Fin n_p → ℝ)
  (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d))
  (tGamma : Fin n_n → EuclideanSpace ℝ (Fin d))

/-- Discretized nodal momentum-balance residual vector $\boldsymbol{R}^{\mathrm{mom}}_I$ on
`EuclideanSpace ℝ (Fin d)` combining lumped inertia, Voigt shear-stress contraction, body force,
pressure–buoyancy coupling, Neumann boundary traction $\boldsymbol{t}^\Gamma_I$, and drag. -/
def discreteMomResidual (I : Fin n_n) : EuclideanSpace ℝ (Fin d) :=
  m_nodal I • u_ddot I +
    (∑ p : Fin n_p,
      V_p p • (WithLp.toLp 2 ((B I p).transpose *ᵥ s_p p) - (θ_p p * ρ_p p * S I p) • b)) -
    (∑ J : Fin n_n, p_nodal J •
      (∑ p : Fin n_p, V_p p • ((θ_p p * S J p) • gradS I p + (S I p * S J p) • gradθ_p p))) -
    tGamma I + (∑ p : Fin n_p, (A_tilde p + B_tilde p * ‖u_dot_p p‖) * S I p * m_p p) • u_dot I

theorem discreteMomResidual_def :
    discreteMomResidual m_nodal u_ddot u_dot u_dot_p p_nodal B s_p θ_p ρ_p V_p m_p A_tilde B_tilde
      gradθ_p b S gradS tGamma = fun I ↦ m_nodal I • u_ddot I +
        (∑ p : Fin n_p,
          V_p p • (WithLp.toLp 2 ((B I p).transpose *ᵥ s_p p) - (θ_p p * ρ_p p * S I p) • b)) -
        (∑ J : Fin n_n, p_nodal J •
          (∑ p : Fin n_p, V_p p • ((θ_p p * S J p) • gradS I p + (S I p * S J p) • gradθ_p p))) -
        tGamma I +
        (∑ p : Fin n_p, (A_tilde p + B_tilde p * ‖u_dot_p p‖) * S I p * m_p p) • u_dot I := by rfl

@[simp, grind =]
theorem discreteMomResidual_apply (I : Fin n_n) :
    discreteMomResidual m_nodal u_ddot u_dot u_dot_p p_nodal B s_p θ_p ρ_p V_p m_p A_tilde B_tilde
      gradθ_p b S gradS tGamma I = m_nodal I • u_ddot I +
        (∑ p : Fin n_p,
          V_p p • (WithLp.toLp 2 ((B I p).transpose *ᵥ s_p p) - (θ_p p * ρ_p p * S I p) • b)) -
        (∑ J : Fin n_n, p_nodal J •
          (∑ p : Fin n_p, V_p p • ((θ_p p * S J p) • gradS I p + (S I p * S J p) • gradθ_p p))) -
        tGamma I +
        (∑ p : Fin n_p, (A_tilde p + B_tilde p * ‖u_dot_p p‖) * S I p * m_p p) • u_dot I := by rfl
end MomRes

section MassRes
variable (θ_p : Fin n_p → ℝ) (gradθ_p : Fin n_p → EuclideanSpace ℝ (Fin d))
  (S : Fin n_n → Fin n_p → ℝ) (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d))
  (V_p : Fin n_p → ℝ) (u_dot : Fin n_n → EuclideanSpace ℝ (Fin d))

/-- Discretized nodal mass-balance residual
$R^{\mathrm{mass}}_I = \sum_J \sum_p (\theta_p S_{Ip} \langle \nabla S_{Jp},
\dot{\boldsymbol{u}}_J \rangle + S_{Ip} S_{Jp} \langle \nabla \theta_p,
\dot{\boldsymbol{u}}_J \rangle) V_p$. -/
def discreteMassResidual (I : Fin n_n) : ℝ :=
  ∑ J : Fin n_n, ∑ p : Fin n_p,
    (θ_p p * S I p * ⟪gradS J p, u_dot J⟫_ℝ + S I p * S J p * ⟪gradθ_p p, u_dot J⟫_ℝ) * V_p p

theorem discreteMassResidual_def :
    discreteMassResidual θ_p gradθ_p S gradS V_p u_dot = fun I ↦ ∑ J : Fin n_n, ∑ p : Fin n_p,
      (θ_p p * S I p * ⟪gradS J p, u_dot J⟫_ℝ + S I p * S J p * ⟪gradθ_p p, u_dot J⟫_ℝ) *
        V_p p := by rfl

@[grind =]
theorem discreteMassResidual_apply (I : Fin n_n) :
    discreteMassResidual θ_p gradθ_p S gradS V_p u_dot I = ∑ J : Fin n_n, ∑ p : Fin n_p,
      (θ_p p * S I p * ⟪gradS J p, u_dot J⟫_ℝ + S I p * S J p * ⟪gradθ_p p, u_dot J⟫_ℝ) *
        V_p p := by rfl

@[simp]
theorem discreteMassResidual_zero_vel (I : Fin n_n) :
    discreteMassResidual θ_p gradθ_p S gradS V_p (fun _ ↦ 0) I = 0 := by
  simp [discreteMassResidual_apply]

/-- Particle-quadrature factorization of `discreteMassResidual`. -/
theorem discreteMassResidual_eq_particle_sum (I : Fin n_n) :
    discreteMassResidual θ_p gradθ_p S gradS V_p u_dot I = ∑ p : Fin n_p, S I p *
      (θ_p p * particleVelDiv gradS u_dot p +
        ⟪gradθ_p p, ∑ J : Fin n_n, S J p • u_dot J⟫_ℝ) * V_p p := by
  rw [discreteMassResidual_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [particleVelDiv_apply, inner_sum, Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum,
    add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ ↦ by rw [inner_smul_right]; ring
end MassRes

/-- 3D Voigt engineering strain-rate vector $[G_{00}, G_{11}, G_{22}, G_{01} + G_{10},
G_{12} + G_{21}, G_{02} + G_{20}]^{\mathsf{T}}$. -/
def voigtStrainVec (G : Matrix (Fin 3) (Fin 3) ℝ) : Fin 6 → ℝ :=
  ![G 0 0, G 1 1, G 2 2, G 0 1 + G 1 0, G 1 2 + G 2 1, G 0 2 + G 2 0]

theorem voigtStrainVec_def : voigtStrainVec = fun G : Matrix (Fin 3) (Fin 3) ℝ ↦
    ![G 0 0, G 1 1, G 2 2, G 0 1 + G 1 0, G 1 2 + G 2 1, G 0 2 + G 2 0] := by rfl

@[simp, grind =]
theorem voigtStrainVec_apply (G : Matrix (Fin 3) (Fin 3) ℝ) : voigtStrainVec G =
    ![G 0 0, G 1 1, G 2 2, G 0 1 + G 1 0, G 1 2 + G 2 1, G 0 2 + G 2 0] := by rfl

/-- 3D viscous Voigt matrix $\mathbb{C} = \mathrm{diag}(2, 2, 2, 1, 1, 1)\widetilde{\mu}$. -/
def voigtConstitutiveMat (μ_tilde : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal ![2 * μ_tilde, 2 * μ_tilde, 2 * μ_tilde, μ_tilde, μ_tilde, μ_tilde]

theorem voigtConstitutiveMat_def : voigtConstitutiveMat = fun μ_tilde ↦
    Matrix.diagonal ![2 * μ_tilde, 2 * μ_tilde, 2 * μ_tilde, μ_tilde, μ_tilde, μ_tilde] := by rfl

@[grind =]
theorem voigtConstitutiveMat_apply (μ_tilde : ℝ) : voigtConstitutiveMat μ_tilde =
    Matrix.diagonal ![2 * μ_tilde, 2 * μ_tilde, 2 * μ_tilde, μ_tilde, μ_tilde, μ_tilde] := by rfl

/-- Exact 3D Voigt-to-tensor viscous energy identity. -/
theorem voigtStrainVec_constitutive_energy_eq (μ_tilde : ℝ) (G₁ G₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    dotProduct (voigtStrainVec G₁) (voigtConstitutiveMat μ_tilde *ᵥ voigtStrainVec G₂) =
      2 * μ_tilde * ∑ i : Fin 3, ∑ j : Fin 3,
        ((1 / 2 : ℝ) * (G₁ i j + G₁ j i)) * ((1 / 2 : ℝ) * (G₂ i j + G₂ j i)) := by
  simp only [voigtStrainVec_apply, voigtConstitutiveMat_apply, Matrix.mulVec_diagonal, dotProduct,
    Fin.sum_univ_six, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Symmetry of `voigtConstitutiveMat μ_tilde`. -/
theorem voigtConstitutiveMat_isSymm (μ_tilde : ℝ) : (voigtConstitutiveMat μ_tilde).IsSymm := by
  rw [voigtConstitutiveMat_apply]
  exact Matrix.isSymm_diagonal _

/-- Positive semi-definiteness of `voigtConstitutiveMat μ_tilde` for $0 \le \widetilde{\mu}$. -/
theorem voigtConstitutiveMat_posSemidef {μ_tilde : ℝ} (hμ : 0 ≤ μ_tilde) :
    (voigtConstitutiveMat μ_tilde).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simpa using voigtConstitutiveMat_isSymm μ_tilde, fun x ↦ ?_⟩
  simp only [voigtConstitutiveMat_apply, star_trivial, dotProduct, Matrix.mulVec_diagonal,
    Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
    sq_nonneg (x 3), sq_nonneg (x 4), sq_nonneg (x 5)]

/-- Strict positive definiteness of `voigtConstitutiveMat μ_tilde` for $0 < \widetilde{\mu}$. -/
theorem voigtConstitutiveMat_posDef {μ_tilde : ℝ} (hμ : 0 < μ_tilde) :
    (voigtConstitutiveMat μ_tilde).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by simpa using voigtConstitutiveMat_isSymm μ_tilde) fun x hx ↦ ?_
  obtain ⟨k, hxk⟩ : ∃ k : Fin 6, x k ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  simp only [voigtConstitutiveMat_apply, star_trivial, dotProduct, Matrix.mulVec_diagonal,
    Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  (fin_cases k) <;> {
    dsimp at hxk
    nlinarith [sq_pos_of_ne_zero hxk, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
      sq_nonneg (x 3), sq_nonneg (x 4), sq_nonneg (x 5)] }

/-- Nonnegativity of viscous Voigt dissipation for $0 \le \widetilde{\mu}$. -/
theorem voigtStrainVec_energy_nonneg {μ_tilde : ℝ} (hμ : 0 ≤ μ_tilde)
    (G : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ dotProduct (voigtStrainVec G) (voigtConstitutiveMat μ_tilde *ᵥ voigtStrainVec G) := by
  simpa using (voigtConstitutiveMat_posSemidef hμ).dotProduct_mulVec_nonneg (voigtStrainVec G)

end DiscreteResidualsAndVoigt

/-! ### Newmark-β Kinematics, Forchheimer Linearization, and Discrete Jacobian Blocks -/

section NewmarkAndJacobianLinearization

variable {d m n_n n_p : ℕ}

section NewmarkDefs
variable (β_N γ_N Δt : ℝ) (u_next u_n v_bottom v_n a_n : EuclideanSpace ℝ (Fin d))

/-- Implicit Newmark-$\beta$ acceleration update
$\boldsymbol{a}^{n+1} = \frac{1}{\beta_N \Delta t^2}(\boldsymbol{u}^{n+1} - \boldsymbol{u}^n -
\Delta t \boldsymbol{v}^n) - \frac{1 - 2\beta_N}{2\beta_N} \boldsymbol{a}^n$. -/
def newmarkAcc : EuclideanSpace ℝ (Fin d) :=
  (1 / (β_N * Δt ^ 2)) • (u_next - u_n - Δt • v_n) - ((1 - 2 * β_N) / (2 * β_N)) • a_n

theorem newmarkAcc_def : newmarkAcc (d := d) β_N Δt = fun u_next u_n v_n a_n ↦
    (1 / (β_N * Δt ^ 2)) • (u_next - u_n - Δt • v_n) - ((1 - 2 * β_N) / (2 * β_N)) • a_n := by rfl

@[simp, grind =]
theorem newmarkAcc_apply : newmarkAcc β_N Δt u_next u_n v_n a_n =
    (1 / (β_N * Δt ^ 2)) • (u_next - u_n - Δt • v_n) - ((1 - 2 * β_N) / (2 * β_N)) • a_n := by rfl

/-- Implicit Newmark-$\beta$ velocity update
$\boldsymbol{v}^{n+1} = \boldsymbol{v}^n + \Delta t ((1 - \gamma_N) \boldsymbol{a}^n +
\gamma_N \boldsymbol{a}^{n+1})$. -/
def newmarkVel : EuclideanSpace ℝ (Fin d) :=
  v_n + Δt • ((1 - γ_N) • a_n + γ_N • newmarkAcc β_N Δt u_next u_n v_n a_n)

theorem newmarkVel_def : newmarkVel (d := d) β_N γ_N Δt = fun u_next u_n v_n a_n ↦
    v_n + Δt • ((1 - γ_N) • a_n + γ_N • newmarkAcc β_N Δt u_next u_n v_n a_n) := by rfl

@[simp, grind =]
theorem newmarkVel_apply : newmarkVel β_N γ_N Δt u_next u_n v_n a_n =
    v_n + Δt • ((1 - γ_N) • a_n + γ_N • newmarkAcc β_N Δt u_next u_n v_n a_n) := by rfl

/-- Exact Fréchet derivative
$\delta_{\boldsymbol{u}}(\boldsymbol{a}) = \frac{1}{\beta_N \Delta t^2} \boldsymbol{I}$ of
`newmarkAcc`. -/
theorem hasFDerivAt_newmarkAcc :
    HasFDerivAt (fun u ↦ newmarkAcc β_N Δt u u_n v_n a_n)
      ((1 / (β_N * Δt ^ 2)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) u_next := by
  have hraw : HasFDerivAt (fun u ↦ newmarkAcc β_N Δt u u_n v_n a_n)
      ((1 / (β_N * Δt ^ 2)) •
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - 0) - 0) - 0) u_next :=
    ((((hasFDerivAt_id u_next).sub (hasFDerivAt_const u_n u_next)).sub
      (hasFDerivAt_const (Δt • v_n) u_next)).const_smul (1 / (β_N * Δt ^ 2))).sub
      (hasFDerivAt_const (((1 - 2 * β_N) / (2 * β_N)) • a_n) u_next)
  simpa only [sub_zero] using hraw

/-- Evaluation of `fderiv` of `newmarkAcc` with respect to `u_next`. -/
theorem fderiv_newmarkAcc :
    fderiv ℝ (fun u ↦ newmarkAcc β_N Δt u u_n v_n a_n) u_next =
      (1 / (β_N * Δt ^ 2)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  exact (hasFDerivAt_newmarkAcc β_N Δt u_next u_n v_n a_n).fderiv

/-- Nonhomogeneous Newmark-$\beta$ displacement increment enforcing boundary velocity
`v_bottom`. -/
def newmarkBottomDispBC : EuclideanSpace ℝ (Fin d) :=
  ((β_N * Δt) / γ_N) • v_bottom + ((1 - β_N / γ_N) * Δt) • v_n +
    ((1 / 2 - β_N / γ_N) * Δt ^ 2) • a_n

theorem newmarkBottomDispBC_def :
    newmarkBottomDispBC (d := d) β_N γ_N Δt = fun v_bottom v_n a_n ↦
      ((β_N * Δt) / γ_N) • v_bottom + ((1 - β_N / γ_N) * Δt) • v_n +
        ((1 / 2 - β_N / γ_N) * Δt ^ 2) • a_n := by rfl

@[simp, grind =]
theorem newmarkBottomDispBC_apply :
    newmarkBottomDispBC β_N γ_N Δt v_bottom v_n a_n =
      ((β_N * Δt) / γ_N) • v_bottom + ((1 - β_N / γ_N) * Δt) • v_n +
        ((1 / 2 - β_N / γ_N) * Δt ^ 2) • a_n := by rfl
end NewmarkDefs

/-- Expanded closed-form representation of `newmarkVel` for $\beta_N \neq 0$ and
$\Delta t \neq 0$. -/
theorem newmarkVel_eq_expanded {β_N γ_N Δt : ℝ} (hβ : β_N ≠ 0) (hΔt : Δt ≠ 0)
    (u_next u_n v_n a_n : EuclideanSpace ℝ (Fin d)) :
    newmarkVel β_N γ_N Δt u_next u_n v_n a_n =
      (γ_N / (β_N * Δt)) • (u_next - u_n) + (1 - γ_N / β_N) • v_n +
        (Δt * (1 - γ_N / (2 * β_N))) • a_n := by
  ext i
  simp only [newmarkVel_apply, newmarkAcc_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  field_simp [hβ, hΔt]; ring

/-- Exact Fréchet derivative $\delta_{\boldsymbol{u}}(\boldsymbol{v}) = \frac{\gamma_N}{\beta_N
\Delta t} \boldsymbol{I}$ of `newmarkVel` when $\beta_N \neq 0$ and $\Delta t \neq 0$. -/
theorem hasFDerivAt_newmarkVel {β_N γ_N Δt : ℝ} (hβ : β_N ≠ 0) (hΔt : Δt ≠ 0)
    (u_next u_n v_n a_n : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun u ↦ newmarkVel β_N γ_N Δt u u_n v_n a_n)
      ((γ_N / (β_N * Δt)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) u_next := by
  have hacc := hasFDerivAt_newmarkAcc β_N Δt u_next u_n v_n a_n
  have hraw : HasFDerivAt (fun u ↦ newmarkVel β_N γ_N Δt u u_n v_n a_n)
      (0 + Δt • (0 + γ_N • ((1 / (β_N * Δt ^ 2)) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))) u_next :=
    (hasFDerivAt_const v_n u_next).add
      (((hasFDerivAt_const ((1 - γ_N) • a_n) u_next).add (hacc.const_smul γ_N)).const_smul Δt)
  convert hraw using 1; ext w i
  simp only [zero_add, smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hβ, hΔt]

/-- Evaluation of `fderiv` of `newmarkVel` for $\beta_N \neq 0$ and $\Delta t \neq 0$. -/
theorem fderiv_newmarkVel {β_N γ_N Δt : ℝ} (hβ : β_N ≠ 0) (hΔt : Δt ≠ 0)
    (u_next u_n v_n a_n : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun u ↦ newmarkVel β_N γ_N Δt u u_n v_n a_n) u_next =
      (γ_N / (β_N * Δt)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  exact (hasFDerivAt_newmarkVel hβ hΔt u_next u_n v_n a_n).fderiv

/-- On a reset MPM grid ($\boldsymbol{u}^n_I = 0$), `newmarkBottomDispBC` yields exact Newmark
velocity `v_bottom` whenever $\beta_N \neq 0$, $\gamma_N \neq 0$, and $\Delta t \neq 0$. -/
theorem newmarkVel_newmarkBottomDispBC {β_N γ_N Δt : ℝ} (hβ : β_N ≠ 0) (hγ : γ_N ≠ 0)
    (hΔt : Δt ≠ 0) (v_bottom v_n a_n : EuclideanSpace ℝ (Fin d)) :
    newmarkVel β_N γ_N Δt (newmarkBottomDispBC β_N γ_N Δt v_bottom v_n a_n) 0 v_n a_n =
      v_bottom := by
  rw [newmarkVel_eq_expanded hβ hΔt, sub_zero, newmarkBottomDispBC_apply]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hβ, hγ, hΔt]; ring

/-- Nonlinear Forchheimer velocity factor $(\widetilde{A} + \widetilde{B}\|\boldsymbol{v}\|)
\boldsymbol{v}$. -/
def forchheimerDragFactor (A_tilde B_tilde : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (A_tilde + B_tilde * ‖v‖) • v

theorem forchheimerDragFactor_def (A_tilde B_tilde : ℝ) :
    forchheimerDragFactor (d := d) A_tilde B_tilde =
      fun v ↦ (A_tilde + B_tilde * ‖v‖) • v := by rfl

@[simp, grind =]
theorem forchheimerDragFactor_apply (A_tilde B_tilde : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    forchheimerDragFactor A_tilde B_tilde v = (A_tilde + B_tilde * ‖v‖) • v := by rfl

/-- The Forchheimer drag factor vanishes at zero velocity. -/
@[grind =]
theorem forchheimerDragFactor_zero (A_tilde B_tilde : ℝ) :
    forchheimerDragFactor A_tilde B_tilde (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [forchheimerDragFactor_apply]

/-- Normalized velocity dyadic matrix $(\boldsymbol{w} \otimes \dot{\boldsymbol{u}})_{ij} =
(\|\boldsymbol{v}\|^{-1} v_i) v_j$. -/
def dyadicNormVel (v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (‖v‖⁻¹ * v i) * v j

theorem dyadicNormVel_def :
    dyadicNormVel (d := d) = fun v ↦ Matrix.of fun i j ↦ (‖v‖⁻¹ * v i) * v j := by rfl

@[simp, grind =]
theorem dyadicNormVel_apply (v : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    dyadicNormVel v i j = (‖v‖⁻¹ * v i) * v j := by rfl

@[simp]
theorem dyadicNormVel_zero : dyadicNormVel (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i j; simp

private lemma hasFDerivAt_euclidean_norm {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) (innerSL ℝ (‖v‖⁻¹ • v)) v := by
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (‖y‖ ^ 2))
      ((1 / (2 * Real.sqrt (‖v‖ ^ 2))) • (2 • innerSL ℝ v)) v :=
    (Real.hasDerivAt_sqrt (pow_pos hvpos 2).ne').comp_hasFDerivAt v
      (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (‖y‖ ^ 2)) = fun y ↦ ‖y‖ :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
  rw [hfun, Real.sqrt_sq hvpos.le] at hcomp
  convert hcomp using 1; ext w
  simp only [innerSL_apply_apply, smul_apply, inner_smul_left, RCLike.conj_to_real, nsmul_eq_mul,
    Nat.cast_ofNat, smul_eq_mul]
  field_simp [hvpos.ne']

/-- Exact Fréchet derivative of `forchheimerDragFactor` at $v \neq 0$:
$\delta v \mapsto (\widetilde{A} + \widetilde{B}\|v\|)\delta v +
\widetilde{B}\langle \|v\|^{-1} v, \delta v \rangle v$. -/
theorem hasFDerivAt_forchheimerDragFactor (A_tilde B_tilde : ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    HasFDerivAt (forchheimerDragFactor A_tilde B_tilde)
      ((A_tilde + B_tilde * ‖v‖) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        B_tilde • (innerSL ℝ (‖v‖⁻¹ • v)).smulRight v) v := by
  have hφ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ A_tilde + B_tilde * ‖y‖)
      (0 + B_tilde • innerSL ℝ (‖v‖⁻¹ • v)) v :=
    (hasFDerivAt_const A_tilde v).add ((hasFDerivAt_euclidean_norm hv).const_mul B_tilde)
  have hraw : HasFDerivAt (forchheimerDragFactor A_tilde B_tilde)
      ((A_tilde + B_tilde * ‖v‖) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        (0 + B_tilde • innerSL ℝ (‖v‖⁻¹ • v)).smulRight v) v :=
    hφ.smul (hasFDerivAt_id v)
  convert hraw using 1; ext δv i
  simp only [add_apply, smul_apply, zero_add, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- Pointwise evaluation of `fderiv` of `forchheimerDragFactor` at $v \neq 0$. -/
theorem fderiv_forchheimerDragFactor_apply (A_tilde B_tilde : ℝ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) (δv : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (forchheimerDragFactor A_tilde B_tilde) v δv =
      (A_tilde + B_tilde * ‖v‖) • δv + B_tilde • (⟪‖v‖⁻¹ • v, δv⟫_ℝ • v) := by
  rw [(hasFDerivAt_forchheimerDragFactor A_tilde B_tilde hv).fderiv, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]

/-- Symmetry $\boldsymbol{w} \otimes \dot{\boldsymbol{u}} = (\boldsymbol{w} \otimes
\dot{\boldsymbol{u}})^{\mathsf{T}}$ of `dyadicNormVel v`. -/
theorem dyadicNormVel_isSymm (v : EuclideanSpace ℝ (Fin d)) : (dyadicNormVel v).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp [dyadicNormVel_apply]; ring

/-- Action of `dyadicNormVel v` on $\delta v$ equals
$\langle \|v\|^{-1} v, \delta v \rangle v$. -/
theorem dyadicNormVel_mulVec_eq_inner_smul (v δv : EuclideanSpace ℝ (Fin d)) :
    WithLp.toLp 2 (dyadicNormVel v *ᵥ δv.ofLp) = ⟪‖v‖⁻¹ • v, δv⟫_ℝ • v := by
  ext i
  simp only [dyadicNormVel_apply, Matrix.mulVec, dotProduct, PiLp.smul_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic form identity $x^{\mathsf{T}} (\mathrm{dyadicNormVel}\,v) x = \|v\|^{-1}
(\sum_i v_i x_i)^2$. -/
theorem dyadicNormVel_dotProduct_mulVec (v : EuclideanSpace ℝ (Fin d)) (x : Fin d → ℝ) :
    dotProduct x (dyadicNormVel v *ᵥ x) = ‖v‖⁻¹ * (∑ i : Fin d, v i * x i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, dyadicNormVel_apply, sq, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Positive semi-definiteness of `dyadicNormVel v`. -/
theorem dyadicNormVel_posSemidef (v : EuclideanSpace ℝ (Fin d)) :
    (dyadicNormVel v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simpa using dyadicNormVel_isSymm v, fun x ↦ ?_⟩
  change 0 ≤ dotProduct x (dyadicNormVel v *ᵥ x)
  rw [dyadicNormVel_dotProduct_mulVec]
  exact mul_nonneg (inv_nonneg.mpr (norm_nonneg v)) (sq_nonneg _)

section JacobianKuuBlock
variable (β_N γ_N Δt : ℝ) (m_nodal : Fin n_n → ℝ)
  (B : Fin n_n → Fin n_p → Matrix (Fin m) (Fin d) ℝ) (C_mat : Fin n_p → Matrix (Fin m) (Fin m) ℝ)
  (V_k A_tilde B_tilde m_p : Fin n_p → ℝ) (u_dot_k : Fin n_p → EuclideanSpace ℝ (Fin d))
  (S : Fin n_n → Fin n_p → ℝ)

/-- Discrete displacement–displacement Jacobian block $(\boldsymbol{K}^k_{uu})_{IJ} \in
\mathbb{R}^{d \times d}$. -/
def jacobianKuu (I J : Fin n_n) : Matrix (Fin d) (Fin d) ℝ :=
  (if I = J then (m_nodal J / (β_N * Δt ^ 2)) • (1 : Matrix (Fin d) (Fin d) ℝ) else 0) +
    ∑ p : Fin n_p, ((γ_N / (β_N * Δt)) * V_k p) • ((B I p).transpose * C_mat p * B J p) +
    (if I = J then ((γ_N / (β_N * Δt)) *
        ∑ p : Fin n_p, (A_tilde p + B_tilde p * ‖u_dot_k p‖) * S J p * m_p p) •
        (1 : Matrix (Fin d) (Fin d) ℝ) else 0) +
    (γ_N / (β_N * Δt)) •
      ∑ p : Fin n_p, (B_tilde p * S I p * S J p * m_p p) • dyadicNormVel (u_dot_k p)

theorem jacobianKuu_def :
    jacobianKuu β_N γ_N Δt m_nodal B C_mat V_k A_tilde B_tilde m_p u_dot_k S = fun I J ↦
      (if I = J then (m_nodal J / (β_N * Δt ^ 2)) • (1 : Matrix (Fin d) (Fin d) ℝ) else 0) +
        ∑ p : Fin n_p, ((γ_N / (β_N * Δt)) * V_k p) • ((B I p).transpose * C_mat p * B J p) +
        (if I = J then ((γ_N / (β_N * Δt)) *
            ∑ p : Fin n_p, (A_tilde p + B_tilde p * ‖u_dot_k p‖) * S J p * m_p p) •
            (1 : Matrix (Fin d) (Fin d) ℝ) else 0) +
        (γ_N / (β_N * Δt)) •
          ∑ p : Fin n_p, (B_tilde p * S I p * S J p * m_p p) • dyadicNormVel (u_dot_k p) := by rfl

@[grind =]
theorem jacobianKuu_apply (I J : Fin n_n) :
    jacobianKuu β_N γ_N Δt m_nodal B C_mat V_k A_tilde B_tilde m_p u_dot_k S I J =
      (if I = J then (m_nodal J / (β_N * Δt ^ 2)) • (1 : Matrix (Fin d) (Fin d) ℝ) else 0) +
        ∑ p : Fin n_p, ((γ_N / (β_N * Δt)) * V_k p) • ((B I p).transpose * C_mat p * B J p) +
        (if I = J then ((γ_N / (β_N * Δt)) *
            ∑ p : Fin n_p, (A_tilde p + B_tilde p * ‖u_dot_k p‖) * S J p * m_p p) •
            (1 : Matrix (Fin d) (Fin d) ℝ) else 0) +
        (γ_N / (β_N * Δt)) •
          ∑ p : Fin n_p, (B_tilde p * S I p * S J p * m_p p) • dyadicNormVel (u_dot_k p) := by rfl
end JacobianKuuBlock

/-- Block-transpose symmetry
$(\boldsymbol{K}_{uu})_{IJ}^{\mathsf{T}} = (\boldsymbol{K}_{uu})_{JI}$ for symmetric constitutive
matrices $\mathbb{C}_p$. -/
theorem jacobianKuu_transpose {β_N γ_N Δt : ℝ} {m_nodal : Fin n_n → ℝ}
    {B : Fin n_n → Fin n_p → Matrix (Fin m) (Fin d) ℝ}
    {C_mat : Fin n_p → Matrix (Fin m) (Fin m) ℝ} (hC : ∀ p, (C_mat p).IsSymm)
    (V_k A_tilde B_tilde m_p : Fin n_p → ℝ) (u_dot_k : Fin n_p → EuclideanSpace ℝ (Fin d))
    (S : Fin n_n → Fin n_p → ℝ) (I J : Fin n_n) :
    (jacobianKuu β_N γ_N Δt m_nodal B C_mat V_k A_tilde B_tilde m_p u_dot_k S I J).transpose =
      jacobianKuu β_N γ_N Δt m_nodal B C_mat V_k A_tilde B_tilde m_p u_dot_k S J I := by
  rw [jacobianKuu_apply, jacobianKuu_apply]
  have hvisc : (∑ p : Fin n_p, ((γ_N / (β_N * Δt)) * V_k p) •
        ((B I p).transpose * C_mat p * B J p)).transpose =
      ∑ p : Fin n_p, ((γ_N / (β_N * Δt)) * V_k p) • ((B J p).transpose * C_mat p * B I p) := by
    rw [Matrix.transpose_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, (hC p).eq, Matrix.mul_assoc]
  have hdyad : (∑ p : Fin n_p, (B_tilde p * S I p * S J p * m_p p) •
        dyadicNormVel (u_dot_k p)).transpose =
      ∑ p : Fin n_p, (B_tilde p * S J p * S I p * m_p p) • dyadicNormVel (u_dot_k p) := by
    rw [Matrix.transpose_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.transpose_smul, (dyadicNormVel_isSymm (u_dot_k p)).eq,
      show B_tilde p * S I p * S J p * m_p p = B_tilde p * S J p * S I p * m_p p by ring]
  by_cases hIJ : I = J
  · subst hIJ
    simp only [↓reduceIte, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      hvisc, hdyad]
  · have hJI : J ≠ I := Ne.symm hIJ
    simp only [hIJ, hJI, ↓reduceIte, zero_add, add_zero, Matrix.transpose_add,
      Matrix.transpose_smul, hvisc, hdyad]

section CouplingBlocks
variable (γ_N β_N Δt : ℝ) (θ_k : Fin n_p → ℝ) (gradθ_n : Fin n_p → EuclideanSpace ℝ (Fin d))
  (S : Fin n_n → Fin n_p → ℝ) (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d))
  (V_k : Fin n_p → ℝ)

/-- Discrete displacement–pressure coupling block $(\boldsymbol{K}^k_{up})_{IJ}$. -/
def jacobianKup (I J : Fin n_n) : EuclideanSpace ℝ (Fin d) :=
  -∑ p : Fin n_p, V_k p • ((θ_k p * S J p) • gradS I p + (S I p * S J p) • gradθ_n p)

theorem jacobianKup_def : jacobianKup θ_k gradθ_n S gradS V_k = fun I J ↦
    -∑ p : Fin n_p, V_k p • ((θ_k p * S J p) • gradS I p + (S I p * S J p) • gradθ_n p) := by rfl

@[simp, grind =]
theorem jacobianKup_apply (I J : Fin n_n) :
    jacobianKup θ_k gradθ_n S gradS V_k I J =
      -∑ p : Fin n_p, V_k p • ((θ_k p * S J p) • gradS I p + (S I p * S J p) • gradθ_n p) := by
  rfl

/-- Discrete pressure–displacement coupling block $(\boldsymbol{K}^k_{pu})_{IJ}$. -/
def jacobianKpu (I J : Fin n_n) : EuclideanSpace ℝ (Fin d) :=
  ∑ p : Fin n_p, ((γ_N / (β_N * Δt)) * V_k p) •
    ((θ_k p * S I p) • gradS J p + (S I p * S J p) • gradθ_n p)

theorem jacobianKpu_def : jacobianKpu γ_N β_N Δt θ_k gradθ_n S gradS V_k = fun I J ↦
    ∑ p : Fin n_p, ((γ_N / (β_N * Δt)) * V_k p) •
      ((θ_k p * S I p) • gradS J p + (S I p * S J p) • gradθ_n p) := by rfl

@[simp, grind =]
theorem jacobianKpu_apply (I J : Fin n_n) :
    jacobianKpu γ_N β_N Δt θ_k gradθ_n S gradS V_k I J =
      ∑ p : Fin n_p, ((γ_N / (β_N * Δt)) * V_k p) •
        ((θ_k p * S I p) • gradS J p + (S I p * S J p) • gradθ_n p) := by rfl

/-- Exact off-diagonal block-transpose scaling identity
$(\boldsymbol{K}^k_{pu})_{IJ} = -\frac{\gamma_N}{\beta_N \Delta t}
(\boldsymbol{K}^k_{up})_{JI}$. -/
theorem jacobianKpu_eq_neg_smul_jacobianKup_transpose (I J : Fin n_n) :
    jacobianKpu γ_N β_N Δt θ_k gradθ_n S gradS V_k I J =
      -(γ_N / (β_N * Δt)) • jacobianKup θ_k gradθ_n S gradS V_k J I := by
  rw [jacobianKpu_apply, jacobianKup_apply, smul_neg, neg_smul, neg_neg, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_smul, show S J p * S I p = S I p * S J p by ring]
end CouplingBlocks

section UnstabilizedOp
variable (K_uu : Fin n_n → Fin n_n → Matrix (Fin d) (Fin d) ℝ)
  (K_up K_pu : Fin n_n → Fin n_n → EuclideanSpace ℝ (Fin d))

/-- Unstabilized mixed Newton linear operator with zero $(2, 2)$ pressure block. -/
def unstabilizedLinearOp (sol : (Fin n_n → EuclideanSpace ℝ (Fin d)) × (Fin n_n → ℝ)) :
    (Fin n_n → EuclideanSpace ℝ (Fin d)) × (Fin n_n → ℝ) :=
  (fun I ↦ (∑ J : Fin n_n, WithLp.toLp 2 (K_uu I J *ᵥ (sol.1 J).ofLp)) +
      ∑ J : Fin n_n, sol.2 J • K_up I J,
    fun I ↦ ∑ J : Fin n_n, ⟪K_pu I J, sol.1 J⟫_ℝ)

theorem unstabilizedLinearOp_def : unstabilizedLinearOp K_uu K_up K_pu = fun sol ↦
    (fun I ↦ (∑ J : Fin n_n, WithLp.toLp 2 (K_uu I J *ᵥ (sol.1 J).ofLp)) +
        ∑ J : Fin n_n, sol.2 J • K_up I J,
      fun I ↦ ∑ J : Fin n_n, ⟪K_pu I J, sol.1 J⟫_ℝ) := by rfl

@[simp, grind =]
theorem unstabilizedLinearOp_apply
    (sol : (Fin n_n → EuclideanSpace ℝ (Fin d)) × (Fin n_n → ℝ)) :
    unstabilizedLinearOp K_uu K_up K_pu sol =
      (fun I ↦ (∑ J : Fin n_n, WithLp.toLp 2 (K_uu I J *ᵥ (sol.1 J).ofLp)) +
          ∑ J : Fin n_n, sol.2 J • K_up I J,
        fun I ↦ ∑ J : Fin n_n, ⟪K_pu I J, sol.1 J⟫_ℝ) := by rfl

/-- Singularity of `unstabilizedLinearOp` whenever $\boldsymbol{K}_{up}$ has a nontrivial pressure
nullmode $q \neq 0$. -/
theorem unstabilizedLinearOp_not_injective_of_kup_kernel
    (hker : ∃ q : Fin n_n → ℝ, q ≠ 0 ∧ ∀ I : Fin n_n, ∑ J : Fin n_n, q J • K_up I J = 0) :
    ¬Function.Injective (unstabilizedLinearOp K_uu K_up K_pu) := by
  obtain ⟨q, hq_ne, hq_ker⟩ := hker
  intro hinj
  have hzero : unstabilizedLinearOp K_uu K_up K_pu (0, q) =
      unstabilizedLinearOp K_uu K_up K_pu (0, 0) := by ext I i <;> simp [hq_ker]
  exact hq_ne (congrArg Prod.snd (hinj hzero))
end UnstabilizedOp

/-- Under partition of unity ($\sum_J S_{Jp} = 1$) and $\nabla \theta^n_p = 0$, summing
$(\boldsymbol{K}_{up})_{IJ}$ over $J$ gives $-\sum_p \theta_p^k V_p^k \nabla S_{Ip}$. -/
theorem jacobianKup_sum_const_pressure {θ_k : Fin n_p → ℝ} {S : Fin n_n → Fin n_p → ℝ}
    (hpou : ∀ p : Fin n_p, ∑ J : Fin n_n, S J p = 1)
    (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d)) (V_k : Fin n_p → ℝ) (I : Fin n_n) :
    ∑ J : Fin n_n, jacobianKup θ_k (fun _ ↦ 0) S gradS V_k I J =
      -∑ p : Fin n_p, (θ_k p * V_k p) • gradS I p := by
  simp_rw [jacobianKup_apply, smul_zero, add_zero, Finset.sum_neg_distrib, neg_inj]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp_rw [smul_smul, show ∀ J, V_k p * (θ_k p * S J p) = S J p * (θ_k p * V_k p) from
    fun _ ↦ by ring, ← smul_smul, ← Finset.sum_smul, hpou p, one_smul]

private lemma jacobianKup_mul_eq_zero_of_particle_interp_zero (θ_k : Fin n_p → ℝ)
    (gradθ_n : Fin n_p → EuclideanSpace ℝ (Fin d)) (S : Fin n_n → Fin n_p → ℝ)
    (gradS : Fin n_n → Fin n_p → EuclideanSpace ℝ (Fin d)) (V_k : Fin n_p → ℝ) {q : Fin n_n → ℝ}
    (hq : ∀ p : Fin n_p, ∑ J : Fin n_n, q J * S J p = 0) (I : Fin n_n) :
    ∑ J : Fin n_n, q J • jacobianKup θ_k gradθ_n S gradS V_k I J = 0 := by
  simp_rw [jacobianKup_apply, smul_neg, Finset.sum_neg_distrib, neg_eq_zero, Finset.smul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hterm (J : Fin n_n) :
      q J • (V_k p • ((θ_k p * S J p) • gradS I p + (S I p * S J p) • gradθ_n p)) =
      (q J * S J p) • (V_k p • (θ_k p • gradS I p + S I p • gradθ_n p)) := by
    ext i; simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  simp_rw [hterm, ← Finset.sum_smul, hq p, zero_smul]

/-- Concrete 1D two-node equal-order MPM cell with midpoint particle ($h > 0$): the checkerboard
mode $q = (1, -1)$ annihilates `jacobianKup` (making `unstabilizedLinearOp` singular) while having
nonzero particle pressure gradient $\sum_J q_J \nabla S_{J,0} \neq 0$. -/
theorem unstabilized_checkerboard_nullmode_1d {h : ℝ} (hh : 0 < h)
    (K_uu : Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (γ_N β_N Δt : ℝ) (θ_k : Fin 1 → ℝ)
    (gradθ_n : Fin 1 → EuclideanSpace ℝ (Fin 1)) (V_k : Fin 1 → ℝ) :
    let S : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1 / 2
    let gradS : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1) :=
      fun I _ ↦ if I = 0 then (-1 / h) • EuclideanSpace.single 0 1
                else (1 / h) • EuclideanSpace.single 0 1
    let q : Fin 2 → ℝ := ![1, -1]
    q ≠ 0 ∧ (∀ p : Fin 1, ∑ J : Fin 2, S J p = 1) ∧
      ¬Function.Injective (unstabilizedLinearOp K_uu
        (jacobianKup θ_k gradθ_n S gradS V_k)
        (jacobianKpu γ_N β_N Δt θ_k gradθ_n S gradS V_k)) ∧
      ∑ J : Fin 2, q J • gradS J 0 ≠ 0 := by
  intro S gradS q
  have hq_ne : q ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 0; norm_num [q] at h1
  refine ⟨hq_ne, fun _ ↦ by norm_num [S, Fin.sum_univ_two], ?_, ?_⟩
  · refine unstabilizedLinearOp_not_injective_of_kup_kernel _ _ _ ⟨q, hq_ne, fun I ↦ ?_⟩
    refine jacobianKup_mul_eq_zero_of_particle_interp_zero θ_k gradθ_n S gradS V_k (fun p ↦ ?_) I
    fin_cases p; simp [q, S, Fin.sum_univ_two]
  · intro hgrad
    have hcoord : (∑ J : Fin 2, q J • gradS J 0) 0 = -2 / h := by
      simp [q, gradS, Fin.sum_univ_two]; ring
    rw [hgrad, PiLp.zero_apply] at hcoord
    exact div_ne_zero (by norm_num) hh.ne' hcoord.symm

end NewmarkAndJacobianLinearization

end Papers.arxiv_2402_11719
