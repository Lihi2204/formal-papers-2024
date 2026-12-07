module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Rathore, Weimu Lei, Zachary
   Frangella, Lu Lu, Madeleine Udell, "Challenges in Training PINNs: A Loss Landscape
   Perspective", arXiv:2402.01868 (v2), https://arxiv.org/abs/2402.01868. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.FractionalPower
public import PaperLib.Optimization.FirstOrder.LBFGS
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2402_01868.Defs

/-!
# Analytical PDE Benchmarks, L-BFGS Spectral Unrolling, and NNCG Subroutines

This module formalizes the analytical PDE/ODE benchmarks, L-BFGS preconditioning and spectral
unrolling procedures, and NysNewton-CG subroutines from the appendices of `arXiv:2402.01868v2`:
(1) exact solutions, boundary/initial conditions, and constant-function zero-residual / positive
$\mathrm{L2RE}$ behavior for convection, reaction, and wave benchmarks; (2) symmetric square-root
preconditioning $w = H_k^{1/2} z$, unrolling of $V_{k-m}\cdots V_{k-1}$, dense factorization
$\tilde H_k \tilde H_k^T = H_k$, matrix-free $\tilde H_k^T H \tilde H_k v$, and nonzero-eigenvalue
equivalence with $H_k H$; and (3) symmetry, positive definiteness, and mutual inversion of Nyström
PCG preconditioners $P, P^{-1}$ together with Armijo backtracking descent and termination.

## Main declarations

- `Papers.arxiv_2402_01868.convectionSol`, `Papers.arxiv_2402_01868.reactionSol`,
  `Papers.arxiv_2402_01868.waveSol`, `Papers.arxiv_2402_01868.convectionSol_pde`,
  `Papers.arxiv_2402_01868.reactionSol_ode`, `Papers.arxiv_2402_01868.waveSol_pde`
- `Papers.arxiv_2402_01868.precondLoss`, `Papers.arxiv_2402_01868.gradient_precondLoss`,
  `Papers.arxiv_2402_01868.hessianMatrix_precondLoss`, `Papers.arxiv_2402_01868.lbfgsFactorH`,
  `Papers.arxiv_2402_01868.lbfgsFactorH_mul_transpose_eq_lbfgsInvMatrix`,
  `Papers.arxiv_2402_01868.lbfgsPrecondMVP_eq_mulVec`,
  `Papers.arxiv_2402_01868.hasEigenvalue_lbfgsFactorH_conj_iff`
- `Papers.arxiv_2402_01868.nystromPrecond`, `Papers.arxiv_2402_01868.nystromPrecondInv`,
  `Papers.arxiv_2402_01868.posDef_nystromPrecond`, `Papers.arxiv_2402_01868.armijoCond`,
  `Papers.arxiv_2402_01868.exists_armijoCond_backtracking`

## Source correspondence

- `sections/additional_problem_setup.tex`, `sections/appendix_high_l2re.tex`: `convectionSol*`,
  `convection_const_zero_residual`, `convection_zero_init_error_ne_zero`,
  `convection_zero_l2RelativeError_eq_one`, `reactionInit*`, `reactionSol*`,
  `reaction_zero_zero_residual`, `reaction_one_zero_residual`, `waveSol*`.
- `sections/experiment_sections/appendix_preconditioned_hessian.tex`: `precondLoss*`, `lbfgs*`,
  `isSymm_lbfgsFactorH_conj`, `hasEigenvalue_lbfgsFactorH_conj_iff`.
- `sections/experiment_sections/appendix_under_optimized.tex`: `nystromPrecond*`, `armijoCond*`,
  `exists_armijoCond_backtracking`.
-/

public section
noncomputable section
namespace Papers.arxiv_2402_01868
open Finset Matrix
open scoped Gradient InnerProductSpace MatrixOrder

variable {p m s : ℕ}

/-! ### 1. Analytical PDE/ODE Benchmark Solutions and Trivial-Residual Phenomenon -/

/-- Analytical solution $u(x, t) = \sin(x - \beta t)$ to $\partial_t u + \beta \partial_x u = 0$. -/
def convectionSol (β x t : ℝ) : ℝ := Real.sin (x - β * t)
theorem convectionSol_def (β x t : ℝ) : convectionSol β x t = Real.sin (x - β * t) := by rfl
/-- Time partial derivative of `convectionSol`. -/
theorem hasDerivAt_convectionSol_t (β x t : ℝ) :
    HasDerivAt (fun τ ↦ convectionSol β x τ) (-β * Real.cos (x - β * t)) t := by
  have h : HasDerivAt (fun τ ↦ x - β * τ) (0 - β * 1) t :=
    (hasDerivAt_const t x).sub ((hasDerivAt_id' t).const_mul β)
  exact h.sin.congr_deriv (by ring)
/-- Spatial partial derivative of `convectionSol`. -/
theorem hasDerivAt_convectionSol_x (β x t : ℝ) :
    HasDerivAt (fun ξ ↦ convectionSol β ξ t) (Real.cos (x - β * t)) x := by
  have h : HasDerivAt (fun ξ ↦ ξ - β * t) (1 - 0) x :=
    (hasDerivAt_id' x).sub (hasDerivAt_const x (β * t))
  exact h.sin.congr_deriv (by ring)
/-- `convectionSol β` satisfies $\partial_t u + \beta \partial_x u = 0$ for all $\beta, x, t$. -/
theorem convectionSol_pde (β x t : ℝ) :
    deriv (fun τ ↦ convectionSol β x τ) t + β * deriv (fun ξ ↦ convectionSol β ξ t) x = 0 := by
  rw [(hasDerivAt_convectionSol_t β x t).deriv, (hasDerivAt_convectionSol_x β x t).deriv]; ring
/-- Initial condition $u(x, 0) = \sin x$ for `convectionSol`. -/
@[simp] theorem convectionSol_init (β x : ℝ) : convectionSol β x 0 = Real.sin x := by
  simp [convectionSol_def]
/-- Periodic boundary condition $u(0, t) = u(2\pi, t)$ for `convectionSol`. -/
theorem convectionSol_periodic (β t : ℝ) :
    convectionSol β 0 t = convectionSol β (2 * Real.pi) t := by
  rw [convectionSol_def, convectionSol_def, show 0 - β * t = -(β * t) by ring,
    show 2 * Real.pi - β * t = -(β * t) + 2 * Real.pi by ring, Real.sin_add_two_pi]
/-- Every constant function $u(x, t) \equiv c$ has zero convection PDE residual everywhere. -/
theorem convection_const_zero_residual (β c x t : ℝ) :
    deriv (fun _ : ℝ ↦ c) t + β * deriv (fun _ : ℝ ↦ c) x = 0 := by simp
/-- At $(x, t) = (\pi / 2, 0)$, $u \equiv 0$ has nonzero initial error against $\sin x$. -/
theorem convection_zero_init_error_ne_zero (β : ℝ) :
    (0 : ℝ) - convectionSol β (Real.pi / 2) 0 ≠ 0 := by simp [Real.sin_pi_div_two]
/-- On any grid with $(\pi / 2, 0)$, $u \equiv 0$ has unit `l2RelativeError` vs `convectionSol`. -/
theorem convection_zero_l2RelativeError_eq_one {n : ℕ} (β : ℝ) (pts : Fin n → ℝ × ℝ)
    {i₀ : Fin n} (hi₀ : pts i₀ = (Real.pi / 2, 0)) :
    let uTrue := WithLp.toLp 2 (fun i ↦ convectionSol β (pts i).1 (pts i).2)
    l2RelativeError 0 uTrue = 1 ∧ 0 < l2RelativeError 0 uTrue := by
  intro uTrue
  have hu : uTrue ≠ 0 := fun h0 ↦ by
    simpa [uTrue, hi₀, Real.sin_pi_div_two] using congrArg (fun v ↦ v.ofLp i₀) h0
  have hl2 : l2RelativeError 0 uTrue = 1 := by
    rw [l2RelativeError_def, zero_sub, norm_neg,
      div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)), Real.sqrt_one]
  exact ⟨hl2, hl2 ▸ zero_lt_one⟩

/-- Gaussian initial profile $h(x) = \exp(-(x - \pi)^2 / (2 (\pi / 4)^2))$ for the reaction ODE. -/
def reactionInit (x : ℝ) : ℝ := Real.exp (-(x - Real.pi) ^ 2 / (2 * (Real.pi / 4) ^ 2))
theorem reactionInit_def (x : ℝ) :
    reactionInit x = Real.exp (-(x - Real.pi) ^ 2 / (2 * (Real.pi / 4) ^ 2)) := by rfl
/-- Strict positivity $0 < h(x)$ of `reactionInit`. -/
theorem reactionInit_pos (x : ℝ) : 0 < reactionInit x := Real.exp_pos _
/-- Upper bound $h(x) \le 1$ on `reactionInit`. -/
theorem reactionInit_le_one (x : ℝ) : reactionInit x ≤ 1 := by
  rw [reactionInit_def, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
/-- Analytical solution $u(x, t) = h(x) e^{\rho t} / (h(x) e^{\rho t} + 1 - h(x))$ to reaction. -/
def reactionSol (ρ x t : ℝ) : ℝ :=
  reactionInit x * Real.exp (ρ * t) / (reactionInit x * Real.exp (ρ * t) + 1 - reactionInit x)
theorem reactionSol_def (ρ x t : ℝ) : reactionSol ρ x t =
    reactionInit x * Real.exp (ρ * t) / (reactionInit x * Real.exp (ρ * t) + 1 - reactionInit x) :=
  by rfl
/-- Strict positivity of the denominator in `reactionSol ρ x t` for all $\rho, x, t$. -/
theorem reactionSol_denom_pos (ρ x t : ℝ) :
    0 < reactionInit x * Real.exp (ρ * t) + 1 - reactionInit x := by
  linarith [mul_pos (reactionInit_pos x) (Real.exp_pos (ρ * t)), reactionInit_le_one x]
/-- Time derivative of `reactionSol`, proving $\partial_t u = \rho u(1 - u)$. -/
theorem hasDerivAt_reactionSol_t (ρ x t : ℝ) :
    HasDerivAt (fun τ ↦ reactionSol ρ x τ)
      (ρ * reactionSol ρ x t * (1 - reactionSol ρ x t)) t := by
  have hnum : HasDerivAt (fun τ ↦ reactionInit x * Real.exp (ρ * τ))
      (reactionInit x * (Real.exp (ρ * t) * (ρ * 1))) t :=
    (((hasDerivAt_id' t).const_mul ρ).exp).const_mul (reactionInit x)
  have hden : HasDerivAt (fun τ ↦ reactionInit x * Real.exp (ρ * τ) + 1 - reactionInit x)
      (reactionInit x * (Real.exp (ρ * t) * (ρ * 1)) + 0 - 0) t :=
    ((hnum.add (hasDerivAt_const t (1 : ℝ))).sub
      (hasDerivAt_const t (reactionInit x))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hne := (reactionSol_denom_pos ρ x t).ne'
  refine (hnum.div hden hne).congr_deriv ?_; rw [reactionSol_def]; field_simp [hne]; ring
/-- `reactionSol ρ` satisfies $\partial_t u - \rho u (1 - u) = 0$ for all $\rho, x, t$. -/
theorem reactionSol_ode (ρ x t : ℝ) :
    deriv (fun τ ↦ reactionSol ρ x τ) t - ρ * reactionSol ρ x t * (1 - reactionSol ρ x t) = 0 := by
  rw [(hasDerivAt_reactionSol_t ρ x t).deriv, sub_self]
/-- Initial condition $u(x, 0) = h(x)$ for `reactionSol`. -/
@[simp] theorem reactionSol_init (ρ x : ℝ) : reactionSol ρ x 0 = reactionInit x := by
  simp [reactionSol_def]
/-- Periodic boundary condition $u(0, t) = u(2\pi, t)$ for `reactionSol`. -/
theorem reactionSol_periodic (ρ t : ℝ) : reactionSol ρ 0 t = reactionSol ρ (2 * Real.pi) t := by
  have hinit : reactionInit 0 = reactionInit (2 * Real.pi) := by
    rw [reactionInit_def, reactionInit_def]; congr 1; ring
  simp only [reactionSol_def, hinit]
/-- Constant $u \equiv 0$ has identically zero reaction ODE residual. -/
theorem reaction_zero_zero_residual (ρ t : ℝ) :
    deriv (fun _ : ℝ ↦ (0 : ℝ)) t - ρ * 0 * (1 - 0) = 0 := by simp
/-- Constant $u \equiv 1$ has identically zero reaction ODE residual. -/
theorem reaction_one_zero_residual (ρ t : ℝ) :
    deriv (fun _ : ℝ ↦ (1 : ℝ)) t - ρ * 1 * (1 - 1) = 0 := by simp

/-- Analytical solution $u(x,t) = \sin(\pi x)\cos(2\pi t) + \frac{1}{2}\sin(\beta\pi x)
\cos(2\beta\pi t)$ to $\partial_t^2 u - 4 \partial_x^2 u = 0$. -/
def waveSol (β x t : ℝ) : ℝ :=
  Real.sin (Real.pi * x) * Real.cos (2 * Real.pi * t) +
    (1 / 2 : ℝ) * Real.sin (β * Real.pi * x) * Real.cos (2 * β * Real.pi * t)
theorem waveSol_def (β x t : ℝ) : waveSol β x t =
    Real.sin (Real.pi * x) * Real.cos (2 * Real.pi * t) +
      (1 / 2 : ℝ) * Real.sin (β * Real.pi * x) * Real.cos (2 * β * Real.pi * t) := by rfl
private lemma hasDerivAt_waveMode_t (c ω x t : ℝ) :
    HasDerivAt (fun τ ↦ c * Real.sin (ω * x) * Real.cos (2 * ω * τ))
      (-(2 * c * ω * Real.sin (ω * x)) * Real.sin (2 * ω * t)) t :=
  ((((hasDerivAt_id' t).const_mul (2 * ω)).cos).const_mul (c * Real.sin (ω * x))).congr_deriv
    (by ring)
private lemma hasDerivAt_waveSol_t (β x t : ℝ) :
    HasDerivAt (fun τ ↦ waveSol β x τ)
      (-(2 * 1 * Real.pi * Real.sin (Real.pi * x)) * Real.sin (2 * Real.pi * t) +
        -(2 * (1 / 2 : ℝ) * (β * Real.pi) * Real.sin (β * Real.pi * x)) *
          Real.sin (2 * (β * Real.pi) * t)) t :=
  ((hasDerivAt_waveMode_t 1 Real.pi x t).add
    (hasDerivAt_waveMode_t (1 / 2) (β * Real.pi) x t)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ by simp [waveSol_def, mul_assoc])
/-- `waveSol β` satisfies $\partial_t^2 u - 4 \partial_x^2 u = 0$ for all $\beta, x, t$. -/
theorem waveSol_pde (β x t : ℝ) :
    deriv (deriv (fun τ ↦ waveSol β x τ)) t - 4 * deriv (deriv (fun ξ ↦ waveSol β ξ t)) x = 0 := by
  have hx : ∀ ξ, HasDerivAt (fun u ↦ waveSol β u t)
      (Real.pi * Real.cos (2 * Real.pi * t) * Real.cos (Real.pi * ξ) +
        (1 / 2 : ℝ) * (β * Real.pi) * Real.cos (2 * β * Real.pi * t) *
          Real.cos (β * Real.pi * ξ)) ξ := fun ξ ↦
    ((((hasDerivAt_id' ξ).const_mul Real.pi).sin.mul_const (Real.cos (2 * Real.pi * t))).add
      (((((hasDerivAt_id' ξ).const_mul (β * Real.pi)).sin).const_mul (1 / 2 : ℝ)).mul_const
        (Real.cos (2 * β * Real.pi * t))))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by simp [waveSol_def])
      |>.congr_deriv (by ring)
  have hdtt := (((((hasDerivAt_id' t).const_mul (2 * Real.pi)).sin).const_mul
      (-(2 * 1 * Real.pi * Real.sin (Real.pi * x)))).add
    ((((hasDerivAt_id' t).const_mul (2 * (β * Real.pi))).sin).const_mul
      (-(2 * (1 / 2 : ℝ) * (β * Real.pi) * Real.sin (β * Real.pi * x))))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ (hasDerivAt_waveSol_t β x τ).deriv)
  have hdxx := (((((hasDerivAt_id' x).const_mul Real.pi).cos).const_mul
      (Real.pi * Real.cos (2 * Real.pi * t))).add
    ((((hasDerivAt_id' x).const_mul (β * Real.pi)).cos).const_mul
      ((1 / 2 : ℝ) * (β * Real.pi) * Real.cos (2 * β * Real.pi * t)))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ξ ↦ (hx ξ).deriv)
  rw [hdtt.deriv, hdxx.deriv]; ring
/-- Initial displacement $u(x, 0) = \sin(\pi x) + \frac{1}{2}\sin(\beta\pi x)$ for `waveSol`. -/
@[simp] theorem waveSol_init (β x : ℝ) :
    waveSol β x 0 = Real.sin (Real.pi * x) + (1 / 2 : ℝ) * Real.sin (β * Real.pi * x) := by
  simp [waveSol_def]
/-- Homogeneous initial velocity $\partial_t u(x, 0) = 0$ for `waveSol`. -/
theorem waveSol_init_vel (β x : ℝ) : deriv (fun τ ↦ waveSol β x τ) 0 = 0 := by
  rw [(hasDerivAt_waveSol_t β x 0).deriv]; simp
/-- Homogeneous Dirichlet boundary condition $u(0, t) = 0$ at $x = 0$ for `waveSol`. -/
@[simp] theorem waveSol_bc_zero (β t : ℝ) : waveSol β 0 t = 0 := by simp [waveSol_def]
/-- Homogeneous Dirichlet boundary condition $u(1, t) = 0$ at $x = 1$ for integer $\beta = m$. -/
theorem waveSol_bc_one (m : ℤ) (t : ℝ) : waveSol (m : ℝ) 1 t = 0 := by
  simp [waveSol_def, Real.sin_int_mul_pi]

/-! ### 2. L-BFGS Coordinate Preconditioning, Unrolling, and Spectral MVP -/

private lemma inner_toLp_mulVec_symm {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.IsSymm)
    (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, WithLp.toLp 2 (S *ᵥ v.ofLp)⟫_ℝ = ⟪WithLp.toLp 2 (S *ᵥ u.ofLp), v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hS.eq,
    dotProduct_comm]

/-- Preconditioned objective $\tilde L(z) = L(H_k^{1/2} z)$ via `Matrix.posSemidefRpow (1/2) Hk`. -/
def precondLoss (L : EuclideanSpace ℝ (Fin p) → ℝ) (Hk : Matrix (Fin p) (Fin p) ℝ)
    (z : EuclideanSpace ℝ (Fin p)) : ℝ :=
  L (WithLp.toLp 2 (Matrix.posSemidefRpow (1 / 2 : ℝ) Hk *ᵥ z.ofLp))
theorem precondLoss_def (L : EuclideanSpace ℝ (Fin p) → ℝ) (Hk : Matrix (Fin p) (Fin p) ℝ)
    (z : EuclideanSpace ℝ (Fin p)) :
    precondLoss L Hk z = L (WithLp.toLp 2 (Matrix.posSemidefRpow (1 / 2 : ℝ) Hk *ᵥ z.ofLp)) := by
  rfl
/-- Symmetry and square-root identity $S^T = S$ and $S^2 = H_k$ for positive-definite $H_k$. -/
theorem posSemidefRpow_half_sq {Hk : Matrix (Fin p) (Fin p) ℝ} (hHk : Hk.PosDef) :
    (Matrix.posSemidefRpow (1 / 2 : ℝ) Hk).IsSymm ∧
      Matrix.posSemidefRpow (1 / 2 : ℝ) Hk * Matrix.posSemidefRpow (1 / 2 : ℝ) Hk = Hk :=
  ⟨Matrix.isSymm_posSemidefRpow (1 / 2 : ℝ) Hk, by
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hHk.posSemidef,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Matrix.posSemidefRpow_one hHk.isHermitian]⟩
/-- Chain-rule gradient identity $\nabla \tilde L(z) = H_k^{1/2} \nabla L(H_k^{1/2} z)$. -/
theorem gradient_precondLoss {L : EuclideanSpace ℝ (Fin p) → ℝ} (Hk : Matrix (Fin p) (Fin p) ℝ)
    (z : EuclideanSpace ℝ (Fin p))
    (hL : DifferentiableAt ℝ L (WithLp.toLp 2 (Matrix.posSemidefRpow (1 / 2 : ℝ) Hk *ᵥ z.ofLp))) :
    ∇ (precondLoss L Hk) z = WithLp.toLp 2 (Matrix.posSemidefRpow (1 / 2 : ℝ) Hk *ᵥ
      (∇ L (WithLp.toLp 2 (Matrix.posSemidefRpow (1 / 2 : ℝ) Hk *ᵥ z.ofLp))).ofLp) := by
  let T := (Matrix.posSemidefRpow (1 / 2 : ℝ) Hk).toEuclideanLin.toContinuousLinearMap
  have hT : ∀ v, T v = WithLp.toLp 2 (Matrix.posSemidefRpow (1 / 2 : ℝ) Hk *ᵥ v.ofLp) :=
    fun v ↦ Matrix.toLpLin_apply 2 2 _ v
  have hgradL : HasFDerivAt L (InnerProductSpace.toDual ℝ _ (∇ L (T z))) (T z) := by
    rw [hT]; exact hasGradientAt_iff_hasFDerivAt.mp hL.hasGradientAt
  have hcomp : HasFDerivAt (precondLoss L Hk) (InnerProductSpace.toDual ℝ _ (T (∇ L (T z)))) z := by
    refine ((hgradL.comp z T.hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ by rw [precondLoss_def, Function.comp_apply, hT]))
      |>.congr_fderiv ?_; ext v
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, hT]
    exact inner_toLp_mulVec_symm (Matrix.isSymm_posSemidefRpow (1 / 2) Hk) _ v
  have hres := (hasGradientAt_iff_hasFDerivAt.mpr hcomp).gradient; rwa [hT, hT] at hres
/-- Equivalence between preconditioned GD $z_1 = z_0 - \eta \nabla \tilde L(z_0)$ under
$w = H_k^{1/2} z$ and the L-BFGS update $w_1 = w_0 - \eta H_k \nabla L(w_0)$. -/
theorem precondLoss_gdStep_eq {L : EuclideanSpace ℝ (Fin p) → ℝ} {Hk : Matrix (Fin p) (Fin p) ℝ}
    (hHk : Hk.PosDef) (η : ℝ) (z₀ : EuclideanSpace ℝ (Fin p))
    (hL : DifferentiableAt ℝ L
      (WithLp.toLp 2 (Matrix.posSemidefRpow (1 / 2 : ℝ) Hk *ᵥ z₀.ofLp))) :
    let S := Matrix.posSemidefRpow (1 / 2 : ℝ) Hk
    let w₀ := WithLp.toLp 2 (S *ᵥ z₀.ofLp)
    WithLp.toLp 2 (S *ᵥ (gdStep (precondLoss L Hk) η z₀).ofLp) =
      w₀ - η • WithLp.toLp 2 (Hk *ᵥ (∇ L w₀).ofLp) := by
  intro S w₀; dsimp only [S, w₀]; ext i
  simp only [gdStep_def, gradient_precondLoss Hk z₀ hL, WithLp.ofLp_sub, WithLp.ofLp_smul,
    mulVec_sub, mulVec_smul, mulVec_mulVec, (posSemidefRpow_half_sq hHk).2, Pi.sub_apply,
    Pi.smul_apply]
/-- Preconditioned Hessian identity $H_{\tilde L}(z) = H_k^{1/2} H_L(H_k^{1/2} z) H_k^{1/2}$. -/
theorem hessianMatrix_precondLoss {L : EuclideanSpace ℝ (Fin p) → ℝ} (Hk : Matrix (Fin p) (Fin p) ℝ)
    (z : EuclideanSpace ℝ (Fin p))
    (hL : ContDiffAt ℝ 2 L (WithLp.toLp 2 (Matrix.posSemidefRpow (1 / 2 : ℝ) Hk *ᵥ z.ofLp))) :
    hessianMatrix (precondLoss L Hk) z = Matrix.posSemidefRpow (1 / 2 : ℝ) Hk *
      hessianMatrix L (WithLp.toLp 2 (Matrix.posSemidefRpow (1 / 2 : ℝ) Hk *ᵥ z.ofLp)) *
      Matrix.posSemidefRpow (1 / 2 : ℝ) Hk := by
  set S : Matrix (Fin p) (Fin p) ℝ := Matrix.posSemidefRpow (1 / 2 : ℝ) Hk
  let T := S.toEuclideanLin.toContinuousLinearMap
  have hT : ∀ v, T v = WithLp.toLp 2 (S *ᵥ v.ofLp) := fun v ↦ Matrix.toLpLin_apply 2 2 S v
  have hL' : ContDiffAt ℝ 2 L (T z) := by rwa [hT]
  have hev : ∇ (precondLoss L Hk) =ᶠ[nhds z] fun z' ↦ T (∇ L (T z')) :=
    (T.continuous.continuousAt.eventually ((hL'.eventually (by simp)).mono
      fun w hw ↦ hw.differentiableAt (by norm_num))).mono fun z' hz' ↦ by
      rw [hT z'] at hz'; rw [gradient_precondLoss Hk z' hz', ← hT (∇ L _), ← hT z']
  have hop : TauCeti.hessianOperator (precondLoss L Hk) z =
      T.comp ((TauCeti.hessianOperator L (T z)).comp T) := by
    rw [← TauCeti.fderiv_gradient]
    exact ((T.hasFDerivAt.comp z (hL'.hasFDerivAt_gradient.comp z
      T.hasFDerivAt)).congr_of_eventuallyEq hev).fderiv
  have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin p) ℝ).toBasis S.toEuclideanLin = S := by
    ext i j; rw [LinearMap.toMatrix_apply]
    simp [Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]
  rw [hessianMatrix_def, hop]
  change LinearMap.toMatrix _ _
      (S.toEuclideanLin ∘ₗ ((TauCeti.hessianOperator L (T z)).toLinearMap ∘ₗ S.toEuclideanLin)) = _
  rw [LinearMap.toMatrix_comp _ (EuclideanSpace.basisFun (Fin p) ℝ).toBasis _,
    LinearMap.toMatrix_comp _ (EuclideanSpace.basisFun (Fin p) ℝ).toBasis _, hmat, hT,
    ← hessianMatrix_def, Matrix.mul_assoc]

/-- Rank-one BFGS projection factor $V = I - \frac{1}{y^T s} y s^T$. -/
def lbfgsV (y s : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ := 1 - (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec y s
theorem lbfgsV_def (y s : Fin p → ℝ) : lbfgsV y s = 1 - (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec y s := by
  rfl
/-- Scaled gradient differences $\tilde y_j = \rho_j y_j$ ($\rho_j = 1 / (y_j^T s_j)$). -/
def lbfgsYTilde (s y : Fin m → Fin p → ℝ) (j : Fin m) : Fin p → ℝ := (1 / (y j ⬝ᵥ s j)) • y j
theorem lbfgsYTilde_def (s y : Fin m → Fin p → ℝ) (j : Fin m) :
    lbfgsYTilde s y j = (1 / (y j ⬝ᵥ s j)) • y j := by rfl
/-- Unrolled L-BFGS step vectors $\tilde v_j = s_j - \sum_{l < j} (\tilde y_l^T s_j) \tilde v_l$. -/
def lbfgsVTilde (s y : Fin m → Fin p → ℝ) (j : Fin m) : Fin p → ℝ :=
  s j - ∑ l ∈ (Finset.Iio j).attach, (lbfgsYTilde s y l.1 ⬝ᵥ s j) • lbfgsVTilde s y l.1
termination_by j.val
decreasing_by exact Fin.lt_def.mp (Finset.mem_Iio.mp l.2)
/-- Explicit recurrence formula for `lbfgsVTilde`. -/
theorem lbfgsVTilde_eq (s y : Fin m → Fin p → ℝ) (j : Fin m) : lbfgsVTilde s y j =
    s j - ∑ l ∈ Finset.Iio j, (lbfgsYTilde s y l ⬝ᵥ s j) • lbfgsVTilde s y l := by
  conv_lhs => rw [lbfgsVTilde]
  rw [Finset.sum_attach (Finset.Iio j) (fun l ↦ (lbfgsYTilde s y l ⬝ᵥ s j) • lbfgsVTilde s y l)]
/-- Base case $\tilde v_0 = s_0$ for `lbfgsVTilde`. -/
@[simp] theorem lbfgsVTilde_zero (s y : Fin (m + 1) → Fin p → ℝ) : lbfgsVTilde s y 0 = s 0 := by
  rw [lbfgsVTilde_eq, show Finset.Iio (0 : Fin (m + 1)) = ∅ by ext; simp, Finset.sum_empty,
    sub_zero]
/-- Unrolled scaled step vectors $\tilde s_j = \sqrt{\rho_j}\,\tilde v_j$. -/
def lbfgsSTilde (s y : Fin m → Fin p → ℝ) (j : Fin m) : Fin p → ℝ :=
  Real.sqrt (1 / (y j ⬝ᵥ s j)) • lbfgsVTilde s y j
theorem lbfgsSTilde_def (s y : Fin m → Fin p → ℝ) (j : Fin m) :
    lbfgsSTilde s y j = Real.sqrt (1 / (y j ⬝ᵥ s j)) • lbfgsVTilde s y j := by rfl
/-- The `Fin p × Fin m` matrix $\tilde Y$ with columns `lbfgsYTilde s y j`. -/
def lbfgsMatY (s y : Fin m → Fin p → ℝ) : Matrix (Fin p) (Fin m) ℝ :=
  Matrix.of fun i j ↦ lbfgsYTilde s y j i
theorem lbfgsMatY_def (s y : Fin m → Fin p → ℝ) :
    lbfgsMatY s y = Matrix.of fun i j ↦ lbfgsYTilde s y j i := by rfl
/-- The `Fin p × Fin m` matrix $\tilde V$ with columns `lbfgsVTilde s y j`. -/
def lbfgsMatV (s y : Fin m → Fin p → ℝ) : Matrix (Fin p) (Fin m) ℝ :=
  Matrix.of fun i j ↦ lbfgsVTilde s y j i
theorem lbfgsMatV_def (s y : Fin m → Fin p → ℝ) :
    lbfgsMatV s y = Matrix.of fun i j ↦ lbfgsVTilde s y j i := by rfl
/-- The `Fin p × Fin m` matrix $\tilde S$ with columns `lbfgsSTilde s y j`. -/
def lbfgsMatS (s y : Fin m → Fin p → ℝ) : Matrix (Fin p) (Fin m) ℝ :=
  Matrix.of fun i j ↦ lbfgsSTilde s y j i
theorem lbfgsMatS_def (s y : Fin m → Fin p → ℝ) :
    lbfgsMatS s y = Matrix.of fun i j ↦ lbfgsSTilde s y j i := by rfl

private lemma finset_Iio_eq_map_castLE (j : Fin m) :
    Finset.Iio j = Finset.univ.map ⟨Fin.castLE j.isLt.le, Fin.castLE_injective j.isLt.le⟩ := by
  ext k; simp only [Finset.mem_Iio, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]; exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, rfl⟩, fun ⟨l, hl⟩ ↦ hl ▸ l.2⟩
private lemma lbfgsVTilde_castLE {n : ℕ} (hmn : m ≤ n) (s y : Fin n → Fin p → ℝ) (j : Fin m) :
    lbfgsVTilde (fun l ↦ s (Fin.castLE hmn l)) (fun l ↦ y (Fin.castLE hmn l)) j =
      lbfgsVTilde s y (Fin.castLE hmn j) := by
  rw [lbfgsVTilde_eq, lbfgsVTilde_eq]
  have hbij : Finset.Iio (Fin.castLE hmn j) =
      (Finset.Iio j).map ⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩ := by
    ext k; simp only [Finset.mem_Iio, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun hk ↦ ⟨⟨k.1, lt_trans (Fin.lt_def.mp hk) j.2⟩, hk, rfl⟩, fun ⟨l, hl, hlk⟩ ↦ hlk ▸ hl⟩
  rw [hbij, Finset.sum_map]; simp only [Function.Embedding.coeFn_mk]
  rw [← Finset.sum_attach (Finset.Iio j), ← Finset.sum_attach (Finset.Iio j)
    (fun l ↦ (lbfgsYTilde s y (Fin.castLE hmn l) ⬝ᵥ s (Fin.castLE hmn j)) •
      lbfgsVTilde s y (Fin.castLE hmn l))]
  refine congrArg (s (Fin.castLE hmn j) - ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
  have ih := lbfgsVTilde_castLE hmn s y l.1; simp only [lbfgsYTilde_def, ih]
termination_by j.val
decreasing_by exact Fin.lt_def.mp (Finset.mem_Iio.mp l.2)
private lemma lbfgsMatY_mul_transpose_lbfgsMatV (s y : Fin m → Fin p → ℝ) :
    lbfgsMatY s y * (lbfgsMatV s y)ᵀ =
      ∑ j : Fin m, Matrix.vecMulVec (lbfgsYTilde s y j) (lbfgsVTilde s y j) := by
  ext i i'; simp [lbfgsMatY_def, lbfgsMatV_def, Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]
private lemma lbfgsMatS_mul_transpose_self (s y : Fin m → Fin p → ℝ) :
    lbfgsMatS s y * (lbfgsMatS s y)ᵀ =
      ∑ j : Fin m, Matrix.vecMulVec (lbfgsSTilde s y j) (lbfgsSTilde s y j) := by
  ext i i'; simp [lbfgsMatS_def, Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]

/-- Unrolled product identity $V_{k-m} \cdots V_{k-1} = I - \sum_j \tilde y_j \tilde v_j^T$. -/
theorem lbfgsV_reverse_prod_eq (s y : Fin m → Fin p → ℝ) :
    (List.ofFn fun j : Fin m ↦ lbfgsV (y j) (s j)).reverse.prod =
      1 - ∑ j : Fin m, Matrix.vecMulVec (lbfgsYTilde s y j) (lbfgsVTilde s y j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.prod_cons, ih (fun j ↦ s j.castSucc) (fun j ↦ y j.castSucc)]
    have hcast : ∀ j : Fin m,
        lbfgsVTilde (fun l ↦ s l.castSucc) (fun l ↦ y l.castSucc) j = lbfgsVTilde s y j.castSucc :=
      lbfgsVTilde_castLE (Nat.le_succ m) s y
    have hycast : ∀ j : Fin m,
        lbfgsYTilde (fun l ↦ s l.castSucc) (fun l ↦ y l.castSucc) j = lbfgsYTilde s y j.castSucc :=
      fun _ ↦ rfl
    simp_rw [hcast, hycast]
    have hvlast : lbfgsVTilde s y (Fin.last m) = s (Fin.last m) - ∑ j : Fin m,
        (lbfgsYTilde s y j.castSucc ⬝ᵥ s (Fin.last m)) • lbfgsVTilde s y j.castSucc := by
      rw [lbfgsVTilde_eq, finset_Iio_eq_map_castLE (Fin.last m), Finset.sum_map]; rfl
    have hVlast : lbfgsV (y (Fin.last m)) (s (Fin.last m)) =
        1 - Matrix.vecMulVec (lbfgsYTilde s y (Fin.last m)) (s (Fin.last m)) := by
      rw [lbfgsV_def, lbfgsYTilde_def, smul_vecMulVec]
    rw [Fin.sum_univ_castSucc, hvlast, hVlast, sub_mul, one_mul, mul_sub, mul_one, mul_sum]
    simp_rw [Matrix.vecMulVec_mul_vecMulVec, dotProduct_comm (s (Fin.last m))]
    ext a b; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.mul_sum]; abel

private lemma transpose_reverse_prod (L : List (Matrix (Fin p) (Fin p) ℝ)) :
    (L.reverse.prod)ᵀ = (L.map Matrix.transpose).prod := by
  induction L with | nil => simp | cons _ _ ih => simp [List.prod_append, transpose_mul, ih]
/-- Applying $V_{k-1}^T \cdots V_{k-j}^T$ to $s_{k-j-1}$ yields $\tilde v_j$, justifying
$\tilde s_j = \sqrt{\rho_j}\,\tilde v_j$. -/
theorem lbfgsV_transpose_prod_mulVec_eq_vTilde (s y : Fin m → Fin p → ℝ) (j : Fin m) :
    ((List.ofFn fun l : Fin j.val ↦
        (lbfgsV (y (Fin.castLE j.isLt.le l)) (s (Fin.castLE j.isLt.le l)))ᵀ).prod) *ᵥ s j =
      lbfgsVTilde s y j := by
  have hmap : (List.ofFn fun l : Fin j.val ↦
        (lbfgsV (y (Fin.castLE j.isLt.le l)) (s (Fin.castLE j.isLt.le l)))ᵀ) =
      (List.ofFn fun l : Fin j.val ↦
        lbfgsV (y (Fin.castLE j.isLt.le l)) (s (Fin.castLE j.isLt.le l))).map Matrix.transpose := by
    rw [List.map_ofFn]; rfl
  rw [hmap, ← transpose_reverse_prod, lbfgsV_reverse_prod_eq (fun l ↦ s (Fin.castLE j.isLt.le l))
    (fun l ↦ y (Fin.castLE j.isLt.le l)), transpose_sub, transpose_one, transpose_sum]
  simp_rw [transpose_vecMulVec, lbfgsVTilde_castLE j.isLt.le s y]
  rw [sub_mulVec, one_mulVec, sum_mulVec]; simp_rw [vecMulVec_mulVec, op_smul_eq_smul]
  rw [lbfgsVTilde_eq, finset_Iio_eq_map_castLE j, Finset.sum_map]; rfl

/-- Dense L-BFGS factor $\tilde H_k = [\sqrt{\gamma_k}(I - \tilde Y \tilde V^T)^T \;\; \tilde S]$.
-/
def lbfgsFactorH (s y : Fin m → Fin p → ℝ) (γ : ℝ) : Matrix (Fin p) (Fin p ⊕ Fin m) ℝ :=
  Matrix.of fun i col ↦
    Sum.elim (fun a ↦ (Real.sqrt γ • (1 - lbfgsMatY s y * (lbfgsMatV s y)ᵀ)ᵀ) i a)
      (fun j ↦ lbfgsMatS s y i j) col
theorem lbfgsFactorH_def (s y : Fin m → Fin p → ℝ) (γ : ℝ) : lbfgsFactorH s y γ =
    Matrix.of fun i col ↦
      Sum.elim (fun a ↦ (Real.sqrt γ • (1 - lbfgsMatY s y * (lbfgsMatV s y)ᵀ)ᵀ) i a)
        (fun j ↦ lbfgsMatS s y i j) col := by rfl

private lemma lbfgs_unrolled_eq_lbfgsInvMatrix_aux (H₀ : Matrix (Fin p) (Fin p) ℝ)
    (s y : Fin m → Fin p → ℝ) (hcurv : ∀ j : Fin m, 0 < y j ⬝ᵥ s j) :
    (1 - lbfgsMatY s y * (lbfgsMatV s y)ᵀ)ᵀ * H₀ * (1 - lbfgsMatY s y * (lbfgsMatV s y)ᵀ) +
        lbfgsMatS s y * (lbfgsMatS s y)ᵀ =
      Optimization.lbfgsInvMatrix H₀ (List.ofFn fun j : Fin m ↦ (s j, y j)) := by
  induction m generalizing H₀ with
  | zero => rw [lbfgsMatY_mul_transpose_lbfgsMatV, lbfgsMatS_mul_transpose_self]; simp
  | succ m ih =>
    let s₀ : Fin m → Fin p → ℝ := fun j ↦ s j.castSucc
    let y₀ : Fin m → Fin p → ℝ := fun j ↦ y j.castSucc
    let M₀ : Matrix (Fin p) (Fin p) ℝ := 1 - lbfgsMatY s₀ y₀ * (lbfgsMatV s₀ y₀)ᵀ
    let V_last : Matrix (Fin p) (Fin p) ℝ := lbfgsV (y (Fin.last m)) (s (Fin.last m))
    have hM_prod : 1 - lbfgsMatY s y * (lbfgsMatV s y)ᵀ = V_last * M₀ := by
      rw [lbfgsMatY_mul_transpose_lbfgsMatV, ← lbfgsV_reverse_prod_eq, List.ofFn_succ',
        List.concat_eq_append, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.prod_cons, show (List.ofFn fun i : Fin m ↦ lbfgsV (y i.castSucc) (s i.castSucc)) =
          List.ofFn fun i : Fin m ↦ lbfgsV (y₀ i) (s₀ i) from rfl,
        lbfgsV_reverse_prod_eq s₀ y₀, ← lbfgsMatY_mul_transpose_lbfgsMatV]
    have hv_last : lbfgsVTilde s y (Fin.last m) = M₀ᵀ *ᵥ s (Fin.last m) := by
      have hcast : ∀ j : Fin m, lbfgsVTilde s₀ y₀ j = lbfgsVTilde s y j.castSucc :=
        lbfgsVTilde_castLE (Nat.le_succ m) s y
      rw [show M₀ = 1 - ∑ j : Fin m, Matrix.vecMulVec (lbfgsYTilde s₀ y₀ j) (lbfgsVTilde s₀ y₀ j)
        from congrArg (1 - ·) (lbfgsMatY_mul_transpose_lbfgsMatV s₀ y₀),
        transpose_sub, transpose_one, transpose_sum, sub_mulVec, one_mulVec, sum_mulVec]
      simp_rw [transpose_vecMulVec, vecMulVec_mulVec, op_smul_eq_smul, hcast]
      rw [lbfgsVTilde_eq, finset_Iio_eq_map_castLE (Fin.last m), Finset.sum_map]; rfl
    have hS_split : lbfgsMatS s y * (lbfgsMatS s y)ᵀ = lbfgsMatS s₀ y₀ * (lbfgsMatS s₀ y₀)ᵀ +
        (1 / (y (Fin.last m) ⬝ᵥ s (Fin.last m))) •
          (M₀ᵀ * Matrix.vecMulVec (s (Fin.last m)) (s (Fin.last m)) * M₀) := by
      rw [lbfgsMatS_mul_transpose_self, lbfgsMatS_mul_transpose_self, Fin.sum_univ_castSucc]
      have hinit : ∀ j : Fin m, lbfgsSTilde s y j.castSucc = lbfgsSTilde s₀ y₀ j := fun j ↦
        congrArg (Real.sqrt _ • ·) (lbfgsVTilde_castLE (Nat.le_succ m) s y j).symm
      simp_rw [hinit]; congr 1
      rw [lbfgsSTilde_def, hv_last, vecMulVec_smul, smul_vecMulVec, smul_smul,
        Real.mul_self_sqrt (one_div_nonneg.mpr (hcurv (Fin.last m)).le), ← mul_vecMulVec,
        Matrix.mul_assoc, vecMulVec_mul, mulVec_transpose]
    have hbfgs : V_lastᵀ * H₀ * V_last + (1 / (y (Fin.last m) ⬝ᵥ s (Fin.last m))) •
          Matrix.vecMulVec (s (Fin.last m)) (s (Fin.last m)) =
        Optimization.bfgsInvUpdate H₀ (s (Fin.last m)) (y (Fin.last m)) := by
      have hVt : V_lastᵀ = 1 - (1 / (y (Fin.last m) ⬝ᵥ s (Fin.last m))) •
          Matrix.vecMulVec (s (Fin.last m)) (y (Fin.last m)) := by
        simp [V_last, lbfgsV_def, transpose_sub, transpose_smul, transpose_vecMulVec]
      rw [Optimization.bfgsInvUpdate_def, hVt]; rfl
    rw [hM_prod, transpose_mul, hS_split, List.ofFn_succ', List.concat_eq_append,
      Optimization.lbfgsInvMatrix_append_singleton]; dsimp only
    rw [show (List.ofFn fun i : Fin m ↦ (s i.castSucc, y i.castSucc)) =
        List.ofFn fun j : Fin m ↦ (s₀ j, y₀ j) from rfl,
      ← ih (Optimization.bfgsInvUpdate H₀ (s (Fin.last m)) (y (Fin.last m))) s₀ y₀
        (fun j ↦ hcurv j.castSucc), ← hbfgs]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    abel

/-- Exact L-BFGS inverse-Hessian factorization $\tilde H_k \tilde H_k^T = H_k$ (`lbfgsInvMatrix`).
-/
theorem lbfgsFactorH_mul_transpose_eq_lbfgsInvMatrix (s y : Fin m → Fin p → ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (hcurv : ∀ j : Fin m, 0 < y j ⬝ᵥ s j) :
    lbfgsFactorH s y γ * (lbfgsFactorH s y γ)ᵀ =
        (1 - lbfgsMatY s y * (lbfgsMatV s y)ᵀ)ᵀ * (γ • (1 : Matrix (Fin p) (Fin p) ℝ)) *
          (1 - lbfgsMatY s y * (lbfgsMatV s y)ᵀ) + lbfgsMatS s y * (lbfgsMatS s y)ᵀ ∧
      lbfgsFactorH s y γ * (lbfgsFactorH s y γ)ᵀ =
        Optimization.lbfgsInvMatrix (γ • (1 : Matrix (Fin p) (Fin p) ℝ))
          (List.ofFn fun j : Fin m ↦ (s j, y j)) := by
  set M : Matrix (Fin p) (Fin p) ℝ := 1 - lbfgsMatY s y * (lbfgsMatV s y)ᵀ
  have hfac : lbfgsFactorH s y γ * (lbfgsFactorH s y γ)ᵀ =
      Mᵀ * (γ • (1 : Matrix (Fin p) (Fin p) ℝ)) * M + lbfgsMatS s y * (lbfgsMatS s y)ᵀ := by
    have hf : lbfgsFactorH s y γ = Matrix.of fun i col ↦
        Sum.elim (fun a ↦ (Real.sqrt γ • Mᵀ) i a) (fun j ↦ lbfgsMatS s y i j) col := rfl
    ext i i'; rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [hf, Matrix.of_apply, transpose_apply, Sum.elim_inl, Sum.elim_inr, Matrix.add_apply,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    calc (Real.sqrt γ * Mᵀ i a) * (Real.sqrt γ * M a i')
        = (Real.sqrt γ * Real.sqrt γ) * (Mᵀ i a * M a i') := by ring
      _ = γ * (Mᵀ i a * M a i') := by rw [Real.mul_self_sqrt hγ]
  exact ⟨hfac, hfac.trans (lbfgs_unrolled_eq_lbfgsInvMatrix_aux _ s y hcurv)⟩

/-- Matrix-free evaluation of $\tilde H_k^T H \tilde H_k v$ via $\tilde Y, \tilde V, \tilde S$. -/
def lbfgsPrecondMVP (H : Matrix (Fin p) (Fin p) ℝ) (s y : Fin m → Fin p → ℝ) (γ : ℝ)
    (v : Fin p ⊕ Fin m → ℝ) : Fin p ⊕ Fin m → ℝ :=
  let v₁ : Fin p → ℝ := fun i ↦ v (Sum.inl i)
  let v'' := H *ᵥ (Real.sqrt γ • (v₁ - lbfgsMatV s y *ᵥ ((lbfgsMatY s y)ᵀ *ᵥ v₁)) +
    lbfgsMatS s y *ᵥ fun j ↦ v (Sum.inr j))
  Sum.elim (Real.sqrt γ • (v'' - lbfgsMatY s y *ᵥ ((lbfgsMatV s y)ᵀ *ᵥ v'')))
    ((lbfgsMatS s y)ᵀ *ᵥ v'')
theorem lbfgsPrecondMVP_def (H : Matrix (Fin p) (Fin p) ℝ) (s y : Fin m → Fin p → ℝ) (γ : ℝ)
    (v : Fin p ⊕ Fin m → ℝ) : lbfgsPrecondMVP H s y γ v =
      let v₁ : Fin p → ℝ := fun i ↦ v (Sum.inl i)
      let v'' := H *ᵥ (Real.sqrt γ • (v₁ - lbfgsMatV s y *ᵥ ((lbfgsMatY s y)ᵀ *ᵥ v₁)) +
        lbfgsMatS s y *ᵥ fun j ↦ v (Sum.inr j))
      Sum.elim (Real.sqrt γ • (v'' - lbfgsMatY s y *ᵥ ((lbfgsMatV s y)ᵀ *ᵥ v'')))
        ((lbfgsMatS s y)ᵀ *ᵥ v'') := by rfl
private lemma lbfgsFactorH_mulVec (s y : Fin m → Fin p → ℝ) (γ : ℝ) (v : Fin p ⊕ Fin m → ℝ) :
    lbfgsFactorH s y γ *ᵥ v = Real.sqrt γ • ((fun i ↦ v (Sum.inl i)) -
      lbfgsMatV s y *ᵥ ((lbfgsMatY s y)ᵀ *ᵥ fun i ↦ v (Sum.inl i))) +
      lbfgsMatS s y *ᵥ fun j ↦ v (Sum.inr j) := by
  set M : Matrix (Fin p) (Fin p) ℝ := 1 - lbfgsMatY s y * (lbfgsMatV s y)ᵀ
  have hMt : Mᵀ *ᵥ (fun i ↦ v (Sum.inl i)) =
      (fun i ↦ v (Sum.inl i)) - lbfgsMatV s y *ᵥ ((lbfgsMatY s y)ᵀ *ᵥ fun i ↦ v (Sum.inl i)) := by
    rw [show Mᵀ = 1 - lbfgsMatV s y * (lbfgsMatY s y)ᵀ by simp [M, transpose_sub, transpose_mul],
      sub_mulVec, one_mulVec, mulVec_mulVec]
  rw [← hMt]; ext i; rw [mulVec, dotProduct, Fintype.sum_sum_type]
  simp [lbfgsFactorH_def, M, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
private lemma lbfgsFactorH_transpose_mulVec (s y : Fin m → Fin p → ℝ) (γ : ℝ) (w : Fin p → ℝ) :
    (lbfgsFactorH s y γ)ᵀ *ᵥ w = Sum.elim
      (Real.sqrt γ • (w - lbfgsMatY s y *ᵥ ((lbfgsMatV s y)ᵀ *ᵥ w))) ((lbfgsMatS s y)ᵀ *ᵥ w) := by
  set M : Matrix (Fin p) (Fin p) ℝ := 1 - lbfgsMatY s y * (lbfgsMatV s y)ᵀ
  have hM : M *ᵥ w = w - lbfgsMatY s y *ᵥ ((lbfgsMatV s y)ᵀ *ᵥ w) := by
    rw [show M = 1 - lbfgsMatY s y * (lbfgsMatV s y)ᵀ from rfl, sub_mulVec, one_mulVec,
      mulVec_mulVec]
  rw [← hM]
  have hf : lbfgsFactorH s y γ = Matrix.of fun i col ↦
      Sum.elim (fun a ↦ (Real.sqrt γ • Mᵀ) i a) (fun j ↦ lbfgsMatS s y i j) col := rfl
  ext col; cases col with
  | inl a => simp [hf, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  | inr j => simp [hf, mulVec, dotProduct]
/-- Exactness: `lbfgsPrecondMVP H s y γ v = ((lbfgsFactorH s y γ)ᵀ * H * lbfgsFactorH s y γ) *ᵥ v`.
-/
theorem lbfgsPrecondMVP_eq_mulVec (H : Matrix (Fin p) (Fin p) ℝ) (s y : Fin m → Fin p → ℝ)
    (γ : ℝ) (v : Fin p ⊕ Fin m → ℝ) :
    lbfgsPrecondMVP H s y γ v = ((lbfgsFactorH s y γ)ᵀ * H * lbfgsFactorH s y γ) *ᵥ v := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, lbfgsFactorH_mulVec,
    lbfgsFactorH_transpose_mulVec, lbfgsPrecondMVP_def]
/-- Symmetry preservation: whenever $H$ is symmetric, $\tilde H_k^T H \tilde H_k$ is symmetric. -/
theorem isSymm_lbfgsFactorH_conj {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.IsSymm)
    (s y : Fin m → Fin p → ℝ) (γ : ℝ) :
    ((lbfgsFactorH s y γ)ᵀ * H * lbfgsFactorH s y γ).IsSymm := by
  rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hH.eq, Matrix.mul_assoc]
private lemma hasEigenvalue_toLin'_mul_swap {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α β ℝ) (B : Matrix β α ℝ) {μ : ℝ} (hμ : μ ≠ 0)
    (h : Module.End.HasEigenvalue (Matrix.toLin' (B * A)) μ) :
    Module.End.HasEigenvalue (Matrix.toLin' (A * B)) μ := by
  rw [Module.End.hasEigenvalue_iff] at h ⊢
  obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).mp h
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv_mem
  refine (Submodule.ne_bot_iff _).mpr ⟨A *ᵥ v, ?_, fun hAv ↦ ?_⟩
  · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, ← mulVec_mulVec (A *ᵥ v) A B,
      mulVec_mulVec v B A, hv_mem, mulVec_smul]
  · have h0 : μ • v = 0 := by rw [← hv_mem, ← mulVec_mulVec, hAv, mulVec_zero]
    exact hv_ne ((smul_eq_zero.mp h0).resolve_left hμ)
/-- Nonzero-eigenvalue equivalence between $\tilde H_k^T H \tilde H_k$ and $(\tilde H_k \tilde
H_k^T) H$. -/
theorem hasEigenvalue_lbfgsFactorH_conj_iff (H : Matrix (Fin p) (Fin p) ℝ)
    (s y : Fin m → Fin p → ℝ) (γ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    Module.End.HasEigenvalue (Matrix.toLin' ((lbfgsFactorH s y γ)ᵀ * H * lbfgsFactorH s y γ)) μ ↔
      Module.End.HasEigenvalue
        (Matrix.toLin' ((lbfgsFactorH s y γ * (lbfgsFactorH s y γ)ᵀ) * H)) μ := by
  rw [Matrix.mul_assoc (lbfgsFactorH s y γ)]
  exact ⟨hasEigenvalue_toLin'_mul_swap (lbfgsFactorH s y γ) ((lbfgsFactorH s y γ)ᵀ * H) hμ,
    hasEigenvalue_toLin'_mul_swap ((lbfgsFactorH s y γ)ᵀ * H) (lbfgsFactorH s y γ) hμ⟩

/-! ### 3. Nyström PCG Preconditioner and Armijo Backtracking Line Search -/

/-- Nyström PCG preconditioner $P = \frac{1}{\hat\lambda_s + \mu} U (\hat\Lambda + \mu I) U^T +
(I - U U^T)$. -/
def nystromPrecond (U : Matrix (Fin p) (Fin s) ℝ) (Λ_hat : Fin s → ℝ) (lam_s μ : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (1 / (lam_s + μ)) • (U * Matrix.diagonal (fun j ↦ Λ_hat j + μ) * Uᵀ) + (1 - U * Uᵀ)
theorem nystromPrecond_def (U : Matrix (Fin p) (Fin s) ℝ) (Λ_hat : Fin s → ℝ) (lam_s μ : ℝ) :
    nystromPrecond U Λ_hat lam_s μ =
      (1 / (lam_s + μ)) • (U * Matrix.diagonal (fun j ↦ Λ_hat j + μ) * Uᵀ) + (1 - U * Uᵀ) := by rfl
/-- Inverse Nyström PCG preconditioner $P^{-1} = (\hat\lambda_s + \mu) U (\hat\Lambda + \mu I)^{-1}
U^T + (I - U U^T)$. -/
def nystromPrecondInv (U : Matrix (Fin p) (Fin s) ℝ) (Λ_hat : Fin s → ℝ) (lam_s μ : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (lam_s + μ) • (U * (Matrix.diagonal (fun j ↦ Λ_hat j + μ))⁻¹ * Uᵀ) + (1 - U * Uᵀ)
theorem nystromPrecondInv_def (U : Matrix (Fin p) (Fin s) ℝ) (Λ_hat : Fin s → ℝ) (lam_s μ : ℝ) :
    nystromPrecondInv U Λ_hat lam_s μ =
      (lam_s + μ) • (U * (Matrix.diagonal (fun j ↦ Λ_hat j + μ))⁻¹ * Uᵀ) + (1 - U * Uᵀ) := by rfl
/-- Symmetry of `nystromPrecond`. -/
theorem isSymm_nystromPrecond (U : Matrix (Fin p) (Fin s) ℝ) (Λ_hat : Fin s → ℝ) (lam_s μ : ℝ) :
    (nystromPrecond U Λ_hat lam_s μ).IsSymm := by
  rw [Matrix.IsSymm, nystromPrecond_def]
  simp [transpose_add, transpose_sub, transpose_smul, transpose_mul, diagonal_transpose,
    Matrix.mul_assoc]
/-- Symmetry of `nystromPrecondInv`. -/
theorem isSymm_nystromPrecondInv (U : Matrix (Fin p) (Fin s) ℝ) (Λ_hat : Fin s → ℝ) (lam_s μ : ℝ) :
    (nystromPrecondInv U Λ_hat lam_s μ).IsSymm := by
  rw [Matrix.IsSymm, nystromPrecondInv_def]
  simp [transpose_add, transpose_sub, transpose_smul, transpose_mul, transpose_nonsing_inv,
    diagonal_transpose, Matrix.mul_assoc]

private lemma ortho_compl_relations {U : Matrix (Fin p) (Fin s) ℝ} (hU : Uᵀ * U = 1) :
    Uᵀ * (1 - U * Uᵀ) = 0 ∧ (1 - U * Uᵀ) * U = 0 ∧ (1 - U * Uᵀ) * (1 - U * Uᵀ) = 1 - U * Uᵀ := by
  have hUQ : Uᵀ * (1 - U * Uᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hU, Matrix.one_mul, sub_self]
  have hQU : (1 - U * Uᵀ) * U = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one, sub_self]
  exact ⟨hUQ, hQU, by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hQU,
    Matrix.zero_mul, sub_zero]⟩

/-- Right-inverse identity `nystromPrecond * nystromPrecondInv = 1` under $U^T U = I_s$. -/
theorem nystromPrecond_mul_nystromPrecondInv {U : Matrix (Fin p) (Fin s) ℝ} {Λ_hat : Fin s → ℝ}
    {lam_s μ : ℝ} (hU : Uᵀ * U = 1) (hΛ : ∀ j, 0 ≤ Λ_hat j) (hμ : 0 < μ) (hlam : 0 < lam_s + μ) :
    nystromPrecond U Λ_hat lam_s μ * nystromPrecondInv U Λ_hat lam_s μ = 1 := by
  set D : Matrix (Fin s) (Fin s) ℝ := Matrix.diagonal fun j ↦ Λ_hat j + μ
  have hD_prod : D * Matrix.diagonal (fun j ↦ (Λ_hat j + μ)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one using 2
    ext j; exact mul_inv_cancel₀ (by linarith [hΛ j])
  have hD : D * D⁻¹ = 1 := by rw [Matrix.inv_eq_right_inv hD_prod, hD_prod]
  obtain ⟨hUQ, hQU, hQQ⟩ := ortho_compl_relations hU
  rw [nystromPrecond_def, nystromPrecondInv_def]
  change ((1 / (lam_s + μ)) • (U * D * Uᵀ) + (1 - U * Uᵀ)) *
      ((lam_s + μ) • (U * D⁻¹ * Uᵀ) + (1 - U * Uᵀ)) = 1
  rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    one_div_mul_cancel hlam.ne', one_smul, smul_mul_assoc, mul_smul_comm]
  have h11 : (U * D * Uᵀ) * (U * D⁻¹ * Uᵀ) = U * Uᵀ := by
    calc (U * D * Uᵀ) * (U * D⁻¹ * Uᵀ) = U * D * (Uᵀ * U) * D⁻¹ * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * Uᵀ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U D D⁻¹, hD, Matrix.mul_one]
  rw [h11, show (U * D * Uᵀ) * (1 - U * Uᵀ) = 0 by rw [Matrix.mul_assoc, hUQ, Matrix.mul_zero],
    show (1 - U * Uᵀ) * (U * D⁻¹ * Uᵀ) = 0 by
      rw [Matrix.mul_assoc U D⁻¹ Uᵀ, ← Matrix.mul_assoc (1 - U * Uᵀ) U, hQU, Matrix.zero_mul],
    hQQ, smul_zero, smul_zero, add_zero, zero_add, add_sub_cancel]
/-- Left-inverse identity `nystromPrecondInv * nystromPrecond = 1`. -/
theorem nystromPrecondInv_mul_nystromPrecond {U : Matrix (Fin p) (Fin s) ℝ} {Λ_hat : Fin s → ℝ}
    {lam_s μ : ℝ} (hU : Uᵀ * U = 1) (hΛ : ∀ j, 0 ≤ Λ_hat j) (hμ : 0 < μ) (hlam : 0 < lam_s + μ) :
    nystromPrecondInv U Λ_hat lam_s μ * nystromPrecond U Λ_hat lam_s μ = 1 :=
  mul_eq_one_comm.mp (nystromPrecond_mul_nystromPrecondInv hU hΛ hμ hlam)
/-- Exact matrix inverse formula `(nystromPrecond U Λ_hat lam_s μ)⁻¹ = nystromPrecondInv ...`. -/
theorem inv_nystromPrecond {U : Matrix (Fin p) (Fin s) ℝ} {Λ_hat : Fin s → ℝ} {lam_s μ : ℝ}
    (hU : Uᵀ * U = 1) (hΛ : ∀ j, 0 ≤ Λ_hat j) (hμ : 0 < μ) (hlam : 0 < lam_s + μ) :
    (nystromPrecond U Λ_hat lam_s μ)⁻¹ = nystromPrecondInv U Λ_hat lam_s μ :=
  Matrix.inv_eq_right_inv (nystromPrecond_mul_nystromPrecondInv hU hΛ hμ hlam)
/-- Positive definiteness of the Nyström PCG preconditioner `nystromPrecond`. -/
theorem posDef_nystromPrecond {U : Matrix (Fin p) (Fin s) ℝ} {Λ_hat : Fin s → ℝ} {lam_s μ : ℝ}
    (hU : Uᵀ * U = 1) (hΛ : ∀ j, 0 ≤ Λ_hat j) (hμ : 0 < μ) (hlam : 0 < lam_s + μ) :
    (nystromPrecond U Λ_hat lam_s μ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_nystromPrecond U Λ_hat lam_s μ)) fun x hx ↦ ?_
  rw [star_trivial, nystromPrecond_def, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  set y : Fin s → ℝ := Uᵀ *ᵥ x; set z : Fin p → ℝ := (1 - U * Uᵀ) *ᵥ x
  have hQ_symm : (1 - U * Uᵀ)ᵀ = 1 - U * Uᵀ := by simp [transpose_sub, transpose_mul]
  have hz_quad : x ⬝ᵥ ((1 - U * Uᵀ) *ᵥ x) = z ⬝ᵥ z := by
    calc x ⬝ᵥ ((1 - U * Uᵀ) *ᵥ x) = x ⬝ᵥ (((1 - U * Uᵀ)ᵀ * (1 - U * Uᵀ)) *ᵥ x) := by
          rw [hQ_symm, (ortho_compl_relations hU).2.2]
      _ = z ⬝ᵥ z := by
        rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
  have hy_quad : x ⬝ᵥ ((U * Matrix.diagonal (fun j ↦ Λ_hat j + μ) * Uᵀ) *ᵥ x) =
      ∑ j : Fin s, (Λ_hat j + μ) * (y j) ^ 2 := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simp only [y, dotProduct, mulVec_diagonal, sq]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hy_lb : μ * (y ⬝ᵥ y) ≤ ∑ j : Fin s, (Λ_hat j + μ) * (y j) ^ 2 := by
    rw [dotProduct, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    nlinarith [hΛ j, sq_nonneg (y j)]
  rw [hz_quad, hy_quad]; by_contra! hle
  have hc : 0 < 1 / (lam_s + μ) := one_div_pos.mpr hlam
  have hynn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hznn : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hbd := mul_le_mul_of_nonneg_left hy_lb hc.le
  have hcμ : 0 < 1 / (lam_s + μ) * μ := mul_pos hc hμ
  have hy0 : y = 0 := dotProduct_self_eq_zero.mp (by nlinarith)
  have hz0 : z = 0 := dotProduct_self_eq_zero.mp (by nlinarith)
  exact hx (by have h : x = U *ᵥ y + z := by simp [y, z, sub_mulVec, one_mulVec, mulVec_mulVec]
               simp [h, hy0, hz0])
/-- Positive definiteness of the inverse Nyström PCG preconditioner `nystromPrecondInv`. -/
theorem posDef_nystromPrecondInv {U : Matrix (Fin p) (Fin s) ℝ} {Λ_hat : Fin s → ℝ} {lam_s μ : ℝ}
    (hU : Uᵀ * U = 1) (hΛ : ∀ j, 0 ≤ Λ_hat j) (hμ : 0 < μ) (hlam : 0 < lam_s + μ) :
    (nystromPrecondInv U Λ_hat lam_s μ).PosDef := by
  rw [← inv_nystromPrecond hU hΛ hμ hlam]; exact (posDef_nystromPrecond hU hΛ hμ hlam).inv

/-- Armijo sufficient-decrease condition $f(x + t d) \le f(x) + \alpha t \langle g, d \rangle$. -/
def armijoCond (f : EuclideanSpace ℝ (Fin p) → ℝ) (x g d : EuclideanSpace ℝ (Fin p)) (α t : ℝ) :
    Prop := f (x + t • d) ≤ f x + α * t * ⟪g, d⟫_ℝ
theorem armijoCond_def (f : EuclideanSpace ℝ (Fin p) → ℝ) (x g d : EuclideanSpace ℝ (Fin p))
    (α t : ℝ) : armijoCond f x g d α t = (f (x + t • d) ≤ f x + α * t * ⟪g, d⟫_ℝ) := by rfl
/-- Simp equivalence for `armijoCond`. -/
@[simp] theorem armijoCond_iff {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {x g d : EuclideanSpace ℝ (Fin p)} {α t : ℝ} :
    armijoCond f x g d α t ↔ f (x + t • d) ≤ f x + α * t * ⟪g, d⟫_ℝ := by rfl
/-- Any step $t > 0$ satisfying `armijoCond f x (∇ f x) (-d) α t` with $\alpha > 0$ and
$\langle \nabla f(x), d \rangle_{\mathbb{R}} > 0$ strictly decreases $f$: $f(x - t d) < f(x)$. -/
theorem armijoCond_strict_decrease {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {x d : EuclideanSpace ℝ (Fin p)} {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hgd : 0 < ⟪∇ f x, d⟫_ℝ) (harm : armijoCond f x (∇ f x) (-d) α t) : f (x - t • d) < f x := by
  rw [armijoCond_iff, smul_neg, ← sub_eq_add_neg, inner_neg_right] at harm
  nlinarith [mul_pos hα ht]
/-- Strict decrease along the damped-Newton direction $d = (H_L(w) + \mu I)^{-1} \nabla L(w)$ when
$H_L(w) + \mu I$ is positive definite and $\nabla L(w) \ne 0$. -/
theorem armijoCond_dampedNewton_strict_decrease {L : EuclideanSpace ℝ (Fin p) → ℝ}
    {w : EuclideanSpace ℝ (Fin p)} {μ α t : ℝ} (hH : (dampedHessian L μ w).PosDef)
    (hg : ∇ L w ≠ 0) (hα : 0 < α) (ht : 0 < t)
    (harm : armijoCond L w (∇ L w)
      (-WithLp.toLp 2 ((dampedHessian L μ w)⁻¹ *ᵥ (∇ L w).ofLp)) α t) :
    let d := WithLp.toLp 2 ((dampedHessian L μ w)⁻¹ *ᵥ (∇ L w).ofLp)
    0 < ⟪∇ L w, d⟫_ℝ ∧ L (w - t • d) < L w := by
  intro d
  have hpos : 0 < ⟪∇ L w, d⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    simpa only [star_trivial] using
      hH.inv.dotProduct_mulVec_pos (fun h0 ↦ hg (WithLp.ofLp_injective 2 h0))
  exact ⟨hpos, armijoCond_strict_decrease hα ht hpos harm⟩
/-- Finite-step termination and strict decrease of geometric Armijo backtracking $t_m = \beta^m t_0$
($0 < \beta < 1$, $t_0 > 0$, $0 < \alpha < 1$) along any strict descent direction $\langle g, d
\rangle_{\mathbb{R}} < 0$ when `HasGradientAt f g x` holds. -/
theorem exists_armijoCond_backtracking {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {x g d : EuclideanSpace ℝ (Fin p)} {α β t₀ : ℝ} (hf : HasGradientAt f g x) (hα0 : 0 < α)
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (ht₀ : 0 < t₀) (hdesc : ⟪g, d⟫_ℝ < 0) :
    ∃ k : ℕ, armijoCond f x g d α (β ^ k * t₀) ∧ f (x + (β ^ k * t₀) • d) < f x := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 :=
    (((hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id' (0 : ℝ)).smul_const d))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
  have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ _ g) (x + (0 : ℝ) • d) := by
    simpa using hasGradientAt_iff_hasFDerivAt.mp hf
  have hφ : HasDerivAt (fun t : ℝ ↦ f (x + t • d)) ⟪g, d⟫_ℝ 0 :=
    (hfd.comp_hasDerivAt (0 : ℝ) hline).congr_deriv InnerProductSpace.toDual_apply_apply
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ,
      t⁻¹ * (f (x + t • d) - f (x + (0 : ℝ) • d)) < α * ⟪g, d⟫_ℝ := by
    simpa [smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hφ).eventually (Iio_mem_nhds (by nlinarith))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
  have hgeom : Filter.Tendsto (fun k : ℕ ↦ β ^ k * t₀) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const t₀
  obtain ⟨k, hk⟩ := (hgeom.eventually (Iio_mem_nhds hδ_pos)).exists
  have htk : 0 < β ^ k * t₀ := mul_pos (pow_pos hβ0 k) ht₀
  have hslope := hδ ⟨by rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htk], htk.ne'⟩
  simp only [zero_smul, add_zero] at hslope
  have hmul := mul_lt_mul_of_pos_left hslope htk
  rw [← mul_assoc, mul_inv_cancel₀ htk.ne', one_mul] at hmul
  have harm : armijoCond f x g d α (β ^ k * t₀) := armijoCond_iff.mpr (by linarith)
  exact ⟨k, harm,
    by linarith [armijoCond_iff.mp harm, mul_neg_of_pos_of_neg (mul_pos hα0 htk) hdesc]⟩

end Papers.arxiv_2402_01868
