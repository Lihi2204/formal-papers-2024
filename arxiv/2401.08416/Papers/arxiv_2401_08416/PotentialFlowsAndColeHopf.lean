module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dieter H. Nickeler, Michaela Kraus, "Rings,
   shells, and arc structures around B[e] supergiants: I. Classical tools of non-linear
   hydrodynamics", arXiv:2401.08416 (v1), https://arxiv.org/abs/2401.08416v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleVorticity.Basic
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Three-Dimensional Potential Flows and Generalized Cole–Hopf Transformation

Formalization of Section 3, Section 3.1, and
Section 3.2 of Nickeler & Kraus (`arXiv:2401.08416v1`):

* **Section 3 (eqs. (34)–(41))**: Irrotationality $\nabla \times (\nabla \varphi) = 0$ of 3D
  velocity potentials, the stationary barotropic continuity identity
  $\nabla \varphi \cdot \nabla \rho = -\rho \Delta \varphi$, the unsteady barotropic Bernoulli
  gradient identity, the potential-density affinity continuity PDE, and the nonlinear
  Schrödinger-type diffusion and convection-diffusion reductions.
* **Section 3.1 (eqs. (42)–(52))**: Separable time dependence $\varphi(t, x) = \varphi_0(t)
  \varphi_1(x)$, $p(t, x) = p_0(t) p_1(\varphi_1(x))$ with stationary density $\rho(\varphi_1)$
  and neglected gravity, yielding the finite-time blow-up profile $\varphi_0(t) =
  \varphi_{00} / (t_0 - t)$, the nonlinear elliptic spatial PDE for $\varphi_1$, and the
  stationary subcase $\dot{\varphi}_0 = 0$.
* **Section 3.2 (eqs. (53)–(60))**: Generalized Cole–Hopf transformation $\varphi = F(\Lambda)$
  eliminating quadratic gradient terms when $a F'' + b (F')^2 = 0$, the inverse ODE relation for
  $\Lambda(\varphi)$, the nonlinear diffusion reformulation of continuity, and the quasilinear
  Poisson reformulation of the stationary/unsteady enthalpy balance.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08416

open EuclideanSpace IncompressibleNavierStokes InnerProductSpace PaperLib.PDE TauCeti.PDE
open scoped ContDiff Gradient Laplacian RealInnerProductSpace Topology

/-! ### Private vector-calculus helpers on `Vec3` -/

private lemma grad_apply_eq_fderiv_single (f : Vec3 → ℝ) (x : Vec3) (i : Fin 3) :
    ∇ f x i = fderiv ℝ f x (single i 1) := by
  have h : ∇ f x i = ⟪∇ f x, single i 1⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [h, inner_gradient_left]

private lemma pointwiseDiv_smul_scalar {f : Vec3 → ℝ} {u : Vec3 → Vec3} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) :
    pointwiseDiv (fun y ↦ f y • u y) x = f x * pointwiseDiv u x + ⟪u x, ∇ f x⟫_ℝ := by
  have hfd : fderiv ℝ (fun y ↦ f y • u y) x =
      f x • fderiv ℝ u x + (fderiv ℝ f x).smulRight (u x) :=
    (hf.hasFDerivAt.smul hu.hasFDerivAt).fderiv
  rw [pointwiseDiv_apply, pointwiseDiv_apply, hfd]
  change LinearMap.trace ℝ Vec3
      (f x • (fderiv ℝ u x : Vec3 →ₗ[ℝ] Vec3) +
        (fderiv ℝ f x : Vec3 →ₗ[ℝ] ℝ).smulRight (u x)) = _
  rw [map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul, add_comm,
    ContinuousLinearMap.coe_coe, ← inner_gradient_left, real_inner_comm]
  ring

private lemma pointwiseDiv_gradient_eq_laplacian {φ : Vec3 → ℝ} {x : Vec3}
    (hφ : ContDiffAt ℝ 2 φ x) :
    pointwiseDiv (∇ φ) x = Δ φ x := by
  let b := stdOrthonormalBasis ℝ Vec3
  have hφ' : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [pointwiseDiv_apply, LinearMap.trace_eq_matrix_trace ℝ b.toBasis,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hφ']
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hgrad_fderiv : fderiv ℝ (∇ φ) x (b i) =
      (toDual ℝ Vec3).symm (fderiv ℝ (fderiv ℝ φ) x (b i)) := by
    have hcomp : ∇ φ = (toDual ℝ Vec3).symm ∘ fderiv ℝ φ := rfl
    rw [hcomp, fderiv_comp x (toDual ℝ Vec3).symm.differentiableAt hφ',
      (toDual ℝ Vec3).symm.fderiv]
    rfl
  change (b.repr (fderiv ℝ (∇ φ) x (b i))) i = _
  rw [b.repr_apply_apply, real_inner_comm, hgrad_fderiv, toDual_symm_apply,
    fderiv_clm_apply hφ' (differentiableAt_const _)]
  simp

private lemma gradient_comp_real {g : ℝ → ℝ} {f : Vec3 → ℝ} {x : Vec3}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    ∇ (fun y ↦ g (f y)) x = deriv g (f x) • ∇ f x := by
  have h := hg.hasDerivAt.comp_hasGradientAt hf.hasGradientAt
  exact h.gradient

/-! ### Section 3: 3D potential flows and nonlinear Schrödinger / diffusion PDEs -/

/-- **Irrotationality of a gradient velocity field** (Section 3, eq. (36) preamble).
If $\varphi : \mathbb{R}^3 \to \mathbb{R}$ is $C^2$ at $x$, then
$\nabla \times (\nabla \varphi)(x) = 0$. -/
theorem vecCurl_gradient_eq_zero {φ : Vec3 → ℝ} {x : Vec3} (hφ : ContDiffAt ℝ 2 φ x) :
    vecCurl (∇ φ) x = 0 := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  ext m
  rw [vecCurl_apply, PiLp.zero_apply]
  simp_rw [grad_apply_eq_fderiv_single, fderiv_clm_apply hf' (differentiableAt_const _)]
  simp [hφ.isSymmSndFDerivAt (by simp) (single (curlIndexPair m).1 1)
    (single (curlIndexPair m).2 1)]

/-- **Stationary barotropic mass continuity** (Section 3, eq. (36)).
For a stationary density $\rho$ differentiable at $x$ and a $C^2$ velocity potential $\varphi$,
$\nabla \cdot (\rho \nabla \varphi)(x) = 0 \iff \langle \nabla \varphi(x), \nabla \rho(x) \rangle
= -\rho(x) \Delta \varphi(x)$. -/
theorem barotropic_stationary_continuity_iff {ρ φ : Vec3 → ℝ} {x : Vec3}
    (hρ : DifferentiableAt ℝ ρ x) (hφ : ContDiffAt ℝ 2 φ x) :
    pointwiseDiv (fun y ↦ ρ y • ∇ φ y) x = 0 ↔
      ⟪∇ φ x, ∇ ρ x⟫_ℝ = -(ρ x * Δ φ x) := by
  have hgrad_diff : DifferentiableAt ℝ (∇ φ) x :=
    (hφ.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [pointwiseDiv_smul_scalar hρ hgrad_diff, pointwiseDiv_gradient_eq_laplacian hφ,
    add_eq_zero_iff_eq_neg]
  constructor <;> intro h <;> linarith

/-- **Unsteady barotropic Bernoulli gradient identity** (Section 3, eq. (37)).
For an irrotational barotropic flow $v(t, x) = \nabla \varphi(t, x)$ with $p(t, y) = p(\rho(t, y))$,
specific enthalpy $H'(\rho(t, x)) = p'(\rho(t, x)) / \rho(t, x)$, and gravitational potential
$\phi = \varphi_{\mathrm{grav}}$, the Euler momentum equation implies
$\nabla \bigl(H(\rho(t, \cdot)) + \frac{1}{2} \|\nabla \varphi(t, \cdot)\|^2 +
\partial_t \varphi(t, \cdot) + \varphi_{\mathrm{grav}}\bigr)(x) = 0$. -/
theorem unsteady_barotropic_bernoulli_gradient
    {φ : ℝ → Vec3 → ℝ} {ρ : ℝ → Vec3 → ℝ} {p H : ℝ → ℝ} {φ_grav : Vec3 → ℝ}
    {t : ℝ} {x : Vec3}
    (hρ_ne : ρ t x ≠ 0)
    (hρ_diff : DifferentiableAt ℝ (ρ t) x)
    (hp_diff : DifferentiableAt ℝ p (ρ t x))
    (hH : HasDerivAt H (deriv p (ρ t x) / ρ t x) (ρ t x))
    (hφ_space : ContDiffAt ℝ 2 (φ t) x)
    (hdt_diff : DifferentiableAt ℝ (fun y ↦ deriv (fun s ↦ φ s y) t) x)
    (hcomm : deriv (fun s ↦ ∇ (φ s) x) t = ∇ (fun y ↦ deriv (fun s ↦ φ s y) t) x)
    (hgrav : DifferentiableAt ℝ φ_grav x)
    (heuler : deriv (fun s ↦ ∇ (φ s) x) t +
      directionalConvection (∇ (φ t)) (∇ (φ t)) x =
        -((ρ t x)⁻¹ • ∇ (fun y ↦ p (ρ t y)) x + ∇ φ_grav x)) :
    ∇ (fun y ↦ H (ρ t y) + (1 / 2 : ℝ) * ‖∇ (φ t) y‖ ^ 2 +
      deriv (fun s ↦ φ s y) t + φ_grav y) x = 0 := by
  have hv_diff : DifferentiableAt ℝ (∇ (φ t)) x :=
    (hφ_space.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h1_diff : DifferentiableAt ℝ (fun y ↦ H (ρ t y)) x :=
    (hH.comp_hasFDerivAt x hρ_diff.hasFDerivAt).differentiableAt
  have h2_diff : DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) * ‖∇ (φ t) y‖ ^ 2) x :=
    (hv_diff.norm_sq ℝ).const_mul (1 / 2 : ℝ)
  have hgrad_H : ∇ (fun y ↦ H (ρ t y)) x = (ρ t x)⁻¹ • ∇ (fun y ↦ p (ρ t y)) x := by
    rw [gradient_comp_real hH.differentiableAt hρ_diff, hH.deriv,
      gradient_comp_real hp_diff hρ_diff, smul_smul]
    congr 1
    field_simp [hρ_ne]
  have hgrad_kin : ∇ (fun y ↦ (1 / 2 : ℝ) * ‖∇ (φ t) y‖ ^ 2) x =
      directionalConvection (∇ (φ t)) (∇ (φ t)) x := by
    have hweber := spatialConvection_self_eq_half_gradient_norm_sq_sub_cross_of_differentiableAt
      hv_diff
    rw [vecCurl_gradient_eq_zero hφ_space, crossProduct3D_zero_right, sub_zero] at hweber
    have hconv : spatialConvection (∇ (φ t)) (∇ (φ t)) x =
        directionalConvection (∇ (φ t)) (∇ (φ t)) x := by
      ext i
      rw [spatialConvection_apply, directionalConvection_apply, real_inner_comm,
        inner_gradient_left]
      have hproj : (fun y ↦ ∇ (φ t) y i) = (proj i : Vec3 →L[ℝ] ℝ) ∘ ∇ (φ t) := rfl
      rw [hproj, fderiv_comp x (proj i : Vec3 →L[ℝ] ℝ).differentiableAt hv_diff,
        (proj i : Vec3 →L[ℝ] ℝ).fderiv]
      rfl
    have hsmul : ∇ (fun y ↦ (1 / 2 : ℝ) * ‖∇ (φ t) y‖ ^ 2) x =
        (1 / 2 : ℝ) • ∇ (fun y ↦ ‖∇ (φ t) y‖ ^ 2) x := by
      simpa [Pi.smul_def, smul_eq_mul] using
        TauCeti.gradient_const_smul (f := fun y ↦ ‖∇ (φ t) y‖ ^ 2) (x := x) (1 / 2 : ℝ)
    rw [hsmul, ← hweber, hconv]
  have hsum_fn : (fun y ↦ H (ρ t y) + (1 / 2 : ℝ) * ‖∇ (φ t) y‖ ^ 2 +
      deriv (fun s ↦ φ s y) t + φ_grav y) =
      (((fun y ↦ H (ρ t y)) + (fun y ↦ (1 / 2 : ℝ) * ‖∇ (φ t) y‖ ^ 2)) +
        (fun y ↦ deriv (fun s ↦ φ s y) t)) + φ_grav := rfl
  rw [hsum_fn, TauCeti.gradient_add ((h1_diff.add h2_diff).add hdt_diff) hgrav,
    TauCeti.gradient_add (h1_diff.add h2_diff) hdt_diff,
    TauCeti.gradient_add h1_diff h2_diff, hgrad_H, hgrad_kin, ← hcomm]
  calc (ρ t x)⁻¹ • ∇ (fun y ↦ p (ρ t y)) x +
        directionalConvection (∇ (φ t)) (∇ (φ t)) x +
        deriv (fun s ↦ ∇ (φ s) x) t + ∇ φ_grav x
      = (deriv (fun s ↦ ∇ (φ s) x) t + directionalConvection (∇ (φ t)) (∇ (φ t)) x) +
          ((ρ t x)⁻¹ • ∇ (fun y ↦ p (ρ t y)) x + ∇ φ_grav x) := by abel
    _ = 0 := by rw [heuler, neg_add_cancel]

/-- **Time-dependent continuity PDE under potential-density affinity** (Section 3, eq. (38)).
When $\rho(t, x) = \rho_{\mathrm{fn}}(\varphi(t, x))$ with $\rho_{\mathrm{fn}}'(\varphi(t, x))
\neq 0$, the mass continuity equation $\partial_t \rho + \nabla \cdot (\rho \nabla \varphi) = 0$
is equivalent to
$\partial_t \varphi + \|\nabla \varphi\|^2 + \frac{\rho}{\rho'} \Delta \varphi = 0$. -/
theorem affinity_continuity_pde_iff {φ : ℝ → Vec3 → ℝ} {ρ_fn : ℝ → ℝ} {t : ℝ} {x : Vec3}
    (hρ_diff : DifferentiableAt ℝ ρ_fn (φ t x))
    (hρ'_ne : deriv ρ_fn (φ t x) ≠ 0)
    (hφ_t : DifferentiableAt ℝ (fun s ↦ φ s x) t)
    (hφ_x : ContDiffAt ℝ 2 (φ t) x) :
    deriv (fun s ↦ ρ_fn (φ s x)) t +
        pointwiseDiv (fun y ↦ ρ_fn (φ t y) • ∇ (φ t) y) x = 0 ↔
      deriv (fun s ↦ φ s x) t + ‖∇ (φ t) x‖ ^ 2 +
        (ρ_fn (φ t x) / deriv ρ_fn (φ t x)) * Δ (φ t) x = 0 := by
  have hdt : deriv (fun s ↦ ρ_fn (φ s x)) t =
      deriv ρ_fn (φ t x) * deriv (fun s ↦ φ s x) t :=
    (hρ_diff.hasDerivAt.comp t hφ_t.hasDerivAt).deriv
  have hφ_x_diff : DifferentiableAt ℝ (φ t) x := hφ_x.differentiableAt (by norm_num)
  have hρ_comp_diff : DifferentiableAt ℝ (fun y ↦ ρ_fn (φ t y)) x :=
    hρ_diff.comp x hφ_x_diff
  have hgrad_diff : DifferentiableAt ℝ (∇ (φ t)) x :=
    (hφ_x.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hdiv : pointwiseDiv (fun y ↦ ρ_fn (φ t y) • ∇ (φ t) y) x =
      ρ_fn (φ t x) * Δ (φ t) x + deriv ρ_fn (φ t x) * ‖∇ (φ t) x‖ ^ 2 := by
    rw [pointwiseDiv_smul_scalar hρ_comp_diff hgrad_diff,
      pointwiseDiv_gradient_eq_laplacian hφ_x,
      gradient_comp_real hρ_diff hφ_x_diff, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  rw [hdt, hdiv]
  have hfactor : deriv ρ_fn (φ t x) * deriv (fun s ↦ φ s x) t +
      (ρ_fn (φ t x) * Δ (φ t) x + deriv ρ_fn (φ t x) * ‖∇ (φ t) x‖ ^ 2) =
      deriv ρ_fn (φ t x) * (deriv (fun s ↦ φ s x) t + ‖∇ (φ t) x‖ ^ 2 +
        (ρ_fn (φ t x) / deriv ρ_fn (φ t x)) * Δ (φ t) x) := by
    field_simp [hρ'_ne]
    ring
  rw [hfactor, mul_eq_zero, or_iff_right hρ'_ne]

/-- **Nonlinear Schrödinger-type diffusion and convection-diffusion equations**
(Section 3, eqs. (39)–(40)).
Eliminating either $\|\nabla \varphi\|^2$ or $\partial_t \varphi$ between the unsteady Bernoulli
equation (eq. (37)) and the affinity continuity PDE (eq. (38)) produces both eq. (39) and
eq. (40). -/
theorem nonlinear_schrodinger_and_convection_diffusion
    {φ : ℝ → Vec3 → ℝ} {ρ_fn G : ℝ → ℝ} {φ_grav : Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (h_bern : G (φ t x) + (1 / 2 : ℝ) * ‖∇ (φ t) x‖ ^ 2 +
      deriv (fun s ↦ φ s x) t + φ_grav x = 0)
    (h_cont : deriv (fun s ↦ φ s x) t + ‖∇ (φ t) x‖ ^ 2 +
      (ρ_fn (φ t x) / deriv ρ_fn (φ t x)) * Δ (φ t) x = 0) :
    (G (φ t x) + (1 / 2 : ℝ) * deriv (fun s ↦ φ s x) t -
      (ρ_fn (φ t x) / (2 * deriv ρ_fn (φ t x))) * Δ (φ t) x + φ_grav x = 0) ∧
    (G (φ t x) - (1 / 2 : ℝ) * ‖∇ (φ t) x‖ ^ 2 -
      (ρ_fn (φ t x) / deriv ρ_fn (φ t x)) * Δ (φ t) x + φ_grav x = 0) := by
  have hhalf : ρ_fn (φ t x) / (2 * deriv ρ_fn (φ t x)) =
      (1 / 2 : ℝ) * (ρ_fn (φ t x) / deriv ρ_fn (φ t x)) := by
    rw [div_mul_eq_div_div_swap, div_eq_inv_mul, one_div]
  refine ⟨?_, ?_⟩
  · rw [hhalf]
    linarith
  · linarith

/-! ### Section 3.1: Separable time dependence without gravity -/

/-- **Spatial potential-density relation for separable flows** (Section 3.1, eq. (42)).
For stationary density $\rho(\varphi_1)$ with $\rho'(\varphi_1(x)) \neq 0$, the mass continuity
equation $\nabla \cdot (\rho(\varphi_1) \nabla \varphi_1)(x) = 0$ yields
$\|\nabla \varphi_1(x)\|^2 = -\frac{\rho(\varphi_1(x))}{\rho'(\varphi_1(x))} \Delta \varphi_1(x)$.
-/
theorem separable_potential_continuity {φ₁ : Vec3 → ℝ} {ρ_fn : ℝ → ℝ} {x : Vec3}
    (hρ_diff : DifferentiableAt ℝ ρ_fn (φ₁ x))
    (hρ'_ne : deriv ρ_fn (φ₁ x) ≠ 0)
    (hφ₁ : ContDiffAt ℝ 2 φ₁ x)
    (hdiv : pointwiseDiv (fun y ↦ ρ_fn (φ₁ y) • ∇ φ₁ y) x = 0) :
    ‖∇ φ₁ x‖ ^ 2 = -(ρ_fn (φ₁ x) / deriv ρ_fn (φ₁ x)) * Δ φ₁ x := by
  have hφ₁_diff : DifferentiableAt ℝ φ₁ x := hφ₁.differentiableAt (by norm_num)
  have hρ_comp : DifferentiableAt ℝ (fun y ↦ ρ_fn (φ₁ y)) x := hρ_diff.comp x hφ₁_diff
  have hcont := (barotropic_stationary_continuity_iff hρ_comp hφ₁).mp hdiv
  rw [gradient_comp_real hρ_diff hφ₁_diff, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hcont
  field_simp [hρ'_ne]
  linarith

/-- **Separable enthalpy primitive gradient identity** (Section 3.1, eqs. (43) & (45)).
For $p(t, y) = p_0(t) p_1(\varphi_1(y))$ and $\tilde{F}'(\varphi_1(x)) = p_1'(\varphi_1(x)) /
\rho_{\mathrm{fn}}(\varphi_1(x))$ with $\rho_{\mathrm{fn}}(\varphi_1(x)) \neq 0$,
$\nabla(y \mapsto p_0(t) \tilde{F}(\varphi_1(y)))(x) =
\rho_{\mathrm{fn}}(\varphi_1(x))^{-1} \nabla(y \mapsto p_0(t) p_1(\varphi_1(y)))(x)$. -/
theorem separable_enthalpy_gradient_eq {φ₁ : Vec3 → ℝ} {p₀ p₁ ρ_fn Ftilde : ℝ → ℝ}
    {t : ℝ} {x : Vec3}
    (hρ_ne : ρ_fn (φ₁ x) ≠ 0)
    (hp₁ : DifferentiableAt ℝ p₁ (φ₁ x))
    (hφ₁ : DifferentiableAt ℝ φ₁ x)
    (hFtilde : HasDerivAt Ftilde (deriv p₁ (φ₁ x) / ρ_fn (φ₁ x)) (φ₁ x)) :
    ∇ (fun y ↦ p₀ t * Ftilde (φ₁ y)) x =
      (ρ_fn (φ₁ x))⁻¹ • ∇ (fun y ↦ p₀ t * p₁ (φ₁ y)) x := by
  have hsmul1 : ∇ (fun y ↦ p₀ t * Ftilde (φ₁ y)) x =
      p₀ t • ∇ (fun y ↦ Ftilde (φ₁ y)) x := by
    simpa [Pi.smul_def, smul_eq_mul] using
      TauCeti.gradient_const_smul (f := fun y ↦ Ftilde (φ₁ y)) (x := x) (p₀ t)
  have hsmul2 : ∇ (fun y ↦ p₀ t * p₁ (φ₁ y)) x =
      p₀ t • ∇ (fun y ↦ p₁ (φ₁ y)) x := by
    simpa [Pi.smul_def, smul_eq_mul] using
      TauCeti.gradient_const_smul (f := fun y ↦ p₁ (φ₁ y)) (x := x) (p₀ t)
  rw [hsmul1, hsmul2, gradient_comp_real hFtilde.differentiableAt hφ₁, hFtilde.deriv,
    gradient_comp_real hp₁ hφ₁, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp [hρ_ne]

/-- **Separable Bernoulli equation with continuity substitution** (Section 3.1, eq. (44)).
Substituting eq. (42) into the integrated separable Bernoulli equation yields
$p_0(t) \tilde{F}(\varphi_1(x)) - \frac{\varphi_0(t)^2}{2}
\frac{\rho(\varphi_1(x))}{\rho'(\varphi_1(x))} \Delta \varphi_1(x) +
\dot{\varphi}_0(t) \varphi_1(x) = 0$. -/
theorem separable_potential_bernoulli_eq
    {φ₀ p₀ ρ_fn Ftilde : ℝ → ℝ} {φ₁ : Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (h_bern : p₀ t * Ftilde (φ₁ x) + (1 / 2 : ℝ) * (φ₀ t) ^ 2 * ‖∇ φ₁ x‖ ^ 2 +
      deriv φ₀ t * φ₁ x = 0)
    (h_eq42 : ‖∇ φ₁ x‖ ^ 2 = -(ρ_fn (φ₁ x) / deriv ρ_fn (φ₁ x)) * Δ φ₁ x) :
    p₀ t * Ftilde (φ₁ x) -
      ((φ₀ t) ^ 2 / 2) * (ρ_fn (φ₁ x) / deriv ρ_fn (φ₁ x)) * Δ φ₁ x +
      deriv φ₀ t * φ₁ x = 0 := by
  rw [h_eq42] at h_bern
  linarith

/-- **Finite-time blow-up profile and nonlinear elliptic PDE for separable flows**
(Section 3.1, eqs. (45)–(50)).
1. The profile $\varphi_0(t) = \varphi_{00} / (t_0 - t)$ solves $\varphi_0(t)^2 / \dot{\varphi}_0(t)
   = \varphi_{00}$ for all $t \neq t_0$.
2. When $p_0(t) = c_1 \varphi_0(t)^2$ and $\varphi_0(t)^2 / \dot{\varphi}_0(t) = \varphi_{00}$,
   eq. (44) is equivalent to the nonlinear elliptic PDE
   $\Delta \varphi_1 = \frac{2 \varphi_1}{\varphi_{00}} \frac{\rho'}{\rho} +
   2 c_1 \tilde{F} \frac{\rho'}{\rho}$. -/
theorem separable_potential_blowup_and_elliptic
    {φ₀ p₀ ρ_fn Ftilde : ℝ → ℝ} {φ₁ : Vec3 → ℝ} {c₁ φ₀₀ t₀ t : ℝ} {x : Vec3}
    (ht : t ≠ t₀)
    (hp₀ : p₀ t = c₁ * (φ₀ t) ^ 2)
    (hsep : (φ₀ t) ^ 2 / deriv φ₀ t = φ₀₀)
    (hφ₀' : deriv φ₀ t ≠ 0)
    (hφ₀₀ : φ₀₀ ≠ 0)
    (hFtilde : Ftilde (φ₁ x) ≠ 0)
    (hρ : ρ_fn (φ₁ x) ≠ 0)
    (hρ' : deriv ρ_fn (φ₁ x) ≠ 0) :
    ((fun s ↦ φ₀₀ / (t₀ - s)) t ^ 2 / deriv (fun s ↦ φ₀₀ / (t₀ - s)) t = φ₀₀) ∧
    (p₀ t * Ftilde (φ₁ x) -
        ((φ₀ t) ^ 2 / 2) * (ρ_fn (φ₁ x) / deriv ρ_fn (φ₁ x)) * Δ φ₁ x +
        deriv φ₀ t * φ₁ x = 0 ↔
      Δ φ₁ x = (2 * φ₁ x / φ₀₀) * (deriv ρ_fn (φ₁ x) / ρ_fn (φ₁ x)) +
        2 * c₁ * Ftilde (φ₁ x) * (deriv ρ_fn (φ₁ x) / ρ_fn (φ₁ x))) := by
  have hsub : t₀ - t ≠ 0 := sub_ne_zero.mpr ht.symm
  have hblowup : (fun s ↦ φ₀₀ / (t₀ - s)) t ^ 2 / deriv (fun s ↦ φ₀₀ / (t₀ - s)) t = φ₀₀ := by
    have hd_sub : HasDerivAt (fun s : ℝ ↦ t₀ - s) (-1) t := by
      simpa using (hasDerivAt_const t t₀).fun_sub (hasDerivAt_id t)
    have hd_inv : HasDerivAt (fun s : ℝ ↦ (t₀ - s)⁻¹) (-((t₀ - t) ^ 2)⁻¹ * (-1)) t :=
      (hasDerivAt_inv hsub).comp t hd_sub
    have hd_φ₀ : HasDerivAt (fun s ↦ φ₀₀ / (t₀ - s)) (φ₀₀ / (t₀ - t) ^ 2) t := by
      simpa [div_eq_mul_inv] using hd_inv.const_mul φ₀₀
    rw [hd_φ₀.deriv]
    field_simp [hsub, hφ₀₀]
  have hφ₀_sq : (φ₀ t) ^ 2 = φ₀₀ * deriv φ₀ t := (div_eq_iff hφ₀').mp hsep
  refine ⟨hblowup, ?_⟩
  rw [hp₀, hφ₀_sq]
  constructor
  · intro h
    have hdiv : (c₁ * (φ₀₀ * deriv φ₀ t) * Ftilde (φ₁ x) -
        (φ₀₀ * deriv φ₀ t / 2) * (ρ_fn (φ₁ x) / deriv ρ_fn (φ₁ x)) * Δ φ₁ x +
        deriv φ₀ t * φ₁ x) / (deriv φ₀ t * Ftilde (φ₁ x)) = 0 := by
      rw [h, zero_div]
    field_simp [hφ₀', hFtilde, hφ₀₀, hρ, hρ'] at hdiv ⊢
    linarith
  · intro h
    field_simp [hφ₀', hFtilde, hφ₀₀, hρ, hρ'] at h ⊢
    linear_combination -deriv φ₀ t * h

/-- **Stationary subcase of separable potential flows** (Section 3.1, eqs. (51)–(52)).
When $\dot{\varphi}_0(t) = 0$ and $\varphi_0(t) \neq 0$, eq. (44) reduces to the quasilinear
Poisson equation
$\Delta \varphi_1 = 2 \frac{\rho'(\varphi_1)}{\rho(\varphi_1)} \frac{p_0}{\varphi_0^2}
\tilde{F}(\varphi_1)$. -/
theorem separable_potential_stationary_subcase
    {φ₀ p₀ ρ_fn Ftilde : ℝ → ℝ} {φ₁ : Vec3 → ℝ} {t : ℝ} {x : Vec3}
    (hφ₀' : deriv φ₀ t = 0)
    (hφ₀ : φ₀ t ≠ 0)
    (hρ : ρ_fn (φ₁ x) ≠ 0)
    (hρ' : deriv ρ_fn (φ₁ x) ≠ 0) :
    p₀ t * Ftilde (φ₁ x) -
        ((φ₀ t) ^ 2 / 2) * (ρ_fn (φ₁ x) / deriv ρ_fn (φ₁ x)) * Δ φ₁ x +
        deriv φ₀ t * φ₁ x = 0 ↔
      Δ φ₁ x = 2 * (deriv ρ_fn (φ₁ x) / ρ_fn (φ₁ x)) *
        (p₀ t / (φ₀ t) ^ 2) * Ftilde (φ₁ x) := by
  rw [hφ₀', zero_mul, add_zero]
  constructor
  · intro h
    field_simp [hφ₀, hρ, hρ'] at h ⊢
    linarith
  · intro h
    field_simp [hφ₀, hρ, hρ'] at h ⊢
    linarith

/-! ### Section 3.2: Generalized Cole–Hopf transformation -/

/-- **Generalized Cole–Hopf operator identity** (Section 3.2, eqs. (53)–(57)).
For $\varphi = F \circ \Lambda$ with $F$ $C^2$ at $\Lambda(x)$ and $\Lambda$ $C^2$ at $x$, if
$a(F(\Lambda(x))) F''(\Lambda(x)) + b(F(\Lambda(x))) (F'(\Lambda(x)))^2 = 0$, then
$a(\varphi(x)) \Delta \varphi(x) + b(\varphi(x)) \|\nabla \varphi(x)\|^2 =
a(F(\Lambda(x))) F'(\Lambda(x)) \Delta \Lambda(x)$. -/
theorem generalized_cole_hopf_identity {F a b : ℝ → ℝ} {Λ : Vec3 → ℝ} {x : Vec3}
    (hF : ContDiffAt ℝ 2 F (Λ x))
    (hΛ : ContDiffAt ℝ 2 Λ x)
    (hch : a (F (Λ x)) * deriv (deriv F) (Λ x) + b (F (Λ x)) * (deriv F (Λ x)) ^ 2 = 0) :
    a ((F ∘ Λ) x) * Δ (F ∘ Λ) x + b ((F ∘ Λ) x) * ‖∇ (F ∘ Λ) x‖ ^ 2 =
      a (F (Λ x)) * deriv F (Λ x) * Δ Λ x := by
  have hF_diff : DifferentiableAt ℝ F (Λ x) := hF.differentiableAt (by norm_num)
  have hΛ_diff : DifferentiableAt ℝ Λ x := hΛ.differentiableAt (by norm_num)
  have hgrad : ∇ (F ∘ Λ) x = deriv F (Λ x) • ∇ Λ x :=
    gradient_comp_real hF_diff hΛ_diff
  have hnorm : ‖∇ (F ∘ Λ) x‖ ^ 2 = (deriv F (Λ x)) ^ 2 * ‖∇ Λ x‖ ^ 2 := by
    rw [hgrad, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [Function.comp_apply, hF.laplacian_comp hΛ, hnorm]
  calc a (F (Λ x)) * (deriv (deriv F) (Λ x) * ‖∇ Λ x‖ ^ 2 + deriv F (Λ x) * Δ Λ x) +
        b (F (Λ x)) * ((deriv F (Λ x)) ^ 2 * ‖∇ Λ x‖ ^ 2)
      = (a (F (Λ x)) * deriv (deriv F) (Λ x) +
          b (F (Λ x)) * (deriv F (Λ x)) ^ 2) * ‖∇ Λ x‖ ^ 2 +
          a (F (Λ x)) * deriv F (Λ x) * Δ Λ x := by ring
    _ = a (F (Λ x)) * deriv F (Λ x) * Δ Λ x := by rw [hch, zero_mul, zero_add]

/-- **Inverse ODE equivalence for the generalized Cole–Hopf transformation**
(Section 3.2, eqs. (55)–(56)).
If $\Lambda_{\mathrm{fn}}'(v) = \exp(\int \frac{b}{a})$ satisfies
$\Lambda_{\mathrm{fn}}''(u) = \frac{b(u)}{a(u)} \Lambda_{\mathrm{fn}}'(u)$ with
$\Lambda_{\mathrm{fn}}'(u) \neq 0$ and $a(u) \neq 0$, and $F$ is a local $C^2$ left inverse of
$\Lambda_{\mathrm{fn}}$ near $u$, then
$F'(\Lambda_{\mathrm{fn}}(u)) = \Lambda_{\mathrm{fn}}'(u)^{-1}$ and
$a(F(\Lambda_{\mathrm{fn}}(u))) F''(\Lambda_{\mathrm{fn}}(u)) +
b(F(\Lambda_{\mathrm{fn}}(u))) (F'(\Lambda_{\mathrm{fn}}(u)))^2 = 0$. -/
theorem cole_hopf_inverse_ode_equivalence
    {Λ_fn Λ_fn' F a b : ℝ → ℝ} {u : ℝ}
    (hΛ : ∀ᶠ v in 𝓝 u, HasDerivAt Λ_fn (Λ_fn' v) v)
    (hΛ'_ne : Λ_fn' u ≠ 0)
    (hΛ' : HasDerivAt Λ_fn' ((b u / a u) * Λ_fn' u) u)
    (ha_ne : a u ≠ 0)
    (hinv : ∀ᶠ v in 𝓝 u, F (Λ_fn v) = v)
    (hF : ContDiffAt ℝ 2 F (Λ_fn u)) :
    (a (F (Λ_fn u)) * deriv (deriv F) (Λ_fn u) +
      b (F (Λ_fn u)) * (deriv F (Λ_fn u)) ^ 2 = 0) ∧
    (deriv F (Λ_fn u) = (Λ_fn' u)⁻¹) := by
  have hF_ev : ∀ᶠ y in 𝓝 (Λ_fn u), DifferentiableAt ℝ F y :=
    (hF.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hΛ_cont : ContinuousAt Λ_fn u := hΛ.self_of_nhds.continuousAt
  have hfirst_ev : ∀ᶠ v in 𝓝 u, deriv F (Λ_fn v) * Λ_fn' v = 1 := by
    filter_upwards [hΛ, hinv.eventually_nhds, hΛ_cont.eventually hF_ev] with v hv hinv_v hFv
    have hcomp : HasDerivAt (fun w ↦ F (Λ_fn w)) (deriv F (Λ_fn v) * Λ_fn' v) v :=
      hFv.hasDerivAt.comp v hv
    have hid : HasDerivAt (fun w ↦ F (Λ_fn w)) 1 v :=
      (hasDerivAt_id v).congr_of_eventuallyEq hinv_v
    exact hcomp.unique hid
  have hF'_val : deriv F (Λ_fn u) = (Λ_fn' u)⁻¹ := by
    have h0 := hfirst_ev.self_of_nhds
    exact eq_inv_of_mul_eq_one_left h0
  have hF''_diff : DifferentiableAt ℝ (deriv F) (Λ_fn u) :=
    (hF.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hprod : HasDerivAt (fun v ↦ deriv F (Λ_fn v) * Λ_fn' v)
      ((deriv (deriv F) (Λ_fn u) * Λ_fn' u) * Λ_fn' u +
        deriv F (Λ_fn u) * ((b u / a u) * Λ_fn' u)) u :=
    (hF''_diff.hasDerivAt.comp u hΛ.self_of_nhds).mul hΛ'
  have hzero : HasDerivAt (fun v ↦ deriv F (Λ_fn v) * Λ_fn' v) 0 u :=
    (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hfirst_ev
  have hode_raw := hprod.unique hzero
  rw [hinv.self_of_nhds, hF'_val]
  rw [hF'_val] at hode_raw
  refine ⟨?_, rfl⟩
  field_simp [hΛ'_ne, ha_ne] at hode_raw ⊢
  linarith

/-- **Cole–Hopf reduction of the continuity PDE to a nonlinear diffusion equation**
(Section 3.2, eq. (58)).
Taking $a(u) = \rho_{\mathrm{fn}}(u) / \rho_{\mathrm{fn}}'(u)$, $b(u) = 1$, and
$\Lambda(t, x) = \Lambda_{\mathrm{fn}}(\varphi(t, x))$ with $\Lambda_{\mathrm{fn}}'(u) =
\rho_{\mathrm{fn}}(u) > 0$ transforms eq. (38) into
$\Delta \Lambda(t, x) = -\frac{\rho'(\varphi(t, x))}{\rho(\varphi(t, x))}
\partial_t \Lambda(t, x)$. -/
theorem cole_hopf_continuity_diffusion
    {φ : ℝ → Vec3 → ℝ} {ρ_fn Λ_fn F : ℝ → ℝ} {t : ℝ} {x : Vec3}
    (hρ_pos : 0 < ρ_fn (φ t x))
    (hρ_diff : DifferentiableAt ℝ ρ_fn (φ t x))
    (hρ'_ne : deriv ρ_fn (φ t x) ≠ 0)
    (hΛ : ∀ᶠ v in 𝓝 (φ t x), HasDerivAt Λ_fn (ρ_fn v) v)
    (hΛ_cd : ContDiffAt ℝ 2 Λ_fn (φ t x))
    (hinv : ∀ᶠ v in 𝓝 (φ t x), F (Λ_fn v) = v)
    (hF : ContDiffAt ℝ 2 F (Λ_fn (φ t x)))
    (hφ_t : DifferentiableAt ℝ (fun s ↦ φ s x) t)
    (hφ_x : ContDiffAt ℝ 2 (φ t) x)
    (h_cont : deriv (fun s ↦ φ s x) t + ‖∇ (φ t) x‖ ^ 2 +
      (ρ_fn (φ t x) / deriv ρ_fn (φ t x)) * Δ (φ t) x = 0) :
    Δ (fun y ↦ Λ_fn (φ t y)) x =
      -(deriv ρ_fn (φ t x) / ρ_fn (φ t x)) * deriv (fun s ↦ Λ_fn (φ s x)) t := by
  let a : ℝ → ℝ := fun u ↦ ρ_fn u / deriv ρ_fn u
  let b : ℝ → ℝ := fun _ ↦ 1
  have ha_ne : a (φ t x) ≠ 0 := div_ne_zero hρ_pos.ne' hρ'_ne
  have hΛ' : HasDerivAt ρ_fn ((b (φ t x) / a (φ t x)) * ρ_fn (φ t x)) (φ t x) := by
    have hval : (b (φ t x) / a (φ t x)) * ρ_fn (φ t x) = deriv ρ_fn (φ t x) := by
      simp only [a, b]
      field_simp [hρ_pos.ne', hρ'_ne]
    rw [hval]
    exact hρ_diff.hasDerivAt
  obtain ⟨hch, hF'⟩ := cole_hopf_inverse_ode_equivalence hΛ hρ_pos.ne' hΛ' ha_ne hinv hF
  have hΛ_x : ContDiffAt ℝ 2 (fun y ↦ Λ_fn (φ t y)) x := hΛ_cd.comp x hφ_x
  have hcomp_eq : F ∘ (fun y ↦ Λ_fn (φ t y)) =ᶠ[𝓝 x] φ t :=
    (hφ_x.continuousAt.eventually hinv).mono fun y hy ↦ hy
  have hlap_eq : Δ (F ∘ (fun y ↦ Λ_fn (φ t y))) x = Δ (φ t) x :=
    (laplacian_congr_nhds hcomp_eq).self_of_nhds
  have hgrad_eq : ∇ (F ∘ (fun y ↦ Λ_fn (φ t y))) x = ∇ (φ t) x := by
    simp only [gradient]
    rw [hcomp_eq.fderiv_eq]
  have hid := generalized_cole_hopf_identity hF hΛ_x hch
  rw [hlap_eq, hgrad_eq, Function.comp_apply, hinv.self_of_nhds] at hid
  simp only [a, b, one_mul] at hid
  rw [hF'] at hid
  have hdt_Λ : deriv (fun s ↦ Λ_fn (φ s x)) t =
      ρ_fn (φ t x) * deriv (fun s ↦ φ s x) t :=
    (hΛ.self_of_nhds.comp t hφ_t.hasDerivAt).deriv
  have hlin : deriv (fun s ↦ φ s x) t +
      (ρ_fn (φ t x) / deriv ρ_fn (φ t x)) * (ρ_fn (φ t x))⁻¹ *
        Δ (fun y ↦ Λ_fn (φ t y)) x = 0 := by
    linarith [h_cont, hid]
  rw [hdt_Λ]
  field_simp [hρ_pos.ne', hρ'_ne] at hlin ⊢
  linarith

/-- **Cole–Hopf reduction of the convection-diffusion enthalpy PDE to a quasilinear Poisson
equation** (Section 3.2, eqs. (59)–(60)).
Taking $a(u) = -\rho_{\mathrm{fn}}(u) / \rho_{\mathrm{fn}}'(u)$, $b(u) = -1/2$, and
$\Lambda(x) = \Lambda_{\mathrm{fn}}(\varphi(x))$ with
$\Lambda_{\mathrm{fn}}'(u) = \sqrt{\rho_{\mathrm{fn}}(u)}$ ($\rho_{\mathrm{fn}}(u) > 0$) transforms
eq. (40) into
$G(F(\Lambda(x))) - \bigl(\rho_{\mathrm{fn}}'(\varphi(x)) / \sqrt{\rho_{\mathrm{fn}}(\varphi(x))}
\bigr)^{-1} \Delta \Lambda(x) + \varphi_{\mathrm{grav}}(x) = 0$. -/
theorem cole_hopf_bernoulli_poisson
    {φ φ_grav : Vec3 → ℝ} {ρ_fn Λ_fn F G : ℝ → ℝ} {x : Vec3}
    (hρ_pos : 0 < ρ_fn (φ x))
    (hρ_diff : DifferentiableAt ℝ ρ_fn (φ x))
    (hρ'_ne : deriv ρ_fn (φ x) ≠ 0)
    (hΛ : ∀ᶠ v in 𝓝 (φ x), HasDerivAt Λ_fn (Real.sqrt (ρ_fn v)) v)
    (hΛ_cd : ContDiffAt ℝ 2 Λ_fn (φ x))
    (hinv : ∀ᶠ v in 𝓝 (φ x), F (Λ_fn v) = v)
    (hF : ContDiffAt ℝ 2 F (Λ_fn (φ x)))
    (hφ : ContDiffAt ℝ 2 φ x)
    (h_cd : G (φ x) - (1 / 2 : ℝ) * ‖∇ φ x‖ ^ 2 -
      (ρ_fn (φ x) / deriv ρ_fn (φ x)) * Δ φ x + φ_grav x = 0) :
    G (F (Λ_fn (φ x))) -
      (deriv ρ_fn (φ x) / Real.sqrt (ρ_fn (φ x)))⁻¹ * Δ (fun y ↦ Λ_fn (φ y)) x +
      φ_grav x = 0 := by
  let a : ℝ → ℝ := fun u ↦ -(ρ_fn u / deriv ρ_fn u)
  let b : ℝ → ℝ := fun _ ↦ -(1 / 2 : ℝ)
  have hsqrt_pos : 0 < Real.sqrt (ρ_fn (φ x)) := Real.sqrt_pos.mpr hρ_pos
  have ha_ne : a (φ x) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hρ_pos.ne' hρ'_ne)
  have hΛ' : HasDerivAt (fun v ↦ Real.sqrt (ρ_fn v))
      ((b (φ x) / a (φ x)) * Real.sqrt (ρ_fn (φ x))) (φ x) := by
    have hval : (b (φ x) / a (φ x)) * Real.sqrt (ρ_fn (φ x)) =
        deriv ρ_fn (φ x) / (2 * Real.sqrt (ρ_fn (φ x))) := by
      simp only [a, b]
      have hsq : Real.sqrt (ρ_fn (φ x)) * Real.sqrt (ρ_fn (φ x)) = ρ_fn (φ x) :=
        Real.mul_self_sqrt hρ_pos.le
      calc (-(1 / 2 : ℝ) / -(ρ_fn (φ x) / deriv ρ_fn (φ x))) * Real.sqrt (ρ_fn (φ x))
          = (deriv ρ_fn (φ x) / (2 * ρ_fn (φ x))) * Real.sqrt (ρ_fn (φ x)) := by
              field_simp [hρ_pos.ne', hρ'_ne]
        _ = (deriv ρ_fn (φ x) / (2 * (Real.sqrt (ρ_fn (φ x)) * Real.sqrt (ρ_fn (φ x))))) *
              Real.sqrt (ρ_fn (φ x)) := by rw [hsq]
        _ = deriv ρ_fn (φ x) / (2 * Real.sqrt (ρ_fn (φ x))) := by
              field_simp [hsqrt_pos.ne']
    rw [hval]
    exact hρ_diff.hasDerivAt.sqrt hρ_pos.ne'
  obtain ⟨hch, hF'⟩ := cole_hopf_inverse_ode_equivalence hΛ hsqrt_pos.ne' hΛ' ha_ne hinv hF
  have hΛ_x : ContDiffAt ℝ 2 (fun y ↦ Λ_fn (φ y)) x := hΛ_cd.comp x hφ
  have hcomp_eq : F ∘ (fun y ↦ Λ_fn (φ y)) =ᶠ[𝓝 x] φ :=
    (hφ.continuousAt.eventually hinv).mono fun y hy ↦ hy
  have hlap_eq : Δ (F ∘ (fun y ↦ Λ_fn (φ y))) x = Δ φ x :=
    (laplacian_congr_nhds hcomp_eq).self_of_nhds
  have hgrad_eq : ∇ (F ∘ (fun y ↦ Λ_fn (φ y))) x = ∇ φ x := by
    simp only [gradient]
    rw [hcomp_eq.fderiv_eq]
  have hid := generalized_cole_hopf_identity hF hΛ_x hch
  rw [hlap_eq, hgrad_eq, Function.comp_apply, hinv.self_of_nhds] at hid
  simp only [a, b] at hid
  rw [hF'] at hid
  have hcoeff : -(ρ_fn (φ x) / deriv ρ_fn (φ x)) * (Real.sqrt (ρ_fn (φ x)))⁻¹ =
      -(deriv ρ_fn (φ x) / Real.sqrt (ρ_fn (φ x)))⁻¹ := by
    have hsq : Real.sqrt (ρ_fn (φ x)) * Real.sqrt (ρ_fn (φ x)) = ρ_fn (φ x) :=
      Real.mul_self_sqrt hρ_pos.le
    calc -(ρ_fn (φ x) / deriv ρ_fn (φ x)) * (Real.sqrt (ρ_fn (φ x)))⁻¹
        = -((Real.sqrt (ρ_fn (φ x)) * Real.sqrt (ρ_fn (φ x))) / deriv ρ_fn (φ x)) *
            (Real.sqrt (ρ_fn (φ x)))⁻¹ := by rw [hsq]
      _ = -(deriv ρ_fn (φ x) / Real.sqrt (ρ_fn (φ x)))⁻¹ := by
            field_simp [hsqrt_pos.ne', hρ'_ne]
  rw [hcoeff] at hid
  rw [hinv.self_of_nhds]
  linarith [h_cd, hid]

end Papers.arxiv_2401_08416

end
