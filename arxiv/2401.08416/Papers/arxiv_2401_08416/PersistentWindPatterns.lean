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
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Persistent Geometrical Stellar Wind Patterns, Coth Relaxation, and Finite-Time Blow-Up

This module formalizes Section 4 of Dieter H. Nickeler and Michaela Kraus, *"Rings, shells, and
arc structures around B[e] supergiants: I. Classical tools of non-linear hydrodynamics"*
(`arXiv:2401.08416v1`), analyzing separable time-dependent perturbations around a stationary 3D
hydrodynamic stellar wind equilibrium.

## Main declarations

* `IsStationaryWindEquilibrium`: pointwise stationary 3D Euler momentum balance
  $\nabla p_0 = -\rho_0 (v_0 \cdot \nabla) v_0$ and mass continuity
  $\mathrm{div}(\rho_0 v_0) = 0$.
* `wind_separable_continuity_eval`, `wind_separable_continuity`: reduction of the time-dependent
  continuity equation for separable perturbations $(\rho_1(t)\rho_0(x), v_1(t)v_0(x))$ with
  $\rho_0(x) \ne 0$ to $\dot{\rho}_1(t) = 0$.
* `wind_separable_euler_factorization`: algebraic factorization of the time-dependent Euler
  equation at $\rho_1(t) = 1$ into
  $(p_1(t) - v_1(t)^2)\nabla p_0(x) = -\rho_0(x)\dot{v}_1(t)v_0(x)$.
* `wind_separable_harmonic_and_curl_free`: harmonicity $\Delta p_0(x) = 0$ and irrotationality of
  the mass flux $\nabla \times (\rho_0 v_0)(x) = 0$ whenever the separated Euler balance holds in
  a neighborhood of $x$ with $p_1(t) - v_1(t)^2 \ne 0$ and $\dot{v}_1(t) \ne 0$.
* `exists_harmonic_potential_of_wind_separable`, `harmonic_potential_mass_current`,
  `wind_separable_riccati_ode`: potential representation $\rho_0 v_0 = \nabla \varphi_0$,
  $p_0 = v_{00}\varphi_0$ ($v_{00} < 0$) and derivation of the temporal Riccati ODE
  $p_1(t) - v_1(t)^2 = -(1/v_{00})\dot{v}_1(t)$.
* `riccati_pressureless_blowup`: pressureless ($p_1 = 0$) inverse-time blow-up solution
  $v_1(t) = (|v_{00}|(t - t_0))^{-1} = -(|v_{00}|(t_0 - t))^{-1}$.
* `arcoth`, `arcoth_pos_of_one_lt`, `coth_arcoth`, `arcoth_coth`, `hasDerivAt_arcoth`,
  `riccati_const_pressure_integral`, `windRelaxationAmplitude`,
  `riccati_const_pressure_coth_solution`: inverse hyperbolic cotangent calculus, quadrature of
  the constant-pressure ($p_1 > 0$) Riccati ODE, and asymptotic relaxation of
  $v_1(t) = \sqrt{p_1}\coth(|v_{00}|\sqrt{p_1}(t - t_0) + \mathrm{arcoth}(v_{10}/\sqrt{p_1}))$
  toward $\sqrt{p_1}$ as $t \to +\infty$.
* `windBlowupCritTime`, `windBlowupAmplitude`, `riccati_quadratic_pressure_blowup`: finite-time
  blow-up at $t_{\mathrm{crit}} = t_0 + (v_{10}(p_{10} - 1)|v_{00}|)^{-1}$ for quadratic pressure
  closure $p_1(v_1) = p_{10} v_1^2$ with $p_{10} > 1$.
* `exists_nontrivial_separable_wind_relaxation`: concrete non-degenerate 3D harmonic stellar wind
  witness satisfying the stationary equilibrium, potential, and relaxation equations jointly.

## Source correspondence

* `ms.tex`, Section 4:
  - Eqs. (62)–(63): `IsStationaryWindEquilibrium`.
  - Eq. (64) and eq. (65) consequence: `wind_separable_continuity_eval`,
    `wind_separable_continuity`.
  - Eq. (66) and eq. (67) divergence/curl consequences:
    `wind_separable_euler_factorization`, `wind_separable_harmonic_and_curl_free`.
  - Eqs. (68)–(69): `exists_harmonic_potential_of_wind_separable`,
    `harmonic_potential_mass_current`, `wind_separable_riccati_ode`.
  - Unnumbered $p_1 = 0$ discussion (`ms.tex:1004-1007`): `riccati_pressureless_blowup`.
  - Eq. (70) quadrature, eqs. (71)–(73), and eq. (74) $C^2$ definition:
    `arcoth`, `riccati_const_pressure_integral`, `windRelaxationAmplitude`,
    `riccati_const_pressure_coth_solution`.
  - Eqs. (75)–(77) quadratic-pressure ODE, explicit $v_1(t)$, and $t_{\mathrm{crit}}$:
    `windBlowupCritTime`, `windBlowupAmplitude`, `riccati_quadratic_pressure_blowup`.

## Formalization Notes

In the unnumbered $p_1 = 0$ remark following the Riccati ODE in Section 4, the source writes
$v_1 \propto 1/(t_0 - t)$; fixing the proportionality constant to satisfy
$0 - v_1^2 = -(1/v_{00})\dot{v}_1$ with $v_{00} < 0$ yields
$v_1(t) = -(|v_{00}|(t_0 - t))^{-1} = (|v_{00}|(t - t_0))^{-1}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08416

open EuclideanSpace IncompressibleNavierStokes InnerProductSpace Set Filter TauCeti.PDE
open scoped ContDiff Gradient Laplacian RealInnerProductSpace Topology

/-! ### Private vector-calculus and scalar-derivative helpers -/

private lemma grad_apply_eq_fderiv_single (f : Vec3 → ℝ) (x : Vec3) (i : Fin 3) :
    ∇ f x i = fderiv ℝ f x (single i 1) := by
  have h : ∇ f x i = ⟪∇ f x, single i 1⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [h, inner_gradient_left]

private lemma fderiv_const_smul_at {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) (g : E → F) (x : E) :
    fderiv ℝ (fun y ↦ c • g y) x = c • fderiv ℝ g x :=
  congr_fun (fderiv_const_smul_field c (f := g)) x

private lemma deriv_smul_const_vec (f : ℝ → ℝ) (v : Vec3) (t : ℝ) :
    deriv (fun s ↦ f s • v) t = deriv f t • v := by
  by_cases hv : v = 0
  · subst hv; simp
  · by_cases hf : DifferentiableAt ℝ f t
    · exact (hf.hasDerivAt.smul_const v).deriv
    · have hfn_ndiff : ¬ DifferentiableAt ℝ (fun s ↦ f s • v) t := by
        intro hdiff
        have hproj : DifferentiableAt ℝ (fun s ↦ (‖v‖ ^ 2)⁻¹ * ⟪f s • v, v⟫_ℝ) t :=
          (hdiff.inner ℝ (differentiableAt_const v)).const_mul _
        have heq : (fun s ↦ (‖v‖ ^ 2)⁻¹ * ⟪f s • v, v⟫_ℝ) = f := funext fun s ↦ by
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq, mul_left_comm,
            inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)), mul_one]
        rw [heq] at hproj
        exact hf hproj
      rw [deriv_zero_of_not_differentiableAt hfn_ndiff, deriv_zero_of_not_differentiableAt hf,
        zero_smul]

private lemma pointwiseDiv_const_smul (c : ℝ) (w : Vec3 → Vec3) (x : Vec3) :
    pointwiseDiv (fun y ↦ c • w y) x = c * pointwiseDiv w x := by
  simp only [pointwiseDiv_apply, fderiv_const_smul_at]
  change LinearMap.trace ℝ Vec3 (c • (fderiv ℝ w x : Vec3 →ₗ[ℝ] Vec3)) =
    c * LinearMap.trace ℝ Vec3 (fderiv ℝ w x : Vec3 →ₗ[ℝ] Vec3)
  rw [map_smul, smul_eq_mul]

private lemma vecCurl_const_smul (c : ℝ) (w : Vec3 → Vec3) (x : Vec3) :
    vecCurl (fun y ↦ c • w y) x = c • vecCurl w x := by
  ext m
  simp only [vecCurl_apply, PiLp.smul_apply, smul_eq_mul, mul_sub]
  change (fderiv ℝ (fun y ↦ c • w y (curlIndexPair m).2) x) (single (curlIndexPair m).1 1) -
      (fderiv ℝ (fun y ↦ c • w y (curlIndexPair m).1) x) (single (curlIndexPair m).2 1) =
    c * (fderiv ℝ (fun y ↦ w y (curlIndexPair m).2) x) (single (curlIndexPair m).1 1) -
      c * (fderiv ℝ (fun y ↦ w y (curlIndexPair m).1) x) (single (curlIndexPair m).2 1)
  rw [fderiv_const_smul_at, fderiv_const_smul_at, FunLike.coe_smul,
    FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

private lemma pointwiseDiv_gradient_eq_laplacian {φ : Vec3 → ℝ} {x : Vec3}
    (hφ : ContDiffAt ℝ 2 φ x) :
    pointwiseDiv (∇ φ) x = Δ φ x := by
  let b := basisFun (Fin 3) ℝ
  have hb : ∀ i : Fin 3, b i = single i (1 : ℝ) := fun i ↦ by simp [b]
  have hf' : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdiff_grad : DifferentiableAt ℝ (∇ φ) x :=
    (hφ.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [pointwiseDiv_apply, LinearMap.trace_eq_matrix_trace ℝ b.toBasis,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hf']
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe, hb]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp : (fun y ↦ ∇ φ y i) = (proj (𝕜 := ℝ) i : Vec3 →L[ℝ] ℝ) ∘ (∇ φ) := rfl
  have hslice : fderiv ℝ (fun y ↦ ∇ φ y i) x (single i 1) =
      (fderiv ℝ (∇ φ) x (single i 1)) i := by
    rw [hcomp, fderiv_comp x (proj (𝕜 := ℝ) i : Vec3 →L[ℝ] ℝ).differentiableAt hdiff_grad,
      (proj (𝕜 := ℝ) i : Vec3 →L[ℝ] ℝ).fderiv]
    rfl
  have hfun : (fun y ↦ ∇ φ y i) = fun y ↦ fderiv ℝ φ y (single i 1) :=
    funext fun y ↦ grad_apply_eq_fderiv_single φ y i
  have hrepr : (b.toBasis.repr ((fderiv ℝ (∇ φ) x) (b.toBasis i))) i =
      ((fderiv ℝ (∇ φ) x) (single i 1)) i := by
    simp [b]
  rw [hrepr, ← hslice, hfun]

private lemma vecCurl_gradient_eq_zero {φ : Vec3 → ℝ} {x : Vec3} (hφ : ContDiffAt ℝ 2 φ x) :
    vecCurl (∇ φ) x = 0 := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  ext m
  rw [vecCurl_apply, PiLp.zero_apply]
  simp_rw [grad_apply_eq_fderiv_single]
  rw [fderiv_clm_apply hf' (differentiableAt_const _),
    fderiv_clm_apply hf' (differentiableAt_const _)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  rw [hφ.isSymmSndFDerivAt (by simp) (single (curlIndexPair m).2 1) (single (curlIndexPair m).1 1),
    sub_self]

/-! ### 1. Separable perturbations of stationary 3D stellar winds -/

/-- Stationary 3D hydrodynamic stellar wind equilibrium at $x \in \mathbb{R}^3$: the pressure
gradient balances self-convection $\nabla p_0(x) = -\rho_0(x)(v_0(x)\cdot\nabla)v_0(x)$ and the
mass flux $\rho_0 v_0$ is divergence-free at $x$. -/
@[expose] def IsStationaryWindEquilibrium (ρ₀ p₀ : Vec3 → ℝ) (v₀ : Vec3 → Vec3) (x : Vec3) : Prop :=
  ∇ p₀ x = -(ρ₀ x • directionalConvection v₀ v₀ x) ∧
    pointwiseDiv (fun y ↦ ρ₀ y • v₀ y) x = 0

/-- Definitional unfolding of `IsStationaryWindEquilibrium`. -/
lemma isStationaryWindEquilibrium_def (ρ₀ p₀ : Vec3 → ℝ) (v₀ : Vec3 → Vec3) (x : Vec3) :
    IsStationaryWindEquilibrium ρ₀ p₀ v₀ x =
      (∇ p₀ x = -(ρ₀ x • directionalConvection v₀ v₀ x) ∧
        pointwiseDiv (fun y ↦ ρ₀ y • v₀ y) x = 0) :=
  rfl

/-- Characterization of `IsStationaryWindEquilibrium` as stationary momentum balance together with
zero divergence of the mass flux. -/
@[grind =]
lemma isStationaryWindEquilibrium_iff {ρ₀ p₀ : Vec3 → ℝ} {v₀ : Vec3 → Vec3} {x : Vec3} :
    IsStationaryWindEquilibrium ρ₀ p₀ v₀ x ↔
      ∇ p₀ x = -(ρ₀ x • directionalConvection v₀ v₀ x) ∧
        pointwiseDiv (fun y ↦ ρ₀ y • v₀ y) x = 0 :=
  Iff.rfl

/-- Stationary momentum balance $\nabla p_0(x) = -\rho_0(x)(v_0(x)\cdot\nabla)v_0(x)$ extracted from
`IsStationaryWindEquilibrium`. -/
theorem IsStationaryWindEquilibrium.momentum_eq {ρ₀ p₀ : Vec3 → ℝ} {v₀ : Vec3 → Vec3} {x : Vec3}
    (h : IsStationaryWindEquilibrium ρ₀ p₀ v₀ x) :
    ∇ p₀ x = -(ρ₀ x • directionalConvection v₀ v₀ x) :=
  h.1

/-- Stationary mass conservation $\mathrm{div}(\rho_0 v_0)(x) = 0$ extracted from
`IsStationaryWindEquilibrium`. -/
theorem IsStationaryWindEquilibrium.continuity_eq {ρ₀ p₀ : Vec3 → ℝ} {v₀ : Vec3 → Vec3} {x : Vec3}
    (h : IsStationaryWindEquilibrium ρ₀ p₀ v₀ x) :
    pointwiseDiv (fun y ↦ ρ₀ y • v₀ y) x = 0 :=
  h.2

/-- Expansion of the time-dependent mass continuity left-hand side
$\partial_t(\rho_1(t)\rho_0(x)) + \mathrm{div}(\rho_1(t)\rho_0 \cdot v_1(t)v_0)(x)$ into
$\dot{\rho}_1(t)\rho_0(x) + \rho_1(t)v_1(t)\mathrm{div}(\rho_0 v_0)(x)$. -/
theorem wind_separable_continuity_eval (ρ₀ : Vec3 → ℝ) (v₀ : Vec3 → Vec3)
    (ρ₁ v₁ : ℝ → ℝ) (x : Vec3) (t : ℝ) :
    deriv (fun s ↦ ρ₁ s * ρ₀ x) t +
      pointwiseDiv (fun y ↦ (ρ₁ t * ρ₀ y) • (v₁ t • v₀ y)) x =
      deriv ρ₁ t * ρ₀ x + (ρ₁ t * v₁ t) * pointwiseDiv (fun y ↦ ρ₀ y • v₀ y) x := by
  have hflux : (fun y ↦ (ρ₁ t * ρ₀ y) • (v₁ t • v₀ y)) =
      fun y ↦ (ρ₁ t * v₁ t) • (ρ₀ y • v₀ y) := funext fun y ↦ by
    rw [smul_smul, smul_smul]
    congr 1
    ring
  rw [deriv_mul_const_field, hflux, pointwiseDiv_const_smul]

/-- **Separable continuity reduction.** Around a stationary wind equilibrium with nonvanishing
density $\rho_0(x) \ne 0$, a separable perturbation $(\rho_1(t)\rho_0(x), v_1(t)v_0(x))$ solves the
continuity equation at $(x, t)$ if and only if $\dot{\rho}_1(t) = 0$. -/
theorem wind_separable_continuity {ρ₀ p₀ : Vec3 → ℝ} {v₀ : Vec3 → Vec3} {x : Vec3}
    (heq : IsStationaryWindEquilibrium ρ₀ p₀ v₀ x) (hρ₀ : ρ₀ x ≠ 0)
    (ρ₁ v₁ : ℝ → ℝ) (t : ℝ) :
    deriv (fun s ↦ ρ₁ s * ρ₀ x) t +
      pointwiseDiv (fun y ↦ (ρ₁ t * ρ₀ y) • (v₁ t • v₀ y)) x = 0 ↔
      deriv ρ₁ t = 0 := by
  rw [wind_separable_continuity_eval, heq.continuity_eq, mul_zero, add_zero, mul_eq_zero,
    or_iff_left hρ₀]

/-- **Separable Euler equation factorization.** With $\rho_1(t) = 1$ around a stationary wind
equilibrium $(p_0, \rho_0, v_0)$, the time-dependent Euler momentum balance for
$p(t, y) = p_1(t) p_0(y)$ and $v(t, y) = v_1(t) v_0(y)$ simplifies to
$(p_1(t) - v_1(t)^2)\nabla p_0(x) = -(\rho_0(x)\dot{v}_1(t))v_0(x)$. -/
theorem wind_separable_euler_factorization {ρ₀ p₀ : Vec3 → ℝ} {v₀ : Vec3 → Vec3} {x : Vec3}
    (heq : IsStationaryWindEquilibrium ρ₀ p₀ v₀ x) (p₁ v₁ : ℝ → ℝ) (t : ℝ)
    (heuler : ∇ (fun y ↦ p₁ t * p₀ y) x =
      -((1 * ρ₀ x) • (deriv (fun s ↦ v₁ s • v₀ x) t +
        directionalConvection (fun y ↦ v₁ t • v₀ y) (fun y ↦ v₁ t • v₀ y) x))) :
    (p₁ t - (v₁ t) ^ 2) • ∇ p₀ x = -((ρ₀ x * deriv v₁ t) • v₀ x) := by
  have hgrad : ∇ (fun y ↦ p₁ t * p₀ y) x = p₁ t • ∇ p₀ x := by
    simpa [Pi.smul_def, smul_eq_mul] using
      TauCeti.gradient_const_smul (f := p₀) (x := x) (p₁ t)
  have hdt : deriv (fun s ↦ v₁ s • v₀ x) t = deriv v₁ t • v₀ x :=
    deriv_smul_const_vec v₁ (v₀ x) t
  have hconv : directionalConvection (fun y ↦ v₁ t • v₀ y) (fun y ↦ v₁ t • v₀ y) x =
      (v₁ t) ^ 2 • directionalConvection v₀ v₀ x := by
    rw [directionalConvection_apply, directionalConvection_apply, fderiv_const_smul_at]
    simp only [smul_apply, map_smul, smul_smul]
    congr 1
    ring
  rw [hgrad, hdt, hconv, one_mul, smul_add, neg_add, smul_smul, smul_smul] at heuler
  have hconv_eq : -((ρ₀ x * (v₁ t) ^ 2) • directionalConvection v₀ v₀ x) =
      (v₁ t) ^ 2 • ∇ p₀ x := by
    rw [heq.momentum_eq, smul_neg]
    congr 1
    rw [smul_smul]
    congr 1
    ring
  rw [hconv_eq] at heuler
  rw [sub_smul]
  calc p₁ t • ∇ p₀ x - (v₁ t) ^ 2 • ∇ p₀ x
      = (-((ρ₀ x * deriv v₁ t) • v₀ x) + (v₁ t) ^ 2 • ∇ p₀ x) - (v₁ t) ^ 2 • ∇ p₀ x := by
        rw [heuler]
    _ = -((ρ₀ x * deriv v₁ t) • v₀ x) := add_sub_cancel_right _ _

/-- **Harmonic pressure and curl-free mass flux.** If $p_0$ is $C^2$ at $x$, the separated Euler
relation $(p_1(t) - v_1(t)^2)\nabla p_0(y) = -(\rho_0(y)\dot{v}_1(t))v_0(y)$ holds in a
neighborhood of $x$, $\mathrm{div}(\rho_0 v_0)(x) = 0$, $p_1(t) - v_1(t)^2 \ne 0$, and
$\dot{v}_1(t) \ne 0$, then $\Delta p_0(x) = 0$ and $\nabla \times (\rho_0 v_0)(x) = 0$. -/
theorem wind_separable_harmonic_and_curl_free {ρ₀ p₀ : Vec3 → ℝ} {v₀ : Vec3 → Vec3} {x : Vec3}
    (hp₀ : ContDiffAt ℝ 2 p₀ x) {p₁ v₁ : ℝ → ℝ} {t : ℝ}
    (heuler_nhd : ∀ᶠ y in 𝓝 x,
      (p₁ t - (v₁ t) ^ 2) • ∇ p₀ y = -((ρ₀ y * deriv v₁ t) • v₀ y))
    (hdiv : pointwiseDiv (fun y ↦ ρ₀ y • v₀ y) x = 0)
    (hpv : p₁ t - (v₁ t) ^ 2 ≠ 0) (hdv : deriv v₁ t ≠ 0) :
    Δ p₀ x = 0 ∧ vecCurl (fun y ↦ ρ₀ y • v₀ y) x = 0 := by
  let c₁ : ℝ := p₁ t - (v₁ t) ^ 2
  let c₂ : ℝ := deriv v₁ t
  let J : Vec3 → Vec3 := fun y ↦ ρ₀ y • v₀ y
  have hev : (fun y ↦ c₁ • ∇ p₀ y) =ᶠ[𝓝 x] fun y ↦ (-c₂) • J y :=
    heuler_nhd.mono fun y hy ↦ by
      dsimp only [c₁, c₂, J]
      rw [hy, neg_smul, smul_smul, mul_comm]
  refine ⟨?_, ?_⟩
  · have hdiv_eq : pointwiseDiv (fun y ↦ c₁ • ∇ p₀ y) x = pointwiseDiv (fun y ↦ (-c₂) • J y) x := by
      simp only [pointwiseDiv_apply, hev.fderiv_eq]
    rw [pointwiseDiv_const_smul, pointwiseDiv_const_smul, hdiv, mul_zero,
      pointwiseDiv_gradient_eq_laplacian hp₀, mul_eq_zero] at hdiv_eq
    exact hdiv_eq.resolve_left hpv
  · have hcurl_eq : vecCurl (fun y ↦ c₁ • ∇ p₀ y) x = vecCurl (fun y ↦ (-c₂) • J y) x := by
      ext m
      have hc2 : (fun y ↦ (c₁ • ∇ p₀ y) (curlIndexPair m).2) =ᶠ[𝓝 x]
          fun y ↦ ((-c₂) • J y) (curlIndexPair m).2 :=
        hev.mono fun y hy ↦ congr_arg (fun w : Vec3 ↦ w (curlIndexPair m).2) hy
      have hc1 : (fun y ↦ (c₁ • ∇ p₀ y) (curlIndexPair m).1) =ᶠ[𝓝 x]
          fun y ↦ ((-c₂) • J y) (curlIndexPair m).1 :=
        hev.mono fun y hy ↦ congr_arg (fun w : Vec3 ↦ w (curlIndexPair m).1) hy
      simp only [vecCurl_apply, hc1.fderiv_eq, hc2.fderiv_eq]
    rw [vecCurl_const_smul, vecCurl_const_smul, vecCurl_gradient_eq_zero hp₀, smul_zero,
      eq_comm, smul_eq_zero] at hcurl_eq
    exact hcurl_eq.resolve_left (neg_ne_zero.mpr hdv)

/-- **Existence of a harmonic velocity-flux potential from the separated Euler equation**
(Section 4, eq. (68), `ms.tex:985-989`).
If $p_0$ is $C^2$ at $x$, the separated Euler balance
$(p_1(t) - v_1(t)^2)\nabla p_0(y) = -(\rho_0(y)\dot{v}_1(t))v_0(y)$ holds in a neighborhood of
$x$ with $\mathrm{div}(\rho_0 v_0)(x) = 0$, $p_1(t) - v_1(t)^2 \ne 0$, and
$\dot{v}_1(t) \ne 0$, then there exist a harmonic potential $\varphi_0$ ($\Delta \varphi_0(x) = 0$)
and a nonzero constant $v_{00}$ such that $p_0 = v_{00}\varphi_0$ and
$v_{00}\nabla \varphi_0 = v_{00}\rho_0 v_0 = \nabla p_0$ near $x$. -/
theorem exists_harmonic_potential_of_wind_separable {ρ₀ p₀ : Vec3 → ℝ} {v₀ : Vec3 → Vec3}
    {p₁ v₁ : ℝ → ℝ} {t : ℝ} {x : Vec3}
    (hp₀ : ContDiffAt ℝ 2 p₀ x)
    (heuler_nhd : ∀ᶠ y in 𝓝 x,
      (p₁ t - (v₁ t) ^ 2) • ∇ p₀ y = -((ρ₀ y * deriv v₁ t) • v₀ y))
    (hdiv : pointwiseDiv (fun y ↦ ρ₀ y • v₀ y) x = 0)
    (hpv : p₁ t - (v₁ t) ^ 2 ≠ 0) (hdv : deriv v₁ t ≠ 0) :
    ∃ (φ₀ : Vec3 → ℝ) (v₀₀ : ℝ),
      v₀₀ ≠ 0 ∧
      ContDiffAt ℝ 2 φ₀ x ∧
      Δ φ₀ x = 0 ∧
      (∀ y : Vec3, p₀ y = v₀₀ * φ₀ y) ∧
      (∀ᶠ y in 𝓝 x, v₀₀ • ∇ φ₀ y = v₀₀ • (ρ₀ y • v₀ y) ∧
        v₀₀ • (ρ₀ y • v₀ y) = ∇ p₀ y) ∧
      (∀ᶠ y in 𝓝 x, ρ₀ y • v₀ y = ∇ φ₀ y) := by
  have hharm_p := (wind_separable_harmonic_and_curl_free hp₀ heuler_nhd hdiv hpv hdv).1
  let v₀₀ : ℝ := -(deriv v₁ t / (p₁ t - (v₁ t) ^ 2))
  let φ₀ : Vec3 → ℝ := fun y ↦ v₀₀⁻¹ * p₀ y
  have hv₀₀_ne : v₀₀ ≠ 0 := neg_ne_zero.mpr (div_ne_zero hdv hpv)
  have hφ₀_cd : ContDiffAt ℝ 2 φ₀ x := contDiffAt_const.mul hp₀
  have hφ₀_lap : Δ φ₀ x = 0 := by
    change Δ (v₀₀⁻¹ • p₀) x = 0
    have hf1 : fderiv ℝ (v₀₀⁻¹ • p₀) = fun y ↦ v₀₀⁻¹ • fderiv ℝ p₀ y :=
      funext fun y ↦ fderiv_const_smul_at v₀₀⁻¹ p₀ y
    rw [TauCeti.laplacian_eq_traceL, hf1, fderiv_const_smul_at, map_smul,
      ← TauCeti.laplacian_eq_traceL, hharm_p, smul_zero]
  have hp₀_eq : ∀ y : Vec3, p₀ y = v₀₀ * φ₀ y := fun y ↦ by
    dsimp only [φ₀]
    field_simp [hv₀₀_ne]
  have hgrad_φ : ∀ y : Vec3, ∇ φ₀ y = v₀₀⁻¹ • ∇ p₀ y := fun y ↦ by
    change ∇ (v₀₀⁻¹ • p₀) y = _
    simpa [Pi.smul_def, smul_eq_mul] using
      TauCeti.gradient_const_smul (f := p₀) (x := y) v₀₀⁻¹
  have heq_nhd : ∀ᶠ y in 𝓝 x, v₀₀ • (ρ₀ y • v₀ y) = ∇ p₀ y := by
    refine heuler_nhd.mono fun y hy ↦ ?_
    have hrhs : -((ρ₀ y * deriv v₁ t) • v₀ y) =
        (-(ρ₀ y * deriv v₁ t)) • v₀ y := (neg_smul _ _).symm
    have hdiv_smul : ∇ p₀ y = (p₁ t - (v₁ t) ^ 2)⁻¹ • (-((ρ₀ y * deriv v₁ t) • v₀ y)) := by
      rw [← hy, smul_smul, inv_mul_cancel₀ hpv, one_smul]
    rw [smul_smul, hdiv_smul, hrhs, smul_smul]
    congr 1
    dsimp only [v₀₀]
    ring
  refine ⟨φ₀, v₀₀, hv₀₀_ne, hφ₀_cd, hφ₀_lap, hp₀_eq, ?_, ?_⟩
  · refine heq_nhd.mono fun y hy ↦ ?_
    have hvg : v₀₀ • ∇ φ₀ y = ∇ p₀ y := by
      rw [hgrad_φ y, smul_smul, mul_inv_cancel₀ hv₀₀_ne, one_smul]
    exact ⟨hvg.trans hy.symm, hy⟩
  · refine heq_nhd.mono fun y hy ↦ ?_
    calc ρ₀ y • v₀ y = v₀₀⁻¹ • (v₀₀ • (ρ₀ y • v₀ y)) := by
          rw [smul_smul, inv_mul_cancel₀ hv₀₀_ne, one_smul]
      _ = v₀₀⁻¹ • ∇ p₀ y := by rw [hy]
      _ = ∇ φ₀ y := (hgrad_φ y).symm

/-- **Harmonic potential mass-current identities.** If $\rho_0 v_0 = \nabla \varphi_0$ and
$p_0 = v_{00}\varphi_0$ with $\varphi_0$ of class $C^2$ at $x$ and harmonic
($\Delta \varphi_0(x) = 0$), then $\mathrm{div}(\rho_0 v_0)(x) = 0$, $\Delta p_0(x) = 0$, and
$\nabla \times (\rho_0 v_0)(x) = 0$. -/
theorem harmonic_potential_mass_current {ρ₀ p₀ φ₀ : Vec3 → ℝ} {v₀ : Vec3 → Vec3}
    {v₀₀ : ℝ} {x : Vec3} (hφ₀ : ContDiffAt ℝ 2 φ₀ x)
    (hcurr : ∀ y, ρ₀ y • v₀ y = ∇ φ₀ y) (hp₀ : ∀ y, p₀ y = v₀₀ * φ₀ y)
    (hharm : Δ φ₀ x = 0) :
    pointwiseDiv (fun y ↦ ρ₀ y • v₀ y) x = 0 ∧ Δ p₀ x = 0 ∧
      vecCurl (fun y ↦ ρ₀ y • v₀ y) x = 0 := by
  have hflux_fn : (fun y ↦ ρ₀ y • v₀ y) = ∇ φ₀ := funext hcurr
  have hp₀_fn : p₀ = fun y ↦ v₀₀ • φ₀ y := funext hp₀
  refine ⟨?_, ?_, ?_⟩
  · rw [hflux_fn, pointwiseDiv_gradient_eq_laplacian hφ₀, hharm]
  · rw [hp₀_fn, TauCeti.laplacian_eq_traceL]
    have hf1 : fderiv ℝ (fun y ↦ v₀₀ • φ₀ y) = fun y ↦ v₀₀ • fderiv ℝ φ₀ y :=
      funext fun y ↦ fderiv_const_smul_at v₀₀ φ₀ y
    rw [hf1, fderiv_const_smul_at, map_smul, ← TauCeti.laplacian_eq_traceL, hharm, smul_zero]
  · rw [hflux_fn, vecCurl_gradient_eq_zero hφ₀]

/-- **Temporal Riccati ODE reduction.** When $\rho_0(x) v_0(x) = \nabla \varphi_0(x)$,
$p_0 = v_{00} \varphi_0$ with $v_{00} < 0$, and $\nabla \varphi_0(x) \ne 0$, the separated Euler
equation $(p_1(t) - v_1(t)^2)\nabla p_0(x) = -(\rho_0(x)\dot{v}_1(t))v_0(x)$ reduces to the
scalar Riccati ODE $p_1(t) - v_1(t)^2 = -(1/v_{00})\dot{v}_1(t) = |v_{00}|^{-1}\dot{v}_1(t)$. -/
theorem wind_separable_riccati_ode {ρ₀ p₀ φ₀ : Vec3 → ℝ} {v₀ : Vec3 → Vec3}
    {v₀₀ : ℝ} {x : Vec3} (hcurr : ρ₀ x • v₀ x = ∇ φ₀ x)
    (hp₀ : ∀ y, p₀ y = v₀₀ * φ₀ y) (hv₀₀ : v₀₀ < 0) (hgrad : ∇ φ₀ x ≠ 0)
    (p₁ v₁ : ℝ → ℝ) (t : ℝ)
    (heuler : (p₁ t - (v₁ t) ^ 2) • ∇ p₀ x = -((ρ₀ x * deriv v₁ t) • v₀ x)) :
    p₁ t - (v₁ t) ^ 2 = -(1 / v₀₀) * deriv v₁ t ∧ -(1 / v₀₀) = (|v₀₀|)⁻¹ := by
  have hp₀_fn : p₀ = v₀₀ • φ₀ := funext hp₀
  have hgp₀ : ∇ p₀ x = v₀₀ • ∇ φ₀ x := by
    rw [hp₀_fn]
    simpa [Pi.smul_def, smul_eq_mul] using
      TauCeti.gradient_const_smul (f := φ₀) (x := x) v₀₀
  rw [hgp₀, smul_smul] at heuler
  have hrhs : -((ρ₀ x * deriv v₁ t) • v₀ x) = (-deriv v₁ t) • ∇ φ₀ x := by
    rw [← hcurr, neg_smul, smul_smul, mul_comm]
  rw [hrhs] at heuler
  have hscalar : (p₁ t - (v₁ t) ^ 2) * v₀₀ = -deriv v₁ t :=
    smul_left_injective ℝ hgrad heuler
  have habs : -(1 / v₀₀) = (|v₀₀|)⁻¹ := by
    rw [abs_of_neg hv₀₀, one_div, neg_inv]
  refine ⟨?_, habs⟩
  have hdiv : p₁ t - (v₁ t) ^ 2 = (-deriv v₁ t) / v₀₀ :=
    (eq_div_iff hv₀₀.ne).mpr hscalar
  rw [hdiv]
  ring

/-! ### 2. Exact analytical solutions of the Riccati ODE -/

/-- **Pressureless ($p_1 = 0$) blow-up solution.** For $v_{00} < 0$, the inverse-time velocity
amplitude $v_1(t) = (|v_{00}|(t - t_0))^{-1} = -(|v_{00}|(t_0 - t))^{-1}$ solves the
force-free Riccati ODE $0 - v_1(t)^2 = -(1/v_{00})\dot{v}_1(t)$ for all $t \ne t_0$ and blows up
as $t \to t_0^-$ (and $t \to t_0^+$). -/
theorem riccati_pressureless_blowup {v₀₀ : ℝ} (hv₀₀ : v₀₀ < 0) (t₀ : ℝ) :
    let v₁ : ℝ → ℝ := fun t ↦ (|v₀₀| * (t - t₀))⁻¹
    (∀ t, t ≠ t₀ → 0 - (v₁ t) ^ 2 = -(1 / v₀₀) * deriv v₁ t) ∧
      Filter.Tendsto v₁ (nhdsWithin t₀ (Set.Iio t₀)) Filter.atBot ∧
      Filter.Tendsto (fun t ↦ |v₁ t|) (nhdsWithin t₀ (Set.Iio t₀)) Filter.atTop ∧
      Filter.Tendsto v₁ (nhdsWithin t₀ (Set.Ioi t₀)) Filter.atTop := by
  intro v₁
  have habs_pos : 0 < |v₀₀| := abs_pos.mpr hv₀₀.ne
  have hcoeff : -(1 / v₀₀) = (|v₀₀|)⁻¹ := by
    rw [abs_of_neg hv₀₀, one_div, neg_inv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have hsub_ne : t - t₀ ≠ 0 := sub_ne_zero.mpr ht
    have hden_ne : |v₀₀| * (t - t₀) ≠ 0 := mul_ne_zero habs_pos.ne' hsub_ne
    have hden_deriv : HasDerivAt (fun s ↦ |v₀₀| * (s - t₀)) |v₀₀| t := by
      simpa using ((hasDerivAt_id' t).sub_const t₀).const_mul |v₀₀|
    have hv_deriv : HasDerivAt v₁ (-|v₀₀| / (|v₀₀| * (t - t₀)) ^ 2) t :=
      hden_deriv.inv hden_ne
    rw [hv_deriv.deriv, hcoeff]
    dsimp only [v₁]
    field_simp [habs_pos.ne', hsub_ne]
    ring
  · have hlin : Filter.Tendsto (fun t ↦ |v₀₀| * (t - t₀))
        (nhdsWithin t₀ (Set.Iio t₀)) (nhdsWithin 0 (Set.Iio 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun t ↦ |v₀₀| * (t - t₀)) t₀ :=
          continuousAt_const.mul (continuousAt_id.sub continuousAt_const)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_neg_of_pos_of_neg habs_pos (sub_neg.mpr ht)
    exact tendsto_inv_nhdsLT_zero.comp hlin
  · have hlin_abs : Filter.Tendsto (fun t ↦ |v₀₀| * |t - t₀|)
        (nhdsWithin t₀ (Set.Iio t₀)) (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun t ↦ |v₀₀| * |t - t₀|) t₀ :=
          continuousAt_const.mul (continuousAt_id.sub continuousAt_const).abs
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos habs_pos (abs_pos.mpr (sub_ne_zero.mpr (ne_of_lt ht)))
    have hlim := tendsto_inv_nhdsGT_zero.comp hlin_abs
    refine hlim.congr fun t ↦ ?_
    dsimp only [Function.comp_apply, v₁]
    rw [abs_inv, abs_mul, abs_of_pos habs_pos]
  · have hlin : Filter.Tendsto (fun t ↦ |v₀₀| * (t - t₀))
        (nhdsWithin t₀ (Set.Ioi t₀)) (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun t ↦ |v₀₀| * (t - t₀)) t₀ :=
          continuousAt_const.mul (continuousAt_id.sub continuousAt_const)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos habs_pos (sub_pos.mpr ht)
    exact tendsto_inv_nhdsGT_zero.comp hlin

/-- Real inverse hyperbolic cotangent $\mathrm{arcoth}(y) = \frac{1}{2}\ln\frac{y+1}{y-1}$. -/
@[expose] def arcoth (y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((y + 1) / (y - 1))

/-- Definitional unfolding of `arcoth`. -/
lemma arcoth_def (y : ℝ) : arcoth y = (1 / 2 : ℝ) * Real.log ((y + 1) / (y - 1)) :=
  rfl

/-- Strict positivity `0 < arcoth y` for `1 < y`. -/
theorem arcoth_pos_of_one_lt {y : ℝ} (hy : 1 < y) : 0 < arcoth y := by
  rw [arcoth_def]
  have hgt : 1 < (y + 1) / (y - 1) := by
    rw [one_lt_div (by linarith)]
    linarith
  exact mul_pos (by norm_num) (Real.log_pos hgt)

/-- Right inverse identity `Real.coth (arcoth y) = y` for `1 < y`. -/
theorem coth_arcoth {y : ℝ} (hy : 1 < y) : Real.coth (arcoth y) = y := by
  let u : ℝ := arcoth y
  have hexp_ne : Real.exp u ≠ 0 := Real.exp_ne_zero u
  have hexp2 : Real.exp u * Real.exp u = (y + 1) / (y - 1) := by
    have h2u : u + u = Real.log ((y + 1) / (y - 1)) := by
      dsimp only [u, arcoth]
      ring
    rw [← Real.exp_add, h2u, Real.exp_log (div_pos (by linarith) (by linarith))]
  have hexp_neg : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq]
  have hy1 : y - 1 ≠ 0 := by linarith
  calc ((Real.exp u + Real.exp (-u)) / 2) / ((Real.exp u - Real.exp (-u)) / 2)
      = (Real.exp u * Real.exp u + Real.exp u * Real.exp (-u)) /
          (Real.exp u * Real.exp u - Real.exp u * Real.exp (-u)) := by
        field_simp [hexp_ne]
    _ = ((y + 1) / (y - 1) + 1) / ((y + 1) / (y - 1) - 1) := by
        rw [hexp2, hexp_neg]
    _ = y := by
        field_simp [hy1]
        ring

/-- Left inverse identity `arcoth (Real.coth x) = x` for `0 < x`. -/
theorem arcoth_coth {x : ℝ} (hx : 0 < x) : arcoth (Real.coth x) = x := by
  have hsh_ne : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx.ne'
  have hexp_neg_ne : Real.exp (-x) ≠ 0 := Real.exp_ne_zero (-x)
  have hquot : (Real.coth x + 1) / (Real.coth x - 1) = Real.exp (2 * x) := by
    rw [Real.coth_def]
    have h1 : Real.cosh x / Real.sinh x + 1 = Real.exp x / Real.sinh x := by
      rw [div_add_one hsh_ne, Real.cosh_add_sinh]
    have h2 : Real.cosh x / Real.sinh x - 1 = Real.exp (-x) / Real.sinh x := by
      rw [div_sub_one hsh_ne, Real.cosh_sub_sinh]
    rw [h1, h2, div_div_div_cancel_right₀ hsh_ne, div_eq_iff hexp_neg_ne, ← Real.exp_add]
    congr 1
    ring
  rw [arcoth_def, hquot, Real.log_exp]
  ring

/-- Derivative `HasDerivAt arcoth ((1 - y ^ 2)⁻¹) y` for `1 < y`. -/
theorem hasDerivAt_arcoth {y : ℝ} (hy : 1 < y) : HasDerivAt arcoth ((1 - y ^ 2)⁻¹) y := by
  have hy1 : y - 1 ≠ 0 := by linarith
  have hy2 : y + 1 ≠ 0 := by linarith
  have hy_sq : 1 - y ^ 2 ≠ 0 := by nlinarith
  have hq_ne : (y + 1) / (y - 1) ≠ 0 := div_ne_zero hy2 hy1
  have hq : HasDerivAt (fun z : ℝ ↦ (z + 1) / (z - 1))
      ((1 * (y - 1) - (y + 1) * 1) / (y - 1) ^ 2) y :=
    ((hasDerivAt_id' y).add_const 1).div ((hasDerivAt_id' y).sub_const 1) hy1
  have hlog := (Real.hasDerivAt_log hq_ne).comp y hq
  have hfull : HasDerivAt arcoth
      ((1 / 2 : ℝ) * (((y + 1) / (y - 1))⁻¹ *
        ((1 * (y - 1) - (y + 1) * 1) / (y - 1) ^ 2))) y :=
    hlog.const_mul (1 / 2 : ℝ)
  refine hfull.congr_deriv ?_
  field_simp [hy1, hy2, hy_sq]
  ring

/-- **Constant-pressure Riccati quadrature.** For constant $p_1 > 0$, $v_{00} < 0$, and a
differentiable solution $v_1$ on $[t_0, t]$ satisfying $v_1(s) > \sqrt{p_1}$ and
$p_1 - v_1(s)^2 = -(1/v_{00})\dot{v}_1(s)$ on $[t_0, t]$, separating variables yields
$|v_{00}|\sqrt{p_1}(t - t_0) = \frac{1}{2}\left(\ln\frac{v_1(t)+\sqrt{p_1}}{v_1(t)-\sqrt{p_1}} -
\ln\frac{v_1(t_0)+\sqrt{p_1}}{v_1(t_0)-\sqrt{p_1}}\right)$. -/
theorem riccati_const_pressure_integral {p₁ v₀₀ t₀ t : ℝ} {v₁ : ℝ → ℝ}
    (hp₁ : 0 < p₁) (hv₀₀ : v₀₀ < 0) (ht : t₀ ≤ t)
    (hv₁_diff : ∀ s ∈ Set.Icc t₀ t, DifferentiableAt ℝ v₁ s)
    (hv₁_gt : ∀ s ∈ Set.Icc t₀ t, Real.sqrt p₁ < v₁ s)
    (hode : ∀ s ∈ Set.Icc t₀ t, p₁ - (v₁ s) ^ 2 = -(1 / v₀₀) * deriv v₁ s) :
    |v₀₀| * Real.sqrt p₁ * (t - t₀) =
      (1 / 2 : ℝ) * (Real.log ((v₁ t + Real.sqrt p₁) / (v₁ t - Real.sqrt p₁)) -
        Real.log ((v₁ t₀ + Real.sqrt p₁) / (v₁ t₀ - Real.sqrt p₁))) := by
  have hsq_pos : 0 < Real.sqrt p₁ := Real.sqrt_pos.mpr hp₁
  have hsq_sq : (Real.sqrt p₁) ^ 2 = p₁ := Real.sq_sqrt hp₁.le
  have habs_pos : 0 < |v₀₀| := abs_pos.mpr hv₀₀.ne
  have hcoeff : -(1 / v₀₀) = (|v₀₀|)⁻¹ := by
    rw [abs_of_neg hv₀₀, one_div, neg_inv]
  let F : ℝ → ℝ := fun s ↦ arcoth (v₁ s / Real.sqrt p₁)
  have hF_deriv : ∀ s ∈ Set.uIcc t₀ t, HasDerivAt F (|v₀₀| * Real.sqrt p₁) s := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    have hgt1 : 1 < v₁ s / Real.sqrt p₁ := (one_lt_div hsq_pos).mpr (hv₁_gt s hs)
    have hq_deriv : HasDerivAt (fun r ↦ v₁ r / Real.sqrt p₁) (deriv v₁ s / Real.sqrt p₁) s :=
      (hv₁_diff s hs).hasDerivAt.div_const (Real.sqrt p₁)
    have hcomp := (hasDerivAt_arcoth hgt1).comp s hq_deriv
    have hode_s : p₁ - (v₁ s) ^ 2 = (|v₀₀|)⁻¹ * deriv v₁ s := by
      rw [← hcoeff]
      exact hode s hs
    have hpv_lt : p₁ - (v₁ s) ^ 2 < 0 := by
      have hsq_lt : (Real.sqrt p₁) ^ 2 < (v₁ s) ^ 2 := by
        nlinarith [hv₁_gt s hs]
      linarith
    have hdv_ne : deriv v₁ s ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hode_s
      linarith
    refine hcomp.congr_deriv ?_
    have h1m : 1 - (v₁ s / Real.sqrt p₁) ^ 2 = (p₁ - (v₁ s) ^ 2) / p₁ := by
      rw [div_pow, hsq_sq]
      field_simp [hp₁.ne']
    rw [h1m, inv_div, hode_s]
    have h_alg : p₁ / ((|v₀₀|)⁻¹ * deriv v₁ s) * (deriv v₁ s / Real.sqrt p₁) =
        |v₀₀| * (p₁ / Real.sqrt p₁) := by
      field_simp [habs_pos.ne', hdv_ne, hsq_pos.ne']
    rw [h_alg]
    congr 1
    rw [div_eq_iff hsq_pos.ne']
    exact (Real.mul_self_sqrt hp₁.le).symm
  have hint : (∫ _ in t₀..t, |v₀₀| * Real.sqrt p₁) = F t - F t₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv intervalIntegrable_const
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - t₀)] at hint
  have hlog_rewrite : ∀ s, arcoth (v₁ s / Real.sqrt p₁) =
      (1 / 2 : ℝ) * Real.log ((v₁ s + Real.sqrt p₁) / (v₁ s - Real.sqrt p₁)) := fun s ↦ by
    rw [arcoth_def]
    congr 2
    field_simp [hsq_pos.ne']
  rw [hint]
  dsimp only [F]
  rw [hlog_rewrite t, hlog_rewrite t₀, mul_sub]

/-- Analytical relaxation amplitude
$v_1(t) = \sqrt{p_1}\coth(|v_{00}|\sqrt{p_1}(t - t_0) + \mathrm{arcoth}(v_{10}/\sqrt{p_1}))$
for the constant-pressure ($p_1 > 0$) Riccati ODE. -/
@[expose] def windRelaxationAmplitude (v₀₀ p₁ v₁₀ t₀ t : ℝ) : ℝ :=
  Real.sqrt p₁ * Real.coth (|v₀₀| * Real.sqrt p₁ * (t - t₀) + arcoth (v₁₀ / Real.sqrt p₁))

/-- Definitional unfolding of `windRelaxationAmplitude`. -/
lemma windRelaxationAmplitude_def (v₀₀ p₁ v₁₀ t₀ t : ℝ) :
    windRelaxationAmplitude v₀₀ p₁ v₁₀ t₀ t =
      Real.sqrt p₁ * Real.coth (|v₀₀| * Real.sqrt p₁ * (t - t₀) + arcoth (v₁₀ / Real.sqrt p₁)) :=
  rfl

/-- **Asymptotic relaxation of constant-pressure wind perturbations.** For $p_1 > 0$, $v_{00} < 0$,
and initial amplitude $v_{10} > \sqrt{p_1}$, the amplitude `windRelaxationAmplitude` satisfies the
initial condition $v_1(t_0) = v_{10}$, remains strictly above $\sqrt{p_1}$ for all $t \ge t_0$,
solves the Riccati ODE $\dot{v}_1(t) = |v_{00}|(p_1 - v_1(t)^2)$, and relaxes asymptotically to
$\sqrt{p_1}$ as $t \to +\infty$. -/
theorem riccati_const_pressure_coth_solution {p₁ v₀₀ v₁₀ t₀ : ℝ}
    (hp₁ : 0 < p₁) (hv₀₀ : v₀₀ < 0) (hv₁₀ : Real.sqrt p₁ < v₁₀) :
    (windRelaxationAmplitude v₀₀ p₁ v₁₀ t₀ t₀ = v₁₀) ∧
      (∀ t, t₀ ≤ t → Real.sqrt p₁ < windRelaxationAmplitude v₀₀ p₁ v₁₀ t₀ t) ∧
      (∀ t, t₀ ≤ t →
        HasDerivAt (windRelaxationAmplitude v₀₀ p₁ v₁₀ t₀)
          (|v₀₀| * (p₁ - (windRelaxationAmplitude v₀₀ p₁ v₁₀ t₀ t) ^ 2)) t) ∧
      Filter.Tendsto (windRelaxationAmplitude v₀₀ p₁ v₁₀ t₀)
        Filter.atTop (nhds (Real.sqrt p₁)) := by
  have hsq_pos : 0 < Real.sqrt p₁ := Real.sqrt_pos.mpr hp₁
  have hsq_sq : (Real.sqrt p₁) ^ 2 = p₁ := Real.sq_sqrt hp₁.le
  have habs_pos : 0 < |v₀₀| := abs_pos.mpr hv₀₀.ne
  have hratio_gt : 1 < v₁₀ / Real.sqrt p₁ := (one_lt_div hsq_pos).mpr hv₁₀
  have harc_pos : 0 < arcoth (v₁₀ / Real.sqrt p₁) := arcoth_pos_of_one_lt hratio_gt
  let θ : ℝ → ℝ := fun t ↦ |v₀₀| * Real.sqrt p₁ * (t - t₀) + arcoth (v₁₀ / Real.sqrt p₁)
  have hθ_pos : ∀ t, t₀ ≤ t → 0 < θ t := fun t ht ↦ by
    dsimp only [θ]
    have h1 : 0 ≤ |v₀₀| * Real.sqrt p₁ * (t - t₀) :=
      mul_nonneg (mul_nonneg habs_pos.le hsq_pos.le) (sub_nonneg.mpr ht)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [windRelaxationAmplitude]
    rw [sub_self, mul_zero, zero_add, coth_arcoth hratio_gt, mul_div_cancel₀ _ hsq_pos.ne']
  · intro t ht
    have hcoth_gt : 1 < Real.coth (θ t) := Real.one_lt_coth_of_pos (hθ_pos t ht)
    dsimp only [windRelaxationAmplitude]
    nlinarith
  · intro t ht
    have hθ_ne : θ t ≠ 0 := (hθ_pos t ht).ne'
    have hθ_deriv : HasDerivAt θ (|v₀₀| * Real.sqrt p₁) t := by
      dsimp only [θ]
      simpa using (((hasDerivAt_id' t).sub_const t₀).const_mul (|v₀₀| * Real.sqrt p₁)).add_const
        (arcoth (v₁₀ / Real.sqrt p₁))
    have hcoth_deriv : HasDerivAt (fun s ↦ Real.coth (θ s))
        ((-1 / Real.sinh (θ t) ^ 2) * (|v₀₀| * Real.sqrt p₁)) t :=
      (Real.hasDerivAt_coth hθ_ne).comp t hθ_deriv
    have hfull : HasDerivAt (windRelaxationAmplitude v₀₀ p₁ v₁₀ t₀)
        (Real.sqrt p₁ * ((-1 / Real.sinh (θ t) ^ 2) * (|v₀₀| * Real.sqrt p₁))) t :=
      hcoth_deriv.const_mul (Real.sqrt p₁)
    have hpyth := Real.coth_sq_sub_one hθ_ne
    refine hfull.congr_deriv ?_
    have h_inv_sinh : -1 / Real.sinh (θ t) ^ 2 = 1 - Real.coth (θ t) ^ 2 := by
      have h1 : -1 / Real.sinh (θ t) ^ 2 = -(1 / Real.sinh (θ t) ^ 2) := neg_div _ _
      rw [h1, ← hpyth]
      ring
    rw [h_inv_sinh]
    change Real.sqrt p₁ * ((1 - Real.coth (θ t) ^ 2) * (|v₀₀| * Real.sqrt p₁)) =
      |v₀₀| * (p₁ - (Real.sqrt p₁ * Real.coth (θ t)) ^ 2)
    ring_nf
    rw [Real.sq_sqrt hp₁.le]
    ring
  · have hθ_top : Filter.Tendsto θ Filter.atTop Filter.atTop := by
      have hsub : Filter.Tendsto (fun t ↦ t - t₀) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop (-t₀) Filter.tendsto_id
      have hmul : Filter.Tendsto (fun t ↦ |v₀₀| * Real.sqrt p₁ * (t - t₀))
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (mul_pos habs_pos hsq_pos) hsub
      exact Filter.tendsto_atTop_add_const_right Filter.atTop
        (arcoth (v₁₀ / Real.sqrt p₁)) hmul
    have hlim : Filter.Tendsto (windRelaxationAmplitude v₀₀ p₁ v₁₀ t₀)
        Filter.atTop (nhds (Real.sqrt p₁ * 1)) :=
      (Real.tendsto_coth_atTop.comp hθ_top).const_mul (Real.sqrt p₁)
    simpa only [mul_one] using hlim

/-- Critical finite-time blow-up time $t_{\mathrm{crit}} = t_0 + (v_{10}(p_{10} - 1)|v_{00}|)^{-1}$
for the quadratic-pressure closure $p_1(v_1) = p_{10} v_1^2$. -/
@[expose] def windBlowupCritTime (v₀₀ p₁₀ v₁₀ t₀ : ℝ) : ℝ :=
  t₀ + (v₁₀ * (p₁₀ - 1) * |v₀₀|)⁻¹

/-- Definitional unfolding of `windBlowupCritTime`. -/
lemma windBlowupCritTime_def (v₀₀ p₁₀ v₁₀ t₀ : ℝ) :
    windBlowupCritTime v₀₀ p₁₀ v₁₀ t₀ = t₀ + (v₁₀ * (p₁₀ - 1) * |v₀₀|)⁻¹ :=
  rfl

/-- Exact velocity amplitude
$v_1(t) = ((p_{10} - 1)|v_{00}|(t_0 - t) + v_{10}^{-1})^{-1}$
for the quadratic-pressure closure $p_1(v_1) = p_{10} v_1^2$. -/
@[expose] def windBlowupAmplitude (v₀₀ p₁₀ v₁₀ t₀ t : ℝ) : ℝ :=
  ((p₁₀ - 1) * |v₀₀| * (t₀ - t) + v₁₀⁻¹)⁻¹

/-- Definitional unfolding of `windBlowupAmplitude`. -/
lemma windBlowupAmplitude_def (v₀₀ p₁₀ v₁₀ t₀ t : ℝ) :
    windBlowupAmplitude v₀₀ p₁₀ v₁₀ t₀ t = ((p₁₀ - 1) * |v₀₀| * (t₀ - t) + v₁₀⁻¹)⁻¹ :=
  rfl

/-- **Quadratic-pressure finite-time blow-up.** For $p_{10} > 1$, $v_{00} < 0$, and $v_{10} > 0$,
the amplitude `windBlowupAmplitude` satisfies $v_1(t_0) = v_{10}$, stays strictly positive on
$(-\infty, t_{\mathrm{crit}})$, solves the quadratic Riccati ODE
$\dot{v}_1(t) = |v_{00}|(p_{10} - 1) v_1(t)^2$ with strictly positive acceleration
$\dot{v}_1(t) > 0$, and diverges to $+\infty$ as $t \to t_{\mathrm{crit}}^-$. -/
theorem riccati_quadratic_pressure_blowup {p₁₀ v₀₀ v₁₀ t₀ : ℝ}
    (hp₁₀ : 1 < p₁₀) (hv₀₀ : v₀₀ < 0) (hv₁₀ : 0 < v₁₀) :
    (windBlowupAmplitude v₀₀ p₁₀ v₁₀ t₀ t₀ = v₁₀) ∧
      (∀ t, t < windBlowupCritTime v₀₀ p₁₀ v₁₀ t₀ →
        0 < windBlowupAmplitude v₀₀ p₁₀ v₁₀ t₀ t) ∧
      (∀ t, t < windBlowupCritTime v₀₀ p₁₀ v₁₀ t₀ →
        HasDerivAt (windBlowupAmplitude v₀₀ p₁₀ v₁₀ t₀)
          (|v₀₀| * (p₁₀ - 1) * (windBlowupAmplitude v₀₀ p₁₀ v₁₀ t₀ t) ^ 2) t) ∧
      (∀ t, t < windBlowupCritTime v₀₀ p₁₀ v₁₀ t₀ →
        0 < deriv (windBlowupAmplitude v₀₀ p₁₀ v₁₀ t₀) t) ∧
      Filter.Tendsto (windBlowupAmplitude v₀₀ p₁₀ v₁₀ t₀)
        (nhdsWithin (windBlowupCritTime v₀₀ p₁₀ v₁₀ t₀)
          (Set.Iio (windBlowupCritTime v₀₀ p₁₀ v₁₀ t₀))) Filter.atTop := by
  have hp_pos : 0 < p₁₀ - 1 := sub_pos.mpr hp₁₀
  have habs_pos : 0 < |v₀₀| := abs_pos.mpr hv₀₀.ne
  let α : ℝ := (p₁₀ - 1) * |v₀₀|
  have hα_pos : 0 < α := mul_pos hp_pos habs_pos
  let D : ℝ → ℝ := fun t ↦ α * (t₀ - t) + v₁₀⁻¹
  have hD_pos : ∀ t, t < windBlowupCritTime v₀₀ p₁₀ v₁₀ t₀ → 0 < D t := by
    intro t ht
    rw [windBlowupCritTime_def, mul_assoc v₁₀] at ht
    have hlt : t - t₀ < (v₁₀ * α)⁻¹ := by
      dsimp only [α] at ht ⊢
      linarith
    have hmul : α * (t - t₀) < α * (v₁₀ * α)⁻¹ := mul_lt_mul_of_pos_left hlt hα_pos
    have hcancel : α * (v₁₀ * α)⁻¹ = v₁₀⁻¹ := by
      field_simp [hα_pos.ne', hv₁₀.ne']
    dsimp only [D]
    linarith
  have hderiv_all : ∀ t, t < windBlowupCritTime v₀₀ p₁₀ v₁₀ t₀ →
      HasDerivAt (windBlowupAmplitude v₀₀ p₁₀ v₁₀ t₀)
        (|v₀₀| * (p₁₀ - 1) * (windBlowupAmplitude v₀₀ p₁₀ v₁₀ t₀ t) ^ 2) t := by
    intro t ht
    have hD_ne : D t ≠ 0 := (hD_pos t ht).ne'
    have hD_deriv : HasDerivAt D (-α) t := by
      dsimp only [D]
      simpa using (((hasDerivAt_const t t₀).sub (hasDerivAt_id' t)).const_mul α).add_const v₁₀⁻¹
    have hinv : HasDerivAt (windBlowupAmplitude v₀₀ p₁₀ v₁₀ t₀) (-(-α) / (D t) ^ 2) t :=
      hD_deriv.inv hD_ne
    refine hinv.congr_deriv ?_
    dsimp only [windBlowupAmplitude, D, α]
    field_simp [hD_ne]
  refine ⟨?_, ?_, hderiv_all, ?_, ?_⟩
  · dsimp only [windBlowupAmplitude]
    rw [sub_self, mul_zero, zero_add, inv_inv]
  · intro t ht
    exact inv_pos.mpr (hD_pos t ht)
  · intro t ht
    rw [(hderiv_all t ht).deriv]
    have hv_pos : 0 < windBlowupAmplitude v₀₀ p₁₀ v₁₀ t₀ t := inv_pos.mpr (hD_pos t ht)
    exact mul_pos (mul_pos habs_pos hp_pos) (sq_pos_of_pos hv_pos)
  · let tcrit : ℝ := windBlowupCritTime v₀₀ p₁₀ v₁₀ t₀
    have hD_tcrit : D tcrit = 0 := by
      dsimp only [D, tcrit, windBlowupCritTime, α]
      field_simp [hα_pos.ne', hv₁₀.ne']
      ring
    have hD_tendsto : Filter.Tendsto D (nhdsWithin tcrit (Set.Iio tcrit))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt D tcrit :=
          (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).add continuousAt_const
        rw [← hD_tcrit]
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact hD_pos t ht
    exact tendsto_inv_nhdsGT_zero.comp hD_tendsto

/-! ### 3. Joint non-vacuity witness on a 3D harmonic wind equilibrium -/

/-- **Non-vacuity of the separable 3D wind relaxation theory.** There exists a genuine 3D stationary
stellar wind equilibrium $(\rho_0, p_0, v_0)$ generated by a non-constant harmonic potential
$\varphi_0$ with $v_{00} = -1 < 0$, $\rho_0 \ne 0$, $\nabla \varphi_0 \ne 0$, and an explicit
separable relaxation perturbation $(p_1, v_1)$ satisfying the continuity, Euler, harmonicity,
curl-free mass flux, Riccati ODE, and asymptotic relaxation theorems simultaneously. -/
theorem exists_nontrivial_separable_wind_relaxation :
    ∃ (ρ₀ p₀ φ₀ : Vec3 → ℝ) (v₀ : Vec3 → Vec3) (v₀₀ : ℝ) (p₁ v₁ : ℝ → ℝ) (x : Vec3),
      v₀₀ < 0 ∧
      ContDiffAt ℝ 2 φ₀ x ∧
      IsStationaryWindEquilibrium ρ₀ p₀ v₀ x ∧
      ρ₀ x ≠ 0 ∧
      Δ φ₀ x = 0 ∧
      ∇ φ₀ x ≠ 0 ∧
      ρ₀ x • v₀ x = ∇ φ₀ x ∧
      (∀ y : Vec3, p₀ y = v₀₀ * φ₀ y) ∧
      Δ p₀ x = 0 ∧
      vecCurl (fun y ↦ ρ₀ y • v₀ y) x = 0 ∧
      1 < v₁ 0 ∧
      deriv v₁ 0 < 0 ∧
      p₁ 0 - (v₁ 0) ^ 2 ≠ 0 ∧
      (∀ t : ℝ, 0 ≤ t →
        p₁ t - (v₁ t) ^ 2 = -(1 / v₀₀) * deriv v₁ t ∧
        (p₁ t - (v₁ t) ^ 2) • ∇ p₀ x = -((ρ₀ x * deriv v₁ t) • v₀ x)) ∧
      Filter.Tendsto v₁ Filter.atTop (nhds 1) := by
  let L : Vec3 →L[ℝ] ℝ :=
    proj (𝕜 := ℝ) (0 : Fin 3) + proj (𝕜 := ℝ) (1 : Fin 3) - (2 : ℝ) • proj (𝕜 := ℝ) (2 : Fin 3)
  let φ₀ : Vec3 → ℝ := ⇑L
  let u₀ : Vec3 := ∇ φ₀ 0
  let f : Vec3 → ℝ := fun y ↦ 1 + φ₀ y / 6
  let ρ₀ : Vec3 → ℝ := fun y ↦ (f y)⁻¹
  let v₀ : Vec3 → Vec3 := fun y ↦ f y • u₀
  let v₀₀ : ℝ := -1
  let p₀ : Vec3 → ℝ := fun y ↦ v₀₀ * φ₀ y
  let p₁ : ℝ → ℝ := fun _ ↦ 1
  let v₁ : ℝ → ℝ := windRelaxationAmplitude v₀₀ 1 2 0
  have hφ₀_cd : ContDiff ℝ 2 φ₀ := L.contDiff
  have hp₀_cd : ContDiff ℝ 2 p₀ := contDiff_const.mul hφ₀_cd
  have hf1 : fderiv ℝ φ₀ = fun _ ↦ L := funext fun _ ↦ L.fderiv
  have hgrad_const : ∀ y : Vec3, ∇ φ₀ y = u₀ := fun y ↦ by
    simp only [gradient, hf1, u₀]
  have hharm : ∀ y : Vec3, Δ φ₀ y = 0 := fun y ↦ by
    rw [TauCeti.laplacian_eq_traceL, hf1, fderiv_fun_const, Pi.zero_apply, map_zero]
  have hu0 : u₀ 0 = 1 := by
    rw [grad_apply_eq_fderiv_single, L.fderiv]; simp [L]
  have hu1 : u₀ 1 = 1 := by
    rw [grad_apply_eq_fderiv_single, L.fderiv]; simp [L]
  have hu2 : u₀ 2 = -2 := by
    rw [grad_apply_eq_fderiv_single, L.fderiv]; simp [L]
  have hu₀_inner : ⟪u₀, u₀⟫_ℝ = 6 := by
    have h1 : ⟪u₀, u₀⟫_ℝ = L u₀ := by
      dsimp only [u₀]
      rw [inner_gradient_left, L.fderiv]
    rw [h1]
    dsimp only [L]
    simp [hu0, hu1, hu2]
    norm_num
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hu₀_inner
    norm_num at hu₀_inner
  have hf0 : f 0 = 1 := by simp [f, φ₀, L]
  have hflux_ev : (fun y ↦ ρ₀ y • v₀ y) =ᶠ[𝓝 (0 : Vec3)] fun _ ↦ u₀ := by
    have hcont : ContinuousAt f 0 :=
      continuousAt_const.add (L.continuous.continuousAt.div_const 6)
    have hne : ∀ᶠ y in 𝓝 (0 : Vec3), f y ≠ 0 :=
      hcont.eventually_ne (by rw [hf0]; exact one_ne_zero)
    exact hne.mono fun y hy ↦ by
      dsimp only [ρ₀, v₀]
      rw [smul_smul, inv_mul_cancel₀ hy, one_smul]
  have hconv0 : directionalConvection v₀ v₀ 0 = u₀ := by
    have hfd : HasFDerivAt f ((1 / 6 : ℝ) • L) 0 := by
      dsimp only [f]
      simpa [div_eq_inv_mul] using (L.hasFDerivAt.const_mul (1 / 6 : ℝ)).const_add (1 : ℝ)
    have hv_fd : HasFDerivAt v₀ (((1 / 6 : ℝ) • L).smulRight u₀) 0 :=
      hfd.smul_const u₀
    rw [directionalConvection_apply, hv_fd.fderiv]
    simp only [v₀, hf0, one_smul, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    have hLu₀ : L u₀ = 6 := by
      have h1 : ⟪u₀, u₀⟫_ℝ = L u₀ := by
        dsimp only [u₀]; rw [inner_gradient_left, L.fderiv]
      linarith
    rw [hLu₀]
    norm_num
  have hgp₀ : ∀ y : Vec3, ∇ p₀ y = v₀₀ • ∇ φ₀ y := fun y ↦ by
    have hp₀_fn : p₀ = v₀₀ • φ₀ := rfl
    rw [hp₀_fn]
    simpa [Pi.smul_def, smul_eq_mul] using
      TauCeti.gradient_const_smul (f := φ₀) (x := y) v₀₀
  have hrel := riccati_const_pressure_coth_solution (p₁ := 1) (v₀₀ := v₀₀) (v₁₀ := 2) (t₀ := 0)
    zero_lt_one (by norm_num [v₀₀]) (by norm_num)
  have hode_all : ∀ t : ℝ, 0 ≤ t → p₁ t - (v₁ t) ^ 2 = -(1 / v₀₀) * deriv v₁ t := by
    intro t ht
    have hdt := (hrel.2.2.1 t ht).deriv
    have habs1 : |(-1 : ℝ)| = 1 := by norm_num
    dsimp only [p₁, v₁, v₀₀] at hdt ⊢
    rw [habs1] at hdt
    linarith
  have hv₁0_gt : 1 < v₁ 0 := by
    have hv0 : v₁ 0 = 2 := hrel.1
    linarith
  have hdv₁0_lt : deriv v₁ 0 < 0 := by
    have hd0 := hode_all 0 le_rfl
    have hv0 : v₁ 0 = 2 := hrel.1
    dsimp only [p₁, v₀₀] at hd0
    rw [hv0] at hd0
    linarith
  have hpv₁0_ne : p₁ 0 - (v₁ 0) ^ 2 ≠ 0 := by
    have hv0 : v₁ 0 = 2 := hrel.1
    dsimp only [p₁]
    rw [hv0]
    norm_num
  have heuler_nhd : ∀ᶠ y in 𝓝 (0 : Vec3),
      (p₁ 0 - (v₁ 0) ^ 2) • ∇ p₀ y = -((ρ₀ y * deriv v₁ 0) • v₀ y) :=
    hflux_ev.mono fun y hy ↦ by
      rw [hgp₀ y, hgrad_const y, hode_all 0 le_rfl]
      have hflux_y : ρ₀ y • v₀ y = u₀ := hy
      have hsc : -(1 / v₀₀) * deriv v₁ 0 * v₀₀ = -deriv v₁ 0 := by
        dsimp only [v₀₀]
        ring
      calc (-(1 / v₀₀) * deriv v₁ 0) • (v₀₀ • u₀)
          = (-(1 / v₀₀) * deriv v₁ 0 * v₀₀) • u₀ := by rw [smul_smul]
        _ = (-deriv v₁ 0) • (ρ₀ y • v₀ y) := by rw [hsc, hflux_y]
        _ = -((ρ₀ y * deriv v₁ 0) • v₀ y) := by rw [neg_smul, smul_smul, mul_comm]
  have hdiv0 : pointwiseDiv (fun y ↦ ρ₀ y • v₀ y) 0 = 0 := by
    simp only [pointwiseDiv_apply, hflux_ev.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
    exact map_zero _
  have hharm_curl := wind_separable_harmonic_and_curl_free (p₀ := p₀)
    (hp₀_cd.contDiffAt (x := 0)) heuler_nhd hdiv0 hpv₁0_ne hdv₁0_lt.ne
  have heq0 : IsStationaryWindEquilibrium ρ₀ p₀ v₀ 0 := by
    refine ⟨?_, hdiv0⟩
    rw [hgp₀ 0, hgrad_const 0, hconv0]
    dsimp only [ρ₀, v₀₀]
    rw [hf0]
    simp
  have hcurr0 : ρ₀ 0 • v₀ 0 = ∇ φ₀ 0 := by
    dsimp only [ρ₀, v₀]
    rw [hf0, inv_one, one_smul, one_smul, hgrad_const 0]
  refine ⟨ρ₀, p₀, φ₀, v₀, v₀₀, p₁, v₁, 0, by norm_num [v₀₀], hφ₀_cd.contDiffAt (x := 0), heq0,
    by dsimp only [ρ₀]; rw [hf0]; norm_num, hharm 0,
    by rw [hgrad_const 0]; exact hu₀_ne, hcurr0, fun _ ↦ rfl, ?_, hharm_curl.2,
    hv₁0_gt, hdv₁0_lt, hpv₁0_ne, ?_, ?_⟩
  · have hp₀_fn : p₀ = v₀₀ • φ₀ := rfl
    have hf1_p₀ : fderiv ℝ (v₀₀ • φ₀) = fun _ ↦ v₀₀ • L :=
      funext fun y ↦ (fderiv_const_smul_at v₀₀ φ₀ y).trans (by rw [hf1])
    rw [hp₀_fn, TauCeti.laplacian_eq_traceL, hf1_p₀, fderiv_fun_const, Pi.zero_apply, map_zero]
  · intro t ht
    refine ⟨hode_all t ht, ?_⟩
    rw [hgp₀ 0, hgrad_const 0, hode_all t ht]
    have hcurr_eq : ρ₀ 0 • v₀ 0 = u₀ := by rwa [← hgrad_const 0]
    have hsc : -(1 / v₀₀) * deriv v₁ t * v₀₀ = -deriv v₁ t := by
      dsimp only [v₀₀]
      ring
    calc (-(1 / v₀₀) * deriv v₁ t) • (v₀₀ • u₀)
        = (-(1 / v₀₀) * deriv v₁ t * v₀₀) • u₀ := by rw [smul_smul]
      _ = (-deriv v₁ t) • (ρ₀ 0 • v₀ 0) := by rw [hsc, hcurr_eq]
      _ = -((ρ₀ 0 * deriv v₁ t) • v₀ 0) := by rw [neg_smul, smul_smul, mul_comm]
  · simpa [v₁] using hrel.2.2.2

end Papers.arxiv_2401_08416
