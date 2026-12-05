module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Apel, Philipp Zilk, "Isogeometric
   analysis of the Laplace eigenvalue problem on circular sectors: Regularity properties, graded
   meshes & variational crimes", arXiv:2402.16589, https://arxiv.org/abs/2402.16589, DOI:
   https://doi.org/10.1016/j.camwa.2024.09.018. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.16589/README.md.
-/

public import Papers.arxiv_2402_16589.AnalyticalSolution
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Smoothness, Helmholtz PDE, Asymptotics, and Derivative Singularity Bounds for Sector Eigenmodes

Classical Helmholtz PDE and Section 2.3's asymptotic and singular derivative estimates (up to
equation `(13)`) of T. Apel and P. Zilk (`arXiv:2402.16589`): `sectorRotation`,
`sectorSlitHarmonic`, `C^∞` smoothness, polar/Cartesian PDE
$-\Delta u_{\nu_k, m} = \lambda_{\nu_k, m} u_{\nu_k, m}$, small-argument asymptotics, Gamma bounds,
derivative bounds $\|D^j u_{\nu_k, m}(x)\| \le C \|x\|^{\nu_k - j}$, and the local ball extension
`rotatedSectorEigenfunction` on `ball x (sectorBallRadiusFactor ω * ‖x‖)` (`ω ∈ (0, 2π)`).

## Main declarations

* `Papers.«arxiv-2402.16589».sectorRotation`, `Papers.«arxiv-2402.16589».sectorSlitHarmonic`,
  `Papers.«arxiv-2402.16589».contDiffOn_sectorEigenfunction_sectorDomain`,
  `Papers.«arxiv-2402.16589».laplacian_sectorEigenfunction`,
  `Papers.«arxiv-2402.16589».neg_laplacian_sectorEigenfunction_sectorDomain`:
  classical Helmholtz PDE.
* `Papers.«arxiv-2402.16589».inner_gradient_rotatedSectorEigenfunction_boundary`,
  `Papers.«arxiv-2402.16589».tendsto_inner_gradient_sectorEigenfunction_boundary`: Cartesian
  Neumann boundary condition $\partial u / \partial n = 0$ on the straight legs of $\Gamma_N$.
* `Papers.«arxiv-2402.16589».tendsto_besselJ_div_rpow`,
  `Papers.«arxiv-2402.16589».abs_sectorEigenfunction_le`,
  `Papers.«arxiv-2402.16589».exists_norm_iteratedFDeriv_sectorEigenfunction_le`,
  `Papers.«arxiv-2402.16589».rotatedSectorEigenfunction`,
  `Papers.«arxiv-2402.16589».exists_norm_iteratedFDeriv_rotatedSectorEigenfunction_ball_le`:
  asymptotic bounds, derivative singularity bounds, and rotated-slit local ball extensions.

## Source correspondence

`2024_ApelZilk_CAMWA_preprint.tex`: Section 2.1–2.2
(`\label{eq: model problem}`, lines 203–206 & 257) and Section 2.3 (lines 335–411).

## Formalization notes

None.
-/

public section
noncomputable section
open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Gradient Laplacian Topology

namespace Papers.arxiv_2402_16589

/-! ### Planar rotations, homogeneous slit harmonics, smoothness, and Helmholtz PDE -/

/-- Planar rotation by angle `θ` as a real linear isometry equivalence on `ℝ²`. -/
def sectorRotation (θ : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := toComplexEquiv.symm (Complex.exp ((θ : ℂ) * Complex.I) * toComplexEquiv x)
  invFun x := toComplexEquiv.symm (Complex.exp ((-(θ : ℂ)) * Complex.I) * toComplexEquiv x)
  map_add' x y := by rw [map_add, mul_add, map_add]
  map_smul' c x := by
    dsimp only [RingHom.id_apply]
    rw [map_smul, Complex.real_smul, mul_left_comm, ← Complex.real_smul, map_smul]
  left_inv x := by
    dsimp only; rw [toComplexEquiv.apply_symm_apply, ← mul_assoc, ← Complex.exp_add,
      show -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 by ring, Complex.exp_zero, one_mul,
      toComplexEquiv.symm_apply_apply]
  right_inv x := by
    dsimp only; rw [toComplexEquiv.apply_symm_apply, ← mul_assoc, ← Complex.exp_add,
      show (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 by ring, Complex.exp_zero, one_mul,
      toComplexEquiv.symm_apply_apply]
  norm_map' x := by
    change ‖toComplexEquiv.symm (Complex.exp ((θ : ℂ) * Complex.I) * toComplexEquiv x)‖ = ‖x‖
    rw [toComplexEquiv.symm.norm_map, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      norm_toComplexEquiv]
/-- Explicit formula for `sectorRotation`. -/
theorem sectorRotation_def (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : sectorRotation θ x =
    toComplexEquiv.symm (Complex.exp ((θ : ℂ) * Complex.I) * toComplexEquiv x) := by rfl
/-- Complex coordinate of `sectorRotation θ x`. -/
@[grind =] theorem toComplexEquiv_sectorRotation (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    toComplexEquiv (sectorRotation θ x) = Complex.exp ((θ : ℂ) * Complex.I) * toComplexEquiv x :=
  toComplexEquiv.apply_symm_apply _
/-- Action of `sectorRotation θ` on `polarPoint r φ`. -/
@[simp] theorem sectorRotation_polarPoint (θ r φ : ℝ) :
    sectorRotation θ (polarPoint r φ) = polarPoint r (φ + θ) := by
  apply toComplexEquiv.injective; rw [toComplexEquiv_sectorRotation, toComplexEquiv_polarPoint,
    toComplexEquiv_polarPoint, mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
/-- Positively homogeneous degree-`ν` harmonic function `‖x‖^ν cos(ν (sectorAngle x - α))`. -/
def sectorSlitHarmonic (ν α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x‖ ^ ν * Real.cos (ν * (sectorAngle x - α))
/-- Unapplied unfolding of `sectorSlitHarmonic`. -/
theorem sectorSlitHarmonic_def : sectorSlitHarmonic =
    fun ν α x ↦ ‖x‖ ^ ν * Real.cos (ν * (sectorAngle x - α)) := by rfl
@[simp, grind =] theorem sectorSlitHarmonic_apply (ν α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    sectorSlitHarmonic ν α x = ‖x‖ ^ ν * Real.cos (ν * (sectorAngle x - α)) := by rfl
private def slitHarmonicC (ν α : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (((ν * (Real.pi - α) : ℝ) : ℂ) * Complex.I) * (-z) ^ (ν : ℂ)
private lemma analyticAt_slitHarmonicC (ν α : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sectorSlitPlane) : AnalyticAt ℂ (slitHarmonicC ν α) (toComplexEquiv x) :=
  analyticAt_const.mul ((analyticAt_id.neg).cpow analyticAt_const
    (mem_sectorSlitPlane_iff_neg_mem_slitPlane.mp hx))
private lemma eventuallyEq_sectorSlitHarmonic_re (ν α : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sectorSlitPlane) :
    sectorSlitHarmonic ν α =ᶠ[𝓝 x] fun y ↦ (slitHarmonicC ν α (toComplexEquiv y)).re := by
  filter_upwards [isOpen_sectorSlitPlane.mem_nhds hx] with y hy
  have hy_pos : 0 < ‖y‖ := norm_pos_of_mem_sectorSlitPlane hy
  have hw : -(toComplexEquiv y) ≠ 0 :=
    neg_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [norm_toComplexEquiv]; exact hy_pos.ne'))
  rw [slitHarmonicC, Complex.cpow_def_of_ne_zero hw, ← Complex.exp_add,
    show Complex.log (-(toComplexEquiv y)) =
        (Real.log ‖y‖ : ℂ) + (Complex.arg (-(toComplexEquiv y)) : ℂ) * Complex.I by
      rw [← Complex.re_add_im (Complex.log (-(toComplexEquiv y))), Complex.log_re, norm_neg,
        norm_toComplexEquiv, Complex.log_im],
    show ((ν * (Real.pi - α) : ℝ) : ℂ) * Complex.I +
        ((Real.log ‖y‖ : ℂ) + (Complex.arg (-(toComplexEquiv y)) : ℂ) * Complex.I) * (ν : ℂ) =
      ((Real.log ‖y‖ * ν : ℝ) : ℂ) + ((ν * (sectorAngle y - α) : ℝ) : ℂ) * Complex.I by
      rw [sectorAngle_apply]; push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hy_pos, Complex.re_ofReal_mul,
    Complex.exp_mul_I, Complex.add_re, ← Complex.ofReal_cos, Complex.ofReal_re,
    ← Complex.ofReal_sin, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero,
    sectorSlitHarmonic_apply]
/-- Smoothness of `sectorSlitHarmonic ν α` at every point of `sectorSlitPlane`. -/
theorem contDiffAt_sectorSlitHarmonic (ν α : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sectorSlitPlane) {n : WithTop ℕ∞} : ContDiffAt ℝ n (sectorSlitHarmonic ν α) x :=
  (Complex.reCLM.contDiff.contDiffAt.comp x
    ((((analyticAt_slitHarmonicC ν α hx).contDiffAt.of_le le_top).restrict_scalars ℝ).comp x
      toComplexEquiv.contDiff.contDiffAt)).congr_of_eventuallyEq
    (eventuallyEq_sectorSlitHarmonic_re ν α hx)
/-- Smoothness of `sectorSlitHarmonic ν α` on `sectorSlitPlane`. -/
theorem contDiffOn_sectorSlitHarmonic (ν α : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (sectorSlitHarmonic ν α) sectorSlitPlane := fun _ hx ↦
  (contDiffAt_sectorSlitHarmonic ν α hx).contDiffWithinAt
private lemma laplacian_sectorSlitHarmonic (ν α : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sectorSlitPlane) : Δ (sectorSlitHarmonic ν α) x = 0 := by
  rw [(InnerProductSpace.laplacian_congr_nhds
    (eventuallyEq_sectorSlitHarmonic_re ν α hx)).eq_of_nhds]
  change Δ ((fun z : ℂ ↦ (slitHarmonicC ν α z).re) ∘ toComplexEquiv) x = 0
  rw [TauCeti.laplacian_comp_linearIsometryEquiv_right, Function.comp_apply]
  exact (analyticAt_slitHarmonicC ν α hx).harmonicAt_re.2.eq_of_nhds
private lemma sectorSlitHarmonic_smul_pos (ν α : ℝ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 2)) :
    sectorSlitHarmonic ν α (t • x) = t ^ ν * sectorSlitHarmonic ν α x := by
  rw [sectorSlitHarmonic_apply, sectorSlitHarmonic_apply, norm_smul_of_nonneg ht.le,
    Real.mul_rpow ht.le (norm_nonneg x), sectorAngle_apply, sectorAngle_apply, map_smul,
    Complex.real_smul, ← mul_neg, Complex.arg_real_mul _ ht, mul_assoc]
private lemma fderiv_sectorSlitHarmonic_self (ν α : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sectorSlitPlane) :
    fderiv ℝ (sectorSlitHarmonic ν α) x x = ν * sectorSlitHarmonic ν α x := by
  have h1 := ((contDiffAt_sectorSlitHarmonic ν α hx (n := 1)).differentiableAt one_ne_zero
    ).hasFDerivAt.comp_hasDerivAt_of_eq 1
    (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const x) (one_smul ℝ x).symm
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ ν * sectorSlitHarmonic ν α x)
      (ν * sectorSlitHarmonic ν α x) 1 := by
    simpa using (Real.hasDerivAt_rpow_const (p := ν) (Or.inl one_ne_zero)).mul_const _
  exact h1.unique (h2.congr_of_eventuallyEq (by
    filter_upwards [eventually_gt_nhds zero_lt_one] with t ht
      using sectorSlitHarmonic_smul_pos ν α ht x))
private lemma hasDerivAt_regZeroSingleton (b w : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (Complex.regularizedHGFun 0 {(b : ℂ)} (-(y : ℂ) / 4)).re)
      (-(Complex.regularizedHGFun 0 {((b + 1 : ℝ) : ℂ)} (-(w : ℂ) / 4)).re / 4) w := by
  have hq : HasDerivAt (fun y : ℝ ↦ -y / 4) (-1 / 4) w := by
    simpa [neg_div] using ((hasDerivAt_id w).neg.div_const 4)
  refine (((Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re b (-w / 4)).comp w hq
    ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      dsimp only [Function.comp_apply]; congr 2; push_cast; ring)).congr_deriv ?_
  rw [show (b : ℂ) + 1 = ((b + 1 : ℝ) : ℂ) by push_cast; ring,
    show ((-w / 4 : ℝ) : ℂ) = -(w : ℂ) / 4 by push_cast; ring]; ring
private lemma besselJOrderReduced_ode (ν w : ℝ) :
    4 * w * deriv (deriv (Real.besselJOrderReduced ν)) w +
      4 * (ν + 1) * deriv (Real.besselJOrderReduced ν) w + Real.besselJOrderReduced ν w = 0 := by
  set b : ℝ := ν + 1
  have hfun : (fun z : ℝ ↦ (Complex.regularizedHGFun 0 {(b : ℂ)} (-(z : ℂ) / 4)).re) =
      Real.besselJOrderReduced ν := funext fun z ↦ by
    rw [Real.besselJOrderReduced_def, show (ν : ℂ) + 1 = (b : ℂ) by dsimp [b]; push_cast; ring]
  have hd1 (y : ℝ) : deriv (Real.besselJOrderReduced ν) y =
      -(Complex.regularizedHGFun 0 {((b + 1 : ℝ) : ℂ)} (-(y : ℂ) / 4)).re / 4 :=
    (hfun ▸ hasDerivAt_regZeroSingleton b y).deriv
  have hd2 : HasDerivAt (deriv (Real.besselJOrderReduced ν))
      ((Complex.regularizedHGFun 0 {((b + 2 : ℝ) : ℂ)} (-(w : ℂ) / 4)).re / 16) w :=
    (show deriv (Real.besselJOrderReduced ν) = fun y : ℝ ↦
        (-(1 / 4 : ℝ)) * (Complex.regularizedHGFun 0 {((b + 1 : ℝ) : ℂ)} (-(y : ℂ) / 4)).re from
      funext fun y ↦ by rw [hd1]; ring) ▸
    ((hasDerivAt_regZeroSingleton (b + 1) w).const_mul (-(1 / 4 : ℝ))).congr_deriv
      (by rw [show b + 1 + 1 = b + 2 by ring]; ring)
  have hc := congrArg Complex.re
    (Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul (b : ℂ) (-(w : ℂ) / 4))
  rw [Complex.add_re, Complex.re_ofReal_mul,
    show (-(w : ℂ) / 4) = ((-w / 4 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul,
    show (b : ℂ) + 1 = ((b + 1 : ℝ) : ℂ) by push_cast; ring,
    show (b : ℂ) + 2 = ((b + 2 : ℝ) : ℂ) by push_cast; ring,
    show ((-w / 4 : ℝ) : ℂ) = -(w : ℂ) / 4 by push_cast; ring] at hc
  rw [hd2.deriv, hd1 w, ← congrFun hfun w, hc]; dsimp only [b]; ring
/-- Factorization of `sectorEigenfunction` into `sectorSlitHarmonic` and `besselJOrderReduced`. -/
theorem sectorEigenfunction_eq_mul_besselJOrderReduced {ω : ℝ} (hω : 0 ≤ ω) (k m : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    sectorEigenfunction ω k m x = (sectorEigenfreq ω k m / 2) ^ (sectorOrder ω k) *
      (sectorSlitHarmonic (sectorOrder ω k) 0 x *
        Real.besselJOrderReduced (sectorOrder ω k) (sectorEigenfreq ω k m ^ 2 * ‖x‖ ^ 2)) := by
  have hμ : 0 ≤ sectorEigenfreq ω k m / 2 := div_nonneg (sectorEigenfreq_nonneg hω k m) zero_le_two
  rw [sectorEigenfunction_apply, radialEigenmode_apply, angularEigenmode_apply,
    Real.besselJ_eq_rpow_mul_besselJOrderReduced,
    show sectorEigenfreq ω k m * ‖x‖ / 2 = (sectorEigenfreq ω k m / 2) * ‖x‖ by ring,
    Real.mul_rpow hμ (norm_nonneg x), sectorSlitHarmonic_apply, sub_zero, mul_pow]; ring
/-- Smoothness (`C^∞`) of `sectorEigenfunction ω k m` on `sectorSlitPlane` for `0 ≤ ω`. -/
theorem contDiffOn_sectorEigenfunction_sectorSlitPlane {ω : ℝ} (hω : 0 ≤ ω) (k m : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (sectorEigenfunction ω k m) sectorSlitPlane := by
  rw [funext (sectorEigenfunction_eq_mul_besselJOrderReduced hω k m)]
  exact contDiffOn_const.mul ((contDiffOn_sectorSlitHarmonic _ 0).mul
    (((Real.contDiff_besselJOrderReduced (sectorOrder ω k)).comp
      (contDiff_const.mul (contDiff_norm_sq ℝ))).contDiffOn))
/-- Smoothness (`C^∞`) of `sectorEigenfunction ω k m` on `sectorDomain ω` for `0 ≤ ω`. -/
theorem contDiffOn_sectorEigenfunction_sectorDomain {ω : ℝ} (hω : 0 ≤ ω) (k m : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (sectorEigenfunction ω k m) (sectorDomain ω) := by
  rw [coe_sectorDomain]
  exact (contDiffOn_sectorEigenfunction_sectorSlitPlane hω k m).mono fun _ hx ↦ hx.1
/-- Polar Helmholtz equation `-(1/r) ∂_r u - ∂_{rr} u - (1/r²) ∂_{φφ} u = λ u` (line 257). -/
theorem sectorEigenfunctionPolar_pde {ω : ℝ} (hω : 0 ≤ ω) (k : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    -(deriv (fun s : ℝ ↦ sectorEigenfunctionPolar ω k m s φ) r / r) -
        deriv (deriv (fun s : ℝ ↦ sectorEigenfunctionPolar ω k m s φ)) r -
        deriv (deriv (sectorEigenfunctionPolar ω k m r)) φ / r ^ 2 =
      sectorEigenvalue ω k m * sectorEigenfunctionPolar ω k m r φ := by
  have hd1 (s : ℝ) (hs : 0 < s) : deriv (fun t : ℝ ↦ sectorEigenfunctionPolar ω k m t φ) s =
      deriv (radialEigenmode ω k m) s * angularEigenmode ω k φ := by
    rw [funext fun t ↦ sectorEigenfunctionPolar_apply ω k m t φ]
    exact ((hasDerivAt_radialEigenmode hω k hm hs).mul_const _).deriv.trans
      (by rw [deriv_radialEigenmode hω k hm hs])
  have hd2 : deriv (deriv (fun s : ℝ ↦ sectorEigenfunctionPolar ω k m s φ)) r =
      deriv (deriv (radialEigenmode ω k m)) r * angularEigenmode ω k φ :=
    (((hasDerivAt_deriv_radialEigenmode hω k hm hr).mul_const _).congr_of_eventuallyEq
      (by filter_upwards [eventually_gt_nhds hr] with s hs using hd1 s hs)).deriv.trans
      (by rw [deriv_deriv_radialEigenmode hω k hm hr])
  have hdφ2 : deriv (deriv (sectorEigenfunctionPolar ω k m r)) φ =
      radialEigenmode ω k m r * (-angularEigenvalue ω k * angularEigenmode ω k φ) := by
    have hφ1 : deriv (sectorEigenfunctionPolar ω k m r) =
        fun ψ : ℝ ↦ radialEigenmode ω k m r * deriv (angularEigenmode ω k) ψ := funext fun ψ ↦ by
      rw [funext (sectorEigenfunctionPolar_apply ω k m r)]
      exact ((hasDerivAt_angularEigenmode ω k ψ).const_mul _).deriv.trans
        (by rw [deriv_angularEigenmode])
    rw [hφ1, deriv_const_mul _ (by rw [funext (deriv_angularEigenmode ω k)]; fun_prop),
      deriv_deriv_angularEigenmode]
  rw [hd1 r hr, hd2, hdφ2, sectorEigenfunctionPolar_apply]; field_simp [hr.ne']
  linear_combination -angularEigenmode ω k φ * (radialEigenmode_ode hω k hm hr).1
/-- Cartesian Laplacian `Δ u_{ν_k, m}(x) = -λ_{ν_k, m} u_{ν_k, m}(x)` on `sectorSlitPlane`. -/
theorem laplacian_sectorEigenfunction {ω : ℝ} (hω : 0 ≤ ω) (k m : ℕ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ sectorSlitPlane) :
    Δ (sectorEigenfunction ω k m) x = -sectorEigenvalue ω k m * sectorEigenfunction ω k m x := by
  let ν := sectorOrder ω k; let μ := sectorEigenfreq ω k m
  let h := sectorSlitHarmonic ν 0; let ρ (t : ℝ) := Real.besselJOrderReduced ν (μ ^ 2 * t)
  let rad : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ρ (‖y‖ ^ 2)
  have h2le : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hh_cd : ContDiffAt ℝ 2 h x := contDiffAt_sectorSlitHarmonic ν 0 hx
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ :=
    (Real.contDiff_besselJOrderReduced ν).comp (contDiff_const.mul contDiff_id)
  have hrad_cd : ContDiff ℝ (⊤ : ℕ∞) rad := hρ_cd.comp (contDiff_norm_sq ℝ)
  have hΔrad : Δ rad x = 4 * ‖x‖ ^ 2 * deriv (deriv ρ) (‖x‖ ^ 2) + 4 * deriv ρ (‖x‖ ^ 2) := by
    have h0 := (hρ_cd.of_le h2le).laplacian_comp_norm_sq x
    rw [finrank_euclideanSpace_fin] at h0; simpa [rad] using by linear_combination h0
  have hgrad_rad : ∇ rad x = (2 * deriv ρ (‖x‖ ^ 2)) • x := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr
      ((((hρ_cd.differentiable (by simp) (‖x‖ ^ 2)).hasDerivAt).comp_hasFDerivAt x
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt).congr_fderiv ?_)).gradient
    ext v; simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_apply,
      innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring
  have hρ1 (t : ℝ) : deriv ρ t = μ ^ 2 * deriv (Real.besselJOrderReduced ν) (μ ^ 2 * t) :=
    (((Real.contDiff_besselJOrderReduced ν).differentiable (by simp) (μ ^ 2 * t)).hasDerivAt.comp t
      (by simpa using (hasDerivAt_id t).const_mul (μ ^ 2))).congr_deriv (mul_comm _ _) |>.deriv
  have hρ2 : deriv (deriv ρ) (‖x‖ ^ 2) =
      μ ^ 4 * deriv (deriv (Real.besselJOrderReduced ν)) (μ ^ 2 * ‖x‖ ^ 2) := by
    rw [funext hρ1]
    exact ((((Real.analyticAt_besselJOrderReduced ν (μ ^ 2 * ‖x‖ ^ 2)).deriv.differentiableAt
      |>.hasDerivAt.comp (‖x‖ ^ 2) (by simpa using (hasDerivAt_id (‖x‖ ^ 2)).const_mul (μ ^ 2))
      ).const_mul (μ ^ 2)).congr_deriv (by ring)).deriv
  have hprod : Δ (fun y ↦ h y * rad y) x = -μ ^ 2 * (h x * rad x) := by
    rw [hh_cd.laplacian_fun_mul (hrad_cd.contDiffAt.of_le h2le),
      laplacian_sectorSlitHarmonic ν 0 hx, hΔrad, hgrad_rad, real_inner_smul_right,
      inner_gradient_left, fderiv_sectorSlitHarmonic_self ν 0 hx, hρ2, hρ1]
    dsimp only [rad, ρ]
    linear_combination h x * (μ ^ 2 * besselJOrderReduced_ode ν (μ ^ 2 * ‖x‖ ^ 2))
  rw [show sectorEigenfunction ω k m = (μ / 2) ^ ν • fun y ↦ h y * rad y from
      funext (sectorEigenfunction_eq_mul_besselJOrderReduced hω k m),
    InnerProductSpace.laplacian_smul _ (hh_cd.mul (hrad_cd.contDiffAt.of_le h2le)), hprod,
    sectorEigenvalue_apply]; dsimp only [μ, Pi.smul_apply, smul_eq_mul]; ring
/-- Classical Laplace eigenvalue equation `-Δ u_{ν_k, m}(x) = λ_{ν_k, m} u_{ν_k, m}(x)` on `Ω`. -/
theorem neg_laplacian_sectorEigenfunction_sectorDomain {ω : ℝ} (hω : 0 ≤ ω) (k m : ℕ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ sectorDomain ω) :
    -Δ (sectorEigenfunction ω k m) x = sectorEigenvalue ω k m * sectorEigenfunction ω k m x := by
  rw [mem_sectorDomain_iff] at hx; rw [laplacian_sectorEigenfunction hω k m hx.1]; ring

/-! ### Small-argument asymptotics and global Gamma bounds -/
/-- Small-argument Bessel asymptotic `J_ν(z) / (z / 2)^ν → 1 / Γ(ν + 1)` as `z → 0⁺` (line 337). -/
theorem tendsto_besselJ_div_rpow (ν : ℝ) :
    Tendsto (fun z : ℝ ↦ Real.besselJ ν z / (z / 2) ^ ν) (𝓝[>] 0) (𝓝 (1 / Real.Gamma (ν + 1))) := by
  have hcont : Tendsto (fun z : ℝ ↦ Real.besselJOrderReduced ν (z ^ 2)) (𝓝[>] 0)
      (𝓝 (1 / Real.Gamma (ν + 1))) := by
    rw [← show Real.besselJOrderReduced ν (0 ^ 2) = 1 / Real.Gamma (ν + 1) by simp [one_div]]
    exact (((Real.contDiff_besselJOrderReduced ν).continuous.comp
      (continuous_pow 2)).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_; filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  rw [Real.besselJ_eq_rpow_mul_besselJOrderReduced,
    mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (half_pos hz) ν).ne']
/-- Small-radius eigenfunction asymptotic `u_{ν_k, m}(r, φ) / r^{ν_k} → ...` as `r → 0⁺`. -/
theorem tendsto_sectorEigenfunctionPolar_div_rpow {ω : ℝ} (hω : 0 ≤ ω) (k m : ℕ) (φ : ℝ) :
    Tendsto (fun r : ℝ ↦ sectorEigenfunctionPolar ω k m r φ / r ^ (sectorOrder ω k)) (𝓝[>] 0)
      (𝓝 ((sectorEigenfreq ω k m / 2) ^ (sectorOrder ω k) /
        Real.Gamma (sectorOrder ω k + 1) * Real.cos (sectorOrder ω k * φ))) := by
  let ν := sectorOrder ω k; let μ := sectorEigenfreq ω k m
  have hμ : 0 ≤ μ / 2 := div_nonneg (sectorEigenfreq_nonneg hω k m) zero_le_two
  have hcont : Tendsto (fun r : ℝ ↦ (μ / 2) ^ ν *
      Real.besselJOrderReduced ν ((μ * r) ^ 2) * Real.cos (ν * φ)) (𝓝[>] 0)
      (𝓝 ((μ / 2) ^ ν / Real.Gamma (ν + 1) * Real.cos (ν * φ))) := by
    rw [← show (μ / 2) ^ ν * Real.besselJOrderReduced ν ((μ * 0) ^ 2) * Real.cos (ν * φ) =
        (μ / 2) ^ ν / Real.Gamma (ν + 1) * Real.cos (ν * φ) by simp [div_eq_mul_inv]]
    exact (by fun_prop : Continuous fun r : ℝ ↦ (μ / 2) ^ ν *
      Real.besselJOrderReduced ν ((μ * r) ^ 2) * Real.cos (ν * φ)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  refine hcont.congr' ?_; filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [sectorEigenfunctionPolar_apply, radialEigenmode_apply, angularEigenmode_apply,
    Real.besselJ_eq_rpow_mul_besselJOrderReduced, show μ * r / 2 = (μ / 2) * r by ring,
    Real.mul_rpow hμ hr.le]
  have hrp := (Real.rpow_pos_of_pos hr ν).ne'; dsimp only [ν, μ] at hrp ⊢; field_simp [hrp]
/-- Global Gamma upper bound `|J_ν(z)| ≤ ((1 / 2)^ν / Γ(ν + 1)) z^ν` (line 358). -/
theorem abs_besselJ_le_const_mul_rpow {ν z : ℝ} (hν : -1 / 2 < ν) (hz : 0 < z) :
    |Real.besselJ ν z| ≤ ((1 / 2) ^ ν / Real.Gamma (ν + 1)) * z ^ ν := by
  calc |Real.besselJ ν z| ≤ (z / 2) ^ ν / Real.Gamma (ν + 1) := Real.abs_besselJ_le_div_Gamma hν hz
    _ = ((1 / 2) ^ ν / Real.Gamma (ν + 1)) * z ^ ν := by
        rw [show z / 2 = (1 / 2) * z by ring, Real.mul_rpow (by positivity) hz.le]; ring
/-- Explicit global bound `|u_{ν_k, m}(x)| ≤ ((μ_{ν_k, m} / 2)^{ν_k} / Γ(ν_k + 1)) ‖x‖^{ν_k}`. -/
theorem abs_sectorEigenfunction_le {ω : ℝ} (hω : 0 < ω) (k : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (x : EuclideanSpace ℝ (Fin 2)) :
    |sectorEigenfunction ω k m x| ≤ ((sectorEigenfreq ω k m / 2) ^ (sectorOrder ω k) /
      Real.Gamma (sectorOrder ω k + 1)) * ‖x‖ ^ (sectorOrder ω k) := by
  let ν := sectorOrder ω k; let μ := sectorEigenfreq ω k m
  have hν_nn := sectorOrder_nonneg hω.le k; have hμ_pos := sectorEigenfreq_pos hω.le k hm
  rcases eq_or_ne x 0 with rfl | hx
  · rw [sectorEigenfunction_zero hω, norm_zero]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [Real.zero_rpow (sectorOrder_pos hω (Nat.pos_of_ne_zero hk)).ne', mul_zero]; simp [hk]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [sectorEigenfunction_apply, radialEigenmode_apply, angularEigenmode_apply, abs_mul]
    calc |Real.besselJ ν (μ * ‖x‖)| * |Real.cos (ν * sectorAngle x)|
        ≤ |Real.besselJ ν (μ * ‖x‖)| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ ≤ (μ * ‖x‖ / 2) ^ ν / Real.Gamma (ν + 1) := by
          rw [mul_one]; exact Real.abs_besselJ_le_div_Gamma (by linarith) (mul_pos hμ_pos hx_pos)
      _ = ((μ / 2) ^ ν / Real.Gamma (ν + 1)) * ‖x‖ ^ ν := by
          rw [show μ * ‖x‖ / 2 = (μ / 2) * ‖x‖ by ring, Real.mul_rpow (by positivity) hx_pos.le]
          ring
/-- Existential singular bound `|u_{ν_k, m}(x)| ≤ C ‖x‖^{ν_k}` on `sectorDomain ω` (line 365). -/
theorem exists_abs_sectorEigenfunction_le {ω : ℝ} (hω : 0 < ω) (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C > 0, ∀ x ∈ sectorDomain ω, |sectorEigenfunction ω k m x| ≤ C * ‖x‖ ^ (sectorOrder ω k) := by
  have hμ := half_pos (sectorEigenfreq_pos hω.le k hm)
  have hG : 0 < Real.Gamma (sectorOrder ω k + 1) :=
    Real.Gamma_pos_of_pos (by linarith [sectorOrder_nonneg hω.le k])
  exact ⟨(sectorEigenfreq ω k m / 2) ^ (sectorOrder ω k) / Real.Gamma (sectorOrder ω k + 1),
    div_pos (Real.rpow_pos_of_pos hμ _) hG, fun x _ ↦ abs_sectorEigenfunction_le hω k hm x⟩

/-! ### Higher-derivative bounds and rotated-slit local ball extensions -/

/-- Radial derivative recursion `R'(r) = (ν_k / r) R(r) - μ_{ν_k, m} J_{ν_k + 1}(μ_{ν_k, m} r)`. -/
theorem deriv_radialEigenmode_eq_sub {ω : ℝ} (hω : 0 ≤ ω) (k : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {r : ℝ} (hr : 0 < r) :
    deriv (radialEigenmode ω k m) r = (sectorOrder ω k / r) * radialEigenmode ω k m r -
      sectorEigenfreq ω k m * Real.besselJ (sectorOrder ω k + 1) (sectorEigenfreq ω k m * r) := by
  have hμ : 0 < sectorEigenfreq ω k m := sectorEigenfreq_pos hω k hm
  rw [deriv_radialEigenmode hω k hm hr, Real.deriv_besselJ _ (mul_pos hμ hr), radialEigenmode_apply]
  field_simp [hμ.ne', hr.ne']

private lemma norm_iteratedFDeriv_sectorSlitHarmonic_smul (ν α : ℝ) {t : ℝ} (ht : 0 < t)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ sectorSlitPlane) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (sectorSlitHarmonic ν α) (t • u)‖ =
      t ^ (ν - (i : ℝ)) * ‖iteratedFDeriv ℝ i (sectorSlitHarmonic ν α) u‖ := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 t ht.ne')
  have he_apply (z : EuclideanSpace ℝ (Fin 2)) : e z = t • z := rfl
  have hlhs : iteratedFDeriv ℝ i (sectorSlitHarmonic ν α ∘ e) u =
      (t ^ i) • iteratedFDeriv ℝ i (sectorSlitHarmonic ν α) (t • u) := by
    have h1 := e.iteratedFDerivWithin_comp_right (sectorSlitHarmonic ν α) uniqueDiffOn_univ
      (mem_univ (e u)) i
    simp only [preimage_univ, iteratedFDerivWithin_univ] at h1; rw [h1, he_apply]; ext m
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearEquiv.coe_coe, he_apply, smul_apply]
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      using (iteratedFDeriv ℝ i (sectorSlitHarmonic ν α) (t • u)).map_smul_univ (fun _ ↦ t) m
  have heq : (t ^ i) • iteratedFDeriv ℝ i (sectorSlitHarmonic ν α) (t • u) =
      (t ^ ν) • iteratedFDeriv ℝ i (sectorSlitHarmonic ν α) u := by
    rw [← hlhs, show (sectorSlitHarmonic ν α ∘ e) = (t ^ ν) • sectorSlitHarmonic ν α from
      funext fun z ↦ sectorSlitHarmonic_smul_pos ν α ht z,
      iteratedFDeriv_const_smul_apply (contDiffAt_sectorSlitHarmonic ν α hu)]
  have hti : 0 < t ^ i := pow_pos ht i; have hnorm := congrArg norm heq
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hti.le,
    Real.norm_of_nonneg (Real.rpow_nonneg ht.le ν)] at hnorm
  rw [← show t ^ ν / t ^ i = t ^ (ν - (i : ℝ)) by rw [Real.rpow_sub ht, Real.rpow_natCast]]
  field_simp [hti.ne']; linarith
private def thickenedArc (α ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 + p.2) ''
    ((polarPoint 1 '' Icc α (2 * Real.pi - α)) ×ˢ closedBall 0 ρ)
private lemma isCompact_thickenedArc (α ρ : ℝ) : IsCompact (thickenedArc α ρ) :=
  ((isCompact_Icc.image (continuous_polarPoint.comp
    (continuous_const.prodMk continuous_id))).prod (isCompact_closedBall 0 ρ)).image continuous_add
private lemma thickenedArc_subset_sectorSlitPlane {α ρ : ℝ} (hα0 : 0 < α) (hαpi : α ≤ Real.pi / 2)
    (hρ : ρ ≤ (1 / 2) * Real.sin α) : thickenedArc α ρ ⊆ sectorSlitPlane := by
  rintro _ ⟨⟨_, v⟩, ⟨⟨ψ, hψ, rfl⟩, hv⟩, rfl⟩
  have hs_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hv_le : ‖v‖ ≤ (1 / 2) * Real.sin α := (mem_closedBall_zero_iff.mp hv).trans hρ
  have hv_sq : (v 0) ^ 2 + (v 1) ^ 2 = ‖v‖ ^ 2 := by
    rw [← norm_toComplexEquiv, Complex.sq_norm, Complex.normSq_apply, toComplexEquiv_apply_re,
      toComplexEquiv_apply_im]; ring
  have hv_bd : ‖v‖ ^ 2 ≤ (1 / 4) * Real.sin α ^ 2 := by
    nlinarith [norm_nonneg v, sq_nonneg ((1 / 2) * Real.sin α - ‖v‖)]
  by_contra hnot; rw [mem_sectorSlitPlane_iff, not_or, not_lt, Decidable.not_not] at hnot
  have hu0 : 0 ≤ Real.cos ψ + v 0 := by simpa [polarPoint_apply_zero] using hnot.1
  have hv1 : v 1 = -Real.sin ψ := by
    linarith [show Real.sin ψ + v 1 = 0 by simpa [polarPoint_apply_one] using hnot.2]
  rw [hv1] at hv_sq
  by_cases hcos : Real.cos ψ ≤ 0
  · nlinarith [Real.cos_sq_add_sin_sq ψ, Real.sin_sq_le_one α,
      mul_nonneg hu0 (show 0 ≤ v 0 - Real.cos ψ by linarith)]
  · push Not at hcos
    have hcos_le : Real.cos ψ ≤ Real.cos α := by
      by_cases hle_pi : ψ ≤ Real.pi
      · exact Real.cos_le_cos_of_nonneg_of_le_pi hα0.le hle_pi hψ.1
      · rw [← show Real.cos (2 * Real.pi - ψ) = Real.cos ψ by
          rw [sub_eq_neg_add, Real.cos_add_two_pi, Real.cos_neg]]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hα0.le (by linarith) (by linarith [hψ.2])
    nlinarith [Real.cos_sq_add_sin_sq ψ, Real.cos_sq_add_sin_sq α, sq_pos_of_pos hs_pos,
      sq_nonneg (v 0), mul_nonneg (sub_nonneg.mpr hcos_le)
        (show 0 ≤ Real.cos α + Real.cos ψ by linarith)]
private lemma exists_bound_sectorSlitHarmonic_thickenedArc (ν θ : ℝ) {α ρ : ℝ}
    (hα0 : 0 < α) (hαpi : α ≤ Real.pi / 2) (hρ : ρ ≤ (1 / 2) * Real.sin α) (i : ℕ) :
    ∃ M > 0, ∀ u ∈ thickenedArc α ρ, ‖iteratedFDeriv ℝ i (sectorSlitHarmonic ν θ) u‖ ≤ M := by
  have hcont := (ContinuousOn.continuousOn_iteratedFDeriv
    (contDiffOn_sectorSlitHarmonic ν θ (n := (⊤ : ℕ∞))) isOpen_sectorSlitPlane
    (WithTop.coe_le_coe.mpr le_top) (k := i)).norm
  obtain ⟨B, hB⟩ := (isCompact_thickenedArc α ρ).exists_bound_of_continuousOn
    (hcont.mono (thickenedArc_subset_sectorSlitPlane hα0 hαpi hρ))
  refine ⟨max B 1, by positivity, fun u hu ↦ ?_⟩
  have hBu := hB u hu; rw [Real.norm_of_nonneg (norm_nonneg _)] at hBu
  exact hBu.trans (le_max_left B 1)
private lemma exists_norm_iteratedFDeriv_sectorSlitHarmonic_le (ν : ℝ) (i : ℕ) :
    ∃ C > 0, ∀ x ∈ sectorSlitPlane,
      ‖iteratedFDeriv ℝ i (sectorSlitHarmonic ν 0) x‖ ≤ C * ‖x‖ ^ (ν - (i : ℝ)) := by
  have hα0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hαpi : Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hρ : (0 : ℝ) ≤ (1 / 2) * Real.sin (Real.pi / 4) :=
    mul_nonneg (by positivity) (Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])).le
  obtain ⟨M₁, hM₁_pos, hM₁⟩ :=
    exists_bound_sectorSlitHarmonic_thickenedArc ν (Real.pi / 4) hα0 hαpi hρ i
  obtain ⟨M₂, _, hM₂⟩ :=
    exists_bound_sectorSlitHarmonic_thickenedArc ν (-(Real.pi / 4)) hα0 hαpi hρ i
  refine ⟨max M₁ M₂, lt_max_of_lt_left hM₁_pos, fun x hx ↦ ?_⟩
  have hr : 0 < ‖x‖ := norm_pos_of_mem_sectorSlitPlane hx
  have hφ := sectorAngle_mem_Ioo_of_mem_sectorSlitPlane hx
  have hcase (θ M : ℝ) (hM_le : M ≤ max M₁ M₂)
      (hM_bd : ∀ u ∈ thickenedArc (Real.pi / 4) 0,
        ‖iteratedFDeriv ℝ i (sectorSlitHarmonic ν θ) u‖ ≤ M)
      (hψ : sectorAngle x + θ ∈ Icc (Real.pi / 4) (2 * Real.pi - Real.pi / 4)) :
      ‖iteratedFDeriv ℝ i (sectorSlitHarmonic ν 0) x‖ ≤ max M₁ M₂ * ‖x‖ ^ (ν - (i : ℝ)) := by
    have hψ_ioo : sectorAngle x + θ ∈ Ioo 0 (2 * Real.pi) :=
      ⟨by linarith [hψ.1, Real.pi_pos], by linarith [hψ.2, Real.pi_pos]⟩
    have hcont_ang : ContinuousAt (fun z ↦ sectorAngle z + θ) x :=
      ((contDiffAt_sectorAngle hx (n := 1)).continuousAt).add continuousAt_const
    have hev : sectorSlitHarmonic ν 0 =ᶠ[𝓝 x] fun z ↦ sectorSlitHarmonic ν θ (sectorRotation θ z) :=
      by filter_upwards [isOpen_sectorSlitPlane.mem_nhds hx,
        hcont_ang.preimage_mem_nhds (isOpen_Ioo.mem_nhds hψ_ioo)] with z hz hzθ
         have hrot : sectorRotation θ z = polarPoint ‖z‖ (sectorAngle z + θ) := by
           conv_lhs => rw [← polarPoint_norm_sectorAngle z]; rw [sectorRotation_polarPoint]
         rw [sectorSlitHarmonic_apply, sub_zero, sectorSlitHarmonic_apply,
           (sectorRotation θ).norm_map, hrot,
           sectorAngle_polarPoint (norm_pos_of_mem_sectorSlitPlane hz) hzθ, add_sub_cancel_right]
    rw [hev.iteratedFDeriv ℝ i |>.eq_of_nhds]
    change ‖iteratedFDeriv ℝ i (sectorSlitHarmonic ν θ ∘ sectorRotation θ) x‖ ≤ _
    rw [(sectorRotation θ).norm_iteratedFDeriv_comp_right]
    let u := polarPoint 1 (sectorAngle x + θ)
    have hrot_eq : sectorRotation θ x = ‖x‖ • u := by
      conv_lhs => rw [← polarPoint_norm_sectorAngle x]
      rw [sectorRotation_polarPoint]; ext j; fin_cases j <;> simp [u]
    have hu_arc : u ∈ thickenedArc (Real.pi / 4) 0 :=
      ⟨(u, 0), ⟨⟨sectorAngle x + θ, hψ, rfl⟩, mem_closedBall_self le_rfl⟩, add_zero u⟩
    rw [hrot_eq, norm_iteratedFDeriv_sectorSlitHarmonic_smul ν θ hr
      (thickenedArc_subset_sectorSlitPlane hα0 hαpi hρ hu_arc) i, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM_bd u hu_arc).trans hM_le) (Real.rpow_nonneg hr.le _)
  by_cases hle : sectorAngle x ≤ Real.pi
  · exact hcase (Real.pi / 4) M₁ (le_max_left _ _) hM₁
      ⟨by linarith [hφ.1], by linarith [Real.pi_pos]⟩
  · exact hcase (-(Real.pi / 4)) M₂ (le_max_right _ _) hM₂
      ⟨by linarith [Real.pi_pos], by linarith [hφ.2]⟩
private lemma exists_norm_iteratedFDeriv_smul_mul_besselReduced_le (ν μ c R : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h U)
    (Mh : ℕ → ℝ) (hMh_pos : ∀ i, 0 < Mh i) (j : ℕ) :
    ∃ K > 0, ∀ z ∈ U, z ∈ closedBall 0 R → ∀ {r : ℝ}, 0 < r → r ≤ 1 →
      (∀ i ≤ j, ‖iteratedFDeriv ℝ i h z‖ ≤ Mh i * r ^ (ν - (i : ℝ))) →
      ‖iteratedFDeriv ℝ j
        (c • fun y ↦ h y * Real.besselJOrderReduced ν (μ ^ 2 * ‖y‖ ^ 2)) z‖ ≤
        K * r ^ (ν - (j : ℝ)) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.besselJOrderReduced ν (μ ^ 2 * ‖y‖ ^ 2)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    (Real.contDiff_besselJOrderReduced ν).comp (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hg_ball (i : ℕ) : ∃ B > 0, ∀ y ∈ closedBall 0 R, ‖iteratedFDeriv ℝ i g y‖ ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall 0 R).exists_bound_of_continuousOn
      (hg_cd.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm.continuousOn
    refine ⟨max B 1, by positivity, fun y hy ↦ ?_⟩
    rw [← Real.norm_of_nonneg (norm_nonneg (iteratedFDeriv ℝ i g y))]
    exact (hB y hy).trans (le_max_left B 1)
  choose Bg hBg_pos hBg using hg_ball
  let S : ℝ := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Mh i * Bg (j - i)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMh_pos i).le) (hBg_pos (j - i)).le
  refine ⟨(|c| + 1) * (S + 1), mul_pos (by positivity) (by linarith),
    fun z hzU hzR {r} hr0 hr1 hh_bd ↦ ?_⟩
  have hle_j : ((j : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hprod_cd : ContDiffAt ℝ j (fun y ↦ h y * g y) z :=
    ((hh.contDiffAt (hU.mem_nhds hzU)).of_le hle_j).mul (hg_cd.contDiffAt.of_le hle_j)
  rw [iteratedFDeriv_const_smul_apply hprod_cd, norm_smul, Real.norm_eq_abs]
  have hle_prod : ‖iteratedFDeriv ℝ j (fun y ↦ h y * g y) z‖ ≤ ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i h z‖ * ‖iteratedFDeriv ℝ (j - i) g z‖ := by
    have h0 := norm_iteratedFDerivWithin_mul_le hh hg_cd.contDiffOn hU.uniqueDiffOn hzU hle_j
    rw [iteratedFDerivWithin_of_isOpen j hU hzU] at h0
    refine h0.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [iteratedFDerivWithin_of_isOpen i hU hzU, iteratedFDerivWithin_of_isOpen (j - i) hU hzU]
  have hsum_le : ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i h z‖ * ‖iteratedFDeriv ℝ (j - i) g z‖ ≤
      S * r ^ (ν - (j : ℝ)) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hrpow : r ^ (ν - (i : ℝ)) ≤ r ^ (ν - (j : ℝ)) := by
      rw [show ν - (i : ℝ) = (ν - (j : ℝ)) + ((j - i : ℕ) : ℝ) by push_cast [hij]; ring,
        Real.rpow_add hr0, Real.rpow_natCast]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hr0.le _) (pow_le_one₀ hr0.le hr1)
    have h1 := mul_le_mul (hh_bd i hij) (hBg (j - i) z hzR) (norm_nonneg _)
      (mul_nonneg (hMh_pos i).le (Real.rpow_nonneg hr0.le _))
    calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i h z‖ * ‖iteratedFDeriv ℝ (j - i) g z‖
        ≤ (j.choose i : ℝ) * Mh i * Bg (j - i) * r ^ (ν - (i : ℝ)) := by
          linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (j.choose i))]
      _ ≤ (j.choose i : ℝ) * Mh i * Bg (j - i) * r ^ (ν - (j : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMh_pos i).le) (hBg_pos (j - i)).le)
  calc |c| * ‖iteratedFDeriv ℝ j (fun y ↦ h y * g y) z‖
      ≤ |c| * (S * r ^ (ν - (j : ℝ))) :=
        mul_le_mul_of_nonneg_left (hle_prod.trans hsum_le) (abs_nonneg _)
    _ ≤ (|c| + 1) * (S + 1) * r ^ (ν - (j : ℝ)) := by
        have hr_nn := Real.rpow_nonneg hr0.le (ν - (j : ℝ))
        have h1 : |c| * S ≤ (|c| + 1) * (S + 1) := by nlinarith [abs_nonneg c]
        nlinarith
/-- Arbitrary-order Fréchet derivative bound on `sectorSlitPlane ∩ {‖x‖ ≤ 1}` (line 408). -/
theorem exists_norm_iteratedFDeriv_sectorEigenfunction_le {ω : ℝ} (hω : 0 ≤ ω) (k m j : ℕ) :
    ∃ C > 0, ∀ x ∈ sectorSlitPlane, ‖x‖ ≤ 1 →
      ‖iteratedFDeriv ℝ j (sectorEigenfunction ω k m) x‖ ≤
        C * ‖x‖ ^ (sectorOrder ω k - (j : ℝ)) := by
  let ν := sectorOrder ω k; let μ := sectorEigenfreq ω k m
  choose Ch hCh_pos hCh using fun i ↦ exists_norm_iteratedFDeriv_sectorSlitHarmonic_le ν i
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_iteratedFDeriv_smul_mul_besselReduced_le ν μ
    ((μ / 2) ^ ν) 1 isOpen_sectorSlitPlane (contDiffOn_sectorSlitHarmonic ν 0) Ch hCh_pos j
  refine ⟨C, hC_pos, fun x hx hx1 ↦ ?_⟩
  rw [show sectorEigenfunction ω k m = ((μ / 2) ^ ν) • fun y ↦ sectorSlitHarmonic ν 0 y *
      Real.besselJOrderReduced ν (μ ^ 2 * ‖y‖ ^ 2) from
    funext (sectorEigenfunction_eq_mul_besselJOrderReduced hω k m)]
  exact hC x hx (by simpa using hx1) (norm_pos_of_mem_sectorSlitPlane hx) hx1 fun i _ ↦ hCh i x hx
/-- Arbitrary-order Fréchet derivative bound on `sectorDomain ω`. -/
theorem exists_norm_iteratedFDeriv_sectorEigenfunction_sectorDomain_le {ω : ℝ} (hω : 0 ≤ ω)
    (k m j : ℕ) : ∃ C > 0, ∀ x ∈ sectorDomain ω,
      ‖iteratedFDeriv ℝ j (sectorEigenfunction ω k m) x‖ ≤
        C * ‖x‖ ^ (sectorOrder ω k - (j : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_iteratedFDeriv_sectorEigenfunction_le hω k m j
  exact ⟨C, hC, fun x hx ↦ by rw [mem_sectorDomain_iff] at hx; exact hbd x hx.1 hx.2.1.le⟩
/-- First Fréchet derivative bound `‖fderiv ℝ u_{ν_k, m} x‖ ≤ C ‖x‖^{ν_k - 1}` (line 398). -/
theorem exists_norm_fderiv_sectorEigenfunction_le {ω : ℝ} (hω : 0 ≤ ω) (k m : ℕ) :
    ∃ C > 0, ∀ x ∈ sectorDomain ω,
      ‖fderiv ℝ (sectorEigenfunction ω k m) x‖ ≤ C * ‖x‖ ^ (sectorOrder ω k - 1) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_iteratedFDeriv_sectorEigenfunction_sectorDomain_le hω k m 1
  exact ⟨C, hC, fun x hx ↦ by simpa [norm_iteratedFDeriv_one] using hbd x hx⟩
/-- Euclidean gradient singularity bound `‖∇ u_{ν_k, m}(x)‖ ≤ C ‖x‖^{ν_k - 1}` (line 398). -/
theorem exists_norm_gradient_sectorEigenfunction_le {ω : ℝ} (hω : 0 ≤ ω) (k m : ℕ) :
    ∃ C > 0, ∀ x ∈ sectorDomain ω,
      ‖∇ (sectorEigenfunction ω k m) x‖ ≤ C * ‖x‖ ^ (sectorOrder ω k - 1) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_fderiv_sectorEigenfunction_le hω k m
  exact ⟨C, hC, fun x hx ↦ by rw [TauCeti.norm_gradient_eq_norm_fderiv]; exact hbd x hx⟩
/-- Multi-index partial derivative bound `|D^{(α₁, α₂)} u_{ν_k, m}(x)| ≤ C ‖x‖^{ν_k - |α|}`. -/
theorem exists_abs_partialDeriv_sectorEigenfunction_le {ω : ℝ} (hω : 0 ≤ ω) (k m α₁ α₂ : ℕ) :
    ∃ C > 0, ∀ x ∈ sectorDomain ω,
      |iteratedFDeriv ℝ (α₁ + α₂) (sectorEigenfunction ω k m) x
          (Fin.append (fun _ : Fin α₁ ↦ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))
            (fun _ : Fin α₂ ↦ (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))))| ≤
        C * ‖x‖ ^ (sectorOrder ω k - ((α₁ + α₂ : ℕ) : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ :=
    exists_norm_iteratedFDeriv_sectorEigenfunction_sectorDomain_le hω k m (α₁ + α₂)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  let v := Fin.append (fun _ : Fin α₁ ↦ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))
    (fun _ : Fin α₂ ↦ (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)))
  have hv_le (i : Fin (α₁ + α₂)) : ‖v i‖ ≤ 1 :=
    Fin.addCases (m := α₁) (n := α₂) (motive := fun i ↦ ‖v i‖ ≤ 1)
      (fun _ ↦ by simp [v, Fin.append_left, ← norm_toComplexEquiv])
      (fun _ ↦ by simp [v, Fin.append_right, ← norm_toComplexEquiv]) i
  calc |iteratedFDeriv ℝ (α₁ + α₂) (sectorEigenfunction ω k m) x v|
      ≤ ‖iteratedFDeriv ℝ (α₁ + α₂) (sectorEigenfunction ω k m) x‖ * ∏ i, ‖v i‖ :=
        (iteratedFDeriv ℝ (α₁ + α₂) (sectorEigenfunction ω k m) x).le_opNorm v
    _ ≤ ‖iteratedFDeriv ℝ (α₁ + α₂) (sectorEigenfunction ω k m) x‖ * 1 :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hv_le i)
          (norm_nonneg _)
    _ ≤ C * ‖x‖ ^ (sectorOrder ω k - ((α₁ + α₂ : ℕ) : ℝ)) := by rw [mul_one]; exact hbd x hx
/-- Relative ball-radius factor `c_ω = (1 / 3) sin(min(π - ω / 2, π / 2))` for `ω ∈ (0, 2π)`. -/
def sectorBallRadiusFactor (ω : ℝ) : ℝ := (1 / 3) * Real.sin (min (Real.pi - ω / 2) (Real.pi / 2))
/-- Unapplied unfolding of `sectorBallRadiusFactor`. -/
theorem sectorBallRadiusFactor_def : sectorBallRadiusFactor =
    fun ω : ℝ ↦ (1 / 3) * Real.sin (min (Real.pi - ω / 2) (Real.pi / 2)) := by rfl
@[simp, grind =] theorem sectorBallRadiusFactor_apply (ω : ℝ) :
    sectorBallRadiusFactor ω = (1 / 3) * Real.sin (min (Real.pi - ω / 2) (Real.pi / 2)) := by rfl
/-- For `ω ∈ (0, 2π)`, `sectorBallRadiusFactor ω ∈ (0, 1 / 2)`. -/
theorem sectorBallRadiusFactor_mem_Ioo {ω : ℝ} (hω : ω ∈ Ioo 0 (2 * Real.pi)) :
    sectorBallRadiusFactor ω ∈ Ioo 0 (1 / 2) := by
  rw [sectorBallRadiusFactor_apply]
  have hsin_pos : 0 < Real.sin (min (Real.pi - ω / 2) (Real.pi / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (lt_min (by linarith [hω.2]) (by positivity))
      ((min_le_right _ _).trans_lt (by linarith [Real.pi_pos]))
  exact ⟨by positivity, by linarith [Real.sin_le_one (min (Real.pi - ω / 2) (Real.pi / 2))]⟩
/-- Rotated-slit global extension of `sectorEigenfunction ω k m` across both straight legs. -/
def rotatedSectorEigenfunction (ω : ℝ) (k m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (sectorEigenfreq ω k m / 2) ^ (sectorOrder ω k) *
    (sectorSlitHarmonic (sectorOrder ω k) (Real.pi - ω / 2)
        (sectorRotation (Real.pi - ω / 2) x) *
      Real.besselJOrderReduced (sectorOrder ω k) (sectorEigenfreq ω k m ^ 2 * ‖x‖ ^ 2))
/-- Unapplied unfolding of `rotatedSectorEigenfunction`. -/
theorem rotatedSectorEigenfunction_def : rotatedSectorEigenfunction = fun ω k m x ↦
    (sectorEigenfreq ω k m / 2) ^ (sectorOrder ω k) *
      (sectorSlitHarmonic (sectorOrder ω k) (Real.pi - ω / 2)
          (sectorRotation (Real.pi - ω / 2) x) *
        Real.besselJOrderReduced (sectorOrder ω k) (sectorEigenfreq ω k m ^ 2 * ‖x‖ ^ 2)) := by rfl
@[simp, grind =] theorem rotatedSectorEigenfunction_apply (ω : ℝ) (k m : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : rotatedSectorEigenfunction ω k m x =
      (sectorEigenfreq ω k m / 2) ^ (sectorOrder ω k) *
        (sectorSlitHarmonic (sectorOrder ω k) (Real.pi - ω / 2)
            (sectorRotation (Real.pi - ω / 2) x) *
          Real.besselJOrderReduced (sectorOrder ω k) (sectorEigenfreq ω k m ^ 2 * ‖x‖ ^ 2)) := by
  rfl
/-- Agreement of `rotatedSectorEigenfunction ω k m` with `sectorEigenfunction ω k m` on `Ω_R`. -/
theorem rotatedSectorEigenfunction_eq_on_sectorDomainRadius {ω : ℝ} (hω : ω ∈ Ioo 0 (2 * Real.pi))
    (R : ℝ) (k m : ℕ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ sectorDomainRadius R ω) :
    rotatedSectorEigenfunction ω k m x = sectorEigenfunction ω k m x := by
  have hr : 0 < ‖x‖ := norm_pos_of_mem_sectorSlitPlane hx.1
  have hφ0 : 0 < sectorAngle x := (sectorAngle_mem_Ioo_of_mem_sectorSlitPlane hx.1).1
  have hψ : sectorAngle x + (Real.pi - ω / 2) ∈ Ioo 0 (2 * Real.pi) :=
    ⟨by linarith [hω.2], by linarith [hω.2, hx.2.2]⟩
  have hrot : sectorRotation (Real.pi - ω / 2) x =
      polarPoint ‖x‖ (sectorAngle x + (Real.pi - ω / 2)) := by
    conv_lhs => rw [← polarPoint_norm_sectorAngle x]; rw [sectorRotation_polarPoint]
  rw [rotatedSectorEigenfunction_apply, sectorEigenfunction_eq_mul_besselJOrderReduced hω.1.le,
    sectorSlitHarmonic_apply, (sectorRotation _).norm_map, hrot,
    sectorAngle_polarPoint hr hψ, add_sub_cancel_right, sectorSlitHarmonic_apply, sub_zero]
/-- Agreement of `rotatedSectorEigenfunction ω k m` with `sectorEigenfunction ω k m` on `Ω`. -/
theorem rotatedSectorEigenfunction_eq_on_sectorDomain {ω : ℝ} (hω : ω ∈ Ioo 0 (2 * Real.pi))
    (k m : ℕ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ sectorDomain ω) :
    rotatedSectorEigenfunction ω k m x = sectorEigenfunction ω k m x := by
  rw [sectorDomain_def] at hx; exact rotatedSectorEigenfunction_eq_on_sectorDomainRadius hω 1 k m hx
private lemma sectorBallRadiusFactor_bounds {ω : ℝ} (hω : ω ∈ Ioo 0 (2 * Real.pi)) :
    0 < min (Real.pi - ω / 2) (Real.pi / 2) ∧
      sectorBallRadiusFactor ω ≤ (1 / 2) * Real.sin (min (Real.pi - ω / 2) (Real.pi / 2)) := by
  have hα0 : 0 < min (Real.pi - ω / 2) (Real.pi / 2) := lt_min (by linarith [hω.2]) (by positivity)
  have hlt : min (Real.pi - ω / 2) (Real.pi / 2) < Real.pi :=
    (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  refine ⟨hα0, ?_⟩; rw [sectorBallRadiusFactor_apply]
  linarith [Real.sin_pos_of_pos_of_lt_pi hα0 hlt]
private lemma rotated_ball_mem_thickenedArc {ω R : ℝ} (hω : ω ∈ Ioo 0 (2 * Real.pi))
    {x z : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ sectorDomainRadius R ω)
    (hz : z ∈ ball x (sectorBallRadiusFactor ω * ‖x‖)) :
    ‖x‖⁻¹ • sectorRotation (Real.pi - ω / 2) z ∈
      thickenedArc (min (Real.pi - ω / 2) (Real.pi / 2)) (sectorBallRadiusFactor ω) ∧
      ‖x‖⁻¹ • sectorRotation (Real.pi - ω / 2) z ∈ sectorSlitPlane ∧
      sectorRotation (Real.pi - ω / 2) z ∈ sectorSlitPlane ∧
      ‖z‖ ≤ (1 + sectorBallRadiusFactor ω) * ‖x‖ := by
  let δ := Real.pi - ω / 2; let α := min δ (Real.pi / 2)
  have hr : 0 < ‖x‖ := norm_pos_of_mem_sectorSlitPlane hx.1
  have hdist : ‖z - x‖ < sectorBallRadiusFactor ω * ‖x‖ := by simpa [dist_eq_norm] using hz
  let y₀ := polarPoint 1 (sectorAngle x + δ)
  have hy_eq : sectorRotation δ x = ‖x‖ • y₀ := by
    conv_lhs => rw [← polarPoint_norm_sectorAngle x]
    rw [sectorRotation_polarPoint]; ext j; fin_cases j <;> simp [y₀]
  have hφ0 : 0 < sectorAngle x := (sectorAngle_mem_Ioo_of_mem_sectorSlitPlane hx.1).1
  have hψ : sectorAngle x + δ ∈ Icc α (2 * Real.pi - α) := ⟨(min_le_left _ _).trans (by linarith),
    by dsimp [α, δ]; linarith [hx.2.2, min_le_left (Real.pi - ω / 2) (Real.pi / 2)]⟩
  let v := ‖x‖⁻¹ • (sectorRotation δ z - sectorRotation δ x)
  have hv_ball : v ∈ closedBall 0 (sectorBallRadiusFactor ω) := by
    rw [mem_closedBall_zero_iff]; dsimp [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← map_sub,
      (sectorRotation δ).norm_map, inv_mul_le_iff₀ hr]; linarith
  have hu_arc : ‖x‖⁻¹ • sectorRotation δ z ∈ thickenedArc α (sectorBallRadiusFactor ω) := by
    refine ⟨(y₀, v), ⟨⟨sectorAngle x + δ, hψ, rfl⟩, hv_ball⟩, ?_⟩
    dsimp [v, δ]; rw [smul_sub, hy_eq, inv_smul_smul₀ hr.ne', add_sub_cancel]
  obtain ⟨hα0, hρ⟩ := sectorBallRadiusFactor_bounds hω
  have hu_slit := thickenedArc_subset_sectorSlitPlane hα0 (min_le_right _ _) hρ hu_arc
  have hw_slit : sectorRotation δ z ∈ sectorSlitPlane := by
    rw [← smul_inv_smul₀ hr.ne' (sectorRotation δ z), mem_sectorSlitPlane_iff]
    exact (mem_sectorSlitPlane_iff.mp hu_slit).imp (mul_neg_of_pos_of_neg hr) (mul_ne_zero hr.ne')
  exact ⟨hu_arc, hu_slit, hw_slit, by linarith [norm_sub_norm_le z x]⟩
/-- Smoothness (`C^∞`) of `rotatedSectorEigenfunction ω k m` on `ball x (c_ω * ‖x‖)`. -/
theorem contDiffOn_rotatedSectorEigenfunction_ball {ω R : ℝ} (hω : ω ∈ Ioo 0 (2 * Real.pi))
    (k m : ℕ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ sectorDomainRadius R ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (rotatedSectorEigenfunction ω k m)
      (ball x (sectorBallRadiusFactor ω * ‖x‖)) := fun z hz ↦ by
  let δ := Real.pi - ω / 2; have hw_slit := (rotated_ball_mem_thickenedArc hω hx hz).2.2.1
  have hh_cd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y ↦ sectorSlitHarmonic (sectorOrder ω k) δ (sectorRotation δ y)) z :=
    (contDiffAt_sectorSlitHarmonic _ δ hw_slit).comp z (sectorRotation δ).contDiff.contDiffAt
  have hg_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.besselJOrderReduced (sectorOrder ω k) (sectorEigenfreq ω k m ^ 2 * ‖y‖ ^ 2)) z :=
    ((Real.contDiff_besselJOrderReduced _).comp
      (contDiff_const.mul (contDiff_norm_sq ℝ))).contDiffAt
  rw [funext (rotatedSectorEigenfunction_apply ω k m)]
  exact (contDiffAt_const.mul (hh_cd.mul hg_cd)).contDiffWithinAt
/-- Uniform local Whitney-ball derivative bound for `rotatedSectorEigenfunction ω k m` on `Ω`. -/
theorem exists_norm_iteratedFDeriv_rotatedSectorEigenfunction_ball_le {ω : ℝ}
    (hω : ω ∈ Ioo 0 (2 * Real.pi)) (k m J : ℕ) :
    ∃ C > 0, ∀ x ∈ sectorDomain ω, ∀ z ∈ ball x (sectorBallRadiusFactor ω * ‖x‖), ∀ j ≤ J,
      ‖iteratedFDeriv ℝ j (rotatedSectorEigenfunction ω k m) z‖ ≤
        C * ‖x‖ ^ (sectorOrder ω k - (j : ℝ)) := by
  let ν := sectorOrder ω k; let μ := sectorEigenfreq ω k m; let δ := Real.pi - ω / 2
  obtain ⟨hα0, hρ⟩ := sectorBallRadiusFactor_bounds hω
  let U : Set (EuclideanSpace ℝ (Fin 2)) := sectorRotation δ ⁻¹' sectorSlitPlane
  let hrot : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ sectorSlitHarmonic ν δ (sectorRotation δ y)
  have hh_cdU : ContDiffOn ℝ (⊤ : ℕ∞) hrot U :=
    (contDiffOn_sectorSlitHarmonic ν δ).comp (sectorRotation δ).contDiff.contDiffOn fun _ hy ↦ hy
  choose Mh hMh_pos hMh using fun i ↦
    exists_bound_sectorSlitHarmonic_thickenedArc ν δ hα0 (min_le_right _ _) hρ i
  have hU_open : IsOpen U := isOpen_sectorSlitPlane.preimage (sectorRotation δ).continuous
  choose Kj hKj_pos hKj using fun j ↦ exists_norm_iteratedFDeriv_smul_mul_besselReduced_le ν μ
    ((μ / 2) ^ ν) 2 hU_open hh_cdU Mh hMh_pos j
  let C : ℝ := ∑ j ∈ Finset.range (J + 1), Kj j
  refine ⟨C, Finset.sum_pos (fun j _ ↦ hKj_pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos J)⟩,
    fun x hx z hz j hj ↦ ?_⟩
  rw [sectorDomain_def] at hx
  obtain ⟨hu_arc, hu_slit, hzU, hz_le⟩ := rotated_ball_mem_thickenedArc hω hx hz
  have hr : 0 < ‖x‖ := norm_pos_of_mem_sectorSlitPlane hx.1
  have hz_ball2 : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    rw [mem_closedBall_zero_iff]; nlinarith [hx.2.1, (sectorBallRadiusFactor_mem_Ioo hω).2]
  have hh_bd (i : ℕ) (_ : i ≤ j) : ‖iteratedFDeriv ℝ i hrot z‖ ≤ Mh i * ‖x‖ ^ (ν - (i : ℝ)) := by
    change ‖iteratedFDeriv ℝ i (sectorSlitHarmonic ν δ ∘ sectorRotation δ) z‖ ≤ _
    rw [(sectorRotation δ).norm_iteratedFDeriv_comp_right,
      ← smul_inv_smul₀ hr.ne' (sectorRotation δ z),
      norm_iteratedFDeriv_sectorSlitHarmonic_smul ν δ hr hu_slit i, mul_comm]
    exact mul_le_mul_of_nonneg_right (hMh i _ hu_arc) (Real.rpow_nonneg hr.le _)
  have hmain : ‖iteratedFDeriv ℝ j (rotatedSectorEigenfunction ω k m) z‖ ≤
      Kj j * ‖x‖ ^ (ν - (j : ℝ)) := by
    rw [show rotatedSectorEigenfunction ω k m =
        ((μ / 2) ^ ν) • fun y ↦ hrot y * Real.besselJOrderReduced ν (μ ^ 2 * ‖y‖ ^ 2) from
      funext (rotatedSectorEigenfunction_apply ω k m)]
    exact hKj j z hzU hz_ball2 hr hx.2.1.le hh_bd
  exact hmain.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun l _ ↦ (hKj_pos l).le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    (Real.rpow_nonneg hr.le _))

private lemma hasDerivAt_polarPoint (r φ : ℝ) :
    HasDerivAt (polarPoint r) (r • !₂[-Real.sin φ, Real.cos φ]) φ := by
  have heq : polarPoint r = fun ψ : ℝ ↦
      (r * Real.cos ψ) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
        (r * Real.sin ψ) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
    ext ψ i; fin_cases i <;> simp
  have h1 : HasDerivAt (fun ψ : ℝ ↦ r * Real.cos ψ) (r * -Real.sin φ) φ :=
    (Real.hasDerivAt_cos φ).const_mul r
  have h2 : HasDerivAt (fun ψ : ℝ ↦ r * Real.sin ψ) (r * Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).const_mul r
  rw [heq]
  refine ((h1.smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).add
    (h2.smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)))).congr_deriv ?_
  ext i; fin_cases i <;> simp

private lemma rotatedSectorEigenfunction_polarPoint {ω : ℝ} (hω : 0 ≤ ω) (k m : ℕ) {r φ : ℝ}
    (hr : 0 < r) (hψ : φ + (Real.pi - ω / 2) ∈ Ioo 0 (2 * Real.pi)) :
    rotatedSectorEigenfunction ω k m (polarPoint r φ) = sectorEigenfunctionPolar ω k m r φ := by
  have hrot := sectorRotation_polarPoint (Real.pi - ω / 2) r φ
  rw [rotatedSectorEigenfunction_apply, sectorEigenfunctionPolar_apply, radialEigenmode_apply,
    angularEigenmode_apply, Real.besselJ_eq_rpow_mul_besselJOrderReduced,
    show sectorEigenfreq ω k m * r / 2 = (sectorEigenfreq ω k m / 2) * r by ring,
    Real.mul_rpow (div_nonneg (sectorEigenfreq_nonneg hω k m) zero_le_two) hr.le,
    sectorSlitHarmonic_apply, (sectorRotation _).norm_map, hrot, norm_polarPoint_of_nonneg hr.le,
    sectorAngle_polarPoint hr hψ, add_sub_cancel_right, mul_pow]
  ring

private lemma contDiffAt_rotatedSectorEigenfunction_polarPoint {ω : ℝ} (k m : ℕ) {r φ : ℝ}
    (hr : 0 < r) (hψ : φ + (Real.pi - ω / 2) ∈ Ioo 0 (2 * Real.pi)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (rotatedSectorEigenfunction ω k m) (polarPoint r φ) := by
  let δ := Real.pi - ω / 2
  have hw_slit : sectorRotation δ (polarPoint r φ) ∈ sectorSlitPlane := by
    rw [sectorRotation_polarPoint]; exact polarPoint_mem_sectorSlitPlane hr hψ
  have hh_cd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y ↦ sectorSlitHarmonic (sectorOrder ω k) δ (sectorRotation δ y)) (polarPoint r φ) :=
    (contDiffAt_sectorSlitHarmonic _ δ hw_slit).comp (polarPoint r φ)
      (sectorRotation δ).contDiff.contDiffAt
  have hg_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.besselJOrderReduced (sectorOrder ω k) (sectorEigenfreq ω k m ^ 2 * ‖y‖ ^ 2))
      (polarPoint r φ) :=
    ((Real.contDiff_besselJOrderReduced _).comp
      (contDiff_const.mul (contDiff_norm_sq ℝ))).contDiffAt
  rw [funext (rotatedSectorEigenfunction_apply ω k m)]
  exact contDiffAt_const.mul (hh_cd.mul hg_cd)

private lemma hasDerivAt_comp_polarPoint {f : EuclideanSpace ℝ (Fin 2) → ℝ} {r φ : ℝ}
    (hf : DifferentiableAt ℝ f (polarPoint r φ)) :
    HasDerivAt (fun ψ ↦ f (polarPoint r ψ))
      (r * ⟪∇ f (polarPoint r φ), !₂[-Real.sin φ, Real.cos φ]⟫_ℝ) φ := by
  refine (hf.hasFDerivAt.comp_hasDerivAt φ (hasDerivAt_polarPoint r φ)).congr_deriv ?_
  rw [map_smul, smul_eq_mul, ← inner_gradient_left]

/-- Cartesian normal-derivative Neumann boundary condition `∂u/∂n = 0` on both open straight legs
of `Γ_N` (`φ = 0` and `φ = ω`, eq. `(2.1)`, line 206) for the smooth rotated-slit extension
`rotatedSectorEigenfunction ω k m` (`ω ∈ (0, 2π)`, `r > 0`). -/
theorem inner_gradient_rotatedSectorEigenfunction_boundary {ω : ℝ} (hω : ω ∈ Ioo 0 (2 * Real.pi))
    (k m : ℕ) {r : ℝ} (hr : 0 < r) :
    ⟪∇ (rotatedSectorEigenfunction ω k m) (polarPoint r 0), !₂[0, -1]⟫_ℝ = 0 ∧
      ⟪∇ (rotatedSectorEigenfunction ω k m) (polarPoint r ω),
        !₂[-Real.sin ω, Real.cos ω]⟫_ℝ = 0 := by
  have hbd := deriv_sectorEigenfunctionPolar_boundary hω.1.ne' k m r
  have hpt (φ : ℝ) (hψ : φ + (Real.pi - ω / 2) ∈ Ioo 0 (2 * Real.pi))
      (hd : deriv (sectorEigenfunctionPolar ω k m r) φ = 0) :
      ⟪∇ (rotatedSectorEigenfunction ω k m) (polarPoint r φ),
        !₂[-Real.sin φ, Real.cos φ]⟫_ℝ = 0 := by
    have hdiff := (contDiffAt_rotatedSectorEigenfunction_polarPoint (ω := ω) k m hr hψ
      ).differentiableAt (by simp)
    have hev : (fun ψ ↦ rotatedSectorEigenfunction ω k m (polarPoint r ψ)) =ᶠ[𝓝 φ]
        sectorEigenfunctionPolar ω k m r := by
      filter_upwards [(isOpen_Ioo.preimage (continuous_id.add continuous_const)).mem_nhds hψ]
        with ψ hψ' using rotatedSectorEigenfunction_polarPoint hω.1.le k m hr hψ'
    have hmul : r * ⟪∇ (rotatedSectorEigenfunction ω k m) (polarPoint r φ),
        !₂[-Real.sin φ, Real.cos φ]⟫_ℝ = 0 := by
      rw [← (hasDerivAt_comp_polarPoint hdiff).deriv, hev.deriv_eq, hd]
    exact (mul_eq_zero.mp hmul).resolve_left hr.ne'
  refine ⟨?_, hpt ω ⟨by linarith [hω.1, Real.pi_pos], by linarith [hω.2]⟩ hbd.2⟩
  have h0 := hpt 0 ⟨by linarith [hω.2], by linarith [hω.1, Real.pi_pos]⟩ hbd.1
  have hvec : (!₂[0, -1] : EuclideanSpace ℝ (Fin 2)) = -!₂[-Real.sin 0, Real.cos 0] := by
    ext i; fin_cases i <;> simp
  rw [hvec, inner_neg_right, h0, neg_zero]

/-- Interior angular boundary limit of the normal/tangential derivative `∂u/∂n = 0` on `Γ_N`
(eq. `(2.1)`, line 206) for `sectorEigenfunction ω k m` across ALL `ω ∈ (0, 2π]` (including the
slit disk `ω = 2π`) and `r ∈ (0, 1)`. -/
theorem tendsto_inner_gradient_sectorEigenfunction_boundary {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi))
    (k m : ℕ) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    Tendsto (fun φ ↦
        ⟪∇ (sectorEigenfunction ω k m) (polarPoint r φ), !₂[-Real.sin φ, Real.cos φ]⟫_ℝ)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun φ ↦
        ⟪∇ (sectorEigenfunction ω k m) (polarPoint r φ), !₂[-Real.sin φ, Real.cos φ]⟫_ℝ)
      (𝓝[<] ω) (𝓝 0) := by
  let g (φ : ℝ) : ℝ :=
    radialEigenmode ω k m r * (-sectorOrder ω k * Real.sin (sectorOrder ω k * φ)) / r
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have heq : ∀ φ ∈ Ioo 0 ω,
      ⟪∇ (sectorEigenfunction ω k m) (polarPoint r φ), !₂[-Real.sin φ, Real.cos φ]⟫_ℝ = g φ := by
    intro φ hφ
    have hφ2π : φ ∈ Ioo 0 (2 * Real.pi) := ⟨hφ.1, hφ.2.trans_le hω.2⟩
    have hdiff : DifferentiableAt ℝ (sectorEigenfunction ω k m) (polarPoint r φ) :=
      ((contDiffOn_sectorEigenfunction_sectorSlitPlane hω.1.le k m).contDiffAt
        (isOpen_sectorSlitPlane.mem_nhds (polarPoint_mem_sectorSlitPlane hr.1 hφ2π))
        ).differentiableAt (by simp)
    have hev : (fun ψ ↦ sectorEigenfunction ω k m (polarPoint r ψ)) =ᶠ[𝓝 φ]
        sectorEigenfunctionPolar ω k m r := by
      filter_upwards [isOpen_Ioo.mem_nhds hφ2π] with ψ hψ using
        sectorEigenfunction_polarPoint hr.1 hψ ω k m
    have hd_pol : HasDerivAt (sectorEigenfunctionPolar ω k m r)
        (radialEigenmode ω k m r * (-sectorOrder ω k * Real.sin (sectorOrder ω k * φ))) φ := by
      rw [funext (sectorEigenfunctionPolar_apply ω k m r)]
      exact (hasDerivAt_angularEigenmode ω k φ).const_mul _
    have hmul : r * ⟪∇ (sectorEigenfunction ω k m) (polarPoint r φ),
        !₂[-Real.sin φ, Real.cos φ]⟫_ℝ =
        radialEigenmode ω k m r * (-sectorOrder ω k * Real.sin (sectorOrder ω k * φ)) := by
      rw [← (hasDerivAt_comp_polarPoint hdiff).deriv, hev.deriv_eq, hd_pol.deriv]
    rw [eq_div_iff hr.1.ne', mul_comm, hmul]
  have hg0 : g 0 = 0 := by dsimp [g]; simp
  have hgω : g ω = 0 := by
    dsimp [g]; rw [sectorOrder_apply, div_mul_cancel₀ _ hω.1.ne', Real.sin_nat_mul_pi]; simp
  refine ⟨?_, ?_⟩
  · refine ((hg_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hω.1) fun φ hφ ↦ (heq φ hφ).symm) |>.trans ?_
    rw [hg0]
  · refine ((hg_cont.continuousAt (x := ω)).tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hω.1) fun φ hφ ↦ (heq φ hφ).symm) |>.trans ?_
    rw [hgω]

end Papers.arxiv_2402_16589
end
