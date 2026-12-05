module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Doehring, Michael
   Schlottke-Lakemper, Gregor J. Gassner, Manuel Torrilhon, "Multirate Time-Integration based on
   Dynamic ODE Partitioning through Adaptively Refined Meshes for Compressible Fluid Dynamics",
   arXiv:2403.05144, https://arxiv.org/abs/2403.05144v1, DOI:
   https://doi.org/10.1016/j.jcp.2024.113223. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hyperbolic–Parabolic Balance Laws, Conservation Defects, and Viscous Flow Benchmarks

Formalizes Sections 1, 5, and 7.1 of Daniel Doehring, Michael Schlottke-Lakemper, Gregor J.
Gassner, and
Manuel Torrilhon, *Multirate Time-Integration based on Dynamic ODE Partitioning through Adaptively
Refined Meshes for Compressible Fluid Dynamics* (`arXiv:2403.05144v1`,
DOI `10.1016/j.jcp.2024.113223`) in Lean with standard axioms.

## Main declarations

- **Balance laws & validation**: `spatialDivergence`, `IsConservationLawSolution`,
  `linearAdvectionFlux`, `travelingWave`, `isConservationLawSolution_const`,
  `isConservationLawSolution_travelingWave`, `conservationError`, `conservationError_nonneg`,
  `conservationError_comm`, `conservationError_triangle`, `conservationError_eq_zero_iff`,
  `densityError`, `densityError_eq_zero_iff`.
- **Section 7.1**: `shearLayerRho`, `shearLayerVx`, `shearLayerVy`, `shearLayerPressure`,
  `shearLayerIC`, `shearLayerBenchmarkIC`, `continuous_shearLayerVx`, `shearLayerVx_one_sub`,
  `shearLayerVx_zero_eq_one`, `shearLayerVy_periodic`, `abs_shearLayerVx_lt_one`, `orszagTangRho`,
  `orszagTangVel`, `orszagTangPressure`, `orszagTangMagnetic`, `orszagTangIC`,
  `contDiff_orszagTangIC`, `spatialDivergence_orszagTangMagnetic`,
  `spatialDivergence_orszagTangVel`, `twentyNine_div_twenty_le_orszagTangPressure`, `curl3D`,
  `enstrophy`, `enstrophy_eq_zero_iff`, `taylorGreenVel`, `taylorGreenPressure`, `taylorGreenIC`,
  `curl3D_taylorGreenVel`, `spatialDivergence_taylorGreenVel`, `taylorGreenPressure_pos`.

## Source correspondence

- Section 1: `spatialDivergence`, `IsConservationLawSolution`,
  `isConservationLawSolution_const`, `isConservationLawSolution_travelingWave`.
- Section 5: `conservationError`, `densityError`.
- Section 7.1: `shearLayerIC`, `orszagTangIC`,
  `curl3D`, `enstrophy`, `taylorGreenIC`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2403_05144

section PrivateHelpers

private lemma tanh_eq_one_sub_two_div (x : ℝ) : Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hexp : 0 < Real.exp x := Real.exp_pos x
  rw [show 2 * x = x + x by ring, Real.exp_add, Real.exp_neg]; field_simp [hexp.ne']; ring
private lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [tanh_eq_one_sub_two_div, abs_lt]
  have hexp : 0 < Real.exp (2 * x) := Real.exp_pos (2 * x)
  have hpos : 0 < 2 / (Real.exp (2 * x) + 1) := by positivity
  have hlt : 2 / (Real.exp (2 * x) + 1) < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩
private lemma strictMono_tanh : StrictMono Real.tanh := fun a b hab ↦ by
  rw [tanh_eq_one_sub_two_div, tanh_eq_one_sub_two_div]
  have hexp : Real.exp (2 * a) < Real.exp (2 * b) := Real.exp_lt_exp.mpr (by linarith)
  linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by positivity) (by linarith :
    Real.exp (2 * a) + 1 < Real.exp (2 * b) + 1)]
private lemma continuous_tanh : Continuous Real.tanh := by
  rw [funext tanh_eq_one_sub_two_div]
  exact (ContDiff.continuous (𝕜 := ℝ) (n := (⊤ : WithTop ℕ∞))
    (by fun_prop (disch := intro x; positivity)))
private lemma abs_cos_mul_cos_le_one (a b : ℝ) : |Real.cos a * Real.cos b| ≤ 1 := by
  rw [abs_mul]
  simpa using mul_le_mul (Real.abs_cos_le_one a) (Real.abs_cos_le_one b) (abs_nonneg _) zero_le_one
private lemma deriv_const_mul_cos (c s₀ : ℝ) :
    deriv (fun s ↦ c * Real.cos s) s₀ = -c * Real.sin s₀ := by
  linarith [((Real.hasDerivAt_cos s₀).const_mul c).deriv]
private lemma deriv_const_mul_sin (c s₀ : ℝ) :
    deriv (fun s ↦ c * Real.sin s) s₀ = c * Real.cos s₀ :=
  ((Real.hasDerivAt_sin s₀).const_mul c).deriv
private lemma cos_two_mul_add_two_pi (u : ℝ) :
    Real.cos (2 * (u + 2 * Real.pi)) = Real.cos (2 * u) := by
  simpa [show 2 * (u + 2 * Real.pi) = 2 * u + (2 : ℕ) * (2 * Real.pi) by push_cast; ring] using
    Real.cos_add_nat_mul_two_pi (2 * u) 2
private lemma sin_two_mul_add_two_pi (u : ℝ) :
    Real.sin (2 * (u + 2 * Real.pi)) = Real.sin (2 * u) := by
  simpa [show 2 * (u + 2 * Real.pi) = 2 * u + (2 : ℕ) * (2 * Real.pi) by push_cast; ring] using
    Real.sin_add_nat_mul_two_pi (2 * u) 2

end PrivateHelpers

/-! ### 1. Hyperbolic–Parabolic Balance Laws and Integral Conservation Defect -/

section BalanceLawsAndValidation

/-- Coordinate spatial divergence $\nabla_x \cdot F(x) = \sum_i \partial_{x_i} F_i(x)$. -/
noncomputable def spatialDivergence {d : ℕ} (F : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, deriv (fun s ↦ F (Function.update x i s) i) (x i)
theorem spatialDivergence_def {d : ℕ} (F : (Fin d → ℝ) → Fin d → ℝ) :
    spatialDivergence F = fun x ↦ ∑ i : Fin d, deriv (fun s ↦ F (Function.update x i s) i) (x i) :=
  rfl
@[simp, grind =] theorem spatialDivergence_apply {d : ℕ} (F : (Fin d → ℝ) → Fin d → ℝ)
    (x : Fin d → ℝ) :
    spatialDivergence F x = ∑ i : Fin d, deriv (fun s ↦ F (Function.update x i s) i) (x i) := rfl
/-- Classical solution predicate for $\partial_t u_m + \nabla_x \cdot f_m(u, \nabla_x u) = 0$ on
$\mathbb{R} \times \mathbb{R}^d$, bundling `DifferentiableAt` regularity so `deriv`/`fderiv` are
well-defined. -/
def IsConservationLawSolution {d M : ℕ}
    (f : (Fin M → ℝ) → ((Fin d → ℝ) →L[ℝ] (Fin M → ℝ)) → Fin M → Fin d → ℝ)
    (u : ℝ → (Fin d → ℝ) → Fin M → ℝ) : Prop :=
  ∀ (t : ℝ) (x : Fin d → ℝ), DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (u t) x ∧
    (∀ (m : Fin M) (i : Fin d), DifferentiableAt ℝ
      (fun s ↦ f (u t (Function.update x i s)) (fderiv ℝ (u t) (Function.update x i s)) m i)
      (x i)) ∧
    ∀ m : Fin M, deriv (fun s ↦ u s x m) t +
      spatialDivergence (fun y ↦ f (u t y) (fderiv ℝ (u t) y) m) x = 0
@[simp, grind =] theorem isConservationLawSolution_iff {d M : ℕ}
    (f : (Fin M → ℝ) → ((Fin d → ℝ) →L[ℝ] (Fin M → ℝ)) → Fin M → Fin d → ℝ)
    (u : ℝ → (Fin d → ℝ) → Fin M → ℝ) :
    IsConservationLawSolution f u ↔ ∀ (t : ℝ) (x : Fin d → ℝ),
      DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (u t) x ∧
      (∀ (m : Fin M) (i : Fin d), DifferentiableAt ℝ
        (fun s ↦ f (u t (Function.update x i s)) (fderiv ℝ (u t) (Function.update x i s)) m i)
        (x i)) ∧
      ∀ m : Fin M, deriv (fun s ↦ u s x m) t +
        spatialDivergence (fun y ↦ f (u t y) (fderiv ℝ (u t) y) m) x = 0 := Iff.rfl
/-- Constant states $u(t, x) = u_0$ satisfy `IsConservationLawSolution` for any flux $f$. -/
theorem isConservationLawSolution_const {d M : ℕ}
    (f : (Fin M → ℝ) → ((Fin d → ℝ) →L[ℝ] (Fin M → ℝ)) → Fin M → Fin d → ℝ) (u₀ : Fin M → ℝ) :
    IsConservationLawSolution f (fun _ _ ↦ u₀) := fun _ _ ↦ by
  have hfderiv : ∀ y : Fin d → ℝ, fderiv ℝ (fun _ : Fin d → ℝ ↦ u₀) y = 0 :=
    fun _ ↦ fderiv_const_apply u₀
  exact ⟨differentiableAt_const u₀, differentiableAt_const u₀,
    fun _ _ ↦ by simp only [hfderiv]; exact differentiableAt_const _, fun _ ↦ by simp [hfderiv]⟩
/-- Constant-velocity linear advection flux $f_m(w, \nabla w) = w_m a$ on $\mathbb{R}^d$. -/
def linearAdvectionFlux {d M : ℕ} (a : Fin d → ℝ) :
    (Fin M → ℝ) → ((Fin d → ℝ) →L[ℝ] (Fin M → ℝ)) → Fin M → Fin d → ℝ := fun w _ m i ↦ w m * a i
@[simp, grind =] theorem linearAdvectionFlux_apply {d M : ℕ} (a : Fin d → ℝ) (w : Fin M → ℝ)
    (Du : (Fin d → ℝ) →L[ℝ] (Fin M → ℝ)) (m : Fin M) (i : Fin d) :
    linearAdvectionFlux a w Du m i = w m * a i := rfl
/-- Traveling-wave state $u(t, x) = g(x - t a)$ for initial field $g$ and velocity $a$. -/
def travelingWave {d M : ℕ} (g : (Fin d → ℝ) → Fin M → ℝ) (a : Fin d → ℝ)
    (t : ℝ) (x : Fin d → ℝ) : Fin M → ℝ := g (x - t • a)
@[simp, grind =] theorem travelingWave_apply {d M : ℕ} (g : (Fin d → ℝ) → Fin M → ℝ)
    (a : Fin d → ℝ) (t : ℝ) (x : Fin d → ℝ) : travelingWave g a t x = g (x - t • a) := rfl
/-- Differentiable traveling waves $u(t, x) = g(x - t a)$ satisfy linear advection. -/
theorem isConservationLawSolution_travelingWave {d M : ℕ}
    {g : (Fin d → ℝ) → Fin M → ℝ} (hg : Differentiable ℝ g) (a : Fin d → ℝ) :
    IsConservationLawSolution (linearAdvectionFlux a) (travelingWave g a) := fun t x ↦ by
  let z : Fin d → ℝ := x - t • a
  have hshift_t : HasDerivAt (fun s : ℝ ↦ x - s • a) (-a) t := hasDerivAt_pi.mpr fun j ↦ by
    simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using
      (((hasDerivAt_id t).mul_const (a j)).const_sub (x j))
  have htime : HasDerivAt (fun s ↦ g (x - s • a)) (fderiv ℝ g z (-a)) t :=
    (hg z).hasFDerivAt.comp_hasDerivAt t hshift_t
  have hspace : DifferentiableAt ℝ (fun y ↦ g (y - t • a)) x :=
    (hg z).comp x (differentiableAt_id.sub (differentiableAt_const (t • a)))
  have hcoord : ∀ (m : Fin M) (i : Fin d),
      HasDerivAt (fun s ↦ g (Function.update x i s - t • a) m * a i)
        (fderiv ℝ g z (Pi.single i 1) m * a i) (x i) := fun m i ↦ by
    have hupd : HasDerivAt (fun s : ℝ ↦ Function.update x i s - t • a) (Pi.single i 1) (x i) :=
      hasDerivAt_pi.mpr fun j ↦ by
        rcases eq_or_ne j i with rfl | hji
        · rw [show (fun s : ℝ ↦ (Function.update x j s - t • a) j) = fun s ↦ s - t * a j by
            ext s; simp [Function.update_self], Pi.single_eq_same]
          simpa using (hasDerivAt_id (x j)).sub_const (t * a j)
        · rw [show (fun s : ℝ ↦ (Function.update x i s - t • a) j) = fun _ ↦ x j - t * a j by
            ext s; simp [Function.update_of_ne hji], Pi.single_eq_of_ne hji]
          exact hasDerivAt_const (x i) (x j - t * a j)
    have hz_eq : z = Function.update x i (x i) - t • a := by rw [Function.update_eq_self]
    have hcomp := (hg (Function.update x i (x i) - t • a)).hasFDerivAt.comp_hasDerivAt (x i) hupd
    have hm := (hasDerivAt_pi.mp hcomp m).mul_const (a i)
    rwa [← hz_eq] at hm
  refine ⟨htime.differentiableAt, hspace, fun m i ↦ (hcoord m i).differentiableAt, fun m ↦ ?_⟩
  have hdt : deriv (fun s ↦ g (x - s • a) m) t = fderiv ℝ g z (-a) m :=
    (hasDerivAt_pi.mp htime m).deriv
  have hdiv : spatialDivergence (fun y ↦ linearAdvectionFlux a (travelingWave g a t y)
        (fderiv ℝ (travelingWave g a t) y) m) x =
      ∑ i : Fin d, fderiv ℝ g z (Pi.single i 1) m * a i :=
    Finset.sum_congr rfl fun i _ ↦ (hcoord m i).deriv
  have ha_eq : a = ∑ i : Fin d, a i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
  have hlin : fderiv ℝ g z (-a) m = -∑ i : Fin d, a i * fderiv ℝ g z (Pi.single i 1) m := by
    rw [ContinuousLinearMap.map_neg, Pi.neg_apply, neg_inj]; conv_lhs => rw [ha_eq]
    rw [map_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp
  simp only [travelingWave_apply] at hdiv ⊢
  rw [hdt, hdiv, hlin, Finset.sum_congr rfl fun i _ ↦ mul_comm (fderiv ℝ g z (Pi.single i 1) m) _]
  ring

section ConservationAndDensity
variable {X : Type*} [MeasurableSpace X]
/-- Total integral conservation defect $|\int_\Omega u(t_0)\,\mathrm{d}\mu -
\int_\Omega u(t_f)\,\mathrm{d}\mu|$. -/
noncomputable def conservationError (Ω : Set X) (μ : Measure X) (u : ℝ → X → ℝ) (t₀ tf : ℝ) : ℝ :=
  |(∫ x in Ω, u t₀ x ∂μ) - ∫ x in Ω, u tf x ∂μ|
theorem conservationError_def (Ω : Set X) (μ : Measure X) (u : ℝ → X → ℝ) :
    conservationError Ω μ u = fun t₀ tf ↦ |(∫ x in Ω, u t₀ x ∂μ) - ∫ x in Ω, u tf x ∂μ| := rfl
@[simp, grind =] theorem conservationError_apply (Ω : Set X) (μ : Measure X) (u : ℝ → X → ℝ)
    (t₀ tf : ℝ) :
    conservationError Ω μ u t₀ tf = |(∫ x in Ω, u t₀ x ∂μ) - ∫ x in Ω, u tf x ∂μ| := rfl
/-- Non-negativity of `conservationError`. -/
theorem conservationError_nonneg (Ω : Set X) (μ : Measure X) (u : ℝ → X → ℝ) (t₀ tf : ℝ) :
    0 ≤ conservationError Ω μ u t₀ tf := abs_nonneg _
/-- Symmetry of `conservationError` in $(t_0, t_f)$. -/
theorem conservationError_comm (Ω : Set X) (μ : Measure X) (u : ℝ → X → ℝ) (t₀ tf : ℝ) :
    conservationError Ω μ u t₀ tf = conservationError Ω μ u tf t₀ := abs_sub_comm _ _
/-- Triangle inequality for `conservationError` across an intermediate time $t_1$. -/
theorem conservationError_triangle (Ω : Set X) (μ : Measure X) (u : ℝ → X → ℝ) (t₀ t₁ tf : ℝ) :
    conservationError Ω μ u t₀ tf ≤
      conservationError Ω μ u t₀ t₁ + conservationError Ω μ u t₁ tf := abs_sub_le _ _ _
/-- `conservationError` vanishes iff the total integral over $\Omega$ is invariant. -/
theorem conservationError_eq_zero_iff (Ω : Set X) (μ : Measure X) (u : ℝ → X → ℝ) (t₀ tf : ℝ) :
    conservationError Ω μ u t₀ tf = 0 ↔ ∫ x in Ω, u t₀ x ∂μ = ∫ x in Ω, u tf x ∂μ := by
  rw [conservationError_apply, abs_eq_zero, sub_eq_zero]
/-- Pointwise density error $e_\rho(x) = \rho(t_f, x) - \rho_h(t_f, x)$ at final time $t_f$. -/
def densityError {Y : Type*} (ρ ρh : ℝ → Y → ℝ) (tf : ℝ) (x : Y) : ℝ := ρ tf x - ρh tf x
theorem densityError_def {Y : Type*} (ρ ρh : ℝ → Y → ℝ) :
    densityError ρ ρh = fun tf x ↦ ρ tf x - ρh tf x := rfl
@[simp, grind =] theorem densityError_apply {Y : Type*} (ρ ρh : ℝ → Y → ℝ) (tf : ℝ) (x : Y) :
    densityError ρ ρh tf x = ρ tf x - ρh tf x := rfl
/-- Pointwise density error vanishes iff exact and discrete densities agree at $(t_f, x)$. -/
theorem densityError_eq_zero_iff {Y : Type*} (ρ ρh : ℝ → Y → ℝ) (tf : ℝ) (x : Y) :
    densityError ρ ρh tf x = 0 ↔ ρ tf x = ρh tf x := sub_eq_zero
end ConservationAndDensity

end BalanceLawsAndValidation

/-! ### 2. Hyperbolic–Parabolic Benchmark Initial Conditions -/

section ShearLayer

/-- Constant initial density $\rho = 1$ of the doubly periodic double shear layer. -/
def shearLayerRho : ℝ := 1
theorem shearLayerRho_def : shearLayerRho = 1 := rfl
/-- Streamwise velocity $v_x(y)$ of the doubly periodic double shear layer. -/
noncomputable def shearLayerVx (κ y : ℝ) : ℝ :=
  if y ≤ 1 / 2 then Real.tanh (κ * (y - 1 / 4)) else Real.tanh (κ * (3 / 4 - y))
theorem shearLayerVx_def (κ : ℝ) : shearLayerVx κ = fun y ↦
    if y ≤ 1 / 2 then Real.tanh (κ * (y - 1 / 4)) else Real.tanh (κ * (3 / 4 - y)) := rfl
@[simp, grind =] theorem shearLayerVx_apply (κ y : ℝ) : shearLayerVx κ y =
    if y ≤ 1 / 2 then Real.tanh (κ * (y - 1 / 4)) else Real.tanh (κ * (3 / 4 - y)) := rfl
/-- Transverse velocity perturbation $v_y(x) = \delta \sin(2\pi(x + 1/4))$ of the shear layer. -/
noncomputable def shearLayerVy (δ x : ℝ) : ℝ := δ * Real.sin (2 * Real.pi * (x + 1 / 4))
@[simp, grind =] theorem shearLayerVy_apply (δ x : ℝ) :
    shearLayerVy δ x = δ * Real.sin (2 * Real.pi * (x + 1 / 4)) := rfl
/-- Uniform initial pressure $p = c_0^2 / \gamma$ of the double shear layer. -/
noncomputable def shearLayerPressure (c₀ γ : ℝ) : ℝ := c₀ ^ 2 * 1 / γ
@[simp, grind =] theorem shearLayerPressure_apply (c₀ γ : ℝ) :
    shearLayerPressure c₀ γ = c₀ ^ 2 * 1 / γ := rfl
/-- Four-component primitive initial state $(\rho, v_x, v_y, p)$ of the double shear layer. -/
noncomputable def shearLayerIC (κ δ c₀ γ : ℝ) (p : ℝ × ℝ) : Fin 4 → ℝ :=
  ![shearLayerRho, shearLayerVx κ p.2, shearLayerVy δ p.1, shearLayerPressure c₀ γ]
@[simp, grind =] theorem shearLayerIC_apply (κ δ c₀ γ : ℝ) (p : ℝ × ℝ) : shearLayerIC κ δ c₀ γ p =
    ![shearLayerRho, shearLayerVx κ p.2, shearLayerVy δ p.1, shearLayerPressure c₀ γ] := rfl
/-- Benchmark specialization of `shearLayerIC` at $\kappa = 80$, $\delta = 1/20$, $c_0 = 10$. -/
noncomputable def shearLayerBenchmarkIC (γ : ℝ) : ℝ × ℝ → Fin 4 → ℝ :=
  shearLayerIC 80 (1 / 20) 10 γ
@[simp, grind =] theorem shearLayerBenchmarkIC_apply (γ : ℝ) (p : ℝ × ℝ) :
    shearLayerBenchmarkIC γ p = shearLayerIC 80 (1 / 20) 10 γ p := rfl

/-- Global continuity of the piecewise shear-layer velocity `shearLayerVx κ` on $\mathbb{R}$. -/
theorem continuous_shearLayerVx (κ : ℝ) : Continuous (shearLayerVx κ) := by
  rw [shearLayerVx_def]
  refine Continuous.if_le (continuous_tanh.comp (by fun_prop))
    (continuous_tanh.comp (by fun_prop)) continuous_id continuous_const fun y hy ↦ ?_
  rw [hy]; ring_nf
/-- Reflection symmetry $v_x(1 - y) = v_x(y)$ of `shearLayerVx` across $y = 1/2$. -/
theorem shearLayerVx_one_sub (κ y : ℝ) : shearLayerVx κ (1 - y) = shearLayerVx κ y := by
  simp only [shearLayerVx_apply]; rcases lt_trichotomy y (1 / 2) with hy | rfl | hy
  · rw [ite_eq_right (by linarith), ite_eq_left hy.le]; ring_nf
  · norm_num
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]; ring_nf
/-- Periodic endpoint matching $v_x(0) = v_x(1)$ of `shearLayerVx`. -/
theorem shearLayerVx_zero_eq_one (κ : ℝ) : shearLayerVx κ 0 = shearLayerVx κ 1 := by
  simpa using (shearLayerVx_one_sub κ 0).symm
/-- Unit periodicity $v_y(x + 1) = v_y(x)$ of `shearLayerVy`. -/
theorem shearLayerVy_periodic (δ x : ℝ) : shearLayerVy δ (x + 1) = shearLayerVy δ x := by
  rw [shearLayerVy_apply, shearLayerVy_apply,
    show 2 * Real.pi * (x + 1 + 1 / 4) = 2 * Real.pi * (x + 1 / 4) + 2 * Real.pi by ring,
    Real.sin_add_two_pi]
/-- Strict positivity $\rho > 0$ of `shearLayerRho`. -/
theorem shearLayerRho_pos : 0 < shearLayerRho := by rw [shearLayerRho_def]; norm_num
/-- Strict positivity $p > 0$ of `shearLayerPressure` for $c_0 \ne 0$, $\gamma > 0$. -/
theorem shearLayerPressure_pos {c₀ γ : ℝ} (hc₀ : c₀ ≠ 0) (hγ : 0 < γ) :
    0 < shearLayerPressure c₀ γ := by rw [shearLayerPressure_apply]; positivity
/-- Uniform sub-unit magnitude $|v_x(y)| < 1$ of `shearLayerVx`. -/
theorem abs_shearLayerVx_lt_one (κ y : ℝ) : |shearLayerVx κ y| < 1 := by
  rw [shearLayerVx_apply]; split_ifs <;> exact abs_tanh_lt_one _

end ShearLayer

section OrszagTang

/-- Uniform initial density $\rho(x, y) = 1$ of the visco-resistive Orszag–Tang vortex. -/
def orszagTangRho : ℝ → ℝ → ℝ := fun _ _ ↦ 1
@[simp, grind =] theorem orszagTangRho_apply (x y : ℝ) : orszagTangRho x y = 1 := rfl
/-- Initial velocity field $v(x) = (-2\sqrt{\pi}\sin x_1,\, 2\sqrt{\pi}\sin x_0,\, 0)$. -/
noncomputable def orszagTangVel (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-2 * Real.sqrt Real.pi * Real.sin (x 1), 2 * Real.sqrt Real.pi * Real.sin (x 0), 0]
@[simp, grind =] theorem orszagTangVel_apply (x : Fin 3 → ℝ) : orszagTangVel x =
    ![-2 * Real.sqrt Real.pi * Real.sin (x 1), 2 * Real.sqrt Real.pi * Real.sin (x 0), 0] := rfl
/-- Initial pressure field of the visco-resistive Orszag–Tang vortex. -/
noncomputable def orszagTangPressure (x y : ℝ) : ℝ :=
  15 / 4 + 1 / 4 * Real.cos (4 * x) + 4 / 5 * Real.cos (2 * x) * Real.cos y -
    Real.cos x * Real.cos y + 1 / 4 * Real.cos (2 * y)
@[simp, grind =] theorem orszagTangPressure_apply (x y : ℝ) : orszagTangPressure x y =
    15 / 4 + 1 / 4 * Real.cos (4 * x) + 4 / 5 * Real.cos (2 * x) * Real.cos y -
      Real.cos x * Real.cos y + 1 / 4 * Real.cos (2 * y) := rfl
/-- Initial magnetic field $B(x) = (-\sin(2 x_1),\, \sin(2 x_0),\, 0)$ of Orszag–Tang. -/
noncomputable def orszagTangMagnetic (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-Real.sin (2 * x 1), Real.sin (2 * x 0), 0]
@[simp, grind =] theorem orszagTangMagnetic_apply (x : Fin 3 → ℝ) :
    orszagTangMagnetic x = ![-Real.sin (2 * x 1), Real.sin (2 * x 0), 0] := rfl
/-- Eight-component primitive MHD initial state $(\rho, v_x, v_y, v_z, p, B_x, B_y, B_z)$. -/
noncomputable def orszagTangIC (x y : ℝ) : Fin 8 → ℝ :=
  ![orszagTangRho x y, orszagTangVel ![x, y, 0] 0, orszagTangVel ![x, y, 0] 1,
    orszagTangVel ![x, y, 0] 2, orszagTangPressure x y, orszagTangMagnetic ![x, y, 0] 0,
    orszagTangMagnetic ![x, y, 0] 1, orszagTangMagnetic ![x, y, 0] 2]
@[simp, grind =] theorem orszagTangIC_apply (x y : ℝ) : orszagTangIC x y =
    ![orszagTangRho x y, orszagTangVel ![x, y, 0] 0, orszagTangVel ![x, y, 0] 1,
      orszagTangVel ![x, y, 0] 2, orszagTangPressure x y, orszagTangMagnetic ![x, y, 0] 0,
      orszagTangMagnetic ![x, y, 0] 1, orszagTangMagnetic ![x, y, 0] 2] := rfl

/-- $2\pi$-periodicity of `orszagTangIC` in $x$. -/
theorem orszagTangIC_periodic_x (x y : ℝ) :
    orszagTangIC (x + 2 * Real.pi) y = orszagTangIC x y := by
  have hc4 : Real.cos (4 * (x + 2 * Real.pi)) = Real.cos (4 * x) := by
    simpa [show 4 * (x + 2 * Real.pi) = 4 * x + (4 : ℕ) * (2 * Real.pi) by push_cast; ring] using
      Real.cos_add_nat_mul_two_pi (4 * x) 4
  ext i; fin_cases i <;> simp [orszagTangIC_apply, hc4, cos_two_mul_add_two_pi,
    sin_two_mul_add_two_pi, Real.cos_add_two_pi, Real.sin_add_two_pi]
/-- $2\pi$-periodicity of `orszagTangIC` in $y$. -/
theorem orszagTangIC_periodic_y (x y : ℝ) :
    orszagTangIC x (y + 2 * Real.pi) = orszagTangIC x y := by
  ext i; fin_cases i <;> simp [orszagTangIC_apply, cos_two_mul_add_two_pi, sin_two_mul_add_two_pi,
    Real.cos_add_two_pi, Real.sin_add_two_pi]
/-- Smoothness ($C^\infty$) of `orszagTangIC` on $\mathbb{R}^2$. -/
theorem contDiff_orszagTangIC : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ orszagTangIC p.1 p.2) := by
  rw [contDiff_pi]; intro i; fin_cases i <;>
    dsimp [orszagTangIC, orszagTangRho, orszagTangVel, orszagTangPressure, orszagTangMagnetic] <;>
    fun_prop
/-- Exact magnetic solenoidality $\nabla \cdot B = 0$ of `orszagTangMagnetic`. -/
theorem spatialDivergence_orszagTangMagnetic (x : Fin 3 → ℝ) :
    spatialDivergence orszagTangMagnetic x = 0 := by
  rw [spatialDivergence_apply, Fin.sum_univ_three,
    show (fun s ↦ orszagTangMagnetic (Function.update x 0 s) 0) =
      fun _ ↦ -Real.sin (2 * x 1) by ext s; simp,
    show (fun s ↦ orszagTangMagnetic (Function.update x 1 s) 1) =
      fun _ ↦ Real.sin (2 * x 0) by ext s; simp,
    show (fun s ↦ orszagTangMagnetic (Function.update x 2 s) 2) = fun _ ↦ 0 by ext s; simp]; simp
/-- Exact initial velocity incompressibility $\nabla \cdot v = 0$ of `orszagTangVel`. -/
theorem spatialDivergence_orszagTangVel (x : Fin 3 → ℝ) :
    spatialDivergence orszagTangVel x = 0 := by
  rw [spatialDivergence_apply, Fin.sum_univ_three,
    show (fun s ↦ orszagTangVel (Function.update x 0 s) 0) =
      fun _ ↦ -2 * Real.sqrt Real.pi * Real.sin (x 1) by ext s; simp,
    show (fun s ↦ orszagTangVel (Function.update x 1 s) 1) =
      fun _ ↦ 2 * Real.sqrt Real.pi * Real.sin (x 0) by ext s; simp,
    show (fun s ↦ orszagTangVel (Function.update x 2 s) 2) = fun _ ↦ 0 by ext s; simp]; simp
/-- Strict positivity $\rho(x, y) = 1 > 0$ of `orszagTangRho`. -/
theorem orszagTangRho_pos (x y : ℝ) : 0 < orszagTangRho x y := by simp
/-- Uniform thermodynamic lower bound $29 / 20 \le p(x, y)$ on `orszagTangPressure`. -/
theorem twentyNine_div_twenty_le_orszagTangPressure (x y : ℝ) :
    29 / 20 ≤ orszagTangPressure x y := by
  rw [orszagTangPressure_apply]
  linarith [Real.neg_one_le_cos (4 * x), (abs_le.mp (abs_cos_mul_cos_le_one (2 * x) y)).1,
    (abs_le.mp (abs_cos_mul_cos_le_one x y)).2, Real.neg_one_le_cos (2 * y)]
/-- Strict thermodynamic positivity $0 < p(x, y)$ of `orszagTangPressure` on $\mathbb{R}^2$. -/
theorem orszagTangPressure_pos (x y : ℝ) : 0 < orszagTangPressure x y :=
  lt_of_lt_of_le (by norm_num) (twentyNine_div_twenty_le_orszagTangPressure x y)

end OrszagTang

section TaylorGreenAndEnstrophy

/-- Three-dimensional curl $\nabla \times v$ on $\mathbb{R}^3$. -/
noncomputable def curl3D (v : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![deriv (fun s ↦ v (Function.update x 1 s) 2) (x 1) -
      deriv (fun s ↦ v (Function.update x 2 s) 1) (x 2),
    deriv (fun s ↦ v (Function.update x 2 s) 0) (x 2) -
      deriv (fun s ↦ v (Function.update x 0 s) 2) (x 0),
    deriv (fun s ↦ v (Function.update x 0 s) 1) (x 0) -
      deriv (fun s ↦ v (Function.update x 1 s) 0) (x 1)]
@[simp, grind =] theorem curl3D_apply (v : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    curl3D v x = ![deriv (fun s ↦ v (Function.update x 1 s) 2) (x 1) -
        deriv (fun s ↦ v (Function.update x 2 s) 1) (x 2),
      deriv (fun s ↦ v (Function.update x 2 s) 0) (x 2) -
        deriv (fun s ↦ v (Function.update x 0 s) 2) (x 0),
      deriv (fun s ↦ v (Function.update x 0 s) 1) (x 0) -
        deriv (fun s ↦ v (Function.update x 1 s) 0) (x 1)] := rfl

/-- Pointwise compressible enstrophy density $\epsilon = \frac{1}{2} \rho (\omega \cdot \omega)$. -/
noncomputable def enstrophy (ρ : ℝ) (ω : Fin 3 → ℝ) : ℝ := (1 / 2) * ρ * ∑ i : Fin 3, ω i ^ 2
theorem enstrophy_def (ρ : ℝ) : enstrophy ρ = fun ω ↦ (1 / 2) * ρ * ∑ i : Fin 3, ω i ^ 2 := rfl
@[simp, grind =] theorem enstrophy_apply (ρ : ℝ) (ω : Fin 3 → ℝ) :
    enstrophy ρ ω = (1 / 2) * ρ * ∑ i : Fin 3, ω i ^ 2 := rfl
/-- Enstrophy is non-negative whenever $0 \le \rho$. -/
theorem enstrophy_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (ω : Fin 3 → ℝ) : 0 ≤ enstrophy ρ ω :=
  mul_nonneg (mul_nonneg (by norm_num) hρ) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (ω i))
/-- For strictly positive density $0 < \rho$, enstrophy vanishes iff $\omega = 0$. -/
theorem enstrophy_eq_zero_iff {ρ : ℝ} (hρ : 0 < ρ) (ω : Fin 3 → ℝ) :
    enstrophy ρ ω = 0 ↔ ω = 0 := by
  rw [enstrophy_apply, mul_eq_zero, Fin.sum_univ_three]
  have hcoef : (1 / 2 : ℝ) * ρ ≠ 0 := by positivity
  simp only [hcoef, false_or]; refine ⟨fun hsum ↦ ?_, fun h ↦ by subst h; norm_num⟩
  ext i; fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1), sq_nonneg (ω 2)]
/-- Initial 3D Taylor–Green velocity field. -/
noncomputable def taylorGreenVel (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.sin (x 0) * Real.cos (x 1) * Real.cos (x 2),
    -Real.cos (x 0) * Real.sin (x 1) * Real.cos (x 2), 0]
@[simp, grind =] theorem taylorGreenVel_apply (x : Fin 3 → ℝ) : taylorGreenVel x =
    ![Real.sin (x 0) * Real.cos (x 1) * Real.cos (x 2),
      -Real.cos (x 0) * Real.sin (x 1) * Real.cos (x 2), 0] := rfl
/-- Initial 3D Taylor–Green pressure field. -/
noncomputable def taylorGreenPressure (M γ x y z : ℝ) : ℝ :=
  1 / (M ^ 2 * γ) + 1 / 16 * (Real.cos (2 * x) + Real.cos (2 * y)) * (2 + Real.cos (2 * z))
@[simp, grind =] theorem taylorGreenPressure_apply (M γ x y z : ℝ) : taylorGreenPressure M γ x y z =
    1 / (M ^ 2 * γ) + 1 / 16 * (Real.cos (2 * x) + Real.cos (2 * y)) * (2 + Real.cos (2 * z)) := rfl
/-- Five-component primitive 3D Taylor–Green initial state $(\rho, v_x, v_y, v_z, p)$. -/
noncomputable def taylorGreenIC (M γ x y z : ℝ) : Fin 5 → ℝ :=
  ![1, taylorGreenVel ![x, y, z] 0, taylorGreenVel ![x, y, z] 1,
    taylorGreenVel ![x, y, z] 2, taylorGreenPressure M γ x y z]
@[simp, grind =] theorem taylorGreenIC_apply (M γ x y z : ℝ) : taylorGreenIC M γ x y z =
    ![1, taylorGreenVel ![x, y, z] 0, taylorGreenVel ![x, y, z] 1,
      taylorGreenVel ![x, y, z] 2, taylorGreenPressure M γ x y z] := rfl
/-- Exact closed-form initial vorticity $\nabla \times v$ of the 3D Taylor–Green vortex. -/
theorem curl3D_taylorGreenVel (x : Fin 3 → ℝ) : curl3D taylorGreenVel x =
    ![-Real.cos (x 0) * Real.sin (x 1) * Real.sin (x 2),
      -Real.sin (x 0) * Real.cos (x 1) * Real.sin (x 2),
      2 * Real.sin (x 0) * Real.sin (x 1) * Real.cos (x 2)] := by
  rw [curl3D_apply,
    show (fun s ↦ taylorGreenVel (Function.update x 1 s) 2) = fun _ ↦ 0 by ext s; simp,
    show (fun s ↦ taylorGreenVel (Function.update x 0 s) 2) = fun _ ↦ 0 by ext s; simp,
    show (fun s ↦ taylorGreenVel (Function.update x 2 s) 1) =
      fun s ↦ (-Real.cos (x 0) * Real.sin (x 1)) * Real.cos s by ext s; simp,
    show (fun s ↦ taylorGreenVel (Function.update x 2 s) 0) =
      fun s ↦ (Real.sin (x 0) * Real.cos (x 1)) * Real.cos s by ext s; simp,
    show (fun s ↦ taylorGreenVel (Function.update x 0 s) 1) =
      fun s ↦ (-Real.sin (x 1) * Real.cos (x 2)) * Real.cos s by ext s; simp; ring,
    show (fun s ↦ taylorGreenVel (Function.update x 1 s) 0) =
      fun s ↦ (Real.sin (x 0) * Real.cos (x 2)) * Real.cos s by ext s; simp; ring,
    deriv_const, deriv_const, deriv_const_mul_cos, deriv_const_mul_cos, deriv_const_mul_cos,
    deriv_const_mul_cos]
  ext i; fin_cases i <;> dsimp <;> ring
/-- Exact initial velocity incompressibility $\nabla \cdot v = 0$ of `taylorGreenVel`. -/
theorem spatialDivergence_taylorGreenVel (x : Fin 3 → ℝ) :
    spatialDivergence taylorGreenVel x = 0 := by
  rw [spatialDivergence_apply, Fin.sum_univ_three,
    show (fun s ↦ taylorGreenVel (Function.update x 0 s) 0) =
      fun s ↦ (Real.cos (x 1) * Real.cos (x 2)) * Real.sin s by ext s; simp; ring,
    show (fun s ↦ taylorGreenVel (Function.update x 1 s) 1) =
      fun s ↦ (-Real.cos (x 0) * Real.cos (x 2)) * Real.sin s by ext s; simp; ring,
    show (fun s ↦ taylorGreenVel (Function.update x 2 s) 2) = fun _ ↦ 0 by ext s; simp,
    deriv_const_mul_sin, deriv_const_mul_sin, deriv_const]; ring

/-- $2\pi$-periodicity of `taylorGreenIC` in $x$. -/
theorem taylorGreenIC_periodic_x (M γ x y z : ℝ) :
    taylorGreenIC M γ (x + 2 * Real.pi) y z = taylorGreenIC M γ x y z := by
  ext i; fin_cases i <;> simp [taylorGreenIC_apply, cos_two_mul_add_two_pi,
    Real.sin_add_two_pi, Real.cos_add_two_pi]
/-- $2\pi$-periodicity of `taylorGreenIC` in $y$. -/
theorem taylorGreenIC_periodic_y (M γ x y z : ℝ) :
    taylorGreenIC M γ x (y + 2 * Real.pi) z = taylorGreenIC M γ x y z := by
  ext i; fin_cases i <;> simp [taylorGreenIC_apply, cos_two_mul_add_two_pi,
    Real.sin_add_two_pi, Real.cos_add_two_pi]
/-- $2\pi$-periodicity of `taylorGreenIC` in $z$. -/
theorem taylorGreenIC_periodic_z (M γ x y z : ℝ) :
    taylorGreenIC M γ x y (z + 2 * Real.pi) = taylorGreenIC M γ x y z := by
  ext i; fin_cases i <;> simp [taylorGreenIC_apply, cos_two_mul_add_two_pi, Real.cos_add_two_pi]
/-- Strict positivity $0 < p(x, y, z)$ whenever $M \ne 0$, $0 < \gamma$, and $M^2\gamma < 8/3$. -/
theorem taylorGreenPressure_pos {M γ : ℝ} (hM : M ≠ 0) (hγ : 0 < γ)
    (hMγ : M ^ 2 * γ < 8 / 3) (x y z : ℝ) : 0 < taylorGreenPressure M γ x y z := by
  rw [taylorGreenPressure_apply]
  have hinv : 3 / 8 < 1 / (M ^ 2 * γ) :=
    calc (3 / 8 : ℝ) = 1 / (8 / 3) := by norm_num
      _ < 1 / (M ^ 2 * γ) := one_div_lt_one_div_of_lt (by positivity) hMγ
  have hprod : -6 ≤ (Real.cos (2 * x) + Real.cos (2 * y)) * (2 + Real.cos (2 * z)) := by
    nlinarith [Real.neg_one_le_cos (2 * x), Real.neg_one_le_cos (2 * y),
      Real.neg_one_le_cos (2 * z), Real.cos_le_one (2 * z)]
  linarith
/-- Specialization of `taylorGreenPressure_pos` to $M = 1/10$ and $\gamma = 7/5$. -/
theorem taylorGreenPressure_benchmark_pos (x y z : ℝ) :
    0 < taylorGreenPressure (1 / 10) (7 / 5) x y z :=
  taylorGreenPressure_pos (by norm_num) (by norm_num) (by norm_num) x y z

end TaylorGreenAndEnstrophy

end Papers.arxiv_2403_05144
