module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuta Tanabe, Kentaro Yaji, and Kuniharu Ushijima, "Adjoint lattice kinetic scheme for topology
optimization in fluid problems", arXiv:2411.03090 (v1), https://arxiv.org/abs/2411.03090.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: local self-contained
definitions for discrete velocity stencils, Fréchet coordinate operators, macroscopic moments,
and LBM/LKS equilibria formerly imported from PaperLib. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Discrete-Velocity Stencils, Fréchet Coordinate Operators, and LBM/LKS Equilibria

Self-contained definitions and moment identities for isotropic `DdQq` lattice stencils (`d2q9`),
Fréchet coordinate partial derivatives (`coordPartial`, `spatialGrad`, `spatialDiv`, `symVelGrad`),
discrete macroscopic moments, and LBM/LKS hydrodynamic and thermal equilibria in namespace
`NumericalAnalysis.LatticeBoltzmann`.
-/

@[expose] public section

namespace NumericalAnalysis.LatticeBoltzmann

open scoped InnerProductSpace

/-! ### 1. Lattice Stencils and Fourth-Order Isotropy -/

/-- A `d`-dimensional, `Q`-velocity discrete lattice stencil specifying lattice velocities `vel`
and quadrature weights `weight`. -/
structure LatticeStencil (d Q : ℕ) where
  /-- Discrete lattice velocity vectors `c_i ∈ ℝ^d`. -/
  vel : Fin Q → EuclideanSpace ℝ (Fin d)
  /-- Discrete quadrature weights `w_i ∈ ℝ`. -/
  weight : Fin Q → ℝ

/-- Fourth-order isotropy of a `d`-dimensional `Q`-velocity lattice stencil with speed of sound
squared `c_s² = 1 / 3`. -/
class IsIsotropicStencil {d Q : ℕ} (S : LatticeStencil d Q) : Prop where
  /-- Zeroth-order weight normalization `∑ i, w_i = 1`. -/
  sum_weight' : ∑ i : Fin Q, S.weight i = 1
  /-- First-order velocity moment vanishes `∑ i, w_i c_{iα} = 0`. -/
  sum_weight_mul_vel' : ∀ α : Fin d, ∑ i : Fin Q, S.weight i * S.vel i α = 0
  /-- Second-order velocity moment `∑ i, w_i c_{iα} c_{iβ} = (1 / 3) δ_{αβ}`. -/
  sum_weight_mul_vel_mul_vel' : ∀ α β : Fin d,
    ∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β = if α = β then 1 / 3 else 0
  /-- Third-order velocity moment vanishes `∑ i, w_i c_{iα} c_{iβ} c_{iγ} = 0`. -/
  sum_weight_mul_vel_three' : ∀ α β γ : Fin d,
    ∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β * S.vel i γ = 0
  /-- Fourth-order velocity moment `(1 / 9) (δ_{αβ} δ_{γη} + δ_{αγ} δ_{βη} + δ_{αη} δ_{βγ})`. -/
  sum_weight_mul_vel_four' : ∀ α β γ η : Fin d,
    ∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β * S.vel i γ * S.vel i η =
      ((if α = β ∧ γ = η then (1 : ℝ) else 0) +
        (if α = γ ∧ β = η then 1 else 0) +
        (if α = η ∧ β = γ then 1 else 0)) / 9

/-- Zeroth-order weight normalization `∑ i, S.weight i = 1` on an isotropic stencil. -/
@[simp]
theorem sum_weight {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S] :
    ∑ i : Fin Q, S.weight i = 1 :=
  IsIsotropicStencil.sum_weight'

/-- First-order velocity moment vanishes on an isotropic stencil. -/
@[simp]
theorem sum_weight_mul_vel {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S] (α : Fin d) :
    ∑ i : Fin Q, S.weight i * S.vel i α = 0 :=
  IsIsotropicStencil.sum_weight_mul_vel' α

/-- Second-order velocity moment on an isotropic stencil. -/
theorem sum_weight_mul_vel_mul_vel {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S]
    (α β : Fin d) :
    ∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β = if α = β then 1 / 3 else 0 :=
  IsIsotropicStencil.sum_weight_mul_vel_mul_vel' α β

/-- Third-order velocity moment vanishes on an isotropic stencil. -/
theorem sum_weight_mul_vel_three {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S]
    (α β γ : Fin d) :
    ∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β * S.vel i γ = 0 :=
  IsIsotropicStencil.sum_weight_mul_vel_three' α β γ

/-- Fourth-order velocity moment on an isotropic stencil. -/
theorem sum_weight_mul_vel_four {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S]
    (α β γ η : Fin d) :
    ∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β * S.vel i γ * S.vel i η =
      ((if α = β ∧ γ = η then (1 : ℝ) else 0) +
        (if α = γ ∧ β = η then 1 else 0) +
        (if α = η ∧ β = γ then 1 else 0)) / 9 :=
  IsIsotropicStencil.sum_weight_mul_vel_four' α β γ η

/-- Standard two-dimensional nine-velocity lattice stencil (`D2Q9`). -/
noncomputable def d2q9 : LatticeStencil 2 9 where
  vel i := WithLp.toLp 2
    ((![![0, 0], ![1, 0], ![0, 1], ![-1, 0], ![0, -1],
        ![1, 1], ![-1, 1], ![-1, -1], ![1, -1]] : Fin 9 → Fin 2 → ℝ) i)
  weight := ![4 / 9, 1 / 9, 1 / 9, 1 / 9, 1 / 9, 1 / 36, 1 / 36, 1 / 36, 1 / 36]

/-- Component evaluation of `d2q9.vel`. -/
theorem d2q9_vel_apply (i : Fin 9) (α : Fin 2) :
    d2q9.vel i α =
      (![![0, 0], ![1, 0], ![0, 1], ![-1, 0], ![0, -1],
         ![1, 1], ![-1, 1], ![-1, -1], ![1, -1]] : Fin 9 → Fin 2 → ℝ) i α := rfl

/-- Component evaluation of `d2q9.weight`. -/
theorem d2q9_weight_apply (i : Fin 9) :
    d2q9.weight i =
      (![4 / 9, 1 / 9, 1 / 9, 1 / 9, 1 / 9, 1 / 36, 1 / 36, 1 / 36, 1 / 36] : Fin 9 → ℝ) i := rfl

private lemma sum_fin9_eq (f : Fin 9 → ℝ) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  norm_num
  ring

instance : IsIsotropicStencil d2q9 where
  sum_weight' := by
    rw [sum_fin9_eq]; simp only [d2q9_weight_apply]; norm_num
  sum_weight_mul_vel' α := by
    rw [sum_fin9_eq]; fin_cases α <;> simp only [d2q9_weight_apply, d2q9_vel_apply] <;> norm_num
  sum_weight_mul_vel_mul_vel' α β := by
    rw [sum_fin9_eq]
    fin_cases α <;> fin_cases β <;> simp only [d2q9_weight_apply, d2q9_vel_apply] <;> norm_num
  sum_weight_mul_vel_three' α β γ := by
    rw [sum_fin9_eq]
    fin_cases α <;> fin_cases β <;> fin_cases γ <;>
      simp only [d2q9_weight_apply, d2q9_vel_apply] <;> norm_num
  sum_weight_mul_vel_four' α β γ η := by
    rw [sum_fin9_eq]
    fin_cases α <;> fin_cases β <;> fin_cases γ <;> fin_cases η <;>
      simp only [d2q9_weight_apply, d2q9_vel_apply] <;> norm_num

/-! ### 2. Fréchet Coordinate Operators on `EuclideanSpace ℝ (Fin d)` -/

/-- Coordinate partial derivative `∂_α φ(x) = Dφ(x)(e_α)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def coordPartial {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (α : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single α 1)

/-- The coordinate partial derivative of a constant function vanishes. -/
@[simp]
theorem coordPartial_const {d : ℕ} (c : ℝ) (α : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) α x = 0 := by
  simp [coordPartial]

/-- Coordinate partial derivative of a coordinate projection equals the Kronecker delta. -/
@[simp]
theorem coordPartial_coord {d : ℕ} (β α : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun y : EuclideanSpace ℝ (Fin d) ↦ y β) α x = if α = β then 1 else 0 := by
  have hproj : (fun y : EuclideanSpace ℝ (Fin d) ↦ y β) =
      ⇑(EuclideanSpace.proj β : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    funext fun y ↦ (PiLp.proj_apply 2 (fun _ : Fin d ↦ ℝ) β y).symm
  rw [coordPartial, hproj, ContinuousLinearMap.fderiv]
  simp only [PiLp.proj_apply, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, eq_comm]

/-- Additivity of `coordPartial` for differentiable scalar fields. -/
theorem coordPartial_add {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ} (α : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    coordPartial (fun y ↦ φ y + ψ y) α x = coordPartial φ α x + coordPartial ψ α x := by
  rw [coordPartial, coordPartial, coordPartial, fderiv_fun_add hφ hψ]
  rfl

/-- Subtractivity of `coordPartial` for differentiable scalar fields. -/
theorem coordPartial_sub {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ} (α : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    coordPartial (fun y ↦ φ y - ψ y) α x = coordPartial φ α x - coordPartial ψ α x := by
  rw [coordPartial, coordPartial, coordPartial, fderiv_fun_sub hφ hψ]
  rfl

/-- Scalar linearity of `coordPartial` for differentiable scalar fields. -/
theorem coordPartial_const_mul {d : ℕ} (c : ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (α : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) :
    coordPartial (fun y ↦ c * φ y) α x = c * coordPartial φ α x := by
  rw [coordPartial, coordPartial, fderiv_const_mul hφ]
  rfl

/-- Product rule for `coordPartial` on differentiable scalar fields. -/
theorem coordPartial_mul {d : ℕ} {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ} (α : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    coordPartial (fun y ↦ φ y * ψ y) α x =
      coordPartial φ α x * ψ x + φ x * coordPartial ψ α x := by
  rw [coordPartial, coordPartial, coordPartial, fderiv_fun_mul hφ hψ]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Finite-sum linearity of `coordPartial` for differentiable scalar fields. -/
theorem coordPartial_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → EuclideanSpace ℝ (Fin d) → ℝ) (α : Fin d) {x : EuclideanSpace ℝ (Fin d)}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    coordPartial (fun y ↦ ∑ i ∈ s, F i y) α x = ∑ i ∈ s, coordPartial (F i) α x := by
  rw [coordPartial, fderiv_fun_sum hF, sum_apply]
  rfl

/-- Componentwise spatial Fréchet differentiability of a vector field `u` at `x`. -/
def HasCoordPartialsAt {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ α : Fin d, DifferentiableAt ℝ (fun y ↦ u y α) x

/-- Characterization of `HasCoordPartialsAt`. -/
theorem hasCoordPartialsAt_iff {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    HasCoordPartialsAt u x ↔ ∀ α : Fin d, DifferentiableAt ℝ (fun y ↦ u y α) x :=
  Iff.rfl

/-- Spatial gradient vector `∇φ(x) = (∂_α φ(x))_α ∈ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def spatialGrad {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun α : Fin d ↦ coordPartial φ α x)

/-- Component evaluation of `spatialGrad`. -/
@[simp]
theorem spatialGrad_apply {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    spatialGrad φ x α = coordPartial φ α x := rfl

/-- The spatial gradient of a constant scalar field vanishes. -/
@[simp]
theorem spatialGrad_const {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 := by
  ext α
  simp

/-- Spatial divergence `(∇ · u)(x) = ∑ α, ∂_α u_α(x)`. -/
noncomputable def spatialDiv {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ α : Fin d, coordPartial (fun y ↦ u y α) α x

/-- Definitional unfolding of `spatialDiv`. -/
theorem spatialDiv_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv u x = ∑ α : Fin d, coordPartial (fun y ↦ u y α) α x := rfl

/-- The spatial divergence of a constant vector field vanishes. -/
@[simp]
theorem spatialDiv_const {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 := by
  simp [spatialDiv_def]

/-- Symmetric velocity gradient tensor `S_{αβ}(x) = ∂_β u_α(x) + ∂_α u_β(x)`. -/
noncomputable def symVelGrad {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (α β : Fin d) : ℝ :=
  coordPartial (fun y ↦ u y α) β x + coordPartial (fun y ↦ u y β) α x

/-- Definitional unfolding of `symVelGrad`. -/
theorem symVelGrad_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (α β : Fin d) :
    symVelGrad u x α β = coordPartial (fun y ↦ u y α) β x + coordPartial (fun y ↦ u y β) α x :=
  rfl

/-- The symmetric velocity gradient of a constant vector field vanishes. -/
@[simp]
theorem symVelGrad_const {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) (α β : Fin d) :
    symVelGrad (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x α β = 0 := by
  simp [symVelGrad_def]

/-! ### 3. Discrete Macroscopic Moments -/

/-- Discrete macroscopic fluid density `ρ(f) = ∑ i, f_i`. -/
def macroDensity {Q : ℕ} (f : Fin Q → ℝ) : ℝ :=
  ∑ i : Fin Q, f i

/-- Definitional unfolding of `macroDensity`. -/
theorem macroDensity_def {Q : ℕ} (f : Fin Q → ℝ) : macroDensity f = ∑ i : Fin Q, f i := rfl

/-- Macroscopic density of the zero distribution vanishes. -/
@[simp]
theorem macroDensity_zero {Q : ℕ} : macroDensity (0 : Fin Q → ℝ) = 0 := by
  simp [macroDensity_def]

/-- Discrete macroscopic temperature `T(g) = ∑ i, g_i`. -/
def macroTemp {Q : ℕ} (g : Fin Q → ℝ) : ℝ :=
  ∑ i : Fin Q, g i

/-- Definitional unfolding of `macroTemp`. -/
theorem macroTemp_def {Q : ℕ} (g : Fin Q → ℝ) : macroTemp g = ∑ i : Fin Q, g i := rfl

/-- Macroscopic temperature of the zero distribution vanishes. -/
@[simp]
theorem macroTemp_zero {Q : ℕ} : macroTemp (0 : Fin Q → ℝ) = 0 := by
  simp [macroTemp_def]

/-- Discrete macroscopic velocity `u(f) = (∑ i, c_{iα} f_i)_α ∈ EuclideanSpace ℝ (Fin d)`. -/
def macroVelocity {d Q : ℕ} (S : LatticeStencil d Q) (f : Fin Q → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun α : Fin d ↦ ∑ i : Fin Q, S.vel i α * f i)

/-- Definitional unfolding of `macroVelocity`. -/
theorem macroVelocity_def {d Q : ℕ} (S : LatticeStencil d Q) (f : Fin Q → ℝ) :
    macroVelocity S f = WithLp.toLp 2 (fun α : Fin d ↦ ∑ i : Fin Q, S.vel i α * f i) := rfl

/-- Component evaluation of `macroVelocity`. -/
@[simp]
theorem macroVelocity_apply {d Q : ℕ} (S : LatticeStencil d Q) (f : Fin Q → ℝ) (α : Fin d) :
    macroVelocity S f α = ∑ i : Fin Q, S.vel i α * f i := rfl

/-- Macroscopic velocity of the zero distribution vanishes. -/
@[simp]
theorem macroVelocity_zero {d Q : ℕ} (S : LatticeStencil d Q) :
    macroVelocity S (0 : Fin Q → ℝ) = 0 := by
  ext α
  simp

/-- Additivity of `macroVelocity`. -/
theorem macroVelocity_add {d Q : ℕ} (S : LatticeStencil d Q) (f₁ f₂ : Fin Q → ℝ) :
    macroVelocity S (f₁ + f₂) = macroVelocity S f₁ + macroVelocity S f₂ := by
  ext α
  simp [mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `macroVelocity`. -/
theorem macroVelocity_smul {d Q : ℕ} (S : LatticeStencil d Q) (c : ℝ) (f : Fin Q → ℝ) :
    macroVelocity S (c • f) = c • macroVelocity S f := by
  ext α
  simp [mul_left_comm, ← Finset.mul_sum]

/-! ### 4. LBM and LKS Equilibrium Distributions and Moment Identities -/

private lemma inner_eq_sum_coord {d : ℕ} (v u : EuclideanSpace ℝ (Fin d)) :
    ⟪v, u⟫_ℝ = ∑ β : Fin d, v β * u β := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp [mul_comm]

private lemma sum_w_inner_zero {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S]
    (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin Q, S.weight i * ⟪S.vel i, u⟫_ℝ = 0 := by
  simp_rw [inner_eq_sum_coord, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul, sum_weight_mul_vel, zero_mul]

private lemma sum_w_vel_inner {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S]
    (α : Fin d) (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin Q, S.weight i * S.vel i α * ⟪S.vel i, u⟫_ℝ = (1 / 3) * u α := by
  simp_rw [inner_eq_sum_coord, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, sum_weight_mul_vel_mul_vel]
  simp

private lemma sum_w_inner_sq {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S]
    (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin Q, S.weight i * ⟪S.vel i, u⟫_ℝ ^ 2 = (1 / 3) * ‖u‖ ^ 2 := by
  have hexp : ∀ i : Fin Q, S.weight i * ⟪S.vel i, u⟫_ℝ ^ 2 =
      ∑ α : Fin d, ∑ β : Fin d, (u α * u β) * (S.weight i * S.vel i α * S.vel i β) := fun i ↦ by
    rw [inner_eq_sum_coord, sq]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ α : Fin d,
      (∑ i : Fin Q, ∑ β : Fin d, (u α * u β) * (S.weight i * S.vel i α * S.vel i β)) =
      ∑ β : Fin d, (u α * u β) * (∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β) := fun α ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ by rw [← Finset.mul_sum]
  simp_rw [hswap, sum_weight_mul_vel_mul_vel]
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_coord, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ by simp [mul_comm]

private lemma sum_w_vel_inner_sq_zero {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S]
    (γ : Fin d) (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin Q, S.weight i * S.vel i γ * ⟪S.vel i, u⟫_ℝ ^ 2 = 0 := by
  have hexp : ∀ i : Fin Q, S.weight i * S.vel i γ * ⟪S.vel i, u⟫_ℝ ^ 2 =
      ∑ α : Fin d, ∑ β : Fin d,
        (u α * u β) * (S.weight i * S.vel i γ * S.vel i α * S.vel i β) := fun i ↦ by
    rw [inner_eq_sum_coord, sq]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  rw [← Finset.mul_sum, sum_weight_mul_vel_three, mul_zero]

/-- Incompressible LBM hydrodynamic equilibrium distribution
`f_i^{eq,LBM} = w_i (ρ + 3 ⟨c_i, u⟩ + (9 / 2) ⟨c_i, u⟩² - (3 / 2) ‖u‖²)`. -/
noncomputable def lbmHydroEq {d Q : ℕ} (S : LatticeStencil d Q) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin Q) : ℝ :=
  S.weight i * (ρ + 3 * ⟪S.vel i, u⟫_ℝ + (9 / 2) * ⟪S.vel i, u⟫_ℝ ^ 2 - (3 / 2) * ‖u‖ ^ 2)

/-- Definitional unfolding of `lbmHydroEq`. -/
theorem lbmHydroEq_def {d Q : ℕ} (S : LatticeStencil d Q) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin Q) :
    lbmHydroEq S ρ u i =
      S.weight i * (ρ + 3 * ⟪S.vel i, u⟫_ℝ + (9 / 2) * ⟪S.vel i, u⟫_ℝ ^ 2 - (3 / 2) * ‖u‖ ^ 2) :=
  rfl

/-- Zeroth moment of `lbmHydroEq` recovers `ρ` on any isotropic stencil. -/
@[simp]
theorem sum_lbmHydroEq {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S] (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin Q, lbmHydroEq S ρ u i = ρ := by
  have hexp : ∀ i : Fin Q, lbmHydroEq S ρ u i =
      S.weight i * ρ + 3 * (S.weight i * ⟪S.vel i, u⟫_ℝ) +
        (9 / 2) * (S.weight i * ⟪S.vel i, u⟫_ℝ ^ 2) - ((3 / 2) * ‖u‖ ^ 2) * S.weight i :=
    fun i ↦ by rw [lbmHydroEq_def]; ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, sum_weight, sum_w_inner_zero, sum_w_inner_sq]
  ring

/-- First moment (`macroVelocity`) of `lbmHydroEq` recovers `u` on any isotropic stencil. -/
@[simp]
theorem macroVelocity_lbmHydroEq {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S]
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    macroVelocity S (lbmHydroEq S ρ u) = u := by
  ext α
  rw [macroVelocity_apply]
  have hexp : ∀ i : Fin Q, S.vel i α * lbmHydroEq S ρ u i =
      ρ * (S.weight i * S.vel i α) + 3 * (S.weight i * S.vel i α * ⟪S.vel i, u⟫_ℝ) +
        (9 / 2) * (S.weight i * S.vel i α * ⟪S.vel i, u⟫_ℝ ^ 2) -
        ((3 / 2) * ‖u‖ ^ 2) * (S.weight i * S.vel i α) := fun i ↦ by
    rw [lbmHydroEq_def]; ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_weight_mul_vel, sum_w_vel_inner, sum_w_vel_inner_sq_zero]
  ring

/-- LBM thermal equilibrium distribution `g_i^{eq,LBM} = w_i T (1 + 3 ⟨c_i, u⟩)`. -/
noncomputable def lbmThermalEq {d Q : ℕ} (S : LatticeStencil d Q) (T : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin Q) : ℝ :=
  S.weight i * T * (1 + 3 * ⟪S.vel i, u⟫_ℝ)

/-- Definitional unfolding of `lbmThermalEq`. -/
theorem lbmThermalEq_def {d Q : ℕ} (S : LatticeStencil d Q) (T : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin Q) :
    lbmThermalEq S T u i = S.weight i * T * (1 + 3 * ⟪S.vel i, u⟫_ℝ) := rfl

/-- Zeroth moment of `lbmThermalEq` recovers `T` on any isotropic stencil. -/
@[simp]
theorem sum_lbmThermalEq {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S] (T : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin Q, lbmThermalEq S T u i = T := by
  have hexp : ∀ i : Fin Q, lbmThermalEq S T u i =
      S.weight i * T + (3 * T) * (S.weight i * ⟪S.vel i, u⟫_ℝ) := fun i ↦ by
    rw [lbmThermalEq_def]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_weight,
    sum_w_inner_zero]
  ring

/-- LKS hydrodynamic equilibrium distribution
`f_i^{eq,LKS} = f_i^{eq,LBM} + w_i Δx A ∑_{α,β} S_{αβ} c_{iα} c_{iβ}`. -/
noncomputable def lksHydroEq {d Q : ℕ} (S : LatticeStencil d Q) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (Smat : Fin d → Fin d → ℝ) (dx A : ℝ) (i : Fin Q) : ℝ :=
  lbmHydroEq S ρ u i +
    S.weight i * dx * A * ∑ α : Fin d, ∑ β : Fin d, Smat α β * S.vel i α * S.vel i β

/-- Definitional unfolding of `lksHydroEq`. -/
theorem lksHydroEq_def {d Q : ℕ} (S : LatticeStencil d Q) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (Smat : Fin d → Fin d → ℝ) (dx A : ℝ) (i : Fin Q) :
    lksHydroEq S ρ u Smat dx A i =
      lbmHydroEq S ρ u i +
        S.weight i * dx * A * ∑ α : Fin d, ∑ β : Fin d, Smat α β * S.vel i α * S.vel i β := rfl

/-- When the velocity-gradient tensor vanishes, `lksHydroEq` reduces to `lbmHydroEq`. -/
@[simp]
theorem lksHydroEq_zero_grad {d Q : ℕ} (S : LatticeStencil d Q) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (dx A : ℝ) (i : Fin Q) :
    lksHydroEq S ρ u 0 dx A i = lbmHydroEq S ρ u i := by
  simp [lksHydroEq_def]

/-- Zeroth moment of `lksHydroEq` equals `ρ + (1 / 3) Δx A ∑ α, S_{αα}` on any isotropic stencil.
-/
@[simp]
theorem sum_lksHydroEq {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S] (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (Smat : Fin d → Fin d → ℝ) (dx A : ℝ) :
    ∑ i : Fin Q, lksHydroEq S ρ u Smat dx A i = ρ + (1 / 3) * dx * A * ∑ α : Fin d, Smat α α := by
  simp_rw [lksHydroEq_def, Finset.sum_add_distrib, sum_lbmHydroEq]
  congr 1
  have hexp : ∀ i : Fin Q,
      S.weight i * dx * A * ∑ α : Fin d, ∑ β : Fin d, Smat α β * S.vel i α * S.vel i β =
      (dx * A) * ∑ α : Fin d, ∑ β : Fin d, Smat α β * (S.weight i * S.vel i α * S.vel i β) :=
    fun i ↦ by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  simp_rw [hexp, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : ∀ α : Fin d,
      (∑ i : Fin Q, ∑ β : Fin d, Smat α β * (S.weight i * S.vel i α * S.vel i β)) =
      ∑ β : Fin d, Smat α β * (∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β) := fun α ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ by rw [← Finset.mul_sum]
  simp_rw [hswap, sum_weight_mul_vel_mul_vel]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
  ring

/-- LKS thermal equilibrium distribution with additive diffusive-flux term:
`g_i^{eq,LKS} = g_i^{eq,LBM} + w_i Δx B ⟨c_i, ∇T⟩`. -/
noncomputable def lksThermalEq {d Q : ℕ} (S : LatticeStencil d Q) (T : ℝ)
    (u gradT : EuclideanSpace ℝ (Fin d)) (dx B : ℝ) (i : Fin Q) : ℝ :=
  lbmThermalEq S T u i + S.weight i * dx * B * ⟪S.vel i, gradT⟫_ℝ

/-- Definitional unfolding of `lksThermalEq`. -/
theorem lksThermalEq_def {d Q : ℕ} (S : LatticeStencil d Q) (T : ℝ)
    (u gradT : EuclideanSpace ℝ (Fin d)) (dx B : ℝ) (i : Fin Q) :
    lksThermalEq S T u gradT dx B i =
      lbmThermalEq S T u i + S.weight i * dx * B * ⟪S.vel i, gradT⟫_ℝ := rfl

/-- When `∇T = 0`, `lksThermalEq` reduces to `lbmThermalEq`. -/
@[simp]
theorem lksThermalEq_zero_grad {d Q : ℕ} (S : LatticeStencil d Q) (T : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (dx B : ℝ) (i : Fin Q) :
    lksThermalEq S T u 0 dx B i = lbmThermalEq S T u i := by
  simp [lksThermalEq_def]

/-- Zeroth moment of `lksThermalEq` recovers `T` on any isotropic stencil. -/
@[simp]
theorem sum_lksThermalEq {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S] (T : ℝ)
    (u gradT : EuclideanSpace ℝ (Fin d)) (dx B : ℝ) :
    ∑ i : Fin Q, lksThermalEq S T u gradT dx B i = T := by
  have hexp : ∀ i : Fin Q, lksThermalEq S T u gradT dx B i =
      lbmThermalEq S T u i + (dx * B) * (S.weight i * ⟪S.vel i, gradT⟫_ℝ) := fun i ↦ by
    rw [lksThermalEq_def]; ring
  simp_rw [hexp, Finset.sum_add_distrib, sum_lbmThermalEq, ← Finset.mul_sum, sum_w_inner_zero]
  ring

/-- First moment of `lksThermalEq` recovers `T u_α + (1 / 3) Δx B (∇T)_α`. -/
@[simp]
theorem sum_vel_mul_lksThermalEq {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S]
    (T : ℝ) (u gradT : EuclideanSpace ℝ (Fin d)) (dx B : ℝ) (α : Fin d) :
    ∑ i : Fin Q, S.vel i α * lksThermalEq S T u gradT dx B i =
      T * u α + (1 / 3) * dx * B * gradT α := by
  have hexp : ∀ i : Fin Q, S.vel i α * lksThermalEq S T u gradT dx B i =
      T * (S.weight i * S.vel i α) + (3 * T) * (S.weight i * S.vel i α * ⟪S.vel i, u⟫_ℝ) +
        (dx * B) * (S.weight i * S.vel i α * ⟪S.vel i, gradT⟫_ℝ) := fun i ↦ by
    rw [lksThermalEq_def, lbmThermalEq_def]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_weight_mul_vel, sum_w_vel_inner]
  ring

/-- Effective LKS thermal diffusivity `K = (1 / 3) Δx (1 / 2 - B)`. -/
noncomputable def lksThermalDiffusivity (dx B : ℝ) : ℝ :=
  (1 / 3 : ℝ) * dx * (1 / 2 - B)

/-- Definitional unfolding of `lksThermalDiffusivity`. -/
theorem lksThermalDiffusivity_def (dx B : ℝ) :
    lksThermalDiffusivity dx B = (1 / 3 : ℝ) * dx * (1 / 2 - B) := rfl

/-- Characterization of `lksThermalDiffusivity dx B = K` for `dx ≠ 0`. -/
theorem lksThermalDiffusivity_eq_iff {dx : ℝ} (hdx : dx ≠ 0) (B K : ℝ) :
    lksThermalDiffusivity dx B = K ↔ B = 1 / 2 - 3 * K / dx := by
  rw [lksThermalDiffusivity_def]
  constructor <;> intro h
  · field_simp [hdx]
    linarith
  · rw [h]
    field_simp [hdx]
    ring

end NumericalAnalysis.LatticeBoltzmann
