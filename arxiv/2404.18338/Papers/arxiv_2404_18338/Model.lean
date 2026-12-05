module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyao Xu, Dennis Gläser, "An extension of
   the box method discrete fracture model (Box-DFM) to include low-permeable barriers with
   minimal additional degrees of freedom", arXiv:2404.18338 (v1),
   https://arxiv.org/abs/2404.18338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.TaylorHood
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous Darcy Models and Exact Analytical Convergence Solution

Formalization of the two-dimensional steady-state single-phase Darcy flow models (equi-dimensional
bulk PDE, Dirichlet/Neumann boundary conditions, and hybrid-dimensional fracture and barrier
interface transmission conditions) and exact analytical verification of the discontinuous-pressure
barrier benchmark from Xu and Gläser (`arXiv:2404.18338v1`, Section 2 and Example 1), proved
entirely under standard Lean axioms.

## Main declarations
* `darcyFlux2D`, `darcyFlux2DField`, `div2D_darcyFlux2D_one`, `div2D_darcyFlux2DField_one`,
  `div2D_darcyFlux2D_smul_one`, `div2D_darcyFlux2DField_smul_one`.
* `SatisfiesEquiDimDarcy`, `SatisfiesDarcyBC`, `SatisfiesHybridMatrixPDE`, `tangentialDeriv2D`,
  `fractureVelocity2D`, `SatisfiesFractureInterface`, `SatisfiesBarrierInterface`,
  `SatisfiesBarrierInterface.normalFlux_sum_eq_zero`, `SatisfiesBarrierInterface.symm`.
* `example1OmegaMinus`, `example1OmegaPlus`, `example1Gamma`, `example1NormalMinus`,
  `example1NormalPlus`, `example1Tangent`, `example1PM`, `example1QM`, `example1PP`, `example1QP`.
* `partialX_example1PM`, `partialY_example1PM`, `partialX_example1PP`, `partialY_example1PP`,
  `grad2D_example1PM`, `grad2D_example1PP`, `laplacianScalar2D_example1PM`,
  `laplacianScalar2D_example1PP`, `div2D_darcyFlux_example1PM`, `div2D_darcyFlux_example1PP`.
* `example1_satisfies_hybridMatrixPDE`, `example1_satisfies_barrierInterface_of_ratio`,
  `example1_satisfies_barrierInterface`, `example1_pressure_jump`, `example1_pressure_jump_pos`,
  `example1_pressure_jump_ne_zero`, `fractureWitness_satisfies_model`.
-/

public section

namespace Papers.arxiv_2404_18338

open PaperLib.FiniteElement.TaylorHood
open scoped InnerProductSpace

/-! ### Private calculus helpers for planar operators -/

private lemma partialX_eq_deriv (φ : Vec2 → ℝ) (x : Vec2) :
    partialX φ x =
      deriv (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 := rfl

private lemma partialY_eq_deriv (φ : Vec2 → ℝ) (x : Vec2) :
    partialY φ x =
      deriv (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0 := rfl

private lemma div2D_eq (u : Vec2 → Vec2) (x : Vec2) :
    div2D u x = partialX (fun y ↦ u y 0) x + partialY (fun y ↦ u y 1) x := rfl

private lemma laplacianScalar2D_eq (φ : Vec2 → ℝ) (x : Vec2) :
    laplacianScalar2D φ x = partialX (partialX φ) x + partialY (partialY φ) x := rfl

private lemma grad2D_eq_vec2 (φ : Vec2 → ℝ) (x : Vec2) :
    grad2D φ x = vec2 (partialX φ x) (partialY φ x) := rfl

private lemma hasDerivAt_const_add_id (a : ℝ) : HasDerivAt (fun s : ℝ ↦ a + s) 1 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).const_add a

private lemma partialX_eq_of_hasDerivAt {φ : Vec2 → ℝ} {x : Vec2} {d : ℝ}
    (h : HasDerivAt (fun s : ℝ ↦ φ (vec2 (x 0 + s) (x 1))) d 0) :
    partialX φ x = d := by
  have hfun : (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) =
      fun s : ℝ ↦ φ (vec2 (x 0 + s) (x 1)) := by
    funext s; congr 1; ext i; fin_cases i <;> simp
  rw [partialX_eq_deriv, hfun, h.deriv]

private lemma partialY_eq_of_hasDerivAt {φ : Vec2 → ℝ} {x : Vec2} {d : ℝ}
    (h : HasDerivAt (fun s : ℝ ↦ φ (vec2 (x 0) (x 1 + s))) d 0) :
    partialY φ x = d := by
  have hfun : (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
      fun s : ℝ ↦ φ (vec2 (x 0) (x 1 + s)) := by
    funext s; congr 1; ext i; fin_cases i <;> simp
  rw [partialY_eq_deriv, hfun, h.deriv]

private lemma partialX_neg (φ : Vec2 → ℝ) (x : Vec2) :
    partialX (fun y ↦ -φ y) x = -partialX φ x := by
  rw [partialX_eq_deriv, partialX_eq_deriv]; exact deriv.neg

private lemma partialY_neg (φ : Vec2 → ℝ) (x : Vec2) :
    partialY (fun y ↦ -φ y) x = -partialY φ x := by
  rw [partialY_eq_deriv, partialY_eq_deriv]; exact deriv.neg

private lemma partialX_const_mul (c : ℝ) (φ : Vec2 → ℝ) (x : Vec2) :
    partialX (fun y ↦ c * φ y) x = c * partialX φ x := by
  rw [partialX_eq_deriv, partialX_eq_deriv]; exact deriv_const_mul_field c

private lemma partialY_const_mul (c : ℝ) (φ : Vec2 → ℝ) (x : Vec2) :
    partialY (fun y ↦ c * φ y) x = c * partialY φ x := by
  rw [partialY_eq_deriv, partialY_eq_deriv]; exact deriv_const_mul_field c

/-! ### 1. Continuous Darcy and Hybrid-Dimensional Interface Models -/

/-- Planar Darcy flux `-K ∇p` for a constant permeability tensor `K`. -/
noncomputable def darcyFlux2D (K : Matrix (Fin 2) (Fin 2) ℝ) (p : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  -(Matrix.toEuclideanLin K (grad2D p x))

theorem darcyFlux2D_def (K : Matrix (Fin 2) (Fin 2) ℝ) (p : Vec2 → ℝ) :
    darcyFlux2D K p = fun x ↦ -(Matrix.toEuclideanLin K (grad2D p x)) := by rfl

@[simp] theorem darcyFlux2D_apply (K : Matrix (Fin 2) (Fin 2) ℝ) (p : Vec2 → ℝ) (x : Vec2) :
    darcyFlux2D K p x = -(Matrix.toEuclideanLin K (grad2D p x)) := by rfl

/-- Planar Darcy flux `-K(x) ∇p(x)` for a spatially varying permeability tensor field `K`. -/
noncomputable def darcyFlux2DField (K : Vec2 → Matrix (Fin 2) (Fin 2) ℝ) (p : Vec2 → ℝ)
    (x : Vec2) : Vec2 :=
  -(Matrix.toEuclideanLin (K x) (grad2D p x))

theorem darcyFlux2DField_def (K : Vec2 → Matrix (Fin 2) (Fin 2) ℝ) (p : Vec2 → ℝ) :
    darcyFlux2DField K p = fun x ↦ -(Matrix.toEuclideanLin (K x) (grad2D p x)) := by rfl

@[simp] theorem darcyFlux2DField_apply (K : Vec2 → Matrix (Fin 2) (Fin 2) ℝ) (p : Vec2 → ℝ)
    (x : Vec2) : darcyFlux2DField K p x = -(Matrix.toEuclideanLin (K x) (grad2D p x)) := by rfl

theorem darcyFlux2DField_const (K : Matrix (Fin 2) (Fin 2) ℝ) (p : Vec2 → ℝ) :
    darcyFlux2DField (fun _ ↦ K) p = darcyFlux2D K p := by rfl

/-- For identity permeability `K = I`, the Darcy flux reduces to `-∇p`. -/
theorem darcyFlux2D_one (p : Vec2 → ℝ) (x : Vec2) :
    darcyFlux2D 1 p x = -grad2D p x := by
  simp [darcyFlux2D_apply]

/-- For the constant identity permeability field, the Darcy flux reduces to `-∇p`. -/
theorem darcyFlux2DField_one (p : Vec2 → ℝ) (x : Vec2) :
    darcyFlux2DField (fun _ ↦ 1) p x = -grad2D p x :=
  darcyFlux2D_one p x

/-- For isotropic scalar permeability `k • I`, the Darcy flux reduces to `-k • ∇p`. -/
theorem darcyFlux2D_smul_one (k : ℝ) (p : Vec2 → ℝ) (x : Vec2) :
    darcyFlux2D (k • (1 : Matrix (Fin 2) (Fin 2) ℝ)) p x = -(k • grad2D p x) := by
  simp [darcyFlux2D_apply]

/-- For constant isotropic permeability field `k • I`, the Darcy flux reduces to `-k • ∇p`. -/
theorem darcyFlux2DField_smul_one (k : ℝ) (p : Vec2 → ℝ) (x : Vec2) :
    darcyFlux2DField (fun _ ↦ k • (1 : Matrix (Fin 2) (Fin 2) ℝ)) p x = -(k • grad2D p x) :=
  darcyFlux2D_smul_one k p x

/-- For identity permeability, the Darcy flux divergence equals `-Δp`. -/
theorem div2D_darcyFlux2D_one (p : Vec2 → ℝ) (x : Vec2) :
    div2D (darcyFlux2D 1 p) x = -laplacianScalar2D p x := by
  rw [div2D_eq, laplacianScalar2D_eq]
  have h0 : (fun y : Vec2 ↦ darcyFlux2D 1 p y 0) = fun y ↦ -partialX p y := by
    funext y; rw [darcyFlux2D_one, PiLp.neg_apply, grad2D_zero]
  have h1 : (fun y : Vec2 ↦ darcyFlux2D 1 p y 1) = fun y ↦ -partialY p y := by
    funext y; rw [darcyFlux2D_one, PiLp.neg_apply, grad2D_one]
  rw [h0, h1, partialX_neg, partialY_neg]; ring

/-- For the constant identity permeability field, the Darcy flux divergence equals `-Δp`. -/
theorem div2D_darcyFlux2DField_one (p : Vec2 → ℝ) (x : Vec2) :
    div2D (darcyFlux2DField (fun _ ↦ 1) p) x = -laplacianScalar2D p x :=
  div2D_darcyFlux2D_one p x

/-- For constant isotropic scalar permeability `k • I`, the Darcy divergence equals `-k Δp`. -/
theorem div2D_darcyFlux2D_smul_one (k : ℝ) (p : Vec2 → ℝ) (x : Vec2) :
    div2D (darcyFlux2D (k • (1 : Matrix (Fin 2) (Fin 2) ℝ)) p) x =
      -k * laplacianScalar2D p x := by
  rw [div2D_eq, laplacianScalar2D_eq]
  have h0 : (fun y : Vec2 ↦ darcyFlux2D (k • (1 : Matrix (Fin 2) (Fin 2) ℝ)) p y 0) =
      fun y ↦ -(k * partialX p y) := by
    funext y; rw [darcyFlux2D_smul_one, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, grad2D_zero]
  have h1 : (fun y : Vec2 ↦ darcyFlux2D (k • (1 : Matrix (Fin 2) (Fin 2) ℝ)) p y 1) =
      fun y ↦ -(k * partialY p y) := by
    funext y; rw [darcyFlux2D_smul_one, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, grad2D_one]
  rw [h0, h1, partialX_neg, partialY_neg, partialX_const_mul, partialY_const_mul]; ring

/-- For constant isotropic permeability field `k • I`, the Darcy divergence equals `-k Δp`. -/
theorem div2D_darcyFlux2DField_smul_one (k : ℝ) (p : Vec2 → ℝ) (x : Vec2) :
    div2D (darcyFlux2DField (fun _ ↦ k • (1 : Matrix (Fin 2) (Fin 2) ℝ)) p) x =
      -k * laplacianScalar2D p x :=
  div2D_darcyFlux2D_smul_one k p x

/-- Equi-dimensional steady single-phase Darcy PDE `-∇ · (K ∇p) = q` on a planar domain `Ω`. -/
def SatisfiesEquiDimDarcy (Ω : Set Vec2) (K : Vec2 → Matrix (Fin 2) (Fin 2) ℝ)
    (p q : Vec2 → ℝ) : Prop :=
  ∀ x ∈ Ω, div2D (darcyFlux2DField K p) x = q x

theorem satisfiesEquiDimDarcy_iff (Ω : Set Vec2) (K : Vec2 → Matrix (Fin 2) (Fin 2) ℝ)
    (p q : Vec2 → ℝ) :
    SatisfiesEquiDimDarcy Ω K p q ↔ ∀ x ∈ Ω, div2D (darcyFlux2DField K p) x = q x := Iff.rfl

/-- For identity permeability, the equi-dimensional Darcy PDE is Poisson's equation `-Δp = q`. -/
theorem satisfiesEquiDimDarcy_one_iff (Ω : Set Vec2) (p q : Vec2 → ℝ) :
    SatisfiesEquiDimDarcy Ω (fun _ ↦ 1) p q ↔ ∀ x ∈ Ω, -laplacianScalar2D p x = q x := by
  simp only [satisfiesEquiDimDarcy_iff, div2D_darcyFlux2DField_one]

/-- Dirichlet and Neumann boundary conditions `p = g_D` on `Γ_D` and `-(K ∇p) · n = g_N` on
`Γ_N`. -/
def SatisfiesDarcyBC (Γ_D Γ_N : Set Vec2) (K : Vec2 → Matrix (Fin 2) (Fin 2) ℝ)
    (n : Vec2 → Vec2) (g_D g_N p : Vec2 → ℝ) : Prop :=
  (∀ x ∈ Γ_D, p x = g_D x) ∧ (∀ x ∈ Γ_N, ⟪darcyFlux2DField K p x, n x⟫_ℝ = g_N x)

theorem satisfiesDarcyBC_iff (Γ_D Γ_N : Set Vec2) (K : Vec2 → Matrix (Fin 2) (Fin 2) ℝ)
    (n : Vec2 → Vec2) (g_D g_N p : Vec2 → ℝ) :
    SatisfiesDarcyBC Γ_D Γ_N K n g_D g_N p ↔
      (∀ x ∈ Γ_D, p x = g_D x) ∧ (∀ x ∈ Γ_N, ⟪darcyFlux2DField K p x, n x⟫_ℝ = g_N x) :=
  Iff.rfl

/-- Bulk porous-matrix PDEs `-∇ · (K_m^± ∇p^±) = q^±` on the two subdomains `Ωm` and `Ωp` of the
hybrid-dimensional interface model. -/
def SatisfiesHybridMatrixPDE (Ωm Ωp : Set Vec2)
    (Km Kp : Vec2 → Matrix (Fin 2) (Fin 2) ℝ) (pm pp qm qp : Vec2 → ℝ) : Prop :=
  SatisfiesEquiDimDarcy Ωm Km pm qm ∧ SatisfiesEquiDimDarcy Ωp Kp pp qp

theorem satisfiesHybridMatrixPDE_iff (Ωm Ωp : Set Vec2)
    (Km Kp : Vec2 → Matrix (Fin 2) (Fin 2) ℝ) (pm pp qm qp : Vec2 → ℝ) :
    SatisfiesHybridMatrixPDE Ωm Ωp Km Kp pm pp qm qp ↔
      SatisfiesEquiDimDarcy Ωm Km pm qm ∧ SatisfiesEquiDimDarcy Ωp Kp pp qp := Iff.rfl

/-- Planar tangential directional derivative `∇_τ φ(x) = ⟪∇φ(x), τ(x)⟫_ℝ` along a unit tangent
field `τ` on a one-dimensional interface. -/
noncomputable def tangentialDeriv2D (τ : Vec2 → Vec2) (φ : Vec2 → ℝ) (x : Vec2) : ℝ :=
  ⟪grad2D φ x, τ x⟫_ℝ

theorem tangentialDeriv2D_def (τ : Vec2 → Vec2) (φ : Vec2 → ℝ) :
    tangentialDeriv2D τ φ = fun x ↦ ⟪grad2D φ x, τ x⟫_ℝ := by rfl

@[simp] theorem tangentialDeriv2D_apply (τ : Vec2 → Vec2) (φ : Vec2 → ℝ) (x : Vec2) :
    tangentialDeriv2D τ φ x = ⟪grad2D φ x, τ x⟫_ℝ := by rfl

/-- Tangential Darcy velocity `u_f(x) = -k_f ∇_τ p_f(x)` inside a high-permeable fracture. -/
noncomputable def fractureVelocity2D (τ : Vec2 → Vec2) (kf : ℝ) (pf : Vec2 → ℝ) (x : Vec2) : ℝ :=
  -kf * tangentialDeriv2D τ pf x

theorem fractureVelocity2D_def (τ : Vec2 → Vec2) (kf : ℝ) (pf : Vec2 → ℝ) :
    fractureVelocity2D τ kf pf = fun x ↦ -kf * tangentialDeriv2D τ pf x := by rfl

@[simp] theorem fractureVelocity2D_apply (τ : Vec2 → Vec2) (kf : ℝ) (pf : Vec2 → ℝ) (x : Vec2) :
    fractureVelocity2D τ kf pf x = -kf * ⟪grad2D pf x, τ x⟫_ℝ := by rfl

/-- Hybrid-dimensional high-permeable fracture interface conditions on a one-dimensional interface
`γ` with unit tangent field `τ` and outward unit normals `nm`, `np`: pressure continuity
`p_f = p^±`, tangential Darcy law `u_f = -k_f ∇_τ p_f`, and mass balance
`a ∇_τ · u_f = -(K_m^- ∇p^- · n^- + K_m^+ ∇p^+ · n^+)`. -/
def SatisfiesFractureInterface (γ : Set Vec2) (Km Kp : Vec2 → Matrix (Fin 2) (Fin 2) ℝ)
    (nm np τ : Vec2 → Vec2) (a kf : ℝ) (pm pp pf : Vec2 → ℝ) : Prop :=
  ∀ x ∈ γ,
    pf x = pm x ∧ pf x = pp x ∧
    a * tangentialDeriv2D τ (fractureVelocity2D τ kf pf) x =
      -(⟪Matrix.toEuclideanLin (Km x) (grad2D pm x), nm x⟫_ℝ +
        ⟪Matrix.toEuclideanLin (Kp x) (grad2D pp x), np x⟫_ℝ)

theorem satisfiesFractureInterface_iff (γ : Set Vec2)
    (Km Kp : Vec2 → Matrix (Fin 2) (Fin 2) ℝ) (nm np τ : Vec2 → Vec2) (a kf : ℝ)
    (pm pp pf : Vec2 → ℝ) :
    SatisfiesFractureInterface γ Km Kp nm np τ a kf pm pp pf ↔
      ∀ x ∈ γ,
        pf x = pm x ∧ pf x = pp x ∧
        a * tangentialDeriv2D τ (fractureVelocity2D τ kf pf) x =
          -(⟪Matrix.toEuclideanLin (Km x) (grad2D pm x), nm x⟫_ℝ +
            ⟪Matrix.toEuclideanLin (Kp x) (grad2D pp x), np x⟫_ℝ) := Iff.rfl

/-- Hybrid-dimensional low-permeable barrier interface transmission condition on `γ`:
`-K_m^- ∇p^- · n^- = K_m^+ ∇p^+ · n^+ = -k_b (p^+ - p^-) / a`. -/
def SatisfiesBarrierInterface (γ : Set Vec2) (Km Kp : Vec2 → Matrix (Fin 2) (Fin 2) ℝ)
    (nm np : Vec2 → Vec2) (a kb : ℝ) (pm pp : Vec2 → ℝ) : Prop :=
  ∀ x ∈ γ,
    -⟪Matrix.toEuclideanLin (Km x) (grad2D pm x), nm x⟫_ℝ =
      ⟪Matrix.toEuclideanLin (Kp x) (grad2D pp x), np x⟫_ℝ ∧
    ⟪Matrix.toEuclideanLin (Kp x) (grad2D pp x), np x⟫_ℝ = -kb * ((pp x - pm x) / a)

theorem satisfiesBarrierInterface_iff (γ : Set Vec2)
    (Km Kp : Vec2 → Matrix (Fin 2) (Fin 2) ℝ) (nm np : Vec2 → Vec2) (a kb : ℝ)
    (pm pp : Vec2 → ℝ) :
    SatisfiesBarrierInterface γ Km Kp nm np a kb pm pp ↔
      ∀ x ∈ γ,
        -⟪Matrix.toEuclideanLin (Km x) (grad2D pm x), nm x⟫_ℝ =
          ⟪Matrix.toEuclideanLin (Kp x) (grad2D pp x), np x⟫_ℝ ∧
        ⟪Matrix.toEuclideanLin (Kp x) (grad2D pp x), np x⟫_ℝ = -kb * ((pp x - pm x) / a) :=
  Iff.rfl

/-- Across a low-permeable barrier with negligible tangential flow, the net normal Darcy flux
entering the interface from the two bulk subdomains vanishes pointwise. -/
theorem SatisfiesBarrierInterface.normalFlux_sum_eq_zero {γ : Set Vec2}
    {Km Kp : Vec2 → Matrix (Fin 2) (Fin 2) ℝ} {nm np : Vec2 → Vec2} {a kb : ℝ}
    {pm pp : Vec2 → ℝ} (h : SatisfiesBarrierInterface γ Km Kp nm np a kb pm pp)
    {x : Vec2} (hx : x ∈ γ) :
    ⟪darcyFlux2DField Km pm x, nm x⟫_ℝ + ⟪darcyFlux2DField Kp pp x, np x⟫_ℝ = 0 := by
  have hflux := (h x hx).1
  simp only [darcyFlux2DField_apply, inner_neg_left]
  linarith

/-- The low-permeable barrier transmission condition is symmetric under exchanging the minus and
plus sides of the interface. -/
theorem SatisfiesBarrierInterface.symm {γ : Set Vec2}
    {Km Kp : Vec2 → Matrix (Fin 2) (Fin 2) ℝ} {nm np : Vec2 → Vec2} {a kb : ℝ}
    {pm pp : Vec2 → ℝ} (h : SatisfiesBarrierInterface γ Km Kp nm np a kb pm pp) :
    SatisfiesBarrierInterface γ Kp Km np nm a kb pp pm := by
  intro x hx
  rcases h x hx with ⟨h1, h2⟩
  refine ⟨by linarith, ?_⟩
  have hneg : -kb * ((pm x - pp x) / a) = -(-kb * ((pp x - pm x) / a)) := by ring
  linarith

/-! ### 2. Convergence Benchmark Exact Analytical Solution -/

/-- Left bulk subdomain `[0, 1/2] × [0, 1]` of the barrier convergence test. -/
def example1OmegaMinus : Set Vec2 :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}

@[simp] theorem mem_example1OmegaMinus_iff (x : Vec2) :
    x ∈ example1OmegaMinus ↔ x 0 ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Right bulk subdomain `[1/2, 1] × [0, 1]` of the barrier convergence test. -/
def example1OmegaPlus : Set Vec2 :=
  {x | x 0 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}

@[simp] theorem mem_example1OmegaPlus_iff (x : Vec2) :
    x ∈ example1OmegaPlus ↔ x 0 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Vertical barrier interface `{x = 1/2, 0 ≤ y ≤ 1}` separating the two bulk subdomains. -/
def example1Gamma : Set Vec2 :=
  {x | x 0 = 1 / 2 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}

@[simp] theorem mem_example1Gamma_iff (x : Vec2) :
    x ∈ example1Gamma ↔ x 0 = 1 / 2 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- The vertical interface is precisely the intersection of the two closed subdomains. -/
theorem example1Gamma_eq_inter :
    example1Gamma = example1OmegaMinus ∩ example1OmegaPlus := by
  ext x
  simp only [mem_example1Gamma_iff, Set.mem_inter_iff, mem_example1OmegaMinus_iff,
    mem_example1OmegaPlus_iff, Set.mem_Icc]
  constructor
  · rintro ⟨hx0, hy⟩
    exact ⟨⟨⟨by linarith, by linarith⟩, hy⟩, ⟨⟨by linarith, by linarith⟩, hy⟩⟩
  · rintro ⟨⟨⟨_, hle⟩, hy⟩, ⟨⟨hge, _⟩, _⟩⟩
    exact ⟨le_antisymm hle hge, hy⟩

/-- Unit outer normal `(1, 0)` from the left subdomain onto the vertical interface. -/
def example1NormalMinus : Vec2 := vec2 1 0
theorem example1NormalMinus_def : example1NormalMinus = vec2 1 0 := by rfl
@[simp] theorem example1NormalMinus_zero : example1NormalMinus 0 = 1 := by rfl
@[simp] theorem example1NormalMinus_one : example1NormalMinus 1 = 0 := by rfl

theorem norm_example1NormalMinus : ‖example1NormalMinus‖ = 1 := by
  rw [example1NormalMinus_def]
  have hsq : ‖vec2 1 0‖ ^ 2 = 1 := by rw [norm_vec2_sq]; norm_num
  nlinarith [norm_nonneg (vec2 1 0)]

/-- Unit outer normal `(-1, 0)` from the right subdomain onto the vertical interface. -/
def example1NormalPlus : Vec2 := vec2 (-1) 0
theorem example1NormalPlus_def : example1NormalPlus = vec2 (-1) 0 := by rfl
@[simp] theorem example1NormalPlus_zero : example1NormalPlus 0 = -1 := by rfl
@[simp] theorem example1NormalPlus_one : example1NormalPlus 1 = 0 := by rfl

theorem example1NormalPlus_eq_neg : example1NormalPlus = -example1NormalMinus := by
  ext i; fin_cases i <;> simp [example1NormalPlus_def, example1NormalMinus_def]

theorem norm_example1NormalPlus : ‖example1NormalPlus‖ = 1 := by
  rw [example1NormalPlus_eq_neg, norm_neg, norm_example1NormalMinus]

/-- Unit tangent vector `(0, 1)` along the vertical interface. -/
def example1Tangent : Vec2 := vec2 0 1
theorem example1Tangent_def : example1Tangent = vec2 0 1 := by rfl
@[simp] theorem example1Tangent_zero : example1Tangent 0 = 0 := by rfl
@[simp] theorem example1Tangent_one : example1Tangent 1 = 1 := by rfl

theorem norm_example1Tangent : ‖example1Tangent‖ = 1 := by
  rw [example1Tangent_def]
  have hsq : ‖vec2 0 1‖ ^ 2 = 1 := by rw [norm_vec2_sq]; norm_num
  nlinarith [norm_nonneg (vec2 0 1)]

/-- Exact pressure `p^-(x, y) = sin(x) sin(y)` on the left subdomain. -/
noncomputable def example1PM (x : Vec2) : ℝ := Real.sin (x 0) * Real.sin (x 1)
theorem example1PM_def : example1PM = fun x ↦ Real.sin (x 0) * Real.sin (x 1) := by rfl
@[simp] theorem example1PM_apply (x : Vec2) :
    example1PM x = Real.sin (x 0) * Real.sin (x 1) := by rfl

/-- Exact source `q^-(x, y) = 2 sin(x) sin(y)` on the left subdomain. -/
noncomputable def example1QM (x : Vec2) : ℝ := 2 * Real.sin (x 0) * Real.sin (x 1)
theorem example1QM_def : example1QM = fun x ↦ 2 * Real.sin (x 0) * Real.sin (x 1) := by rfl
@[simp] theorem example1QM_apply (x : Vec2) :
    example1QM x = 2 * Real.sin (x 0) * Real.sin (x 1) := by rfl

/-- Exact pressure `p^+(x, y) = sin(x) sin(y) + cos(1/2) sin(y)` on the right subdomain. -/
noncomputable def example1PP (x : Vec2) : ℝ :=
  example1PM x + Real.cos (1 / 2) * Real.sin (x 1)
theorem example1PP_def :
    example1PP = fun x ↦ example1PM x + Real.cos (1 / 2) * Real.sin (x 1) := by rfl
@[simp] theorem example1PP_apply (x : Vec2) :
    example1PP x = Real.sin (x 0) * Real.sin (x 1) + Real.cos (1 / 2) * Real.sin (x 1) := by rfl

/-- Exact source `q^+(x, y) = 2 sin(x) sin(y) + cos(1/2) sin(y)` on the right subdomain. -/
noncomputable def example1QP (x : Vec2) : ℝ :=
  example1QM x + Real.cos (1 / 2) * Real.sin (x 1)
theorem example1QP_def :
    example1QP = fun x ↦ example1QM x + Real.cos (1 / 2) * Real.sin (x 1) := by rfl
@[simp] theorem example1QP_apply (x : Vec2) :
    example1QP x =
      2 * Real.sin (x 0) * Real.sin (x 1) + Real.cos (1 / 2) * Real.sin (x 1) := by rfl

/-- First partial derivative `∂_x p^-(x, y) = cos(x) sin(y)`. -/
theorem partialX_example1PM (x : Vec2) :
    partialX example1PM x = Real.cos (x 0) * Real.sin (x 1) := by
  apply partialX_eq_of_hasDerivAt
  have h := ((hasDerivAt_const_add_id (x 0)).sin).mul_const (Real.sin (x 1))
  simpa [example1PM_apply] using h

/-- Second partial derivative `∂_y p^-(x, y) = sin(x) cos(y)`. -/
theorem partialY_example1PM (x : Vec2) :
    partialY example1PM x = Real.sin (x 0) * Real.cos (x 1) := by
  apply partialY_eq_of_hasDerivAt
  have h := ((hasDerivAt_const_add_id (x 1)).sin).const_mul (Real.sin (x 0))
  simpa [example1PM_apply] using h

/-- First partial derivative `∂_x p^+(x, y) = cos(x) sin(y)`. -/
theorem partialX_example1PP (x : Vec2) :
    partialX example1PP x = Real.cos (x 0) * Real.sin (x 1) := by
  apply partialX_eq_of_hasDerivAt
  have h := (((hasDerivAt_const_add_id (x 0)).sin).mul_const (Real.sin (x 1))).add_const
    (Real.cos (1 / 2) * Real.sin (x 1))
  simpa [example1PP_apply] using h

/-- Second partial derivative `∂_y p^+(x, y) = sin(x) cos(y) + cos(1/2) cos(y)`. -/
theorem partialY_example1PP (x : Vec2) :
    partialY example1PP x =
      Real.sin (x 0) * Real.cos (x 1) + Real.cos (1 / 2) * Real.cos (x 1) := by
  apply partialY_eq_of_hasDerivAt
  have h := (((hasDerivAt_const_add_id (x 1)).sin).const_mul (Real.sin (x 0))).fun_add
    (((hasDerivAt_const_add_id (x 1)).sin).const_mul (Real.cos (1 / 2)))
  simpa [example1PP_apply] using h

/-- Exact gradient `∇p^-(x, y) = (cos(x) sin(y), sin(x) cos(y))`. -/
theorem grad2D_example1PM (x : Vec2) :
    grad2D example1PM x =
      vec2 (Real.cos (x 0) * Real.sin (x 1)) (Real.sin (x 0) * Real.cos (x 1)) := by
  rw [grad2D_eq_vec2, partialX_example1PM, partialY_example1PM]

/-- Exact gradient `∇p^+(x, y) = (cos(x) sin(y), sin(x) cos(y) + cos(1/2) cos(y))`. -/
theorem grad2D_example1PP (x : Vec2) :
    grad2D example1PP x =
      vec2 (Real.cos (x 0) * Real.sin (x 1))
        (Real.sin (x 0) * Real.cos (x 1) + Real.cos (1 / 2) * Real.cos (x 1)) := by
  rw [grad2D_eq_vec2, partialX_example1PP, partialY_example1PP]

private lemma partialX_partialX_example1PM (x : Vec2) :
    partialX (partialX example1PM) x = -(Real.sin (x 0) * Real.sin (x 1)) := by
  rw [show partialX example1PM = fun y ↦ Real.cos (y 0) * Real.sin (y 1) from
    funext partialX_example1PM]
  apply partialX_eq_of_hasDerivAt
  have h := ((hasDerivAt_const_add_id (x 0)).cos).mul_const (Real.sin (x 1))
  simpa [neg_mul] using h

private lemma partialY_partialY_example1PM (x : Vec2) :
    partialY (partialY example1PM) x = -(Real.sin (x 0) * Real.sin (x 1)) := by
  rw [show partialY example1PM = fun y ↦ Real.sin (y 0) * Real.cos (y 1) from
    funext partialY_example1PM]
  apply partialY_eq_of_hasDerivAt
  have h := ((hasDerivAt_const_add_id (x 1)).cos).const_mul (Real.sin (x 0))
  simpa [mul_neg] using h

/-- Exact Laplacian `Δp^-(x, y) = -q^-(x, y)`. -/
theorem laplacianScalar2D_example1PM (x : Vec2) :
    laplacianScalar2D example1PM x = -example1QM x := by
  rw [laplacianScalar2D_eq, partialX_partialX_example1PM, partialY_partialY_example1PM,
    example1QM_apply]
  ring

/-- Exact Darcy flux divergence `-Δp^-(x, y) = q^-(x, y)` for identity permeability. -/
theorem div2D_darcyFlux_example1PM (x : Vec2) :
    div2D (darcyFlux2DField (fun _ ↦ 1) example1PM) x = example1QM x := by
  rw [div2D_darcyFlux2DField_one, laplacianScalar2D_example1PM, neg_neg]

private lemma partialX_partialX_example1PP (x : Vec2) :
    partialX (partialX example1PP) x = -(Real.sin (x 0) * Real.sin (x 1)) := by
  have heq : partialX example1PP = partialX example1PM := by
    funext y; rw [partialX_example1PP, partialX_example1PM]
  rw [heq, partialX_partialX_example1PM]

private lemma partialY_partialY_example1PP (x : Vec2) :
    partialY (partialY example1PP) x =
      -(Real.sin (x 0) * Real.sin (x 1) + Real.cos (1 / 2) * Real.sin (x 1)) := by
  rw [show partialY example1PP =
      fun y ↦ Real.sin (y 0) * Real.cos (y 1) + Real.cos (1 / 2) * Real.cos (y 1) from
    funext partialY_example1PP]
  apply partialY_eq_of_hasDerivAt
  have h := (((hasDerivAt_const_add_id (x 1)).cos).const_mul (Real.sin (x 0))).fun_add
    (((hasDerivAt_const_add_id (x 1)).cos).const_mul (Real.cos (1 / 2)))
  convert h using 1
  · funext s; simp
  · simp only [add_zero]; ring

/-- Exact Laplacian `Δp^+(x, y) = -q^+(x, y)`. -/
theorem laplacianScalar2D_example1PP (x : Vec2) :
    laplacianScalar2D example1PP x = -example1QP x := by
  rw [laplacianScalar2D_eq, partialX_partialX_example1PP, partialY_partialY_example1PP,
    example1QP_apply]
  ring

/-- Exact Darcy flux divergence `-Δp^+(x, y) = q^+(x, y)` for identity permeability. -/
theorem div2D_darcyFlux_example1PP (x : Vec2) :
    div2D (darcyFlux2DField (fun _ ↦ 1) example1PP) x = example1QP x := by
  rw [div2D_darcyFlux2DField_one, laplacianScalar2D_example1PP, neg_neg]

/-- The analytical convergence-test pressures satisfy the bulk hybrid-dimensional matrix PDEs with
identity permeability on both subdomains. -/
theorem example1_satisfies_hybridMatrixPDE :
    SatisfiesHybridMatrixPDE example1OmegaMinus example1OmegaPlus
      (fun _ ↦ 1) (fun _ ↦ 1) example1PM example1PP example1QM example1QP :=
  ⟨fun x _ ↦ div2D_darcyFlux_example1PM x, fun x _ ↦ div2D_darcyFlux_example1PP x⟩

/-- The analytical convergence-test pressures satisfy the barrier interface transmission condition
on the vertical interface for any barrier aperture `a ≠ 0` and permeability `kb` with
`kb / a = 1`. -/
theorem example1_satisfies_barrierInterface_of_ratio {a kb : ℝ} (ha : a ≠ 0) (hr : kb / a = 1) :
    SatisfiesBarrierInterface example1Gamma (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ example1NormalMinus) (fun _ ↦ example1NormalPlus) a kb example1PM example1PP := by
  intro x hx
  have hx0 : x 0 = 1 / 2 := hx.1
  have hm : ⟪Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ) (grad2D example1PM x),
      example1NormalMinus⟫_ℝ = Real.cos (1 / 2) * Real.sin (x 1) := by
    simp [grad2D_example1PM, example1NormalMinus_def, hx0]
  have hp : ⟪Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ) (grad2D example1PP x),
      example1NormalPlus⟫_ℝ = -(Real.cos (1 / 2) * Real.sin (x 1)) := by
    simp [grad2D_example1PP, example1NormalPlus_def, hx0]
  have hkb : kb = a := by rwa [div_eq_one_iff_eq ha] at hr
  rw [hm, hp, hkb, example1PP_apply, example1PM_apply]
  refine ⟨rfl, ?_⟩
  field_simp [ha]
  ring

/-- The analytical convergence-test pressures satisfy the barrier interface transmission condition
for unit aperture `a = 1` and unit barrier permeability `kb = 1`. -/
theorem example1_satisfies_barrierInterface :
    SatisfiesBarrierInterface example1Gamma (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ example1NormalMinus) (fun _ ↦ example1NormalPlus) 1 1 example1PM example1PP :=
  example1_satisfies_barrierInterface_of_ratio one_ne_zero (div_one 1)

/-- Pointwise pressure jump `p^+(x) - p^-(x) = cos(1/2) sin(y)` across the barrier. -/
theorem example1_pressure_jump (x : Vec2) :
    example1PP x - example1PM x = Real.cos (1 / 2) * Real.sin (x 1) := by
  rw [example1PP_apply, example1PM_apply]; ring

/-- The pressure jump is strictly positive at every interior point `0 < y < 1` of the barrier. -/
theorem example1_pressure_jump_pos {x : Vec2} (hy : x 1 ∈ Set.Ioo (0 : ℝ) 1) :
    0 < example1PP x - example1PM x := by
  rw [example1_pressure_jump]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcos : 0 < Real.cos (1 / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin : 0 < Real.sin (x 1) :=
    Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2])
  exact mul_pos hcos hsin

/-- The midpoint `(1/2, 1/2)` lies on the vertical barrier interface and exhibits a strictly
nonzero pressure jump `p^+ ≠ p^-`. -/
theorem example1_pressure_jump_ne_zero :
    vec2 (1 / 2) (1 / 2) ∈ example1Gamma ∧
    example1PP (vec2 (1 / 2) (1 / 2)) ≠ example1PM (vec2 (1 / 2) (1 / 2)) := by
  refine ⟨⟨by simp, by simp; norm_num⟩, ?_⟩
  have hpos : 0 < example1PP (vec2 (1 / 2) (1 / 2)) - example1PM (vec2 (1 / 2) (1 / 2)) :=
    example1_pressure_jump_pos (by simp; norm_num)
  linarith

/-! ### 3. Analytical Non-Vacuity Witness for the High-Permeable Fracture Interface Model -/

/-- Exact bulk-and-fracture analytical solution on the vertical split domain demonstrating joint
consistency of the hybrid-dimensional matrix PDE and high-permeable fracture interface conditions
with nonzero tangential flow and nonzero normal flux jump whenever `a ≠ 0` and `kf ≠ 0`. -/
theorem fractureWitness_satisfies_model (a kf : ℝ) :
    let pf : Vec2 → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 1) ^ 2
    let pm : Vec2 → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 1) ^ 2 + (a * kf / 2) * (x 0 - 1 / 2)
    let pp : Vec2 → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 1) ^ 2 - (a * kf / 2) * (x 0 - 1 / 2)
    SatisfiesHybridMatrixPDE example1OmegaMinus example1OmegaPlus
      (fun _ ↦ 1) (fun _ ↦ 1) pm pp (fun _ ↦ -1) (fun _ ↦ -1) ∧
    SatisfiesFractureInterface example1Gamma (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ example1NormalMinus) (fun _ ↦ example1NormalPlus) (fun _ ↦ example1Tangent)
      a kf pm pp pf := by
  intro pf pm pp
  have hpx_pf : ∀ x : Vec2, partialX pf x = 0 := fun x ↦
    partialX_eq_of_hasDerivAt
      (by simpa [pf] using hasDerivAt_const (0 : ℝ) ((1 / 2 : ℝ) * x 1 ^ 2))
  have hpy_pf : ∀ x : Vec2, partialY pf x = x 1 := fun x ↦ by
    apply partialY_eq_of_hasDerivAt
    convert ((hasDerivAt_const_add_id (x 1)).pow 2).const_mul (1 / 2 : ℝ) using 1
    · funext s; simp [pf]
    · ring
  have hpx_lin : ∀ c : ℝ, ∀ x : Vec2,
      partialX (fun y : Vec2 ↦ (1 / 2 : ℝ) * y 1 ^ 2 + c * (y 0 - 1 / 2)) x = c := fun c x ↦ by
    apply partialX_eq_of_hasDerivAt
    have h1 := (((hasDerivAt_const_add_id (x 0)).sub_const (1 / 2 : ℝ)).const_mul c).const_add
      ((1 / 2 : ℝ) * x 1 ^ 2)
    convert h1 using 1
    · funext s; simp
    · ring
  have hpy_lin : ∀ c : ℝ, ∀ x : Vec2,
      partialY (fun y : Vec2 ↦ (1 / 2 : ℝ) * y 1 ^ 2 + c * (y 0 - 1 / 2)) x = x 1 := fun c x ↦ by
    apply partialY_eq_of_hasDerivAt
    have h1 := (((hasDerivAt_const_add_id (x 1)).pow 2).const_mul (1 / 2 : ℝ)).add_const
      (c * (x 0 - 1 / 2))
    convert h1 using 1
    · funext s; simp
    · ring
  have hpx_pm : ∀ x : Vec2, partialX pm x = a * kf / 2 := hpx_lin (a * kf / 2)
  have hpy_pm : ∀ x : Vec2, partialY pm x = x 1 := hpy_lin (a * kf / 2)
  have hpp_eq : pp = fun y ↦ (1 / 2 : ℝ) * y 1 ^ 2 + (-(a * kf / 2)) * (y 0 - 1 / 2) := by
    funext y; simp only [pp]; ring
  have hpx_pp : ∀ x : Vec2, partialX pp x = -(a * kf / 2) := by
    rw [hpp_eq]; exact hpx_lin (-(a * kf / 2))
  have hpy_pp : ∀ x : Vec2, partialY pp x = x 1 := by
    rw [hpp_eq]; exact hpy_lin (-(a * kf / 2))
  have hpy_y : ∀ x : Vec2, partialY (fun y : Vec2 ↦ y 1) x = 1 := fun x ↦
    partialY_eq_of_hasDerivAt (by simpa using hasDerivAt_const_add_id (x 1))
  refine ⟨⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩, fun x hx ↦ ?_⟩
  · rw [div2D_darcyFlux2DField_one, laplacianScalar2D_eq,
      show partialX pm = fun _ ↦ a * kf / 2 from funext hpx_pm,
      show partialY pm = fun y ↦ y 1 from funext hpy_pm, partialX_const, hpy_y]; ring
  · rw [div2D_darcyFlux2DField_one, laplacianScalar2D_eq,
      show partialX pp = fun _ ↦ -(a * kf / 2) from funext hpx_pp,
      show partialY pp = fun y ↦ y 1 from funext hpy_pp, partialX_const, hpy_y]; ring
  · have hx0 : x 0 = 1 / 2 := hx.1
    have huf : fractureVelocity2D (fun _ ↦ example1Tangent) kf pf = fun y ↦ -kf * y 1 := by
      funext y
      rw [fractureVelocity2D_apply, grad2D_eq_vec2, hpx_pf, hpy_pf,
        example1Tangent_def, inner_vec2]
      ring
    have hdiv : tangentialDeriv2D (fun _ ↦ example1Tangent)
        (fractureVelocity2D (fun _ ↦ example1Tangent) kf pf) x = -kf := by
      rw [huf, tangentialDeriv2D_apply, grad2D_eq_vec2, example1Tangent_def, inner_vec2,
        partialY_const_mul, hpy_y]; ring
    refine ⟨by simp [pf, pm, hx0], by simp [pf, pp, hx0], ?_⟩
    rw [hdiv]
    simp [grad2D_eq_vec2, hpx_pm, hpy_pm, hpx_pp, hpy_pp,
      example1NormalMinus_def, example1NormalPlus_def]

end Papers.arxiv_2404_18338

end
