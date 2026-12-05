module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Knobloch, Dmitri Kuzmin, Abhinav Jha,
   "Well-balanced convex limiting for finite element discretizations of steady
   convection-diffusion-reaction equations", arXiv:2401.03964 (v1),
   https://arxiv.org/abs/2401.03964. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2401_03964.WellBalancedScheme

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Section 6 Numerical Benchmark Setups and Concrete Conforming $P_1$ Mesh Witness

Formalization of the 2D steady convection-diffusion-reaction (CDR) benchmark problem setups of
Section 6 (`numres.tex`, `\label{sec:numres}`) of Knobloch, Kuzmin,
and Jha (`arXiv:2401.03964v1`), plus a concrete non-degenerate 1D two-element conforming $P_1$
Lagrange mesh witness (`unitIntervalTwoElemMesh`) on $\Omega = (0, 1)$ with $M = 1$ interior node
$x_0 = 1/2$ and $N = 3$ total nodes.

## Main declarations

* `Papers.arxiv_2401_03964.unitSquareDomain`, `Papers.arxiv_2401_03964.interiorLayersData`.
* `Papers.arxiv_2401_03964.boundaryLayerExactSol`, `Papers.arxiv_2401_03964.boundaryLayerData`,
  `Papers.arxiv_2401_03964.boundaryLayerExactSol_pde`.
* `Papers.arxiv_2401_03964.rotatingVel`, `Papers.arxiv_2401_03964.rotatingVel_div_zero`,
  `Papers.arxiv_2401_03964.circularLayersData`.
* `Papers.arxiv_2401_03964.circularConvectionExactSol`,
  `Papers.arxiv_2401_03964.circularConvectionData`,
  `Papers.arxiv_2401_03964.circularConvectionExactSol_pde`.
* `Papers.arxiv_2401_03964.unitIntervalOpen`, `Papers.arxiv_2401_03964.leftHalfSimplex`,
  `Papers.arxiv_2401_03964.rightHalfSimplex`,
  `Papers.arxiv_2401_03964.isConformingMesh_unitIntervalTwoElem`,
  `Papers.arxiv_2401_03964.unitIntervalTwoElemMesh`,
  `Papers.arxiv_2401_03964.unitIntervalTwoElemMesh_diffMat_zero_one`,
  `Papers.arxiv_2401_03964.unitIntervalTwoElemMesh_diffMat_zero_two`,
  `Papers.arxiv_2401_03964.unitIntervalTwoElemMesh_nonposOffDiagDiff`,
  `Papers.arxiv_2401_03964.unitIntervalTwoElemMesh_hasNonStagnantVelocity`.

## Source correspondence

Corresponds to `numres.tex` (`arXiv:2401.03964v1`): Section 6
(`\label{sec:numres}`), Subsections 6.1–6.4 (`\label{ex:bal_reac}`, `\label{ex:boundary_layer}`,
`\label{ex:rotating_body}`, `\label{ex:circular_convection}`), and non-vacuity witness.
-/

public section
noncomputable section
namespace Papers.arxiv_2401_03964

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Section 6 Square Domain and Benchmark Problem Setups (`\label{sec:numres}`) -/

section Benchmarks

/-- Open square domain `Ω = (0, 1)^2 ⊂ ℝ^2` used across Section 6 numerical experiments. -/
def unitSquareDomain : Set Euc[2] := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}

@[simp, grind =]
theorem mem_unitSquareDomain_iff {x : Euc[2]} :
    x ∈ unitSquareDomain ↔ x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1 := Iff.rfl

private lemma inner_vec2_basis (a b : ℝ) (w : Euc[2]) :
    inner ℝ (EuclideanSpace.single 0 a + EuclideanSpace.single 1 b) w = a * w 0 + b * w 1 := by
  simp [inner_add_left, EuclideanSpace.inner_single_left]

private lemma gradient_eq_of_hasFDerivAt {f : Euc[2] → ℝ} {x : Euc[2]} {g0 g1 : ℝ}
    (hf : HasFDerivAt f (g0 • (EuclideanSpace.proj (0 : Fin 2) : Euc[2] →L[ℝ] ℝ) +
      g1 • (EuclideanSpace.proj (1 : Fin 2) : Euc[2] →L[ℝ] ℝ)) x) :
    gradient f x = EuclideanSpace.single 0 g0 + EuclideanSpace.single 1 g1 := by
  apply ext_inner_right ℝ; intro w; rw [inner_gradient_left, hf.fderiv, inner_vec2_basis]; simp

private lemma trace_toLinearMap_eq (L : Euc[2] →L[ℝ] Euc[2]) :
    LinearMap.trace ℝ Euc[2] (L : Euc[2] →ₗ[ℝ] Euc[2]) =
      (L (EuclideanSpace.single 0 1)) 0 + (L (EuclideanSpace.single 1 1)) 1 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  simp [Matrix.trace, Fin.sum_univ_two, LinearMap.toMatrix_apply,
    EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]

private lemma trace_fderiv_vec2_eq {g0 g1 : Euc[2] → ℝ} {x : Euc[2]} {a0 b0 a1 b1 : ℝ}
    (hg0 : HasFDerivAt g0 (a0 • (EuclideanSpace.proj (0 : Fin 2) : Euc[2] →L[ℝ] ℝ) +
      b0 • (EuclideanSpace.proj (1 : Fin 2) : Euc[2] →L[ℝ] ℝ)) x)
    (hg1 : HasFDerivAt g1 (a1 • (EuclideanSpace.proj (0 : Fin 2) : Euc[2] →L[ℝ] ℝ) +
      b1 • (EuclideanSpace.proj (1 : Fin 2) : Euc[2] →L[ℝ] ℝ)) x) :
    LinearMap.trace ℝ Euc[2] (fderiv ℝ (fun y : Euc[2] ↦
      (EuclideanSpace.single (0 : Fin 2) (g0 y) : Euc[2]) +
        EuclideanSpace.single (1 : Fin 2) (g1 y)) x : Euc[2] →ₗ[ℝ] Euc[2]) = a0 + b1 := by
  have heq : (fun y : Euc[2] ↦ (EuclideanSpace.single (0 : Fin 2) (g0 y) : Euc[2]) +
      EuclideanSpace.single (1 : Fin 2) (g1 y)) =
      (fun y ↦ g0 y • (EuclideanSpace.single (0 : Fin 2) 1 : Euc[2])) +
        (fun y ↦ g1 y • (EuclideanSpace.single (1 : Fin 2) 1 : Euc[2])) := by
    ext y i; fin_cases i <;> simp
  have hf := (hg0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Euc[2])).add
    (hg1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : Euc[2]))
  rw [heq, trace_toLinearMap_eq, hf.fderiv]; simp [ContinuousLinearMap.smulRight_apply]

private lemma hasFDerivAt_coord (i : Fin 2) (x : Euc[2]) :
    HasFDerivAt (fun y : Euc[2] ↦ y i) (EuclideanSpace.proj i : Euc[2] →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj i : Euc[2] →L[ℝ] ℝ).hasFDerivAt

private lemma hasFDerivAt_exp_coord (i : Fin 2) (c d eps : ℝ) (x : Euc[2]) :
    HasFDerivAt (fun y : Euc[2] ↦ Real.exp (c * (y i - d) / eps))
      ((c / eps * Real.exp (c * (x i - d) / eps)) •
        (EuclideanSpace.proj i : Euc[2] →L[ℝ] ℝ)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * (t - d) / eps) (c / eps) (x i) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using
      (((hasDerivAt_id (x i)).sub_const d).const_mul c).div_const eps
  have hcomp := ((Real.hasDerivAt_exp _).comp (x i) hlin).comp_hasFDerivAt x
    (EuclideanSpace.proj i : Euc[2] →L[ℝ] ℝ).hasFDerivAt
  convert hcomp using 1; · rfl
  · rw [mul_comm]

/-! #### Subsection 6.1: Interior Layers (`\label{ex:bal_reac}`) -/

/-- Subsection 6.1 (`\label{ex:bal_reac}`) benchmark CDR data on `(0, 1)^2`:
`ε = 10^{-8}`, `v = (1, 0)ᵀ`, `f = 10` on `[0.1, 0.6] × [0.25, 0.75]` (`0` elsewhere),
`c = 25` for `x > 0.75` (`0` elsewhere), and `u_D = 0`. -/
def interiorLayersData : CDRData 2 where
  eps := (10 : ℝ) ^ (-8 : ℤ)
  vel := fun _ ↦ EuclideanSpace.single 0 1
  reac := fun x ↦ if (0.75 : ℝ) < x 0 then 25 else 0
  src := fun x ↦
    if x 0 ∈ Set.Icc (0.1 : ℝ) 0.6 ∧ x 1 ∈ Set.Icc (0.25 : ℝ) 0.75 then 10 else 0
  bc := fun _ ↦ 0

/-! #### Subsection 6.2: Boundary Layers (`\label{ex:boundary_layer}`, John et al. 1996, Ex. 3) -/

/-- Manufactured exact solution of John et al. (1996, Example 3) in Subsection 6.2
(`\label{ex:boundary_layer}`):
`u(x, y) = x y^2 - y^2 exp(2(x - 1)/ε) - x exp(3(y - 1)/ε) + exp((2(x - 1) + 3(y - 1))/ε)`. -/
def boundaryLayerExactSol (eps : ℝ) (x : Euc[2]) : ℝ :=
  x 0 * (x 1) ^ 2 - (x 1) ^ 2 * Real.exp (2 * (x 0 - 1) / eps) -
    x 0 * Real.exp (3 * (x 1 - 1) / eps) +
    Real.exp ((2 * (x 0 - 1) + 3 * (x 1 - 1)) / eps)

/-- Subsection 6.2 (`\label{ex:boundary_layer}`) benchmark CDR data with `v = (2, 3)ᵀ`, `c = 0`,
`u_D = boundaryLayerExactSol eps`, and `f = -ε Δu + v ⋅ ∇u`. -/
def boundaryLayerData (eps : ℝ) : CDRData 2 where
  eps := eps
  vel := fun _ ↦ EuclideanSpace.single 0 2 + EuclideanSpace.single 1 3
  reac := fun _ ↦ 0
  src := fun x ↦
    2 * ((x 1) ^ 2 - Real.exp (3 * (x 1 - 1) / eps)) +
      (6 * x 1 - 2 * eps) * (x 0 - Real.exp (2 * (x 0 - 1) / eps))
  bc := boundaryLayerExactSol eps

private lemma boundaryLayerExactSol_eq_mul (eps : ℝ) (x : Euc[2]) :
    boundaryLayerExactSol eps x =
      (x 0 - Real.exp (2 * (x 0 - 1) / eps)) * ((x 1) ^ 2 - Real.exp (3 * (x 1 - 1) / eps)) := by
  simp only [boundaryLayerExactSol]; rw [add_div, Real.exp_add]; ring

private lemma hasFDerivAt_layerA (eps : ℝ) (x : Euc[2]) :
    HasFDerivAt (fun y : Euc[2] ↦ y 0 - Real.exp (2 * (y 0 - 1) / eps))
      ((1 - 2 / eps * Real.exp (2 * (x 0 - 1) / eps)) •
          (EuclideanSpace.proj (0 : Fin 2) : Euc[2] →L[ℝ] ℝ) +
        (0 : ℝ) • (EuclideanSpace.proj (1 : Fin 2) : Euc[2] →L[ℝ] ℝ)) x := by
  convert (hasFDerivAt_coord 0 x).sub (hasFDerivAt_exp_coord 0 2 1 eps x) using 1
  ext w; simp [sub_smul]

private lemma hasFDerivAt_layerB (eps : ℝ) (x : Euc[2]) :
    HasFDerivAt (fun y : Euc[2] ↦ (y 1) ^ 2 - Real.exp (3 * (y 1 - 1) / eps))
      ((0 : ℝ) • (EuclideanSpace.proj (0 : Fin 2) : Euc[2] →L[ℝ] ℝ) +
        (2 * x 1 - 3 / eps * Real.exp (3 * (x 1 - 1) / eps)) •
          (EuclideanSpace.proj (1 : Fin 2) : Euc[2] →L[ℝ] ℝ)) x := by
  have hy1sq : HasFDerivAt (fun y : Euc[2] ↦ (y 1) ^ 2)
      ((2 * x 1) • (EuclideanSpace.proj (1 : Fin 2) : Euc[2] →L[ℝ] ℝ)) x := by
    rw [show (fun y : Euc[2] ↦ (y 1) ^ 2) = fun y ↦ y 1 * y 1 by ext y; ring]
    convert (hasFDerivAt_coord 1 x).mul (hasFDerivAt_coord 1 x) using 1; ext w; simp; ring
  convert hy1sq.sub (hasFDerivAt_exp_coord 1 3 1 eps x) using 1; ext w; simp [sub_smul]

private lemma gradient_boundaryLayerExactSol (eps : ℝ) (x : Euc[2]) :
    gradient (boundaryLayerExactSol eps) x =
      EuclideanSpace.single 0
          ((1 - 2 / eps * Real.exp (2 * (x 0 - 1) / eps)) *
            ((x 1) ^ 2 - Real.exp (3 * (x 1 - 1) / eps))) +
        EuclideanSpace.single 1
          ((x 0 - Real.exp (2 * (x 0 - 1) / eps)) *
            (2 * x 1 - 3 / eps * Real.exp (3 * (x 1 - 1) / eps))) := by
  rw [funext (boundaryLayerExactSol_eq_mul eps)]
  refine gradient_eq_of_hasFDerivAt ?_
  convert (hasFDerivAt_layerA eps x).mul (hasFDerivAt_layerB eps x) using 1; ext w; simp; ring

/-- Exact PDE verification for Subsection 6.2 (`\label{ex:boundary_layer}`): for `eps ≠ 0`,
`u = boundaryLayerExactSol eps` satisfies `-eps * Δu + v ⋅ ∇u = (boundaryLayerData eps).src`
everywhere on `ℝ²`. -/
theorem boundaryLayerExactSol_pde {eps : ℝ} (heps : eps ≠ 0) (x : Euc[2]) :
    -eps * LinearMap.trace ℝ Euc[2]
        (fderiv ℝ (gradient (boundaryLayerExactSol eps)) x : Euc[2] →ₗ[ℝ] Euc[2]) +
      inner ℝ ((boundaryLayerData eps).vel x) (gradient (boundaryLayerExactSol eps) x) =
      (boundaryLayerData eps).src x := by
  let p0 : Euc[2] →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : Euc[2] →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hA' : HasFDerivAt (fun y : Euc[2] ↦ 1 - 2 / eps * Real.exp (2 * (y 0 - 1) / eps))
      ((-(2 / eps * (2 / eps * Real.exp (2 * (x 0 - 1) / eps)))) • p0 + (0 : ℝ) • p1) x := by
    convert (hasFDerivAt_const (1 : ℝ) x).sub
      ((hasFDerivAt_exp_coord 0 2 1 eps x).const_mul (2 / eps)) using 1; ext w; simp [p0, p1]; ring
  have hB' : HasFDerivAt
      (fun y : Euc[2] ↦ 2 * y 1 - 3 / eps * Real.exp (3 * (y 1 - 1) / eps))
      ((0 : ℝ) • p0 + (2 - 3 / eps * (3 / eps * Real.exp (3 * (x 1 - 1) / eps))) • p1) x := by
    convert ((hasFDerivAt_coord 1 x).const_mul (2 : ℝ)).sub
      ((hasFDerivAt_exp_coord 1 3 1 eps x).const_mul (3 / eps)) using 1; ext w; simp [p0, p1]; ring
  have hg0 : HasFDerivAt
      (fun y : Euc[2] ↦ (1 - 2 / eps * Real.exp (2 * (y 0 - 1) / eps)) *
        ((y 1) ^ 2 - Real.exp (3 * (y 1 - 1) / eps)))
      (((-(2 / eps * (2 / eps * Real.exp (2 * (x 0 - 1) / eps)))) *
          ((x 1) ^ 2 - Real.exp (3 * (x 1 - 1) / eps))) • p0 +
        ((1 - 2 / eps * Real.exp (2 * (x 0 - 1) / eps)) *
          (2 * x 1 - 3 / eps * Real.exp (3 * (x 1 - 1) / eps))) • p1) x := by
    convert hA'.mul (hasFDerivAt_layerB eps x) using 1; ext w; simp [p0, p1]; ring
  have hg1 : HasFDerivAt
      (fun y : Euc[2] ↦ (y 0 - Real.exp (2 * (y 0 - 1) / eps)) *
        (2 * y 1 - 3 / eps * Real.exp (3 * (y 1 - 1) / eps)))
      (((1 - 2 / eps * Real.exp (2 * (x 0 - 1) / eps)) *
          (2 * x 1 - 3 / eps * Real.exp (3 * (x 1 - 1) / eps))) • p0 +
        ((x 0 - Real.exp (2 * (x 0 - 1) / eps)) *
          (2 - 3 / eps * (3 / eps * Real.exp (3 * (x 1 - 1) / eps)))) • p1) x := by
    convert (hasFDerivAt_layerA eps x).mul hB' using 1; ext w; simp [p0, p1]; ring
  rw [funext (gradient_boundaryLayerExactSol eps), trace_fderiv_vec2_eq hg0 hg1]
  simp only [boundaryLayerData, inner_vec2_basis, PiLp.add_apply, PiLp.single_apply,
    ↓reduceIte, one_ne_zero, zero_ne_one]
  field_simp [heps]; ring

/-! #### Subsection 6.3: Circular Layers (`\label{ex:rotating_body}`) -/

/-- Counterclockwise rotational velocity field `v(x, y) = (y, -x)ᵀ` from Subsections 6.3–6.4. -/
def rotatingVel (x : Euc[2]) : Euc[2] :=
  EuclideanSpace.single 0 (x 1) + EuclideanSpace.single 1 (-x 0)
@[simp, grind =]
theorem rotatingVel_zero (x : Euc[2]) : (rotatingVel x) 0 = x 1 := by simp [rotatingVel]
@[simp, grind =]
theorem rotatingVel_one (x : Euc[2]) : (rotatingVel x) 1 = -x 0 := by simp [rotatingVel]

/-- Exact divergence-free property `∇ ⋅ v = 0` everywhere on `ℝ²` for `rotatingVel`. -/
theorem rotatingVel_div_zero (x : Euc[2]) :
    LinearMap.trace ℝ Euc[2] (fderiv ℝ rotatingVel x : Euc[2] →ₗ[ℝ] Euc[2]) = 0 := by
  have hg0 : HasFDerivAt (fun y : Euc[2] ↦ y 1)
      ((0 : ℝ) • (EuclideanSpace.proj (0 : Fin 2) : Euc[2] →L[ℝ] ℝ) +
        (1 : ℝ) • (EuclideanSpace.proj (1 : Fin 2) : Euc[2] →L[ℝ] ℝ)) x := by
    simpa using hasFDerivAt_coord 1 x
  have hg1 : HasFDerivAt (fun y : Euc[2] ↦ -y 0)
      ((-1 : ℝ) • (EuclideanSpace.proj (0 : Fin 2) : Euc[2] →L[ℝ] ℝ) +
        (0 : ℝ) • (EuclideanSpace.proj (1 : Fin 2) : Euc[2] →L[ℝ] ℝ)) x := by
    convert (hasFDerivAt_coord 0 x).neg using 1; ext w; simp
  rw [show rotatingVel = fun y : Euc[2] ↦ (EuclideanSpace.single (0 : Fin 2) (y 1) : Euc[2]) +
      EuclideanSpace.single (1 : Fin 2) (-y 0) from rfl,
    trace_fderiv_vec2_eq hg0 hg1, zero_add]

/-- Subsection 6.3 (`\label{ex:rotating_body}`) benchmark CDR data with `v = rotatingVel`,
`f = 1` on `0.25 ≤ ‖x‖ ≤ 0.75` (`0` elsewhere), `c = 1 - f`, and Dirichlet datum `u_D = 0` on
`Γ_D = Γ \ Γ_N`. Note: Subsection 6.3 additionally imposes a homogeneous Neumann boundary condition
on the outflow segment `Γ_N = {(x, 0) : 0 < x < 1}`, whereas `CDRData` models the purely Dirichlet
boundary-value interface (`\label{bvp}`). -/
def circularLayersData (eps : ℝ) : CDRData 2 where
  eps := eps
  vel := rotatingVel
  reac := fun x ↦ 1 - if (0.25 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 0.75 then 1 else 0
  src := fun x ↦ if (0.25 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 0.75 then 1 else 0
  bc := fun _ ↦ 0

/-! #### Subsection 6.4: Circular Convection (`\label{ex:circular_convection}`, Lohmann 2019) -/

/-- Exact smooth solution `u(x) = exp(-100 (‖x‖ - 0.7)^2)` of Lohmann (2019, Eq. 3.24) in
Subsection 6.4 (`\label{ex:circular_convection}`). -/
def circularConvectionExactSol (x : Euc[2]) : ℝ := Real.exp (-100 * (‖x‖ - 0.7) ^ 2)

/-- Subsection 6.4 (`\label{ex:circular_convection}`) pure convection-reaction benchmark data
with `ε = 0`, `v = rotatingVel`, `c = 1`, `f = u`, and `u_D = u`. -/
def circularConvectionData : CDRData 2 where
  eps := 0
  vel := rotatingVel
  reac := fun _ ↦ 1
  src := circularConvectionExactSol
  bc := circularConvectionExactSol

/-- Exact steady pure-convection-reaction PDE verification `v ⋅ ∇u + c u = f` everywhere on `ℝ²`
for Subsection 6.4 (`\label{ex:circular_convection}`). -/
theorem circularConvectionExactSol_pde (x : Euc[2]) :
    inner ℝ (circularConvectionData.vel x) (gradient circularConvectionExactSol x) +
      circularConvectionData.reac x * circularConvectionExactSol x =
      circularConvectionData.src x := by
  dsimp only [circularConvectionData]; rw [one_mul]
  suffices hconv : inner ℝ (rotatingVel x) (gradient circularConvectionExactSol x) = 0 by
    rw [hconv, zero_add]
  by_cases hx : x = 0
  · subst hx
    have hv0 : rotatingVel (0 : Euc[2]) = 0 := by ext i; fin_cases i <;> simp
    rw [hv0, inner_zero_left]
  · have hnsq_ne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    have hnsq_fn : (fun y : Euc[2] ↦ ‖y‖ ^ 2) = fun y ↦ y 0 * y 0 + y 1 * y 1 := by
      ext y; rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [sq]
    have hnsq : HasFDerivAt (fun y : Euc[2] ↦ ‖y‖ ^ 2)
        ((2 * x 0) • (EuclideanSpace.proj (0 : Fin 2) : Euc[2] →L[ℝ] ℝ) +
          (2 * x 1) • (EuclideanSpace.proj (1 : Fin 2) : Euc[2] →L[ℝ] ℝ)) x := by
      rw [hnsq_fn]
      convert ((hasFDerivAt_coord 0 x).mul (hasFDerivAt_coord 0 x)).add
        ((hasFDerivAt_coord 1 x).mul (hasFDerivAt_coord 1 x)) using 1; ext w; simp; ring
    have hnorm : HasFDerivAt (fun y : Euc[2] ↦ ‖y‖)
        ((1 / (2 * Real.sqrt (‖x‖ ^ 2))) •
          ((2 * x 0) • (EuclideanSpace.proj (0 : Fin 2) : Euc[2] →L[ℝ] ℝ) +
            (2 * x 1) • (EuclideanSpace.proj (1 : Fin 2) : Euc[2] →L[ℝ] ℝ))) x := by
      rw [show (fun y : Euc[2] ↦ ‖y‖) = fun y ↦ Real.sqrt (‖y‖ ^ 2) from
        funext fun y ↦ (Real.sqrt_sq (norm_nonneg y)).symm]
      exact (Real.hasDerivAt_sqrt hnsq_ne).comp_hasFDerivAt x hnsq
    have hphi : HasDerivAt (fun r : ℝ ↦ Real.exp (-100 * (r - 0.7) ^ 2))
        (Real.exp (-100 * (‖x‖ - 0.7) ^ 2) * (-100 * (2 * (‖x‖ - 0.7)))) ‖x‖ := by
      have hsub : HasDerivAt (fun r : ℝ ↦ r - 0.7) 1 ‖x‖ := (hasDerivAt_id ‖x‖).sub_const (0.7 : ℝ)
      have hsq : HasDerivAt (fun r : ℝ ↦ (r - 0.7) ^ 2) (2 * (‖x‖ - 0.7)) ‖x‖ := by
        rw [show (fun r : ℝ ↦ (r - 0.7) ^ 2) = fun r ↦ (r - 0.7) * (r - 0.7) by ext r; ring]
        convert hsub.mul hsub using 1; ring
      exact (Real.hasDerivAt_exp _).comp ‖x‖ (hsq.const_mul (-100))
    have hcomp := hphi.comp_hasFDerivAt x hnorm
    rw [show circularConvectionExactSol =
        (fun r : ℝ ↦ Real.exp (-100 * (r - 0.7) ^ 2)) ∘ (fun y : Euc[2] ↦ ‖y‖) from rfl,
      real_inner_comm, inner_gradient_left, hcomp.fderiv]
    simp [rotatingVel]; ring

end Benchmarks

/-! ### 2. Concrete Non-Degenerate 1D Two-Element Conforming $P_1$ Mesh Witness -/

section ConcreteMeshWitness

/-- Open unit interval domain `Ω = (0, 1) ⊂ ℝ^1`. -/
def unitIntervalOpen : Set Euc[1] := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1}
@[simp, grind =] theorem mem_unitIntervalOpen_iff {x : Euc[1]} :
    x ∈ unitIntervalOpen ↔ x 0 ∈ Set.Ioo (0 : ℝ) 1 := Iff.rfl

private def euc1 (t : ℝ) : Euc[1] := EuclideanSpace.single 0 t
@[simp] private lemma euc1_zero (t : ℝ) : (euc1 t) 0 = t := by simp [euc1]
private lemma euc1_coord_eq (x : Euc[1]) : euc1 (x 0) = x := by ext i; fin_cases i; simp [euc1]
private lemma euc1_add (a b : ℝ) : euc1 (a + b) = euc1 a + euc1 b := by
  ext i; fin_cases i; simp [euc1]
private lemma euc1_sub (a b : ℝ) : euc1 (a - b) = euc1 a - euc1 b := by
  ext i; fin_cases i; simp [euc1]
private lemma euc1_smul (r t : ℝ) : r • euc1 t = euc1 (r * t) := by ext i; fin_cases i; simp [euc1]
private lemma norm_euc1_sub (a b : ℝ) : ‖euc1 a - euc1 b‖ = |a - b| := by
  rw [← euc1_sub]; simp [euc1]

private def mkSimplex1D (a b : ℝ) (hab : a < b) : MeshSimplex[1] where
  points := ![euc1 a, euc1 b]
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ ![euc1 a, euc1 b] 0,
      ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 2))]
    refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_; fin_cases j
    have h0 := congrArg (fun v : Euc[1] ↦ v 0) hg
    simp [finSuccAboveEquiv_apply, euc1] at h0; exact h0.resolve_right (sub_ne_zero.mpr hab.ne')

/-- Left half-interval `1`-simplex `K_1 = [0, 1/2]` in `ℝ^1`. -/
def leftHalfSimplex : MeshSimplex[1] := mkSimplex1D 0 (1 / 2) (by norm_num)

/-- Right half-interval `1`-simplex `K_2 = [1/2, 1]` in `ℝ^1`. -/
def rightHalfSimplex : MeshSimplex[1] := mkSimplex1D (1 / 2) 1 (by norm_num)

private lemma leftHalfSimplex_ne_rightHalfSimplex : leftHalfSimplex ≠ rightHalfSimplex := by
  intro h; have h0 := congrArg (fun T : MeshSimplex[1] ↦ (T.points 0) 0) h
  norm_num [leftHalfSimplex, rightHalfSimplex, mkSimplex1D] at h0

private lemma closedInterior_mkSimplex1D {a b : ℝ} (hab : a < b) :
    (mkSimplex1D a b hab).closedInterior = {x : Euc[1] | x 0 ∈ Set.Icc a b} := by
  classical
  rw [← (mkSimplex1D a b hab).convexHull_eq_closedInterior]
  have hrange : Set.range (mkSimplex1D a b hab).points = {euc1 a, euc1 b} := by
    ext x; simp [mkSimplex1D]; tauto
  rw [hrange, convexHull_pair, segment_eq_image]
  ext x; simp only [Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euc1_zero]
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hxa, hxb⟩; have hba : 0 < b - a := sub_pos.mpr hab
    refine ⟨(x 0 - a) / (b - a),
      ⟨div_nonneg (sub_nonneg.mpr hxa) hba.le, (div_le_one hba).mpr (by linarith)⟩, ?_⟩
    rw [euc1_smul, euc1_smul, ← euc1_add, ← euc1_coord_eq x]
    congr 1; simp only [euc1_zero]; field_simp [hba.ne']; ring

private lemma interior_closedInterior_mkSimplex1D {a b : ℝ} (hab : a < b) :
    interior (mkSimplex1D a b hab).closedInterior = {x : Euc[1] | x 0 ∈ Set.Ioo a b} := by
  rw [closedInterior_mkSimplex1D hab]
  refine Subset.antisymm (fun x hx ↦ ?_) (interior_maximal (fun _ hx ↦ Ioo_subset_Icc_self hx)
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (0 : Fin 1))))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hp := interior_subset (hball (by
    simp [Metric.mem_ball, euc1, abs_of_pos (show 0 < r from hr)]; linarith :
    x + euc1 (r / 2) ∈ Metric.ball x r))
  have hm := interior_subset (hball (by
    simp [Metric.mem_ball, euc1, abs_of_pos (show 0 < r from hr)]; linarith :
    x - euc1 (r / 2) ∈ Metric.ball x r))
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.sub_apply, euc1_zero] at hp hm
  exact ⟨by linarith, by linarith⟩

private lemma closedInterior_left :
    leftHalfSimplex.closedInterior = {x : Euc[1] | x 0 ∈ Set.Icc (0 : ℝ) (1 / 2)} :=
  closedInterior_mkSimplex1D (by norm_num)
private lemma closedInterior_right :
    rightHalfSimplex.closedInterior = {x : Euc[1] | x 0 ∈ Set.Icc (1 / 2 : ℝ) 1} :=
  closedInterior_mkSimplex1D (by norm_num)
private lemma interior_left :
    interior leftHalfSimplex.closedInterior = {x : Euc[1] | x 0 ∈ Set.Ioo (0 : ℝ) (1 / 2)} :=
  interior_closedInterior_mkSimplex1D (by norm_num)
private lemma interior_right :
    interior rightHalfSimplex.closedInterior = {x : Euc[1] | x 0 ∈ Set.Ioo (1 / 2 : ℝ) 1} :=
  interior_closedInterior_mkSimplex1D (by norm_num)
private lemma closure_unitIntervalOpen :
    closure unitIntervalOpen = {x : Euc[1] | x 0 ∈ Set.Icc (0 : ℝ) 1} := by
  have heq : unitIntervalOpen = interior (mkSimplex1D 0 1 (by norm_num)).closedInterior := by
    rw [interior_closedInterior_mkSimplex1D (by norm_num)]; rfl
  rw [heq, FiniteElement.closure_interior_closedInterior, closedInterior_mkSimplex1D (by norm_num)]
private lemma frontier_unitIntervalOpen : frontier unitIntervalOpen = {euc1 0, euc1 1} := by
  rw [frontier, closure_unitIntervalOpen,
    show unitIntervalOpen = (fun f : Euc[1] ↦ f 0) ⁻¹' Set.Ioo (0 : ℝ) 1 from rfl,
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (0 : Fin 1))).interior_eq]
  ext x; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_preimage, Set.mem_Ioo,
    not_and_or, not_lt, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  rintro ⟨⟨h0, h1⟩, hle | hge⟩
  · left; rw [← euc1_coord_eq x]; congr 1; linarith
  · right; rw [← euc1_coord_eq x]; congr 1; linarith
private lemma diam_closedInterior_mkSimplex1D {a b : ℝ} (hab : a < b) :
    Metric.diam (mkSimplex1D a b hab).closedInterior = b - a := by
  rw [closedInterior_mkSimplex1D hab]
  refine le_antisymm
    (Metric.diam_le_of_forall_dist_le (sub_nonneg.mpr hab.le) fun x hx y hy ↦ ?_) ?_
  · rw [dist_eq_norm, ← euc1_coord_eq x, ← euc1_coord_eq y, norm_euc1_sub, abs_le]
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  · have hdist : dist (euc1 a) (euc1 b) = b - a := by
      rw [dist_eq_norm, norm_euc1_sub, abs_sub_comm, abs_of_pos (sub_pos.mpr hab)]
    rw [← hdist]; exact Metric.dist_le_diam_of_mem
      (closedInterior_mkSimplex1D hab ▸ FiniteElement.isBounded_closedInterior _)
      ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩
private lemma isShapeRegularSimplex_mkSimplex1D {a b : ℝ} (hab : a < b) :
    FiniteElement.IsShapeRegularSimplex (mkSimplex1D a b hab) 2 := by
  rw [FiniteElement.isShapeRegularSimplex_iff, diam_closedInterior_mkSimplex1D hab]
  have hball : Metric.closedBall (euc1 ((a + b) / 2)) ((b - a) / 2) ⊆
      (mkSimplex1D a b hab).closedInterior := by
    rw [closedInterior_mkSimplex1D hab]; intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm, ← euc1_coord_eq x, norm_euc1_sub, abs_le] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  linarith [FiniteElement.le_simplexInradius_of_closedBall_subset (mkSimplex1D a b hab) hball]
private lemma barycentricCoord_mkSimplex1D_zero {a b : ℝ} (hab : a < b) (x : Euc[1]) :
    FiniteElement.barycentricCoord (mkSimplex1D a b hab) 0 x = (b - x 0) / (b - a) := by
  let T := mkSimplex1D a b hab; have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  let t : ℝ := (x 0 - a) / (b - a)
  have hw : ∑ j : Fin 2, (![1 - t, t] j) = 1 := by simp [Fin.sum_univ_two]
  have hx : Finset.univ.affineCombination ℝ T.points ![1 - t, t] = x := by
    rw [Finset.affineCombination_eq_linear_combination Finset.univ T.points ![1 - t, t] hw,
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, T, mkSimplex1D, euc1_smul]
    rw [← euc1_add, ← euc1_coord_eq x]; congr 1; dsimp only [t]; field_simp [hba]; ring
  conv_lhs =>
    rw [← hx, Finset.map_affineCombination Finset.univ T.points ![1 - t, t] hw
        (FiniteElement.barycentricCoord T 0),
      Finset.affineCombination_eq_linear_combination Finset.univ _ ![1 - t, t] hw,
      Fin.sum_univ_two]
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    FiniteElement.barycentricCoord_apply_vertex, ↓reduceIte, zero_ne_one, smul_eq_mul]
  dsimp only [t]; field_simp [hba]; ring
private lemma barycentricCoord_mkSimplex1D_one {a b : ℝ} (hab : a < b) (x : Euc[1]) :
    FiniteElement.barycentricCoord (mkSimplex1D a b hab) 1 x = (x 0 - a) / (b - a) := by
  have hsum := FiniteElement.sum_barycentricCoord (mkSimplex1D a b hab) x
  rw [Fin.sum_univ_two, barycentricCoord_mkSimplex1D_zero hab] at hsum
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'; field_simp [hba] at hsum ⊢; linarith
private lemma simplexFace_mkSimplex1D_zero {a b : ℝ} (hab : a < b) :
    FiniteElement.simplexFace (mkSimplex1D a b hab) 0 = {euc1 b} := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  ext x; simp only [FiniteElement.mem_simplexFace_iff, closedInterior_mkSimplex1D hab,
    barycentricCoord_mkSimplex1D_zero hab, div_eq_zero_iff, hba, or_false, sub_eq_zero,
    Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hxb⟩ ↦ by rw [← euc1_coord_eq x, hxb], fun h ↦ by subst h; simp [hab.le]⟩
private lemma simplexFace_mkSimplex1D_one {a b : ℝ} (hab : a < b) :
    FiniteElement.simplexFace (mkSimplex1D a b hab) 1 = {euc1 a} := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  ext x; simp only [FiniteElement.mem_simplexFace_iff, closedInterior_mkSimplex1D hab,
    barycentricCoord_mkSimplex1D_one hab, div_eq_zero_iff, hba, or_false, sub_eq_zero,
    Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hxa⟩ ↦ by rw [← euc1_coord_eq x, hxa], fun h ↦ by subst h; simp [hab.le]⟩

private def twoElemMesh : Finset MeshSimplex[1] :=
  Finset.cons leftHalfSimplex {rightHalfSimplex} (by simp [leftHalfSimplex_ne_rightHalfSimplex])

private lemma twoElemMesh_eq :
    twoElemMesh =
      @insert _ _ (@Finset.instInsert _ (Classical.decEq _)) leftHalfSimplex
        {rightHalfSimplex} := by
  classical simp [twoElemMesh, Finset.cons_eq_insert]
private lemma mem_twoElemMesh_iff (T : MeshSimplex[1]) :
    T ∈ twoElemMesh ↔ T = leftHalfSimplex ∨ T = rightHalfSimplex := by
  simp [twoElemMesh]

private lemma isConformingMesh_twoElemMesh :
    FiniteElement.IsConformingMesh unitIntervalOpen twoElemMesh 2 1 where
  isOpen := isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (0 : Fin 1))
  nonempty := ⟨leftHalfSimplex, by simp [twoElemMesh]⟩
  one_le_Q := le_rfl
  iUnion_closedInterior := by
    rw [closure_unitIntervalOpen]; ext x
    simp only [mem_twoElemMesh_iff, iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left,
      Set.mem_union, closedInterior_left, closedInterior_right, Set.mem_ofPred_eq, Set.mem_Icc]
    refine ⟨?_, fun ⟨h0, h1⟩ ↦ ?_⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> exact ⟨by linarith, by linarith⟩
    · rcases le_total (x 0) (1 / 2 : ℝ) with hle | hge
      · exact Or.inl ⟨h0, hle⟩
      · exact Or.inr ⟨hge, h1⟩
  interior_subset := @fun T hT x hx ↦ by
    rcases (mem_twoElemMesh_iff T).mp hT with rfl | rfl
    · rw [interior_left] at hx; exact ⟨hx.1, by linarith [hx.2]⟩
    · rw [interior_right] at hx; exact ⟨by linarith [hx.1], hx.2⟩
  interior_closure := by
    rw [closure_unitIntervalOpen, ← closedInterior_mkSimplex1D (by norm_num),
      interior_closedInterior_mkSimplex1D (by norm_num)]; rfl
  disjoint_interior := @fun T₁ h₁ T₂ h₂ hne ↦ by
    rw [Set.disjoint_left]; rw [mem_twoElemMesh_iff] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact (hne rfl).elim
    · intro x hx₁ hx₂; rw [interior_left] at hx₁; rw [interior_right] at hx₂
      linarith [hx₁.2, hx₂.1]
    · intro x hx₁ hx₂; rw [interior_right] at hx₁; rw [interior_left] at hx₂
      linarith [hx₁.1, hx₂.2]
    · exact (hne rfl).elim
  isShapeRegularSimplex := @fun T hT ↦ by
    rcases (mem_twoElemMesh_iff T).mp hT with rfl | rfl <;>
      exact isShapeRegularSimplex_mkSimplex1D (by norm_num)
  simplexMeshDiam_le_mul_diam := @fun T hT ↦ by
    classical
    rw [one_mul, FiniteElement.simplexMeshDiam_le_iff ⟨leftHalfSimplex, by simp [twoElemMesh]⟩]
    intro S hS; rw [mem_twoElemMesh_iff] at hT hS
    have hdL : Metric.diam leftHalfSimplex.closedInterior = 1 / 2 := by
      dsimp only [leftHalfSimplex]; rw [diam_closedInterior_mkSimplex1D (by norm_num)]; norm_num
    have hdR : Metric.diam rightHalfSimplex.closedInterior = 1 / 2 := by
      dsimp only [rightHalfSimplex]; rw [diam_closedInterior_mkSimplex1D (by norm_num)]; norm_num
    rcases hT with rfl | rfl <;> rcases hS with rfl | rfl <;> simp [hdL, hdR]
  frontier_eq := by
    rw [frontier_unitIntervalOpen]; ext x
    simp only [Set.mem_iUnion, mem_twoElemMesh_iff, exists_prop]
    have hfL0 : FiniteElement.simplexFace leftHalfSimplex 0 = {euc1 (1 / 2)} :=
      simplexFace_mkSimplex1D_zero (by norm_num)
    have hfL1 : FiniteElement.simplexFace leftHalfSimplex 1 = {euc1 0} :=
      simplexFace_mkSimplex1D_one (by norm_num)
    have hfR0 : FiniteElement.simplexFace rightHalfSimplex 0 = {euc1 1} :=
      simplexFace_mkSimplex1D_zero (by norm_num)
    have hfR1 : FiniteElement.simplexFace rightHalfSimplex 1 = {euc1 (1 / 2)} :=
      simplexFace_mkSimplex1D_one (by norm_num)
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl)
      · exact ⟨leftHalfSimplex, Or.inl rfl, 1,
          fun y hy ↦ by rw [hfL1, Set.mem_singleton_iff] at hy; subst hy; exact Set.mem_insert _ _,
          by rw [hfL1]; rfl⟩
      · exact ⟨rightHalfSimplex, Or.inr rfl, 0, fun y hy ↦ by
          rw [hfR0, Set.mem_singleton_iff] at hy; subst hy; exact Set.mem_insert_of_mem _ rfl,
          by rw [hfR0]; rfl⟩
    · rintro ⟨T, rfl | rfl, i, hsub, hx⟩ <;> fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one] at hsub hx
      · rw [hfL0, Set.mem_singleton_iff] at hx; subst hx
        rcases hsub (by rw [hfL0]; rfl) with h0 | h1 <;>
          [have := congrArg (fun v : Euc[1] ↦ v 0) h0;
           have := congrArg (fun v : Euc[1] ↦ v 0) h1] <;> norm_num at this
      · rw [hfL1, Set.mem_singleton_iff] at hx; subst hx; exact Set.mem_insert _ _
      · rw [hfR0, Set.mem_singleton_iff] at hx; subst hx; exact Set.mem_insert_of_mem _ rfl
      · rw [hfR1, Set.mem_singleton_iff] at hx; subst hx
        rcases hsub (by rw [hfR1]; rfl) with h0 | h1 <;>
          [have := congrArg (fun v : Euc[1] ↦ v 0) h0;
           have := congrArg (fun v : Euc[1] ↦ v 0) h1] <;> norm_num at this
  facet_dichotomy := @fun T hT i ↦ by
    rw [frontier_unitIntervalOpen]; rw [mem_twoElemMesh_iff] at hT
    have hf_eq : FiniteElement.simplexFace leftHalfSimplex 0 =
        FiniteElement.simplexFace rightHalfSimplex 1 := by
      dsimp only [leftHalfSimplex, rightHalfSimplex]
      rw [simplexFace_mkSimplex1D_zero (by norm_num), simplexFace_mkSimplex1D_one (by norm_num)]
    rcases hT with rfl | rfl <;> fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · right; refine ⟨?_, rightHalfSimplex, by simp [twoElemMesh],
        1, hf_eq, FiniteElement.simplexOutwardNormal_eq_neg_of_simplexFace_eq ?_ hf_eq.symm⟩
      · intro x hx; have h0 := hx.1; dsimp only [leftHalfSimplex] at h0
        rw [barycentricCoord_mkSimplex1D_zero (by norm_num), div_eq_zero_iff] at h0
        have hx0 : x 0 = 1 / 2 := by rcases h0 with h0 | h0 <;> linarith
        simp [mem_unitIntervalOpen_iff, hx0]; norm_num
      · rw [Set.disjoint_left]; intro x hx₁ hx₂; rw [interior_right] at hx₁
        rw [interior_left] at hx₂; linarith [hx₁.1, hx₂.2]
    · left; dsimp only [leftHalfSimplex]; rw [simplexFace_mkSimplex1D_one (by norm_num)]
      intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact Set.mem_insert _ _
    · left; dsimp only [rightHalfSimplex]; rw [simplexFace_mkSimplex1D_zero (by norm_num)]
      intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact Set.mem_insert_of_mem _ rfl
    · right; refine ⟨?_, leftHalfSimplex, by simp [twoElemMesh], 0,
        hf_eq.symm, FiniteElement.simplexOutwardNormal_eq_neg_of_simplexFace_eq ?_ hf_eq⟩
      · intro x hx; have h1 := hx.1; dsimp only [rightHalfSimplex] at h1
        rw [barycentricCoord_mkSimplex1D_one (by norm_num), div_eq_zero_iff] at h1
        have hx0 : x 0 = 1 / 2 := by rcases h1 with h1 | h1 <;> linarith
        simp [mem_unitIntervalOpen_iff, hx0]; norm_num
      · rw [Set.disjoint_left]; intro x hx₁ hx₂; rw [interior_left] at hx₁
        rw [interior_right] at hx₂; linarith [hx₁.2, hx₂.1]

/-- `(2, 1)`-conforming, shape-regular, quasi-uniform two-element partition `{[0, 1/2], [1/2, 1]}`
of the open unit interval `(0, 1) ⊂ ℝ^1`. -/
theorem isConformingMesh_unitIntervalTwoElem :
    FiniteElement.IsConformingMesh unitIntervalOpen
      (@insert _ _ (@Finset.instInsert _ (Classical.decEq _)) leftHalfSimplex {rightHalfSimplex})
      2 1 :=
  twoElemMesh_eq ▸ isConformingMesh_twoElemMesh

private lemma affineFun1D_mem_polyFunSubmodule (a b : ℝ) :
    (fun x : Euc[1] ↦ a + b * x 0) ∈ Module.polyFunSubmodule Euc[1] 1 := by
  let e : Euc[1] ≃ₗ[ℝ] (Fin 1 → ℝ) := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.equivFun
  rw [Module.mem_polyFunSubmodule_iff_of_linearEquiv e]
  refine ⟨MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X (0 : Fin 1), ?_,
    fun x ↦ by simp [e, EuclideanSpace.basisFun_repr]⟩
  rw [MvPolynomial.mem_restrictTotalDegree]
  have h1 := MvPolynomial.totalDegree_add
    (MvPolynomial.C a : MvPolynomial (Fin 1) ℝ) (MvPolynomial.C b * MvPolynomial.X (0 : Fin 1))
  have h2 := MvPolynomial.totalDegree_mul
    (MvPolynomial.C b : MvPolynomial (Fin 1) ℝ) (MvPolynomial.X (0 : Fin 1))
  simp only [MvPolynomial.totalDegree_C, zero_add] at h1 h2
  exact h1.trans (max_le (Nat.zero_le _) (h2.trans (MvPolynomial.totalDegree_X (0 : Fin 1)).le))

private lemma piecewiseAffine1D_mem_lagrange {f : Euc[1] → ℝ} (hf : Continuous f) (aL bL aR bR : ℝ)
    (hL : ∀ x ∈ leftHalfSimplex.closedInterior, f x = aL + bL * x 0)
    (hR : ∀ x ∈ rightHalfSimplex.closedInterior, f x = aR + bR * x 0) :
    f ∈ FiniteElement.lagrangeSimplexSubmodule unitIntervalOpen twoElemMesh 1 := by
  refine ⟨hf.continuousOn, fun T hT ↦ ?_⟩
  rcases (mem_twoElemMesh_iff T).mp hT with rfl | rfl
  · exact ⟨fun x ↦ aL + bL * x 0, affineFun1D_mem_polyFunSubmodule aL bL, hL⟩
  · exact ⟨fun x ↦ aR + bR * x 0, affineFun1D_mem_polyFunSubmodule aR bR, hR⟩

private def hat0Fun (x : Euc[1]) : ℝ := max 0 (min (2 * x 0) (2 - 2 * x 0))
private def hat1Fun (x : Euc[1]) : ℝ := max 0 (1 - 2 * x 0)
private def hat2Fun (x : Euc[1]) : ℝ := max 0 (2 * x 0 - 1)
private lemma hat0_cell :
    (∀ x ∈ leftHalfSimplex.closedInterior, hat0Fun x = 0 + 2 * x 0) ∧
    (∀ x ∈ rightHalfSimplex.closedInterior, hat0Fun x = 2 + (-2) * x 0) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [closedInterior_left] at hx; simp only [hat0Fun, max_def, min_def]
    split_ifs <;> linarith [hx.1, hx.2]
  · rw [closedInterior_right] at hx; simp only [hat0Fun, max_def, min_def]
    split_ifs <;> linarith [hx.1, hx.2]
private lemma hat1_cell :
    (∀ x ∈ leftHalfSimplex.closedInterior, hat1Fun x = 1 + (-2) * x 0) ∧
    (∀ x ∈ rightHalfSimplex.closedInterior, hat1Fun x = 0 + 0 * x 0) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [closedInterior_left] at hx; simp only [hat1Fun, max_def]
    split_ifs <;> linarith [hx.1, hx.2]
  · rw [closedInterior_right] at hx; simp only [hat1Fun, max_def]
    split_ifs <;> linarith [hx.1, hx.2]
private lemma hat2_cell :
    (∀ x ∈ leftHalfSimplex.closedInterior, hat2Fun x = 0 + 0 * x 0) ∧
    (∀ x ∈ rightHalfSimplex.closedInterior, hat2Fun x = (-1) + 2 * x 0) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [closedInterior_left] at hx; simp only [hat2Fun, max_def]
    split_ifs <;> linarith [hx.1, hx.2]
  · rw [closedInterior_right] at hx; simp only [hat2Fun, max_def]
    split_ifs <;> linarith [hx.1, hx.2]
private lemma hat0_mem_lagrange :
    hat0Fun ∈ FiniteElement.lagrangeSimplexSubmodule unitIntervalOpen twoElemMesh 1 :=
  let c0 : Continuous (fun x : Euc[1] ↦ x 0) := PiLp.continuous_apply 2 _ (0 : Fin 1)
  piecewiseAffine1D_mem_lagrange (continuous_const.max ((continuous_const.mul c0).min
    (continuous_const.sub (continuous_const.mul c0)))) 0 2 2 (-2) hat0_cell.1 hat0_cell.2
private lemma hat1_mem_lagrange :
    hat1Fun ∈ FiniteElement.lagrangeSimplexSubmodule unitIntervalOpen twoElemMesh 1 :=
  let c0 : Continuous (fun x : Euc[1] ↦ x 0) := PiLp.continuous_apply 2 _ (0 : Fin 1)
  piecewiseAffine1D_mem_lagrange
    (continuous_const.max (continuous_const.sub (continuous_const.mul c0)))
    1 (-2) 0 0 hat1_cell.1 hat1_cell.2
private lemma hat2_mem_lagrange :
    hat2Fun ∈ FiniteElement.lagrangeSimplexSubmodule unitIntervalOpen twoElemMesh 1 :=
  let c0 : Continuous (fun x : Euc[1] ↦ x 0) := PiLp.continuous_apply 2 _ (0 : Fin 1)
  piecewiseAffine1D_mem_lagrange
    (continuous_const.max ((continuous_const.mul c0).sub continuous_const))
    0 0 (-1) 2 hat2_cell.1 hat2_cell.2

/-- Concrete non-degenerate 1D two-element conforming `P_1` Lagrange mesh on `(0, 1)` with
interior node `x_0 = 1/2` (`M = 1 > 0`) and Dirichlet boundary nodes `x_1 = 0`, `x_2 = 1`
(`N = 3`). -/
def unitIntervalTwoElemMesh : P1LagrangeMesh isConformingMesh_unitIntervalTwoElem 3 1 where
  hMN := by decide
  node := ![EuclideanSpace.single 0 (1 / 2), 0, EuclideanSpace.single 0 1]
  basis := ![⟨hat0Fun, twoElemMesh_eq ▸ hat0_mem_lagrange⟩,
    ⟨hat1Fun, twoElemMesh_eq ▸ hat1_mem_lagrange⟩, ⟨hat2Fun, twoElemMesh_eq ▸ hat2_mem_lagrange⟩]
  nbr := ![{0, 1, 2}, {0, 1}, {0, 2}]
  fictCell := fun _ ↦ ![leftHalfSimplex, rightHalfSimplex, leftHalfSimplex]
  node_mem_closure i := by
    rw [closure_unitIntervalOpen]; fin_cases i
    · simp only [Matrix.cons_val_zero, Set.mem_ofPred_eq, PiLp.single_apply, Fin.zero_eta,
        ↓reduceIte, Set.mem_Icc]; norm_num
    · change 0 ≤ (0 : Euc[1]) 0 ∧ (0 : Euc[1]) 0 ≤ 1
      simp only [PiLp.zero_apply, le_rfl, zero_le_one, and_self]
    · change 0 ≤ (EuclideanSpace.single 0 (1 : ℝ) : Euc[1]) 0 ∧
        (EuclideanSpace.single 0 (1 : ℝ) : Euc[1]) 0 ≤ 1
      simp only [PiLp.single_apply, ↓reduceIte, zero_le_one, le_rfl, and_self]
  basis_node i j := by
    fin_cases i <;> fin_cases j <;> simp [hat0Fun, hat1Fun, hat2Fun] <;> norm_num
  basis_nonneg j x _ := by fin_cases j <;> exact le_max_left 0 _
  sum_basis x hx := by
    rw [closure_unitIntervalOpen] at hx; rw [Fin.sum_univ_three]
    change hat0Fun x + hat1Fun x + hat2Fun x = 1
    simp only [hat0Fun, hat1Fun, hat2Fun, max_def, min_def]; split_ifs <;> linarith [hx.1, hx.2]
  affine_repro p x hx := by
    rw [closure_unitIntervalOpen] at hx
    have hp_eval : ∀ t : ℝ, p (euc1 t) = p (euc1 0) + t * (p (euc1 1) - p (euc1 0)) := fun t ↦ by
      have hv : euc1 t = t • (euc1 1 - euc1 0) +ᵥ euc1 0 := by ext i; fin_cases i; simp [euc1]
      rw [hv, p.map_vadd, vadd_eq_add, map_smul, ← vsub_eq_sub, p.linear_apply_vsub, vsub_eq_sub]
      simp [smul_eq_mul]; ring
    rw [Fin.sum_univ_three]
    change p (euc1 (1 / 2)) * hat0Fun x + p (0 : Euc[1]) * hat1Fun x +
      p (euc1 1) * hat2Fun x = p x
    have h0 : (0 : Euc[1]) = euc1 0 := by ext i; fin_cases i; simp [euc1]
    rw [h0, hp_eval (1 / 2), congrArg p (euc1_coord_eq x).symm, hp_eval (x 0)]
    rcases le_total (x 0) (1 / 2 : ℝ) with hle | hge
    · have hL : x ∈ leftHalfSimplex.closedInterior := closedInterior_left ▸ ⟨hx.1, hle⟩
      rw [hat0_cell.1 x hL, hat1_cell.1 x hL, hat2_cell.1 x hL]; ring
    · have hR : x ∈ rightHalfSimplex.closedInterior := closedInterior_right ▸ ⟨hge, hx.2⟩
      rw [hat0_cell.2 x hR, hat1_cell.2 x hR, hat2_cell.2 x hR]; ring
  basis_interior_zero_frontier i x hx := by
    fin_cases i; rw [frontier_unitIntervalOpen] at hx
    rcases hx with rfl | rfl <;> simp [hat0Fun, euc1]
  nbr_symm i j := by fin_cases i <;> fin_cases j <;> decide
  self_mem_nbr i := by fin_cases i <;> decide
  nbr_nonempty_offDiag i := by fin_cases i; exact ⟨1, by decide⟩
  disjoint_support_of_notMem_nbr i j hij x _ := by
    fin_cases i <;> fin_cases j <;> try exact absurd (by decide) hij
    · change hat1Fun x = 0 ∨ hat2Fun x = 0; rcases le_total (x 0) (1 / 2 : ℝ) with hle | hge
      · right; simp only [hat2Fun, max_def]; split_ifs <;> linarith
      · left; simp only [hat1Fun, max_def]; split_ifs <;> linarith
    · change hat2Fun x = 0 ∨ hat1Fun x = 0; rcases le_total (x 0) (1 / 2 : ℝ) with hle | hge
      · left; simp only [hat2Fun, max_def]; split_ifs <;> linarith
      · right; simp only [hat1Fun, max_def]; split_ifs <;> linarith
  fictCell_mem i j hij := by
    rw [← twoElemMesh_eq]; simp only [mem_twoElemMesh_iff]
    fin_cases i; have hij' : j ∈ (({0, 1, 2} : Finset (Fin 3)).erase 0) := hij; fin_cases j
    · exact absurd hij' (by decide)
    · exact Or.inr rfl
    · exact Or.inl rfl
  fictCell_ray i j hij := by
    fin_cases i; have hij' : j ∈ (({0, 1, 2} : Finset (Fin 3)).erase 0) := hij; fin_cases j
    · exact absurd hij' (by decide)
    · exact ⟨by simp [closedInterior_right]; norm_num, 1, zero_lt_one,
        by simp [closedInterior_right]; norm_num⟩
    · exact ⟨by simp [closedInterior_left], 1, zero_lt_one, by simp [closedInterior_left]; norm_num⟩

theorem unitIntervalTwoElemMesh_node (k : Fin 3) :
    unitIntervalTwoElemMesh.node k =
      (![EuclideanSpace.single 0 (1 / 2), 0, EuclideanSpace.single 0 1] : Fin 3 → Euc[1]) k := by
  rfl

private lemma gradient_affineFun1D (a b : ℝ) (x : Euc[1]) :
    gradient (fun y : Euc[1] ↦ a + b * y 0) x = euc1 b := by
  have hproj : HasFDerivAt (fun y : Euc[1] ↦ a + b * y 0)
      (b • (EuclideanSpace.proj (0 : Fin 1) : Euc[1] →L[ℝ] ℝ)) x := by
    convert (hasFDerivAt_const a x).add
      ((EuclideanSpace.proj (0 : Fin 1) : Euc[1] →L[ℝ] ℝ).hasFDerivAt.const_mul b) using 1
    · rfl
    · ext w; simp
  apply ext_inner_right ℝ; intro w
  rw [inner_gradient_left, hproj.fderiv]; simp [euc1, EuclideanSpace.inner_single_left]

private lemma volume_real_closedInterior_mkSimplex1D {a b : ℝ} (hab : a < b) :
    volume.real (mkSimplex1D a b hab).closedInterior = b - a := by
  rw [closedInterior_mkSimplex1D hab]
  have hm : NullMeasurableSet {x : Euc[1] | x 0 ∈ Set.Icc a b} volume :=
    (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ (0 : Fin 1)).measurable
      ).nullMeasurableSet
  have hvol : volume ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc a b) =
      volume (Set.Icc a b) :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).measure_preimage
      (measurableSet_Icc : MeasurableSet (Set.Icc a b)).nullMeasurableSet
  rw [← (PiLp.volume_preserving_toLp (Fin 1)).measureReal_preimage hm]
  change volume.real ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc a b) = b - a
  rw [Measure.real_def, hvol, ← Measure.real_def, Real.volume_real_Icc_of_le hab.le]

private lemma cell_inner_piecewiseGrad_props {T : MeshSimplex[1]} (hT : T ∈ twoElemMesh)
    (i j : Fin 3) (aLi bLi aLj bLj : ℝ)
    (hi : ∀ x ∈ T.closedInterior,
      (unitIntervalTwoElemMesh.basis i : Euc[1] → ℝ) x = aLi + bLi * x 0)
    (hj : ∀ x ∈ T.closedInterior,
      (unitIntervalTwoElemMesh.basis j : Euc[1] → ℝ) x = aLj + bLj * x 0) :
    IntegrableOn (fun x : Euc[1] ↦ inner ℝ
        (FiniteElement.piecewiseGrad (unitIntervalTwoElemMesh.basis i) x)
        (FiniteElement.piecewiseGrad (unitIntervalTwoElemMesh.basis j) x))
      T.closedInterior volume ∧
      (∫ x in T.closedInterior, inner ℝ
        (FiniteElement.piecewiseGrad (unitIntervalTwoElemMesh.basis i) x)
        (FiniteElement.piecewiseGrad (unitIntervalTwoElemMesh.basis j) x)) =
        volume.real T.closedInterior * (bLi * bLj) := by
  have hT' : T ∈
      @insert _ _ (@Finset.instInsert _ (Classical.decEq _)) leftHalfSimplex {rightHalfSimplex} :=
    twoElemMesh_eq ▸ hT
  have hpi := FiniteElement.localPolyRep_eq_of_eqOn hT'
    (p := ⟨fun y : Euc[1] ↦ aLi + bLi * y 0, affineFun1D_mem_polyFunSubmodule aLi bLi⟩) hi
  have hpj := FiniteElement.localPolyRep_eq_of_eqOn hT'
    (p := ⟨fun y : Euc[1] ↦ aLj + bLj * y 0, affineFun1D_mem_polyFunSubmodule aLj bLj⟩) hj
  have hae : (fun x : Euc[1] ↦ inner ℝ
      (FiniteElement.piecewiseGrad (unitIntervalTwoElemMesh.basis i) x)
      (FiniteElement.piecewiseGrad (unitIntervalTwoElemMesh.basis j) x)) =ᵐ[
      volume.restrict T.closedInterior] fun _ ↦ bLi * bLj := by
    filter_upwards [isConformingMesh_unitIntervalTwoElem.piecewiseGrad_ae_eq_on_closedInterior hT'
        (unitIntervalTwoElemMesh.basis i),
      isConformingMesh_unitIntervalTwoElem.piecewiseGrad_ae_eq_on_closedInterior hT'
        (unitIntervalTwoElemMesh.basis j)] with x hxi hxj
    rw [hxi, hxj, hpi, hpj, gradient_affineFun1D, gradient_affineFun1D]
    simp [euc1, EuclideanSpace.inner_single_left]
  refine ⟨(integrableOn_const
      (hs := (FiniteElement.isCompact_closedInterior T).measure_lt_top.ne)).congr_fun_ae hae.symm,
    by rw [MeasureTheory.integral_congr_ae hae, setIntegral_const, smul_eq_mul]⟩

private lemma unitIntervalTwoElemMesh_diffMat_apply (eps : ℝ) (i j : Fin 3)
    (aLi cLi aRi cRi aLj cLj aRj cRj : ℝ)
    (hLi : ∀ x ∈ leftHalfSimplex.closedInterior,
      (unitIntervalTwoElemMesh.basis i : Euc[1] → ℝ) x = aLi + cLi * x 0)
    (hRi : ∀ x ∈ rightHalfSimplex.closedInterior,
      (unitIntervalTwoElemMesh.basis i : Euc[1] → ℝ) x = aRi + cRi * x 0)
    (hLj : ∀ x ∈ leftHalfSimplex.closedInterior,
      (unitIntervalTwoElemMesh.basis j : Euc[1] → ℝ) x = aLj + cLj * x 0)
    (hRj : ∀ x ∈ rightHalfSimplex.closedInterior,
      (unitIntervalTwoElemMesh.basis j : Euc[1] → ℝ) x = aRj + cRj * x 0) :
    unitIntervalTwoElemMesh.diffMat eps i j =
      eps * ((1 / 2) * (cLi * cLj) + (1 / 2) * (cRi * cRj)) := by
  classical
  have hL := cell_inner_piecewiseGrad_props (by simp [twoElemMesh]) i j aLi cLi aLj cLj hLi hLj
  have hR := cell_inner_piecewiseGrad_props (by simp [twoElemMesh]) i j aRi cRi aRj cRj hRi hRj
  have hint : IntegrableOn (fun x : Euc[1] ↦ inner ℝ
      (FiniteElement.piecewiseGrad (unitIntervalTwoElemMesh.basis i) x)
      (FiniteElement.piecewiseGrad (unitIntervalTwoElemMesh.basis j) x))
      unitIntervalOpen volume := by
    refine (hL.1.union hR.1).mono_set ?_
    calc unitIntervalOpen ⊆ closure unitIntervalOpen := subset_closure
      _ = leftHalfSimplex.closedInterior ∪ rightHalfSimplex.closedInterior := by
        rw [← isConformingMesh_unitIntervalTwoElem.iUnion_closedInterior]
        simp [Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left,
          iUnion_iUnion_eq_left]
  simp only [P1LagrangeMesh.diffMat, Matrix.of_apply]
  rw [isConformingMesh_unitIntervalTwoElem.setIntegral_eq_sum_closedInterior hint,
    Finset.sum_pair leftHalfSimplex_ne_rightHalfSimplex, hL.2, hR.2]
  dsimp only [leftHalfSimplex, rightHalfSimplex]
  rw [volume_real_closedInterior_mkSimplex1D (by norm_num),
    volume_real_closedInterior_mkSimplex1D (by norm_num)]; norm_num

/-- Off-diagonal diffusion stiffness entry `a_{01}^D = -2 ε` between interior node `0` and
left boundary node `1`. -/
theorem unitIntervalTwoElemMesh_diffMat_zero_one (eps : ℝ) :
    unitIntervalTwoElemMesh.diffMat eps 0 1 = -2 * eps := by
  rw [unitIntervalTwoElemMesh_diffMat_apply eps 0 1 0 2 2 (-2) 1 (-2) 0 0
    hat0_cell.1 hat0_cell.2 hat1_cell.1 hat1_cell.2]; ring

/-- Off-diagonal diffusion stiffness entry `a_{02}^D = -2 ε` between interior node `0` and
right boundary node `2`. -/
theorem unitIntervalTwoElemMesh_diffMat_zero_two (eps : ℝ) :
    unitIntervalTwoElemMesh.diffMat eps 0 2 = -2 * eps := by
  rw [unitIntervalTwoElemMesh_diffMat_apply eps 0 2 0 2 2 (-2) 0 0 (-1) 2
    hat0_cell.1 hat0_cell.2 hat2_cell.1 hat2_cell.2]; ring

/-- Off-diagonal diffusion stiffness entry `a_{12}^D = 0` between non-adjacent boundary nodes `1`
and `2`. -/
theorem unitIntervalTwoElemMesh_diffMat_one_two (eps : ℝ) :
    unitIntervalTwoElemMesh.diffMat eps 1 2 = 0 := by
  rw [unitIntervalTwoElemMesh_diffMat_apply eps 1 2 1 (-2) 0 0 0 0 (-1) 2
    hat1_cell.1 hat1_cell.2 hat2_cell.1 hat2_cell.2]; ring

/-- For `0 < eps`, `unitIntervalTwoElemMesh` satisfies the weakly acute / nonpositive
off-diagonal stiffness condition `a_{ij}^D ≤ 0` for all `i ≠ j`. -/
theorem unitIntervalTwoElemMesh_nonposOffDiagDiff {eps : ℝ} (heps : 0 < eps) :
    ∀ i j : Fin 3, i ≠ j → unitIntervalTwoElemMesh.diffMat eps i j ≤ 0 := by
  have h01 : unitIntervalTwoElemMesh.diffMat eps 0 1 ≤ 0 := by
    rw [unitIntervalTwoElemMesh_diffMat_zero_one]; linarith
  have h02 : unitIntervalTwoElemMesh.diffMat eps 0 2 ≤ 0 := by
    rw [unitIntervalTwoElemMesh_diffMat_zero_two]; linarith
  have h12 : unitIntervalTwoElemMesh.diffMat eps 1 2 ≤ 0 := by
    rw [unitIntervalTwoElemMesh_diffMat_one_two]
  intro i j hij; fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | exact h01 | exact h02 | exact h12 |
      (rw [unitIntervalTwoElemMesh.diffMat_symm]; first | exact h01 | exact h02 | exact h12)

/-- For `0 < eps`, interior node `0` has nonzero diffusion links to both boundary nodes `1` and `2`.
-/
theorem unitIntervalTwoElemMesh_diff_links {eps : ℝ} (heps : 0 < eps) :
    unitIntervalTwoElemMesh.diffMat eps
        (unitIntervalTwoElemMesh.intIdx ⟨0, Nat.zero_lt_one⟩) 1 ≠ 0 ∧
      unitIntervalTwoElemMesh.diffMat eps
        (unitIntervalTwoElemMesh.intIdx ⟨0, Nat.zero_lt_one⟩) 2 ≠ 0 := by
  change unitIntervalTwoElemMesh.diffMat eps 0 1 ≠ 0 ∧ unitIntervalTwoElemMesh.diffMat eps 0 2 ≠ 0
  rw [unitIntervalTwoElemMesh_diffMat_zero_one, unitIntervalTwoElemMesh_diffMat_zero_two]
  exact ⟨by linarith, by linarith⟩

/-- `unitIntervalTwoElemMesh` satisfies `HasNonStagnantVelocity` for constant velocity
`v ≡ (1)ᵀ`. -/
theorem unitIntervalTwoElemMesh_hasNonStagnantVelocity :
    unitIntervalTwoElemMesh.HasNonStagnantVelocity (fun _ ↦ EuclideanSpace.single 0 1) := by
  intro i j _; simp

end ConcreteMeshWitness
end Papers.arxiv_2401_03964
