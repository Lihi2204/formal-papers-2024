module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Jha, "Residual-Based a Posteriori
   Error Estimators for Algebraic Stabilizations", arXiv:2404.02804,
   https://arxiv.org/abs/2404.02804. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformPlanar
public import Papers.arxiv_2404_02804.APosteriori

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4 Example 1 Boundary-Layer Problem and Intended-Domain Non-Vacuity

This module formalizes the convection-dominated boundary-layer benchmark from Section 4,
Example 1 (`example_1_ABR17.tex`) of `arXiv:2404.02804`, and provides a joint non-vacuity
witness on `(0, 1)^2` with the uniform triangulation `uniformTriMesh 2`:

1. **PDE data and exact boundary-layer solution (`example1Eps`, `example1Conv`, `example1React`,
   `example1Profile`, `example1ExactSol`, `example1Rhs`)**:
   On `Ω = (0, 1)^2` with `ε = 10^{-3}`, `b = (2, 1)^⊤`, `c = 1`, `g = 0`, `u_D = 0`, the exact
   solution `u(x, y) = y(1 - y)(x - (exp((x - 1)/ε) - exp(-1/ε))/(1 - exp(-1/ε)))` vanishes on
   `∂Ω` (`example1ExactSol_eq_zero_of_mem_frontier`), is `C^2` (`contDiff_example1ExactSol`),
   satisfies the strong convection-diffusion-reaction equation `-ε Δu + b · ∇u + c u = f`
   (`example1ExactSol_strong_cdr`), and fulfills Eq. (2) with `σ = 1`
   (`example1_coercivity_cond`).
2. **Joint intended-domain non-vacuity (`example1_joint_nonvacuity_witness`)**:
   Instantiating `IsConformingMesh`, `IsBoundaryFacetPartition`, the nonzero `P_1` Courant hat
   function `courantHatScalarFE 1 le_rfl`, SMUAS limiters, coercivity, and `totalEstimatorSq`
   simultaneously on `unitSquareOpen` and `uniformTriMesh 2`.

## Main declarations

* `Papers.«arxiv-2404.02804».example1Eps`, `Papers.«arxiv-2404.02804».example1Conv`,
  `Papers.«arxiv-2404.02804».example1React`, `Papers.«arxiv-2404.02804».example1Neumann`,
  `Papers.«arxiv-2404.02804».example1Dirichlet`: Example 1 PDE parameters.
* `Papers.«arxiv-2404.02804».example1Profile`, `Papers.«arxiv-2404.02804».example1ExactSol`,
  `Papers.«arxiv-2404.02804».example1Rhs`: 1D boundary-layer profile, exact solution, and RHS.
* `Papers.«arxiv-2404.02804».example1ExactSol_eq_zero_of_mem_frontier`: homogeneous Dirichlet
  boundary condition `u = 0` on `frontier unitSquareOpen`.
* `Papers.«arxiv-2404.02804».contDiff_example1ExactSol`,
  `Papers.«arxiv-2404.02804».example1ExactSol_strong_cdr`: smoothness and strong PDE verification.
* `Papers.«arxiv-2404.02804».example1_coercivity_cond`,
  `Papers.«arxiv-2404.02804».example1_joint_nonvacuity_witness`: coercivity and concrete 2D
  finite-element non-vacuity witness.

## Source correspondence

* `example_1_ABR17.tex` (lines 1–5): all declarations in this
  module.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_02804

open FiniteElement FiniteElement.TaylorHood PaperLib.FiniteElement.TaylorHood
open MeasureTheory Metric Set
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### 1. Section 4 Example 1 PDE Data and Exact Boundary-Layer Solution -/

section Example1PDE

/-- Diffusion parameter `ε = 10^{-3}` from Section 4, Example 1 (`example_1_ABR17.tex:1`). -/
def example1Eps : ℝ := 1 / 1000

theorem example1Eps_pos : 0 < example1Eps := by
  unfold example1Eps
  norm_num

/-- Constant convection field `b = (2, 1)^⊤` (`example_1_ABR17.tex:1`). -/
def example1Conv : Vec2 → Vec2 := fun _ ↦ WithLp.toLp 2 ![2, 1]

/-- Constant reaction coefficient `c = 1` (`example_1_ABR17.tex:1`). -/
def example1React : Vec2 → ℝ := fun _ ↦ 1

/-- Homogeneous Neumann datum `g = 0` (`example_1_ABR17.tex:1`). -/
def example1Neumann : Vec2 → ℝ := fun _ ↦ 0

/-- Homogeneous Dirichlet datum `u_D = 0` (`example_1_ABR17.tex:1`). -/
def example1Dirichlet : Vec2 → ℝ := fun _ ↦ 0

private lemma one_sub_exp_neg_inv_eps_ne_zero :
    1 - Real.exp (-1 / example1Eps) ≠ 0 := by
  have hexp : Real.exp (-1 / example1Eps) < 1 :=
    Real.exp_lt_one_iff.mpr (by unfold example1Eps; norm_num)
  linarith

/-- One-dimensional boundary-layer profile
`φ(x) = x - (exp((x - 1)/ε) - exp(-1/ε)) / (1 - exp(-1/ε))` (`example_1_ABR17.tex:3`). -/
def example1Profile (x : ℝ) : ℝ :=
  x - (Real.exp ((x - 1) / example1Eps) - Real.exp (-1 / example1Eps)) /
    (1 - Real.exp (-1 / example1Eps))

/-- Exact boundary-layer solution `u(x, y) = y(1 - y) φ(x)` on `(0, 1)^2`
(`example_1_ABR17.tex:3`). -/
def example1ExactSol (p : Vec2) : ℝ :=
  p 1 * (1 - p 1) * example1Profile (p 0)

/-- Right-hand side `f = -ε Δu + b · ∇u + c u` corresponding to `example1ExactSol`
(`example_1_ABR17.tex:1`). -/
def example1Rhs (p : Vec2) : ℝ :=
  let denom := 1 - Real.exp (-1 / example1Eps)
  let expTerm := Real.exp ((p 0 - 1) / example1Eps) / denom
  let dphi := 1 - expTerm / example1Eps
  let ddphi := -expTerm / (example1Eps ^ 2)
  (-example1Eps * (p 1 * (1 - p 1) * ddphi - 2 * example1Profile (p 0)) +
    (2 * (p 1 * (1 - p 1) * dphi) + (1 - 2 * p 1) * example1Profile (p 0)) +
    p 1 * (1 - p 1) * example1Profile (p 0))

/-- `example1ExactSol` vanishes identically on `frontier unitSquareOpen`. -/
theorem example1ExactSol_eq_zero_of_mem_frontier :
    ∀ p ∈ frontier unitSquareOpen, example1ExactSol p = 0 := by
  intro p hp
  change p ∈ unitSquareBoundary at hp
  rw [mem_unitSquareBoundary_iff] at hp
  unfold example1ExactSol example1Profile
  have hden := one_sub_exp_neg_inv_eps_ne_zero
  rcases hp.2 with hx0 | hx1 | hy0 | hy1
  · rw [hx0]
    have hnum : (0 - 1) / example1Eps = -1 / example1Eps := by ring
    rw [hnum, sub_self, zero_div, sub_self, mul_zero]
  · rw [hx1]
    have hnum : (1 - 1) / example1Eps = 0 := by ring
    rw [hnum, Real.exp_zero, div_self hden, sub_self, mul_zero]
  · rw [hy0]
    ring
  · rw [hy1]
    ring

private def coordCLM (i : Fin 2) : Vec2 →L[ℝ] ℝ :=
  (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).toContinuousLinearMap

private lemma coordCLM_apply (i : Fin 2) (p : Vec2) : coordCLM i p = p i := rfl

private lemma hasDerivAt_example1Profile (x : ℝ) :
    HasDerivAt example1Profile
      (1 - (Real.exp ((x - 1) / example1Eps) / (1 - Real.exp (-1 / example1Eps))) / example1Eps)
      x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (t - 1) / example1Eps) (1 / example1Eps) x := by
    simpa using ((hasDerivAt_id x).sub_const 1).div_const example1Eps
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp ((t - 1) / example1Eps))
      (Real.exp ((x - 1) / example1Eps) * (1 / example1Eps)) x :=
    (Real.hasDerivAt_exp _).comp x hlin
  have hquot : HasDerivAt
      (fun t : ℝ ↦ (Real.exp ((t - 1) / example1Eps) - Real.exp (-1 / example1Eps)) /
        (1 - Real.exp (-1 / example1Eps)))
      ((Real.exp ((x - 1) / example1Eps) * (1 / example1Eps)) /
        (1 - Real.exp (-1 / example1Eps))) x :=
    (hexp.sub_const _).div_const _
  have hsub : HasDerivAt example1Profile
      (1 - (Real.exp ((x - 1) / example1Eps) * (1 / example1Eps)) /
        (1 - Real.exp (-1 / example1Eps))) x :=
    (hasDerivAt_id x).sub hquot
  have hd : 1 - (Real.exp ((x - 1) / example1Eps) / (1 - Real.exp (-1 / example1Eps))) /
      example1Eps =
      1 - (Real.exp ((x - 1) / example1Eps) * (1 / example1Eps)) /
        (1 - Real.exp (-1 / example1Eps)) := by ring
  rwa [hd]

private lemma hasDerivAt_deriv_example1Profile (x : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        1 - (Real.exp ((t - 1) / example1Eps) / (1 - Real.exp (-1 / example1Eps))) / example1Eps)
      (-(Real.exp ((x - 1) / example1Eps) / (1 - Real.exp (-1 / example1Eps))) /
        (example1Eps ^ 2)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (t - 1) / example1Eps) (1 / example1Eps) x := by
    simpa using ((hasDerivAt_id x).sub_const 1).div_const example1Eps
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp ((t - 1) / example1Eps))
      (Real.exp ((x - 1) / example1Eps) * (1 / example1Eps)) x :=
    (Real.hasDerivAt_exp _).comp x hlin
  have hdiv : HasDerivAt
      (fun t : ℝ ↦
        (Real.exp ((t - 1) / example1Eps) / (1 - Real.exp (-1 / example1Eps))) / example1Eps)
      (((Real.exp ((x - 1) / example1Eps) * (1 / example1Eps)) /
        (1 - Real.exp (-1 / example1Eps))) / example1Eps) x :=
    (hexp.div_const _).div_const _
  convert (hasDerivAt_const x (1 : ℝ)).sub hdiv using 1
  ring

private lemma contDiff_example1Profile : ContDiff ℝ 2 example1Profile := by
  unfold example1Profile
  have h1 : ContDiff ℝ 2 (fun x : ℝ ↦ x) := contDiff_id
  have h2 : ContDiff ℝ 2 (fun x : ℝ ↦ (x - 1) / example1Eps) :=
    (contDiff_id.sub contDiff_const).div_const example1Eps
  exact h1.sub (((Real.contDiff_exp.comp h2).sub contDiff_const).div_const _)

/-- `example1ExactSol` is `C^2` on `Vec2`. -/
theorem contDiff_example1ExactSol : ContDiff ℝ 2 example1ExactSol :=
  ((coordCLM 1).contDiff.mul (contDiff_const.sub (coordCLM 1).contDiff)).mul
    (contDiff_example1Profile.comp (coordCLM 0).contDiff)

private lemma fderiv_example1ExactSol_apply (p v : Vec2) :
    fderiv ℝ example1ExactSol p v =
      (1 - 2 * p 1) * example1Profile (p 0) * v 1 +
        p 1 * (1 - p 1) *
          (1 - (Real.exp ((p 0 - 1) / example1Eps) /
            (1 - Real.exp (-1 / example1Eps))) / example1Eps) * v 0 := by
  have hy : HasFDerivAt (fun z : Vec2 ↦ z 1 * (1 - z 1))
      ((1 - 2 * p 1) • coordCLM 1) p := by
    have h1 : HasFDerivAt (fun z : Vec2 ↦ z 1) (coordCLM 1) p := (coordCLM 1).hasFDerivAt
    have h2 : HasFDerivAt (fun z : Vec2 ↦ 1 - z 1) (-coordCLM 1) p := by
      convert (hasFDerivAt_const (1 : ℝ) p).add h1.neg using 1
      ext z; simp
    convert h1.fun_mul h2 using 1
    ext w
    simp [coordCLM_apply]
    ring
  have hx : HasFDerivAt (fun z : Vec2 ↦ example1Profile (z 0))
      ((1 - (Real.exp ((p 0 - 1) / example1Eps) /
        (1 - Real.exp (-1 / example1Eps))) / example1Eps) • coordCLM 0) p := by
    change HasFDerivAt (example1Profile ∘ coordCLM 0) _ p
    exact (hasDerivAt_example1Profile (p 0)).comp_hasFDerivAt p (coordCLM 0).hasFDerivAt
  have hprod : HasFDerivAt example1ExactSol
      ((p 1 * (1 - p 1)) •
          ((1 - (Real.exp ((p 0 - 1) / example1Eps) /
            (1 - Real.exp (-1 / example1Eps))) / example1Eps) • coordCLM 0) +
        example1Profile (p 0) • ((1 - 2 * p 1) • coordCLM 1)) p :=
    hy.fun_mul hx
  rw [hprod.fderiv]
  simp [coordCLM_apply]
  ring

/-- Strong convection-diffusion-reaction equation `-ε Δu + b · ∇u + c u = f` satisfied
pointwise by `example1ExactSol` (`example_1_ABR17.tex:1-3`). -/
theorem example1ExactSol_strong_cdr (p : Vec2) :
    -example1Eps *
        (fderiv ℝ (fun z ↦ fderiv ℝ example1ExactSol z (EuclideanSpace.single 0 1)) p
            (EuclideanSpace.single 0 1) +
          fderiv ℝ (fun z ↦ fderiv ℝ example1ExactSol z (EuclideanSpace.single 1 1)) p
            (EuclideanSpace.single 1 1)) +
      ⟪example1Conv p, gradient example1ExactSol p⟫ +
      example1React p * example1ExactSol p = example1Rhs p := by
  have hdx_fun : (fun z : Vec2 ↦ fderiv ℝ example1ExactSol z (EuclideanSpace.single 0 1)) =
      fun z : Vec2 ↦ z 1 * (1 - z 1) *
        (1 - (Real.exp ((z 0 - 1) / example1Eps) /
          (1 - Real.exp (-1 / example1Eps))) / example1Eps) := by
    ext z
    rw [fderiv_example1ExactSol_apply]
    simp
  have hdy_fun : (fun z : Vec2 ↦ fderiv ℝ example1ExactSol z (EuclideanSpace.single 1 1)) =
      fun z : Vec2 ↦ (1 - 2 * z 1) * example1Profile (z 0) := by
    ext z
    rw [fderiv_example1ExactSol_apply]
    simp
  have hdxx :
      fderiv ℝ (fun z ↦ fderiv ℝ example1ExactSol z (EuclideanSpace.single 0 1)) p
        (EuclideanSpace.single 0 1) =
      p 1 * (1 - p 1) *
        (-(Real.exp ((p 0 - 1) / example1Eps) / (1 - Real.exp (-1 / example1Eps))) /
          (example1Eps ^ 2)) := by
    rw [hdx_fun]
    have hy : HasFDerivAt (fun z : Vec2 ↦ z 1 * (1 - z 1))
        ((1 - 2 * p 1) • coordCLM 1) p := by
      have h1 : HasFDerivAt (fun z : Vec2 ↦ z 1) (coordCLM 1) p := (coordCLM 1).hasFDerivAt
      have h2 : HasFDerivAt (fun z : Vec2 ↦ 1 - z 1) (-coordCLM 1) p := by
        convert (hasFDerivAt_const (1 : ℝ) p).add h1.neg using 1
        ext z; simp
      convert h1.fun_mul h2 using 1
      ext w; simp [coordCLM_apply]; ring
    have hdphi : HasFDerivAt
        (fun z : Vec2 ↦ 1 - (Real.exp ((z 0 - 1) / example1Eps) /
          (1 - Real.exp (-1 / example1Eps))) / example1Eps)
        ((-(Real.exp ((p 0 - 1) / example1Eps) / (1 - Real.exp (-1 / example1Eps))) /
          (example1Eps ^ 2)) • coordCLM 0) p := by
      change HasFDerivAt
        ((fun t : ℝ ↦ 1 - (Real.exp ((t - 1) / example1Eps) /
          (1 - Real.exp (-1 / example1Eps))) / example1Eps) ∘ coordCLM 0) _ p
      exact (hasDerivAt_deriv_example1Profile (p 0)).comp_hasFDerivAt p (coordCLM 0).hasFDerivAt
    rw [(hy.fun_mul hdphi).fderiv]
    simp [coordCLM_apply]
  have hdyy :
      fderiv ℝ (fun z ↦ fderiv ℝ example1ExactSol z (EuclideanSpace.single 1 1)) p
        (EuclideanSpace.single 1 1) =
      -2 * example1Profile (p 0) := by
    rw [hdy_fun]
    have hy : HasFDerivAt (fun z : Vec2 ↦ 1 - 2 * z 1) ((-2 : ℝ) • coordCLM 1) p := by
      have h1 : HasFDerivAt (fun z : Vec2 ↦ 2 * z 1) ((2 : ℝ) • coordCLM 1) p :=
        (coordCLM 1).hasFDerivAt.const_mul 2
      convert (hasFDerivAt_const (1 : ℝ) p).add h1.neg using 1
      ext z; simp
    have hx : HasFDerivAt (fun z : Vec2 ↦ example1Profile (z 0))
        ((1 - (Real.exp ((p 0 - 1) / example1Eps) /
          (1 - Real.exp (-1 / example1Eps))) / example1Eps) • coordCLM 0) p := by
      change HasFDerivAt (example1Profile ∘ coordCLM 0) _ p
      exact (hasDerivAt_example1Profile (p 0)).comp_hasFDerivAt p (coordCLM 0).hasFDerivAt
    rw [(hy.fun_mul hx).fderiv]
    simp [coordCLM_apply]
    ring
  have hgrad : ⟪example1Conv p, gradient example1ExactSol p⟫ =
      2 * (p 1 * (1 - p 1) *
        (1 - (Real.exp ((p 0 - 1) / example1Eps) /
          (1 - Real.exp (-1 / example1Eps))) / example1Eps)) +
      (1 - 2 * p 1) * example1Profile (p 0) := by
    rw [real_inner_comm, inner_gradient_left, fderiv_example1ExactSol_apply]
    simp only [example1Conv, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  rw [hdxx, hdyy, hgrad]
  unfold example1React example1ExactSol example1Rhs
  dsimp only
  ring

/-- Coercivity assumption Eq. (2) holds on `unitSquareOpen` with `σ = 1` for `example1Conv` and
`example1React`. -/
theorem example1_coercivity_cond :
    ∀ p ∈ unitSquareOpen, (1 : ℝ) ≤ example1React p - (1 / 2 : ℝ) * vecDiv example1Conv p := by
  intro p _
  have hdiv : vecDiv example1Conv p = 0 := by
    rw [vecDiv_def]
    have hf : fderiv ℝ example1Conv p = 0 := fderiv_const_apply _
    simp [hf]
  rw [hdiv]
  unfold example1React
  norm_num

end Example1PDE

/-! ### 2. Concrete Intended-Domain Non-Vacuity Witness on `(0, 1)^2` -/

section NonVacuityWitness

/-- Joint intended-domain non-vacuity theorem on `Ω = (0, 1)^2` (`unitSquareOpen`) equipped with
the `2 × 2` conforming triangulation `uniformTriMesh 2`, homogeneous Dirichlet partition
`isBoundaryFacetPartition_allDirichlet`, Example 1 PDE data `(ε = 10^{-3}, b = (2, 1)^⊤, c = 1)`,
the genuinely nonzero `P_1` Courant nodal hat `u_h = courantHatScalarFE 1 le_rfl`, and a 2-node
diffusion-convection stiffness matrix with SMUAS flux limiters:
1. `u_h` lies in the discrete Dirichlet space and is non-zero (`u_h(1/2, 1/2) = 1`);
2. coercivity Eq. (2) and outflow conditions hold on `(0, 1)^2`;
3. SMUAS limiters lie in `[0, 1]`, equal `1` at the Dirichlet node, and induce a symmetric positive
   semi-definite stabilization form `b_h`;
4. the energy norm squared `‖u_h‖_a^2` is bounded by `a(u_h, u_h)` and `0 ≤ η^2`. -/
theorem example1_joint_nonvacuity_witness :
    let hmesh := isConformingMesh_uniformTriMesh 2 (by norm_num)
    let _hpart :=
      isBoundaryFacetPartition_allDirichlet unitSquareOpen (uniformTriMesh 2 (by norm_num))
    let u_h : ConformingScalarFE hmesh 1 := courantHatScalarFE 1 le_rfl
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (2 : ℝ) else -1
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else -1
    let isDir : Fin 2 → Bool := ![false, true]
    let uVal : Fin 2 → ℝ := ![1, 0]
    let gradCell : Fin 2 → Fin 2 → Vec2 := fun _ _ ↦ 0
    let x : Fin 2 → Vec2 := ![vec2 (1 / 2) (1 / 2), vec2 0 0]
    let limiter : (Vec2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of (smuasLimiter A D isDir uVal gradCell x)
    u_h ∈ zeroOnFacetsScalarSubmodule hmesh 1
        (boundaryMeshFacets unitSquareOpen (uniformTriMesh 2 (by norm_num))) ∧
      u_h (vec2 (1 / 2) (1 / 2)) = 1 ∧
      (∀ p ∈ unitSquareOpen,
        (1 : ℝ) ≤ example1React p - (1 / 2 : ℝ) * vecDiv example1Conv p) ∧
      (∀ i j : Fin 2, limiter (u_h : Vec2 → ℝ) i j ∈ Icc (0 : ℝ) 1) ∧
      (∀ j : Fin 2, limiter (u_h : Vec2 → ℝ) 1 j = 1) ∧
      0 ≤ asStabForm A limiter x (u_h : Vec2 → ℝ) (u_h : Vec2 → ℝ) (u_h : Vec2 → ℝ) ∧
      energyNormSq example1Eps 1 (scalarFEToW1p hmesh u_h) ≤
        cdrBilinearForm example1Eps example1Conv example1React
          (scalarFEToW1p hmesh u_h) (scalarFEToW1p hmesh u_h) ∧
      0 ≤ totalEstimatorSq (d := 2) (Finset.univ : Finset (Fin 1))
        example1Eps 1 1 1 1 1
        example1Conv example1React example1Rhs example1Neumann
        hmesh (boundaryMeshFacets unitSquareOpen (uniformTriMesh 2 (by norm_num))) ∅ u_h
        (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) := by
  intro hmesh _hpart u_h A D isDir uVal gradCell x limiter
  refine ⟨?_, courantHatScalarFE_one_half 1 le_rfl, example1_coercivity_cond,
    fun i j ↦ smuasLimiter_mem_Icc A D isDir uVal gradCell x i j,
    fun j ↦ smuasLimiter_eq_one_of_dirichlet A D isDir uVal gradCell x (i := 1) rfl j,
    ?_, ?_, ?_⟩
  · rw [mem_zeroOnFacetsScalarSubmodule_iff]
    intro b hb p hp
    exact courantHatScalarFE_eq_zero_on_frontier 1 le_rfl
      ((mem_boundaryMeshFacets_iff.mp hb).2 hp)
  · exact asStabForm_self_nonneg A limiter x (u_h : Vec2 → ℝ) (u_h : Vec2 → ℝ)
  · have hb : ContDiff ℝ 1 example1Conv := contDiff_const
    have hc : Continuous example1React := continuous_const
    refine energyNormSq_le_cdrBilinearForm_piecewise_c1 hmesh _hpart hb hc
      example1_coercivity_cond (fun p hp ↦ (Finset.notMem_empty p hp).elim)
      u_h.continuousOn_closure (value_scalarFEToW1p_ae hmesh u_h)
      (fun p hp y hy ↦ by
        exact courantHatScalarFE_eq_zero_on_frontier 1 le_rfl
          ((mem_boundaryMeshFacets_iff.mp hp).2 hy))
      (fun hT ↦ (localPolyRep hT (ConformingFE.toSubmoduleLM u_h) :
        Module.polyFunSubmodule Vec2 1))
      (fun hT ↦ (analyticOnNhd_of_mem_polyFunSubmodule
        (localPolyRep hT (ConformingFE.toSubmoduleLM u_h)).2).contDiff.of_le (m := 1) le_top)
      (fun hT ↦ eqOn_localPolyRep hT (ConformingFE.toSubmoduleLM u_h))
      (fun hT ↦ by
        rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior _)]
        have h1 := ae_mono (Measure.restrict_mono_set (μ := volume) (hmesh.interior_subset hT))
          (gradient_scalarFEToW1p_ae hmesh u_h)
        have h2 : ConformingFE.grad u_h
            =ᵐ[volume.restrict (interior _)]
            gradient (localPolyRep hT (ConformingFE.toSubmoduleLM u_h) : Vec2 → ℝ) :=
          (ae_restrict_iff' isOpen_interior.measurableSet).mpr
            (.of_forall fun _ hx ↦ hmesh.piecewiseGrad_eq_of_mem_interior hT _ hx)
        exact Filter.EventuallyEq.trans h1 h2)
  · rw [totalEstimatorSq_def, cellEstimatorSq_def, facetEstimatorSq_def, edgeEstimatorSq_def]
    have hε := example1Eps_pos
    refine add_nonneg (add_nonneg (Finset.sum_nonneg fun T _ ↦ ?_) (add_nonneg ?_ ?_))
      (Finset.sum_nonneg fun e _ ↦ ?_)
    · have hd := diam_closedInterior_pos T.1
      refine mul_nonneg (le_min ?_ ?_)
        (setIntegral_nonneg (isClosed_closedInterior T.1).measurableSet fun _ _ ↦ sq_nonneg _) <;>
        positivity
    · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ ↦ ?_)
      have hd := diam_simplexFace_pos_of_two_le (by norm_num : 2 ≤ 2) p.1 p.2
      refine mul_nonneg (le_min ?_ ?_)
        (setIntegral_nonneg (measurableSet_simplexFace p.1 p.2) fun _ _ ↦ sq_nonneg _) <;>
        positivity
    · simp
    · simp

end NonVacuityWitness

end Papers.arxiv_2404_02804

end
