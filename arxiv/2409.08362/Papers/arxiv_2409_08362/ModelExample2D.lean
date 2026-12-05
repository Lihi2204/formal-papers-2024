module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Grekas, Charalambos G. Makridakis,
   "Deep Ritz-Finite Element methods: Neural Network Methods trained with Finite Elements",
   arXiv:2409.08362 (v1), https://arxiv.org/abs/2409.08362, DOI:
   https://doi.org/10.1016/j.cma.2025.117798. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.UniformTriangulation
public import Papers.arxiv_2409_08362.NitscheAndEllipticTraining

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# 2D Model Poisson Problem, Uniform Triangulation, and Smooth ResNet Architecture

Formalization of Section 3 (`\label{NR}`) from `DeepRitz_FE.tex`
(`arXiv:2409.08362v1`): unit square domain `(0, 1)²` (`modelSquareOpen`), exact minimizer
`u_e(x₁, x₂) = sin(2π x₁) sin(2π x₂)` (`\eqref{eq:uexact}`), forcing `f = 8π² u_e`, weak
solvability and unique minimization `E(u_e) = -π² < 0` on `H¹_0((0, 1)²)`, uniform `2 M²`
triangulation (`modelTriMesh`), collocation/Nitsche parameters (`c = 40`, `α = 40`), and the
`tanh` residual network `ResidualNet 2 64 1` (`1 ≤ blocks.length ≤ 4`).
-/

public section

namespace Papers.arxiv_2409_08362

open PaperLib.FiniteElement.TaylorHood (Vec2 vec2)
open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Unit Square Domain and Exact Model Solution -/

/-- Open unit square `(0, 1)²` as an `Opens Vec2`. -/
def modelSquareOpen : Opens Vec2 :=
  ⟨FiniteElement.TaylorHood.unitSquareOpen, FiniteElement.TaylorHood.isOpen_unitSquareOpen⟩

/-- Coordinate characterization of membership in `modelSquareOpen`. -/
@[simp]
theorem mem_modelSquareOpen_iff (x : Vec2) :
    x ∈ modelSquareOpen ↔ x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1 := by rfl

/-- Closure of `modelSquareOpen` is the closed unit square `[0, 1]²`. -/
@[simp]
theorem closure_modelSquareOpen :
    closure (modelSquareOpen : Set Vec2) = FiniteElement.TaylorHood.unitSquareClosed :=
  FiniteElement.TaylorHood.closure_unitSquareOpen

/-- Frontier of `modelSquareOpen` is `FiniteElement.TaylorHood.unitSquareBoundary`. -/
@[simp]
theorem frontier_modelSquareOpen :
    frontier (modelSquareOpen : Set Vec2) = FiniteElement.TaylorHood.unitSquareBoundary := by rfl

/-- `modelSquareOpen` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_modelSquareOpen : Bornology.IsBounded (modelSquareOpen : Set Vec2) :=
  FiniteElement.TaylorHood.isCompact_unitSquareClosed.isBounded.subset <|
    FiniteElement.TaylorHood.closure_unitSquareOpen ▸ subset_closure

/-- Two-dimensional Lebesgue measure of `modelSquareOpen` equals `1`. -/
@[simp]
theorem volume_modelSquareOpen : (volume : Measure Vec2) (modelSquareOpen : Set Vec2) = 1 :=
  FiniteElement.TaylorHood.volume_unitSquareOpen

/-- Exact minimizer `u_e(x₁, x₂) = sin(2π x₁) sin(2π x₂)` (`\eqref{eq:uexact}`). -/
noncomputable def modelExactFun (x : Vec2) : ℝ :=
  Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1)

/-- Definitional expansion of `modelExactFun`. -/
lemma modelExactFun_def (x : Vec2) :
    modelExactFun x = Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1) := by rfl

/-- Poisson forcing `f(x) = -Δ u_e(x) = 8π² u_e(x)` corresponding to `\eqref{eq:uexact}`. -/
noncomputable def modelForcingFun (x : Vec2) : ℝ := 8 * Real.pi ^ 2 * modelExactFun x

/-- Definitional expansion of `modelForcingFun`. -/
lemma modelForcingFun_def (x : Vec2) :
    modelForcingFun x = 8 * Real.pi ^ 2 * modelExactFun x := by rfl

private def coordProj (i : Fin 2) : Vec2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i

private lemma coordProj_apply (i : Fin 2) (x : Vec2) : coordProj i x = x i := by rfl

/-- `modelExactFun` is `C^∞` on `ℝ²`. -/
theorem contDiff_modelExactFun : ContDiff ℝ ∞ modelExactFun :=
  (contDiff_const.mul (coordProj 0).contDiff).sin.mul
    (contDiff_const.mul (coordProj 1).contDiff).sin

/-- `modelForcingFun` is `C^∞` on `ℝ²`. -/
theorem contDiff_modelForcingFun : ContDiff ℝ ∞ modelForcingFun :=
  contDiff_const.mul contDiff_modelExactFun

/-- `modelExactFun` vanishes identically on `∂((0, 1)²)`. -/
theorem modelExactFun_eq_zero_of_mem_frontier {x : Vec2}
    (hx : x ∈ frontier (modelSquareOpen : Set Vec2)) : modelExactFun x = 0 := by
  rw [frontier_modelSquareOpen, FiniteElement.TaylorHood.unitSquareBoundary_eq_union] at hx
  rcases hx with ((hxBot | hxTop) | hxLeft) | hxRight
  · simp [modelExactFun_def, hxBot.2]
  · simp [modelExactFun_def, hxTop.2, Real.sin_two_pi]
  · simp [modelExactFun_def, hxLeft.1]
  · simp [modelExactFun_def, hxRight.1, Real.sin_two_pi]

/-- Embedding of `modelExactFun` into `W^{1,2}_0((0, 1)²)`. -/
noncomputable def modelExactW1p0 : TauCeti.W1p0 volume modelSquareOpen 2 :=
  ⟨w1pOfContDiff isBounded_modelSquareOpen (contDiff_modelExactFun.of_le (by simp)),
    w1pOfContDiff_mem_w1p0Submodule isBounded_modelSquareOpen
      (contDiff_modelExactFun.of_le (by simp))
      (fun _ hx ↦ modelExactFun_eq_zero_of_mem_frontier hx)⟩

/-- Sobolev value of `modelExactW1p0` agrees a.e. on `(0, 1)²` with `modelExactFun`. -/
@[simp]
theorem value_modelExactW1p0_ae :
    (TauCeti.W1p.value (modelExactW1p0 : TauCeti.W1p volume modelSquareOpen 2) : Vec2 → ℝ) =ᵐ[
      volume.restrict (modelSquareOpen : Set Vec2)] modelExactFun :=
  value_w1pOfContDiff_ae isBounded_modelSquareOpen _

/-- Weak gradient of `modelExactW1p0` agrees a.e. on `(0, 1)²` with `∇ modelExactFun`. -/
@[simp]
theorem gradient_modelExactW1p0_ae :
    (TauCeti.W1p.gradient (modelExactW1p0 : TauCeti.W1p volume modelSquareOpen 2) :
        Vec2 → Vec2) =ᵐ[volume.restrict (modelSquareOpen : Set Vec2)] ∇ modelExactFun :=
  gradient_w1pOfContDiff_ae isBounded_modelSquareOpen _

private lemma memLp_modelForcingFun :
    MemLp modelForcingFun 2 (volume.restrict (modelSquareOpen : Set Vec2)) :=
  ContinuousOn.memLp_restrict_of_subset_isCompact
    (contDiff_modelForcingFun.continuous.continuousOn (s := closure (modelSquareOpen : Set Vec2)))
    isBounded_modelSquareOpen.isCompact_closure modelSquareOpen.isOpen.measurableSet
    subset_closure 2

/-- Forcing `modelForcingFun` embedded as an element of `L²((0, 1)²)`. -/
noncomputable def modelForcingLp : Lp ℝ 2 (volume.restrict (modelSquareOpen : Set Vec2)) :=
  memLp_modelForcingFun.toLp modelForcingFun

/-- Almost everywhere equality between `modelForcingLp` and `modelForcingFun` on `(0, 1)²`. -/
@[simp]
theorem coeFn_modelForcingLp_ae :
    (modelForcingLp : Vec2 → ℝ) =ᵐ[volume.restrict (modelSquareOpen : Set Vec2)]
      modelForcingFun :=
  memLp_modelForcingFun.coeFn_toLp

/-! ### 2. Weak Formulation, Variational Optimality, Nontriviality, and Exact Energy -/

private noncomputable def modelGrad0 (x : Vec2) : ℝ :=
  2 * Real.pi * Real.cos (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1)

private noncomputable def modelGrad1 (x : Vec2) : ℝ :=
  2 * Real.pi * Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1)

private lemma contDiff_modelGrad0 : ContDiff ℝ ∞ modelGrad0 :=
  (contDiff_const.mul (contDiff_const.mul (coordProj 0).contDiff).cos).mul
    (contDiff_const.mul (coordProj 1).contDiff).sin

private lemma contDiff_modelGrad1 : ContDiff ℝ ∞ modelGrad1 :=
  (contDiff_const.mul (contDiff_const.mul (coordProj 0).contDiff).sin).mul
    (contDiff_const.mul (coordProj 1).contDiff).cos

private lemma hasFDerivAt_sin_coord (i : Fin 2) (x : Vec2) :
    HasFDerivAt (fun y : Vec2 ↦ Real.sin (2 * Real.pi * y i))
      ((2 * Real.pi * Real.cos (2 * Real.pi * x i)) • coordProj i) x := by
  have h := (Real.hasDerivAt_sin (2 * Real.pi * x i)).comp_hasFDerivAt x
    ((coordProj i).hasFDerivAt.const_mul (2 * Real.pi))
  refine h.congr_fderiv (by ext v; simp [coordProj_apply]; ring)

private lemma hasFDerivAt_cos_coord (i : Fin 2) (x : Vec2) :
    HasFDerivAt (fun y : Vec2 ↦ Real.cos (2 * Real.pi * y i))
      ((-2 * Real.pi * Real.sin (2 * Real.pi * x i)) • coordProj i) x := by
  have h := (Real.hasDerivAt_cos (2 * Real.pi * x i)).comp_hasFDerivAt x
    ((coordProj i).hasFDerivAt.const_mul (2 * Real.pi))
  refine h.congr_fderiv (by ext v; simp [coordProj_apply]; ring)

private lemma hasFDerivAt_modelExactFun (x : Vec2) :
    HasFDerivAt modelExactFun (modelGrad0 x • coordProj 0 + modelGrad1 x • coordProj 1) x := by
  have h := (hasFDerivAt_sin_coord 0 x).mul (hasFDerivAt_sin_coord 1 x)
  refine h.congr_fderiv ?_
  ext v
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, coordProj_apply,
    modelGrad0, modelGrad1]
  ring

private lemma gradient_modelExactFun (x : Vec2) :
    ∇ modelExactFun x = vec2 (modelGrad0 x) (modelGrad1 x) := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  refine (hasFDerivAt_modelExactFun x).congr_fderiv ?_
  ext v
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, PaperLib.FiniteElement.TaylorHood.inner_eq_coord_sum,
    PaperLib.FiniteElement.TaylorHood.vec2_zero,
    PaperLib.FiniteElement.TaylorHood.vec2_one, coordProj_apply]

private lemma fderiv_modelGrad0_e0 (x : Vec2) :
    fderiv ℝ modelGrad0 x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      -4 * Real.pi ^ 2 * modelExactFun x := by
  have hd := ((hasFDerivAt_cos_coord 0 x).const_mul (2 * Real.pi)).mul (hasFDerivAt_sin_coord 1 x)
  have hfd : fderiv ℝ modelGrad0 x = _ := hd.fderiv
  rw [hfd]; simp [coordProj_apply, modelExactFun_def, EuclideanSpace.single]; ring

private lemma fderiv_modelGrad1_e1 (x : Vec2) :
    fderiv ℝ modelGrad1 x (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      -4 * Real.pi ^ 2 * modelExactFun x := by
  have hd := ((hasFDerivAt_sin_coord 0 x).const_mul (2 * Real.pi)).mul (hasFDerivAt_cos_coord 1 x)
  have hfd : fderiv ℝ modelGrad1 x = _ := hd.fderiv
  rw [hfd]; simp [coordProj_apply, modelExactFun_def, EuclideanSpace.single]; ring

private lemma energyFormH1_modelExactW1p0_testFunction (φ : 𝓓(modelSquareOpen, ℝ)) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
        (modelExactW1p0 : TauCeti.W1p volume modelSquareOpen 2)
        (TauCeti.W1p.ofTestFunctionₗ volume modelSquareOpen 2 φ) =
      ∫ x in (modelSquareOpen : Set Vec2), modelForcingLp x * (φ : Vec2 → ℝ) x := by
  let e₀ : Vec2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : Vec2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hL : TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
      (modelExactW1p0 : TauCeti.W1p volume modelSquareOpen 2)
      (TauCeti.W1p.ofTestFunctionₗ volume modelSquareOpen 2 φ) =
      ∫ x in (modelSquareOpen : Set Vec2),
        (lineDeriv ℝ (φ : Vec2 → ℝ) x e₀ • modelGrad0 x +
         lineDeriv ℝ (φ : Vec2 → ℝ) x e₁ • modelGrad1 x) := by
    rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ,
      gradient_modelExactW1p0_ae] with x hφ hx
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hx, hφ, gradient_modelExactFun,
      PaperLib.FiniteElement.TaylorHood.inner_eq_coord_sum]
    have hl : ∀ i : Fin 2, (∇ (φ : Vec2 → ℝ) x) i =
        lineDeriv ℝ (φ : Vec2 → ℝ) x (EuclideanSpace.single i (1 : ℝ)) := fun i ↦ by
      have hfd := (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
        (v := EuclideanSpace.single i (1 : ℝ))
      rw [hfd, ← _root_.toDual_gradient, InnerProductSpace.toDual_apply_apply,
        EuclideanSpace.inner_single_right]
      simp
    simp only [PaperLib.FiniteElement.TaylorHood.vec2_zero,
      PaperLib.FiniteElement.TaylorHood.vec2_one, smul_eq_mul, hl 0, hl 1]
    ring
  have hint₀ : Integrable (fun x ↦ lineDeriv ℝ (φ : Vec2 → ℝ) x e₀ • modelGrad0 x)
      (volume.restrict (modelSquareOpen : Set Vec2)) :=
    (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
      (contDiff_modelGrad0.continuous.locallyIntegrable.locallyIntegrableOn
        (modelSquareOpen : Set Vec2)) φ e₀).restrict
  have hint₁ : Integrable (fun x ↦ lineDeriv ℝ (φ : Vec2 → ℝ) x e₁ • modelGrad1 x)
      (volume.restrict (modelSquareOpen : Set Vec2)) :=
    (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
      (contDiff_modelGrad1.continuous.locallyIntegrable.locallyIntegrableOn
        (modelSquareOpen : Set Vec2)) φ e₁).restrict
  have hibp0 := ((TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
    (Ω := modelSquareOpen) (contDiff_modelGrad0.of_le (by simp)).contDiffOn).hasWeakLineDerivOn
    e₀).integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hibp1 := ((TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
    (Ω := modelSquareOpen) (contDiff_modelGrad1.of_le (by simp)).contDiffOn).hasWeakLineDerivOn
    e₁).integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hR : ∫ x in (modelSquareOpen : Set Vec2), modelForcingLp x * (φ : Vec2 → ℝ) x =
      -2 * ∫ x, (φ : Vec2 → ℝ) x * (-4 * Real.pi ^ 2 * modelExactFun x) := by
    have hcongr : ∫ x in (modelSquareOpen : Set Vec2), modelForcingLp x * (φ : Vec2 → ℝ) x =
        ∫ x in (modelSquareOpen : Set Vec2),
          (φ : Vec2 → ℝ) x • (8 * Real.pi ^ 2 * modelExactFun x) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_modelForcingLp_ae] with x hx
      rw [hx, modelForcingFun_def, smul_eq_mul, mul_comm]
    rw [hcongr, TauCeti.setIntegral_smul_eq_integral_smul (μ := volume) φ
      (w := fun x ↦ 8 * Real.pi ^ 2 * modelExactFun x)]
    rw [show (fun x ↦ (φ : Vec2 → ℝ) x • (8 * Real.pi ^ 2 * modelExactFun x)) =
        fun x ↦ (-2 : ℝ) * ((φ : Vec2 → ℝ) x * (-4 * Real.pi ^ 2 * modelExactFun x)) from
        funext fun x ↦ by simp only [smul_eq_mul]; ring, integral_const_mul]
  rw [hL, integral_add hint₀ hint₁,
    TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ e₀,
    TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ e₁, hibp0, hibp1, hR]
  dsimp only [e₀, e₁]
  simp only [innerSL_apply_apply, ← InnerProductSpace.toDual_apply_apply, _root_.toDual_gradient,
    fderiv_modelGrad0_e0, fderiv_modelGrad1_e1, smul_eq_mul]
  ring

/-- `modelExactW1p0` is a weak solution of `-Δu = 8π² u_e` with homogeneous Dirichlet boundary
conditions on `(0, 1)²`. -/
theorem isWeakSolutionDirichlet_modelExactW1p0 :
    TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 modelForcingLp modelExactW1p0 := by
  have h1 := TauCeti.PDE.uniformlyEllipticOn_const_one_one (n := Fin 2)
    (modelSquareOpen : Set Vec2)
  have hcoeff := TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := volume) (b := 0) (c := 0)
    (beta := 0) (gamma := 0) h1.upper_nonneg
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _x hx eta xi ↦ h1.upper_bound hx eta xi) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  exact (TauCeti.PDE.isWeakSolutionDirichlet_iff_forall_testFunction hcoeff modelForcingLp
    modelExactW1p0).mpr energyFormH1_modelExactW1p0_testFunction

/-- `modelExactW1p0` minimizes `dirichletEnergy modelForcingLp` over `H¹_0((0, 1)²)`. -/
theorem isMinOn_dirichletEnergy_modelExactW1p0 :
    IsMinOn (dirichletEnergy modelForcingLp)
      (TauCeti.w1p0Submodule volume modelSquareOpen 2 : Set (TauCeti.W1p volume modelSquareOpen 2))
      (modelExactW1p0 : TauCeti.W1p volume modelSquareOpen 2) :=
  (isMinOn_dirichletEnergy_iff_isWeakSolutionDirichlet modelForcingLp modelExactW1p0).mpr
    isWeakSolutionDirichlet_modelExactW1p0

/-- `modelExactW1p0` is the unique minimizer of `dirichletEnergy modelForcingLp` in
`H¹_0((0, 1)²)`. -/
theorem unique_isMinOn_dirichletEnergy_modelSquareOpen {v : TauCeti.W1p0 volume modelSquareOpen 2}
    (hv : IsMinOn (dirichletEnergy modelForcingLp)
      (TauCeti.w1p0Submodule volume modelSquareOpen 2 : Set (TauCeti.W1p volume modelSquareOpen 2))
      (v : TauCeti.W1p volume modelSquareOpen 2)) :
    v = modelExactW1p0 :=
  (existsUnique_isMinOn_dirichletEnergy isBounded_modelSquareOpen modelForcingLp).unique
    hv isMinOn_dirichletEnergy_modelExactW1p0

private lemma integral_sin_two_pi_mul_sq :
    ∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * t) ^ 2 = 1 / 2 := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hsub := intervalIntegral.integral_comp_mul_left
    (a := (0 : ℝ)) (b := 1) (fun s ↦ Real.sin s ^ 2) hpi
  rw [mul_zero, mul_one, integral_sin_sq, Real.sin_zero, Real.sin_two_pi] at hsub
  rw [hsub, smul_eq_mul]; field_simp [hpi]; ring

/-- Exact `L²((0, 1)²)` squared norm of `modelExactFun`: `∫_{(0,1)²} u_e² = 1 / 4`. -/
theorem integral_modelExactFun_sq :
    ∫ x in (modelSquareOpen : Set Vec2), modelExactFun x ^ 2 = 1 / 4 := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  have he_mp : MeasurePreserving e (volume : Measure Vec2) (volume.prod volume) :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hpre : e ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = (modelSquareOpen : Set Vec2) := by
    ext x; simp [e, mem_modelSquareOpen_iff]
  let g : ℝ × ℝ → ℝ := fun p ↦ Real.sin (2 * Real.pi * p.1) ^ 2 * Real.sin (2 * Real.pi * p.2) ^ 2
  have hrew : ∫ x in (modelSquareOpen : Set Vec2), modelExactFun x ^ 2 ∂(volume : Measure Vec2) =
      ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, g p ∂(volume.prod volume) := by
    rw [← hpre]
    calc ∫ x in e ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1), modelExactFun x ^ 2 ∂volume
        = ∫ x in e ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1), g (e x) ∂volume :=
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
            simp [e, g, modelExactFun_def, mul_pow])
      _ = ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, g p ∂(volume.prod volume) :=
          he_mp.setIntegral_preimage_emb e.measurableEmbedding g _
  rw [hrew]; dsimp only [g]
  rw [setIntegral_prod_mul (f := fun t ↦ Real.sin (2 * Real.pi * t) ^ 2)
      (g := fun t ↦ Real.sin (2 * Real.pi * t) ^ 2),
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (zero_le_one' ℝ),
    integral_sin_two_pi_mul_sq]
  norm_num

/-- Exact squared `L²((0, 1)²)` norm of `modelExactW1p0`: `‖u_e‖_{L²}² = 1 / 4`. -/
theorem norm_value_modelExactW1p0_sq :
    ‖TauCeti.W1p.value (modelExactW1p0 : TauCeti.W1p volume modelSquareOpen 2)‖ ^ 2 = 1 / 4 := by
  rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq, ← integral_modelExactFun_sq]
  exact integral_congr_ae (value_modelExactW1p0_ae.mono fun x hx ↦ by dsimp only; rw [hx])

/-- `modelExactW1p0` is a nontrivial element of `H¹_0((0, 1)²)`. -/
theorem modelExactW1p0_ne_zero : modelExactW1p0 ≠ 0 := by
  intro h0
  have hval : TauCeti.W1p.value (modelExactW1p0 : TauCeti.W1p volume modelSquareOpen 2) = 0 := by
    rw [h0, Submodule.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero]
  have hsq := norm_value_modelExactW1p0_sq
  rw [hval, norm_zero, zero_pow two_ne_zero] at hsq; norm_num at hsq

private lemma inner_modelForcingLp_modelExactW1p0 :
    ⟪modelForcingLp, TauCeti.W1p.value (modelExactW1p0 : TauCeti.W1p volume modelSquareOpen 2)⟫_ℝ =
      2 * Real.pi ^ 2 := by
  rw [L2.inner_def]
  have hcongr : ∫ x in (modelSquareOpen : Set Vec2),
      ⟪modelForcingLp x,
        TauCeti.W1p.value (modelExactW1p0 : TauCeti.W1p volume modelSquareOpen 2) x⟫_ℝ =
      ∫ x in (modelSquareOpen : Set Vec2), 8 * Real.pi ^ 2 * modelExactFun x ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_modelForcingLp_ae, value_modelExactW1p0_ae] with x hfx hux
    rw [RCLike.inner_apply, conj_trivial, hfx, hux, modelForcingFun_def]; ring
  rw [hcongr, integral_const_mul, integral_modelExactFun_sq]; ring

/-- Exact squared `L²((0, 1)²)` gradient norm of `modelExactW1p0`: `‖∇ u_e‖_{L²}² = 2π²`. -/
theorem norm_gradient_modelExactW1p0_sq :
    ‖TauCeti.W1p.gradient (modelExactW1p0 : TauCeti.W1p volume modelSquareOpen 2)‖ ^ 2 =
      2 * Real.pi ^ 2 := by
  have hweak :=
    isWeakSolutionDirichlet_modelExactW1p0.energyFormH1_eq_dirichletForcing modelExactW1p0
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq,
    TauCeti.PDE.dirichletForcing_apply, inner_modelForcingLp_modelExactW1p0] at hweak
  exact hweak

/-- Exact optimal Dirichlet energy of `modelExactW1p0`: `E(u_e) = -π²`. -/
theorem dirichletEnergy_modelExactW1p0 :
    dirichletEnergy modelForcingLp (modelExactW1p0 : TauCeti.W1p volume modelSquareOpen 2) =
      -Real.pi ^ 2 := by
  rw [dirichletEnergy_def, norm_gradient_modelExactW1p0_sq, inner_modelForcingLp_modelExactW1p0]
  ring

/-- The exact minimal energy `E(u_e) = -π²` is strictly negative (below `E(0) = 0`). -/
theorem dirichletEnergy_modelExactW1p0_lt_zero :
    dirichletEnergy modelForcingLp (modelExactW1p0 : TauCeti.W1p volume modelSquareOpen 2) < 0 := by
  rw [dirichletEnergy_modelExactW1p0]; linarith [pow_pos Real.pi_pos 2]

/-! ### 3. Uniform Triangulation, Collocation Parameters, and Boundary Penalties -/

/-- Uniform `M × M` triangular mesh of `[0, 1]²` (Section 3, Fig. `\ref{fig:mesh}`). -/
noncomputable def modelTriMesh (M : ℕ) (hM : 0 < M) : Finset (Affine.Triangle ℝ Vec2) :=
  FiniteElement.TaylorHood.uniformTriMesh M hM

/-- Exact triangle count `(modelTriMesh M hM).card = 2 M²`. -/
@[simp]
theorem card_modelTriMesh (M : ℕ) (hM : 0 < M) : (modelTriMesh M hM).card = 2 * M ^ 2 :=
  FiniteElement.TaylorHood.card_uniformTriMesh M hM

/-- `modelTriMesh M hM` is a conforming triangulation of `modelSquareOpen = (0, 1)²`. -/
theorem isConformingTriangulation2D_modelTriMesh (M : ℕ) (hM : 0 < M) :
    PaperLib.FiniteElement.TaylorHood.IsConformingTriangulation2D
      (modelSquareOpen : Set Vec2) (modelTriMesh M hM) :=
  FiniteElement.TaylorHood.isConformingTriangulation2D_uniformTriMesh M hM

/-- Finite set of closed triangle cells of `modelTriMesh M hM`. -/
noncomputable def modelTriCellFinset (M : ℕ) (hM : 0 < M) : Finset (Set Vec2) :=
  FiniteElement.TaylorHood.uniformTriCellFinset M hM

/-- Nonemptiness of `modelTriCellFinset M hM` for `0 < M`. -/
theorem modelTriCellFinset_nonempty (M : ℕ) (hM : 0 < M) : (modelTriCellFinset M hM).Nonempty :=
  FiniteElement.TaylorHood.uniformTriCellFinset_nonempty M hM

/-- Exact mesh diameter `h_M = √2 / M` of `modelTriCellFinset M hM`. -/
theorem meshWidth_modelTriMesh (M : ℕ) (hM : 0 < M) :
    PaperLib.FiniteElement.TaylorHood.meshWidth (modelTriCellFinset M hM)
      (modelTriCellFinset_nonempty M hM) = Real.sqrt 2 / M :=
  FiniteElement.TaylorHood.meshWidth_uniformTriMesh M hM

/-- The uniform mesh width `h_M = √2 / M` converges to `0` as `M → ∞`. -/
theorem tendsto_meshWidth_modelTriMesh :
    Tendsto (fun n : ℕ ↦ PaperLib.FiniteElement.TaylorHood.meshWidth
        (modelTriCellFinset (n + 1) (Nat.succ_pos n))
        (modelTriCellFinset_nonempty (n + 1) (Nat.succ_pos n)))
      atTop (nhds 0) :=
  FiniteElement.TaylorHood.tendsto_meshWidth_uniformTriMesh

/-- Mesh subdivision parameters `M ∈ {20, 40, 60, 80, 100, 120}` used in Section 3. -/
def modelMeshCounts : List ℕ := [20, 40, 60, 80, 100, 120]

/-- Every mesh count `M ∈ modelMeshCounts` is strictly positive. -/
theorem pos_of_mem_modelMeshCounts {M : ℕ} (hM : M ∈ modelMeshCounts) : 0 < M := by
  change M ∈ [20, 40, 60, 80, 100, 120] at hM
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hM; omega

/-- Interior collocation/quadrature sample count `2 M²` in Section 3. -/
def modelInteriorSampleCount (M : ℕ) : ℕ := 2 * M ^ 2

/-- Boundary collocation/quadrature sample count `4 M` in Section 3. -/
def modelBoundarySampleCount (M : ℕ) : ℕ := 4 * M

/-- Total collocation/quadrature sample count `2 M² + 4 M` in Section 3. -/
def modelTotalSampleCount (M : ℕ) : ℕ :=
  modelInteriorSampleCount M + modelBoundarySampleCount M

/-- Explicit polynomial formula `2 M² + 4 M` for `modelTotalSampleCount`. -/
theorem modelTotalSampleCount_eq (M : ℕ) : modelTotalSampleCount M = 2 * M ^ 2 + 4 * M := by rfl

/-- Section 3 Fig. 3 check: at `M = 80`, total points equal `13120`. -/
theorem modelTotalSampleCount_80 : modelTotalSampleCount 80 = 13120 := by
  norm_num [modelTotalSampleCount_eq]

/-- Weak boundary penalty parameter `c = 40` in Monte-Carlo collocation (`\eqref{bcs_penalty}`). -/
def modelMCPenaltyParam : ℝ := 40

/-- Nitsche weak boundary penalty parameter `α = 40` in Section 3 quadrature/FE training. -/
def modelNitscheParam : ℝ := 40

/-- Monte-Carlo boundary penalty `\frac{c}{N} \sum_{i=1}^N |u(x_i)|^2` (`\eqref{bcs_penalty}`). -/
noncomputable def mcBoundaryPenalty {N : ℕ} (bdryPts : Fin N → Vec2) (c : ℝ)
    (u : Vec2 → ℝ) : ℝ :=
  (c / N) * ∑ i : Fin N, (u (bdryPts i)) ^ 2

/-- Definitional expansion of `mcBoundaryPenalty`. -/
lemma mcBoundaryPenalty_def {N : ℕ} (bdryPts : Fin N → Vec2) (c : ℝ) (u : Vec2 → ℝ) :
    mcBoundaryPenalty bdryPts c u = (c / N) * ∑ i : Fin N, (u (bdryPts i)) ^ 2 := by rfl

/-- Nonnegativity of `mcBoundaryPenalty` whenever `0 ≤ c`. -/
theorem mcBoundaryPenalty_nonneg {N : ℕ} (bdryPts : Fin N → Vec2) {c : ℝ} (hc : 0 ≤ c)
    (u : Vec2 → ℝ) : 0 ≤ mcBoundaryPenalty bdryPts c u :=
  mul_nonneg (div_nonneg hc (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- At `c = modelMCPenaltyParam = 40`, the Monte-Carlo boundary penalty is nonnegative. -/
theorem mcBoundaryPenalty_modelMCPenaltyParam_nonneg {N : ℕ} (bdryPts : Fin N → Vec2)
    (u : Vec2 → ℝ) : 0 ≤ mcBoundaryPenalty bdryPts modelMCPenaltyParam u :=
  mcBoundaryPenalty_nonneg bdryPts (by unfold modelMCPenaltyParam; norm_num) u

/-- On `∂((0, 1)²)`, the Monte-Carlo boundary penalty of `modelExactFun` vanishes. -/
theorem mcBoundaryPenalty_modelExactFun_eq_zero {N : ℕ} (bdryPts : Fin N → Vec2)
    (hbdry : ∀ i : Fin N, bdryPts i ∈ frontier (modelSquareOpen : Set Vec2)) (c : ℝ) :
    mcBoundaryPenalty bdryPts c modelExactFun = 0 := by
  rw [mcBoundaryPenalty_def, Finset.sum_eq_zero (fun i _ ↦ by
    rw [modelExactFun_eq_zero_of_mem_frontier (hbdry i), zero_pow two_ne_zero]), mul_zero]

/-- Monte-Carlo Deep Ritz energy with Section 3 weak boundary penalty `\eqref{bcs_penalty}`. -/
noncomputable def mcPenalizedDeepRitzEnergy {ΩProb : Type*} (X : ℕ → ΩProb → Vec2) (sample : ΩProb)
    (NInt : ℕ) {NBdry : ℕ} (bdryPts : Fin NBdry → Vec2) (c : ℝ) (f g : Vec2 → ℝ) : ℝ :=
  mcDeepRitzEnergy X sample NInt f g + mcBoundaryPenalty bdryPts c g

/-- The weak boundary penalty adds a nonnegative term when `0 ≤ c` (e.g., `c = 40`). -/
theorem mcDeepRitzEnergy_le_mcPenalizedDeepRitzEnergy {ΩProb : Type*} (X : ℕ → ΩProb → Vec2)
    (sample : ΩProb) (NInt : ℕ) {NBdry : ℕ} (bdryPts : Fin NBdry → Vec2) {c : ℝ} (hc : 0 ≤ c)
    (f g : Vec2 → ℝ) :
    mcDeepRitzEnergy X sample NInt f g ≤
      mcPenalizedDeepRitzEnergy X sample NInt bdryPts c f g :=
  le_add_of_nonneg_right (mcBoundaryPenalty_nonneg bdryPts hc g)

/-- Nonnegativity of the Section 3 Nitsche boundary penalty (`α = modelNitscheParam = 40`). -/
theorem nitscheBoundaryPenalty_modelNitscheParam_nonneg (bdryEdges : Finset (Set Vec2))
    (hdiam : ∀ e ∈ bdryEdges, 0 < Metric.diam e) (g₀ u : Vec2 → ℝ) :
    0 ≤ nitscheBoundaryPenalty bdryEdges modelNitscheParam g₀ u :=
  nitscheBoundaryPenalty_nonneg bdryEdges (by unfold modelNitscheParam; norm_num) hdiam g₀ u

/-! ### 4. Section 3 Smooth `tanh` Residual Neural Network Architecture -/

/-- Section 3 admissibility predicate on `ResidualNet 2 64 1`: `1 ≤ blocks.length ≤ 4`. -/
def IsModelResNet (R : ResidualNet 2 64 1) : Prop := 1 ≤ R.blocks.length ∧ R.blocks.length ≤ 4

/-- Characterization of `IsModelResNet`. -/
lemma isModelResNet_iff (R : ResidualNet 2 64 1) :
    IsModelResNet R ↔ 1 ≤ R.blocks.length ∧ R.blocks.length ≤ 4 := Iff.rfl

/-- Scalar `Real.tanh`-activated realization `C_L : ℝ² → ℝ` of a Section 3 ResNet. -/
noncomputable def modelResNetFun (R : ResidualNet 2 64 1) : Vec2 → ℝ :=
  R.realizeEuclidScalar Real.tanh

/-- Every Section 3 `Real.tanh` ResNet defines a `C^∞` function on `ℝ²`. -/
theorem contDiff_modelResNetFun (R : ResidualNet 2 64 1) : ContDiff ℝ ∞ (modelResNetFun R) :=
  R.contDiff_realizeEuclidScalar_tanh

/-- Sobolev `W^{1,2}((0, 1)²)` embedding of a Section 3 `Real.tanh` ResNet via `w1pOfContDiff`. -/
noncomputable def modelResNetW1p (R : ResidualNet 2 64 1) : TauCeti.W1p volume modelSquareOpen 2 :=
  w1pOfContDiff isBounded_modelSquareOpen ((contDiff_modelResNetFun R).of_le (by simp))

/-- Almost everywhere agreement of `TauCeti.W1p.value (modelResNetW1p R)` and `modelResNetFun R`. -/
@[simp]
theorem value_modelResNetW1p_ae (R : ResidualNet 2 64 1) :
    (TauCeti.W1p.value (modelResNetW1p R) : Vec2 → ℝ) =ᵐ[
      volume.restrict (modelSquareOpen : Set Vec2)] modelResNetFun R :=
  value_w1pOfContDiff_ae isBounded_modelSquareOpen _

/-- Almost everywhere agreement of `TauCeti.W1p.gradient (modelResNetW1p R)` and
`∇ (modelResNetFun R)`. -/
@[simp]
theorem gradient_modelResNetW1p_ae (R : ResidualNet 2 64 1) :
    (TauCeti.W1p.gradient (modelResNetW1p R) : Vec2 → Vec2) =ᵐ[
      volume.restrict (modelSquareOpen : Set Vec2)] ∇ (modelResNetFun R) :=
  gradient_w1pOfContDiff_ae isBounded_modelSquareOpen _

/-- Exact scalar parameter count `2 * width * (width + 1)` of a residual block. -/
theorem paramCount_residualBlock (width : ℕ) (B : ResidualBlock width) :
    B.paramCount = 2 * width * (width + 1) := by
  rw [ResidualBlock.paramCount_def, NeuralNetwork.AffineLayer.paramCount_eq,
    NeuralNetwork.AffineLayer.paramCount_eq]; ring

/-- Exact scalar parameter count of a general `ResidualNet inDim width outDim`. -/
theorem paramCount_residualNet (inDim width outDim : ℕ) (R : ResidualNet inDim width outDim) :
    R.paramCount =
      width * (inDim + 1) + 2 * width * (width + 1) * R.blocks.length + outDim * (width + 1) := by
  rw [ResidualNet.paramCount_def, NeuralNetwork.AffineLayer.paramCount_eq,
    NeuralNetwork.AffineLayer.paramCount_eq]
  have hsum : (R.blocks.map ResidualBlock.paramCount).sum =
      2 * width * (width + 1) * R.blocks.length := by
    induction R.blocks with
    | nil => simp
    | cons B bs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, paramCount_residualBlock]
      rw [ih]; ring
  rw [hsum]

/-- Parameter count `8320 * m + 257` for any `R : ResidualNet 2 64 1` with `m` blocks. -/
theorem paramCount_modelResNet (R : ResidualNet 2 64 1) :
    R.paramCount = 8320 * R.blocks.length + 257 := by rw [paramCount_residualNet]; ring

/-- Exact parameter count bounds `8577 ≤ R.paramCount ≤ 33537` when `IsModelResNet R`. -/
theorem paramCount_bounds_of_isModelResNet {R : ResidualNet 2 64 1} (hR : IsModelResNet R) :
    8577 ≤ R.paramCount ∧ R.paramCount ≤ 33537 := by
  rw [isModelResNet_iff] at hR; rw [paramCount_modelResNet]; omega

/-- Concrete `m`-block `ResidualNet 2 64 1` witness with zero weights and biases. -/
def mkZeroModelResNet (m : ℕ) : ResidualNet 2 64 1 where
  inputLayer := ⟨0, 0⟩
  blocks := List.replicate m ⟨⟨0, 0⟩, ⟨0, 0⟩⟩
  outputLayer := ⟨0, 0⟩

/-- Non-vacuity witness: for every `1 ≤ m ≤ 4`, an admissible `m`-block Section 3 ResNet exists
with parameter count `8320 * m + 257`. -/
theorem exists_isModelResNet_of_length {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4) :
    ∃ R : ResidualNet 2 64 1,
      IsModelResNet R ∧ R.blocks.length = m ∧ R.paramCount = 8320 * m + 257 := by
  refine ⟨mkZeroModelResNet m, ?_, ?_, ?_⟩
  · simp [IsModelResNet, mkZeroModelResNet, hm1, hm4]
  · simp [mkZeroModelResNet]
  · rw [paramCount_modelResNet]; simp [mkZeroModelResNet]

end Papers.arxiv_2409_08362
