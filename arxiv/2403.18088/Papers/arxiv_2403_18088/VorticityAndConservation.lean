module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syver Døving Agdestein, Benjamin Sanderse,
   "Discretize first, filter next: learning divergence-consistent closure models for large-eddy
   simulation", arXiv:2403.18088, https://arxiv.org/abs/2403.18088, DOI:
   https://doi.org/10.1016/j.jcp.2024.113577. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2403_18088.ClosureModels
public import Papers.arxiv_2403_18088.ContinuousNavierStokes
public import Papers.arxiv_2403_18088.PressureProjection
public import Papers.arxiv_2403_18088.StaggeredCNN

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Vorticity Diagnostics, Integral Momentum Conservation, and Receptive-Field Errata

This module bridges the continuous incompressible Navier–Stokes formulation to
`TauCeti.PDE.IsClassicalNavierStokesOn`, proves the rectangular control-volume integral momentum
balance (`\eqref{eq:momentum_integral}`), formalizes the 2D discrete curl and 3D $\lambda_2$
vortex-core criterion (together with an explicit divergence-free counterexample to absolute-value
eigenvalue ordering), and constructs an explicit receptive-field counterexample showing that the
Table 4 five-layer CNN closure has genuine stencil radius `11` rather than `8`, all under
standard Lean axioms from Syver Døving Agdestein and Benjamin Sanderse, *Discretize first, filter
next: learning divergence-consistent closure models for large-eddy simulation*
(`arXiv:2403.18088v2`).

## Main declarations

- **Bridge to `TauCeti.PDE.IsClassicalNavierStokesOn`**:
  `contDiv_eq_pointwiseDiv`, `contGrad_eq_gradient`, `contConvectiveDiv_eq_directionalConvection`,
  `contLaplacianVec_eq_laplacian`, `isContNavierStokesSolution_iff_isClassicalNavierStokesOn`,
  `isClassicalNavierStokesOn_decayingShearVel2D`.
- **Rectangular control-volume integral momentum balance**:
  `rectBoxAvg2D`, `rectMomentumFlux2D`, `hasDerivAt_rectBoxAvg2D_momentum_integral`,
  `hasDerivAt_rectBoxAvg2D_decayingShearVel2D`.
- **2D discrete curl and 3D $\lambda_2$ vortex-core criterion**:
  `discCurl2D`, `discCurl2D_gradOp_eq_zero`, `discCurl2D_chorinProj_eq`,
  `contSpinTensor`, `contSpinTensor_transpose`, `contStrainTensor_add_contSpinTensor`,
  `contStrainSqAddSpinSq_isHermitian`, `lambda2CriterionValue`, `IsLambda2VortexCore`,
  `isLambda2VortexCore_rigidRotation3D`, `not_isLambda2VortexCore_pureStrain3D`,
  `not_isLambda2VortexCore_absOrder_mismatch`.
- **Table 4 CNN receptive-field counterexample**:
  `not_dependsWithinRadius_eight_table4ConvNet`, `not_dependsWithinRadius_ten_table4ConvNet`.

## Source correspondence

- `main.tex` (`arXiv:2403.18088v2`):
  - Section 2.1 (`\label{eq:mass_continuous}`, `\label{eq:momentum_continuous}`):
    `isContNavierStokesSolution_iff_isClassicalNavierStokesOn`.
  - Section 5.1.2 (`\label{fig:priorfields_2D}`, `\label{fig:priorfields_3D}`):
    `discCurl2D`, `contSpinTensor`, `lambda2CriterionValue`, `IsLambda2VortexCore`.
  - Appendix A (`\label{eq:momentum_integral}`):
    `rectBoxAvg2D`, `rectMomentumFlux2D`, `hasDerivAt_rectBoxAvg2D_momentum_integral`.
  - Appendix B.3 (`\label{tab:cnn}`):
    `not_dependsWithinRadius_eight_table4ConvNet`, `not_dependsWithinRadius_ten_table4ConvNet`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_18088

open scoped BigOperators Gradient Matrix Topology

private abbrev euclidProj {d : ℕ} (α : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) α

/-! ### Section 2.1: Bridge to `TauCeti.PDE.IsClassicalNavierStokesOn` -/

section NavierStokesBridge

private lemma spatialPartial_comp_eq_fderiv_apply {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (α β : Fin d) :
    spatialPartial β (fun y ↦ u y α) x = (fderiv ℝ u x (EuclideanSpace.single β 1)) α := by
  have hcomp : fderiv ℝ (fun y ↦ u y α) x = (euclidProj α).comp (fderiv ℝ u x) :=
    ((euclidProj α).hasFDerivAt.comp x hu.hasFDerivAt).fderiv
  rw [spatialPartial_def, hcomp, ContinuousLinearMap.comp_apply]; rfl

/-- Componentwise divergence `contDiv u x` agrees with `TauCeti.PDE.pointwiseDiv u x` whenever
$u$ is Fréchet differentiable at $x$. -/
theorem contDiv_eq_pointwiseDiv {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    contDiv u x = TauCeti.PDE.pointwiseDiv u x := by
  rw [contDiv_def, TauCeti.PDE.pointwiseDiv_apply,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [spatialPartial_comp_eq_fderiv_apply hu α α, EuclideanSpace.basisFun_inner,
    EuclideanSpace.basisFun_apply]; rfl

/-- Componentwise pressure gradient `contGrad p x` agrees with `gradient p x` whenever $p$ is
Fréchet differentiable at $x$. -/
theorem contGrad_eq_gradient {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hp : DifferentiableAt ℝ p x) :
    contGrad p x = gradient p x := by
  ext α
  rw [contGrad_apply, spatialPartial_def, hp.hasGradientAt.fderiv_apply,
    ← EuclideanSpace.basisFun_apply (ι := Fin d) (𝕜 := ℝ) α, real_inner_comm,
    EuclideanSpace.basisFun_inner]

/-- For a differentiable, divergence-free field $u$ at $x$, the divergence-form convective term
`contConvectiveDiv u x` agrees with `TauCeti.PDE.directionalConvection u u x`. -/
theorem contConvectiveDiv_eq_directionalConvection {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (hdiv : contDiv u x = 0) :
    contConvectiveDiv u x = TauCeti.PDE.directionalConvection u u x := by
  ext α
  rw [contConvectiveDiv_eq_advective_of_contDiv_eq_zero hu hdiv α,
    TauCeti.PDE.directionalConvection_apply]
  have hrep : u x = ∑ β : Fin d, (u x β) • EuclideanSpace.single β (1 : ℝ) := by
    have hs := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (u x)
    simp_rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at hs
    exact hs.symm
  change (∑ β : Fin d, u x β * spatialPartial β (fun y ↦ u y α) x) =
    euclidProj α (fderiv ℝ u x (u x))
  conv_rhs => rw [hrep]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, spatialPartial_comp_eq_fderiv_apply hu α β]; rfl

/-- Componentwise vector Laplacian `contLaplacianVec u x` agrees with `Laplacian.laplacian u x`
whenever $u$ is $C^2$ at $x$. -/
theorem contLaplacianVec_eq_laplacian {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    contLaplacianVec u x = Laplacian.laplacian u x := by
  have hDf : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdiff_near : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
    hu.eventually_differentiableAt (by norm_num)
  have hlap := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hDf
  ext α
  change contLaplacianVec u x α = euclidProj α (Laplacian.laplacian u x)
  rw [contLaplacianVec_apply, hlap, map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply]
  have hev : spatialPartial β (fun y ↦ u y α) =ᶠ[𝓝 x]
      fun y ↦ (euclidProj α) (fderiv ℝ u y (EuclideanSpace.single β 1)) := by
    filter_upwards [hdiff_near] with y hy; exact spatialPartial_comp_eq_fderiv_apply hy α β
  rw [spatialPartial_def, hev.fderiv_eq]
  have happly_diff : DifferentiableAt ℝ
      (fun y ↦ fderiv ℝ u y (EuclideanSpace.single β (1 : ℝ))) x :=
    hDf.clm_apply (differentiableAt_const _)
  have hcomp : fderiv ℝ (fun y ↦ (euclidProj α) (fderiv ℝ u y (EuclideanSpace.single β 1))) x =
      (euclidProj α).comp (fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single β 1)) x) :=
    ((euclidProj α).hasFDerivAt.comp x happly_diff.hasFDerivAt).fderiv
  rw [hcomp, ContinuousLinearMap.comp_apply]

/-- Exact equivalence between `IsContNavierStokesSolution` on $\mathbb{R}^d$ and
`TauCeti.PDE.IsClassicalNavierStokesOn` on $\mathbb{R} \times \mathbb{R}^d$. -/
theorem isContNavierStokesSolution_iff_isClassicalNavierStokesOn {d : ℕ} (ν : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsContNavierStokesSolution ν f u p ↔
      TauCeti.PDE.IsClassicalNavierStokesOn ν (fun q ↦ f q.2) Set.univ Set.univ
        (Function.uncurry u) (Function.uncurry p) := by
  rw [isContNavierStokesSolution_iff, TauCeti.PDE.isClassicalNavierStokesOn_iff]
  dsimp only [Function.uncurry]
  constructor
  · rintro ⟨hut, hu_cd, hp_diff, hdiv, hmom⟩ t _
    have hu_diff : Differentiable ℝ (u t) := (hu_cd t).differentiable (by norm_num)
    refine ⟨(hu_cd t).contDiffOn, ⟨hu_diff.differentiableOn, fun x _ ↦ ?_⟩,
      (hp_diff t).differentiableOn, fun x _ ↦ ⟨hut x t, ?_⟩⟩
    · rw [← contDiv_eq_pointwiseDiv (hu_diff x)]; exact hdiv t x
    · have hdt : ∀ α : Fin d, (deriv (fun s ↦ u s x) t) α = deriv (fun s ↦ u s x α) t := fun α ↦
        (((euclidProj α).hasFDerivAt.comp_hasDerivAt t (hut x t).hasDerivAt).deriv).symm
      ext α; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hdt α, ← contConvectiveDiv_eq_directionalConvection (hu_diff x) (hdiv t x),
        ← contLaplacianVec_eq_laplacian ((hu_cd t).contDiffAt),
        ← contGrad_eq_gradient (hp_diff t x)]
      linarith [hmom t x α]
  · intro h
    refine ⟨fun x t ↦ (h t trivial).2.2.2 x trivial |>.1,
      fun t ↦ contDiffOn_univ.mp (h t trivial).1,
      fun t ↦ differentiableOn_univ.mp (h t trivial).2.2.1, fun t x ↦ ?_, fun t x α ↦ ?_⟩
    · have hu_diff : DifferentiableAt ℝ (u t) x :=
        (contDiffOn_univ.mp (h t trivial).1).differentiable (by norm_num) x
      rw [contDiv_eq_pointwiseDiv hu_diff]; exact (h t trivial).2.1.pointwiseDiv_eq_zero trivial
    · have hu_cd : ContDiff ℝ 2 (u t) := contDiffOn_univ.mp (h t trivial).1
      have hu_diff : DifferentiableAt ℝ (u t) x := (hu_cd.differentiable (by norm_num)) x
      have hp_diff : DifferentiableAt ℝ (p t) x := (differentiableOn_univ.mp (h t trivial).2.2.1) x
      have hdiv_pt : contDiv (u t) x = 0 := by
        rw [contDiv_eq_pointwiseDiv hu_diff]; exact (h t trivial).2.1.pointwiseDiv_eq_zero trivial
      obtain ⟨hut_tx, hmom_tx⟩ := (h t trivial).2.2.2 x trivial
      have hdt : (deriv (fun s ↦ u s x) t) α = deriv (fun s ↦ u s x α) t :=
        (((euclidProj α).hasFDerivAt.comp_hasDerivAt t hut_tx.hasDerivAt).deriv).symm
      have hm := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v α) hmom_tx
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hm
      rw [hdt, ← contConvectiveDiv_eq_directionalConvection hu_diff hdiv_pt,
        ← contLaplacianVec_eq_laplacian (hu_cd.contDiffAt), ← contGrad_eq_gradient hp_diff] at hm
      linarith

/-- The viscous decaying sinusoidal shear flow `decayingShearVel2D ν` solves
`TauCeti.PDE.IsClassicalNavierStokesOn` with zero forcing and zero pressure. -/
theorem isClassicalNavierStokesOn_decayingShearVel2D (ν : ℝ) :
    TauCeti.PDE.IsClassicalNavierStokesOn ν 0 Set.univ Set.univ
      (Function.uncurry (decayingShearVel2D ν)) 0 :=
  (isContNavierStokesSolution_iff_isClassicalNavierStokesOn ν 0
    (decayingShearVel2D ν) 0).mp (isContNavierStokesSolution_decayingShearVel2D ν)

end NavierStokesBridge

/-! ### Appendix A: Rectangular Control-Volume Integral Momentum Balance -/

section IntegralMomentumBalance

private def vec2 (r s : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r, s]
private lemma vec2_eq_smul_add (r s : ℝ) :
    vec2 r s = r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by ext i; fin_cases i <;> simp [vec2]
private lemma continuous_vec2 : Continuous (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) := by
  simp_rw [vec2_eq_smul_add]
  exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
private lemma hasDerivAt_vec2_fst (x y : ℝ) :
    HasDerivAt (fun r : ℝ ↦ vec2 r y) (EuclideanSpace.single (0 : Fin 2) 1) x := by
  simp_rw [vec2_eq_smul_add]; simpa using ((hasDerivAt_id x).smul_const
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
    (y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
private lemma hasDerivAt_vec2_snd (x y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ vec2 x s) (EuclideanSpace.single (1 : Fin 2) 1) y := by
  simp_rw [vec2_eq_smul_add]; simpa using ((hasDerivAt_id y).smul_const
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
    (x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

/-- Rectangular control-volume average $|\mathcal{O}|^{-1} \int_{\mathcal{O}} \varphi \,
\mathrm{d}\Omega$ over $\mathcal{O} = [a_1, b_1] \times [a_2, b_2]$. -/
def rectBoxAvg2D (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (a₁ b₁ a₂ b₂ : ℝ) : ℝ :=
  ((b₁ - a₁) * (b₂ - a₂))⁻¹ * ∫ x in a₁..b₁, ∫ y in a₂..b₂, φ (WithLp.toLp 2 ![x, y])

lemma rectBoxAvg2D_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (a₁ b₁ a₂ b₂ : ℝ) :
    rectBoxAvg2D φ a₁ b₁ a₂ b₂ =
      ((b₁ - a₁) * (b₂ - a₂))⁻¹ * ∫ x in a₁..b₁, ∫ y in a₂..b₂, φ (WithLp.toLp 2 ![x, y]) := rfl

/-- Boundary momentum flux
$\int_{\partial \mathcal{O}} ((-u u^\mathsf{T} - p I + \nu \nabla u) \cdot n)^\alpha \,
\mathrm{d}\Gamma$ across the boundary of $\mathcal{O} = [a_1, b_1] \times [a_2, b_2]$. -/
def rectMomentumFlux2D (ν : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) → ℝ) (a₁ b₁ a₂ b₂ : ℝ) (α : Fin 2) : ℝ :=
  let G : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun β z ↦
    -u z α * u z β - (if α = β then p z else 0) +
      ν * spatialPartial β (fun w ↦ u w α) z
  (∫ y in a₂..b₂, (G 0 (WithLp.toLp 2 ![b₁, y]) - G 0 (WithLp.toLp 2 ![a₁, y]))) +
    (∫ x in a₁..b₁, (G 1 (WithLp.toLp 2 ![x, b₂]) - G 1 (WithLp.toLp 2 ![x, a₂])))

lemma rectMomentumFlux2D_def (ν : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) → ℝ) (a₁ b₁ a₂ b₂ : ℝ) (α : Fin 2) :
    rectMomentumFlux2D ν u p a₁ b₁ a₂ b₂ α =
      (∫ y in a₂..b₂,
        ((-u (WithLp.toLp 2 ![b₁, y]) α * u (WithLp.toLp 2 ![b₁, y]) 0 -
            (if α = 0 then p (WithLp.toLp 2 ![b₁, y]) else 0) +
            ν * spatialPartial 0 (fun w ↦ u w α) (WithLp.toLp 2 ![b₁, y])) -
          (-u (WithLp.toLp 2 ![a₁, y]) α * u (WithLp.toLp 2 ![a₁, y]) 0 -
            (if α = 0 then p (WithLp.toLp 2 ![a₁, y]) else 0) +
            ν * spatialPartial 0 (fun w ↦ u w α) (WithLp.toLp 2 ![a₁, y])))) +
      (∫ x in a₁..b₁,
        ((-u (WithLp.toLp 2 ![x, b₂]) α * u (WithLp.toLp 2 ![x, b₂]) 1 -
            (if α = 1 then p (WithLp.toLp 2 ![x, b₂]) else 0) +
            ν * spatialPartial 1 (fun w ↦ u w α) (WithLp.toLp 2 ![x, b₂])) -
          (-u (WithLp.toLp 2 ![x, a₂]) α * u (WithLp.toLp 2 ![x, a₂]) 1 -
            (if α = 1 then p (WithLp.toLp 2 ![x, a₂]) else 0) +
            ν * spatialPartial 1 (fun w ↦ u w α) (WithLp.toLp 2 ![x, a₂])))) := rfl

private lemma hasDerivAt_double_intervalIntegral {u ut : ℝ → ℝ → ℝ → ℝ}
    {a₁ b₁ a₂ b₂ t : ℝ} (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂)
    (hu_cont : ∀ s, Continuous (Function.uncurry (u s)))
    (hut_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ ut q.1 q.2.1 q.2.2))
    (hderiv : ∀ s x y, HasDerivAt (fun r ↦ u r x y) (ut s x y) s) :
    HasDerivAt (fun s ↦ ∫ x in a₁..b₁, ∫ y in a₂..b₂, u s x y)
      (∫ x in a₁..b₁, ∫ y in a₂..b₂, ut t x y) t := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_Icc.prod
    isCompact_Icc)).exists_bound_of_continuousOn
    (hut_cont.continuousOn (s := Set.Icc (t - 1) (t + 1) ×ˢ (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)))
  let F : ℝ → ℝ → ℝ := fun s x ↦ ∫ y in a₂..b₂, u s x y
  let F' : ℝ → ℝ → ℝ := fun s x ↦ ∫ y in a₂..b₂, ut s x y
  have hF_cont : ∀ s, Continuous (F s) := fun s ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hu_cont s) a₂ b₂
  have hF'_cont : ∀ s, Continuous (F' s) := fun s ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := ut s)
      (hut_cont.comp (continuous_const.prodMk continuous_id)) a₂ b₂
  have hinner : ∀ x ∈ Set.Icc a₁ b₁, ∀ s ∈ Set.Ioo (t - 1) (t + 1),
      HasDerivAt (fun r ↦ F r x) (F' s x) s := fun x hx s hs ↦ by
    have hm_meas : ∀ᶠ r in 𝓝 s, MeasureTheory.AEStronglyMeasurable (fun y ↦ u r x y)
        (MeasureTheory.volume.restrict (Set.Ioc a₂ b₂)) := Filter.Eventually.of_forall fun r ↦
      ((hu_cont r).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have h_int : MeasureTheory.Integrable (fun y ↦ u s x y)
        (MeasureTheory.volume.restrict (Set.Ioc a₂ b₂)) :=
      (((hu_cont s).comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have hm'_meas : MeasureTheory.AEStronglyMeasurable (fun y ↦ ut s x y)
        (MeasureTheory.volume.restrict (Set.Ioc a₂ b₂)) := (hut_cont.comp (continuous_const.prodMk
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    have h_bnd : ∀ᵐ y ∂(MeasureTheory.volume.restrict (Set.Ioc a₂ b₂)),
        ∀ r ∈ Set.Ioo (t - 1) (t + 1), ‖ut r x y‖ ≤ M := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with y hy r hr
      exact hM (r, x, y) ⟨⟨hr.1.le, hr.2.le⟩, hx, ⟨hy.1.le, hy.2⟩⟩
    have h_bnd_int : MeasureTheory.Integrable (fun _ : ℝ ↦ M)
        (MeasureTheory.volume.restrict (Set.Ioc a₂ b₂)) :=
      MeasureTheory.integrableOn_const (by simp)
    have h_diff_in : ∀ᵐ y ∂(MeasureTheory.volume.restrict (Set.Ioc a₂ b₂)),
        ∀ r ∈ Set.Ioo (t - 1) (t + 1), HasDerivAt (fun q ↦ u q x y) (ut r x y) r :=
      Filter.Eventually.of_forall fun y r _ ↦ hderiv r x y
    have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds hs)
      hm_meas h_int hm'_meas h_bnd h_bnd_int h_diff_in).2
    simpa only [F, F', ← intervalIntegral.integral_of_le ha₂.le] using key
  have houter_bnd : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc a₁ b₁)),
      ∀ r ∈ Set.Ioo (t - 1) (t + 1), ‖F' r x‖ ≤ M * |b₂ - a₂| := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx r hr
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
    have hy' : y ∈ Set.uIcc a₂ b₂ := Set.uIoc_subset_uIcc hy
    rw [Set.uIcc_of_le ha₂.le] at hy'
    exact hM (r, x, y) ⟨⟨hr.1.le, hr.2.le⟩, ⟨hx.1.le, hx.2⟩, hy'⟩
  have houter_bnd_int : MeasureTheory.Integrable (fun _ : ℝ ↦ M * |b₂ - a₂|)
      (MeasureTheory.volume.restrict (Set.Ioc a₁ b₁)) := MeasureTheory.integrableOn_const (by simp)
  have houter_diff : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc a₁ b₁)),
      ∀ r ∈ Set.Ioo (t - 1) (t + 1), HasDerivAt (fun q ↦ F q x) (F' r x) r := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx r hr
    exact hinner x ⟨hx.1.le, hx.2⟩ r hr
  have key_out := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    (Filter.Eventually.of_forall fun r ↦ (hF_cont r).aestronglyMeasurable)
    (((hF_cont t).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self)
    (hF'_cont t).aestronglyMeasurable houter_bnd houter_bnd_int houter_diff).2
  simpa only [F, F', ← intervalIntegral.integral_of_le ha₁.le] using key_out

private lemma contDiff_spatialPartial {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (β : Fin d) : ContDiff ℝ 1 (spatialPartial β φ) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single β (1 : ℝ))).contDiff.comp
    (hφ.fderiv_right (m := 1) (by norm_num))

/-- Appendix A integral momentum balance (`\eqref{eq:momentum_integral}`): for any classical
solution `(u, p)` of the incompressible Navier–Stokes system with spatially $C^1$ pressure,
continuous forcing $f$, and jointly continuous time derivative $\partial_t u$, the time
derivative of the box average of $u^\alpha$ on $\mathcal{O} = [a_1, b_1] \times [a_2, b_2]$ equals
the normalized boundary momentum flux plus the box average of the body force $f^\alpha$. -/
theorem hasDerivAt_rectBoxAvg2D_momentum_integral {ν : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hns : IsContNavierStokesSolution ν f u p)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂)
    (hp : ∀ s, ContDiff ℝ 1 (p s)) (hf : Continuous f) (α : Fin 2)
    (hut : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      deriv (fun r ↦ u r q.2 α) q.1)) (t : ℝ) :
    HasDerivAt (fun s ↦ rectBoxAvg2D (fun z ↦ u s z α) a₁ b₁ a₂ b₂)
      (rectMomentumFlux2D ν (u t) (p t) a₁ b₁ a₂ b₂ α / ((b₁ - a₁) * (b₂ - a₂)) +
        rectBoxAvg2D (fun z ↦ f z α) a₁ b₁ a₂ b₂) t := by
  rcases hns with ⟨hu_t, hu_x, -, -, hmom⟩
  have hderiv_t : HasDerivAt (fun s ↦ ∫ x in a₁..b₁, ∫ y in a₂..b₂, u s (vec2 x y) α)
      (∫ x in a₁..b₁, ∫ y in a₂..b₂, deriv (fun r ↦ u r (vec2 x y) α) t) t :=
    hasDerivAt_double_intervalIntegral (u := fun s x y ↦ u s (vec2 x y) α)
      (ut := fun s x y ↦ deriv (fun r ↦ u r (vec2 x y) α) s) ha₁ ha₂
      (fun s ↦ ((euclidProj α).continuous.comp (hu_x s).continuous).comp continuous_vec2)
      (hut.comp (continuous_fst.prodMk (continuous_vec2.comp continuous_snd)))
      (fun s x y ↦ ((euclidProj α).differentiableAt.comp s (hu_t (vec2 x y) s)).hasDerivAt)
  let G : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun β z ↦
    -u t z α * u t z β - (if α = β then p t z else 0) +
      ν * spatialPartial β (fun w ↦ u t w α) z
  have hu_cd2 : ∀ γ : Fin 2, ContDiff ℝ 2 (fun z ↦ u t z γ) :=
    fun γ ↦ (euclidProj γ).contDiff.comp (hu_x t)
  have hu_cd1 : ∀ γ : Fin 2, ContDiff ℝ 1 (fun z ↦ u t z γ) :=
    fun γ ↦ (hu_cd2 γ).of_le (by norm_num)
  have hu_diff : ∀ γ z, DifferentiableAt ℝ (fun w ↦ u t w γ) z :=
    fun γ z ↦ (hu_cd1 γ).differentiable one_ne_zero z
  have hG_cd1 : ∀ β : Fin 2, ContDiff ℝ 1 (G β) := fun β ↦ by
    have h2 : ContDiff ℝ 1 (fun z ↦ if α = β then p t z else 0) := by
      by_cases hαβ : α = β <;> simp [hαβ, hp t, contDiff_const]
    exact (((hu_cd1 α).neg.mul (hu_cd1 β)).sub h2).add
      (contDiff_const.mul (contDiff_spatialPartial (hu_cd2 α) β))
  have hG_diff : ∀ β z, DifferentiableAt ℝ (G β) z :=
    fun β z ↦ (hG_cd1 β).differentiable one_ne_zero z
  have hG_part_cont : ∀ β : Fin 2, Continuous (spatialPartial β (G β)) := fun β ↦
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single β (1 : ℝ))).continuous.comp
      (((hG_cd1 β).fderiv_right (m := 0) (by norm_num)).continuous)
  have hpt_eq : ∀ z, deriv (fun r ↦ u r z α) t =
      spatialPartial 0 (G 0) z + spatialPartial 1 (G 1) z + f z α := fun z ↦ by
    have hdiv_G : ∀ β : Fin 2, spatialPartial β (G β) z =
        -spatialPartial β (fun w ↦ u t w α * u t w β) z -
          (if α = β then spatialPartial β (p t) z else 0) +
          ν * spatialPartial β (spatialPartial β (fun w ↦ u t w α)) z := fun β ↦ by
      have h1 : DifferentiableAt ℝ (fun w ↦ -u t w α * u t w β) z :=
        (hu_diff α z).neg.mul (hu_diff β z)
      have h2 : DifferentiableAt ℝ (fun w ↦ if α = β then p t w else 0) z := by
        by_cases hαβ : α = β <;> simp [hαβ, (hp t).differentiable one_ne_zero z]
      have h3 : DifferentiableAt ℝ (fun w ↦ ν * spatialPartial β (fun y ↦ u t y α) w) z :=
        (differentiableAt_const ν).mul
          ((contDiff_spatialPartial (hu_cd2 α) β).differentiable one_ne_zero z)
      have h12 : DifferentiableAt ℝ
          (fun w ↦ -u t w α * u t w β - if α = β then p t w else 0) z := h1.sub h2
      change spatialPartial β (fun w ↦ (-u t w α * u t w β -
          (if α = β then p t w else 0)) + ν * spatialPartial β (fun y ↦ u t y α) w) z = _
      rw [spatialPartial_add β h12 h3, spatialPartial_sub β h1 h2,
        show (fun w ↦ -u t w α * u t w β) = -(fun w ↦ u t w α * u t w β) from
          funext fun w ↦ neg_mul _ _, spatialPartial_neg, spatialPartial_const_mul]
      by_cases hαβ : α = β <;> simp [hαβ]
    have h01 := hmom t z α
    rw [contConvectiveDiv_apply, contGrad_apply, contLaplacianVec_apply,
      Fin.sum_univ_two, Fin.sum_univ_two] at h01
    rw [hdiv_G 0, hdiv_G 1]
    fin_cases α <;> simp at h01 ⊢ <;> linarith
  let g₀ : ℝ → ℝ → ℝ := fun y x ↦ spatialPartial 0 (G 0) (vec2 x y)
  let g₁ : ℝ → ℝ → ℝ := fun x y ↦ spatialPartial 1 (G 1) (vec2 x y)
  let f₀ : ℝ → ℝ → ℝ := fun x y ↦ f (vec2 x y) α
  have hg₀_cont : Continuous (Function.uncurry g₀) :=
    (hG_part_cont 0).comp (continuous_vec2.comp continuous_swap)
  have hg₁_cont : Continuous (Function.uncurry g₁) := (hG_part_cont 1).comp continuous_vec2
  have hf₀_cont : Continuous (Function.uncurry f₀) :=
    ((euclidProj α).continuous.comp hf).comp continuous_vec2
  have hftc₀ : ∀ y : ℝ, ∫ x in a₁..b₁, g₀ y x = G 0 (vec2 b₁ y) - G 0 (vec2 a₁ y) := fun y ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r ↦ G 0 (vec2 r y))
      (fun x _ ↦ by
        dsimp only [g₀]; rw [spatialPartial_def]
        exact (hG_diff 0 (vec2 x y)).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_vec2_fst x y))
      ((hg₀_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  have hftc₁ : ∀ x : ℝ, ∫ y in a₂..b₂, g₁ x y = G 1 (vec2 x b₂) - G 1 (vec2 x a₂) := fun x ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ G 1 (vec2 x s))
      (fun y _ ↦ by
        dsimp only [g₁]; rw [spatialPartial_def]
        exact (hG_diff 1 (vec2 x y)).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_vec2_snd x y))
      ((hg₁_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  have hg₀_y : ∀ x, IntervalIntegrable (fun y ↦ g₀ y x) MeasureTheory.volume a₂ b₂ := fun x ↦
    (hg₀_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a₂ b₂
  have hg₁_y : ∀ x, IntervalIntegrable (g₁ x) MeasureTheory.volume a₂ b₂ := fun x ↦
    (hg₁_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a₂ b₂
  have hf₀_y : ∀ x, IntervalIntegrable (f₀ x) MeasureTheory.volume a₂ b₂ := fun x ↦
    (hf₀_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a₂ b₂
  have hg₀_x : IntervalIntegrable (fun x ↦ ∫ y in a₂..b₂, g₀ y x) MeasureTheory.volume a₁ b₁ :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ g₀ y x) (hg₀_cont.comp continuous_swap) a₂ b₂).intervalIntegrable a₁ b₁
  have hg₁_x : IntervalIntegrable (fun x ↦ ∫ y in a₂..b₂, g₁ x y) MeasureTheory.volume a₁ b₁ :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hg₁_cont a₂ b₂).intervalIntegrable a₁ b₁
  have hf₀_x : IntervalIntegrable (fun x ↦ ∫ y in a₂..b₂, f₀ x y) MeasureTheory.volume a₁ b₁ :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hf₀_cont a₂ b₂).intervalIntegrable a₁ b₁
  have hswap : ∫ x in a₁..b₁, ∫ y in a₂..b₂, g₀ y x = ∫ y in a₂..b₂, ∫ x in a₁..b₁, g₀ y x :=
    (MeasureTheory.intervalIntegral_intervalIntegral_swap
      ((hg₀_cont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))).symm
  have hint_eq : (∫ x in a₁..b₁, ∫ y in a₂..b₂, deriv (fun r ↦ u r (vec2 x y) α) t) =
      rectMomentumFlux2D ν (u t) (p t) a₁ b₁ a₂ b₂ α +
        ∫ x in a₁..b₁, ∫ y in a₂..b₂, f (vec2 x y) α := by
    calc (∫ x in a₁..b₁, ∫ y in a₂..b₂, deriv (fun r ↦ u r (vec2 x y) α) t)
        = ∫ x in a₁..b₁, ∫ y in a₂..b₂, (g₀ y x + g₁ x y + f₀ x y) := by simp_rw [hpt_eq]; rfl
      _ = ∫ x in a₁..b₁, ((∫ y in a₂..b₂, g₀ y x) + (∫ y in a₂..b₂, g₁ x y) +
            ∫ y in a₂..b₂, f₀ x y) := intervalIntegral.integral_congr fun x _ ↦ by
          rw [intervalIntegral.integral_add ((hg₀_y x).add (hg₁_y x)) (hf₀_y x),
            intervalIntegral.integral_add (hg₀_y x) (hg₁_y x)]
      _ = (∫ x in a₁..b₁, ∫ y in a₂..b₂, g₀ y x) + (∫ x in a₁..b₁, ∫ y in a₂..b₂, g₁ x y) +
            ∫ x in a₁..b₁, ∫ y in a₂..b₂, f₀ x y := by
          rw [intervalIntegral.integral_add (hg₀_x.add hg₁_x) hf₀_x,
            intervalIntegral.integral_add hg₀_x hg₁_x]
      _ = rectMomentumFlux2D ν (u t) (p t) a₁ b₁ a₂ b₂ α +
            ∫ x in a₁..b₁, ∫ y in a₂..b₂, f (vec2 x y) α := by
          rw [hswap]; simp_rw [hftc₀, hftc₁]; rfl
  rw [hint_eq] at hderiv_t
  have hscaled := hderiv_t.const_mul ((b₁ - a₁) * (b₂ - a₂))⁻¹
  dsimp only [vec2] at hscaled
  convert hscaled using 1
  · ext s; simp [rectBoxAvg2D_def]
  · rw [mul_add, inv_mul_eq_div, rectBoxAvg2D_def]

/-- Concrete specialization of the Appendix A momentum balance `\eqref{eq:momentum_integral}` to
the non-stationary viscous shear flow `decayingShearVel2D ν`. -/
theorem hasDerivAt_rectBoxAvg2D_decayingShearVel2D (ν : ℝ) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂) (α : Fin 2) (t : ℝ) :
    HasDerivAt (fun s ↦ rectBoxAvg2D (fun z ↦ decayingShearVel2D ν s z α) a₁ b₁ a₂ b₂)
      (rectMomentumFlux2D ν (decayingShearVel2D ν t) 0 a₁ b₁ a₂ b₂ α /
        ((b₁ - a₁) * (b₂ - a₂))) t := by
  have hut : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      deriv (fun r ↦ decayingShearVel2D ν r q.2 α) q.1) := by
    fin_cases α
    · change Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          deriv (fun r ↦ decayingShearVel2D ν r q.2 0) q.1)
      have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          deriv (fun r ↦ decayingShearVel2D ν r q.2 0) q.1) =
          fun q ↦ -ν * Real.exp (-ν * q.1) * Real.sin (q.2 1) := by
        ext ⟨s, z⟩
        have hexp : HasDerivAt (fun r ↦ Real.exp (-ν * r)) (Real.exp (-ν * s) * (-ν)) s := by
          simpa using ((hasDerivAt_id s).const_mul (-ν)).exp
        have hvec : HasDerivAt (fun r ↦ decayingShearVel2D ν r z)
            ((Real.exp (-ν * s) * (-ν) * Real.sin (z 1)) •
              EuclideanSpace.single (0 : Fin 2) 1) s :=
          (hexp.mul_const (Real.sin (z 1))).smul_const _
        have hd : HasDerivAt (fun r ↦ decayingShearVel2D ν r z 0)
            (-ν * Real.exp (-ν * s) * Real.sin (z 1)) s := by
          simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
            (euclidProj 0).hasFDerivAt.comp_hasDerivAt s hvec
        exact hd.deriv
      rw [heq]
      exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_fst))).mul
        (Real.continuous_sin.comp ((euclidProj 1).continuous.comp continuous_snd))
    · change Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          deriv (fun r ↦ decayingShearVel2D ν r q.2 1) q.1)
      have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          deriv (fun r ↦ decayingShearVel2D ν r q.2 1) q.1) = fun _ ↦ 0 := by
        ext ⟨s, z⟩
        have h0 : (fun r ↦ decayingShearVel2D ν r z 1) = fun _ ↦ 0 := by
          ext r; change ((Real.exp (-ν * r) * Real.sin (z 1)) •
            EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0; simp
        rw [h0, deriv_const]
      rw [heq]; exact continuous_const
  simpa [rectBoxAvg2D] using hasDerivAt_rectBoxAvg2D_momentum_integral
    (isContNavierStokesSolution_decayingShearVel2D ν) ha₁ ha₂
    (fun _ ↦ contDiff_const) continuous_const α hut t

end IntegralMomentumBalance

/-! ### Section 5.1.2: 2D Discrete Curl and 3D $\lambda_2$ Vortex-Core Criterion -/

section VorticityAndLambda2

/-- Discrete 2D staggered-grid curl operator $(\nabla \times \varphi)_I = -\delta_2 \varphi^1_I +
\delta_1 \varphi^2_I$ mapping staggered velocity fields to corner-indexed scalar fields. -/
def discCurl2D (G : StaggeredGrid 2) : G.VelocityField →ₗ[ℝ] G.PressureField where
  toFun φ I :=
    -((φ 0 (G.shiftPos 1 I) - φ 0 I) / G.dualWidth 1 (I 1)) +
      (φ 1 (G.shiftPos 0 I) - φ 1 I) / G.dualWidth 0 (I 0)
  map_add' φ ψ := by ext I; simp only [Pi.add_apply]; ring
  map_smul' c φ := by ext I; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma discCurl2D_def (G : StaggeredGrid 2) :
    discCurl2D G =
      { toFun := fun φ I ↦
          -((φ 0 (G.shiftPos 1 I) - φ 0 I) / G.dualWidth 1 (I 1)) +
            (φ 1 (G.shiftPos 0 I) - φ 1 I) / G.dualWidth 0 (I 0)
        map_add' := fun _ _ ↦ by ext I; simp only [Pi.add_apply]; ring
        map_smul' := fun _ _ ↦ by
          ext I; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring } := rfl

@[simp, grind =] lemma discCurl2D_apply (G : StaggeredGrid 2) (φ : G.VelocityField)
    (I : G.CellIdx) :
    discCurl2D G φ I =
      -((φ 0 (G.shiftPos 1 I) - φ 0 I) / G.dualWidth 1 (I 1)) +
        (φ 1 (G.shiftPos 0 I) - φ 1 I) / G.dualWidth 0 (I 0) := rfl

/-- Spatially uniform 2D staggered velocity fields are identically irrotational under
`discCurl2D`. -/
@[simp] theorem discCurl2D_const (G : StaggeredGrid 2) (c : Fin 2 → ℝ) :
    discCurl2D G (fun α _ ↦ c α) = 0 := by ext I; simp

/-- Discrete curl-of-gradient identity $\nabla \times (G p) = 0$ on arbitrary (possibly
non-uniform) periodic 2D staggered Cartesian grids. -/
@[simp, grind =] theorem discCurl2D_gradOp_eq_zero (G : StaggeredGrid 2)
    (p : G.PressureField) : discCurl2D G (G.gradOp p) = 0 := by
  ext I
  have h10 : G.shiftPos 1 I 0 = I 0 := G.shiftPos_apply_of_ne (by decide) I
  have h01 : G.shiftPos 0 I 1 = I 1 := G.shiftPos_apply_of_ne (by decide) I
  have hcomm : G.shiftPos 0 (G.shiftPos 1 I) = G.shiftPos 1 (G.shiftPos 0 I) :=
    G.shift_comm 0 1 1 1 I
  rw [discCurl2D_apply, G.gradOp_apply, G.gradOp_apply, G.gradOp_apply, G.gradOp_apply,
    h10, h01, hcomm]
  simp only [Pi.zero_apply]
  field_simp [G.dualWidth_ne_zero 0 (I 0), G.dualWidth_ne_zero 1 (I 1)]; ring

/-- Linear-map form of `discCurl2D_gradOp_eq_zero`: `(discCurl2D G).comp G.gradOp = 0`. -/
@[simp] theorem discCurl2D_comp_gradOp (G : StaggeredGrid 2) :
    (discCurl2D G).comp G.gradOp = 0 :=
  LinearMap.ext fun p ↦ discCurl2D_gradOp_eq_zero G p

/-- Chorin pressure projection preserves the 2D discrete curl identically:
$\nabla \times (P u) = \nabla \times u$. -/
@[simp, grind =] theorem discCurl2D_chorinProj_eq (G : StaggeredGrid 2)
    (u : G.VelocityField) : discCurl2D G (G.chorinProj u) = discCurl2D G u := by
  rw [G.chorinProj_apply, map_sub, discCurl2D_gradOp_eq_zero, sub_zero]

/-- Linear-map invariance of 2D discrete curl under Chorin projection. -/
@[simp] theorem discCurl2D_comp_chorinProj (G : StaggeredGrid 2) :
    (discCurl2D G).comp G.chorinProj = discCurl2D G :=
  LinearMap.ext fun u ↦ discCurl2D_chorinProj_eq G u

/-- Continuous spin-rate (vorticity) tensor
$T(x) = \frac{1}{2}(\nabla u(x) - \nabla u(x)^\mathsf{T})$. -/
def contSpinTensor {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun α β ↦
    (spatialPartial β (fun y ↦ u y α) x - spatialPartial α (fun y ↦ u y β) x) / 2

lemma contSpinTensor_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    contSpinTensor u x = Matrix.of fun α β ↦
      (spatialPartial β (fun y ↦ u y α) x - spatialPartial α (fun y ↦ u y β) x) / 2 := rfl

@[simp, grind =] lemma contSpinTensor_apply {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (α β : Fin d) :
    contSpinTensor u x α β =
      (spatialPartial β (fun y ↦ u y α) x - spatialPartial α (fun y ↦ u y β) x) / 2 := rfl

/-- The continuous spin-rate tensor is skew-symmetric: $T(x)^\mathsf{T} = -T(x)$. -/
theorem contSpinTensor_transpose {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : (contSpinTensor u x)ᵀ = -contSpinTensor u x := by
  ext α β; simp only [Matrix.transpose_apply, Matrix.neg_apply, contSpinTensor_apply]; ring

/-- The continuous spin-rate tensor vanishes on spatially constant velocity fields. -/
@[simp] theorem contSpinTensor_const {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : contSpinTensor (fun _ ↦ v) x = 0 := by ext α β; simp

/-- The continuous spin-rate tensor vanishes on the zero velocity field. -/
@[simp, grind =] theorem contSpinTensor_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    contSpinTensor (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 :=
  contSpinTensor_const 0 x

private lemma spatialPartial_linear_coord {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (α β : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    spatialPartial β (fun y ↦ (WithLp.toLp 2 (A *ᵥ y.ofLp)) α) x = A α β := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ (WithLp.toLp 2 (A *ᵥ y.ofLp)) α) =
      fun y ↦ ∑ γ : Fin d, A α γ * y γ := by ext y; rfl
  have hdiff : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ γ : Fin d, A α γ * y γ) x :=
    DifferentiableAt.fun_sum fun γ _ ↦
      (differentiableAt_const _).mul (euclidProj γ).differentiableAt
  rw [hfun, spatialPartial_eq_deriv β hdiff]
  have hline : (fun s : ℝ ↦ ∑ γ : Fin d, A α γ * (x + s • EuclideanSpace.single β (1 : ℝ)) γ) =
      fun s : ℝ ↦ (∑ γ : Fin d, A α γ * x γ) + s * A α β := by
    ext s
    have hterm : ∀ γ : Fin d, A α γ * (x + s • EuclideanSpace.single β (1 : ℝ)) γ =
        A α γ * x γ + (if γ = β then s * A α β else 0) := fun γ ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      by_cases hγβ : γ = β
      · subst hγβ; simp; ring
      · simp [hγβ]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hline]
  have hd : HasDerivAt (fun s : ℝ ↦ (∑ γ : Fin d, A α γ * x γ) + s * A α β) (A α β) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (A α β)).const_add (∑ γ : Fin d, A α γ * x γ)
  exact hd.deriv

/-- On a linear velocity field $u(y) = A y$, `contSpinTensor` equals $\frac{1}{2}(A -
A^\mathsf{T})$. -/
theorem contSpinTensor_linear {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    contSpinTensor (fun y ↦ WithLp.toLp 2 (A *ᵥ y.ofLp)) x = (1 / 2 : ℝ) • (A - Aᵀ) := by
  ext α β
  simp only [contSpinTensor_apply, spatialPartial_linear_coord, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]; ring

/-- Velocity-gradient decomposition $S(x) + T(x) = \nabla u(x)$. -/
theorem contStrainTensor_add_contSpinTensor {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    contStrainTensor u x + contSpinTensor u x =
      Matrix.of fun α β ↦ spatialPartial β (fun y ↦ u y α) x := by
  ext α β
  simp only [Matrix.add_apply, contStrainTensor_apply, contSpinTensor_apply, Matrix.of_apply]; ring

/-- The velocity-gradient square matrix $S(x)^2 + T(x)^2$ is real symmetric (Hermitian). -/
theorem contStrainSqAddSpinSq_isHermitian {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    (contStrainTensor u x ^ 2 + contSpinTensor u x ^ 2).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
    sq, sq, Matrix.transpose_mul, Matrix.transpose_mul, contStrainTensor_transpose,
    contSpinTensor_transpose, neg_mul_neg]

/-- Second largest real eigenvalue $\lambda_2(S(x)^2 + T(x)^2)$ of the symmetric 3D tensor
$S(x)^2 + T(x)^2$. -/
def lambda2CriterionValue (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (contStrainSqAddSpinSq_isHermitian u x).eigenvalues₀ 1

lemma lambda2CriterionValue_def (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    lambda2CriterionValue u x = (contStrainSqAddSpinSq_isHermitian u x).eigenvalues₀ 1 := rfl

/-- Jeong–Hussain $\lambda_2$ vortex-core predicate: $x$ lies in a vortex core of $u$ iff the
second largest eigenvalue $\lambda_2(S(x)^2 + T(x)^2)$ is strictly negative. -/
def IsLambda2VortexCore (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : Prop :=
  lambda2CriterionValue u x < 0

@[simp, grind =] lemma isLambda2VortexCore_iff
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    IsLambda2VortexCore u x ↔ lambda2CriterionValue u x < 0 := Iff.rfl

private lemma eigenvalues₀_of_diagonal_three {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.IsHermitian) {d : Fin 3 → ℝ} (hdiag : M = Matrix.diagonal d)
    (a b c : ℝ) (hab : b ≤ a) (hbc : c ≤ b)
    (hpoly : (Polynomial.X - Polynomial.C (d 0)) *
        ((Polynomial.X - Polynomial.C (d 1)) * (Polynomial.X - Polynomial.C (d 2))) =
      (Polynomial.X - Polynomial.C a) *
        ((Polynomial.X - Polynomial.C b) * (Polynomial.X - Polynomial.C c))) :
    hM.eigenvalues₀ 0 = a ∧ hM.eigenvalues₀ 1 = b ∧ hM.eigenvalues₀ 2 = c := by
  have hchar : M.charpoly = (Polynomial.X - Polynomial.C a) *
      ((Polynomial.X - Polynomial.C b) * (Polynomial.X - Polynomial.C c)) := by
    rw [hdiag, Matrix.charpoly_diagonal, Fin.prod_univ_three, mul_assoc, hpoly]
  have hroots : M.charpoly.roots = ↑([a, b, c] : List ℝ) := by
    have ha := Polynomial.X_sub_C_ne_zero a
    have hb := Polynomial.X_sub_C_ne_zero b
    have hc := Polynomial.X_sub_C_ne_zero c
    rw [hchar, Polynomial.roots_mul (mul_ne_zero ha (mul_ne_zero hb hc)),
      Polynomial.roots_mul (mul_ne_zero hb hc), Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
  have hsort := hM.sort_roots_charpoly_eq_eigenvalues₀
  have hre : M.charpoly.roots.map RCLike.re = ↑([a, b, c] : List ℝ) := by rw [hroots]; simp
  rw [hre, Multiset.coe_sort] at hsort
  have hpair : ([a, b, c] : List ℝ).Pairwise (fun x y ↦ decide (x ≥ y)) := by
    simp [hab, hbc, hbc.trans hab]
  have hlist : List.ofFn hM.eigenvalues₀ = [a, b, c] :=
    hsort.symm.trans (List.mergeSort_of_pairwise hpair)
  have h0 : (List.ofFn hM.eigenvalues₀)[0]? = some a := by rw [hlist]; rfl
  have h1 : (List.ofFn hM.eigenvalues₀)[1]? = some b := by rw [hlist]; rfl
  have h2 : (List.ofFn hM.eigenvalues₀)[2]? = some c := by rw [hlist]; rfl
  simp only [List.getElem?_ofFn] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · rw [show (0 : Fin (Fintype.card (Fin 3))) = ⟨0, by simp⟩ from Fin.ext (by simp)]
    exact Option.some.inj (by simpa using h0)
  · rw [show (1 : Fin (Fintype.card (Fin 3))) = ⟨1, by simp⟩ from Fin.ext (by simp)]
    exact Option.some.inj (by simpa using h1)
  · rw [show (2 : Fin (Fintype.card (Fin 3))) = ⟨2, by simp⟩ from Fin.ext (by simp)]
    exact Option.some.inj (by simpa using h2)

/-- Positive $\lambda_2$ vortex-core witness: rigid planar rotation
$u(x) = (-x_1, x_0, 0)$ has $S^2 + T^2 = \mathrm{diag}(-1, -1, 0)$, so $\lambda_2 = -1 < 0$. -/
theorem isLambda2VortexCore_rigidRotation3D (x : EuclideanSpace ℝ (Fin 3)) :
    let u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun y ↦ WithLp.toLp 2 ![-y 1, y 0, 0]
    lambda2CriterionValue u x = -1 ∧ IsLambda2VortexCore u x := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 0]
  have hu_eq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![-y 1, y 0, 0]) =
      fun y ↦ WithLp.toLp 2 (A *ᵥ y.ofLp) := by
    ext y i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hskew : Aᵀ = -A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hdiag : contStrainTensor (fun y : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![-y 1, y 0, 0])
      x ^ 2 + contSpinTensor (fun y ↦ WithLp.toLp 2 ![-y 1, y 0, 0]) x ^ 2 =
      Matrix.diagonal ![-1, -1, 0] := by
    rw [hu_eq, contStrainTensor_of_skewSymm hskew, contSpinTensor_linear, hskew,
      zero_pow two_ne_zero, zero_add, sq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have heig := eigenvalues₀_of_diagonal_three (contStrainSqAddSpinSq_isHermitian _ x) hdiag
    0 (-1) (-1) (by norm_num) (by norm_num) (by simp; ring)
  exact ⟨heig.2.1, by rw [isLambda2VortexCore_iff, lambda2CriterionValue_def, heig.2.1]; norm_num⟩

/-- Negative non-vortex witness: planar pure straining flow $u(x) = (x_0, -x_1, 0)$ has
$S^2 + T^2 = \mathrm{diag}(1, 1, 0)$, so $\lambda_2 = 1 \ge 0$ and $x$ is not a vortex core. -/
theorem not_isLambda2VortexCore_pureStrain3D (x : EuclideanSpace ℝ (Fin 3)) :
    let u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun y ↦ WithLp.toLp 2 ![y 0, -y 1, 0]
    lambda2CriterionValue u x = 1 ∧ ¬ IsLambda2VortexCore u x := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, 0]
  have hu_eq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![y 0, -y 1, 0]) =
      fun y ↦ WithLp.toLp 2 (A *ᵥ y.ofLp) := by
    ext y i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hsym : Aᵀ = A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hdiag : contStrainTensor (fun y : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![y 0, -y 1, 0])
      x ^ 2 + contSpinTensor (fun y ↦ WithLp.toLp 2 ![y 0, -y 1, 0]) x ^ 2 =
      Matrix.diagonal ![1, 1, 0] := by
    rw [hu_eq, contStrainTensor_linear, contSpinTensor_linear, hsym, sub_self, smul_zero,
      zero_pow two_ne_zero, add_zero, sq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have heig := eigenvalues₀_of_diagonal_three (contStrainSqAddSpinSq_isHermitian _ x) hdiag
    1 1 0 (by norm_num) (by norm_num) (by simp)
  exact ⟨heig.2.1, by rw [isLambda2VortexCore_iff, lambda2CriterionValue_def, heig.2.1]; norm_num⟩

/-- Counterexample refuting the Section 5.1.2 line 2041 phrasing "second largest eigenvalue in
absolute value": the divergence-free linear flow
$u(x) = (5 x_0, -4 x_1 - 3 x_2, 3 x_1 - x_2)$ has $\nabla \cdot u = 0$ and
$S^2 + T^2 = \mathrm{diag}(25, 7, -8)$ with ordered eigenvalues $(25, 7, -8)$, so its true
Jeong–Hussain value is $\lambda_2 = 7 > 0$ (`¬ IsLambda2VortexCore u x`), whereas its second
largest eigenvalue in absolute value is $-8 < 0$. -/
theorem not_isLambda2VortexCore_absOrder_mismatch (x : EuclideanSpace ℝ (Fin 3)) :
    let u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun y ↦ WithLp.toLp 2 ![5 * y 0, -4 * y 1 - 3 * y 2, 3 * y 1 - y 2]
    contDiv u x = 0 ∧
      (contStrainSqAddSpinSq_isHermitian u x).eigenvalues₀ 0 = 25 ∧
      (contStrainSqAddSpinSq_isHermitian u x).eigenvalues₀ 1 = 7 ∧
      (contStrainSqAddSpinSq_isHermitian u x).eigenvalues₀ 2 = -8 ∧
      lambda2CriterionValue u x = 7 ∧ ¬ IsLambda2VortexCore u x ∧
      (|(-8 : ℝ)| < |(25 : ℝ)| ∧ |(7 : ℝ)| < |(-8 : ℝ)| ∧ (-8 : ℝ) < 0) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![5, 0, 0; 0, -4, -3; 0, 3, -1]
  have hu_eq : (fun y : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 ![5 * y 0, -4 * y 1 - 3 * y 2, 3 * y 1 - y 2]) =
      fun y ↦ WithLp.toLp 2 (A *ᵥ y.ofLp) := by
    ext y i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hdiv : contDiv (fun y : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 ![5 * y 0, -4 * y 1 - 3 * y 2, 3 * y 1 - y 2]) x = 0 := by
    rw [hu_eq, contDiv_def, Fin.sum_univ_three]
    simp only [spatialPartial_linear_coord, A, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hdiag : contStrainTensor (fun y : EuclideanSpace ℝ (Fin 3) ↦
        WithLp.toLp 2 ![5 * y 0, -4 * y 1 - 3 * y 2, 3 * y 1 - y 2]) x ^ 2 +
      contSpinTensor (fun y ↦ WithLp.toLp 2 ![5 * y 0, -4 * y 1 - 3 * y 2, 3 * y 1 - y 2]) x ^ 2 =
      Matrix.diagonal ![25, 7, -8] := by
    rw [hu_eq, contStrainTensor_linear, contSpinTensor_linear, sq, sq]
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
  have heig := eigenvalues₀_of_diagonal_three (contStrainSqAddSpinSq_isHermitian _ x) hdiag
    25 7 (-8) (by norm_num) (by norm_num) (by simp)
  refine ⟨hdiv, heig.1, heig.2.1, heig.2.2, heig.2.1, ?_, by norm_num⟩
  rw [isLambda2VortexCore_iff, lambda2CriterionValue_def, heig.2.1]; norm_num

end VorticityAndLambda2

/-! ### Appendix B.3 Table 4: Sharp Receptive-Field Counterexample for Radius `8` and `10` -/

section Table4Counterexample

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq]
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
    (add_pos (Real.exp_pos x) (Real.exp_pos (-x)))

private lemma shift2_mem_stencilOffsets : (![2, 0] : Fin 2 → ℤ) ∈ stencilOffsets 2 2 := by
  rw [mem_stencilOffsets]; intro α; fin_cases α <;> decide

private lemma convLayer_shift2_eval {inChan outChan : ℕ} [NeZero inChan] [NeZero outChan]
    (G : StaggeredGrid 2) (useBias : Bool) (σ : ℝ → ℝ) (hσ0 : σ 0 = 0)
    (q : Fin inChan → G.CellIdx → ℝ) :
    let L : ConvLayer 2 2 inChan outChan :=
      { kernel := fun o n J ↦ if o = 0 ∧ n = 0 ∧ J = ![2, 0] then 1 else 0
        bias := 0, useBias := useBias, activation := σ }
    ∀ (o : Fin outChan) (I : G.CellIdx),
      L.eval G q o I = if o = 0 then σ (q 0 (G.multiShift ![2, 0] I)) else 0 := by
  intro L o I
  simp only [ConvLayer.eval_apply, L, Pi.zero_apply, ite_self, zero_add]
  by_cases ho : o = 0
  · subst ho
    have hsum : (∑ n : Fin inChan, ∑ J ∈ stencilOffsets 2 2,
        L.kernel 0 n J * q n (G.multiShift J I)) = q 0 (G.multiShift ![2, 0] I) := by
      rw [Finset.sum_eq_single (0 : Fin inChan) (fun _ _ hn ↦ by simp [L, hn])
        (fun h ↦ absurd (Finset.mem_univ 0) h),
        Finset.sum_eq_single (![2, 0] : Fin 2 → ℤ) (fun _ _ hJ ↦ by simp [L, hJ])
        (fun h ↦ absurd shift2_mem_stencilOffsets h)]
      simp [L]
    dsimp only [L] at hsum ⊢; rw [hsum]; simp
  · have hz : (∑ n : Fin inChan, ∑ J ∈ stencilOffsets 2 2,
        L.kernel o n J * q n (G.multiShift J I)) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [L, ho]
    dsimp only [L] at hz ⊢; rw [hz, hσ0]; simp [ho]

private lemma convLayer_shift2_zero {inChan outChan : ℕ} [NeZero inChan] [NeZero outChan]
    (G : StaggeredGrid 2) (useBias : Bool) (σ : ℝ → ℝ) (hσ0 : σ 0 = 0) :
    let L : ConvLayer 2 2 inChan outChan :=
      { kernel := fun o n J ↦ if o = 0 ∧ n = 0 ∧ J = ![2, 0] then 1 else 0
        bias := 0, useBias := useBias, activation := σ }
    L.eval G 0 = 0 := by
  intro L; ext o I; rw [convLayer_shift2_eval G useBias σ hσ0]; simp [hσ0]

/-- Sharpness counterexample for the receptive-field radius of `table4ConvNet`: on the `32 × 32`
uniform 2D grid, five radius-`2` convolutional layers wrapped by `collocate` and `decollocate`
do not satisfy `DependsWithinRadius` for radius `10` (establishing sharpness of the `10 + 1 = 11`
bound in `dependsWithinRadius_staggeredConvNet`). -/
theorem not_dependsWithinRadius_ten_table4ConvNet :
    ∃ (k₁ : Fin 24 → Fin 2 → (Fin 2 → ℤ) → ℝ) (b₁ : Fin 24 → ℝ)
      (k₂ k₃ k₄ : Fin 24 → Fin 24 → (Fin 2 → ℤ) → ℝ) (b₂ b₃ b₄ : Fin 24 → ℝ)
      (k₅ : Fin 2 → Fin 24 → (Fin 2 → ℤ) → ℝ),
      ¬ DependsWithinRadius (unitUniformGrid2D 32 (by decide)) 10
        ((table4ConvNet 2 24 k₁ b₁ k₂ k₃ k₄ b₂ b₃ b₄ k₅).eval
          (unitUniformGrid2D 32 (by decide))) := by
  classical
  let k (o i : ℕ) [NeZero o] [NeZero i] : Fin o → Fin i → (Fin 2 → ℤ) → ℝ :=
    fun o' n J ↦ if o' = 0 ∧ n = 0 ∧ J = ![2, 0] then 1 else 0
  refine ⟨k 24 2, 0, k 24 24, k 24 24, k 24 24, 0, 0, 0, k 2 24, ?_⟩
  let G := unitUniformGrid2D 32 (by decide)
  change ¬ DependsWithinRadius G 10
    ((table4ConvNet 2 24 (k 24 2) 0 (k 24 24) (k 24 24) (k 24 24) 0 0 0 (k 2 24)).eval G)
  let net := table4ConvNet 2 24 (k 24 2) 0 (k 24 24) (k 24 24) (k 24 24) 0 0 0 (k 2 24)
  let u₁ : G.VelocityField := 0
  let u₂ : G.VelocityField := fun α I ↦ if α = 0 ∧ I 0 = (11 : ZMod 32) ∧ I 1 = 0 then 1 else 0
  intro hdep
  have hu₂_ne : ∀ {n : Fin 2} {I : G.CellIdx}, I 0 ≠ (11 : ZMod 32) → u₂ n I = 0 :=
    fun hI ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 hI
  have hagree : ∀ (n : Fin 2) (J : Fin 2 → ℤ), J ∈ stencilOffsets 2 10 →
      u₁ n (G.multiShift J 0) = u₂ n (G.multiShift J 0) := fun n J hJ ↦ by
    obtain ⟨hJ0l, hJ0r⟩ := (mem_stencilOffsets 2 10 J).mp hJ 0
    rw [hu₂_ne (by
      rw [G.multiShift_apply, Pi.zero_apply, zero_add]
      change ((J 0 : ℤ) : ZMod 32) ≠ (11 : ZMod 32)
      intro heq
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (J 0 - 11) 32).mp
        (by simpa [sub_eq_zero] using heq) with ⟨m, hm⟩; omega)]; rfl
  have heq := hdep u₁ u₂ 0 hagree 0
  have hdecol : ∀ (q : Fin 2 → G.CellIdx → ℝ) (α : Fin 2) (I : G.CellIdx),
      G.decollocate q α I = (q α I + q α (G.shiftPos α I)) / 2 :=
    uniform_decollocate_apply _ _ _ _
  have hu₁_eval : net.eval G u₁ 0 0 = 0 := by
    have hc : G.collocate u₁ = 0 := by ext α I; simp [u₁]
    have hz : ∀ (i o : ℕ) [NeZero i] [NeZero o] {q : Fin i → G.CellIdx → ℝ}, q = 0 →
        ∀ (b : Bool) (σ : ℝ → ℝ), σ 0 = 0 →
        ({ kernel := k o i, bias := 0, useBias := b, activation := σ } :
          ConvLayer 2 2 i o).eval G q = 0 := fun i o _ _ q hq b σ hσ ↦ by
      rw [hq]; dsimp only [k]; exact convLayer_shift2_zero G b σ hσ
    have h5 : net.chain.eval G (G.collocate u₁) = 0 := hz 24 2 (hz 24 24 (hz 24 24 (hz 24 24
      (hz 2 24 hc true Real.tanh Real.tanh_zero) true Real.tanh Real.tanh_zero)
      true Real.tanh Real.tanh_zero) true Real.tanh Real.tanh_zero) false id rfl
    rw [StaggeredConvNet.eval_def, h5, hdecol]; simp
  have hshift_add : ∀ (a : ℤ) (I : G.CellIdx),
      G.multiShift ![2, 0] (G.multiShift ![a, 0] I) = G.multiShift ![2 + a, 0] I :=
    fun a I ↦ by rw [G.multiShift_add]; congr 1; ext α; fin_cases α <;> simp
  have hu₂_chain : ∀ I : G.CellIdx,
      net.chain.eval G (G.collocate u₂) 0 I = Real.tanh (Real.tanh (Real.tanh (Real.tanh
        (G.collocate u₂ 0 (G.multiShift ![10, 0] I))))) := fun I ↦ by
    change ({ kernel := k 2 24, bias := 0, useBias := false, activation := id } :
        ConvLayer 2 2 24 2).eval G _ 0 I = _
    dsimp only [k]; rw [convLayer_shift2_eval G false id rfl]
    iterate 4 rw [convLayer_shift2_eval G true Real.tanh Real.tanh_zero]
    simp only [↓reduceIte, id_eq, hshift_add]; norm_num
  have hcol_10 : G.collocate u₂ 0 (G.multiShift ![10, 0] 0) = 0 := by
    rw [StaggeredGrid.collocate_apply, hu₂_ne, hu₂_ne, add_zero, zero_div]
    · rw [G.multiShift_apply]; change ((0 + (10 : ℤ) : ℤ) : ZMod 32) ≠ 11; decide
    · rw [G.shiftNeg_apply_self, G.multiShift_apply]
      change (((0 + (10 : ℤ) : ℤ) : ZMod 32) - 1) ≠ 11; decide
  have hcol_11 : G.collocate u₂ 0 (G.multiShift ![10, 0] (G.shiftPos 0 0)) = 1 / 2 := by
    rw [StaggeredGrid.collocate_apply, hu₂_ne]
    · have hB : u₂ 0 (G.multiShift ![10, 0] (G.shiftPos 0 0)) = 1 :=
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl,
          by rw [G.multiShift_apply, G.shiftPos_apply_self]
             change (0 + 1 + (10 : ZMod 32) : ZMod 32) = 11; decide,
          by rw [G.multiShift_apply, G.shiftPos_apply_of_ne (by decide)]; simp⟩ h
      rw [hB]; norm_num
    · rw [G.shiftNeg_apply_self, G.multiShift_apply, G.shiftPos_apply_self]
      change ((0 + 1 + (10 : ZMod 32) - 1 : ZMod 32)) ≠ 11; decide
  have hpos : 0 < net.eval G u₂ 0 0 := by
    rw [StaggeredConvNet.eval_def, hdecol, hu₂_chain, hu₂_chain, hcol_10, hcol_11,
      Real.tanh_zero, Real.tanh_zero, Real.tanh_zero, Real.tanh_zero, zero_add]
    exact div_pos (by iterate 4 apply tanh_pos_of_pos; norm_num) (by norm_num)
  linarith [heq, hu₁_eval, hpos]

/-- Refutation of the Table 4 caption radius claim (`\label{tab:cnn}`, lines 3105–3108): on the
`32 × 32` uniform 2D grid, there exist weights for `table4ConvNet 2 24` whose evaluation does not
depend only on inputs within stencil radius `8`. -/
theorem not_dependsWithinRadius_eight_table4ConvNet :
    ∃ (k₁ : Fin 24 → Fin 2 → (Fin 2 → ℤ) → ℝ) (b₁ : Fin 24 → ℝ)
      (k₂ k₃ k₄ : Fin 24 → Fin 24 → (Fin 2 → ℤ) → ℝ) (b₂ b₃ b₄ : Fin 24 → ℝ)
      (k₅ : Fin 2 → Fin 24 → (Fin 2 → ℤ) → ℝ),
      ¬ DependsWithinRadius (unitUniformGrid2D 32 (by decide)) 8
        ((table4ConvNet 2 24 k₁ b₁ k₂ k₃ k₄ b₂ b₃ b₄ k₅).eval
          (unitUniformGrid2D 32 (by decide))) := by
  obtain ⟨k₁, b₁, k₂, k₃, k₄, b₂, b₃, b₄, k₅, h10⟩ := not_dependsWithinRadius_ten_table4ConvNet
  exact ⟨k₁, b₁, k₂, k₃, k₄, b₂, b₃, b₄, k₅, fun h8 ↦ h10 (dependsWithinRadius_mono (by decide) h8)⟩

end Table4Counterexample

end Papers.arxiv_2403_18088
