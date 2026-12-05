module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azeddine Zaidni, Philip J Morrison, Saad
   Benjelloun, "Thermodynamically consistent Cahn-Hilliard-Navier-Stokes equations using the
   metriplectic dynamics formalism", arXiv:2402.11116 (v1), https://arxiv.org/abs/2402.11116.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SmoothBoundary.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Core Euclidean Tensor, Thermodynamic, Variational, and Anisotropy Definitions

This module establishes the foundational mathematical carriers and calculus identities shared
across the formalization of `arXiv:2402.11116v1` under standard Lean axioms:

1. **Euclidean 3-space tensor calculus**: `Space3`, `stdBasis3`, `outerProd`, `frobeniusInner`,
   `divTensor`, and the isotropic Cartesian viscosity 4-tensor `viscousStress` together with its
   coordinate formula, self-adjointness, and positive semidefiniteness.
2. **Mixture thermodynamics**: specific internal energy derivatives `tempFromU`, `pressFromU`,
   `chemPotFromU`, specific Helmholtz free energy `helmholtzSpecific`, modified specific Gibbs
   free energy `modifiedGibbs`, volumetric energy density `energyDensity`, and the differential
   Gibbs relations.
3. **Infinite-dimensional phase space and variational derivatives**: `PhaseSpace`, `l2Pairing`,
   compactly supported smooth test variations `IsTestVariation`, Gâteaux variational
   differentiability `HasVariationalDerivOn`, uniqueness on open domains via the fundamental lemma
   of the calculus of variations, and `variationalDeriv` with linearity and Leibniz rules.
4. **Homogeneous degree-one surface anisotropy**: `IsAnisotropyFunction`, Euler's relation,
   Hessian null-eigenvector identity, global gradient of `Γ(p)^2 / 2`, and instantiations on both
   the isotropic Euclidean norm `‖p‖` and anisotropic quadratic norms `√⟪p, A p⟫`.

## Main declarations

- `Papers.arxiv_2402_11116.Space3`, `Papers.arxiv_2402_11116.outerProd`,
  `Papers.arxiv_2402_11116.frobeniusInner`, `Papers.arxiv_2402_11116.divTensor`,
  `Papers.arxiv_2402_11116.viscousStress`
- `Papers.arxiv_2402_11116.tempFromU`, `Papers.arxiv_2402_11116.pressFromU`,
  `Papers.arxiv_2402_11116.chemPotFromU`, `Papers.arxiv_2402_11116.energyDensity`,
  `Papers.arxiv_2402_11116.modifiedGibbs`
- `Papers.arxiv_2402_11116.PhaseSpace`, `Papers.arxiv_2402_11116.l2Pairing`,
  `Papers.arxiv_2402_11116.HasVariationalDerivOn`, `Papers.arxiv_2402_11116.variationalDeriv`
- `Papers.arxiv_2402_11116.IsAnisotropyFunction`,
  `Papers.arxiv_2402_11116.isAnisotropyFunction_norm`,
  `Papers.arxiv_2402_11116.isAnisotropyFunction_quadNorm`

## Source correspondence

- `main.tex` (`arXiv:2402.11116v1`):
  - `\label{ssec:SIDescription}`, `\label{TH2a}`:
    `viscousStress`, `energyDensity`, `tempFromU`, `pressFromU`, `chemPotFromU`,
    `viscousStress_entry`, `frobeniusInner_viscousStress_nonneg`, `hasFDerivAt_energyDensity`.
  - `\label{ssec:SIPbkt}` (lines 491–495): `l2Pairing`, `HasVariationalDerivOn`,
    `variationalDeriv`.
  - `\label{ssec:chnsHS}`, `\label{GF2}` (lines 1191–1211):
    `IsAnisotropyFunction`, `IsAnisotropyFunction.euler_eq`,
    `IsAnisotropyFunction.hessian_apply_self_eq_zero`, `isAnisotropyFunction_norm`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Appendix A, Lemma 2).
-/

public section

namespace Papers.arxiv_2402_11116

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ContDiff Gradient RealInnerProductSpace

noncomputable section

/-! ### 1. Euclidean 3-Space Vector and Rank-2 Tensor Calculus -/

/-- Three-dimensional Euclidean physical space `ℝ³` with its standard `L²` inner product. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The `i`-th standard orthonormal basis vector of `Space3`. -/
def stdBasis3 (i : Fin 3) : Space3 :=
  EuclideanSpace.basisFun (Fin 3) ℝ i

/-- Definitional unfolding of `stdBasis3`. -/
theorem stdBasis3_def (i : Fin 3) : stdBasis3 i = EuclideanSpace.basisFun (Fin 3) ℝ i := by
  rfl

@[simp, grind =]
theorem inner_stdBasis3_left (i : Fin 3) (x : Space3) : ⟪stdBasis3 i, x⟫ = x i := by
  rw [stdBasis3_def, EuclideanSpace.basisFun_apply]
  simp [PiLp.inner_apply]

@[simp, grind =]
theorem inner_stdBasis3_right (x : Space3) (i : Fin 3) : ⟪x, stdBasis3 i⟫ = x i := by
  rw [real_inner_comm, inner_stdBasis3_left]

@[simp, grind =]
theorem stdBasis3_apply (i j : Fin 3) : stdBasis3 i j = if i = j then 1 else 0 := by
  rw [← inner_stdBasis3_right, stdBasis3_def, stdBasis3_def]
  exact orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal i j

theorem sum_stdBasis3_smul (x : Space3) : ∑ i : Fin 3, x i • stdBasis3 i = x := by
  simpa [stdBasis3_def, EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x

/-- Tensor product `u ⊗ w` of two vectors in `Space3` as a continuous linear operator
`h ↦ ⟪u, h⟫ • w`, so its `(j, i)` matrix entry is `u_i w_j` and left-index divergence yields
`(∇ · u) w + (u · ∇) w`. -/
def outerProd (u w : Space3) : Space3 →L[ℝ] Space3 :=
  (innerSL ℝ u).smulRight w

theorem outerProd_def (u w : Space3) : outerProd u w = (innerSL ℝ u).smulRight w := by
  rfl

@[simp, grind =]
theorem outerProd_apply (u w h : Space3) : outerProd u w h = ⟪u, h⟫ • w := by
  rfl

/-- Frobenius (double-dot `:`) inner product `A : B = ∑ᵢ ⟪A eᵢ, B eᵢ⟫` on `Space3 →L[ℝ] Space3`. -/
def frobeniusInner (A B : Space3 →L[ℝ] Space3) : ℝ :=
  ∑ i : Fin 3, ⟪A (stdBasis3 i), B (stdBasis3 i)⟫

theorem frobeniusInner_def (A B : Space3 →L[ℝ] Space3) :
    frobeniusInner A B = ∑ i : Fin 3, ⟪A (stdBasis3 i), B (stdBasis3 i)⟫ := by
  rfl

@[simp, grind =]
theorem frobeniusInner_zero_left (B : Space3 →L[ℝ] Space3) : frobeniusInner 0 B = 0 := by
  simp [frobeniusInner_def]

@[simp, grind =]
theorem frobeniusInner_zero_right (A : Space3 →L[ℝ] Space3) : frobeniusInner A 0 = 0 := by
  simp [frobeniusInner_def]

theorem frobeniusInner_comm (A B : Space3 →L[ℝ] Space3) :
    frobeniusInner A B = frobeniusInner B A := by
  simp only [frobeniusInner_def, real_inner_comm]

theorem frobeniusInner_add_left (A₁ A₂ B : Space3 →L[ℝ] Space3) :
    frobeniusInner (A₁ + A₂) B = frobeniusInner A₁ B + frobeniusInner A₂ B := by
  simp only [frobeniusInner_def, add_apply, inner_add_left, Finset.sum_add_distrib]

theorem frobeniusInner_add_right (A B₁ B₂ : Space3 →L[ℝ] Space3) :
    frobeniusInner A (B₁ + B₂) = frobeniusInner A B₁ + frobeniusInner A B₂ := by
  rw [frobeniusInner_comm, frobeniusInner_add_left, frobeniusInner_comm B₁, frobeniusInner_comm B₂]

theorem frobeniusInner_smul_left (c : ℝ) (A B : Space3 →L[ℝ] Space3) :
    frobeniusInner (c • A) B = c * frobeniusInner A B := by
  simp only [frobeniusInner_def, smul_apply, real_inner_smul_left, ← Finset.mul_sum]

theorem frobeniusInner_smul_right (c : ℝ) (A B : Space3 →L[ℝ] Space3) :
    frobeniusInner A (c • B) = c * frobeniusInner A B := by
  rw [frobeniusInner_comm, frobeniusInner_smul_left, frobeniusInner_comm]

theorem frobeniusInner_sub_left (A₁ A₂ B : Space3 →L[ℝ] Space3) :
    frobeniusInner (A₁ - A₂) B = frobeniusInner A₁ B - frobeniusInner A₂ B := by
  simp only [sub_eq_add_neg, frobeniusInner_add_left]
  have hneg : frobeniusInner (-A₂) B = -frobeniusInner A₂ B := by
    simpa using frobeniusInner_smul_left (-1 : ℝ) A₂ B
  rw [hneg]

theorem frobeniusInner_sub_right (A B₁ B₂ : Space3 →L[ℝ] Space3) :
    frobeniusInner A (B₁ - B₂) = frobeniusInner A B₁ - frobeniusInner A B₂ := by
  rw [frobeniusInner_comm, frobeniusInner_sub_left, frobeniusInner_comm B₁, frobeniusInner_comm B₂]

theorem frobeniusInner_self_nonneg (A : Space3 →L[ℝ] Space3) : 0 ≤ frobeniusInner A A :=
  Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg

theorem frobeniusInner_eq_sum_entries (A B : Space3 →L[ℝ] Space3) :
    frobeniusInner A B =
      ∑ i : Fin 3, ∑ j : Fin 3,
        ⟪stdBasis3 j, A (stdBasis3 i)⟫ * ⟪stdBasis3 j, B (stdBasis3 i)⟫ := by
  rw [frobeniusInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [← sum_stdBasis3_smul (A (stdBasis3 i))]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, inner_stdBasis3_left, inner_stdBasis3_left]

theorem trace_eq_frobeniusInner_id (A : Space3 →L[ℝ] Space3) :
    LinearMap.trace ℝ Space3 A.toLinearMap =
      frobeniusInner (ContinuousLinearMap.id ℝ Space3) A := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.trace,
    frobeniusInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.id_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  rfl

/-- Divergence `∇ · T` of a rank-2 tensor field `T : Space3 → Space3 →L[ℝ] Space3`, contracting
the input basis index `∑ᵢ ∂ᵢ (T eᵢ)`. -/
def divTensor (T : Space3 → Space3 →L[ℝ] Space3) (x : Space3) : Space3 :=
  ∑ i : Fin 3, fderiv ℝ (fun y ↦ T y (stdBasis3 i)) x (stdBasis3 i)

theorem divTensor_def (T : Space3 → Space3 →L[ℝ] Space3) (x : Space3) :
    divTensor T x = ∑ i : Fin 3, fderiv ℝ (fun y ↦ T y (stdBasis3 i)) x (stdBasis3 i) := by
  rfl

theorem divTensor_congr_eventuallyEq {T₁ T₂ : Space3 → Space3 →L[ℝ] Space3} {x : Space3}
    (h : T₁ =ᶠ[𝓝 x] T₂) : divTensor T₁ x = divTensor T₂ x := by
  rw [divTensor_def, divTensor_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (fun y ↦ T₁ y (stdBasis3 i)) =ᶠ[𝓝 x] (fun y ↦ T₂ y (stdBasis3 i)) :=
    h.mono fun y hy ↦ congr_arg (fun L : Space3 →L[ℝ] Space3 ↦ L (stdBasis3 i)) hy
  rw [hi.fderiv_eq]

theorem divTensor_add {T₁ T₂ : Space3 → Space3 →L[ℝ] Space3} {x : Space3}
    (h₁ : DifferentiableAt ℝ T₁ x) (h₂ : DifferentiableAt ℝ T₂ x) :
    divTensor (fun y ↦ T₁ y + T₂ y) x = divTensor T₁ x + divTensor T₂ x := by
  simp only [divTensor_def, add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd₁ : DifferentiableAt ℝ (fun y ↦ T₁ y (stdBasis3 i)) x :=
    h₁.clm_apply (differentiableAt_const (stdBasis3 i))
  have hd₂ : DifferentiableAt ℝ (fun y ↦ T₂ y (stdBasis3 i)) x :=
    h₂.clm_apply (differentiableAt_const (stdBasis3 i))
  have hadd : HasFDerivAt (fun y ↦ T₁ y (stdBasis3 i) + T₂ y (stdBasis3 i))
      (fderiv ℝ (fun y ↦ T₁ y (stdBasis3 i)) x + fderiv ℝ (fun y ↦ T₂ y (stdBasis3 i)) x) x :=
    hd₁.hasFDerivAt.add hd₂.hasFDerivAt
  rw [hadd.fderiv, add_apply]

theorem divTensor_sub {T₁ T₂ : Space3 → Space3 →L[ℝ] Space3} {x : Space3}
    (h₁ : DifferentiableAt ℝ T₁ x) (h₂ : DifferentiableAt ℝ T₂ x) :
    divTensor (fun y ↦ T₁ y - T₂ y) x = divTensor T₁ x - divTensor T₂ x := by
  simp only [divTensor_def, sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd₁ : DifferentiableAt ℝ (fun y ↦ T₁ y (stdBasis3 i)) x :=
    h₁.clm_apply (differentiableAt_const (stdBasis3 i))
  have hd₂ : DifferentiableAt ℝ (fun y ↦ T₂ y (stdBasis3 i)) x :=
    h₂.clm_apply (differentiableAt_const (stdBasis3 i))
  have hsub : HasFDerivAt (fun y ↦ T₁ y (stdBasis3 i) - T₂ y (stdBasis3 i))
      (fderiv ℝ (fun y ↦ T₁ y (stdBasis3 i)) x - fderiv ℝ (fun y ↦ T₂ y (stdBasis3 i)) x) x :=
    hd₁.hasFDerivAt.sub hd₂.hasFDerivAt
  rw [hsub.fderiv, sub_apply]

/-- Divergence of an isotropic scalar multiple `p • I` equals `gradient p`. -/
theorem divTensor_smul_id {p : Space3 → ℝ} {x : Space3} (hp : DifferentiableAt ℝ p x) :
    divTensor (fun y ↦ p y • ContinuousLinearMap.id ℝ Space3) x = ∇ p x := by
  rw [divTensor_def]
  conv_rhs => rw [← sum_stdBasis3_smul (∇ p x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsmul : HasFDerivAt (fun y ↦ p y • stdBasis3 i)
      ((fderiv ℝ p x).smulRight (stdBasis3 i)) x :=
    hp.hasFDerivAt.smul_const (stdBasis3 i)
  simp only [smul_apply, ContinuousLinearMap.id_apply, hsmul.fderiv,
    ContinuousLinearMap.smulRight_apply, ← inner_gradient_left, inner_stdBasis3_right]

/-- Tensor product divergence identity `∇ · (u ⊗ w) = (∇ · u) w + (u · ∇) w`. -/
theorem divTensor_outerProd {u w : Space3 → Space3} {x : Space3}
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) :
    divTensor (fun y ↦ outerProd (u y) (w y)) x =
      TauCeti.PDE.divVec u x • w x + fderiv ℝ w x (u x) := by
  rw [divTensor_def,
    TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ)]
  have hsum :
      ∑ i : Fin 3, fderiv ℝ (fun y ↦ ⟪u y, stdBasis3 i⟫ • w y) x (stdBasis3 i) =
        (∑ i : Fin 3, fderiv ℝ (fun y ↦ ⟪u y, stdBasis3 i⟫) x (stdBasis3 i) • w x) +
          ∑ i : Fin 3, ⟪u x, stdBasis3 i⟫ • fderiv ℝ w x (stdBasis3 i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hui : DifferentiableAt ℝ (fun y ↦ ⟪u y, stdBasis3 i⟫) x :=
      hu.inner ℝ (differentiableAt_const (stdBasis3 i))
    have hprod : HasFDerivAt (fun y ↦ ⟪u y, stdBasis3 i⟫ • w y)
        (⟪u x, stdBasis3 i⟫ • fderiv ℝ w x +
          (fderiv ℝ (fun y ↦ ⟪u y, stdBasis3 i⟫) x).smulRight (w x)) x :=
      hui.hasFDerivAt.smul hw.hasFDerivAt
    rw [hprod.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, add_comm]
  simp only [outerProd_apply]
  rw [hsum, ← Finset.sum_smul]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : (fun y ↦ ⟪u y, stdBasis3 i⟫) = fun y ↦ innerSL ℝ (stdBasis3 i) (u y) := by
      ext y; simp [real_inner_comm]
    have hi : HasFDerivAt (fun y ↦ innerSL ℝ (stdBasis3 i) (u y))
        ((innerSL ℝ (stdBasis3 i)).comp (fderiv ℝ u x)) x :=
      (innerSL ℝ (stdBasis3 i)).hasFDerivAt.comp x hu.hasFDerivAt
    rw [heq, hi.fderiv]
    simp [stdBasis3_def, real_inner_comm]
  · have hlin : ∑ i : Fin 3, ⟪u x, stdBasis3 i⟫ • fderiv ℝ w x (stdBasis3 i) =
        fderiv ℝ w x (∑ i : Fin 3, u x i • stdBasis3 i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContinuousLinearMap.map_smul, inner_stdBasis3_right]
    rw [hlin, sum_stdBasis3_smul]

/-- Product rule `∇ · (Tᵀ v) = (∇v) : T + ⟪v, ∇ · T⟫` connecting tensor divergence and
`frobeniusInner`. -/
theorem divVec_adjoint_apply {T : Space3 → Space3 →L[ℝ] Space3} {v : Space3 → Space3} {x : Space3}
    (hT : DifferentiableAt ℝ T x) (hv : DifferentiableAt ℝ v x) :
    TauCeti.PDE.divVec (fun y ↦ (T y).adjoint (v y)) x =
      frobeniusInner (fderiv ℝ v x) (T x) + ⟪v x, divTensor T x⟫ := by
  rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 3) ℝ),
    frobeniusInner_def, divTensor_def, inner_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hTi : DifferentiableAt ℝ (fun y ↦ T y (stdBasis3 i)) x :=
    hT.clm_apply (differentiableAt_const (stdBasis3 i))
  have hadj : DifferentiableAt ℝ (fun y ↦ (T y).adjoint (v y)) x := by
    change DifferentiableAt ℝ
      (fun y ↦ (ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap (T y)) (v y)) x
    exact ((ContinuousLinearMap.differentiableAt _).comp x hT).clm_apply hv
  have h1 : ⟪fderiv ℝ (fun y ↦ (T y).adjoint (v y)) x (stdBasis3 i), stdBasis3 i⟫ =
      fderiv ℝ (fun y ↦ ⟪(T y).adjoint (v y), stdBasis3 i⟫) x (stdBasis3 i) := by
    have h := (hadj.hasFDerivAt.inner ℝ (hasFDerivAt_const (stdBasis3 i) x)).fderiv
    have happ := congr_arg (fun L ↦ L (stdBasis3 i)) h
    simpa using happ.symm
  have heq : (fun y ↦ ⟪(T y).adjoint (v y), stdBasis3 i⟫) =
      (fun y ↦ ⟪v y, T y (stdBasis3 i)⟫) := by
    ext y
    exact ContinuousLinearMap.adjoint_inner_left (T y) (stdBasis3 i) (v y)
  rw [show EuclideanSpace.basisFun (Fin 3) ℝ i = stdBasis3 i from rfl, h1, heq,
    fderiv_inner_apply ℝ hv hTi, add_comm]

/-- Isotropic Cartesian viscosity 4-tensor contraction `Λ : A` with shear viscosity `η` and bulk
viscosity `ζ`, mapping `A` to `η (A + Aᵀ - (2/3) (tr A) I) + ζ (tr A) I`. -/
def viscousStress (η ζ : ℝ) (A : Space3 →L[ℝ] Space3) : Space3 →L[ℝ] Space3 :=
  η • (A + A.adjoint - (2 / 3 : ℝ) • LinearMap.trace ℝ Space3 A.toLinearMap •
      ContinuousLinearMap.id ℝ Space3) +
    ζ • (LinearMap.trace ℝ Space3 A.toLinearMap • ContinuousLinearMap.id ℝ Space3)

theorem viscousStress_def (η ζ : ℝ) (A : Space3 →L[ℝ] Space3) :
    viscousStress η ζ A =
      η • (A + A.adjoint - (2 / 3 : ℝ) • LinearMap.trace ℝ Space3 A.toLinearMap •
          ContinuousLinearMap.id ℝ Space3) +
        ζ • (LinearMap.trace ℝ Space3 A.toLinearMap • ContinuousLinearMap.id ℝ Space3) := by
  rfl

/-- Coordinate representation of `viscousStress η ζ A` matching
`Λ_{ijkl} = η (δ_{il} δ_{jk} + δ_{jl} δ_{ik} - (2/3) δ_{ij} δ_{kl}) + ζ δ_{ij} δ_{kl}`. -/
theorem viscousStress_entry (η ζ : ℝ) (A : Space3 →L[ℝ] Space3) (i j : Fin 3) :
    ⟪stdBasis3 j, viscousStress η ζ A (stdBasis3 i)⟫ =
      ∑ k : Fin 3, ∑ l : Fin 3,
        (η * ((if i = l ∧ j = k then 1 else 0) + (if j = l ∧ i = k then 1 else 0) -
            (2 / 3 : ℝ) * (if i = j then 1 else 0) * (if k = l then 1 else 0)) +
          ζ * (if i = j then 1 else 0) * (if k = l then 1 else 0)) *
          ⟪stdBasis3 l, A (stdBasis3 k)⟫ := by
  rw [viscousStress_def, trace_eq_frobeniusInner_id, frobeniusInner_def]
  have hadj : ⟪stdBasis3 j, A.adjoint (stdBasis3 i)⟫ = ⟪stdBasis3 i, A (stdBasis3 j)⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
    inner_sub_right, real_inner_smul_right, hadj, inner_stdBasis3_left, stdBasis3_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, stdBasis3_def] <;> ring

/-- The viscous stress tensor `viscousStress η ζ A` is symmetric (self-adjoint). -/
@[simp]
theorem adjoint_viscousStress (η ζ : ℝ) (A : Space3 →L[ℝ] Space3) :
    (viscousStress η ζ A).adjoint = viscousStress η ζ A := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [viscousStress_def, add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_add_right, inner_add_left, inner_sub_right, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  ring

private lemma frobeniusInner_adjoint_right (A B : Space3 →L[ℝ] Space3) :
    frobeniusInner B A.adjoint =
      ∑ i : Fin 3, ∑ j : Fin 3,
        ⟪stdBasis3 j, B (stdBasis3 i)⟫ * ⟪stdBasis3 i, A (stdBasis3 j)⟫ := by
  rw [frobeniusInner_eq_sum_entries]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm (A (stdBasis3 j)) (stdBasis3 i)]

/-- Symmetry of the viscosity 4-tensor quadratic pairing `B : (Λ : A) = A : (Λ : B)`. -/
theorem frobeniusInner_viscousStress_comm (η ζ : ℝ) (A B : Space3 →L[ℝ] Space3) :
    frobeniusInner B (viscousStress η ζ A) = frobeniusInner A (viscousStress η ζ B) := by
  simp only [viscousStress_def, frobeniusInner_add_right, frobeniusInner_smul_right,
    frobeniusInner_sub_right, trace_eq_frobeniusInner_id]
  have hid : ∀ C : Space3 →L[ℝ] Space3,
      frobeniusInner C (ContinuousLinearMap.id ℝ Space3) =
        frobeniusInner (ContinuousLinearMap.id ℝ Space3) C :=
    fun C ↦ frobeniusInner_comm C _
  have hadj : frobeniusInner B A.adjoint = frobeniusInner A B.adjoint := by
    rw [frobeniusInner_adjoint_right, frobeniusInner_adjoint_right, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hid A, hid B, frobeniusInner_comm B A, hadj]
  ring

/-- Decomposition of `A : (Λ : A)` into nonnegative traceless-symmetric shear and bulk squares,
proving `0 ≤ A : (Λ : A)` whenever `0 ≤ η` and `0 ≤ ζ`. -/
theorem frobeniusInner_viscousStress_nonneg {η ζ : ℝ} (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (A : Space3 →L[ℝ] Space3) : 0 ≤ frobeniusInner A (viscousStress η ζ A) := by
  let a : Fin 3 → Fin 3 → ℝ := fun j i ↦ ⟪stdBasis3 j, A (stdBasis3 i)⟫
  have hformula : frobeniusInner A (viscousStress η ζ A) =
      η * ((2 / 3 : ℝ) * ((a 0 0 - a 1 1) ^ 2 + (a 1 1 - a 2 2) ^ 2 + (a 2 2 - a 0 0) ^ 2) +
          (a 0 1 + a 1 0) ^ 2 + (a 0 2 + a 2 0) ^ 2 + (a 1 2 + a 2 1) ^ 2) +
        ζ * (a 0 0 + a 1 1 + a 2 2) ^ 2 := by
    simp only [viscousStress_def, frobeniusInner_add_right, frobeniusInner_smul_right,
      frobeniusInner_sub_right, trace_eq_frobeniusInner_id,
      frobeniusInner_comm A (ContinuousLinearMap.id ℝ Space3)]
    rw [frobeniusInner_eq_sum_entries A A, frobeniusInner_adjoint_right A A,
      frobeniusInner_eq_sum_entries (ContinuousLinearMap.id ℝ Space3) A]
    simp [ContinuousLinearMap.id_apply, stdBasis3_apply, inner_stdBasis3_left, a,
      Fin.sum_univ_three]
    ring
  rw [hformula]
  positivity

@[simp]
theorem viscousStress_add (η ζ : ℝ) (A B : Space3 →L[ℝ] Space3) :
    viscousStress η ζ (A + B) = viscousStress η ζ A + viscousStress η ζ B := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro y
  have htr : LinearMap.trace ℝ Space3 (A + B).toLinearMap =
      LinearMap.trace ℝ Space3 A.toLinearMap + LinearMap.trace ℝ Space3 B.toLinearMap :=
    map_add (LinearMap.trace ℝ Space3) A.toLinearMap B.toLinearMap
  simp only [viscousStress_def, htr, map_add, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, inner_add_right, inner_sub_right, real_inner_smul_right]
  ring

@[simp]
theorem viscousStress_smul (η ζ c : ℝ) (A : Space3 →L[ℝ] Space3) :
    viscousStress η ζ (c • A) = c • viscousStress η ζ A := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro y
  have htr : LinearMap.trace ℝ Space3 (c • A).toLinearMap =
      c * LinearMap.trace ℝ Space3 A.toLinearMap := by
    simp
  have hadj : (c • A).adjoint = c • A.adjoint := by
    simp
  simp only [viscousStress_def, htr, hadj, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, inner_add_right, inner_sub_right, real_inner_smul_right]
  ring

@[simp]
theorem viscousStress_sub (η ζ : ℝ) (A B : Space3 →L[ℝ] Space3) :
    viscousStress η ζ (A - B) = viscousStress η ζ A - viscousStress η ζ B := by
  have hneg : -B = (-1 : ℝ) • B := by simp
  rw [sub_eq_add_neg, hneg, viscousStress_add, viscousStress_smul]
  simp [sub_eq_add_neg]

/-! ### 2. Mixture Thermodynamics -/

/-- Thermodynamic temperature `T = ∂u/∂s` from specific internal energy `u(ρ, s, c)`. -/
def tempFromU (u : ℝ → ℝ → ℝ → ℝ) (ρ s c : ℝ) : ℝ :=
  deriv (fun s' ↦ u ρ s' c) s

theorem tempFromU_def (u : ℝ → ℝ → ℝ → ℝ) (ρ s c : ℝ) :
    tempFromU u ρ s c = deriv (fun s' ↦ u ρ s' c) s := by
  rfl

/-- Thermodynamic pressure `p = ρ² ∂u/∂ρ` from specific internal energy `u(ρ, s, c)`. -/
def pressFromU (u : ℝ → ℝ → ℝ → ℝ) (ρ s c : ℝ) : ℝ :=
  ρ ^ 2 * deriv (fun ρ' ↦ u ρ' s c) ρ

theorem pressFromU_def (u : ℝ → ℝ → ℝ → ℝ) (ρ s c : ℝ) :
    pressFromU u ρ s c = ρ ^ 2 * deriv (fun ρ' ↦ u ρ' s c) ρ := by
  rfl

/-- Chemical potential `μ = ∂u/∂c` from specific internal energy `u(ρ, s, c)`. -/
def chemPotFromU (u : ℝ → ℝ → ℝ → ℝ) (ρ s c : ℝ) : ℝ :=
  deriv (fun c' ↦ u ρ s c') c

theorem chemPotFromU_def (u : ℝ → ℝ → ℝ → ℝ) (ρ s c : ℝ) :
    chemPotFromU u ρ s c = deriv (fun c' ↦ u ρ s c') c := by
  rfl

/-- Specific Helmholtz free energy `f = u - T s`. -/
def helmholtzSpecific (u : ℝ → ℝ → ℝ → ℝ) (ρ s c : ℝ) : ℝ :=
  u ρ s c - tempFromU u ρ s c * s

theorem helmholtzSpecific_def (u : ℝ → ℝ → ℝ → ℝ) (ρ s c : ℝ) :
    helmholtzSpecific u ρ s c = u ρ s c - tempFromU u ρ s c * s := by
  rfl

/-- Modified specific Gibbs free energy `g = u - T s + p / ρ - μ c - ‖v‖² / 2`. -/
def modifiedGibbs (u : ℝ → ℝ → ℝ → ℝ) (v : Space3) (ρ s c : ℝ) : ℝ :=
  u ρ s c - tempFromU u ρ s c * s + pressFromU u ρ s c / ρ - chemPotFromU u ρ s c * c -
    ‖v‖ ^ 2 / 2

theorem modifiedGibbs_def (u : ℝ → ℝ → ℝ → ℝ) (v : Space3) (ρ s c : ℝ) :
    modifiedGibbs u v ρ s c =
      u ρ s c - tempFromU u ρ s c * s + pressFromU u ρ s c / ρ - chemPotFromU u ρ s c * c -
        ‖v‖ ^ 2 / 2 := by
  rfl

/-- Local volumetric energy density `e(m, ρ, c̃, σ) = ‖m‖² / (2 ρ) + ρ u(ρ, σ / ρ, c̃ / ρ)`. -/
def energyDensity (u : ℝ → ℝ → ℝ → ℝ) (m : Space3) (ρ cTilde σ : ℝ) : ℝ :=
  ‖m‖ ^ 2 / (2 * ρ) + ρ * u ρ (σ / ρ) (cTilde / ρ)

theorem energyDensity_def (u : ℝ → ℝ → ℝ → ℝ) (m : Space3) (ρ cTilde σ : ℝ) :
    energyDensity u m ρ cTilde σ = ‖m‖ ^ 2 / (2 * ρ) + ρ * u ρ (σ / ρ) (cTilde / ρ) := by
  rfl

/-- Differential Gibbs relation `du = (p / ρ²) dρ + T ds + μ dc` for a differentiable specific
internal energy `u(ρ, s, c)` at `ρ ≠ 0`. -/
theorem fderiv_internalEnergy_apply {u : ℝ → ℝ → ℝ → ℝ} {ρ s c : ℝ} (hρ : ρ ≠ 0)
    (hu : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) (ρ, s, c))
    (dq : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) (ρ, s, c) dq =
      pressFromU u ρ s c / ρ ^ 2 * dq.1 + tempFromU u ρ s c * dq.2.1 +
        chemPotFromU u ρ s c * dq.2.2 := by
  let U : ℝ × ℝ × ℝ → ℝ := fun q ↦ u q.1 q.2.1 q.2.2
  have h1 : HasDerivAt (fun r ↦ u r s c) (fderiv ℝ U (ρ, s, c) (1, 0, 0)) ρ := by
    have hc : HasDerivAt (fun r : ℝ ↦ (r, s, c)) (1, (0 : ℝ), (0 : ℝ)) ρ :=
      (hasDerivAt_id ρ).prodMk ((hasDerivAt_const ρ s).prodMk (hasDerivAt_const ρ c))
    exact hu.hasFDerivAt.comp_hasDerivAt ρ hc
  have h2 : HasDerivAt (fun s' ↦ u ρ s' c) (fderiv ℝ U (ρ, s, c) (0, 1, 0)) s := by
    have hc : HasDerivAt (fun s' : ℝ ↦ (ρ, s', c)) ((0 : ℝ), 1, (0 : ℝ)) s :=
      (hasDerivAt_const s ρ).prodMk ((hasDerivAt_id s).prodMk (hasDerivAt_const s c))
    exact hu.hasFDerivAt.comp_hasDerivAt s hc
  have h3 : HasDerivAt (fun c' ↦ u ρ s c') (fderiv ℝ U (ρ, s, c) (0, 0, 1)) c := by
    have hc : HasDerivAt (fun c' : ℝ ↦ (ρ, s, c')) ((0 : ℝ), (0 : ℝ), 1) c :=
      (hasDerivAt_const c ρ).prodMk ((hasDerivAt_const c s).prodMk (hasDerivAt_id c))
    exact hu.hasFDerivAt.comp_hasDerivAt c hc
  have hdecomp : dq = dq.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
      dq.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + dq.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [pressFromU_def, tempFromU_def, chemPotFromU_def, h1.deriv, h2.deriv, h3.deriv]
  conv_lhs => rw [hdecomp]
  simp only [map_add, map_smul, smul_eq_mul, U]
  field_simp [hρ]

/-- Total differential of the volumetric energy density
`de = v · dm + g dρ + μ dc̃ + T dσ` (equivalent to `T dσ = de - v · dm - μ dc̃ - g dρ`). -/
theorem hasFDerivAt_energyDensity {u : ℝ → ℝ → ℝ → ℝ} {m : Space3} {ρ cTilde σ : ℝ}
    (hρ : 0 < ρ)
    (hu : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2)
      (ρ, σ / ρ, cTilde / ρ)) :
    HasFDerivAt (fun q : Space3 × ℝ × ℝ × ℝ ↦ energyDensity u q.1 q.2.1 q.2.2.1 q.2.2.2)
      ((innerSL ℝ ((1 / ρ) • m)).comp (ContinuousLinearMap.fst ℝ Space3 (ℝ × ℝ × ℝ)) +
        modifiedGibbs u ((1 / ρ) • m) ρ (σ / ρ) (cTilde / ρ) •
          ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ Space3 (ℝ × ℝ × ℝ))) +
        chemPotFromU u ρ (σ / ρ) (cTilde / ρ) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
              (ContinuousLinearMap.snd ℝ Space3 (ℝ × ℝ × ℝ)))) +
        tempFromU u ρ (σ / ρ) (cTilde / ρ) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
              (ContinuousLinearMap.snd ℝ Space3 (ℝ × ℝ × ℝ)))))
      (m, ρ, cTilde, σ) := by
  have hρ0 : ρ ≠ 0 := hρ.ne'
  let q₀ : Space3 × ℝ × ℝ × ℝ := (m, ρ, cTilde, σ)
  have h1 : HasFDerivAt (fun q : Space3 × ℝ × ℝ × ℝ ↦ q.1)
      (ContinuousLinearMap.fst ℝ Space3 (ℝ × ℝ × ℝ)) q₀ := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : Space3 × ℝ × ℝ × ℝ ↦ q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ Space3 (ℝ × ℝ × ℝ))) q₀ :=
    hasFDerivAt_fst.comp q₀ hasFDerivAt_snd
  have h3 : HasFDerivAt (fun q : Space3 × ℝ × ℝ × ℝ ↦ q.2.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ Space3 (ℝ × ℝ × ℝ)))) q₀ :=
    hasFDerivAt_fst.comp q₀ (hasFDerivAt_snd.comp q₀ hasFDerivAt_snd)
  have h4 : HasFDerivAt (fun q : Space3 × ℝ × ℝ × ℝ ↦ q.2.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ Space3 (ℝ × ℝ × ℝ)))) q₀ :=
    hasFDerivAt_snd.comp q₀ (hasFDerivAt_snd.comp q₀ hasFDerivAt_snd)
  let L₁ : Space3 × ℝ × ℝ × ℝ →L[ℝ] Space3 :=
    ContinuousLinearMap.fst ℝ Space3 (ℝ × ℝ × ℝ)
  have hnorm : HasFDerivAt (fun q : Space3 × ℝ × ℝ × ℝ ↦ ‖q.1‖ ^ 2)
      ((fderivInnerCLM ℝ (m, m)).comp (L₁.prod L₁)) q₀ := by
    have hinner := h1.inner ℝ h1
    have heq : (fun q : Space3 × ℝ × ℝ × ℝ ↦ ⟪q.1, q.1⟫) = fun q ↦ ‖q.1‖ ^ 2 := by
      ext q; exact real_inner_self_eq_norm_sq q.1
    rw [← heq]
    exact hinner
  have hinv_ρ := (hasDerivAt_inv hρ0).comp_hasFDerivAt q₀ h2
  have hinv_2ρ :=
    (hasDerivAt_inv (mul_ne_zero two_ne_zero hρ0)).comp_hasFDerivAt q₀
      ((hasDerivAt_id ρ |>.const_mul 2).comp_hasFDerivAt q₀ h2)
  have hkin := hnorm.mul hinv_2ρ
  have hs_div := h4.mul hinv_ρ
  have hc_div := h3.mul hinv_ρ
  have hmap := h2.prodMk (hs_div.prodMk hc_div)
  have hpot := h2.mul (hu.hasFDerivAt.comp q₀ hmap)
  have htot := hkin.add hpot
  have hfn :
      (fun q : Space3 × ℝ × ℝ × ℝ ↦ energyDensity u q.1 q.2.1 q.2.2.1 q.2.2.2) =
        fun q ↦ ‖q.1‖ ^ 2 * (2 * q.2.1)⁻¹ +
          q.2.1 * u q.2.1 (q.2.2.2 * (q.2.1)⁻¹) (q.2.2.1 * (q.2.1)⁻¹) := by
    ext q
    simp only [energyDensity_def, div_eq_mul_inv]
  rw [hfn]
  refine htot.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro dq
  simp only [add_apply, comp_apply, smul_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', fderivInnerCLM_apply,
    innerSL_apply_apply, smul_eq_mul, Function.comp_apply, Pi.mul_apply, q₀, L₁]
  rw [fderiv_internalEnergy_apply hρ0 hu]
  simp only [modifiedGibbs_def, real_inner_comm dq.1 m, real_inner_smul_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hρ)]
  field_simp [hρ0]
  ring

/-! ### 3. Infinite-Dimensional Fluid Phase Space and Variational Derivatives -/

/-- Eulerian multi-component fluid phase space `(m, ρ, c̃, σ)` on `Space3 = ℝ³`, where `m` is
momentum density, `ρ` is mass density, `c̃` is constituent concentration density, and `σ` is
entropy density. -/
abbrev PhaseSpace : Type :=
  (Space3 → Space3) × (Space3 → ℝ) × (Space3 → ℝ) × (Space3 → ℝ)

/-- Continuity of all four components of a fluid field on `Ω ⊆ Space3`. -/
def ContinuousPhaseFieldOn (Ω : Set Space3) (ψ : PhaseSpace) : Prop :=
  ContinuousOn ψ.1 Ω ∧ ContinuousOn ψ.2.1 Ω ∧ ContinuousOn ψ.2.2.1 Ω ∧ ContinuousOn ψ.2.2.2 Ω

theorem continuousPhaseFieldOn_def (Ω : Set Space3) (ψ : PhaseSpace) :
    ContinuousPhaseFieldOn Ω ψ =
      (ContinuousOn ψ.1 Ω ∧ ContinuousOn ψ.2.1 Ω ∧ ContinuousOn ψ.2.2.1 Ω ∧
        ContinuousOn ψ.2.2.2 Ω) := by
  rfl

@[simp, grind =]
theorem continuousPhaseFieldOn_iff (Ω : Set Space3) (ψ : PhaseSpace) :
    ContinuousPhaseFieldOn Ω ψ ↔
      ContinuousOn ψ.1 Ω ∧ ContinuousOn ψ.2.1 Ω ∧ ContinuousOn ψ.2.2.1 Ω ∧
        ContinuousOn ψ.2.2.2 Ω := by
  rfl

/-- `C^k` smoothness of all four components of a fluid field on `Ω ⊆ Space3`. -/
def SmoothPhaseFieldOn (k : WithTop ℕ∞) (Ω : Set Space3) (ψ : PhaseSpace) : Prop :=
  ContDiffOn ℝ k ψ.1 Ω ∧ ContDiffOn ℝ k ψ.2.1 Ω ∧ ContDiffOn ℝ k ψ.2.2.1 Ω ∧
    ContDiffOn ℝ k ψ.2.2.2 Ω

theorem smoothPhaseFieldOn_def (k : WithTop ℕ∞) (Ω : Set Space3) (ψ : PhaseSpace) :
    SmoothPhaseFieldOn k Ω ψ =
      (ContDiffOn ℝ k ψ.1 Ω ∧ ContDiffOn ℝ k ψ.2.1 Ω ∧ ContDiffOn ℝ k ψ.2.2.1 Ω ∧
        ContDiffOn ℝ k ψ.2.2.2 Ω) := by
  rfl

@[simp, grind =]
theorem smoothPhaseFieldOn_iff (k : WithTop ℕ∞) (Ω : Set Space3) (ψ : PhaseSpace) :
    SmoothPhaseFieldOn k Ω ψ ↔
      ContDiffOn ℝ k ψ.1 Ω ∧ ContDiffOn ℝ k ψ.2.1 Ω ∧ ContDiffOn ℝ k ψ.2.2.1 Ω ∧
        ContDiffOn ℝ k ψ.2.2.2 Ω := by
  rfl

/-- Smooth compactly supported test variation `δψ` supported inside `Ω`. -/
def IsTestVariation (Ω : Set Space3) (δψ : PhaseSpace) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) δψ.1 ∧ ContDiff ℝ (⊤ : ℕ∞) δψ.2.1 ∧
    ContDiff ℝ (⊤ : ℕ∞) δψ.2.2.1 ∧ ContDiff ℝ (⊤ : ℕ∞) δψ.2.2.2 ∧
    HasCompactSupport δψ.1 ∧ HasCompactSupport δψ.2.1 ∧
    HasCompactSupport δψ.2.2.1 ∧ HasCompactSupport δψ.2.2.2 ∧
    tsupport δψ.1 ⊆ Ω ∧ tsupport δψ.2.1 ⊆ Ω ∧
    tsupport δψ.2.2.1 ⊆ Ω ∧ tsupport δψ.2.2.2 ⊆ Ω

theorem isTestVariation_def (Ω : Set Space3) (δψ : PhaseSpace) :
    IsTestVariation Ω δψ =
      (ContDiff ℝ (⊤ : ℕ∞) δψ.1 ∧ ContDiff ℝ (⊤ : ℕ∞) δψ.2.1 ∧
        ContDiff ℝ (⊤ : ℕ∞) δψ.2.2.1 ∧ ContDiff ℝ (⊤ : ℕ∞) δψ.2.2.2 ∧
        HasCompactSupport δψ.1 ∧ HasCompactSupport δψ.2.1 ∧
        HasCompactSupport δψ.2.2.1 ∧ HasCompactSupport δψ.2.2.2 ∧
        tsupport δψ.1 ⊆ Ω ∧ tsupport δψ.2.1 ⊆ Ω ∧
        tsupport δψ.2.2.1 ⊆ Ω ∧ tsupport δψ.2.2.2 ⊆ Ω) := by
  rfl

@[simp, grind =]
theorem isTestVariation_iff (Ω : Set Space3) (δψ : PhaseSpace) :
    IsTestVariation Ω δψ ↔
      ContDiff ℝ (⊤ : ℕ∞) δψ.1 ∧ ContDiff ℝ (⊤ : ℕ∞) δψ.2.1 ∧
        ContDiff ℝ (⊤ : ℕ∞) δψ.2.2.1 ∧ ContDiff ℝ (⊤ : ℕ∞) δψ.2.2.2 ∧
        HasCompactSupport δψ.1 ∧ HasCompactSupport δψ.2.1 ∧
        HasCompactSupport δψ.2.2.1 ∧ HasCompactSupport δψ.2.2.2 ∧
        tsupport δψ.1 ⊆ Ω ∧ tsupport δψ.2.1 ⊆ Ω ∧
        tsupport δψ.2.2.1 ⊆ Ω ∧ tsupport δψ.2.2.2 ⊆ Ω := by
  rfl

/-- Spatial `L²(Ω)` pairing `∫_Ω (ξ_m · δm + ξ_ρ δρ + ξ_{c̃} δc̃ + ξ_σ δσ)` between a variational
derivative field `ξ` and a variation `δψ`. -/
def l2Pairing (Ω : Set Space3) (ξ δψ : PhaseSpace) : ℝ :=
  ∫ x in Ω, (⟪ξ.1 x, δψ.1 x⟫ + ξ.2.1 x * δψ.2.1 x + ξ.2.2.1 x * δψ.2.2.1 x +
    ξ.2.2.2 x * δψ.2.2.2 x)

theorem l2Pairing_def (Ω : Set Space3) (ξ δψ : PhaseSpace) :
    l2Pairing Ω ξ δψ =
      ∫ x in Ω, (⟪ξ.1 x, δψ.1 x⟫ + ξ.2.1 x * δψ.2.1 x + ξ.2.2.1 x * δψ.2.2.1 x +
        ξ.2.2.2 x * δψ.2.2.2 x) := by
  rfl

@[simp, grind =]
theorem l2Pairing_zero_left (Ω : Set Space3) (δψ : PhaseSpace) : l2Pairing Ω 0 δψ = 0 := by
  simp [l2Pairing_def]

@[simp, grind =]
theorem l2Pairing_zero_right (Ω : Set Space3) (ξ : PhaseSpace) : l2Pairing Ω ξ 0 = 0 := by
  simp [l2Pairing_def]

theorem l2Pairing_congr_on {Ω : Set Space3} (hΩ : IsOpen Ω) {ξ₁ ξ₂ : PhaseSpace}
    (h1 : ∀ x ∈ Ω, ξ₁.1 x = ξ₂.1 x) (h2 : ∀ x ∈ Ω, ξ₁.2.1 x = ξ₂.2.1 x)
    (h3 : ∀ x ∈ Ω, ξ₁.2.2.1 x = ξ₂.2.2.1 x) (h4 : ∀ x ∈ Ω, ξ₁.2.2.2 x = ξ₂.2.2.2 x)
    (δψ : PhaseSpace) : l2Pairing Ω ξ₁ δψ = l2Pairing Ω ξ₂ δψ := by
  rw [l2Pairing_def, l2Pairing_def]
  exact setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ by
    rw [h1 x hx, h2 x hx, h3 x hx, h4 x hx]

theorem integrableOn_l2Pairing_integrand {Ω : Set Space3} (hΩ : IsOpen Ω) {ξ δψ : PhaseSpace}
    (hξ : ContinuousPhaseFieldOn Ω ξ) (hδ : IsTestVariation Ω δψ) :
    IntegrableOn (fun x ↦ ⟪ξ.1 x, δψ.1 x⟫ + ξ.2.1 x * δψ.2.1 x + ξ.2.2.1 x * δψ.2.2.1 x +
      ξ.2.2.2 x * δψ.2.2.2 x) Ω volume := by
  rcases hξ with ⟨hξ1, hξ2, hξ3, hξ4⟩
  rcases hδ with ⟨hδ1, hδ2, hδ3, hδ4, hk1, hk2, hk3, hk4, hs1, hs2, hs3, hs4⟩
  have hterm : ∀ {f φ : Space3 → ℝ}, ContinuousOn f Ω → Continuous φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → IntegrableOn (fun x ↦ f x * φ x) Ω volume := by
    intro f φ hf hφc hφk hφs
    have hcont : Continuous (fun x ↦ Ω.indicator f x * φ x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ tsupport φ
      · have hxΩ : x ∈ Ω := hφs hx
        have hev : (fun y ↦ Ω.indicator f y * φ y) =ᶠ[𝓝 x] (fun y ↦ f y * φ y) := by
          filter_upwards [hΩ.mem_nhds hxΩ] with y hy
          simp [Set.indicator_of_mem hy]
        exact ContinuousAt.congr
          ((hf x hxΩ).continuousAt (hΩ.mem_nhds hxΩ) |>.mul hφc.continuousAt) hev.symm
      · have hev : (fun y ↦ Ω.indicator f y * φ y) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        exact continuousAt_const.congr hev.symm
    have hint : Integrable (fun x ↦ Ω.indicator f x * φ x) volume :=
      hcont.integrable_of_hasCompactSupport hφk.mul_left
    exact (integrable_indicator_iff hΩ.measurableSet).mp
      (hint.congr (Filter.Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ Ω <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]))
  have hcomp : ∀ i : Fin 3,
      IntegrableOn (fun x ↦ ⟪ξ.1 x, stdBasis3 i⟫ * ⟪δψ.1 x, stdBasis3 i⟫) Ω volume := by
    intro i
    have hc1 : ContinuousOn (fun x ↦ ⟪ξ.1 x, stdBasis3 i⟫) Ω :=
      hξ1.inner continuousOn_const
    have hc2 : Continuous (fun x ↦ ⟪δψ.1 x, stdBasis3 i⟫) :=
      hδ1.continuous.inner continuous_const
    have hsub : tsupport (fun x ↦ ⟪δψ.1 x, stdBasis3 i⟫) ⊆ tsupport δψ.1 := by
      refine closure_minimal (fun x (hx : ⟪δψ.1 x, stdBasis3 i⟫ ≠ 0) ↦ ?_)
        (isClosed_tsupport δψ.1)
      exact subset_tsupport δψ.1 fun h0 ↦ hx (by simp [h0])
    have hki : HasCompactSupport (fun x ↦ ⟪δψ.1 x, stdBasis3 i⟫) :=
      hk1.isCompact.of_isClosed_subset (isClosed_tsupport _) hsub
    exact hterm hc1 hc2 hki (hsub.trans hs1)
  have h1 : IntegrableOn (fun x ↦ ⟪ξ.1 x, δψ.1 x⟫) Ω volume := by
    have heq : (fun x ↦ ⟪ξ.1 x, δψ.1 x⟫) =
        fun x ↦ ⟪ξ.1 x, stdBasis3 0⟫ * ⟪δψ.1 x, stdBasis3 0⟫ +
          ⟪ξ.1 x, stdBasis3 1⟫ * ⟪δψ.1 x, stdBasis3 1⟫ +
          ⟪ξ.1 x, stdBasis3 2⟫ * ⟪δψ.1 x, stdBasis3 2⟫ := by
      ext x
      conv_lhs => rw [← sum_stdBasis3_smul (ξ.1 x), ← sum_stdBasis3_smul (δψ.1 x)]
      rw [sum_inner]
      have hs : ∀ i : Fin 3, ⟪ξ.1 x i • stdBasis3 i, ∑ j : Fin 3, δψ.1 x j • stdBasis3 j⟫ =
          ⟪ξ.1 x, stdBasis3 i⟫ * ⟪δψ.1 x, stdBasis3 i⟫ := by
        intro i
        rw [real_inner_smul_left, inner_sum]
        simp [real_inner_smul_right, stdBasis3_apply]
      rw [Finset.sum_congr rfl fun i _ ↦ hs i]
      simp only [Fin.sum_univ_three, add_assoc]
    rw [heq]
    exact ((hcomp 0).add (hcomp 1)).add (hcomp 2)
  exact ((h1.add (hterm hξ2 hδ2.continuous hk2 hs2)).add
    (hterm hξ3 hδ3.continuous hk3 hs3)).add (hterm hξ4 hδ4.continuous hk4 hs4)

theorem l2Pairing_add_left {Ω : Set Space3} (hΩ : IsOpen Ω) {ξ₁ ξ₂ δψ : PhaseSpace}
    (h₁ : ContinuousPhaseFieldOn Ω ξ₁) (h₂ : ContinuousPhaseFieldOn Ω ξ₂)
    (hδ : IsTestVariation Ω δψ) :
    l2Pairing Ω (ξ₁ + ξ₂) δψ = l2Pairing Ω ξ₁ δψ + l2Pairing Ω ξ₂ δψ := by
  rw [l2Pairing_def, l2Pairing_def, l2Pairing_def,
    ← integral_add (integrableOn_l2Pairing_integrand hΩ h₁ hδ)
      (integrableOn_l2Pairing_integrand hΩ h₂ hδ)]
  refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_left]
  ring

theorem l2Pairing_smul_left (Ω : Set Space3) (c : ℝ) (ξ δψ : PhaseSpace) :
    l2Pairing Ω (c • ξ) δψ = c * l2Pairing Ω ξ δψ := by
  rw [l2Pairing_def, l2Pairing_def, ← integral_const_mul]
  refine congr_arg (fun f : Space3 → ℝ ↦ ∫ x in Ω, f x) (funext fun x ↦ ?_)
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, real_inner_smul_left, smul_eq_mul]
  ring

theorem l2Pairing_sub_left {Ω : Set Space3} (hΩ : IsOpen Ω) {ξ₁ ξ₂ δψ : PhaseSpace}
    (h₁ : ContinuousPhaseFieldOn Ω ξ₁) (h₂ : ContinuousPhaseFieldOn Ω ξ₂)
    (hδ : IsTestVariation Ω δψ) :
    l2Pairing Ω (ξ₁ - ξ₂) δψ = l2Pairing Ω ξ₁ δψ - l2Pairing Ω ξ₂ δψ := by
  have hneg_cont : ContinuousPhaseFieldOn Ω ((-1 : ℝ) • ξ₂) :=
    ⟨h₂.1.const_smul (-1), h₂.2.1.const_smul (-1), h₂.2.2.1.const_smul (-1),
      h₂.2.2.2.const_smul (-1)⟩
  have hneg : ξ₁ - ξ₂ = ξ₁ + (-1 : ℝ) • ξ₂ := by simp [sub_eq_add_neg]
  rw [hneg, l2Pairing_add_left hΩ h₁ hneg_cont hδ, l2Pairing_smul_left]
  ring

/-- Fundamental lemma of the calculus of variations on an open set `Ω ⊆ Space3`: a continuous
scalar function whose integral against every smooth compactly supported test function in `Ω`
vanishes is identically zero on `Ω`. -/
theorem eq_zero_on_of_forall_setIntegral_mul_eq_zero {Ω : Set Space3} (hΩ : IsOpen Ω)
    {f : Space3 → ℝ} (hf : ContinuousOn f Ω)
    (h : ∀ φ : Space3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x in Ω, f x * φ x = 0) :
    ∀ x ∈ Ω, f x = 0 := by
  have hloc : LocallyIntegrableOn f Ω volume := hf.locallyIntegrableOn hΩ.measurableSet
  have hae : ∀ᵐ x ∂volume, x ∈ Ω → f x = 0 := by
    refine IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hΩ hloc ?_
    intro φ hφ_cd hφ_k hφ_s
    have hset : ∫ x, φ x • f x = ∫ x in Ω, f x * φ x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ ?_]
      · refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
        simp [mul_comm]
      · have hx : x ∉ tsupport φ := fun hmem ↦ hxΩ (hφ_s hmem)
        simp [image_eq_zero_of_notMem_tsupport hx]
    rw [hset]
    exact h φ hφ_cd hφ_k hφ_s
  intro x₀ hx₀
  by_contra hne
  have hnhds : {y : Space3 | f y ≠ 0} ∈ 𝓝 x₀ :=
    ((hf x₀ hx₀).continuousAt (hΩ.mem_nhds hx₀)).eventually_ne hne
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds (hΩ.mem_nhds hx₀))
  have hpos : 0 < volume (Metric.ball x₀ r) := Metric.measure_ball_pos volume x₀ hr
  have hzero : volume (Metric.ball x₀ r) = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp hae)
    exact fun himp ↦ (hball hy).1 (himp (hball hy).2)
  exact hpos.ne' hzero

/-- Fundamental lemma of the calculus of variations on `PhaseSpace`: if `l2Pairing Ω ξ δψ = 0`
for all smooth compactly supported test variations `δψ` in `Ω`, then `ξ = 0` everywhere on `Ω`. -/
theorem eq_zero_on_of_l2Pairing_eq_zero {Ω : Set Space3} (hΩ : IsOpen Ω) {ξ : PhaseSpace}
    (hξ : ContinuousPhaseFieldOn Ω ξ)
    (h : ∀ δψ : PhaseSpace, IsTestVariation Ω δψ → l2Pairing Ω ξ δψ = 0) :
    ∀ x ∈ Ω, ξ.1 x = 0 ∧ ξ.2.1 x = 0 ∧ ξ.2.2.1 x = 0 ∧ ξ.2.2.2 x = 0 := by
  have hz0 : HasCompactSupport (0 : Space3 → ℝ) := HasCompactSupport.zero
  have hzv : HasCompactSupport (0 : Space3 → Space3) := HasCompactSupport.zero
  have hts0 : tsupport (0 : Space3 → ℝ) ⊆ Ω := by simp
  have htsv : tsupport (0 : Space3 → Space3) ⊆ Ω := by simp
  have hm : ∀ i : Fin 3, ∀ x ∈ Ω, ⟪ξ.1 x, stdBasis3 i⟫ = 0 := by
    intro i
    refine eq_zero_on_of_forall_setIntegral_mul_eq_zero hΩ
      (hξ.1.inner continuousOn_const) fun φ hφ_cd hφ_k hφ_s ↦ ?_
    let δψ : PhaseSpace := (fun y ↦ φ y • stdBasis3 i, 0, 0, 0)
    have htest : IsTestVariation Ω δψ := by
      refine ⟨hφ_cd.smul contDiff_const, contDiff_const, contDiff_const, contDiff_const,
        hφ_k.smul_right, hz0, hz0, hz0, ?_, hts0, hts0, hts0⟩
      exact (tsupport_smul_subset_left φ fun _ ↦ stdBasis3 i).trans hφ_s
    have hp := h δψ htest
    simpa [l2Pairing_def, δψ, real_inner_smul_right, mul_comm] using hp
  have hρ : ∀ x ∈ Ω, ξ.2.1 x = 0 := by
    refine eq_zero_on_of_forall_setIntegral_mul_eq_zero hΩ hξ.2.1 fun φ hφ_cd hφ_k hφ_s ↦ ?_
    let δψ : PhaseSpace := (0, φ, 0, 0)
    have htest : IsTestVariation Ω δψ :=
      ⟨contDiff_const, hφ_cd, contDiff_const, contDiff_const, hzv, hφ_k, hz0, hz0,
        htsv, hφ_s, hts0, hts0⟩
    simpa [l2Pairing_def, δψ] using h δψ htest
  have hc : ∀ x ∈ Ω, ξ.2.2.1 x = 0 := by
    refine eq_zero_on_of_forall_setIntegral_mul_eq_zero hΩ hξ.2.2.1 fun φ hφ_cd hφ_k hφ_s ↦ ?_
    let δψ : PhaseSpace := (0, 0, φ, 0)
    have htest : IsTestVariation Ω δψ :=
      ⟨contDiff_const, contDiff_const, hφ_cd, contDiff_const, hzv, hz0, hφ_k, hz0,
        htsv, hts0, hφ_s, hts0⟩
    simpa [l2Pairing_def, δψ] using h δψ htest
  have hσ : ∀ x ∈ Ω, ξ.2.2.2 x = 0 := by
    refine eq_zero_on_of_forall_setIntegral_mul_eq_zero hΩ hξ.2.2.2 fun φ hφ_cd hφ_k hφ_s ↦ ?_
    let δψ : PhaseSpace := (0, 0, 0, φ)
    have htest : IsTestVariation Ω δψ :=
      ⟨contDiff_const, contDiff_const, contDiff_const, hφ_cd, hzv, hz0, hz0, hφ_k,
        htsv, hts0, hts0, hφ_s⟩
    simpa [l2Pairing_def, δψ] using h δψ htest
  intro x hx
  refine ⟨?_, hρ x hx, hc x hx, hσ x hx⟩
  rw [← sum_stdBasis3_smul (ξ.1 x)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← inner_stdBasis3_right (ξ.1 x) i, hm i x hx, zero_smul]

/-- Gâteaux variational derivative relation `δF[ψ; δψ] = ∫_Ω (δF/δψ) · δψ` for a functional
`F : PhaseSpace → ℝ` at `ψ` on `Ω`. -/
def HasVariationalDerivOn (Ω : Set Space3) (F : PhaseSpace → ℝ) (ψ ξ : PhaseSpace) : Prop :=
  ContinuousPhaseFieldOn Ω ξ ∧
    ∀ δψ : PhaseSpace, IsTestVariation Ω δψ →
      HasDerivAt (fun ε : ℝ ↦ F (ψ + ε • δψ)) (l2Pairing Ω ξ δψ) 0

theorem hasVariationalDerivOn_def (Ω : Set Space3) (F : PhaseSpace → ℝ) (ψ ξ : PhaseSpace) :
    HasVariationalDerivOn Ω F ψ ξ =
      (ContinuousPhaseFieldOn Ω ξ ∧
        ∀ δψ : PhaseSpace, IsTestVariation Ω δψ →
          HasDerivAt (fun ε : ℝ ↦ F (ψ + ε • δψ)) (l2Pairing Ω ξ δψ) 0) := by
  rfl

@[simp, grind =]
theorem hasVariationalDerivOn_iff (Ω : Set Space3) (F : PhaseSpace → ℝ) (ψ ξ : PhaseSpace) :
    HasVariationalDerivOn Ω F ψ ξ ↔
      ContinuousPhaseFieldOn Ω ξ ∧
        ∀ δψ : PhaseSpace, IsTestVariation Ω δψ →
          HasDerivAt (fun ε : ℝ ↦ F (ψ + ε • δψ)) (l2Pairing Ω ξ δψ) 0 := by
  rfl

/-- Uniqueness of continuous variational derivatives on an open domain `Ω ⊆ Space3`. -/
theorem HasVariationalDerivOn.eq_on {Ω : Set Space3} (hΩ : IsOpen Ω) {F : PhaseSpace → ℝ}
    {ψ ξ₁ ξ₂ : PhaseSpace} (h₁ : HasVariationalDerivOn Ω F ψ ξ₁)
    (h₂ : HasVariationalDerivOn Ω F ψ ξ₂) :
    ∀ x ∈ Ω, ξ₁.1 x = ξ₂.1 x ∧ ξ₁.2.1 x = ξ₂.2.1 x ∧ ξ₁.2.2.1 x = ξ₂.2.2.1 x ∧
      ξ₁.2.2.2 x = ξ₂.2.2.2 x := by
  have hdiff_cont : ContinuousPhaseFieldOn Ω (ξ₁ - ξ₂) :=
    ⟨h₁.1.1.sub h₂.1.1, h₁.1.2.1.sub h₂.1.2.1, h₁.1.2.2.1.sub h₂.1.2.2.1,
      h₁.1.2.2.2.sub h₂.1.2.2.2⟩
  have hz := eq_zero_on_of_l2Pairing_eq_zero hΩ hdiff_cont fun δψ hδ ↦ by
    rw [l2Pairing_sub_left hΩ h₁.1 h₂.1 hδ]
    exact sub_eq_zero.mpr ((h₁.2 δψ hδ).unique (h₂.2 δψ hδ))
  intro x hx
  rcases hz x hx with ⟨e1, e2, e3, e4⟩
  exact ⟨sub_eq_zero.mp e1, sub_eq_zero.mp e2, sub_eq_zero.mp e3, sub_eq_zero.mp e4⟩

/-- Canonical variational derivative `δF / δψ` of `F : PhaseSpace → ℝ` at `ψ` on `Ω`
(defaulting to `0` if no continuous variational derivative exists). -/
def variationalDeriv (Ω : Set Space3) (F : PhaseSpace → ℝ) (ψ : PhaseSpace) : PhaseSpace :=
  by classical exact if h : ∃ ξ, HasVariationalDerivOn Ω F ψ ξ then Classical.choose h else 0

theorem variationalDeriv_def (Ω : Set Space3) (F : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    variationalDeriv Ω F ψ = by
      classical
      exact if h : ∃ ξ, HasVariationalDerivOn Ω F ψ ξ then Classical.choose h else 0 := by
  rfl

/-- If `HasVariationalDerivOn Ω F ψ ξ` holds on an open domain `Ω`, then `variationalDeriv Ω F ψ`
itself satisfies `HasVariationalDerivOn Ω F ψ` and agrees with `ξ` on a neighborhood of every
point `x ∈ Ω` (so all spatial derivatives coincide on `Ω`). -/
theorem HasVariationalDerivOn.variationalDeriv_eq_on {Ω : Set Space3} (hΩ : IsOpen Ω)
    {F : PhaseSpace → ℝ} {ψ ξ : PhaseSpace} (h : HasVariationalDerivOn Ω F ψ ξ) :
    ∀ x ∈ Ω,
      (variationalDeriv Ω F ψ).1 x = ξ.1 x ∧
        (variationalDeriv Ω F ψ).2.1 x = ξ.2.1 x ∧
        (variationalDeriv Ω F ψ).2.2.1 x = ξ.2.2.1 x ∧
        (variationalDeriv Ω F ψ).2.2.2 x = ξ.2.2.2 x := by
  classical
  have hex : ∃ ζ, HasVariationalDerivOn Ω F ψ ζ := ⟨ξ, h⟩
  have hspec : HasVariationalDerivOn Ω F ψ (variationalDeriv Ω F ψ) := by
    rw [variationalDeriv_def]
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  exact hspec.eq_on hΩ h

theorem HasVariationalDerivOn.eventuallyEq_of_mem {Ω : Set Space3} (hΩ : IsOpen Ω)
    {F : PhaseSpace → ℝ} {ψ ξ : PhaseSpace} (h : HasVariationalDerivOn Ω F ψ ξ)
    {x : Space3} (hx : x ∈ Ω) :
    (variationalDeriv Ω F ψ).1 =ᶠ[𝓝 x] ξ.1 ∧
      (variationalDeriv Ω F ψ).2.1 =ᶠ[𝓝 x] ξ.2.1 ∧
      (variationalDeriv Ω F ψ).2.2.1 =ᶠ[𝓝 x] ξ.2.2.1 ∧
      (variationalDeriv Ω F ψ).2.2.2 =ᶠ[𝓝 x] ξ.2.2.2 := by
  have heq := h.variationalDeriv_eq_on hΩ
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hΩ.mem_nhds hx] with y hy using (heq y hy).1
  · filter_upwards [hΩ.mem_nhds hx] with y hy using (heq y hy).2.1
  · filter_upwards [hΩ.mem_nhds hx] with y hy using (heq y hy).2.2.1
  · filter_upwards [hΩ.mem_nhds hx] with y hy using (heq y hy).2.2.2

theorem HasVariationalDerivOn.const (Ω : Set Space3) (c : ℝ) (ψ : PhaseSpace) :
    HasVariationalDerivOn Ω (fun _ ↦ c) ψ 0 := by
  refine ⟨⟨continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const⟩, ?_⟩
  intro δψ _
  simpa [l2Pairing_zero_left] using hasDerivAt_const (0 : ℝ) c

theorem HasVariationalDerivOn.add {Ω : Set Space3} (hΩ : IsOpen Ω) {F G : PhaseSpace → ℝ}
    {ψ ξF ξG : PhaseSpace} (hF : HasVariationalDerivOn Ω F ψ ξF)
    (hG : HasVariationalDerivOn Ω G ψ ξG) :
    HasVariationalDerivOn Ω (fun φ ↦ F φ + G φ) ψ (ξF + ξG) := by
  refine ⟨⟨hF.1.1.add hG.1.1, hF.1.2.1.add hG.1.2.1, hF.1.2.2.1.add hG.1.2.2.1,
    hF.1.2.2.2.add hG.1.2.2.2⟩, fun δψ hδ ↦ ?_⟩
  rw [l2Pairing_add_left hΩ hF.1 hG.1 hδ]
  exact (hF.2 δψ hδ).add (hG.2 δψ hδ)

theorem HasVariationalDerivOn.const_smul (Ω : Set Space3) (c : ℝ) {F : PhaseSpace → ℝ}
    {ψ ξ : PhaseSpace} (hF : HasVariationalDerivOn Ω F ψ ξ) :
    HasVariationalDerivOn Ω (fun φ ↦ c * F φ) ψ (c • ξ) := by
  refine ⟨⟨hF.1.1.const_smul c, hF.1.2.1.const_smul c, hF.1.2.2.1.const_smul c,
    hF.1.2.2.2.const_smul c⟩, fun δψ hδ ↦ ?_⟩
  rw [l2Pairing_smul_left]
  exact (hF.2 δψ hδ).const_mul c

/-- Leibniz product rule for the variational derivative of a pointwise product
`(F * G) ψ = F ψ * G ψ` of two scalar functionals on `PhaseSpace`. -/
theorem HasVariationalDerivOn.mul {Ω : Set Space3} (hΩ : IsOpen Ω) {F G : PhaseSpace → ℝ}
    {ψ ξF ξG : PhaseSpace} (hF : HasVariationalDerivOn Ω F ψ ξF)
    (hG : HasVariationalDerivOn Ω G ψ ξG) :
    HasVariationalDerivOn Ω (fun φ ↦ F φ * G φ) ψ (G ψ • ξF + F ψ • ξG) := by
  have h1 : ContinuousPhaseFieldOn Ω (G ψ • ξF) :=
    ⟨hF.1.1.const_smul _, hF.1.2.1.const_smul _, hF.1.2.2.1.const_smul _,
      hF.1.2.2.2.const_smul _⟩
  have h2 : ContinuousPhaseFieldOn Ω (F ψ • ξG) :=
    ⟨hG.1.1.const_smul _, hG.1.2.1.const_smul _, hG.1.2.2.1.const_smul _,
      hG.1.2.2.2.const_smul _⟩
  refine ⟨⟨h1.1.add h2.1, h1.2.1.add h2.2.1, h1.2.2.1.add h2.2.2.1, h1.2.2.2.add h2.2.2.2⟩,
    fun δψ hδ ↦ ?_⟩
  rw [l2Pairing_add_left hΩ h1 h2 hδ, l2Pairing_smul_left, l2Pairing_smul_left]
  have hp : HasDerivAt (fun ε : ℝ ↦ F (ψ + ε • δψ) * G (ψ + ε • δψ))
      (l2Pairing Ω ξF δψ * G (ψ + (0 : ℝ) • δψ) +
        F (ψ + (0 : ℝ) • δψ) * l2Pairing Ω ξG δψ) 0 :=
    (hF.2 δψ hδ).mul (hG.2 δψ hδ)
  simpa only [zero_smul, add_zero, mul_comm] using hp

/-! ### 4. Anisotropic Surface Energy Functions -/

/-- A positively 1-homogeneous surface-energy anisotropy function `Γ : Space3 → ℝ` whose square is
`C²` on `Space3` and which is differentiable away from the origin. -/
def IsAnisotropyFunction (Γ : Space3 → ℝ) : Prop :=
  (∀ (p : Space3) (t : ℝ), 0 < t → Γ (t • p) = t * Γ p) ∧
    ContDiff ℝ 2 (fun p ↦ Γ p ^ 2) ∧
    ∀ p : Space3, p ≠ 0 → DifferentiableAt ℝ Γ p

theorem isAnisotropyFunction_def (Γ : Space3 → ℝ) :
    IsAnisotropyFunction Γ =
      ((∀ (p : Space3) (t : ℝ), 0 < t → Γ (t • p) = t * Γ p) ∧
        ContDiff ℝ 2 (fun p ↦ Γ p ^ 2) ∧
        ∀ p : Space3, p ≠ 0 → DifferentiableAt ℝ Γ p) := by
  rfl

@[simp, grind =]
theorem isAnisotropyFunction_iff (Γ : Space3 → ℝ) :
    IsAnisotropyFunction Γ ↔
      (∀ (p : Space3) (t : ℝ), 0 < t → Γ (t • p) = t * Γ p) ∧
        ContDiff ℝ 2 (fun p ↦ Γ p ^ 2) ∧
        ∀ p : Space3, p ≠ 0 → DifferentiableAt ℝ Γ p := by
  rfl

theorem IsAnisotropyFunction.apply_zero {Γ : Space3 → ℝ} (hΓ : IsAnisotropyFunction Γ) :
    Γ 0 = 0 := by
  have h := hΓ.1 0 2 zero_lt_two
  rw [smul_zero] at h
  linarith

/-- Euler's homogeneous function identity `Γ(p) = ⟪p, ∇Γ(p)⟫` for all `p : Space3`. -/
theorem IsAnisotropyFunction.euler_eq {Γ : Space3 → ℝ} (hΓ : IsAnisotropyFunction Γ)
    (p : Space3) : Γ p = ⟪p, ∇ Γ p⟫ := by
  by_cases hp : p = 0
  · subst hp
    rw [hΓ.apply_zero, inner_zero_left]
  · have h1 : HasDerivAt (fun t : ℝ ↦ Γ (t • p)) (fderiv ℝ Γ p p) 1 := by
      have hc : HasDerivAt (fun t : ℝ ↦ t • p) p 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const p
      have hf : HasFDerivAt Γ (fderiv ℝ Γ p) ((1 : ℝ) • p) := by
        rw [one_smul]
        exact (hΓ.2.2 p hp).hasFDerivAt
      exact hf.comp_hasDerivAt 1 hc
    have h2 : HasDerivAt (fun t : ℝ ↦ Γ (t • p)) (Γ p) 1 := by
      have hev : (fun t : ℝ ↦ Γ (t • p)) =ᶠ[𝓝 (1 : ℝ)] (fun t : ℝ ↦ t * Γ p) := by
        filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht using hΓ.1 p t ht
      have hmul : HasDerivAt (fun t : ℝ ↦ t * Γ p) (Γ p) 1 :=
        ((hasDerivAt_id (1 : ℝ)).mul_const (Γ p)).congr_deriv (one_mul _)
      exact hmul.congr_of_eventuallyEq hev
    rw [real_inner_comm, inner_gradient_left, ← h1.unique h2]

/-- Degree-zero homogeneity `∇Γ(t • p) = ∇Γ(p)` for `t > 0` and `p ≠ 0`. -/
theorem IsAnisotropyFunction.gradient_smul_pos {Γ : Space3 → ℝ} (hΓ : IsAnisotropyFunction Γ)
    {p : Space3} (hp : p ≠ 0) {t : ℝ} (ht : 0 < t) : ∇ Γ (t • p) = ∇ Γ p := by
  apply ext_inner_right ℝ
  intro v
  have htp : t • p ≠ 0 := smul_ne_zero ht.ne' hp
  have h1 : HasFDerivAt (fun q : Space3 ↦ Γ (t • q))
      ((fderiv ℝ Γ (t • p)).comp (t • ContinuousLinearMap.id ℝ Space3)) p :=
    (hΓ.2.2 (t • p) htp).hasFDerivAt.comp p
      (t • ContinuousLinearMap.id ℝ Space3).hasFDerivAt
  have h2 : HasFDerivAt (fun q : Space3 ↦ Γ (t • q)) (t • fderiv ℝ Γ p) p := by
    have heq : (fun q : Space3 ↦ Γ (t • q)) = (fun q : Space3 ↦ t * Γ q) := by
      ext q; exact hΓ.1 q t ht
    rw [heq]
    simpa [smul_eq_mul] using (hΓ.2.2 p hp).hasFDerivAt.const_mul t
  have heq := congr_arg (fun L : Space3 →L[ℝ] ℝ ↦ L v) (h1.unique h2)
  simp only [comp_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    ← inner_gradient_left] at heq
  rw [inner_smul_right] at heq
  exact mul_left_cancel₀ ht.ne' heq

/-- Hessian null-eigenvector relation `(D(∇Γ)(p)) p = 0` away from the origin. -/
theorem IsAnisotropyFunction.hessian_apply_self_eq_zero {Γ : Space3 → ℝ}
    (hΓ : IsAnisotropyFunction Γ) {p : Space3} (hp : p ≠ 0)
    (h2 : DifferentiableAt ℝ (∇ Γ) p) : fderiv ℝ (∇ Γ) p p = 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ ∇ Γ (t • p)) (fderiv ℝ (∇ Γ) p p) 1 := by
    have hc : HasDerivAt (fun t : ℝ ↦ t • p) p 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const p
    have hf : HasFDerivAt (∇ Γ) (fderiv ℝ (∇ Γ) p) ((1 : ℝ) • p) := by
      rw [one_smul]
      exact h2.hasFDerivAt
    exact hf.comp_hasDerivAt 1 hc
  have hconst : HasDerivAt (fun t : ℝ ↦ ∇ Γ (t • p)) 0 1 := by
    have hev : (fun t : ℝ ↦ ∇ Γ (t • p)) =ᶠ[𝓝 (1 : ℝ)] (fun _ : ℝ ↦ ∇ Γ p) := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht using hΓ.gradient_smul_pos hp ht
    exact (hasDerivAt_const (1 : ℝ) (∇ Γ p)).congr_of_eventuallyEq hev
  exact h1.unique hconst

/-- Global gradient identity `∇((1/2) Γ²)(p) = Γ(p) • ∇Γ(p)` on all of `Space3`
(including `p = 0`). -/
theorem IsAnisotropyFunction.gradient_half_sq_eq {Γ : Space3 → ℝ}
    (hΓ : IsAnisotropyFunction Γ) (p : Space3) :
    ∇ (fun q ↦ (1 / 2 : ℝ) * Γ q ^ 2) p = Γ p • ∇ Γ p := by
  by_cases hp : p = 0
  · subst hp
    rw [hΓ.apply_zero, zero_smul]
    have hmin : IsLocalMin (fun q : Space3 ↦ (1 / 2 : ℝ) * Γ q ^ 2) 0 := by
      refine Filter.Eventually.of_forall fun q ↦ ?_
      simp only [hΓ.apply_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left, hmin.fderiv_eq_zero, zero_apply, inner_zero_left]
  · have hsq : HasFDerivAt (fun q : Space3 ↦ (1 / 2 : ℝ) * Γ q ^ 2)
        (Γ p • fderiv ℝ Γ p) p := by
      have hd : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) (Γ p) (Γ p) := by
        simpa [pow_one] using ((hasDerivAt_pow 2 (Γ p)).const_mul (1 / 2 : ℝ))
      exact hd.comp_hasFDerivAt p (hΓ.2.2 p hp).hasFDerivAt
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left, hsq.fderiv, smul_apply, smul_eq_mul, inner_smul_left,
      inner_gradient_left, RCLike.conj_to_real]

/-- Isotropic surface energy `Γ(p) = ‖p‖` satisfies `IsAnisotropyFunction`. -/
theorem isAnisotropyFunction_norm : IsAnisotropyFunction (fun p : Space3 ↦ ‖p‖) := by
  refine ⟨fun p t ht ↦ ?_, ?_, ?_⟩
  · dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  · have heq : (fun p : Space3 ↦ ‖p‖ ^ 2) = fun p : Space3 ↦ ⟪p, p⟫ := by
      ext p; exact (real_inner_self_eq_norm_sq p).symm
    rw [heq]
    exact contDiff_id.inner ℝ contDiff_id
  · intro p hp
    exact (TauCeti.hasFDerivAt_norm_of_ne hp).differentiableAt

/-- For isotropic surface energy `Γ(p) = ‖p‖` and `p ≠ 0`, `ξ(p) = ∇Γ(p) = ‖p‖⁻¹ • p`. -/
theorem gradient_norm_of_ne_zero {p : Space3} (hp : p ≠ 0) :
    ∇ (fun q : Space3 ↦ ‖q‖) p = ‖p‖⁻¹ • p := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, (TauCeti.hasFDerivAt_norm_of_ne hp).fderiv, smul_apply,
    innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]

/-- Anisotropic quadratic surface energy `Γ_A(p) = √⟪p, A p⟫` for any positive-definite operator
`A : Space3 →L[ℝ] Space3` satisfies `IsAnisotropyFunction`. -/
theorem isAnisotropyFunction_quadNorm {A : Space3 →L[ℝ] Space3}
    (hpos : ∀ p : Space3, p ≠ 0 → 0 < ⟪p, A p⟫) :
    IsAnisotropyFunction (fun p : Space3 ↦ Real.sqrt ⟪p, A p⟫) := by
  have hnonneg : ∀ p : Space3, 0 ≤ ⟪p, A p⟫ := fun p ↦ by
    by_cases hp : p = 0
    · subst hp; simp
    · exact (hpos p hp).le
  refine ⟨fun p t ht ↦ ?_, ?_, ?_⟩
  · dsimp only
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  · have heq : (fun p : Space3 ↦ (Real.sqrt ⟪p, A p⟫) ^ 2) = fun p ↦ ⟪p, A p⟫ := by
      ext p; exact Real.sq_sqrt (hnonneg p)
    rw [heq]
    exact contDiff_id.inner ℝ A.contDiff
  · intro p hp
    have hq : DifferentiableAt ℝ (fun q : Space3 ↦ ⟪q, A q⟫) p :=
      differentiableAt_id.inner ℝ A.differentiableAt
    exact (Real.hasDerivAt_sqrt (hpos p hp).ne').differentiableAt.comp p hq

end

end Papers.arxiv_2402_11116
