module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zhang, Bing-Zhao Li, "The Graph
   Fractional Fourier Transform in Hilbert Space", arXiv:2403.10527 (v4),
   https://arxiv.org/abs/2403.10527. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.HilbertTensorProduct
public import PaperLib.Analysis.Spectral.UnitaryPower
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic

/-!
# Hilbert Space Graph Fractional Fourier Transform: Core Definitions

Core definitions and API for Yu Zhang and Bing-Zhao Li, *"The Graph Fractional Fourier Transform
in Hilbert Space"* (`arXiv:2403.10527v4`, Sections II–IV.1).

We model vertex-indexed Hilbert-space graph signals `f : V → H` on canonical shared carriers via
`SignalSpace H V := PiLp 2 (fun _ : V ↦ H)` and the completed tensor product
`SignalTen H V := InnerProductSpace.HilbertTensorProduct ℂ H (EuclideanSpace ℂ V)`, linked by the
explicit unitary equivalence `signalToTensorEquiv`. Fractional transforms in both factors are
instantiated via `ContinuousLinearMap.circlePow` from `PaperLib.Analysis.Spectral.UnitaryPower`.

## Main declarations

- `SignalSpace`, `SignalTen`, `signalToTensorEquiv`, `signalToTensorEquiv_apply`,
  `signalToTensorEquiv_symm_tmulH`, `inner_tmulH_basis_signalToTensorEquiv`,
  `inner_basis_signalToTensorEquiv_symm`, `inner_signalToTensorEquiv`,
  `separableSpace_signalSpace`, `separableSpace_signalTen`.
- `hilbertTransformEquiv`, `hilbertTransformOp`, `hilbertTransformOp_mem_unitary`,
  `dfrftOp`, `dfrftEquiv`, `psiRot`, `inner_psiRot_eq_repr_dfrftOp`.
- `gftG`, `gftGOp`, `gftGOp_mem_unitary`, `gfrftOp`, `gfrftEquiv`, `phiRot`,
  `gfrftOp_eq_dfrftOp`, `phiRot_eq_psiRot`, `inner_phiRot_eq_gfrftOp`.
- `tenBasis`, `signalBasis`, `hgfrftTenOp`, `hgfrftOp`, `hgfrftEquiv`, `hgfrftCoeff`,
  `hgftOp`, `hgftCoeff`, `partialDFRFTOp`, `partialDFRFTVec`, `partialGFRFTOp`,
  `partialGFRFTVec`, `signalProductEquiv`, `toEuclideanCLM_kronecker_eq_hgfrftOp`.
- `shiftH`, `shiftG`, `jointShift`, `IsShiftInvariant`, `IsWeaklyShiftInvariant`,
  `IsSignalShiftInvariant`, `IsSignalWeaklyShiftInvariant`.

## Source correspondence

Corresponds to `bare_jrnl_new_sample4.tex`:
- Section II.1: `SignalSpace`, `SignalTen`,
  `signalToTensorEquiv`, `inner_signalToTensorEquiv`.
- Section II.2–II.3:
  `gftG`, `gftGOp`, `gfrftOp`, `phiRot`.
- Section III.1: `hilbertTransformOp`, `dfrftOp`, `psiRot`, `tenBasis`, `signalBasis`,
  `hgfrftOp`, `hgfrftCoeff`, `partialDFRFTOp`, `partialDFRFTVec`, `partialGFRFTOp`,
  `partialGFRFTVec`, `signalProductEquiv`, `toEuclideanCLM_kronecker_eq_hgfrftOp`.
- Section IV.1 (`\label{lem1}` definitions): `IsShiftInvariant`, `IsWeaklyShiftInvariant`,
  `IsSignalShiftInvariant`, `IsSignalWeaklyShiftInvariant`.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_10527

open Complex InnerProductSpace
open scoped InnerProductSpace Kronecker Matrix TensorProduct

section SignalSpaces

/-- The Hilbert space `S(H, G)` of `L²`-normed graph signals `f : V → H` valued in `H`. -/
abbrev SignalSpace (H V : Type*) : Type _ :=
  PiLp 2 (fun _ : V ↦ H)

/-- The Hilbert space tensor product `H ⊗ ℂ^V` (`EuclideanSpace ℂ V`). -/
abbrev SignalTen (H V : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype V] : Type _ :=
  HilbertTensorProduct ℂ H (EuclideanSpace ℂ V)

private lemma coe_lie_clm {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) (x : E) :
    ((e : E →L[ℂ] F) x) = e x :=
  rfl

private lemma tmulH_sum_right {H V ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype V] (x : H) (s : Finset ι) (y : ι → EuclideanSpace ℂ V) :
    tmulH ℂ x (∑ i ∈ s, y i) = ∑ i ∈ s, tmulH ℂ x (y i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tmulH_zero_right]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tmulH_add_right, ih]

private def signalToAlgTensor (H V : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype V] [DecidableEq V] :
    SignalSpace H V →ₗᵢ[ℂ] (H ⊗[ℂ] EuclideanSpace ℂ V) where
  toFun f := ∑ v : V, f v ⊗ₜ[ℂ] EuclideanSpace.basisFun V ℂ v
  map_add' f g := by
    simp only [PiLp.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [PiLp.smul_apply, TensorProduct.smul_tmul', RingHom.id_apply, Finset.smul_sum]
  norm_map' f := by
    have hsq : ‖∑ v : V, f v ⊗ₜ[ℂ] EuclideanSpace.basisFun V ℂ v‖ ^ 2 = ‖f‖ ^ 2 := by
      have hinner :
          ⟪∑ v : V, f v ⊗ₜ[ℂ] EuclideanSpace.basisFun V ℂ v,
            ∑ v : V, f v ⊗ₜ[ℂ] EuclideanSpace.basisFun V ℂ v⟫_ℂ =
            ((‖f‖ ^ 2 : ℝ) : ℂ) := by
        rw [sum_inner]
        simp_rw [inner_sum, TensorProduct.inner_tmul]
        have horth : ∀ v w : V,
            ⟪EuclideanSpace.basisFun V ℂ v, EuclideanSpace.basisFun V ℂ w⟫_ℂ =
              if v = w then (1 : ℂ) else 0 :=
          fun v w ↦ orthonormal_iff_ite.mp (EuclideanSpace.basisFun V ℂ).orthonormal v w
        rw [PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum]
        simp only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
        rfl
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at hinner
      exact Complex.ofReal_injective hinner
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma signalToAlgTensor_surjective (H V : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype V] [DecidableEq V] :
    Function.Surjective (signalToAlgTensor H V) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    refine ⟨WithLp.toLp 2 (fun v : V ↦ y v • x), ?_⟩
    change (∑ v : V, (y v • x) ⊗ₜ[ℂ] EuclideanSpace.basisFun V ℂ v) = x ⊗ₜ[ℂ] y
    simp_rw [TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
    congr 1
    simpa only [EuclideanSpace.basisFun_inner] using (EuclideanSpace.basisFun V ℂ).sum_repr' y
  | add a b ha hb =>
    rcases ha with ⟨fa, rfl⟩
    rcases hb with ⟨fb, rfl⟩
    exact ⟨fa + fb, map_add _ _ _⟩

private lemma denseRange_toCompl_signalToAlgTensor (H V : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype V] [DecidableEq V] :
    DenseRange ((UniformSpace.Completion.toComplₗᵢ :
      (H ⊗[ℂ] EuclideanSpace ℂ V) →ₗᵢ[ℂ] SignalTen H V).comp (signalToAlgTensor H V)) := by
  have hrange :
      Set.range ((UniformSpace.Completion.toComplₗᵢ :
        (H ⊗[ℂ] EuclideanSpace ℂ V) →ₗᵢ[ℂ] SignalTen H V).comp (signalToAlgTensor H V)) =
        Set.range (UniformSpace.Completion.toComplₗᵢ :
          (H ⊗[ℂ] EuclideanSpace ℂ V) →ₗᵢ[ℂ] SignalTen H V) := by
    ext w
    simp only [Set.mem_range, LinearIsometry.coe_comp, Function.comp_apply]
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨signalToAlgTensor H V f, rfl⟩
    · rintro ⟨z, rfl⟩
      rcases signalToAlgTensor_surjective H V z with ⟨f, rfl⟩
      exact ⟨f, rfl⟩
  change Dense _
  rw [hrange, UniformSpace.Completion.coe_toComplₗᵢ]
  exact UniformSpace.Completion.denseRange_coe

/-- The canonical unitary isomorphism `φ : S(H, G) ≃ₗᵢ[ℂ] H ⊗ ℂ^V` defined by
`φ(f) = ∑ v, f(v) ⊗ e_v` (`bare_jrnl_new_sample4.tex`, Eq. `\label{varphi}`). -/
def signalToTensorEquiv (H V : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Fintype V] [DecidableEq V] :
    SignalSpace H V ≃ₗᵢ[ℂ] SignalTen H V :=
  LinearIsometryEquiv.ofSurjective
    ((UniformSpace.Completion.toComplₗᵢ :
      (H ⊗[ℂ] EuclideanSpace ℂ V) →ₗᵢ[ℂ] SignalTen H V).comp (signalToAlgTensor H V)) <| by
    rw [← Set.range_eq_univ,
      ← (denseRange_toCompl_signalToAlgTensor H V).closure_range, IsClosed.closure_eq]
    exact ((UniformSpace.Completion.toComplₗᵢ :
      (H ⊗[ℂ] EuclideanSpace ℂ V) →ₗᵢ[ℂ] SignalTen H V).comp
      (signalToAlgTensor H V)).isometry.isUniformInducing.isComplete_range.isClosed

private lemma signalToTensorEquiv_apply_priv {H V : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype V] [DecidableEq V] (f : SignalSpace H V) :
    signalToTensorEquiv H V f = ∑ v : V, tmulH ℂ (f v) (EuclideanSpace.basisFun V ℂ v) := by
  change (UniformSpace.Completion.toComplₗᵢ :
    (H ⊗[ℂ] EuclideanSpace ℂ V) →ₗᵢ[ℂ] SignalTen H V)
    (∑ v : V, f v ⊗ₜ[ℂ] EuclideanSpace.basisFun V ℂ v) = _
  rw [map_sum]
  rfl

/-- Explicit expansion of `signalToTensorEquiv`:
`φ(f) = ∑ v, tmulH ℂ (f v) (EuclideanSpace.basisFun V ℂ v)`. -/
@[simp, grind =]
theorem signalToTensorEquiv_apply {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Fintype V] [DecidableEq V] (f : SignalSpace H V) :
    signalToTensorEquiv H V f = ∑ v : V, tmulH ℂ (f v) (EuclideanSpace.basisFun V ℂ v) :=
  signalToTensorEquiv_apply_priv f

/-- Inverse of `signalToTensorEquiv` on an elementary pure tensor `x ⊗ y`. -/
@[simp, grind =]
theorem signalToTensorEquiv_symm_tmulH {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Fintype V] [DecidableEq V] (x : H) (y : EuclideanSpace ℂ V) :
    (signalToTensorEquiv H V).symm (tmulH ℂ x y) = WithLp.toLp 2 (fun v : V ↦ y v • x) := by
  apply (signalToTensorEquiv H V).injective
  rw [LinearIsometryEquiv.apply_symm_apply, signalToTensorEquiv_apply]
  have hterm : ∀ v : V,
      tmulH ℂ ((WithLp.toLp 2 (fun v : V ↦ y v • x)) v) (EuclideanSpace.basisFun V ℂ v) =
        tmulH ℂ x (y v • EuclideanSpace.basisFun V ℂ v) := fun v ↦ by
    change tmulH ℂ (y v • x) (EuclideanSpace.basisFun V ℂ v) = _
    rw [tmulH_smul_left, tmulH_smul_right]
  simp_rw [hterm, ← tmulH_sum_right]
  congr 1
  simpa only [EuclideanSpace.basisFun_inner] using ((EuclideanSpace.basisFun V ℂ).sum_repr' y).symm

/-- Inner product of `h ⊗ e_v` with `φ(f)` equals `⟪h, f v⟫_ℂ`. -/
theorem inner_tmulH_basis_signalToTensorEquiv {H V : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype V] [DecidableEq V]
    (f : SignalSpace H V) (h : H) (v : V) :
    ⟪tmulH ℂ h (EuclideanSpace.basisFun V ℂ v), signalToTensorEquiv H V f⟫_ℂ = ⟪h, f v⟫_ℂ := by
  rw [signalToTensorEquiv_apply, inner_sum]
  simp_rw [inner_tmulH]
  have horth : ∀ w : V,
      ⟪EuclideanSpace.basisFun V ℂ v, EuclideanSpace.basisFun V ℂ w⟫_ℂ =
        if v = w then (1 : ℂ) else 0 :=
    fun w ↦ orthonormal_iff_ite.mp (EuclideanSpace.basisFun V ℂ).orthonormal v w
  have hsum : (∑ x : V, ⟪h, f x⟫_ℂ *
        ⟪EuclideanSpace.basisFun V ℂ v, EuclideanSpace.basisFun V ℂ x⟫_ℂ) =
      ∑ x : V, if v = x then ⟪h, f x⟫_ℂ else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [horth x]
    split_ifs <;> simp
  rw [hsum]
  simp

/-- Vertex component characterization of `(signalToTensorEquiv H V).symm`. -/
theorem inner_basis_signalToTensorEquiv_symm {H V : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype V] [DecidableEq V]
    (w : SignalTen H V) (h : H) (v : V) :
    ⟪h, (signalToTensorEquiv H V).symm w v⟫_ℂ =
      ⟪tmulH ℂ h (EuclideanSpace.basisFun V ℂ v), w⟫_ℂ := by
  have h1 := inner_tmulH_basis_signalToTensorEquiv ((signalToTensorEquiv H V).symm w) h v
  rw [LinearIsometryEquiv.apply_symm_apply] at h1
  exact h1.symm

/-- Inner product compatibility (`bare_jrnl_new_sample4.tex`, Eq. (5)):
`⟪φ(f), φ(g)⟫ = ⟪f, g⟫`. -/
theorem inner_signalToTensorEquiv {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Fintype V] [DecidableEq V] (f g : SignalSpace H V) :
    ⟪signalToTensorEquiv H V f, signalToTensorEquiv H V g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (signalToTensorEquiv H V).inner_map_map f g

/-- If `H` is separable and `V` is finite, then `SignalTen H V` is separable. -/
theorem separableSpace_signalTen {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype V] [TopologicalSpace.SeparableSpace H] :
    TopologicalSpace.SeparableSpace (SignalTen H V) :=
  HilbertTensorProduct.separableSpace

/-- If `H` is separable and `V` is finite, then `SignalSpace H V` is separable. -/
theorem separableSpace_signalSpace {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Finite V] [TopologicalSpace.SeparableSpace H] :
    TopologicalSpace.SeparableSpace (SignalSpace H V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : TopologicalSpace.SeparableSpace (SignalTen H V) := separableSpace_signalTen
  exact (signalToTensorEquiv H V).symm.surjective.denseRange.separableSpace
    (signalToTensorEquiv H V).symm.continuous

end SignalSpaces

section HilbertTransforms

variable {H ιH : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Unitary change-of-basis transform `H ≃ₗᵢ[ℂ] H` mapping an eigenbasis `ψ` onto a reference
Hilbert basis `e` (`e`-coordinates equal `⟪ψ i, x⟫_ℂ`). -/
def hilbertTransformEquiv (e ψ : HilbertBasis ιH ℂ H) : H ≃ₗᵢ[ℂ] H :=
  ψ.repr.trans e.repr.symm

/-- Continuous linear map form of `hilbertTransformEquiv`. -/
def hilbertTransformOp (e ψ : HilbertBasis ιH ℂ H) : H →L[ℂ] H :=
  ((hilbertTransformEquiv e ψ : H ≃ₗᵢ[ℂ] H) : H →L[ℂ] H)

/-- Definitional formula for `hilbertTransformOp`. -/
theorem hilbertTransformOp_def (e ψ : HilbertBasis ιH ℂ H) :
    hilbertTransformOp e ψ = ((hilbertTransformEquiv e ψ : H ≃ₗᵢ[ℂ] H) : H →L[ℂ] H) :=
  (rfl)

/-- `hilbertTransformOp e ψ` is unitary. -/
theorem hilbertTransformOp_mem_unitary [CompleteSpace H] (e ψ : HilbertBasis ιH ℂ H) :
    hilbertTransformOp e ψ ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, hilbertTransformOp_def,
    LinearIsometryEquiv.adjoint_eq_symm]
  constructor <;> ext x <;> simp

/-- `hilbertTransformOp e ψ` maps `ψ i` to `e i`. -/
@[simp, grind =]
theorem hilbertTransformOp_apply_basis (e ψ : HilbertBasis ιH ℂ H) (i : ιH) :
    hilbertTransformOp e ψ (ψ i) = e i := by
  classical
  change e.repr.symm (ψ.repr (ψ i)) = e i
  rw [ψ.repr_self, e.repr_symm_single]

/-- The adjoint of `hilbertTransformOp e ψ` maps `e i` to `ψ i`. -/
@[simp, grind =]
theorem hilbertTransformOp_adjoint_apply_basis [CompleteSpace H] (e ψ : HilbertBasis ιH ℂ H)
    (i : ιH) :
    (hilbertTransformOp e ψ).adjoint (e i) = ψ i := by
  classical
  rw [hilbertTransformOp_def, LinearIsometryEquiv.adjoint_eq_symm]
  change ψ.repr.symm (e.repr (e i)) = ψ i
  rw [e.repr_self, ψ.repr_symm_single]

/-- In reference basis `e`, `hilbertTransformOp e ψ x` has coordinates `⟪ψ i, x⟫_ℂ`. -/
theorem repr_hilbertTransformOp (e ψ : HilbertBasis ιH ℂ H) (x : H) (i : ιH) :
    e.repr (hilbertTransformOp e ψ x) i = ⟪ψ i, x⟫_ℂ := by
  change (e.repr (e.repr.symm (ψ.repr x))) i = ⟪ψ i, x⟫_ℂ
  rw [LinearIsometryEquiv.apply_symm_apply, ψ.repr_apply_apply]

section CompleteHilbert

variable [CompleteSpace H]

/-- Fractional order `α` Hilbert-space transform `F_H^α` via `ContinuousLinearMap.circlePow`. -/
def dfrftOp (e ψ : HilbertBasis ιH ℂ H) (α : ℝ) : H →L[ℂ] H :=
  (hilbertTransformOp e ψ).circlePow (hilbertTransformOp_mem_unitary e ψ) α

/-- Bundled isometric equivalence for `dfrftOp`. -/
def dfrftEquiv (e ψ : HilbertBasis ιH ℂ H) (α : ℝ) : H ≃ₗᵢ[ℂ] H :=
  (hilbertTransformOp e ψ).circlePowEquiv (hilbertTransformOp_mem_unitary e ψ) α

/-- Definitional formula for `dfrftOp`. -/
theorem dfrftOp_def (e ψ : HilbertBasis ιH ℂ H) (α : ℝ) :
    dfrftOp e ψ α = (hilbertTransformOp e ψ).circlePow (hilbertTransformOp_mem_unitary e ψ) α :=
  (rfl)

/-- Coercion of `dfrftEquiv` equals `dfrftOp`. -/
@[simp, grind =]
theorem dfrftEquiv_apply (e ψ : HilbertBasis ιH ℂ H) (α : ℝ) (x : H) :
    dfrftEquiv e ψ α x = dfrftOp e ψ α x :=
  (rfl)

/-- Inverse of `dfrftEquiv` equals `dfrftOp (-α)`. -/
@[simp, grind =]
theorem dfrftEquiv_symm_apply (e ψ : HilbertBasis ιH ℂ H) (α : ℝ) (x : H) :
    (dfrftEquiv e ψ α).symm x = dfrftOp e ψ (-α) x :=
  (rfl)

/-- `dfrftOp e ψ α` is unitary. -/
theorem dfrftOp_mem_unitary (e ψ : HilbertBasis ιH ℂ H) (α : ℝ) :
    dfrftOp e ψ α ∈ unitary (H →L[ℂ] H) :=
  (hilbertTransformOp e ψ).circlePow_mem_unitary _ α

/-- Zero-order DFRFT is the identity. -/
@[simp]
theorem dfrftOp_zero (e ψ : HilbertBasis ιH ℂ H) : dfrftOp e ψ 0 = 1 :=
  (hilbertTransformOp e ψ).circlePow_zero _

/-- First-order DFRFT equals the DFT/change-of-basis transform `hilbertTransformOp`. -/
@[simp]
theorem dfrftOp_one (e ψ : HilbertBasis ιH ℂ H) : dfrftOp e ψ 1 = hilbertTransformOp e ψ :=
  (hilbertTransformOp e ψ).circlePow_one _

/-- Additivity of `dfrftOp`. -/
theorem dfrftOp_add (e ψ : HilbertBasis ιH ℂ H) (α₁ α₂ : ℝ) :
    dfrftOp e ψ (α₁ + α₂) = dfrftOp e ψ α₁ * dfrftOp e ψ α₂ :=
  (hilbertTransformOp e ψ).circlePow_add _ α₁ α₂

/-- Adjoint of `dfrftOp` equals `dfrftOp (-α)`. -/
@[simp]
theorem adjoint_dfrftOp (e ψ : HilbertBasis ιH ℂ H) (α : ℝ) :
    (dfrftOp e ψ α).adjoint = dfrftOp e ψ (-α) :=
  (hilbertTransformOp e ψ).adjoint_circlePow _ α

private def mapHilbertBasis (b : HilbertBasis ιH ℂ H) (U : H ≃ₗᵢ[ℂ] H) : HilbertBasis ιH ℂ H :=
  HilbertBasis.ofRepr (U.symm.trans b.repr)

omit [CompleteSpace H] in
private lemma mapHilbertBasis_apply (b : HilbertBasis ιH ℂ H) (U : H ≃ₗᵢ[ℂ] H) (i : ιH) :
    mapHilbertBasis b U i = U (b i) := by
  classical
  change (U.symm.trans b.repr).symm (lp.single 2 i 1) = U (b i)
  rw [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_symm, HilbertBasis.repr_symm_single]

/-- Fractionally rotated Hilbert basis `Ψ^α = {ψ_i^α}` where `ψ_i^α = (F_H^α)^* e_i`. -/
def psiRot (e ψ : HilbertBasis ιH ℂ H) (α : ℝ) : HilbertBasis ιH ℂ H :=
  mapHilbertBasis e (dfrftEquiv e ψ (-α))

/-- Pointwise formula for `psiRot`. -/
@[simp, grind =]
theorem psiRot_apply (e ψ : HilbertBasis ιH ℂ H) (α : ℝ) (i : ιH) :
    psiRot e ψ α i = dfrftOp e ψ (-α) (e i) :=
  mapHilbertBasis_apply e (dfrftEquiv e ψ (-α)) i

/-- At `α = 0`, `psiRot e ψ 0` is the reference basis `e`. -/
theorem psiRot_zero_apply (e ψ : HilbertBasis ιH ℂ H) (i : ιH) :
    psiRot e ψ 0 i = e i := by
  simp

/-- At `α = 1`, `psiRot e ψ 1` is the eigenbasis `ψ`. -/
theorem psiRot_one_apply (e ψ : HilbertBasis ιH ℂ H) (i : ιH) :
    psiRot e ψ 1 i = ψ i := by
  rw [psiRot_apply, ← adjoint_dfrftOp, dfrftOp_one, hilbertTransformOp_adjoint_apply_basis]

/-- Coordinate identity: `⟪psiRot e ψ α i, x⟫_ℂ = e.repr (dfrftOp e ψ α x) i`. -/
theorem inner_psiRot_eq_repr_dfrftOp (e ψ : HilbertBasis ιH ℂ H) (α : ℝ) (i : ιH) (x : H) :
    ⟪psiRot e ψ α i, x⟫_ℂ = e.repr (dfrftOp e ψ α x) i := by
  rw [psiRot_apply, ← adjoint_dfrftOp, ContinuousLinearMap.adjoint_inner_left,
    e.repr_apply_apply]

end CompleteHilbert

end HilbertTransforms

section VertexGFT

variable {V : Type*} [Fintype V]

/-- Vertex-domain unitary GFT equivalence `F_G : ℂ^V ≃ₗᵢ[ℂ] ℂ^V` sending `φ j ↦ e_j`. -/
def gftG (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) :
    EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V :=
  φ.equiv (EuclideanSpace.basisFun V ℂ) (Equiv.refl V)

private lemma gftG_def_priv (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) :
    gftG φ = φ.equiv (EuclideanSpace.basisFun V ℂ) (Equiv.refl V) := rfl

/-- Vertex-domain GFT continuous linear operator `F_G`. -/
def gftGOp (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) :
    EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V :=
  ((gftG φ : EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V) :
    EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V)

/-- Definitional formula for `gftGOp`. -/
theorem gftGOp_def (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) :
    gftGOp φ = ((gftG φ : EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V) :
      EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) :=
  (rfl)

/-- `gftGOp φ` is unitary. -/
theorem gftGOp_mem_unitary (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) :
    gftGOp φ ∈ unitary (EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, gftGOp_def,
    LinearIsometryEquiv.adjoint_eq_symm]
  constructor <;> ext x <;> simp

/-- Action of `gftGOp φ` on `x` at coordinate `j`: `⟪φ j, x⟫_ℂ`. -/
@[simp, grind =]
theorem gftGOp_apply_apply (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V))
    (x : EuclideanSpace ℂ V) (j : V) :
    gftGOp φ x j = ⟪φ j, x⟫_ℂ := by
  change (gftG φ x) j = ⟪φ j, x⟫_ℂ
  rw [gftG_def_priv]
  have hbasis : ∀ z : EuclideanSpace ℂ V,
      ((EuclideanSpace.basisFun V ℂ).repr.symm z) j = z j := fun z ↦ by
    rw [← EuclideanSpace.basisFun_inner, ← OrthonormalBasis.repr_apply_apply,
      LinearIsometryEquiv.apply_symm_apply]
  simp only [OrthonormalBasis.equiv, LinearIsometryEquiv.trans_apply, hbasis,
    ← φ.repr_apply_apply]
  rfl

/-- Vertex-domain fractional GFT operator `F_G^β`. -/
def gfrftOp (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (β : ℝ) :
    EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V :=
  (gftGOp φ).circlePow (gftGOp_mem_unitary φ) β

/-- Bundled isometric equivalence for `gfrftOp`. -/
def gfrftEquiv (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (β : ℝ) :
    EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V :=
  (gftGOp φ).circlePowEquiv (gftGOp_mem_unitary φ) β

/-- Definitional formula for `gfrftOp`. -/
theorem gfrftOp_def (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (β : ℝ) :
    gfrftOp φ β = (gftGOp φ).circlePow (gftGOp_mem_unitary φ) β :=
  (rfl)

/-- Coercion of `gfrftEquiv` equals `gfrftOp`. -/
@[simp, grind =]
theorem gfrftEquiv_apply (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (β : ℝ)
    (x : EuclideanSpace ℂ V) :
    gfrftEquiv φ β x = gfrftOp φ β x :=
  (rfl)

/-- Inverse of `gfrftEquiv` equals `gfrftOp (-β)`. -/
@[simp, grind =]
theorem gfrftEquiv_symm_apply (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (β : ℝ)
    (x : EuclideanSpace ℂ V) :
    (gfrftEquiv φ β).symm x = gfrftOp φ (-β) x :=
  (rfl)

/-- `gfrftOp φ β` is unitary. -/
theorem gfrftOp_mem_unitary (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (β : ℝ) :
    gfrftOp φ β ∈ unitary (EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) :=
  (gftGOp φ).circlePow_mem_unitary _ β

/-- Zero-order GFRFT is the identity. -/
@[simp]
theorem gfrftOp_zero (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) : gfrftOp φ 0 = 1 :=
  (gftGOp φ).circlePow_zero _

/-- First-order GFRFT equals the GFT `gftGOp`. -/
@[simp]
theorem gfrftOp_one (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) : gfrftOp φ 1 = gftGOp φ :=
  (gftGOp φ).circlePow_one _

/-- Additivity of `gfrftOp`. -/
theorem gfrftOp_add (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (β₁ β₂ : ℝ) :
    gfrftOp φ (β₁ + β₂) = gfrftOp φ β₁ * gfrftOp φ β₂ :=
  (gftGOp φ).circlePow_add _ β₁ β₂

/-- Adjoint of `gfrftOp` equals `gfrftOp (-β)`. -/
@[simp]
theorem adjoint_gfrftOp (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (β : ℝ) :
    (gfrftOp φ β).adjoint = gfrftOp φ (-β) :=
  (gftGOp φ).adjoint_circlePow _ β

/-- Fractionally rotated graph basis `Φ^β = {φ_j^β}` where `φ_j^β = (F_G^β)^* e_j`. -/
def phiRot (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (β : ℝ) :
    OrthonormalBasis V ℂ (EuclideanSpace ℂ V) :=
  (EuclideanSpace.basisFun V ℂ).map (gfrftEquiv φ (-β))

/-- Pointwise formula for `phiRot`. -/
@[simp, grind =]
theorem phiRot_apply (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (β : ℝ) (j : V) :
    phiRot φ β j = gfrftOp φ (-β) (EuclideanSpace.basisFun V ℂ j) :=
  (rfl)

/-- At `β = 0`, `phiRot φ 0` is the standard basis. -/
theorem phiRot_zero_apply (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (j : V) :
    phiRot φ 0 j = EuclideanSpace.basisFun V ℂ j := by
  simp

/-- At `β = 1`, `phiRot φ 1` is `φ`. -/
theorem phiRot_one_apply (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (j : V) :
    phiRot φ 1 j = φ j := by
  rw [phiRot_apply, ← adjoint_gfrftOp, gfrftOp_one]
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.basisFun_inner, gftGOp_apply_apply]

/-- Coordinate identity: `⟪phiRot φ β j, x⟫_ℂ = (gfrftOp φ β x) j`. -/
theorem inner_phiRot_eq_gfrftOp (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (β : ℝ) (j : V)
    (x : EuclideanSpace ℂ V) :
    ⟪phiRot φ β j, x⟫_ℂ = (gfrftOp φ β x) j := by
  rw [phiRot_apply, ← adjoint_gfrftOp, ContinuousLinearMap.adjoint_inner_left,
    EuclideanSpace.basisFun_inner]

/-- `gftGOp φ` coincides with `hilbertTransformOp` for `toHilbertBasis`. -/
theorem gftGOp_eq_hilbertTransformOp (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) :
    gftGOp φ =
      hilbertTransformOp (EuclideanSpace.basisFun V ℂ).toHilbertBasis φ.toHilbertBasis := by
  ext x j
  have hL : gftGOp φ x j = ⟪φ j, x⟫_ℂ := gftGOp_apply_apply φ x j
  have hR : ⟪(EuclideanSpace.basisFun V ℂ).toHilbertBasis j,
      hilbertTransformOp (EuclideanSpace.basisFun V ℂ).toHilbertBasis φ.toHilbertBasis x⟫_ℂ =
      ⟪φ j, x⟫_ℂ := by
    rw [← HilbertBasis.repr_apply_apply, repr_hilbertTransformOp,
      OrthonormalBasis.coe_toHilbertBasis]
  simpa only [OrthonormalBasis.coe_toHilbertBasis, EuclideanSpace.basisFun_inner] using
    hL.trans hR.symm

/-- `gfrftOp` coincides with `dfrftOp` on `toHilbertBasis`. -/
theorem gfrftOp_eq_dfrftOp (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (β : ℝ) :
    gfrftOp φ β =
      dfrftOp (EuclideanSpace.basisFun V ℂ).toHilbertBasis φ.toHilbertBasis β := by
  simp only [gfrftOp_def, dfrftOp_def, gftGOp_eq_hilbertTransformOp]

/-- `phiRot` coincides pointwise with `psiRot` on `toHilbertBasis`. -/
theorem phiRot_eq_psiRot (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (β : ℝ) (j : V) :
    phiRot φ β j =
      psiRot (EuclideanSpace.basisFun V ℂ).toHilbertBasis φ.toHilbertBasis β j := by
  rw [phiRot_apply, psiRot_apply, gfrftOp_eq_dfrftOp, OrthonormalBasis.coe_toHilbertBasis]

end VertexGFT

section HGFRFTDefinitions

variable {H ιH V : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype V]

/-- Hilbert-space-valued partial GFRFT slice `G_f^β(j) ∈ H`
(`bare_jrnl_new_sample4.tex`, Eq. `\label{Gbeta}` & Property 1). -/
def partialGFRFTVec (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (β : ℝ)
    (f : SignalSpace H V) (j : V) : H :=
  ∑ v : V, star (phiRot φ β j v) • f v

/-- Definitional formula for `partialGFRFTVec`. -/
theorem partialGFRFTVec_def (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (β : ℝ)
    (f : SignalSpace H V) (j : V) :
    partialGFRFTVec φ β f j = ∑ v : V, star (phiRot φ β j v) • f v :=
  (rfl)

section CompleteHGFRFT

variable [CompleteSpace H]

/-- Rotated product Hilbert basis `Ψ^α ⊗ Φ^β` of `SignalTen H V`. -/
def tenBasis (e ψ : HilbertBasis ιH ℂ H) (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V))
    (α β : ℝ) : HilbertBasis (ιH × V) ℂ (SignalTen H V) :=
  (psiRot e ψ α).hilbertTensorProduct (phiRot φ β).toHilbertBasis

private lemma tenBasis_def_priv (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) :
    tenBasis e ψ φ α β = (psiRot e ψ α).hilbertTensorProduct (phiRot φ β).toHilbertBasis := rfl

/-- Pointwise formula for `tenBasis`. -/
@[simp, grind =]
theorem tenBasis_apply (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) (ij : ιH × V) :
    tenBasis e ψ φ α β ij = tmulH ℂ (psiRot e ψ α ij.1) (phiRot φ β ij.2) := by
  rw [tenBasis_def_priv, HilbertBasis.hilbertTensorProduct_apply',
    OrthonormalBasis.coe_toHilbertBasis]

/-- Tensor-domain HGFRFT operator `F_H^α ⊗ F_G^β` on `SignalTen H V`. -/
def hgfrftTenOp (e ψ : HilbertBasis ιH ℂ H) (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V))
    (α β : ℝ) : SignalTen H V →L[ℂ] SignalTen H V :=
  HilbertTensorProduct.map (dfrftOp e ψ α) (gfrftOp φ β)

/-- Definitional formula for `hgfrftTenOp`. -/
theorem hgfrftTenOp_def (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) :
    hgfrftTenOp e ψ φ α β = HilbertTensorProduct.map (dfrftOp e ψ α) (gfrftOp φ β) :=
  (rfl)

/-- `hgfrftTenOp` is unitary. -/
theorem hgfrftTenOp_mem_unitary (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) :
    hgfrftTenOp e ψ φ α β ∈ unitary (SignalTen H V →L[ℂ] SignalTen H V) :=
  HilbertTensorProduct.unitary_map (dfrftOp_mem_unitary e ψ α) (gfrftOp_mem_unitary φ β)

omit [Fintype V] in
/-- Vertex-indexed partial DFRFT slice `H_f^α(i) ∈ ℂ^V`
(`bare_jrnl_new_sample4.tex`, Eq. `\label{Halpha}` & Property 1). -/
def partialDFRFTVec (e ψ : HilbertBasis ιH ℂ H) (α : ℝ) (f : SignalSpace H V) (i : ιH) :
    EuclideanSpace ℂ V :=
  WithLp.toLp 2 (fun v : V ↦ ⟪psiRot e ψ α i, f v⟫_ℂ)

omit [Fintype V] in
/-- Pointwise evaluation of `partialDFRFTVec`. -/
@[simp, grind =]
theorem partialDFRFTVec_apply (e ψ : HilbertBasis ιH ℂ H) (α : ℝ) (f : SignalSpace H V)
    (i : ιH) (v : V) :
    partialDFRFTVec e ψ α f i v = ⟪psiRot e ψ α i, f v⟫_ℂ :=
  (rfl)

/-- Partial Hilbert-space DFRFT operator on `SignalSpace H V`
(`bare_jrnl_new_sample4.tex`, Eq. `\label{Halpha}`). -/
def partialDFRFTOp (e ψ : HilbertBasis ιH ℂ H) (α : ℝ) :
    SignalSpace H V →L[ℂ] SignalSpace H V :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ WithLp.toLp 2 (fun v : V ↦ dfrftOp e ψ α (f v))
      map_add' := fun f g ↦ by ext v; change dfrftOp e ψ α (f v + g v) = _; simp [map_add]
      map_smul' := fun c f ↦ by ext v; change dfrftOp e ψ α (c • f v) = _; simp [map_smul] }
    1
    fun f ↦ by
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (fun v : V ↦ dfrftOp e ψ α (f v))‖ ^ 2 = ‖f‖ ^ 2 := by
        simp only [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        change ‖dfrftOp e ψ α (f v)‖ ^ 2 = ‖f v‖ ^ 2
        rw [dfrftOp_def, ContinuousLinearMap.norm_circlePow_apply]
      exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le

/-- Pointwise evaluation of `partialDFRFTOp`. -/
@[simp, grind =]
theorem partialDFRFTOp_apply (e ψ : HilbertBasis ιH ℂ H) (α : ℝ)
    (f : SignalSpace H V) (v : V) :
    partialDFRFTOp e ψ α f v = dfrftOp e ψ α (f v) :=
  (rfl)

section DecidableVertex

variable [DecidableEq V]

/-- Rotated product Hilbert basis `Ψ^α ⊗ Φ^β` transported to `SignalSpace H V`. -/
def signalBasis (e ψ : HilbertBasis ιH ℂ H) (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V))
    (α β : ℝ) : HilbertBasis (ιH × V) ℂ (SignalSpace H V) :=
  HilbertBasis.ofRepr ((signalToTensorEquiv H V).trans (tenBasis e ψ φ α β).repr)

private lemma signalBasis_def_priv (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) :
    signalBasis e ψ φ α β =
      HilbertBasis.ofRepr ((signalToTensorEquiv H V).trans (tenBasis e ψ φ α β).repr) := rfl

/-- Pointwise formula for `signalBasis`. -/
@[simp, grind =]
theorem signalBasis_apply (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) (ij : ιH × V) :
    signalBasis e ψ φ α β ij = (signalToTensorEquiv H V).symm (tenBasis e ψ φ α β ij) := by
  classical
  rw [← (signalBasis e ψ φ α β).repr_symm_single ij, signalBasis_def_priv]
  dsimp only
  rw [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    HilbertBasis.repr_symm_single]

/-- Signal-domain HGFRFT operator `F^{α,β}` on `SignalSpace H V`. -/
def hgfrftOp (e ψ : HilbertBasis ιH ℂ H) (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V))
    (α β : ℝ) : SignalSpace H V →L[ℂ] SignalSpace H V :=
  ((signalToTensorEquiv H V).symm : SignalTen H V →L[ℂ] SignalSpace H V) ∘L
    hgfrftTenOp e ψ φ α β ∘L
    (signalToTensorEquiv H V : SignalSpace H V →L[ℂ] SignalTen H V)

/-- Definitional formula for `hgfrftOp`. -/
theorem hgfrftOp_def (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) :
    hgfrftOp e ψ φ α β =
      ((signalToTensorEquiv H V).symm : SignalTen H V →L[ℂ] SignalSpace H V) ∘L
        hgfrftTenOp e ψ φ α β ∘L
        (signalToTensorEquiv H V : SignalSpace H V →L[ℂ] SignalTen H V) :=
  (rfl)

/-- Bundled isometric equivalence `SignalSpace H V ≃ₗᵢ[ℂ] SignalSpace H V` for `hgfrftOp`. -/
def hgfrftEquiv (e ψ : HilbertBasis ιH ℂ H) (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V))
    (α β : ℝ) : SignalSpace H V ≃ₗᵢ[ℂ] SignalSpace H V where
  toLinearMap := (hgfrftOp e ψ φ α β).toLinearMap
  invFun := hgfrftOp e ψ φ (-α) (-β)
  left_inv f := by
    change (hgfrftOp e ψ φ (-α) (-β) ∘L hgfrftOp e ψ φ α β) f = f
    rw [hgfrftOp_def, hgfrftOp_def]
    simp only [ContinuousLinearMap.comp_apply, coe_lie_clm,
      LinearIsometryEquiv.apply_symm_apply]
    have hten :
        hgfrftTenOp e ψ φ (-α) (-β) ∘L hgfrftTenOp e ψ φ α β =
          ContinuousLinearMap.id ℂ (SignalTen H V) := by
      rw [hgfrftTenOp_def, hgfrftTenOp_def, ← HilbertTensorProduct.map_comp,
        ← ContinuousLinearMap.mul_def, ← dfrftOp_add, ← ContinuousLinearMap.mul_def,
        ← gfrftOp_add, neg_add_cancel, neg_add_cancel, dfrftOp_zero, gfrftOp_zero,
        ContinuousLinearMap.one_def, ContinuousLinearMap.one_def, HilbertTensorProduct.map_id]
    have hval := congrArg (fun T : SignalTen H V →L[ℂ] SignalTen H V ↦
      T (signalToTensorEquiv H V f)) hten
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hval
    rw [hval, LinearIsometryEquiv.symm_apply_apply]
  right_inv f := by
    change (hgfrftOp e ψ φ α β ∘L hgfrftOp e ψ φ (-α) (-β)) f = f
    rw [hgfrftOp_def, hgfrftOp_def]
    simp only [ContinuousLinearMap.comp_apply, coe_lie_clm,
      LinearIsometryEquiv.apply_symm_apply]
    have hten :
        hgfrftTenOp e ψ φ α β ∘L hgfrftTenOp e ψ φ (-α) (-β) =
          ContinuousLinearMap.id ℂ (SignalTen H V) := by
      rw [hgfrftTenOp_def, hgfrftTenOp_def, ← HilbertTensorProduct.map_comp,
        ← ContinuousLinearMap.mul_def, ← dfrftOp_add, ← ContinuousLinearMap.mul_def,
        ← gfrftOp_add, add_neg_cancel, add_neg_cancel, dfrftOp_zero, gfrftOp_zero,
        ContinuousLinearMap.one_def, ContinuousLinearMap.one_def, HilbertTensorProduct.map_id]
    have hval := congrArg (fun T : SignalTen H V →L[ℂ] SignalTen H V ↦
      T (signalToTensorEquiv H V f)) hten
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hval
    rw [hval, LinearIsometryEquiv.symm_apply_apply]
  norm_map' f := by
    change ‖hgfrftOp e ψ φ α β f‖ = ‖f‖
    rw [hgfrftOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      coe_lie_clm, coe_lie_clm, LinearIsometryEquiv.norm_map]
    have hu := hgfrftTenOp_mem_unitary e ψ φ α β
    rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint] at hu
    have hsq : ‖hgfrftTenOp e ψ φ α β (signalToTensorEquiv H V f)‖ ^ 2 =
        ‖signalToTensorEquiv H V f‖ ^ 2 := by
      have hc :
          ⟪hgfrftTenOp e ψ φ α β (signalToTensorEquiv H V f),
            hgfrftTenOp e ψ φ α β (signalToTensorEquiv H V f)⟫_ℂ =
            ⟪signalToTensorEquiv H V f, signalToTensorEquiv H V f⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply]
        have hcomp :
            (hgfrftTenOp e ψ φ α β).adjoint ∘L hgfrftTenOp e ψ φ α β =
              ContinuousLinearMap.id ℂ (SignalTen H V) := hu.1
        rw [hcomp, ContinuousLinearMap.id_apply]
      simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at hc
      exact Complex.ofReal_injective hc
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans
      ((signalToTensorEquiv H V).norm_map f)

/-- Spectral coefficient `F_f^{α,β}(i, j) = ⟨φ(f), ψ_i^α ⊗ φ_j^β⟩`
(`bare_jrnl_new_sample4.tex`, Definition 1 `\label{Falphabeta}`). -/
def hgfrftCoeff (e ψ : HilbertBasis ιH ℂ H) (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V))
    (α β : ℝ) (f : SignalSpace H V) (ij : ιH × V) : ℂ :=
  ⟪tenBasis e ψ φ α β ij, signalToTensorEquiv H V f⟫_ℂ

/-- Explicit expansion of `hgfrftCoeff`. -/
@[simp, grind =]
theorem hgfrftCoeff_def (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (f : SignalSpace H V) (ij : ιH × V) :
    hgfrftCoeff e ψ φ α β f ij =
      ⟪tmulH ℂ (psiRot e ψ α ij.1) (phiRot φ β ij.2), signalToTensorEquiv H V f⟫_ℂ := by
  change ⟪tenBasis e ψ φ α β ij, signalToTensorEquiv H V f⟫_ℂ = _
  rw [tenBasis_apply]

/-- Coefficient formula relating `hgfrftCoeff` and `hgfrftOp` in the reference product basis. -/
theorem hgfrftCoeff_eq_repr_hgfrftOp (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ)
    (f : SignalSpace H V) (ij : ιH × V) :
    hgfrftCoeff e ψ φ α β f ij =
      (e.hilbertTensorProduct (EuclideanSpace.basisFun V ℂ).toHilbertBasis).repr
        (signalToTensorEquiv H V (hgfrftOp e ψ φ α β f)) ij := by
  rw [hgfrftCoeff_def, HilbertBasis.repr_apply_apply,
    HilbertBasis.hilbertTensorProduct_apply', OrthonormalBasis.coe_toHilbertBasis,
    hgfrftOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    coe_lie_clm, coe_lie_clm,
    LinearIsometryEquiv.apply_symm_apply, hgfrftTenOp_def, psiRot_apply, phiRot_apply,
    ← adjoint_dfrftOp, ← adjoint_gfrftOp, ← HilbertTensorProduct.map_tmulH,
    ← HilbertTensorProduct.adjoint_map, ContinuousLinearMap.adjoint_inner_left]

/-- Square-summability of HGFRFT coefficients (`bare_jrnl_new_sample4.tex`, Definition 1). -/
theorem summable_norm_sq_hgfrftCoeff (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) (f : SignalSpace H V) :
    Summable fun ij : ιH × V ↦ ‖hgfrftCoeff e ψ φ α β f ij‖ ^ 2 := by
  simpa only [hgfrftCoeff] using
    (tenBasis e ψ φ α β).summable_norm_sq_inner (signalToTensorEquiv H V f)

/-- Parseval identity for HGFRFT coefficients: `∑' ij, ‖F_f^{α,β}(ij)‖^2 = ‖f‖^2`. -/
theorem tsum_norm_sq_hgfrftCoeff (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) (f : SignalSpace H V) :
    ∑' ij : ιH × V, ‖hgfrftCoeff e ψ φ α β f ij‖ ^ 2 = ‖f‖ ^ 2 := by
  have h := (tenBasis e ψ φ α β).tsum_norm_sq_inner (signalToTensorEquiv H V f)
  simpa only [hgfrftCoeff, LinearIsometryEquiv.norm_map] using h

/-- Ordinary HGFT operator (`α = 1, β = 1`). -/
def hgftOp (e ψ : HilbertBasis ιH ℂ H) (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) :
    SignalSpace H V →L[ℂ] SignalSpace H V :=
  hgfrftOp e ψ φ 1 1

/-- Definitional formula for `hgftOp`. -/
theorem hgftOp_def (e ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) :
    hgftOp e ψ φ = hgfrftOp e ψ φ 1 1 :=
  (rfl)

/-- Ordinary HGFT coefficients (`α = 1, β = 1`). -/
def hgftCoeff (ψ : HilbertBasis ιH ℂ H) (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V))
    (f : SignalSpace H V) (ij : ιH × V) : ℂ :=
  ⟪tmulH ℂ (ψ ij.1) (φ ij.2), signalToTensorEquiv H V f⟫_ℂ

/-- Definitional formula for `hgftCoeff`. -/
theorem hgftCoeff_def (ψ : HilbertBasis ιH ℂ H)
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (f : SignalSpace H V) (ij : ιH × V) :
    hgftCoeff ψ φ f ij = ⟪tmulH ℂ (ψ ij.1) (φ ij.2), signalToTensorEquiv H V f⟫_ℂ :=
  (rfl)

/-- Partial vertex-domain GFRFT operator on `SignalSpace H V`
(`bare_jrnl_new_sample4.tex`, Eq. `\label{Gbeta}`). -/
def partialGFRFTOp (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (β : ℝ) :
    SignalSpace H V →L[ℂ] SignalSpace H V :=
  ((signalToTensorEquiv H V).symm : SignalTen H V →L[ℂ] SignalSpace H V) ∘L
    HilbertTensorProduct.map (ContinuousLinearMap.id ℂ H) (gfrftOp φ β) ∘L
    (signalToTensorEquiv H V : SignalSpace H V →L[ℂ] SignalTen H V)

/-- Definitional formula for `partialGFRFTOp`. -/
theorem partialGFRFTOp_def (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (β : ℝ) :
    partialGFRFTOp (H := H) φ β =
      ((signalToTensorEquiv H V).symm : SignalTen H V →L[ℂ] SignalSpace H V) ∘L
        HilbertTensorProduct.map (ContinuousLinearMap.id ℂ H) (gfrftOp φ β) ∘L
        (signalToTensorEquiv H V : SignalSpace H V →L[ℂ] SignalTen H V) :=
  (rfl)

end DecidableVertex

end CompleteHGFRFT

end HGFRFTDefinitions

section KroneckerForm

/-- Canonical unitary identification `S(ℂ^{V'}, G) ≃ₗᵢ[ℂ] ℂ^{V' × V}` for finite-dimensional
`H = EuclideanSpace ℂ V'`. -/
def signalProductEquiv (V' V : Type*) [Fintype V'] [Fintype V] :
    SignalSpace (EuclideanSpace ℂ V') V ≃ₗᵢ[ℂ] EuclideanSpace ℂ (V' × V) where
  toFun f := WithLp.toLp 2 (fun p : V' × V ↦ f p.2 p.1)
  invFun x := WithLp.toLp 2 (fun v : V ↦ WithLp.toLp 2 (fun u : V' ↦ x (u, v)))
  map_add' _ _ := by ext ⟨_, _⟩; rfl
  map_smul' _ _ := by ext ⟨_, _⟩; rfl
  left_inv f := by ext v u; rfl
  right_inv x := by ext ⟨u, v⟩; rfl
  norm_map' f := by
    have hsq :
        ‖WithLp.toLp 2 (fun p : V' × V ↦ f p.2 p.1)‖ ^ 2 = ‖f‖ ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

variable {V' V : Type*} [Fintype V'] [Fintype V]

/-- Pointwise evaluation of `signalProductEquiv`. -/
@[simp, grind =]
theorem signalProductEquiv_apply (f : SignalSpace (EuclideanSpace ℂ V') V) (p : V' × V) :
    signalProductEquiv V' V f p = f p.2 p.1 :=
  (rfl)

/-- Pointwise evaluation of `(signalProductEquiv V' V).symm`. -/
@[simp, grind =]
theorem signalProductEquiv_symm_apply (x : EuclideanSpace ℂ (V' × V)) (v : V) (u : V') :
    (signalProductEquiv V' V).symm x v u = x (u, v) :=
  (rfl)

private lemma signalToTensorEquiv_basis_prod [DecidableEq V] (u : V') (v : V) :
    signalToTensorEquiv (EuclideanSpace ℂ V') V
      ((signalProductEquiv V' V).symm (EuclideanSpace.basisFun (V' × V) ℂ (u, v))) =
      tmulH ℂ (EuclideanSpace.basisFun V' ℂ u) (EuclideanSpace.basisFun V ℂ v) := by
  classical
  rw [signalToTensorEquiv_apply]
  have hterm : ∀ w : V,
      ((signalProductEquiv V' V).symm (EuclideanSpace.basisFun (V' × V) ℂ (u, v))) w =
        if w = v then EuclideanSpace.basisFun V' ℂ u else 0 := by
    intro w
    ext u'
    simp only [signalProductEquiv_symm_apply, EuclideanSpace.basisFun_apply]
    by_cases hw : w = v
    · subst hw
      by_cases hu : u' = u
      · subst hu; simp
      · simp [hu]
    · simp [hw]
  have hterm2 : ∀ w : V,
      tmulH ℂ (((signalProductEquiv V' V).symm (EuclideanSpace.basisFun (V' × V) ℂ (u, v))) w)
          (EuclideanSpace.basisFun V ℂ w) =
        if w = v then tmulH ℂ (EuclideanSpace.basisFun V' ℂ u) (EuclideanSpace.basisFun V ℂ v)
          else 0 := fun w ↦ by
    rw [hterm w]
    split_ifs with hw
    · subst hw; rfl
    · exact tmulH_zero_left _
  simp_rw [hterm2]
  simp

/-- Finite-dimensional Kronecker product matrix representation of HGFRFT
(`bare_jrnl_new_sample4.tex`, Remark `\label{FHCN}`):
`(F_H^α ⊗_K F_G^β) (vec f) = vec (F^{α,β} f)`. -/
theorem toEuclideanCLM_kronecker_eq_hgfrftOp [DecidableEq V'] [DecidableEq V]
    (ψ : OrthonormalBasis V' ℂ (EuclideanSpace ℂ V'))
    (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (α β : ℝ) :
    let MH := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (gfrftOp ψ α)
    let MG := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (gfrftOp φ β)
    Matrix.toEuclideanCLM (𝕜 := ℂ) (MH ⊗ₖ MG) ∘L
        (signalProductEquiv V' V :
          SignalSpace (EuclideanSpace ℂ V') V →L[ℂ] EuclideanSpace ℂ (V' × V)) =
      (signalProductEquiv V' V :
          SignalSpace (EuclideanSpace ℂ V') V →L[ℂ] EuclideanSpace ℂ (V' × V)) ∘L
        hgfrftOp (EuclideanSpace.basisFun V' ℂ).toHilbertBasis ψ.toHilbertBasis φ α β := by
  intro MH MG
  apply ContinuousLinearMap.ext
  intro f
  have hf : f = (signalProductEquiv V' V).symm (signalProductEquiv V' V f) := by simp
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    coe_lie_clm]
  conv_rhs => rw [hf]
  set x := signalProductEquiv V' V f
  have hx : x = ∑ p : V' × V, x p • EuclideanSpace.basisFun (V' × V) ℂ p := by
    simpa only [EuclideanSpace.basisFun_inner] using
      ((EuclideanSpace.basisFun (V' × V) ℂ).sum_repr' x).symm
  rw [hx]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  rcases p with ⟨u, v⟩
  ext ⟨u', v'⟩
  have hMH_apply (a b : V') :
      MH a b = (gfrftOp ψ α (EuclideanSpace.basisFun V' ℂ b)) a := by
    have h1 := congrArg (fun T : EuclideanSpace ℂ V' →L[ℂ] EuclideanSpace ℂ V' ↦
      T (EuclideanSpace.basisFun V' ℂ b) a)
      ((Matrix.toEuclideanCLM (n := V') (𝕜 := ℂ)).apply_symm_apply (gfrftOp ψ α))
    rw [Matrix.toEuclideanCLM_apply_apply] at h1
    have hsum :
        (∑ j : V', MH a j * (EuclideanSpace.basisFun V' ℂ b) j) = MH a b := by
      simp [EuclideanSpace.basisFun_apply]
    exact hsum.symm.trans h1
  have hMG_apply (a b : V) :
      MG a b = (gfrftOp φ β (EuclideanSpace.basisFun V ℂ b)) a := by
    have h1 := congrArg (fun T : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V ↦
      T (EuclideanSpace.basisFun V ℂ b) a)
      ((Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ)).apply_symm_apply (gfrftOp φ β))
    rw [Matrix.toEuclideanCLM_apply_apply] at h1
    have hsum :
        (∑ j : V, MG a j * (EuclideanSpace.basisFun V ℂ b) j) = MG a b := by
      simp [EuclideanSpace.basisFun_apply]
    exact hsum.symm.trans h1
  rw [Matrix.toEuclideanCLM_apply_apply]
  have hL :
      (∑ q : V' × V, (MH ⊗ₖ MG) (u', v') q * EuclideanSpace.basisFun (V' × V) ℂ (u, v) q) =
        MH u' u * MG v' v := by
    simp [EuclideanSpace.basisFun_apply, Matrix.kroneckerMap_apply]
  rw [hL, hMH_apply u' u, hMG_apply v' v, coe_lie_clm, signalProductEquiv_apply]
  have hR_inner :
      hgfrftOp (EuclideanSpace.basisFun V' ℂ).toHilbertBasis ψ.toHilbertBasis φ α β
          ((signalProductEquiv V' V).symm (EuclideanSpace.basisFun (V' × V) ℂ (u, v))) v' u' =
        ⟪EuclideanSpace.basisFun V' ℂ u',
          (signalToTensorEquiv (EuclideanSpace ℂ V') V).symm
            (hgfrftTenOp (EuclideanSpace.basisFun V' ℂ).toHilbertBasis ψ.toHilbertBasis φ α β
              (tmulH ℂ (EuclideanSpace.basisFun V' ℂ u)
                (EuclideanSpace.basisFun V ℂ v))) v'⟫_ℂ := by
    rw [hgfrftOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      coe_lie_clm, coe_lie_clm,
      signalToTensorEquiv_basis_prod, EuclideanSpace.basisFun_inner]
  rw [hR_inner, inner_basis_signalToTensorEquiv_symm, hgfrftTenOp_def,
    HilbertTensorProduct.map_tmulH, inner_tmulH, ← gfrftOp_eq_dfrftOp,
    EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_inner]

end KroneckerForm

section ShiftInvariance

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype V]

/-- Hilbert-domain shift operator `B ⊗ I` on `SignalTen H V`. -/
def shiftH (B : H →L[ℂ] H) : SignalTen H V →L[ℂ] SignalTen H V :=
  HilbertTensorProduct.map B (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ V))

/-- Definitional formula for `shiftH`. -/
theorem shiftH_def (B : H →L[ℂ] H) :
    shiftH (V := V) B =
      HilbertTensorProduct.map B (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ V)) :=
  (rfl)

/-- Graph-domain shift operator `I ⊗ A` on `SignalTen H V`. -/
def shiftG (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) :
    SignalTen H V →L[ℂ] SignalTen H V :=
  HilbertTensorProduct.map (ContinuousLinearMap.id ℂ H) A

/-- Definitional formula for `shiftG`. -/
theorem shiftG_def (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) :
    shiftG (H := H) A =
      HilbertTensorProduct.map (ContinuousLinearMap.id ℂ H) A :=
  (rfl)

/-- Joint shift operator `B ⊗ A` on `SignalTen H V`. -/
def jointShift (B : H →L[ℂ] H) (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) :
    SignalTen H V →L[ℂ] SignalTen H V :=
  HilbertTensorProduct.map B A

/-- Definitional formula for `jointShift`. -/
theorem jointShift_def (B : H →L[ℂ] H)
    (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) :
    jointShift B A = HilbertTensorProduct.map B A :=
  (rfl)

/-- `jointShift B A` factors as `shiftH B ∘L shiftG A`. -/
theorem jointShift_eq_comp (B : H →L[ℂ] H)
    (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) :
    jointShift B A = shiftH B ∘L shiftG A := by
  rw [jointShift_def, shiftH_def, shiftG_def, ← HilbertTensorProduct.map_comp,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]

/-- `jointShift B A` also factors as `shiftG A ∘L shiftH B`. -/
theorem jointShift_eq_comp_comm (B : H →L[ℂ] H)
    (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) :
    jointShift B A = shiftG A ∘L shiftH B := by
  rw [jointShift_def, shiftH_def, shiftG_def, ← HilbertTensorProduct.map_comp,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]

/-- Shift invariance (`bare_jrnl_new_sample4.tex`, Lemma 1(1) `\label{lem1}`):
`L` commutes with both `I ⊗ A` and `B ⊗ I`. -/
def IsShiftInvariant (B : H →L[ℂ] H) (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V)
    (L : SignalTen H V →L[ℂ] SignalTen H V) : Prop :=
  Commute (shiftG A) L ∧ Commute (shiftH B) L

/-- Unfolding lemma for `IsShiftInvariant`. -/
@[simp, grind =]
theorem isShiftInvariant_iff (B : H →L[ℂ] H)
    (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V)
    (L : SignalTen H V →L[ℂ] SignalTen H V) :
    IsShiftInvariant B A L ↔
      (shiftG A ∘L L = L ∘L shiftG A) ∧ (shiftH B ∘L L = L ∘L shiftH B) := by
  rfl

/-- Weak shift invariance (`bare_jrnl_new_sample4.tex`, Lemma 1(2) `\label{lem1}`):
`L` commutes with `B ⊗ A`. -/
def IsWeaklyShiftInvariant (B : H →L[ℂ] H)
    (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V)
    (L : SignalTen H V →L[ℂ] SignalTen H V) : Prop :=
  Commute (jointShift B A) L

/-- Unfolding lemma for `IsWeaklyShiftInvariant`. -/
@[simp, grind =]
theorem isWeaklyShiftInvariant_iff (B : H →L[ℂ] H)
    (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V)
    (L : SignalTen H V →L[ℂ] SignalTen H V) :
    IsWeaklyShiftInvariant B A L ↔ jointShift B A ∘L L = L ∘L jointShift B A := by
  rfl

section SignalShift

variable [CompleteSpace H] [DecidableEq V]

/-- Signal-space conjugate operator `φ ∘L L ∘L φ⁻¹` corresponding to `L : SignalSpace H V →L[ℂ]
SignalSpace H V`. -/
def signalToTensorOp (L : SignalSpace H V →L[ℂ] SignalSpace H V) :
    SignalTen H V →L[ℂ] SignalTen H V :=
  (signalToTensorEquiv H V : SignalSpace H V →L[ℂ] SignalTen H V) ∘L L ∘L
    ((signalToTensorEquiv H V).symm : SignalTen H V →L[ℂ] SignalSpace H V)

/-- Definitional formula for `signalToTensorOp`. -/
theorem signalToTensorOp_def (L : SignalSpace H V →L[ℂ] SignalSpace H V) :
    signalToTensorOp L =
      (signalToTensorEquiv H V : SignalSpace H V →L[ℂ] SignalTen H V) ∘L L ∘L
        ((signalToTensorEquiv H V).symm : SignalTen H V →L[ℂ] SignalSpace H V) :=
  (rfl)

/-- Shift invariance on `SignalSpace H V` transferred via `signalToTensorEquiv`. -/
def IsSignalShiftInvariant (B : H →L[ℂ] H)
    (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V)
    (L : SignalSpace H V →L[ℂ] SignalSpace H V) : Prop :=
  IsShiftInvariant B A (signalToTensorOp L)

/-- Unfolding lemma for `IsSignalShiftInvariant`. -/
@[simp, grind =]
theorem isSignalShiftInvariant_iff (B : H →L[ℂ] H)
    (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V)
    (L : SignalSpace H V →L[ℂ] SignalSpace H V) :
    IsSignalShiftInvariant B A L ↔ IsShiftInvariant B A (signalToTensorOp L) := by
  rfl

/-- Weak shift invariance on `SignalSpace H V` transferred via `signalToTensorEquiv`. -/
def IsSignalWeaklyShiftInvariant (B : H →L[ℂ] H)
    (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V)
    (L : SignalSpace H V →L[ℂ] SignalSpace H V) : Prop :=
  IsWeaklyShiftInvariant B A (signalToTensorOp L)

/-- Unfolding lemma for `IsSignalWeaklyShiftInvariant`. -/
@[simp, grind =]
theorem isSignalWeaklyShiftInvariant_iff (B : H →L[ℂ] H)
    (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V)
    (L : SignalSpace H V →L[ℂ] SignalSpace H V) :
    IsSignalWeaklyShiftInvariant B A L ↔ IsWeaklyShiftInvariant B A (signalToTensorOp L) := by
  rfl

end SignalShift

end ShiftInvariance

end Papers.arxiv_2403_10527
