/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Zhou, Kangkang Deng, Hongxia Wang,
   Zheng Peng, "Inexact Riemannian Gradient Descent Method for Nonconvex Optimization",
   arXiv:2409.11181, https://arxiv.org/abs/2409.11181. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_11181/README.md.
-/

public import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
public import PaperLib.Optimization.VariationalAnalysis.TwoSidedKL
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Preliminaries for Inexact Riemannian Gradient Descent

This module formalizes the Riemannian optimization preliminaries, uniform Kurdyka–Łojasiewicz (KL)
properties, and auxiliary sequence lemmas:

1. **Retractions and isometric vector transports**: `IsRetraction`, `IsVectorTransport`,
   `IsIsometricVectorTransport`, canonical `linearIsometryEquiv` inverse/adjoint realizations, and
   `HasRetractionDistBound`.
2. **Riemannian Kurdyka–Łojasiewicz (KL) property**: local `HasRKLAt`, setwise `SatisfiesRKLOn`,
   and the uniformized compact-level-set KL lemmas `rkl_compact`, `rkl_compact_infDist`, and
   `rkl_compact_quasiAdditive`.
3. **Auxiliary convergence lemmas**: `tendsto_zero_of_three_sequences` and
   `exists_subseq_tendsto_and_norm_zero`.

## Main declarations

* `Papers.arxiv_2409_11181.IsRetraction`, `Papers.arxiv_2409_11181.IsVectorTransport`,
  `Papers.arxiv_2409_11181.IsIsometricVectorTransport`,
  `Papers.arxiv_2409_11181.HasRetractionDistBound`.
* `Papers.arxiv_2409_11181.HasRKLAt`, `Papers.arxiv_2409_11181.SatisfiesRKLOn`,
  `Papers.arxiv_2409_11181.rkl_compact`, `Papers.arxiv_2409_11181.rkl_compact_infDist`,
  `Papers.arxiv_2409_11181.rkl_compact_quasiAdditive`.
* `Papers.arxiv_2409_11181.tendsto_zero_of_three_sequences`,
  `Papers.arxiv_2409_11181.exists_subseq_tendsto_and_norm_zero`.

## Source correspondence

Anchored to `Manuscript.tex` (`arXiv:2409.11181`):
* Section 2: retraction, vector transport, isometric transport, adjoint,
  inverse, `\label{RKL}` (`HasRKLAt`, `SatisfiesRKLOn`), and `\label{RKL:compact}` (`rkl_compact`).
* Section 3: `\label{R-dist}` (`HasRetractionDistBound`),
  `\label{three sequences lemma}` (`tendsto_zero_of_three_sequences`), and
  `\label{stationary point lemma}` (`exists_subseq_tendsto_and_norm_zero`).

## Formalization Notes

None in the preliminaries.
-/

@[expose] public section

open Bundle Filter Manifold Metric Module Set TauCeti TauCeti.Manifold VariationalAnalysis
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2409_11181

/-! ### 1. Retractions, vector transports, and distance bounds -/

section RetractionAndTransport

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth map `R : TM → M` is a **retraction** on `M` if `R x 0 = x` and `D (R x) 0 = id`
for every `x : M`. -/
def IsRetraction (R : ∀ x : M, TangentSpace I x → M) : Prop :=
  ContMDiff I.tangent I ∞ (fun z : TangentBundle I M ↦ R z.proj z.2) ∧
  (∀ x : M, R x 0 = x) ∧
  ∀ (x : M) (v : TangentSpace I x),
    tangentSpaceCast I (R x 0) x
      (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ R x ((tangentSpaceCastModel I x).symm u)) 0
        (tangentSpaceCastModel I x v)) = v

/-- Definitional unfolding of `IsRetraction`. -/
theorem isRetraction_def (R : ∀ x : M, TangentSpace I x → M) :
    IsRetraction I M R =
      (ContMDiff I.tangent I ∞ (fun z : TangentBundle I M ↦ R z.proj z.2) ∧
      (∀ x : M, R x 0 = x) ∧
      ∀ (x : M) (v : TangentSpace I x),
        tangentSpaceCast I (R x 0) x
          (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ R x ((tangentSpaceCastModel I x).symm u)) 0
            (tangentSpaceCastModel I x v)) = v) := rfl

/-- Characterization of `IsRetraction`. -/
@[simp, grind =]
theorem isRetraction_iff {R : ∀ x : M, TangentSpace I x → M} :
    IsRetraction I M R ↔
      ContMDiff I.tangent I ∞ (fun z : TangentBundle I M ↦ R z.proj z.2) ∧
      (∀ x : M, R x 0 = x) ∧
      ∀ (x : M) (v : TangentSpace I x),
        tangentSpaceCast I (R x 0) x
          (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ R x ((tangentSpaceCastModel I x).symm u)) 0
            (tangentSpaceCastModel I x v)) = v :=
  Iff.rfl

/-- A family of linear maps `T x η : T_x M →ₗ[ℝ] T_{R x η} M` is a **vector transport**
associated with `R` if it is smooth on the Whitney sum `TM ⊕ TM` and satisfies `T x 0 = id`. -/
def IsVectorTransport (R : ∀ x : M, TangentSpace I x → M)
    (T : ∀ (x : M) (η : TangentSpace I x), TangentSpace I x →ₗ[ℝ] TangentSpace I (R x η)) : Prop :=
  ContMDiff (I.prod 𝓘(ℝ, E × E)) I.tangent ∞
    (fun z : Bundle.TotalSpace (E × E) (TangentSpace I ×ᵇ TangentSpace I) ↦
      (⟨R z.proj z.2.1, T z.proj z.2.1 z.2.2⟩ : TangentBundle I M)) ∧
  ∀ (x : M) (ξ : TangentSpace I x), T x 0 ξ = tangentSpaceCast I x (R x 0) ξ

/-- Definitional unfolding of `IsVectorTransport`. -/
theorem isVectorTransport_def (R : ∀ x : M, TangentSpace I x → M)
    (T : ∀ (x : M) (η : TangentSpace I x), TangentSpace I x →ₗ[ℝ] TangentSpace I (R x η)) :
    IsVectorTransport I M R T =
      (ContMDiff (I.prod 𝓘(ℝ, E × E)) I.tangent ∞
        (fun z : Bundle.TotalSpace (E × E) (TangentSpace I ×ᵇ TangentSpace I) ↦
          (⟨R z.proj z.2.1, T z.proj z.2.1 z.2.2⟩ : TangentBundle I M)) ∧
      ∀ (x : M) (ξ : TangentSpace I x), T x 0 ξ = tangentSpaceCast I x (R x 0) ξ) := rfl

/-- Characterization of `IsVectorTransport`. -/
@[simp, grind =]
theorem isVectorTransport_iff {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (x : M) (η : TangentSpace I x), TangentSpace I x →ₗ[ℝ] TangentSpace I (R x η)} :
    IsVectorTransport I M R T ↔
      ContMDiff (I.prod 𝓘(ℝ, E × E)) I.tangent ∞
        (fun z : Bundle.TotalSpace (E × E) (TangentSpace I ×ᵇ TangentSpace I) ↦
          (⟨R z.proj z.2.1, T z.proj z.2.1 z.2.2⟩ : TangentBundle I M)) ∧
      ∀ (x : M) (ξ : TangentSpace I x), T x 0 ξ = tangentSpaceCast I x (R x 0) ξ :=
  Iff.rfl

section Projections

variable {I M}

/-- Smoothness of a retraction on the tangent bundle. -/
theorem IsRetraction.contMDiff {R : ∀ x : M, TangentSpace I x → M} (hR : IsRetraction I M R) :
    ContMDiff I.tangent I ∞ (fun z : TangentBundle I M ↦ R z.proj z.2) := hR.1

/-- Zero-tangent identity `R x 0 = x`. -/
theorem IsRetraction.zero {R : ∀ x : M, TangentSpace I x → M}
    (hR : IsRetraction I M R) (x : M) : R x 0 = x := hR.2.1 x

/-- Differential identity at the origin of `T_x M` in model-space coordinates. -/
theorem IsRetraction.mfderiv_zero {R : ∀ x : M, TangentSpace I x → M}
    (hR : IsRetraction I M R) (x : M) (v : TangentSpace I x) :
    tangentSpaceCast I (R x 0) x
      (mfderiv 𝓘(ℝ, E) I (fun u : E ↦ R x ((tangentSpaceCastModel I x).symm u)) 0
        (tangentSpaceCastModel I x v)) = v :=
  hR.2.2 x v

/-- Smoothness of a vector transport on `TM ⊕ TM`. -/
theorem IsVectorTransport.contMDiff {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (x : M) (η : TangentSpace I x), TangentSpace I x →ₗ[ℝ] TangentSpace I (R x η)}
    (hT : IsVectorTransport I M R T) :
    ContMDiff (I.prod 𝓘(ℝ, E × E)) I.tangent ∞
      (fun z : Bundle.TotalSpace (E × E) (TangentSpace I ×ᵇ TangentSpace I) ↦
        (⟨R z.proj z.2.1, T z.proj z.2.1 z.2.2⟩ : TangentBundle I M)) := hT.1

/-- Zero-step transport reduces to the base-point cast. -/
theorem IsVectorTransport.zero {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (x : M) (η : TangentSpace I x), TangentSpace I x →ₗ[ℝ] TangentSpace I (R x η)}
    (hT : IsVectorTransport I M R T) (x : M) (ξ : TangentSpace I x) :
    T x 0 ξ = tangentSpaceCast I x (R x 0) ξ := hT.2 x ξ

end Projections

section Isometric

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A vector transport `T` associated with `R` is **isometric** if every `T x η` preserves the
Riemannian inner product. -/
def IsIsometricVectorTransport (R : ∀ x : M, TangentSpace I x → M)
    (T : ∀ (x : M) (η : TangentSpace I x), TangentSpace I x →ₗ[ℝ] TangentSpace I (R x η)) : Prop :=
  IsVectorTransport I M R T ∧
  ∀ (x : M) (η ξ ζ : TangentSpace I x), inner ℝ (T x η ξ) (T x η ζ) = inner ℝ ξ ζ

/-- Definitional unfolding of `IsIsometricVectorTransport`. -/
theorem isIsometricVectorTransport_def (R : ∀ x : M, TangentSpace I x → M)
    (T : ∀ (x : M) (η : TangentSpace I x), TangentSpace I x →ₗ[ℝ] TangentSpace I (R x η)) :
    IsIsometricVectorTransport I M R T =
      (IsVectorTransport I M R T ∧
      ∀ (x : M) (η ξ ζ : TangentSpace I x), inner ℝ (T x η ξ) (T x η ζ) = inner ℝ ξ ζ) := rfl

/-- Characterization of `IsIsometricVectorTransport`. -/
@[simp, grind =]
theorem isIsometricVectorTransport_iff {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (x : M) (η : TangentSpace I x), TangentSpace I x →ₗ[ℝ] TangentSpace I (R x η)} :
    IsIsometricVectorTransport I M R T ↔
      IsVectorTransport I M R T ∧
      ∀ (x : M) (η ξ ζ : TangentSpace I x), inner ℝ (T x η ξ) (T x η ζ) = inner ℝ ξ ζ :=
  Iff.rfl

variable {I M}

/-- Underlying `IsVectorTransport` predicate of an isometric transport. -/
theorem IsIsometricVectorTransport.isVectorTransport {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (x : M) (η : TangentSpace I x), TangentSpace I x →ₗ[ℝ] TangentSpace I (R x η)}
    (hT : IsIsometricVectorTransport I M R T) : IsVectorTransport I M R T := hT.1

/-- An isometric vector transport preserves Riemannian inner products. -/
theorem IsIsometricVectorTransport.inner_map_map {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (x : M) (η : TangentSpace I x), TangentSpace I x →ₗ[ℝ] TangentSpace I (R x η)}
    (hT : IsIsometricVectorTransport I M R T) (x : M) (η ξ ζ : TangentSpace I x) :
    inner ℝ (T x η ξ) (T x η ζ) = inner ℝ ξ ζ := hT.2 x η ξ ζ

/-- An isometric vector transport preserves Riemannian tangent norms. -/
theorem IsIsometricVectorTransport.norm_map {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (x : M) (η : TangentSpace I x), TangentSpace I x →ₗ[ℝ] TangentSpace I (R x η)}
    (hT : IsIsometricVectorTransport I M R T) (x : M) (η ξ : TangentSpace I x) :
    ‖T x η ξ‖ = ‖ξ‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hT.inner_map_map]

/-- On a finite-dimensional manifold, an isometric vector transport `T x η` promotes to a linear
isometry equivalence `T_x M ≃ₗᵢ[ℝ] T_{R x η} M`, whose `.symm` serves as both the inverse
`T⁻¹` and the adjoint `T^\sharp`. -/
def IsIsometricVectorTransport.linearIsometryEquiv [FiniteDimensional ℝ E]
    {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (x : M) (η : TangentSpace I x), TangentSpace I x →ₗ[ℝ] TangentSpace I (R x η)}
    (hT : IsIsometricVectorTransport I M R T) (x : M) (η : TangentSpace I x) :
    TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I (R x η) :=
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    (tangentSpaceCastModel I x).symm.toLinearEquiv.finiteDimensional
  let _ : FiniteDimensional ℝ (TangentSpace I (R x η)) :=
    (tangentSpaceCastModel I (R x η)).symm.toLinearEquiv.finiteDimensional
  have hinj : Function.Injective (T x η) := by
    intro u v huv
    rw [← sub_eq_zero, ← norm_eq_zero, ← hT.norm_map x η (u - v), map_sub, huv, sub_self,
      norm_zero]
  have hfin : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ (TangentSpace I (R x η)) :=
    (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq.trans
      (tangentSpaceCastModel I (R x η)).toLinearEquiv.finrank_eq.symm
  have hsurj : Function.Surjective (T x η) :=
    (T x η).injective_iff_surjective_of_finrank_eq_finrank hfin |>.mp hinj
  { LinearEquiv.ofBijective (T x η) ⟨hinj, hsurj⟩ with
    norm_map' := fun ξ ↦ hT.norm_map x η ξ }

/-- Forward evaluation of `linearIsometryEquiv` equals `T x η`. -/
@[simp] theorem IsIsometricVectorTransport.linearIsometryEquiv_apply [FiniteDimensional ℝ E]
    {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (x : M) (η : TangentSpace I x), TangentSpace I x →ₗ[ℝ] TangentSpace I (R x η)}
    (hT : IsIsometricVectorTransport I M R T) (x : M) (η ξ : TangentSpace I x) :
    hT.linearIsometryEquiv x η ξ = T x η ξ := rfl

/-- The adjoint `T^\sharp` of an isometric vector transport equals its inverse `.symm`. -/
theorem IsIsometricVectorTransport.adjoint_eq_symm [FiniteDimensional ℝ E]
    {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (x : M) (η : TangentSpace I x), TangentSpace I x →ₗ[ℝ] TangentSpace I (R x η)}
    (hT : IsIsometricVectorTransport I M R T) (x : M) (η : TangentSpace I x)
    (ξ : TangentSpace I (R x η)) :
    let _ : FiniteDimensional ℝ (TangentSpace I x) :=
      (tangentSpaceCastModel I x).symm.toLinearEquiv.finiteDimensional
    let _ : FiniteDimensional ℝ (TangentSpace I (R x η)) :=
      (tangentSpaceCastModel I (R x η)).symm.toLinearEquiv.finiteDimensional
    LinearMap.adjoint (T x η) ξ = (hT.linearIsometryEquiv x η).symm ξ := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    (tangentSpaceCastModel I x).symm.toLinearEquiv.finiteDimensional
  let _ : FiniteDimensional ℝ (TangentSpace I (R x η)) :=
    (tangentSpaceCastModel I (R x η)).symm.toLinearEquiv.finiteDimensional
  apply ext_inner_right ℝ
  intro ζ
  rw [LinearMap.adjoint_inner_left]
  calc inner ℝ ξ (T x η ζ)
      = inner ℝ (hT.linearIsometryEquiv x η ((hT.linearIsometryEquiv x η).symm ξ))
          (hT.linearIsometryEquiv x η ζ) := by
        rw [(hT.linearIsometryEquiv x η).apply_symm_apply, hT.linearIsometryEquiv_apply]
    _ = inner ℝ ((hT.linearIsometryEquiv x η).symm ξ) ζ :=
        (hT.linearIsometryEquiv x η).inner_map_map _ _

end Isometric

end RetractionAndTransport

section RetractionDistBound

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Retraction distance bound (`κ > 0`): `dist (R x η) x ≤ κ * ‖η‖` for all `x : M` and
`η : T_x M`. -/
def HasRetractionDistBound (R : ∀ x : M, TangentSpace I x → M) (κ : ℝ) : Prop :=
  0 < κ ∧ ∀ (x : M) (η : TangentSpace I x), dist (R x η) x ≤ κ * ‖η‖

/-- Definitional unfolding of `HasRetractionDistBound`. -/
theorem hasRetractionDistBound_def (R : ∀ x : M, TangentSpace I x → M) (κ : ℝ) :
    HasRetractionDistBound I M R κ =
      (0 < κ ∧ ∀ (x : M) (η : TangentSpace I x), dist (R x η) x ≤ κ * ‖η‖) := rfl

/-- Characterization of `HasRetractionDistBound`. -/
@[simp, grind =]
theorem hasRetractionDistBound_iff {R : ∀ x : M, TangentSpace I x → M} {κ : ℝ} :
    HasRetractionDistBound I M R κ ↔
      0 < κ ∧ ∀ (x : M) (η : TangentSpace I x), dist (R x η) x ≤ κ * ‖η‖ := Iff.rfl

variable {I M}

/-- Positivity of the retraction distance constant `κ`. -/
theorem HasRetractionDistBound.κ_pos {R : ∀ x : M, TangentSpace I x → M} {κ : ℝ}
    (h : HasRetractionDistBound I M R κ) : 0 < κ := h.1

/-- Pointwise bound `dist (R x η) x ≤ κ * ‖η‖`. -/
theorem HasRetractionDistBound.dist_le {R : ∀ x : M, TangentSpace I x → M} {κ : ℝ}
    (h : HasRetractionDistBound I M R κ) (x : M) (η : TangentSpace I x) :
    dist (R x η) x ≤ κ * ‖η‖ := h.2 x η

end RetractionDistBound

/-! ### 2. Riemannian Kurdyka–Łojasiewicz (KL) property and uniformization -/

section RiemannianKL

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M]

/-- `f : M → ℝ` satisfies the **Riemannian Kurdyka–Łojasiewicz (KL) property** at `xbar` with
neighborhood `U ∈ 𝓝 xbar`, horizon `δ > 0`, and desingularizing function `φ` if
`TauCeti.IsDesingularizingOn δ φ` and `φ' (f x - f xbar) * ‖grad f x‖ ≥ 1` for every `x ∈ U` with
`f xbar < f x < f xbar + δ`. -/
def HasRKLAt (f : M → ℝ) (xbar : M) (U : Set M) (δ : ℝ) (φ : ℝ → ℝ) : Prop :=
  U ∈ 𝓝 xbar ∧ TauCeti.IsDesingularizingOn δ φ ∧
    ∀ x ∈ U, f xbar < f x → f x < f xbar + δ → 1 ≤ deriv φ (f x - f xbar) * ‖mgradient I f x‖

/-- Definitional unfolding of `HasRKLAt`. -/
theorem hasRKLAt_def (f : M → ℝ) (xbar : M) (U : Set M) (δ : ℝ) (φ : ℝ → ℝ) :
    HasRKLAt I f xbar U δ φ =
      (U ∈ 𝓝 xbar ∧ TauCeti.IsDesingularizingOn δ φ ∧
        ∀ x ∈ U, f xbar < f x → f x < f xbar + δ →
          1 ≤ deriv φ (f x - f xbar) * ‖mgradient I f x‖) := rfl

/-- Characterization of `HasRKLAt`. -/
@[simp, grind =]
theorem hasRKLAt_iff {f : M → ℝ} {xbar : M} {U : Set M} {δ : ℝ} {φ : ℝ → ℝ} :
    HasRKLAt I f xbar U δ φ ↔
      U ∈ 𝓝 xbar ∧ TauCeti.IsDesingularizingOn δ φ ∧
        ∀ x ∈ U, f xbar < f x → f x < f xbar + δ →
          1 ≤ deriv φ (f x - f xbar) * ‖mgradient I f x‖ := Iff.rfl

/-- `f` satisfies the **Riemannian KL property at every point of `Ω`**. -/
def SatisfiesRKLOn (f : M → ℝ) (Ω : Set M) : Prop :=
  ∀ xbar ∈ Ω, ∃ U δ φ, HasRKLAt I f xbar U δ φ

/-- Definitional unfolding of `SatisfiesRKLOn`. -/
theorem satisfiesRKLOn_def (f : M → ℝ) (Ω : Set M) :
    SatisfiesRKLOn I f Ω = ∀ xbar ∈ Ω, ∃ U δ φ, HasRKLAt I f xbar U δ φ := rfl

/-- Characterization of `SatisfiesRKLOn`. -/
@[simp, grind =]
theorem satisfiesRKLOn_iff {f : M → ℝ} {Ω : Set M} :
    SatisfiesRKLOn I f Ω ↔ ∀ xbar ∈ Ω, ∃ U δ φ, HasRKLAt I f xbar U δ φ := Iff.rfl

end RiemannianKL

section UniformKL

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M]

private lemma exists_tube_subcover_of_isCompact_metric
    {Ω : Set M} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    {r : Ω → ℝ} (hr : ∀ x : Ω, 0 < r x) :
    ∃ (s : Finset Ω) (hs : s.Nonempty),
      0 < s.inf' hs (fun x ↦ r x / 2) ∧
      ∀ u : M, (∃ v ∈ Ω, dist u v < s.inf' hs (fun x ↦ r x / 2)) →
        ∃ x ∈ s, u ∈ Metric.ball x.1 (r x) := by
  have hcover : Ω ⊆ ⋃ x : Ω, Metric.ball x.1 (r x / 2) := fun x hx ↦
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr ⟨x, hx⟩))⟩
  obtain ⟨s, hscover⟩ := hΩ.elim_finite_subcover
    (fun x : Ω ↦ Metric.ball x.1 (r x / 2)) (fun _ ↦ Metric.isOpen_ball) hcover
  have hs : s.Nonempty := by
    obtain ⟨w, hw⟩ := hne
    obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.1 (hscover hw)
    exact ⟨x, hx⟩
  refine ⟨s, hs, (Finset.lt_inf'_iff hs).2 fun x _ ↦ half_pos (hr x), fun u ⟨v, hvΩ, huv⟩ ↦ ?_⟩
  obtain ⟨x, hxs, hvx⟩ := Set.mem_iUnion₂.1 (hscover hvΩ)
  refine ⟨x, hxs, ?_⟩
  rw [Metric.mem_ball] at hvx ⊢
  have hε : s.inf' hs (fun z ↦ r z / 2) ≤ r x / 2 := Finset.inf'_le (f := fun z ↦ r z / 2) hxs
  have htri : dist u x.1 ≤ dist u v + dist v x.1 := dist_triangle u v x.1
  linarith

private lemma isDesingularizingOn_finset_sum_rkl {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {η : ℝ} {ψ : ι → ℝ → ℝ} (hη : 0 < η)
    (hψ : ∀ i ∈ s, TauCeti.IsDesingularizingOn η (ψ i)) :
    TauCeti.IsDesingularizingOn η (fun r ↦ ∑ i ∈ s, ψ i r) := by
  have hcont : ∀ (t : Finset ι), (∀ i ∈ t, ContinuousOn (ψ i) (Ico 0 η)) →
      ContinuousOn (fun r ↦ ∑ i ∈ t, ψ i r) (Ico 0 η) := fun t ht ↦ by
    classical
    induction t using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a t ha ih =>
      exact ((ht a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))).congr fun r _ ↦ by
          simp [Finset.sum_insert ha]
  have hconc : ∀ (t : Finset ι), (∀ i ∈ t, ConcaveOn ℝ (Ico 0 η) (ψ i)) →
      ConcaveOn ℝ (Ico 0 η) (fun r ↦ ∑ i ∈ t, ψ i r) := fun t ht ↦ by
    classical
    induction t using Finset.induction_on with
    | empty => simpa using concaveOn_const (0 : ℝ) (convex_Ico 0 η)
    | insert a t ha ih =>
      exact ((ht a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))).congr fun r _ ↦ by
          simp [Finset.sum_insert ha]
  refine TauCeti.isDesingularizingOn_iff.2
    ⟨hη, Finset.sum_eq_zero fun i hi ↦ (hψ i hi).map_zero,
      hcont s fun i hi ↦ (hψ i hi).continuousOn,
      hconc s fun i hi ↦ (hψ i hi).concaveOn, fun r hr ↦ ?_⟩
  have hderiv : HasDerivAt (fun t ↦ ∑ i ∈ s, ψ i t) (∑ i ∈ s, deriv (ψ i) r) r :=
    HasDerivAt.fun_sum fun i hi ↦ ((hψ i hi).differentiableAt hr).hasDerivAt
  exact ⟨hderiv.differentiableAt,
    hderiv.deriv.symm ▸ Finset.sum_pos (fun i hi ↦ (hψ i hi).deriv_pos hr) hs⟩

/-- **Uniformized Riemannian KL lemma on compact constant-value sets**: if `Ω` is compact,
`h` is constant on `Ω`, and `h` satisfies `HasRKLAt` at every point of `Ω`, then a single
desingularizing function `φ` works uniformly on a tube around `Ω`. (Stated with explicit witness
`∃ v ∈ Ω, dist u v < ωbar` so empty `Ω` does not hit Mathlib's `Metric.infDist _ ∅ = 0`
default.) -/
theorem rkl_compact {Ω : Set M} (hΩ : IsCompact Ω) {h : M → ℝ}
    (hconst : ∀ u v, u ∈ Ω → v ∈ Ω → h u = h v) (hrkl : SatisfiesRKLOn I h Ω) :
    ∃ (ωbar δ : ℝ) (φ : ℝ → ℝ),
      0 < ωbar ∧ TauCeti.IsDesingularizingOn δ φ ∧
      ∀ (ubar : M), ubar ∈ Ω →
        ∀ (u : M), (∃ v ∈ Ω, dist u v < ωbar) → h ubar < h u → h u < h ubar + δ →
          1 ≤ deriv φ (h u - h ubar) * ‖mgradient I h u‖ := by
  by_cases hne : Ω.Nonempty
  · choose U δ φ hU using fun x : Ω ↦ hrkl x.1 x.2
    have hr : ∀ x : Ω, ∃ r > (0 : ℝ), Metric.ball x.1 r ⊆ U x :=
      fun x ↦ Metric.mem_nhds_iff.1 (hU x).1
    choose r hr_pos hr_sub using hr
    obtain ⟨s, hs, hω_pos, htube⟩ := exists_tube_subcover_of_isCompact_metric hΩ hne hr_pos
    let ωbar : ℝ := s.inf' hs fun x ↦ r x / 2
    let δ₀ : ℝ := s.inf' hs fun x ↦ δ x
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hs).2 fun x _ ↦ (hU x).2.1.eta_pos
    let Φ : ℝ → ℝ := fun t ↦ ∑ x ∈ s, φ x t
    have hΦ : TauCeti.IsDesingularizingOn δ₀ Φ :=
      isDesingularizingOn_finset_sum_rkl hs hδ₀_pos fun x hx ↦
        (hU x).2.1.mono hδ₀_pos (Finset.inf'_le (f := fun z ↦ δ z) hx)
    refine ⟨ωbar, δ₀, Φ, hω_pos, hΦ, fun ubar hubar u hu hlt_lo hlt_hi ↦ ?_⟩
    obtain ⟨x, hxs, hux⟩ := htube u hu
    have hval : h ubar = h x.1 := hconst ubar x.1 hubar x.2
    rw [hval] at hlt_lo hlt_hi ⊢
    have hδ_le : δ₀ ≤ δ x := Finset.inf'_le (f := fun z ↦ δ z) hxs
    have hk_x := (hU x).2.2 u (hr_sub x hux) hlt_lo (by linarith : h u < h x.1 + δ x)
    set t : ℝ := h u - h x.1
    have ht : t ∈ Ioo 0 δ₀ := ⟨sub_pos.2 hlt_lo, by linarith⟩
    have hderiv_eq : deriv Φ t = ∑ z ∈ s, deriv (φ z) t :=
      (HasDerivAt.fun_sum fun z hz ↦
        (((hU z).2.1.mono hδ₀_pos
          (Finset.inf'_le (f := fun w ↦ δ w) hz)).differentiableAt ht).hasDerivAt).deriv
    have hderiv_le : deriv (φ x) t ≤ deriv Φ t := by
      rw [hderiv_eq]
      exact Finset.single_le_sum (fun z hz ↦
        (((hU z).2.1.mono hδ₀_pos
          (Finset.inf'_le (f := fun w ↦ δ w) hz)).deriv_pos ht).le) hxs
    exact hk_x.trans (mul_le_mul_of_nonneg_right hderiv_le (norm_nonneg _))
  · refine ⟨1, 1, id, zero_lt_one,
      ⟨zero_lt_one, rfl, continuousOn_id, concaveOn_id (convex_Ico 0 1), fun r _ ↦
        ⟨differentiableAt_id, by simp⟩⟩,
      fun ubar hubar ↦ (hne ⟨ubar, hubar⟩).elim⟩

/-- `Metric.infDist` version of `rkl_compact` for nonempty compact `Ω`. -/
theorem rkl_compact_infDist {Ω : Set M} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    {h : M → ℝ} (hconst : ∀ u v, u ∈ Ω → v ∈ Ω → h u = h v) (hrkl : SatisfiesRKLOn I h Ω) :
    ∃ (ωbar δ : ℝ) (φ : ℝ → ℝ),
      0 < ωbar ∧ TauCeti.IsDesingularizingOn δ φ ∧
      ∀ (ubar : M), ubar ∈ Ω →
        ∀ (u : M), Metric.infDist u Ω < ωbar → h ubar < h u → h u < h ubar + δ →
          1 ≤ deriv φ (h u - h ubar) * ‖mgradient I h u‖ := by
  obtain ⟨ωbar, δ, φ, hω, hφ, hunif⟩ := rkl_compact (I := I) hΩ hconst hrkl
  exact ⟨ωbar, δ, φ, hω, hφ, fun ubar hubar u hu ↦
    hunif ubar hubar u ((Metric.infDist_lt_iff hne).1 hu)⟩

/-- **Quasi-additive uniformized Riemannian KL lemma**: if every point of a nonempty compact
constant-value set `Ω` admits a quasi-additive desingularizing function, then a single
quasi-additive desingularizing function works uniformly on a tube around `Ω`. -/
theorem rkl_compact_quasiAdditive {Ω : Set M} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    {h : M → ℝ} (hconst : ∀ u v, u ∈ Ω → v ∈ Ω → h u = h v)
    (hrkl : ∀ xbar ∈ Ω, ∃ U δ c φ,
      IsQuasiAdditiveDesingularizingOn δ c φ ∧ HasRKLAt I h xbar U δ φ) :
    ∃ (ωbar δ c : ℝ) (φ : ℝ → ℝ),
      0 < ωbar ∧ IsQuasiAdditiveDesingularizingOn δ c φ ∧
      ∀ (ubar : M), ubar ∈ Ω →
        ∀ (u : M), (∃ v ∈ Ω, dist u v < ωbar) → h ubar < h u → h u < h ubar + δ →
          1 ≤ deriv φ (h u - h ubar) * ‖mgradient I h u‖ := by
  choose U δ c φ hqa hU using fun x : Ω ↦ hrkl x.1 x.2
  have hr : ∀ x : Ω, ∃ r > (0 : ℝ), Metric.ball x.1 r ⊆ U x :=
    fun x ↦ Metric.mem_nhds_iff.1 (hU x).1
  choose r hr_pos hr_sub using hr
  obtain ⟨s, hs, hω_pos, htube⟩ := exists_tube_subcover_of_isCompact_metric hΩ hne hr_pos
  let ωbar : ℝ := s.inf' hs fun x ↦ r x / 2
  let δ₀ : ℝ := s.inf' hs fun x ↦ δ x
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hs).2 fun x _ ↦ (hU x).2.1.eta_pos
  let Φ : ℝ → ℝ := fun t ↦ ∑ x ∈ s, φ x t
  have hΦ_qa : IsQuasiAdditiveDesingularizingOn δ₀ (2 * (s.card : ℝ) * s.sup' hs c) Φ :=
    isQuasiAdditiveDesingularizingOn_finset_sum hs hδ₀_pos fun x hx ↦
      (hqa x).mono_eta hδ₀_pos (Finset.inf'_le (f := fun z ↦ δ z) hx)
  refine ⟨ωbar, δ₀, 2 * (s.card : ℝ) * s.sup' hs c, Φ, hω_pos, hΦ_qa,
    fun ubar hubar u hu hlt_lo hlt_hi ↦ ?_⟩
  obtain ⟨x, hxs, hux⟩ := htube u hu
  have hval : h ubar = h x.1 := hconst ubar x.1 hubar x.2
  rw [hval] at hlt_lo hlt_hi ⊢
  have hδ_le : δ₀ ≤ δ x := Finset.inf'_le (f := fun z ↦ δ z) hxs
  have hk_x := (hU x).2.2 u (hr_sub x hux) hlt_lo (by linarith : h u < h x.1 + δ x)
  set t : ℝ := h u - h x.1
  have ht : t ∈ Ioo 0 δ₀ := ⟨sub_pos.2 hlt_lo, by linarith⟩
  have hderiv_eq : deriv Φ t = ∑ z ∈ s, deriv (φ z) t :=
    (HasDerivAt.fun_sum fun z hz ↦
      (((hU z).2.1.mono hδ₀_pos
        (Finset.inf'_le (f := fun w ↦ δ w) hz)).differentiableAt ht).hasDerivAt).deriv
  have hderiv_le : deriv (φ x) t ≤ deriv Φ t := by
    rw [hderiv_eq]
    exact Finset.single_le_sum (fun z hz ↦
      (((hU z).2.1.mono hδ₀_pos
        (Finset.inf'_le (f := fun w ↦ δ w) hz)).deriv_pos ht).le) hxs
  exact hk_x.trans (mul_le_mul_of_nonneg_right hderiv_le (norm_nonneg _))

end UniformKL

/-! ### 3. Auxiliary sequence and cluster-point lemmas -/

section SequenceLemmas

private lemma exists_finset_Ico_sum_lt {u : ℕ → ℝ} (hu_nn : ∀ k, 0 ≤ u k)
    (hu_sum : Summable u) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ m, ∑ k ∈ Finset.Ico m n, u k < ε := by
  have hc := summable_iff_cauchySeq_finset.1 hu_sum
  rw [Metric.cauchySeq_iff] at hc
  obtain ⟨s₀, hs₀⟩ := hc ε hε
  refine ⟨Finset.sup s₀ id + 1, fun m hm n _ ↦ ?_⟩
  have hm' : Disjoint s₀ (Finset.Ico m n) := by
    rw [Finset.disjoint_left]
    intro x hxs hxm
    rw [Finset.mem_Ico] at hxm
    have hx_le : x ≤ Finset.sup s₀ id := Finset.le_sup (f := id) hxs
    omega
  have hdiff := hs₀ (s₀ ∪ Finset.Ico m n) Finset.subset_union_left s₀ le_rfl
  have heq : (∑ k ∈ s₀ ∪ Finset.Ico m n, u k) - ∑ k ∈ s₀, u k =
      ∑ k ∈ Finset.Ico m n, u k := by
    rw [Finset.sum_union hm', add_sub_cancel_left]
  rw [Real.dist_eq, heq, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ hu_nn k)] at hdiff
  exact hdiff

private lemma sum_Ico_succ_sub (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (f (i + 1) - f i) = f b - f a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a d), ih]
    ring

/-- **Three-sequences lemma**: if `α, β, γ : ℕ → ℝ` are nonnegative, `β` is bounded and
non-summable, `γ` and `β * α²` are summable, and `α (k + 1) - α k ≤ β k * α k + γ k`
eventually, then `α k → 0`. -/
theorem tendsto_zero_of_three_sequences {α β γ : ℕ → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k) (hγ : ∀ k, 0 ≤ γ k)
    (hstep : ∀ᶠ k in atTop, α (k + 1) - α k ≤ β k * α k + γ k)
    (hβ_bdd : BddAbove (Set.range β))
    (hβ_div : ¬ Summable β)
    (hγ_sum : Summable γ)
    (hβα_sum : Summable (fun k ↦ β k * α k ^ 2)) :
    Tendsto α atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := hβ_bdd
  have hM_nn : 0 ≤ M := (hβ 0).trans (hM ⟨0, rfl⟩)
  let δ : ℝ := ε / (4 + M)
  have hδ_pos : 0 < δ := by positivity
  have hε_eq : (4 + M) * δ = ε := by
    dsimp [δ]
    field_simp
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hstep
  obtain ⟨N₂, hN₂⟩ := exists_finset_Ico_sum_lt hγ hγ_sum hδ_pos
  obtain ⟨N₃, hN₃⟩ := exists_finset_Ico_sum_lt
    (fun k ↦ mul_nonneg (hβ k) (sq_nonneg _)) hβα_sum (sq_pos_of_pos hδ_pos)
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.1 (hγ_sum.tendsto_atTop_zero (Iio_mem_nhds hδ_pos))
  let N₀ : ℕ := max (max N₁ N₂) (max N₃ N₄)
  have hfreq_lt : ∃ m ≥ N₀, α m < δ := by
    by_contra hnone
    push Not at hnone
    have hsum_le : ∀ n ≥ N₀, ∑ k ∈ Finset.Ico N₀ n, β k ≤
        (∑ k ∈ Finset.Ico N₀ n, β k * α k ^ 2) / δ ^ 2 := by
      intro n _
      rw [le_div_iff₀ (sq_pos_of_pos hδ_pos), Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hαk : δ ^ 2 ≤ α k ^ 2 := pow_le_pow_left₀ hδ_pos.le (hnone k hk.1) 2
      have hmul := mul_le_mul_of_nonneg_left hαk (hβ k)
      linarith
    have hsum_bdd : BddAbove (Set.range fun n ↦ ∑ k ∈ Finset.Ico 0 n, β k) := by
      refine ⟨(∑ k ∈ Finset.Ico 0 N₀, β k) + (∑' k, β k * α k ^ 2) / δ ^ 2, ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp only
      rcases le_or_gt n N₀ with hn | hn
      · have hle : ∑ k ∈ Finset.Ico 0 n, β k ≤ ∑ k ∈ Finset.Ico 0 N₀, β k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hn)
            fun k _ _ ↦ hβ k
        have htsum_nn : 0 ≤ ∑' k, β k * α k ^ 2 :=
          tsum_nonneg fun k ↦ mul_nonneg (hβ k) (sq_nonneg (α k))
        linarith [div_nonneg htsum_nn (sq_nonneg δ)]
      · rw [← Finset.sum_Ico_consecutive (fun k ↦ β k) (Nat.zero_le N₀) hn.le]
        have htail := hsum_le n hn.le
        have htsum : ∑ k ∈ Finset.Ico N₀ n, β k * α k ^ 2 ≤ ∑' k, β k * α k ^ 2 :=
          hβα_sum.sum_le_tsum _ fun k _ ↦ mul_nonneg (hβ k) (sq_nonneg _)
        have hdiv : (∑ k ∈ Finset.Ico N₀ n, β k * α k ^ 2) / δ ^ 2 ≤
            (∑' k, β k * α k ^ 2) / δ ^ 2 :=
          div_le_div_of_nonneg_right htsum (sq_nonneg δ)
        linarith
    obtain ⟨C, hC⟩ := hsum_bdd
    exact hβ_div (summable_of_sum_range_le hβ fun n ↦ by
      have hn_le := hC ⟨n, rfl⟩
      dsimp only at hn_le
      rwa [← Finset.range_eq_Ico] at hn_le)
  obtain ⟨m, hmN₀, hm_lt⟩ := hfreq_lt
  refine ⟨m, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hα k)]
  by_cases hαk : α k < (4 + M) * δ
  · exact hαk.trans_eq hε_eq
  · push Not at hαk
    have hlt_mk : m < k := by
      by_contra hle
      have heqm : k = m := le_antisymm (not_lt.1 hle) hk
      subst heqm
      nlinarith [mul_nonneg hM_nn hδ_pos.le]
    -- Pick the last index `j ∈ [m, k)` with `α j < δ`.
    let S := (Finset.Ico m k).filter (fun j ↦ α j < δ)
    have hmS : m ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, hlt_mk⟩, hm_lt⟩
    let j : ℕ := S.max' ⟨m, hmS⟩
    have hjS : j ∈ S := Finset.max'_mem S ⟨m, hmS⟩
    rw [Finset.mem_filter, Finset.mem_Ico] at hjS
    have hj1k : j + 1 ≤ k := hjS.1.2
    have hj_mid : ∀ i, j < i → i < k → δ ≤ α i := by
      intro i hji hik
      by_contra hlt_i
      push Not at hlt_i
      have hiS : i ∈ S := Finset.mem_filter.2
        ⟨Finset.mem_Ico.2 ⟨hjS.1.1.trans hji.le, hik⟩, hlt_i⟩
      exact (Finset.le_max' S i hiS).not_gt hji
    have h_succ : α (j + 1) ≤ (1 + M) * δ + δ := by
      have hjN₁ : N₁ ≤ j := (le_trans (le_max_left _ _) (le_max_left _ _)).trans
        (hmN₀.trans hjS.1.1)
      have hjN₄ : N₄ ≤ j := (le_trans (le_max_right _ _) (le_max_right _ _)).trans
        (hmN₀.trans hjS.1.1)
      have hst := hN₁ j hjN₁
      have hβj : β j ≤ M := hM ⟨j, rfl⟩
      have hγj : γ j < δ := hN₄ j hjN₄
      nlinarith [hα j, hβ j, hjS.2]
    have hsum_steps : α k - α (j + 1) ≤
        ∑ i ∈ Finset.Ico (j + 1) k, (β i * α i + γ i) := by
      rw [← sum_Ico_succ_sub α hj1k]
      refine Finset.sum_le_sum fun i hi ↦ hN₁ i ?_
      rw [Finset.mem_Ico] at hi
      exact (le_trans (le_max_left _ _) (le_max_left _ _)).trans
        (hmN₀.trans (hjS.1.1.trans ((Nat.le_succ j).trans hi.1)))
    have hβα_bound : ∑ i ∈ Finset.Ico (j + 1) k, β i * α i ≤
        (∑ i ∈ Finset.Ico (j + 1) k, β i * α i ^ 2) / δ := by
      rw [le_div_iff₀ hδ_pos, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      have hδ_le_α : δ ≤ α i := hj_mid i hi.1 hi.2
      have hsq_le : α i * δ ≤ α i ^ 2 := by nlinarith [hα i]
      calc β i * α i * δ = β i * (α i * δ) := by ring
        _ ≤ β i * α i ^ 2 := mul_le_mul_of_nonneg_left hsq_le (hβ i)
    have hj1_N₂ : N₂ ≤ j + 1 := (le_trans (le_max_right _ _) (le_max_left _ _)).trans
      (hmN₀.trans (hjS.1.1.trans (Nat.le_succ j)))
    have hj1_N₃ : N₃ ≤ j + 1 := (le_trans (le_max_left _ _) (le_max_right _ _)).trans
      (hmN₀.trans (hjS.1.1.trans (Nat.le_succ j)))
    have htail₁ : ∑ i ∈ Finset.Ico (j + 1) k, β i * α i ^ 2 < δ ^ 2 :=
      hN₃ (j + 1) hj1_N₃ k hjS.1.2
    have htail₂ : ∑ i ∈ Finset.Ico (j + 1) k, γ i < δ :=
      hN₂ (j + 1) hj1_N₂ k hjS.1.2
    have hdiv_lt : (∑ i ∈ Finset.Ico (j + 1) k, β i * α i ^ 2) / δ < δ := by
      rw [div_lt_iff₀ hδ_pos, ← sq]
      exact htail₁
    rw [Finset.sum_add_distrib] at hsum_steps
    linarith

private lemma dist_le_sum_Ico_dist {M : Type*} [PseudoMetricSpace M]
    (x : ℕ → M) {p r : ℕ} (hpr : p ≤ r) :
    dist (x p) (x r) ≤ ∑ i ∈ Finset.Ico p r, dist (x (i + 1)) (x i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpr
  clear hpr
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right p d)]
    exact (dist_triangle (x p) (x (p + d)) (x (p + d + 1))).trans
      (add_le_add ih (le_of_eq (dist_comm _ _)))

/-- **Stationary-point subsequence lemma**: if `∑ k, dist (x (k + 1)) (x k) * ‖η k‖` is summable,
`xbar` is a cluster point of `x`, and `0` is a cluster point of `k ↦ ‖η k‖`, then there exists a
strictly increasing subsequence `φ : ℕ → ℕ` such that `x (φ n) → xbar` and `‖η (φ n)‖ → 0`. -/
theorem exists_subseq_tendsto_and_norm_zero
    {M : Type*} [MetricSpace M] {V : M → Type*} [∀ y, SeminormedAddCommGroup (V y)]
    {x : ℕ → M} {η : ∀ k, V (x k)} {xbar : M}
    (hsum : Summable (fun k ↦ dist (x (k + 1)) (x k) * ‖η k‖))
    (hx_cl : MapClusterPt xbar atTop x)
    (hη_cl : MapClusterPt (0 : ℝ) atTop (fun k ↦ ‖η k‖)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ x (φ n)) atTop (𝓝 xbar) ∧
      Tendsto (fun n ↦ ‖η (φ n)‖) atTop (𝓝 0) := by
  have hjoint : ∀ (N : ℕ) {ε : ℝ}, 0 < ε →
      ∃ k ≥ N, dist (x k) xbar < ε ∧ ‖η k‖ < ε := by
    intro N ε hε
    by_contra hnone
    push Not at hnone
    have hε2 : 0 < ε ^ 2 / 2 := by positivity
    obtain ⟨N₁, hN₁⟩ := exists_finset_Ico_sum_lt
      (fun k ↦ mul_nonneg dist_nonneg (norm_nonneg _)) hsum hε2
    let M₀ : ℕ := max N N₁
    have hx_freq : ∃ᶠ k in atTop, dist (x k) xbar < ε / 2 := by
      rw [mapClusterPt_iff_frequently] at hx_cl
      exact hx_cl (Metric.ball xbar (ε / 2)) (Metric.ball_mem_nhds xbar (half_pos hε))
    obtain ⟨p, hpx, hpM₀⟩ := (hx_freq.and_eventually (eventually_ge_atTop M₀)).exists
    have hη_freq : ∃ᶠ k in atTop, ‖η k‖ < ε := by
      rw [mapClusterPt_iff_frequently] at hη_cl
      have hfreq := hη_cl (Metric.ball (0 : ℝ) ε) (Metric.ball_mem_nhds 0 hε)
      exact hfreq.mono fun k hk ↦ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hk
    obtain ⟨q, hqη, hqp⟩ := (hη_freq.and_eventually (eventually_ge_atTop (p + 1))).exists
    have hq_dist : ε ≤ dist (x q) xbar := by
      by_contra hlt
      exact (not_lt.2 (hnone q (by omega) (not_le.1 hlt))).elim hqη
    let S := (Finset.Ioc p q).filter (fun i ↦ ε ≤ dist (x i) xbar)
    have hqS : q ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩, hq_dist⟩
    let r : ℕ := S.min' ⟨q, hqS⟩
    have hrS : r ∈ S := Finset.min'_mem S ⟨q, hqS⟩
    rw [Finset.mem_filter, Finset.mem_Ioc] at hrS
    have hmid : ∀ i ∈ Finset.Ico p r, ε ≤ ‖η i‖ := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hix : dist (x i) xbar < ε := by
        rcases eq_or_lt_of_le hi.1 with rfl | hpi
        · linarith
        · by_contra hge
          have hiS : i ∈ S := Finset.mem_filter.2
            ⟨Finset.mem_Ioc.2 ⟨hpi, hi.2.le.trans hrS.1.2⟩, not_lt.1 hge⟩
          exact (Finset.min'_le S i hiS).not_gt hi.2
      exact hnone i (by omega) hix
    have hdist_pr : ε / 2 < dist (x p) (x r) := by
      have htri : dist (x r) xbar ≤ dist (x r) (x p) + dist (x p) xbar :=
        dist_triangle (x r) (x p) xbar
      rw [dist_comm (x r) (x p)] at htri
      linarith [hrS.2]
    have hsum_pr : ε ^ 2 / 2 < ∑ i ∈ Finset.Ico p r, dist (x (i + 1)) (x i) * ‖η i‖ := by
      have h1 : ε / 2 < ∑ i ∈ Finset.Ico p r, dist (x (i + 1)) (x i) :=
        hdist_pr.trans_le (dist_le_sum_Ico_dist x hrS.1.1.le)
      have h2 : ε * (ε / 2) < ε * ∑ i ∈ Finset.Ico p r, dist (x (i + 1)) (x i) :=
        mul_lt_mul_of_pos_left h1 hε
      have h3 : ε * ∑ i ∈ Finset.Ico p r, dist (x (i + 1)) (x i) ≤
          ∑ i ∈ Finset.Ico p r, dist (x (i + 1)) (x i) * ‖η i‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hmid i hi) dist_nonneg
      linarith
    have htail_pr : ∑ i ∈ Finset.Ico p r, dist (x (i + 1)) (x i) * ‖η i‖ < ε ^ 2 / 2 :=
      hN₁ p ((le_max_right N N₁).trans hpM₀) r hrS.1.1.le
    linarith
  have hex : ∀ (N m : ℕ),
      ∃ k ≥ N, dist (x k) xbar < 1 / ((m : ℝ) + 1) ∧ ‖η k‖ < 1 / ((m : ℝ) + 1) :=
    fun N m ↦ hjoint N (by positivity)
  let nextIdx : ℕ → ℕ → ℕ := fun N m ↦ (hex N m).choose
  let φ : ℕ → ℕ := Nat.rec (nextIdx 0 0) (fun m pm ↦ nextIdx (pm + 1) (m + 1))
  have hφ_succ : ∀ m : ℕ, φ m < φ (m + 1) := fun m ↦
    Nat.lt_of_succ_le (hex (φ m + 1) (m + 1)).choose_spec.1
  have hφ_bound : ∀ m : ℕ,
      dist (x (φ m)) xbar < 1 / ((m : ℝ) + 1) ∧ ‖η (φ m)‖ < 1 / ((m : ℝ) + 1) := by
    intro m
    cases m with
    | zero => exact (hex 0 0).choose_spec.2
    | succ m => exact (hex (φ m + 1) (m + 1)).choose_spec.2
  have hinv_tend : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨φ, strictMono_nat_of_lt_succ hφ_succ, ?_, ?_⟩
  · exact tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ (hφ_bound m).1.le) hinv_tend)
  · exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ (hφ_bound m).2.le) hinv_tend

/-- Infinite index-set version of `exists_subseq_tendsto_and_norm_zero`. -/
theorem exists_infinite_tendsto_and_norm_zero
    {M : Type*} [MetricSpace M] {V : M → Type*} [∀ y, SeminormedAddCommGroup (V y)]
    {x : ℕ → M} {η : ∀ k, V (x k)} {xbar : M}
    (hsum : Summable (fun k ↦ dist (x (k + 1)) (x k) * ‖η k‖))
    (hx_cl : MapClusterPt xbar atTop x)
    (hη_cl : MapClusterPt (0 : ℝ) atTop (fun k ↦ ‖η k‖)) :
    ∃ J : Set ℕ, J.Infinite ∧
      Tendsto x (atTop ⊓ 𝓟 J) (𝓝 xbar) ∧
      Tendsto (fun k ↦ ‖η k‖) (atTop ⊓ 𝓟 J) (𝓝 0) := by
  obtain ⟨φ, hφ_mono, hx_tend, hη_tend⟩ :=
    exists_subseq_tendsto_and_norm_zero hsum hx_cl hη_cl
  refine ⟨Set.range φ, Set.infinite_range_of_injective hφ_mono.injective, ?_, ?_⟩
  · rw [Metric.tendsto_nhds] at hx_tend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hx_tend ε hε)
    rw [Filter.eventually_inf_principal]
    refine eventually_atTop.2 ⟨φ N, fun k hk ⟨n, hn⟩ ↦ ?_⟩
    subst hn
    exact hN n (hφ_mono.le_iff_le.1 hk)
  · rw [Metric.tendsto_nhds] at hη_tend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hη_tend ε hε)
    rw [Filter.eventually_inf_principal]
    refine eventually_atTop.2 ⟨φ N, fun k hk ⟨n, hn⟩ ↦ ?_⟩
    subst hn
    exact hN n (hφ_mono.le_iff_le.1 hk)

end SequenceLemmas

end Papers.arxiv_2409_11181
end
