module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasile Pop, Iuliana Teodorescu, Razvan
   Teodorescu, "Restricted isometric compression of sparse datasets into low-dimensional
   varieties", arXiv:2405.06200 (v1), https://arxiv.org/abs/2405.06200. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.PositiveSpaceForm
public import PaperLib.Geometry.Riemannian.SpaceForm
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Scaling
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Topology

/-!
# Generalized Restricted Isometric Projections into Riemannian Manifolds

Formalizes the generalized restricted isometric projection framework (`Fundamental Problem`,
`Remark 2.1`, `Remark 2.2`) and counterexamples to `Theorem 2.3` from Section 2.1 of Vasile Pop,
Iuliana Teodorescu, and Razvan Teodorescu, *"Restricted isometric compression of sparse datasets
into low-dimensional varieties"* (`arXiv:2405.06200v1`).

## Main declarations

- `Papers.arxiv_2405_06200.HasRestrictedIsometricProjection`,
  `Papers.arxiv_2405_06200.exists_restrictedIsometricProjection_witness`:
  `m`-dimensional Euclidean restricted isometric projection of `pts : Fin n → ℝ^N` onto `H ≤ ℝ^N`
  with distortion constant `δ ∈ (0, 1)` and explicit non-degenerate intended-domain witnesses.
- `Papers.arxiv_2405_06200.ExtendedRestrictedIsometricEmbedding`,
  `Papers.arxiv_2405_06200.HasExtendedRestrictedIsometricProperty`:
  Riemannian manifold extension of a restricted isometric projection via an inverse local chart
  `φ_P : T_P M → M` with `d(φ_P)_0 = id` and explicit `C * δ` pairwise distance distortion.
- `Papers.arxiv_2405_06200.IsNormalDomain.toExtendedRestrictedIsometricEmbedding`,
  `Papers.arxiv_2405_06200.ExtendedRestrictedIsometricEmbedding.mapIsometry`,
  `Papers.arxiv_2405_06200.hasExtendedRestrictedIsometricProperty_iff_of_isometry`,
  `Papers.arxiv_2405_06200.hasExtendedRestrictedIsometricProperty_rescale_iff`:
  geodesic normal-coordinate construction, global isometry invariance, and metric-scaling behavior.
- `Papers.arxiv_2405_06200.euclideanSpace_satisfies_extendedRIP`,
  `Papers.arxiv_2405_06200.not_exists_riemannianIsometry_euclideanSpace_dilatedSphere`,
  `Papers.arxiv_2405_06200.hyperbolicSpace_satisfies_extendedRIP`,
  `Papers.arxiv_2405_06200.not_exists_riemannianIsometry_hyperbolicSpace_dilatedSphere`,
  `Papers.arxiv_2405_06200.Theorem23Claim`, `Papers.arxiv_2405_06200.not_theorem2_3_claim`:
  flat Euclidean (`K = 0`) and hyperbolic upper half-space (`K = -1`) counterexamples refuting the
  spherical rigidity claim of Theorem 2.3 even for complete, connected, simply connected manifolds
  (see `Papers.arxiv_2405_06200.spaceForm_classification_of_simplyConnected` in
  `Papers.arxiv_2405_06200.RiemannianClassification` for the sharp repaired theorem).

## Source correspondence

- `main.tex` (`arXiv:2405.06200v1`, compiled body before
  `\end{document}`):
  - Fundamental Problem (`main.tex:647–654`): `HasRestrictedIsometricProjection`,
    `exists_restrictedIsometricProjection_witness`, `ExtendedRestrictedIsometricEmbedding`,
    `IsNormalDomain.toExtendedRestrictedIsometricEmbedding`.
  - Remark 2.1 (`main.tex:656–658`): `ExtendedRestrictedIsometricEmbedding.mapIsometry`,
    `hasExtendedRestrictedIsometricProperty_iff_of_isometry`,
    `hasExtendedRestrictedIsometricProperty_rescale_iff`.
  - Remark 2.2 (`main.tex:660–662`): `HasExtendedRestrictedIsometricProperty`.
  - Theorem 2.3 (`main.tex:664–710`): `Theorem23Claim`, `not_theorem2_3_claim`,
    `euclideanSpace_satisfies_extendedRIP`,
    `not_exists_riemannianIsometry_euclideanSpace_dilatedSphere`,
    `hyperbolicSpace_satisfies_extendedRIP`,
    `not_exists_riemannianIsometry_hyperbolicSpace_dilatedSphere`.

## Formalization Notes

Theorem 2.3 (`main.tex:664–710`) asserts that any `m`-dimensional Riemannian manifold admitting
extended restricted isometric embeddings for arbitrary finite datasets must be globally isometric
up to dilation to `SO(m + 1) / (SO(1) × SO(m))` (the round `m`-sphere). As proven in
`not_theorem2_3_claim` and `not_exists_riemannianIsometry_hyperbolicSpace_dilatedSphere`, both flat
Euclidean space `ℝ^m` (`K = 0`) and hyperbolic upper half-space `ℍ^m` (`K = -1`) admit extended
restricted isometric embeddings (with distortion constants `C = 1` and `C = 3`, respectively) yet
fail to be isometric to any positive dilation of `S^m`. See `README.md#formalization-notes` and
`Papers.arxiv_2405_06200.spaceForm_classification_of_simplyConnected` in
`Papers.arxiv_2405_06200.RiemannianClassification` for the sharp three-geometry classification.
-/

public section

open Bundle CovariantDerivative Function Manifold MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal EuclideanSpace InnerProductSpace Manifold
open scoped NNReal Real Topology

namespace Papers.arxiv_2405_06200

section Helpers

/-- Construct a linear isometry equivalence between finite-dimensional inner product spaces of equal
dimension via their standard orthonormal bases. -/
noncomputable def linearIsometryEquivOfFinrankEq
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hdim : Module.finrank ℝ V = Module.finrank ℝ W) : V ≃ₗᵢ[ℝ] W :=
  ((stdOrthonormalBasis ℝ V).reindex (finCongr hdim)).equiv (stdOrthonormalBasis ℝ W)
    (Equiv.refl _)

/-- The differential of `TauCeti.Manifold.riemannianExp I M P` at `0` equals
`(tangentSpaceCast I P (riemannianExp I M P 0)).toContinuousLinearMap`. -/
lemma mfderiv_riemannianExp_zero_eq_tangentSpaceCast
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (P : M) :
    mfderiv 𝓘(ℝ, TangentSpace I P) I (TauCeti.Manifold.riemannianExp I M P) 0 =
      (tangentSpaceCast I P (TauCeti.Manifold.riemannianExp I M P 0)).toContinuousLinearMap := by
  ext v
  have h1 := TauCeti.Manifold.mfderiv_riemannianExp_apply_zero (I := I) P v
  have h0 : TauCeti.Manifold.riemannianExp I M P 0 = P := TauCeti.Manifold.riemannianExp_zero P
  generalize TauCeti.Manifold.riemannianExp I M P 0 = y at h0 ⊢; subst h0; exact h1

/-- Chain-rule cancellation for `dΦ ∘ tangentSpaceCast ∘ d(dΦ_P⁻¹)_0` along a Riemannian
isometry `Φ : M ≃ᵢ N`. -/
lemma mfderiv_comp_tangentSpaceCast_comp_symm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    (Φ : TauCeti.RiemannianIsometry I J M N) (P : M) {y₀ : M} (hy₀ : y₀ = P) :
    (mfderiv I J Φ y₀).comp ((tangentSpaceCast I P y₀).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℝ, TangentSpace J (Φ P)) 𝓘(ℝ, TangentSpace I P)
        (Φ.mfderivToLinearIsometryEquiv P).symm 0)) =
      (tangentSpaceCast J (Φ P) (Φ y₀)).toContinuousLinearMap := by
  subst hy₀
  let e : TangentSpace J (Φ y₀) ≃L[ℝ] TangentSpace I y₀ :=
    (Φ.mfderivToLinearIsometryEquiv y₀).symm
  change (mfderiv I J Φ y₀).comp ((tangentSpaceCast I y₀ y₀).toContinuousLinearMap.comp
    (mfderiv 𝓘(ℝ, TangentSpace J (Φ y₀)) 𝓘(ℝ, TangentSpace I y₀) e 0)) =
    (tangentSpaceCast J (Φ y₀) (Φ y₀)).toContinuousLinearMap
  rw [ContinuousLinearEquiv.mfderiv_eq e]; ext (v : TangentSpace J (Φ y₀))
  change (mfderiv I J Φ y₀) ((Φ.mfderivToLinearIsometryEquiv y₀).symm v) = v
  rw [← Φ.mfderivToLinearIsometryEquiv_apply y₀,
    (Φ.mfderivToLinearIsometryEquiv y₀).apply_symm_apply]

end Helpers

/-! ### 1. Generalized Restricted Isometric Projections (`Fundamental Problem`, `Rem 2.1–2.2`) -/

section RestrictedIsometricProjection

/-- A continuous linear map `proj : ℝ^N →L[ℝ] H` onto an `m`-dimensional subspace `H ≤ ℝ^N`
satisfies the restricted isometry property with distortion `δ ∈ (0, 1)` on `pts`. -/
def HasRestrictedIsometricProjection {n N : ℕ} (m : ℕ)
    (pts : Fin n → EuclideanSpace ℝ (Fin N)) (H : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (proj : EuclideanSpace ℝ (Fin N) →L[ℝ] H) (δ : ℝ) : Prop :=
  Module.finrank ℝ H = m ∧ 0 < δ ∧ δ < 1 ∧ ∀ i j : Fin n,
    (1 - δ) * dist (pts i) (pts j) ≤ dist (proj (pts i)) (proj (pts j)) ∧
    dist (proj (pts i)) (proj (pts j)) ≤ (1 + δ) * dist (pts i) (pts j)

/-- Definitional equation for `HasRestrictedIsometricProjection`. -/
theorem hasRestrictedIsometricProjection_def {n N : ℕ} (m : ℕ)
    (pts : Fin n → EuclideanSpace ℝ (Fin N)) (H : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (proj : EuclideanSpace ℝ (Fin N) →L[ℝ] H) (δ : ℝ) :
    HasRestrictedIsometricProjection m pts H proj δ =
      (Module.finrank ℝ H = m ∧ 0 < δ ∧ δ < 1 ∧ ∀ i j : Fin n,
        (1 - δ) * dist (pts i) (pts j) ≤ dist (proj (pts i)) (proj (pts j)) ∧
        dist (proj (pts i)) (proj (pts j)) ≤ (1 + δ) * dist (pts i) (pts j)) := by rfl

/-- Characterization of `HasRestrictedIsometricProjection`. -/
@[simp, grind =]
theorem hasRestrictedIsometricProjection_iff {n N : ℕ} (m : ℕ)
    (pts : Fin n → EuclideanSpace ℝ (Fin N)) (H : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (proj : EuclideanSpace ℝ (Fin N) →L[ℝ] H) (δ : ℝ) :
    HasRestrictedIsometricProjection m pts H proj δ ↔
      Module.finrank ℝ H = m ∧ 0 < δ ∧ δ < 1 ∧ ∀ i j : Fin n,
        (1 - δ) * dist (pts i) (pts j) ≤ dist (proj (pts i)) (proj (pts j)) ∧
        dist (proj (pts i)) (proj (pts j)) ≤ (1 + δ) * dist (pts i) (pts j) := Iff.rfl

/-- Positive scalar dilation of a dataset preserves `HasRestrictedIsometricProjection`. -/
theorem HasRestrictedIsometricProjection.smul {n N m : ℕ}
    {pts : Fin n → EuclideanSpace ℝ (Fin N)} {H : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    {proj : EuclideanSpace ℝ (Fin N) →L[ℝ] H} {δ : ℝ}
    (h : HasRestrictedIsometricProjection m pts H proj δ) {a : ℝ} (ha : 0 < a) :
    HasRestrictedIsometricProjection m (fun i ↦ a • pts i) H proj δ := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun i j ↦ ?_⟩
  rw [dist_smul₀, map_smul, map_smul, dist_smul₀, Real.norm_of_nonneg ha.le]
  constructor <;> nlinarith [(h.2.2.2 i j).1, (h.2.2.2 i j).2]

/-- An **extended restricted isometric embedding** of `pts` (with projection `proj`) into `(M, g)`
with distortion multiplier `C ≥ 0` consists of `P : M`, a linear isometry `ι : H ≃ₗᵢ[ℝ] T_P M`,
an open neighborhood `U` of `0`, and an inverse chart `φ_P : T_P M → M` with `φ_P 0 = P`,
`d(φ_P)_0 = id`, and `C * δ` pairwise distance distortion. -/
structure ExtendedRestrictedIsometricEmbedding
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_model : Type*} [TopologicalSpace H_model] (I : ModelWithCorners ℝ E H_model)
    (M : Type*) [MetricSpace M] [ChartedSpace H_model M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {n N : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin N))
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (proj : EuclideanSpace ℝ (Fin N) →L[ℝ] H) (C δ : ℝ) where
  /-- Basepoint in the target Riemannian manifold. -/
  P : M
  /-- Linear isometry identifying the subspace `H` with `T_P M`. -/
  ι : H ≃ₗᵢ[ℝ] TangentSpace I P
  /-- Open neighborhood of the origin in `T_P M` on which the inverse chart is defined. -/
  U : Set (TangentSpace I P)
  isOpen_U : IsOpen U
  zero_mem_U : (0 : TangentSpace I P) ∈ U
  proj_mem_U : ∀ i : Fin n, ι (proj (pts i)) ∈ U
  /-- Local inverse chart mapping `T_P M` to `M`. -/
  φP : TangentSpace I P → M
  isLocalDiffeomorphOn : IsLocalDiffeomorphOn 𝓘(ℝ, TangentSpace I P) I ∞ φP U
  injOn : Set.InjOn φP U
  map_zero : φP 0 = P
  mfderiv_zero : mfderiv 𝓘(ℝ, TangentSpace I P) I φP 0 =
    (tangentSpaceCast I P (φP 0)).toContinuousLinearMap
  /-- Nonnegativity of the distortion multiplier `C`. -/
  C_nonneg : 0 ≤ C
  dist_bounds : ∀ i j : Fin n,
    (1 - C * δ) * dist (pts i) (pts j) ≤
      dist (φP (ι (proj (pts i)))) (φP (ι (proj (pts j)))) ∧
    dist (φP (ι (proj (pts i)))) (φP (ι (proj (pts j)))) ≤
      (1 + C * δ) * dist (pts i) (pts j)

/-- A dataset `pts` with projection `proj` and distortion `δ` has the **extended restricted
isometric property** into `(M, g)` with multiplier `C` if it admits an
`ExtendedRestrictedIsometricEmbedding` with distortion `C * δ`. -/
def HasExtendedRestrictedIsometricProperty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_model : Type*} [TopologicalSpace H_model] (I : ModelWithCorners ℝ E H_model)
    (M : Type*) [MetricSpace M] [ChartedSpace H_model M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {n N : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin N))
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (proj : EuclideanSpace ℝ (Fin N) →L[ℝ] H) (C δ : ℝ) : Prop :=
  Nonempty (ExtendedRestrictedIsometricEmbedding I M pts H proj C δ)

/-- Definitional equation for `HasExtendedRestrictedIsometricProperty`. -/
theorem hasExtendedRestrictedIsometricProperty_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_model : Type*} [TopologicalSpace H_model] (I : ModelWithCorners ℝ E H_model)
    (M : Type*) [MetricSpace M] [ChartedSpace H_model M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {n N : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin N))
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (proj : EuclideanSpace ℝ (Fin N) →L[ℝ] H) (C δ : ℝ) :
    HasExtendedRestrictedIsometricProperty I M pts H proj C δ =
      Nonempty (ExtendedRestrictedIsometricEmbedding I M pts H proj C δ) := by rfl

/-- Characterization of `HasExtendedRestrictedIsometricProperty`. -/
@[simp, grind =]
theorem hasExtendedRestrictedIsometricProperty_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_model : Type*} [TopologicalSpace H_model] (I : ModelWithCorners ℝ E H_model)
    (M : Type*) [MetricSpace M] [ChartedSpace H_model M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {n N : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin N))
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (proj : EuclideanSpace ℝ (Fin N) →L[ℝ] H) (C δ : ℝ) :
    HasExtendedRestrictedIsometricProperty I M pts H proj C δ ↔
      Nonempty (ExtendedRestrictedIsometricEmbedding I M pts H proj C δ) := Iff.rfl

/-- Construct an `ExtendedRestrictedIsometricEmbedding` from a normal domain `U` at `P` whose
exponential map `riemannianExp I M P` satisfies the `C * δ` pairwise distance bounds. -/
noncomputable def IsNormalDomain.toExtendedRestrictedIsometricEmbedding
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_model : Type*} [TopologicalSpace H_model] {I : ModelWithCorners ℝ E H_model}
    [I.Boundaryless] {M : Type*} [MetricSpace M] [ChartedSpace H_model M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n N : ℕ} {pts : Fin n → EuclideanSpace ℝ (Fin N)}
    {H : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    {proj : EuclideanSpace ℝ (Fin N) →L[ℝ] H} {δ : ℝ}
    {P : M} {U : Set (TangentSpace I P)} (hU : TauCeti.Manifold.IsNormalDomain I M P U)
    (ι : H ≃ₗᵢ[ℝ] TangentSpace I P) (hproj : ∀ i : Fin n, ι (proj (pts i)) ∈ U)
    (C : ℝ) (hC : 0 ≤ C) (hdist : ∀ i j : Fin n,
      (1 - C * δ) * dist (pts i) (pts j) ≤
        dist (TauCeti.Manifold.riemannianExp I M P (ι (proj (pts i))))
          (TauCeti.Manifold.riemannianExp I M P (ι (proj (pts j)))) ∧
      dist (TauCeti.Manifold.riemannianExp I M P (ι (proj (pts i))))
        (TauCeti.Manifold.riemannianExp I M P (ι (proj (pts j)))) ≤
        (1 + C * δ) * dist (pts i) (pts j)) :
    ExtendedRestrictedIsometricEmbedding I M pts H proj C δ where
  P := P; ι := ι; U := U; isOpen_U := hU.isOpen; zero_mem_U := hU.zero_mem
  proj_mem_U := hproj; φP := TauCeti.Manifold.riemannianExp I M P
  isLocalDiffeomorphOn := hU.isLocalDiffeomorphOn; injOn := hU.injOn
  map_zero := TauCeti.Manifold.riemannianExp_zero P
  mfderiv_zero := mfderiv_riemannianExp_zero_eq_tangentSpaceCast P
  C_nonneg := hC; dist_bounds := hdist

/-- Transport an `ExtendedRestrictedIsometricEmbedding` along a global `RiemannianIsometry`. -/
noncomputable def ExtendedRestrictedIsometricEmbedding.mapIsometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_model : Type*} [TopologicalSpace H_model] {I : ModelWithCorners ℝ E H_model}
    {M : Type*} [MetricSpace M] [ChartedSpace H_model M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H_model' : Type*} [TopologicalSpace H_model'] {J : ModelWithCorners ℝ E' H_model'}
    {M' : Type*} [MetricSpace M'] [ChartedSpace H_model' M'] [IsManifold J ∞ M']
    [RiemannianBundle (fun y : M' ↦ TangentSpace J y)] [IsRiemannianManifold J M']
    {n N : ℕ} {pts : Fin n → EuclideanSpace ℝ (Fin N)}
    {H : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    {proj : EuclideanSpace ℝ (Fin N) →L[ℝ] H} {C δ : ℝ}
    (emb : ExtendedRestrictedIsometricEmbedding I M pts H proj C δ)
    (Φ : TauCeti.RiemannianIsometry I J M M') :
    ExtendedRestrictedIsometricEmbedding J M' pts H proj C δ := by
  let dΦ := Φ.mfderivToLinearIsometryEquiv emb.P
  let U' : Set (TangentSpace J (Φ emb.P)) := dΦ '' emb.U
  have hmaps : MapsTo dΦ.symm U' emb.U := by
    rintro _ ⟨v, hv, rfl⟩; simpa only [dΦ, LinearIsometryEquiv.symm_apply_apply] using hv
  refine
    { P := Φ emb.P, ι := emb.ι.trans dΦ, U := U'
      isOpen_U := dΦ.toHomeomorph.isOpenMap emb.U emb.isOpen_U
      zero_mem_U := ⟨0, emb.zero_mem_U, _root_.map_zero dΦ⟩
      proj_mem_U := fun i ↦ ⟨emb.ι (proj (pts i)), emb.proj_mem_U i, rfl⟩
      φP := Φ ∘ emb.φP ∘ dΦ.symm, isLocalDiffeomorphOn := ?_
      injOn := (Φ.injective.injOn (s := Set.univ)).comp
        (emb.injOn.comp dΦ.symm.injective.injOn hmaps) (mapsTo_univ _ _)
      map_zero := by simp [_root_.map_zero dΦ.symm, emb.map_zero]
      mfderiv_zero := ?_, C_nonneg := emb.C_nonneg, dist_bounds := fun i j ↦ ?_ }
  · have h1 :=
      dΦ.symm.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph.isLocalDiffeomorphOn U'
    have h3 := Φ.toDiffeomorph.isLocalDiffeomorph.isLocalDiffeomorphOn (emb.φP '' emb.U)
    rintro ⟨x, hx⟩
    exact IsLocalDiffeomorphAt.comp
      (hf := IsLocalDiffeomorphAt.comp
        (hf := h1 ⟨x, hx⟩) (hg := emb.isLocalDiffeomorphOn ⟨_, hmaps hx⟩))
      (hg := h3 ⟨_, ⟨_, hmaps hx, rfl⟩⟩)
  · have hd_symm := ContinuousLinearEquiv.mdifferentiableAt (x := 0)
      (dΦ.symm : TangentSpace J (Φ emb.P) ≃L[ℝ] TangentSpace I emb.P)
    have hd_phi : MDifferentiableAt 𝓘(ℝ, TangentSpace I emb.P) I emb.φP (dΦ.symm 0) := by
      rw [_root_.map_zero dΦ.symm]
      exact (emb.isLocalDiffeomorphOn ⟨0, emb.zero_mem_U⟩).mdifferentiableAt (by simp)
    have hd_Phi := Φ.mdifferentiableAt (emb.φP (dΦ.symm 0))
    change mfderiv 𝓘(ℝ, TangentSpace J (Φ emb.P)) J (Φ ∘ (emb.φP ∘ dΦ.symm)) 0 =
      (tangentSpaceCast J (Φ emb.P) (Φ (emb.φP (dΦ.symm 0)))).toContinuousLinearMap
    rw [mfderiv_comp 0 hd_Phi (hd_phi.comp 0 hd_symm), mfderiv_comp 0 hd_phi hd_symm]
    have hmap0 : (emb.φP ∘ dΦ.symm) 0 = emb.P := by simp [_root_.map_zero dΦ.symm, emb.map_zero]
    generalize hv₀ : dΦ.symm 0 = v₀
    have hv₀' : v₀ = 0 := _root_.map_zero dΦ.symm ▸ hv₀.symm
    subst hv₀'; rw [emb.mfderiv_zero]; exact mfderiv_comp_tangentSpaceCast_comp_symm Φ emb.P hmap0
  · have himg (k : Fin n) :
        (Φ ∘ emb.φP ∘ dΦ.symm) ((emb.ι.trans dΦ) (proj (pts k))) =
          Φ (emb.φP (emb.ι (proj (pts k)))) := by
      simp only [Function.comp_apply, LinearIsometryEquiv.trans_apply, dΦ.symm_apply_apply]
    rw [himg i, himg j, IsometryClass.dist_eq Φ]; exact emb.dist_bounds i j

/-- Invariance of `HasExtendedRestrictedIsometricProperty` under global `RiemannianIsometry`. -/
theorem hasExtendedRestrictedIsometricProperty_iff_of_isometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_model : Type*} [TopologicalSpace H_model] {I : ModelWithCorners ℝ E H_model}
    {M : Type*} [MetricSpace M] [ChartedSpace H_model M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H_model' : Type*} [TopologicalSpace H_model'] {J : ModelWithCorners ℝ E' H_model'}
    {M' : Type*} [MetricSpace M'] [ChartedSpace H_model' M'] [IsManifold J ∞ M']
    [RiemannianBundle (fun y : M' ↦ TangentSpace J y)] [IsRiemannianManifold J M']
    {n N : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin N))
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (proj : EuclideanSpace ℝ (Fin N) →L[ℝ] H) (C δ : ℝ)
    (Φ : TauCeti.RiemannianIsometry I J M M') :
    HasExtendedRestrictedIsometricProperty I M pts H proj C δ ↔
      HasExtendedRestrictedIsometricProperty J M' pts H proj C δ :=
  ⟨fun ⟨emb⟩ ↦ ⟨emb.mapIsometry Φ⟩, fun ⟨emb'⟩ ↦ ⟨emb'.mapIsometry Φ.symm⟩⟩

/-- Rescale the ambient Riemannian metric on `M` by a constant factor `c > 0`. -/
noncomputable abbrev rescaleMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_model : Type*} [TopologicalSpace H_model] (I : ModelWithCorners ℝ E H_model)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H_model M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {c : ℝ} (hc : 0 < c) :
    ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)).rescale
    (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)

/-- Induced Riemannian `MetricSpace` structure on `TauCeti.WithMetric (rescaleMetric I M hc)`. -/
noncomputable abbrev rescaledMetricSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_model : Type*} [TopologicalSpace H_model] (I : ModelWithCorners ℝ E H_model)
    (M : Type*) [MetricSpace M] [ChartedSpace H_model M] [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {c : ℝ} (hc : 0 < c) :
    MetricSpace (TauCeti.WithMetric (rescaleMetric I M hc)) :=
  let g_c := rescaleMetric I M hc
  let _ : T3Space (TauCeti.WithMetric g_c) :=
    (TauCeti.WithMetric.homeomorph g_c).isEmbedding.t3Space
  let _ : PreconnectedSpace (TauCeti.WithMetric g_c) := DenseRange.preconnectedSpace
    (TauCeti.WithMetric.homeomorph g_c).symm.surjective.denseRange
    (TauCeti.WithMetric.homeomorph g_c).symm.continuous
  TauCeti.MetricSpace.ofRiemannianMetric I (TauCeti.WithMetric g_c)

private lemma pathELength_toWithMetric_rescale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_model : Type*} [TopologicalSpace H_model] {I : ModelWithCorners ℝ E H_model}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_model M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {c : ℝ} (hc : 0 < c) (γ : ℝ → M) (a b : ℝ) :
    let g_c := rescaleMetric I M hc
    Manifold.pathELength I (TauCeti.WithMetric.toWithMetric g_c ∘ γ) a b =
      ENNReal.ofReal (Real.sqrt c) * Manifold.pathELength I γ a b := by
  intro g_c
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo, Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  conv_rhs => rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  change ‖mfderiv 𝓘(ℝ, ℝ) I (TauCeti.WithMetric.toWithMetric g_c ∘ γ) t (1 : ℝ)‖ₑ =
    ENNReal.ofReal (Real.sqrt c) * ‖mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)‖ₑ
  by_cases hγ : MDiffAt γ t
  · have hder := mfderiv_comp_apply t
      ((TauCeti.WithMetric.contMDiff_toWithMetric (g := g_c) (k := 1)).mdifferentiableAt
        (x := γ t) one_ne_zero) hγ (1 : ℝ)
    set v := mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)
    set w := mfderiv I I (TauCeti.WithMetric.toWithMetric g_c) (γ t) v
    have hnorm : ‖w‖ = Real.sqrt c * ‖v‖ := by
      have hinner : inner ℝ w w = c * inner ℝ v v := by
        rw [TauCeti.WithMetric.inner_def,
          TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (γ t) v,
          ContMDiffRiemannianMetric.rescale_inner,
          Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]; rfl
      rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hinner, Real.sqrt_mul hc.le]
    rw [hder]; change ‖w‖ₑ = ENNReal.ofReal (Real.sqrt c) * ‖v‖ₑ
    rw [← ofReal_norm, ← ofReal_norm, hnorm, ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
  · have hcomp : ¬MDifferentiableAt 𝓘(ℝ, ℝ) I (TauCeti.WithMetric.toWithMetric g_c ∘ γ) t := by
      intro hmd
      have hof := (TauCeti.WithMetric.diffeomorph g_c ∞).contMDiff.mdifferentiableAt
        (x := TauCeti.WithMetric.toWithMetric g_c (γ t)) (by norm_num)
      have hsub : ⇑(TauCeti.WithMetric.diffeomorph g_c ∞) ∘
          (TauCeti.WithMetric.toWithMetric g_c ∘ γ) = γ := by
        ext s
        simp only [Function.comp_apply, TauCeti.WithMetric.coe_diffeomorph]
      exact hγ (hsub ▸ hof.comp t hmd)
    rw [mfderiv_zero_of_not_mdifferentiableAt hγ, mfderiv_zero_of_not_mdifferentiableAt hcomp]
    change ‖(0 : ℝ →L[ℝ] TangentSpace I (TauCeti.WithMetric.toWithMetric g_c (γ t))) 1‖ₑ =
      ENNReal.ofReal (Real.sqrt c) * ‖(0 : ℝ →L[ℝ] TangentSpace I (γ t)) 1‖ₑ
    rw [zero_apply, zero_apply, eNorm_zero, eNorm_zero, mul_zero]

private lemma dist_toWithMetric_rescale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_model : Type*} [TopologicalSpace H_model] {I : ModelWithCorners ℝ E H_model}
    {M : Type*} [MetricSpace M] [ChartedSpace H_model M] [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] {c : ℝ} (hc : 0 < c) (x y : M) :
    let g_c := rescaleMetric I M hc
    let _ : MetricSpace (TauCeti.WithMetric g_c) := rescaledMetricSpace I M hc
    dist (TauCeti.WithMetric.toWithMetric g_c x) (TauCeti.WithMetric.toWithMetric g_c y) =
      Real.sqrt c * dist x y := by
  intro g_c _
  have _ : T3Space (TauCeti.WithMetric g_c) :=
    (TauCeti.WithMetric.homeomorph g_c).isEmbedding.t3Space
  have _ : PreconnectedSpace (TauCeti.WithMetric g_c) := DenseRange.preconnectedSpace
    (TauCeti.WithMetric.homeomorph g_c).symm.surjective.denseRange
    (TauCeti.WithMetric.homeomorph g_c).symm.continuous
  have _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun z : M ↦ TangentSpace I z)
  have hsc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.sqrt c) :=
    ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc)
  have hed : Manifold.riemannianEDist I
        (TauCeti.WithMetric.toWithMetric g_c x) (TauCeti.WithMetric.toWithMetric g_c y) =
      ENNReal.ofReal (Real.sqrt c) * Manifold.riemannianEDist I x y := by
    apply le_antisymm
    · rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hsc_pos.ne') (Or.inl ENNReal.ofReal_ne_top)]
      refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength (I := I) (M := M) ?_
      rintro γ rfl rfl hγ
      rw [ENNReal.div_le_iff_le_mul (Or.inl hsc_pos.ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact (Manifold.riemannianEDist_le_pathELength
        ((TauCeti.WithMetric.contMDiff_toWithMetric (k := 1)).comp_contMDiffOn hγ)
        rfl rfl zero_le_one).trans_eq (pathELength_toWithMetric_rescale hc γ 0 1)
    · refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength
        (I := I) (M := TauCeti.WithMetric g_c) ?_
      rintro γ h0 h1 hγ
      have hp := pathELength_toWithMetric_rescale (I := I) (M := M) hc
        ((TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g_c → M) ∘ γ) 0 1
      change Manifold.pathELength I γ 0 1 = ENNReal.ofReal (Real.sqrt c) *
        Manifold.pathELength I
          ((TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g_c → M) ∘ γ) 0 1 at hp
      rw [hp]
      have hle : Manifold.riemannianEDist I x y ≤
          Manifold.pathELength I
            ((TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g_c → M) ∘ γ) 0 1 :=
        Manifold.riemannianEDist_le_pathELength (I := I) (M := M)
          ((TauCeti.WithMetric.contMDiff_ofWithMetric (k := 1)).comp_contMDiffOn hγ)
          (by rw [Function.comp_apply, h0]) (by rw [Function.comp_apply, h1]) zero_le_one
      exact mul_le_mul' le_rfl hle
  rw [TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I,
    TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I,
    hed, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg c)]

private lemma hasExtendedRestrictedIsometricProperty_rescale_forward
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_model : Type*} [TopologicalSpace H_model] {I : ModelWithCorners ℝ E H_model}
    {M : Type*} [MetricSpace M] [ChartedSpace H_model M] [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {n N : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin N))
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (proj : EuclideanSpace ℝ (Fin N) →L[ℝ] H) (C δ : ℝ) {c : ℝ} (hc : 0 < c) :
    let g_c := rescaleMetric I M hc
    let _ : MetricSpace (TauCeti.WithMetric g_c) := rescaledMetricSpace I M hc
    HasExtendedRestrictedIsometricProperty I M pts H proj C δ →
      HasExtendedRestrictedIsometricProperty I (TauCeti.WithMetric g_c)
        (fun i ↦ Real.sqrt c • pts i) H proj C δ := by
  intro g_c _ ⟨emb⟩
  have _ : T3Space (TauCeti.WithMetric g_c) :=
    (TauCeti.WithMetric.homeomorph g_c).isEmbedding.t3Space
  have _ : PreconnectedSpace (TauCeti.WithMetric g_c) := DenseRange.preconnectedSpace
    (TauCeti.WithMetric.homeomorph g_c).symm.surjective.denseRange
    (TauCeti.WithMetric.homeomorph g_c).symm.continuous
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  let P_c : TauCeti.WithMetric g_c := TauCeti.WithMetric.toWithMetric g_c emb.P
  let dTo_cle : TangentSpace I emb.P ≃L[ℝ] TangentSpace I P_c :=
    (TauCeti.WithMetric.diffeomorph g_c ∞).symm.mfderivToContinuousLinearEquiv (by simp) emb.P
  have hdTo_apply (u : TangentSpace I emb.P) :
      dTo_cle u = mfderiv I I (TauCeti.WithMetric.toWithMetric g_c) emb.P u := by
    have h1 := DFunLike.congr_fun
      ((TauCeti.WithMetric.diffeomorph g_c ∞).symm.mfderivToContinuousLinearEquiv_coe (by simp)) u
    rwa [TauCeti.WithMetric.coe_diffeomorph_symm] at h1
  let e_lin : TangentSpace I emb.P ≃ₗ[ℝ] TangentSpace I P_c :=
    { toFun := fun v ↦ dTo_cle ((Real.sqrt c)⁻¹ • v)
      invFun := fun w ↦ Real.sqrt c • dTo_cle.symm w
      left_inv := fun v ↦ by simp [hsc.ne']
      right_inv := fun w ↦ by simp [hsc.ne']
      map_add' := fun v₁ v₂ ↦ by simp [smul_add]
      map_smul' := fun r v ↦ by simp [smul_comm r] }
  let S_c : TangentSpace I emb.P ≃ₗᵢ[ℝ] TangentSpace I P_c := by
    refine LinearEquiv.isometryOfInner e_lin fun v w ↦ ?_
    change inner ℝ (dTo_cle ((Real.sqrt c)⁻¹ • v)) (dTo_cle ((Real.sqrt c)⁻¹ • w)) = inner ℝ v w
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    have hg_in (x : M) (u₁ u₂ : TangentSpace I x) :
        (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞)
          (F := E) (V := fun z : M ↦ TangentSpace I z)).inner x u₁ u₂ = inner ℝ u₁ u₂ :=
      Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner x u₁ u₂
    rw [hdTo_apply, hdTo_apply, TauCeti.WithMetric.inner_def,
      TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric emb.P _,
      TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric emb.P _,
      ContMDiffRiemannianMetric.rescale_inner, hg_in,
      real_inner_smul_left, real_inner_smul_right]
    have hinv : c * ((Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹) = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hc.le, mul_inv_cancel₀ hc.ne']
    calc c * ((Real.sqrt c)⁻¹ * ((Real.sqrt c)⁻¹ * inner ℝ v w))
        = (c * ((Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹)) * inner ℝ v w := by ring
      _ = inner ℝ v w := by rw [hinv, one_mul]
  let dOf : TangentSpace I P_c →L[ℝ] TangentSpace I emb.P :=
    mfderiv I I TauCeti.WithMetric.ofWithMetric P_c
  let U_c : Set (TangentSpace I P_c) := dOf ⁻¹' emb.U
  have hmaps : MapsTo dOf U_c emb.U := fun _ hx ↦ hx
  have hpull (u : TangentSpace I emb.P) : Real.sqrt c • dOf (S_c u) = u := by
    rw [← dOf.map_smul, ← S_c.map_smul]
    change dOf (dTo_cle ((Real.sqrt c)⁻¹ • (Real.sqrt c • u))) = u
    rw [hdTo_apply, show dOf (mfderiv I I (TauCeti.WithMetric.toWithMetric g_c) emb.P _) =
      (Real.sqrt c)⁻¹ • (Real.sqrt c • u) from
      TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric emb.P _,
      smul_smul, inv_mul_cancel₀ hsc.ne', one_smul]
  let id_cle : TangentSpace I P_c ≃L[ℝ] TangentSpace I emb.P :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      continuous_toFun := continuous_id, continuous_invFun := continuous_id }
  have hld_of : IsLocalDiffeomorphOn 𝓘(ℝ, TangentSpace I P_c)
      𝓘(ℝ, TangentSpace I emb.P) ∞ dOf U_c := by
    rw [show dOf = (id_cle : TangentSpace I P_c →L[ℝ] TangentSpace I emb.P) from
      TauCeti.WithMetric.mfderiv_ofWithMetric P_c]
    exact id_cle.toDiffeomorph.isLocalDiffeomorph.isLocalDiffeomorphOn U_c
  have hld_to : IsLocalDiffeomorphOn I I ∞ (TauCeti.WithMetric.toWithMetric g_c)
      (emb.φP '' emb.U) := by
    rw [← TauCeti.WithMetric.coe_diffeomorph_symm (g := g_c) ∞]
    exact (TauCeti.WithMetric.diffeomorph g_c ∞).symm.isLocalDiffeomorph.isLocalDiffeomorphOn
      (emb.φP '' emb.U)
  refine ⟨⟨P_c, emb.ι.trans S_c, U_c, emb.isOpen_U.preimage dOf.continuous,
    by simp [U_c, emb.zero_mem_U], fun i ↦ ?_,
    TauCeti.WithMetric.toWithMetric g_c ∘ emb.φP ∘ dOf, ?_, ?_,
    by simp [dOf, emb.map_zero]; rfl, ?_, emb.C_nonneg, fun i j ↦ ?_⟩⟩
  · simpa only [U_c, mem_preimage, LinearIsometryEquiv.trans_apply, map_smul, hpull] using
      emb.proj_mem_U i
  · rintro ⟨x, hx⟩
    exact IsLocalDiffeomorphAt.comp
      (hf := IsLocalDiffeomorphAt.comp
        (hf := hld_of ⟨x, hx⟩) (hg := emb.isLocalDiffeomorphOn ⟨_, hmaps hx⟩))
      (hg := hld_to ⟨_, ⟨_, hmaps hx, rfl⟩⟩)
  · exact (TauCeti.WithMetric.toWithMetric_injective g_c).injOn.comp
      (emb.injOn.comp (fun x _ y _ hxy ↦ by
        change dOf x = dOf y at hxy
        rwa [TauCeti.WithMetric.mfderiv_ofWithMetric_apply P_c x,
          TauCeti.WithMetric.mfderiv_ofWithMetric_apply P_c y] at hxy) hmaps) (mapsTo_univ _ _)
  · have hd1 := (dOf.contMDiff (n := 1)).mdifferentiableAt (x := 0) one_ne_zero
    have hd2 : MDifferentiableAt 𝓘(ℝ, TangentSpace I emb.P) I emb.φP (dOf 0) := by
      rw [_root_.map_zero dOf]
      exact (emb.isLocalDiffeomorphOn ⟨0, emb.zero_mem_U⟩).mdifferentiableAt (by norm_num)
    have hd3 := (TauCeti.WithMetric.contMDiff_toWithMetric (g := g_c) (k := 1)).mdifferentiableAt
      (x := emb.φP (dOf 0)) one_ne_zero
    change mfderiv 𝓘(ℝ, TangentSpace I P_c) I
        (TauCeti.WithMetric.toWithMetric g_c ∘ (emb.φP ∘ dOf)) 0 =
      (tangentSpaceCast I P_c
        (TauCeti.WithMetric.toWithMetric g_c (emb.φP (dOf 0)))).toContinuousLinearMap
    rw [mfderiv_comp 0 hd3 (hd2.comp 0 hd1), mfderiv_comp 0 hd2 hd1]
    ext v
    have h0 : dOf 0 = 0 := map_zero dOf
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
      h0, emb.mfderiv_zero, emb.map_zero, ContinuousLinearMap.mfderiv_eq]
    let v' : TangentSpace I P_c := v
    have hcast : (tangentSpaceCast I emb.P emb.P) (dOf v') = dOf v' := rfl
    change (mfderiv I I (TauCeti.WithMetric.toWithMetric g_c) emb.P)
        ((tangentSpaceCast I emb.P emb.P) (dOf v')) =
      (tangentSpaceCast I P_c (TauCeti.WithMetric.toWithMetric g_c emb.P)) v'
    rw [hcast, show dOf v' = v' from TauCeti.WithMetric.mfderiv_ofWithMetric_apply P_c v',
      TauCeti.WithMetric.mfderiv_toWithMetric_apply emb.P v']; rfl
  · have himg (k : Fin n) :
        (TauCeti.WithMetric.toWithMetric g_c ∘ emb.φP ∘ dOf)
          ((emb.ι.trans S_c) (proj (Real.sqrt c • pts k))) =
          TauCeti.WithMetric.toWithMetric g_c (emb.φP (emb.ι (proj (pts k)))) := by
      simp only [Function.comp_apply, LinearIsometryEquiv.trans_apply, map_smul, hpull]
    rw [himg i, himg j, dist_toWithMetric_rescale hc, dist_smul₀, Real.norm_of_nonneg hsc.le]
    constructor <;> nlinarith [(emb.dist_bounds i j).1, (emb.dist_bounds i j).2]

/-- Rescaling the Riemannian metric by `c > 0` preserves `HasExtendedRestrictedIsometricProperty`
up to rescaling the dataset `pts` by `√c`. -/
theorem hasExtendedRestrictedIsometricProperty_rescale_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_model : Type*} [TopologicalSpace H_model] {I : ModelWithCorners ℝ E H_model}
    {M : Type*} [MetricSpace M] [ChartedSpace H_model M] [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {n N : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin N))
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (proj : EuclideanSpace ℝ (Fin N) →L[ℝ] H) (C δ : ℝ) {c : ℝ} (hc : 0 < c) :
    let g_c := rescaleMetric I M hc
    let _ : MetricSpace (TauCeti.WithMetric g_c) := rescaledMetricSpace I M hc
    HasExtendedRestrictedIsometricProperty I M pts H proj C δ ↔
      HasExtendedRestrictedIsometricProperty I (TauCeti.WithMetric g_c)
        (fun i ↦ Real.sqrt c • pts i) H proj C δ := by
  intro g_c _
  have _ : T3Space (TauCeti.WithMetric g_c) :=
    (TauCeti.WithMetric.homeomorph g_c).isEmbedding.t3Space
  have hPre_c : PreconnectedSpace (TauCeti.WithMetric g_c) := DenseRange.preconnectedSpace
    (TauCeti.WithMetric.homeomorph g_c).symm.surjective.denseRange
    (TauCeti.WithMetric.homeomorph g_c).symm.continuous
  refine ⟨hasExtendedRestrictedIsometricProperty_rescale_forward pts H proj C δ hc, fun h_c ↦ ?_⟩
  obtain ⟨pM⟩ := (inferInstance : ConnectedSpace M).toNonempty
  have _ : ConnectedSpace (TauCeti.WithMetric g_c) :=
    { toPreconnectedSpace := hPre_c, toNonempty := ⟨TauCeti.WithMetric.toWithMetric g_c pM⟩ }
  let _ : IsManifold I 1 (TauCeti.WithMetric g_c) := IsManifold.of_le (n := ∞) (by simp)
  have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
  let g_back := rescaleMetric I (TauCeti.WithMetric g_c) hcinv
  let _ : MetricSpace (TauCeti.WithMetric g_back) :=
    rescaledMetricSpace I (TauCeti.WithMetric g_c) hcinv
  have h_back := hasExtendedRestrictedIsometricProperty_rescale_forward
    (M := TauCeti.WithMetric g_c) (fun i ↦ Real.sqrt c • pts i) H proj C δ hcinv h_c
  rw [show (fun i ↦ Real.sqrt c⁻¹ • (Real.sqrt c • pts i)) = pts from by
    ext i j; rw [smul_smul, ← Real.sqrt_mul hcinv.le, inv_mul_cancel₀ hc.ne', Real.sqrt_one,
      one_smul]] at h_back
  let Φ : TauCeti.RiemannianIsometry I I (TauCeti.WithMetric g_back) M :=
    { toDiffeomorph := (TauCeti.WithMetric.diffeomorph g_back ∞).trans
        (TauCeti.WithMetric.diffeomorph g_c ∞)
      inner_mfderiv' := fun x v w ↦ ?_ }
  · exact (hasExtendedRestrictedIsometricProperty_iff_of_isometry pts H proj C δ Φ).1 h_back
  · rw [show ⇑((TauCeti.WithMetric.diffeomorph g_back ∞).trans
        (TauCeti.WithMetric.diffeomorph g_c ∞)) =
        TauCeti.WithMetric.ofWithMetric ∘ TauCeti.WithMetric.ofWithMetric from by ext y; simp]
    set x₁ := x.ofWithMetric
    have hd1 := (TauCeti.WithMetric.contMDiff_ofWithMetric (g := g_back) (k := 1)).mdifferentiableAt
      (x := x) one_ne_zero
    have hd2 := (TauCeti.WithMetric.contMDiff_ofWithMetric (g := g_c) (k := 1)).mdifferentiableAt
      (x := x₁) one_ne_zero
    rw [mfderiv_comp_apply x hd2 hd1 v, mfderiv_comp_apply x hd2 hd1 w]
    set v₁ : TangentSpace I x₁ := mfderiv I I (TauCeti.WithMetric.ofWithMetric (g := g_back)) x v
    set w₁ : TangentSpace I x₁ := mfderiv I I (TauCeti.WithMetric.ofWithMetric (g := g_back)) x w
    have hLHS : inner ℝ (mfderiv I I (TauCeti.WithMetric.ofWithMetric (g := g_c)) x₁ v₁)
        (mfderiv I I (TauCeti.WithMetric.ofWithMetric (g := g_c)) x₁ w₁) =
        c⁻¹ * inner ℝ v₁ w₁ := by
      have hinner_v1 : inner ℝ v₁ w₁ =
          c * inner ℝ (mfderiv I I (TauCeti.WithMetric.ofWithMetric (g := g_c)) x₁ v₁)
            (mfderiv I I (TauCeti.WithMetric.ofWithMetric (g := g_c)) x₁ w₁) := by
        rw [TauCeti.WithMetric.inner_def (g := g_c) x₁ v₁ w₁,
          ContMDiffRiemannianMetric.rescale_inner,
          Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]; rfl
      rw [hinner_v1, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    have hRHS : inner ℝ v w = c⁻¹ * inner ℝ v₁ w₁ := by
      rw [TauCeti.WithMetric.inner_def (g := g_back) x v w, ContMDiffRiemannianMetric.rescale_inner,
        Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]; rfl
    exact hLHS.trans hRHS.symm

end RestrictedIsometricProjection

/-! ### 2. Counterexamples to Theorem 2.3: Euclidean (`K = 0`) and Hyperbolic (`K = -1`) Spaces -/

section CounterexamplesToTheorem23

/-- Flat Euclidean space `ℝ^m` (`K = 0`) satisfies the extended restricted isometric property
with distortion constant `C = 1` for every dataset with a `δ`-restricted isometric projection. -/
theorem euclideanSpace_satisfies_extendedRIP (m n N : ℕ)
    (pts : Fin n → EuclideanSpace ℝ (Fin N)) (H : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (proj : EuclideanSpace ℝ (Fin N) →L[ℝ] H) (δ : ℝ)
    (hRIP : HasRestrictedIsometricProjection m pts H proj δ) :
    HasExtendedRestrictedIsometricProperty (𝓡 m) (EuclideanSpace ℝ (Fin m)) pts H proj 1 δ := by
  have hdim : Module.finrank ℝ H =
      Module.finrank ℝ (TangentSpace (𝓡 m) (0 : EuclideanSpace ℝ (Fin m))) := by
    rw [hRIP.1, TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  let ι : H ≃ₗᵢ[ℝ] TangentSpace (𝓡 m) (0 : EuclideanSpace ℝ (Fin m)) :=
    linearIsometryEquivOfFinrankEq hdim
  let φ : TangentSpace (𝓡 m) (0 : EuclideanSpace ℝ (Fin m)) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      continuous_toFun := continuous_id, continuous_invFun := continuous_id }
  refine ⟨⟨0, ι, Set.univ, isOpen_univ, mem_univ _, fun _ ↦ mem_univ _, φ,
    φ.toDiffeomorph.isLocalDiffeomorph.isLocalDiffeomorphOn Set.univ,
    φ.injective.injOn, _root_.map_zero φ,
    by rw [ContinuousLinearEquiv.mfderiv_eq φ]; ext v; rfl, zero_le_one, fun i j ↦ ?_⟩⟩
  have hdist : dist (φ (ι (proj (pts i)))) (φ (ι (proj (pts j)))) =
      dist (proj (pts i)) (proj (pts j)) := by
    have hφ_norm (v : TangentSpace (𝓡 m) (0 : EuclideanSpace ℝ (Fin m))) : ‖φ v‖ = ‖v‖ := by
      rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]; rfl
    rw [dist_eq_norm, ← map_sub, hφ_norm, ← map_sub, ι.norm_map, ← dist_eq_norm]
  rw [one_mul, hdist]; exact hRIP.2.2.2 i j

/-- Euclidean space `ℝ^m` (`m ≥ 1`) is not globally `RiemannianIsometry` to any positive dilation
`c > 0` of the unit round sphere `S^m`. -/
theorem not_exists_riemannianIsometry_euclideanSpace_dilatedSphere
    {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c) :
    let gS := TauCeti.sphereRoundMetricOfRadius
      (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m) (Real.sqrt c) (Real.sqrt_pos.mpr hc)
    IsEmpty (TauCeti.RiemannianIsometry (𝓡 m) (𝓡 m)
      (EuclideanSpace ℝ (Fin m)) (TauCeti.WithMetric gS)) := by
  intro gS; refine ⟨fun Φ ↦ ?_⟩
  have _ : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have _ : CompactSpace (EuclideanSpace ℝ (Fin m)) :=
    Φ.toDiffeomorph.toHomeomorph.symm.compactSpace
  obtain ⟨B, hB⟩ := (isCompact_univ (X := EuclideanSpace ℝ (Fin m))).bddAbove_image
    continuous_norm.continuousOn
  let x : EuclideanSpace ℝ (Fin m) := (max B 0 + 1) • EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
  have hx_le : ‖x‖ ≤ B := hB ⟨x, mem_univ x, rfl⟩
  have hx_norm : ‖x‖ = max B 0 + 1 := by
    simp [x, norm_smul, abs_of_pos (by positivity : 0 < max B 0 + 1)]
  linarith [le_max_left B 0]

private lemma one_le_curvatureSine_neg_sq (r : ℝ) (hr : 0 ≤ r) :
    1 ≤ TauCeti.curvatureSine (-r ^ 2) 1 := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  · rw [TauCeti.curvatureSine_of_neg (by nlinarith),
      show √(-(-r ^ 2)) = r by rw [neg_neg, Real.sqrt_sq hr_pos.le],
      mul_one, le_div_iff₀ hr_pos, one_mul]
    obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hr_pos
      Real.continuous_sinh.continuousOn (fun u _ ↦ Real.hasDerivAt_sinh u)
    rw [Real.sinh_zero, sub_zero, sub_zero, eq_div_iff hr_pos.ne'] at ht
    nlinarith [Real.one_le_cosh t]

private lemma curvatureSine_neg_sq_le_one_add_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    TauCeti.curvatureSine (-r ^ 2) 1 ≤ 1 + r ^ 2 := by
  rcases hr0.eq_or_lt with rfl | hr_pos
  · simp
  · rw [TauCeti.curvatureSine_of_neg (by nlinarith),
      show √(-(-r ^ 2)) = r by rw [neg_neg, Real.sqrt_sq hr_pos.le], mul_one, div_le_iff₀ hr_pos]
    have hb1 := Real.exp_bound (x := r) (by rw [abs_of_pos hr_pos]; exact hr1) (by norm_num : 0 < 3)
    have hb2 := Real.exp_bound (x := -r)
      (by rw [abs_neg, abs_of_pos hr_pos]; exact hr1) (by norm_num : 0 < 3)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, abs_neg,
      abs_of_pos hr_pos] at hb1 hb2
    norm_num at hb1 hb2
    have hr3 : 0 ≤ r ^ 3 := by positivity
    have hexp1 : Real.exp r ≤ 1 + r + r ^ 2 / 2 + 2 / 3 * r ^ 3 := by linarith [(abs_le.mp hb1).2]
    have hexp2 : 1 - r + r ^ 2 / 2 - 2 / 3 * r ^ 3 ≤ Real.exp (-r) := by
      linarith [(abs_le.mp hb2).1]
    have hsinh : Real.sinh r = (Real.exp r - Real.exp (-r)) / 2 := Real.sinh_eq r
    linarith

private lemma hyperbolicSpace_riemannianExp_dist_bounds (d : ℕ) {n : ℕ}
    (v : Fin n → TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
      (TauCeti.upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin d))))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hball : ∀ i : Fin n, ‖v i‖ ≤ Real.sqrt δ) :
    let _ : MetricSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :=
      TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
        (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
    ∀ i j : Fin n,
      dist (v i) (v j) ≤
        dist (TauCeti.Manifold.riemannianExp 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
            (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
            (TauCeti.upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin d))) (v i))
          (TauCeti.Manifold.riemannianExp 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
            (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
            (TauCeti.upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin d))) (v j)) ∧
      dist (TauCeti.Manifold.riemannianExp 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
            (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
            (TauCeti.upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin d))) (v i))
          (TauCeti.Manifold.riemannianExp 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
            (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
            (TauCeti.upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin d))) (v j)) ≤
        (1 + δ) * dist (v i) (v j) := by
  intro _ i j
  let E_hyp := EuclideanSpace ℝ (Fin d)
  let F_hyp := WithLp 2 (E_hyp × ℝ)
  let J_hyp := 𝓘(ℝ, F_hyp)
  let M_hyp := TauCeti.UpperHalfSpace E_hyp
  let p₀ : M_hyp := TauCeti.upperHalfSpaceOrigin E_hyp
  have hnorm_univ : TauCeti.Manifold.IsNormalDomain J_hyp M_hyp p₀ Set.univ :=
    TauCeti.isNormalDomain_univ_upperHalfSpace
  let φ : TangentSpace J_hyp p₀ → M_hyp := TauCeti.Manifold.riemannianExp J_hyp M_hyp p₀
  have hK : ∀ (x : M_hyp), (leviCivitaConnection J_hyp M_hyp).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection J_hyp) x (-1) :=
    fun x ↦ TauCeti.UpperHalfSpace.hasConstantSectionalCurvature.hasSectionalCurvatureAt x
  have hpyth (z w : TangentSpace J_hyp p₀) :
      ‖(ℝ ∙ z).starProjection w‖ ^ 2 + ‖w - (ℝ ∙ z).starProjection w‖ ^ 2 = ‖w‖ ^ 2 := by
    have horth : inner ℝ ((ℝ ∙ z).starProjection w) (w - (ℝ ∙ z).starProjection w) = 0 := by
      rw [real_inner_comm]; exact Submodule.starProjection_inner_eq_zero w _ (Submodule.coe_mem _)
    simpa only [add_sub_cancel, sq] using
      (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth).symm
  have hlower_mfderiv (z w : TangentSpace J_hyp p₀) :
      ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace J_hyp p₀) J_hyp φ z w‖ := by
    have hinner := TauCeti.Manifold.inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt
      (hnorm_univ.subset_expDomain (mem_univ z)) (fun t _ ↦ hK _) w w
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at hinner
    have h1 : 1 ≤ TauCeti.curvatureSine (-1 * ‖z‖ ^ 2) 1 := by
      rw [neg_one_mul]; exact one_le_curvatureSine_neg_sq ‖z‖ (norm_nonneg z)
    have hs : 1 ≤ TauCeti.curvatureSine (-1 * ‖z‖ ^ 2) 1 ^ 2 := by
      simpa using sq_le_sq' (by linarith) h1
    have hsq : ‖w‖ ^ 2 ≤ ‖mfderiv 𝓘(ℝ, TangentSpace J_hyp p₀) J_hyp φ z w‖ ^ 2 := by
      rw [hinner, ← hpyth z w]; exact add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _) hs)
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hupper_mfderiv {z : TangentSpace J_hyp p₀} (hz : ‖z‖ ≤ Real.sqrt δ)
      (w : TangentSpace J_hyp p₀) :
      ‖mfderiv 𝓘(ℝ, TangentSpace J_hyp p₀) J_hyp φ z w‖ ≤ (1 + δ) * ‖w‖ := by
    have hinner := TauCeti.Manifold.inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt
      (hnorm_univ.subset_expDomain (mem_univ z)) (fun t _ ↦ hK _) w w
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at hinner
    have hz1 : ‖z‖ ≤ 1 := hz.trans (Real.sqrt_le_one.mpr hδ1.le)
    have hcs1 : 0 ≤ TauCeti.curvatureSine (-1 * ‖z‖ ^ 2) 1 := by
      rw [neg_one_mul]; linarith [one_le_curvatureSine_neg_sq ‖z‖ (norm_nonneg z)]
    have hcs2 : TauCeti.curvatureSine (-1 * ‖z‖ ^ 2) 1 ≤ 1 + δ := by
      rw [neg_one_mul]
      have hle := curvatureSine_neg_sq_le_one_add_sq (norm_nonneg z) hz1
      have hzsq : ‖z‖ ^ 2 ≤ δ := calc
        ‖z‖ ^ 2 ≤ Real.sqrt δ ^ 2 := by gcongr
        _ = δ := Real.sq_sqrt hδ0
      linarith
    have hcs_sq : TauCeti.curvatureSine (-1 * ‖z‖ ^ 2) 1 ^ 2 ≤ (1 + δ) ^ 2 :=
      sq_le_sq' (by linarith) hcs2
    have h1_sq : (1 : ℝ) ≤ (1 + δ) ^ 2 := by nlinarith
    have hsq : ‖mfderiv 𝓘(ℝ, TangentSpace J_hyp p₀) J_hyp φ z w‖ ^ 2 ≤ ((1 + δ) * ‖w‖) ^ 2 := by
      rw [hinner, mul_pow, ← hpyth z w, mul_add]
      exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) h1_sq)
        (mul_le_mul_of_nonneg_right hcs_sq (sq_nonneg _))
    exact le_of_sq_le_sq hsq (mul_nonneg (by linarith) (norm_nonneg w))
  have hseg_norm : ∀ z ∈ segment ℝ (v i) (v j), ‖z‖ ≤ Real.sqrt δ := by
    intro z hz; rw [segment_eq_image'] at hz; obtain ⟨τ, ⟨hτ0, hτ1⟩, rfl⟩ := hz
    dsimp only; rw [show v i + τ • (v j - v i) = (1 - τ) • v i + τ • v j by module]
    calc ‖(1 - τ) • v i + τ • v j‖
        ≤ ‖(1 - τ) • v i‖ + ‖τ • v j‖ := norm_add_le _ _
      _ = (1 - τ) * ‖v i‖ + τ * ‖v j‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hτ0]
      _ ≤ (1 - τ) * Real.sqrt δ + τ * Real.sqrt δ := by
          gcongr
          · exact hball i
          · exact hball j
      _ = Real.sqrt δ := by ring
  refine ⟨?_, ?_⟩
  · have hsurj : Surjective φ := fun q ↦
      (TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist (I := J_hyp) (M := M_hyp)
        (p := p₀) (eq_univ_of_univ_subset hnorm_univ.subset_expDomain) q).imp fun _ h ↦ h.1
    let log_hyp := TauCeti.Manifold.riemannianLog J_hyp M_hyp p₀ Set.univ
    have him_univ : φ '' Set.univ = Set.univ := Set.image_univ_of_surjective hsurj
    have hlog_sm : ContMDiff J_hyp 𝓘(ℝ, TangentSpace J_hyp p₀) 1 log_hyp :=
      (contMDiffOn_univ.mp (him_univ ▸ hnorm_univ.contMDiffOn_riemannianLog)).of_le (by norm_num)
    have hC : ∀ x (u : TangentSpace J_hyp x),
        ‖mvfderiv J_hyp log_hyp x u‖ₑ ≤ ((1 : ℝ≥0) : ℝ≥0∞) * ‖u‖ₑ := by
      intro x u; obtain ⟨z, rfl⟩ := hsurj x
      let w := mfderiv J_hyp 𝓘(ℝ, TangentSpace J_hyp p₀) log_hyp (φ z) u
      have hcomp : mfderiv 𝓘(ℝ, TangentSpace J_hyp p₀) J_hyp φ z w = u :=
        ContinuousLinearMap.ext_iff.mp
          (hnorm_univ.mfderiv_riemannianExp_comp_mfderiv_riemannianLog (mem_univ z)) u
      change ‖w‖ₑ ≤ ((1 : ℝ≥0) : ℝ≥0∞) * ‖u‖ₑ
      rw [ENNReal.coe_one, one_mul, ← ofReal_norm w, ← ofReal_norm u]
      exact ENNReal.ofReal_le_ofReal ((hlower_mfderiv z w).trans_eq (congrArg norm hcomp))
    have hed := TauCeti.Manifold.edist_le_mul_riemannianEDist
      (I := J_hyp) (M := M_hyp) hlog_sm one_ne_zero hC (φ (v i)) (φ (v j))
    dsimp only [log_hyp, φ] at hed
    rw [hnorm_univ.riemannianLog_riemannianExp (mem_univ _),
      hnorm_univ.riemannianLog_riemannianExp (mem_univ _), ENNReal.coe_one, one_mul,
      ← IsRiemannianManifold.out (I := J_hyp) (φ (v i)) (φ (v j)), edist_dist, edist_dist,
      ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hed
    exact hed
  · have hed := TauCeti.IsRiemannianManifold.edist_le_of_norm_mfderiv_le
      (I := J_hyp) (M := M_hyp) (f := φ) (a := v i) (b := v j) (C := (1 + δ) * ‖v j - v i‖)
      (fun z _ ↦ (TauCeti.Manifold.contMDiffAt_riemannianExp
        (I := J_hyp) (M := M_hyp) (hnorm_univ.subset_expDomain (mem_univ z))).of_le
        (by norm_num))
      (fun z hz ↦ hupper_mfderiv (hseg_norm z hz) _)
    rw [edist_dist,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) (norm_nonneg _))] at hed
    rw [dist_eq_norm, norm_sub_rev]; exact hed

/-- Hyperbolic upper half-space (`K = -1 < 0`) satisfies the extended restricted isometric property
with distortion constant `C = 3` for datasets in the ball of radius `√δ` around `0`. -/
theorem hyperbolicSpace_satisfies_extendedRIP {m : ℕ} (hm : 1 ≤ m) (n N : ℕ)
    (pts : Fin n → EuclideanSpace ℝ (Fin N)) (H : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (proj : EuclideanSpace ℝ (Fin N) →L[ℝ] H) (δ : ℝ)
    (hRIP : HasRestrictedIsometricProjection m pts H proj δ)
    (hball : ∀ i : Fin n, ‖proj (pts i)‖ ≤ Real.sqrt δ) :
    let E_hyp := EuclideanSpace ℝ (Fin (m - 1))
    let F_hyp := WithLp 2 (E_hyp × ℝ)
    let J_hyp := 𝓘(ℝ, F_hyp)
    let M_hyp := TauCeti.UpperHalfSpace E_hyp
    let _ : MetricSpace M_hyp := TauCeti.MetricSpace.ofRiemannianMetric J_hyp M_hyp
    HasExtendedRestrictedIsometricProperty J_hyp M_hyp pts H proj 3 δ := by
  intro E_hyp F_hyp J_hyp M_hyp _
  let p₀ : M_hyp := TauCeti.upperHalfSpaceOrigin E_hyp
  have hdimF : Module.finrank ℝ F_hyp = m := by
    rw [(WithLp.linearEquiv 2 ℝ (E_hyp × ℝ)).finrank_eq, Module.finrank_prod,
      finrank_euclideanSpace_fin, Module.finrank_self]; omega
  have hdim : Module.finrank ℝ H = Module.finrank ℝ (TangentSpace J_hyp p₀) := by
    rw [hRIP.1, TauCeti.finrank_tangentSpace, hdimF]
  let ι : H ≃ₗᵢ[ℝ] TangentSpace J_hyp p₀ := linearIsometryEquivOfFinrankEq hdim
  have hnorm_univ : TauCeti.Manifold.IsNormalDomain J_hyp M_hyp p₀ Set.univ :=
    TauCeti.isNormalDomain_univ_upperHalfSpace
  refine ⟨IsNormalDomain.toExtendedRestrictedIsometricEmbedding hnorm_univ ι (fun _ ↦ mem_univ _)
    3 (by norm_num) fun i j ↦ ?_⟩
  let v : Fin n → TangentSpace J_hyp p₀ := fun k ↦ ι (proj (pts k))
  have hb := hyperbolicSpace_riemannianExp_dist_bounds (m - 1) v hRIP.2.1.le hRIP.2.2.1
    (fun k ↦ by simpa only [v, ι.norm_map] using hball k) i j
  have hv_dist : dist (v i) (v j) = dist (proj (pts i)) (proj (pts j)) := by
    simp only [v, dist_eq_norm, ← map_sub, ι.norm_map]
  constructor
  · calc (1 - 3 * δ) * dist (pts i) (pts j)
        ≤ (1 - δ) * dist (pts i) (pts j) := by gcongr; linarith [hRIP.2.1]
      _ ≤ dist (proj (pts i)) (proj (pts j)) := (hRIP.2.2.2 i j).1
      _ = dist (v i) (v j) := hv_dist.symm
      _ ≤ _ := hb.1
  · calc _ ≤ (1 + δ) * dist (v i) (v j) := hb.2
      _ = (1 + δ) * dist (proj (pts i)) (proj (pts j)) := by rw [hv_dist]
      _ ≤ (1 + δ) * ((1 + δ) * dist (pts i) (pts j)) := by
          gcongr
          · linarith [hRIP.2.1]
          · exact (hRIP.2.2.2 i j).2
      _ ≤ (1 + 3 * δ) * dist (pts i) (pts j) := by
          have hsq : (1 + δ) * (1 + δ) ≤ 1 + 3 * δ := by nlinarith [hRIP.2.1, hRIP.2.2.1]
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsq dist_nonneg

/-- Hyperbolic upper half-space (`m ≥ 1`) is not globally `RiemannianIsometry` to any positive
dilation `c > 0` of the unit round sphere `S^m`. -/
theorem not_exists_riemannianIsometry_hyperbolicSpace_dilatedSphere
    {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c) :
    let E_hyp := EuclideanSpace ℝ (Fin (m - 1))
    let J_hyp := 𝓘(ℝ, WithLp 2 (E_hyp × ℝ))
    let gS := TauCeti.sphereRoundMetricOfRadius
      (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m) (Real.sqrt c) (Real.sqrt_pos.mpr hc)
    IsEmpty (TauCeti.RiemannianIsometry J_hyp (𝓡 m)
      (TauCeti.UpperHalfSpace E_hyp) (TauCeti.WithMetric gS)) := by
  have _ := hm
  intro E_hyp J_hyp gS; refine ⟨fun Φ ↦ ?_⟩
  have _ : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have _ : CompactSpace (TauCeti.UpperHalfSpace E_hyp) :=
    Φ.toDiffeomorph.toHomeomorph.symm.compactSpace
  have hcont :
      Continuous (fun x : TauCeti.UpperHalfSpace E_hyp ↦ (x : WithLp 2 (E_hyp × ℝ)).snd) :=
    (WithLp.continuous_snd 2 E_hyp ℝ).comp TauCeti.UpperHalfSpace.contMDiff_coe.continuous
  obtain ⟨B, hB⟩ :=
    (isCompact_univ (X := TauCeti.UpperHalfSpace E_hyp)).bddAbove_image hcont.continuousOn
  obtain ⟨k, hk⟩ := exists_nat_gt B
  let x : TauCeti.UpperHalfSpace E_hyp :=
    TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 (0, (k : ℝ) + 1)) (by rw [WithLp.toLp_snd]; positivity)
  have hx_le : (x : WithLp 2 (E_hyp × ℝ)).snd ≤ B := hB ⟨x, mem_univ x, rfl⟩
  have hx_eq : (x : WithLp 2 (E_hyp × ℝ)).snd = (k : ℝ) + 1 :=
    (TauCeti.UpperHalfSpace.snd_coe x).trans (TauCeti.UpperHalfSpace.height_mk _ _)
  linarith

/-- Non-degenerate intended-domain witness: for every `1 ≤ m ≤ N` and `0 < δ < 1`, there exist
distinct points `pts : Fin 2 → EuclideanSpace ℝ (Fin N)` (`pts 0 ≠ pts 1`), an `m`-dimensional
subspace `H`, and an orthogonal projection `proj` satisfying both
`HasRestrictedIsometricProjection m pts H proj δ` and `∀ i, ‖proj (pts i)‖ ≤ √δ`. -/
theorem exists_restrictedIsometricProjection_witness {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (pts : Fin 2 → EuclideanSpace ℝ (Fin N))
      (H : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
      (proj : EuclideanSpace ℝ (Fin N) →L[ℝ] H),
      pts 0 ≠ pts 1 ∧
      HasRestrictedIsometricProjection m pts H proj δ ∧
      (∀ i : Fin 2, ‖proj (pts i)‖ ≤ Real.sqrt δ) := by
  let emb : Fin m ↪ Fin N := ⟨fun k ↦ ⟨k.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  let b : Fin m → EuclideanSpace ℝ (Fin N) := fun k ↦ EuclideanSpace.basisFun (Fin N) ℝ (emb k)
  have hb_orth : Orthonormal ℝ b :=
    (EuclideanSpace.basisFun (Fin N) ℝ).orthonormal.comp emb emb.injective
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := Submodule.span ℝ (Set.range b)
  have hdim : Module.finrank ℝ H = m := by
    rw [finrank_span_eq_card hb_orth.linearIndependent, Fintype.card_fin]
  let proj : EuclideanSpace ℝ (Fin N) →L[ℝ] H := H.orthogonalProjectionOnto
  let k₀ : Fin m := ⟨0, hm⟩
  let v₁ : EuclideanSpace ℝ (Fin N) := Real.sqrt δ • b k₀
  let pts : Fin 2 → EuclideanSpace ℝ (Fin N) := ![0, v₁]
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hv₁_norm : ‖v₁‖ = Real.sqrt δ := by
    rw [norm_smul, Real.norm_of_nonneg hsqrt_pos.le, hb_orth.1 k₀, mul_one]
  have hne : pts 0 ≠ pts 1 := by
    intro heq
    have hn : ‖pts 0‖ = ‖pts 1‖ := congrArg norm heq
    simp only [pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      norm_zero, hv₁_norm] at hn
    linarith
  have hpts_mem : ∀ i : Fin 2, pts i ∈ H := by
    intro i
    fin_cases i
    · exact H.zero_mem
    · exact H.smul_mem _ (Submodule.subset_span ⟨k₀, rfl⟩)
  have hproj_eq : ∀ i : Fin 2, (proj (pts i) : EuclideanSpace ℝ (Fin N)) = pts i := fun i ↦
    (Submodule.coe_orthogonalProjectionOnto_apply H (pts i)).trans
      (Submodule.starProjection_eq_self_iff.mpr (hpts_mem i))
  refine ⟨pts, H, proj, hne, ⟨hdim, hδ0, hδ1, fun i j ↦ ?_⟩, fun i ↦ ?_⟩
  · have hd : dist (proj (pts i)) (proj (pts j)) = dist (pts i) (pts j) := by
      rw [Subtype.dist_eq, hproj_eq i, hproj_eq j]
    rw [hd]
    exact ⟨by nlinarith [dist_nonneg (x := pts i) (y := pts j)],
      by nlinarith [dist_nonneg (x := pts i) (y := pts j)]⟩
  · rw [← Submodule.norm_coe, hproj_eq i]
    fin_cases i
    · simp [pts, hsqrt_pos.le]
    · simp [pts, hv₁_norm]

/-- Formal statement of the claim that any complete, simply connected, smooth `m`-dimensional
Riemannian manifold (`m ≥ 2`) admitting extended restricted isometric embeddings with a uniform
distortion multiplier `C ≥ 0` across all `δ ∈ (0, 1)` for finite datasets whose projections lie in
the `√δ`-ball must be globally isometric to a positive dilation of the round `m`-sphere `S^m`. -/
@[expose] def Theorem23Claim : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    ∀ (M : Type) [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
      [SimplyConnectedSpace M] [CompleteSpace M]
      [IsManifold (𝓡 m) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 m) x)]
      [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
        (fun x : M ↦ TangentSpace (𝓡 m) x)] [IsRiemannianManifold (𝓡 m) M],
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ (n N : ℕ), 1 ≤ n → n < N → m < N →
          ∀ (pts : Fin n → EuclideanSpace ℝ (Fin N))
            (H : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
            (proj : EuclideanSpace ℝ (Fin N) →L[ℝ] H) (δ : ℝ),
            HasRestrictedIsometricProjection m pts H proj δ →
            (∀ i : Fin n, ‖proj (pts i)‖ ≤ Real.sqrt δ) →
            HasExtendedRestrictedIsometricProperty (𝓡 m) M pts H proj C δ) →
      ∃ (c : ℝ) (hc : 0 < c),
        let gS := TauCeti.sphereRoundMetricOfRadius
          (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m) (Real.sqrt c) (Real.sqrt_pos.mpr hc)
        Nonempty (TauCeti.RiemannianIsometry (𝓡 m) (𝓡 m) M (TauCeti.WithMetric gS))

/-- Refutation of `Theorem23Claim`: flat Euclidean space `ℝ^2` is complete and simply connected
and satisfies the extended restricted isometric property with uniform multiplier `C = 1` for every
finite dataset, yet is not isometric to any dilated sphere `S^2` (and similarly `ℍ^m` satisfies
the uniform hypothesis with `C = 3` by `hyperbolicSpace_satisfies_extendedRIP`). -/
theorem not_theorem2_3_claim : ¬ Theorem23Claim := by
  intro hClaim
  obtain ⟨c, hc, ⟨Φ⟩⟩ := hClaim 2 le_rfl (EuclideanSpace ℝ (Fin 2))
    ⟨1, zero_le_one, fun n N _ _ _ pts H proj δ hRIP _ ↦
      euclideanSpace_satisfies_extendedRIP 2 n N pts H proj δ hRIP⟩
  exact (not_exists_riemannianIsometry_euclideanSpace_dilatedSphere (m := 2) (by omega) hc).false Φ

end CounterexamplesToTheorem23

end Papers.arxiv_2405_06200
