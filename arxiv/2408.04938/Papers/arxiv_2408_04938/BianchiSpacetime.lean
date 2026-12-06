module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbert W. Scholtens, Marcello Seri, Holger
   Waalkens, Rien van de Weygaert, "Fundamental Cosmic Anisotropy and its Ramifications I:
   Killing vector fields and constructing their metric", arXiv:2408.04938 (v4),
   https://arxiv.org/abs/2408.04938. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Bianchi.Classification
public import PaperLib.Algebra.Lie.Bianchi.Defs
public import PaperLib.Algebra.Lie.Bianchi.Equivalences
public import PaperLib.Algebra.Lie.Bianchi.NonIsomorphism
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Papers.arxiv_2408_04938.Symmetry
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Geometry.Manifold.VectorField.Prod

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame

/-!
# Spatial Homogeneity and Bianchi Spacetimes

Formalization of Section 4.2 (*Bianchi's classification & models*) of Scholtens, Seri, Waalkens,
and van de Weygaert, *Fundamental Cosmic Anisotropy and its Ramifications I: Killing vector fields
and constructing their metric* (`arXiv:2408.04938v4`).

## Main declarations

* `spatialLift`, `spatialLiftSection`, `mlieBracket_spatialLift`: lifting purely spatial vector
  fields from `S` to `ℝ × S` and Lie bracket equivariance.
* `SpatialKillingAlgebra`, `IsSpatiallyHomogeneous`, `SpatialKillingField`, `IsBianchiSpacetime`:
  spatial homogeneity (Definition 4.4), Lie algebra structure on purely spatial Killing fields,
  Bianchi models (`q = 0`, global spatial frame), and the
  orbit--stabilizer identity `3 = 0 + 3`.
* `SpatialKillingField.toKillingField`, `SpatialKillingField.toKillingField_injective`,
  `SpatialKillingField.toKillingFieldLieHom`, `isBianchiSpacetime_of_finrank_killingField_le_three`:
  Lie algebra embedding of purely spatial Killing fields into `KillingField g cov` and the
  `dim ≤ 3` Bianchi characterization.
* `IsBianchiTypeSpacetime`, `existsUnique_bianchiType_of_isBianchiSpacetime`,
  `isBianchiTypeSpacetime_of_commutator`: Bianchi--Behr classification (`BianchiType`) of the
  spatial Killing Lie algebra of a Bianchi spacetime (Table 2 `\label{tab:bianchis}`,
  Eq. `\label{eq:struc-constants}`, Definition 4.8).
* `bianchiIMetric`, `bianchiISpacetime_witness`, `bianchiIMetric_isBianchiType_I`,
  `bianchiITranslationIsom`, `bianchiITranslationSubgroup`,
  `actsSimplyTransitivelyOn_bianchiIMetric`, `minkowski4_spatiallyHomogeneous_not_bianchi`:
  non-degenerate 4-dimensional Lorentzian Bianchi Type I and Minkowski witnesses, global simple
  transitivity on spatial slices `{t} ×ˢ Set.univ`, and separation of spatial homogeneity from
  the 3-dimensional Bianchi condition.

## Source correspondence

* `methodology.tex` (Section 4.2,
  lines 64--138):
  * Definition 4.4 (*Spatial homogeneity*): `spatialLiftSection`, `SpatialKillingAlgebra`,
    `IsSpatiallyHomogeneous`.
  * Definition 4.5 (`\label{def:bianchi-models}`, *Bianchi model*): `SpatialKillingField`,
    `SpatialKillingField.toKillingField`, `SpatialKillingField.toKillingFieldLieHom`,
    `IsBianchiSpacetime`, `isBianchiSpacetime_of_finrank_killingField_le_three`,
    `IsBianchiSpacetime.eq_zero_of_apply_eq_zero`, `IsBianchiSpacetime.orbit_stabilizer_dim_eq`,
    `IsBianchiSpacetime.exists_spatialFrame`.
  * Table 2, Eq., and Definition 4.8
    (*Bianchi type $n$ metric*): `IsBianchiTypeSpacetime`,
    `existsUnique_bianchiType_of_isBianchiSpacetime`, `isBianchiTypeSpacetime_of_commutator`,
    `bianchiIMetric`, `bianchiISpacetime_witness`, `bianchiIMetric_isBianchiType_I`,
    `bianchiITranslationIsom`, `bianchiITranslationSubgroup`,
    `actsSimplyTransitivelyOn_bianchiIMetric`, `minkowski4_spatiallyHomogeneous_not_bianchi`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function LieAlgebra LinearMap Manifold Module Set TauCeti
  TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2408_04938

private lemma sum_mul_single {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    ∑ k : Fin n, f k * (Pi.single i (1 : ℝ) : Fin n → ℝ) k = f i := by simp [Pi.single_apply]

private lemma pi_eq_sum_single {n : ℕ} (z : Fin n → ℝ) :
    z = ∑ i : Fin n, z i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by ext j; simp [Pi.single_apply]

private lemma pi_eq_sum_univ {n : ℕ} (z : Fin n → ℝ) :
    z = ∑ i : Fin n, z i • coordVec i z := by
  simp only [coordVec_apply]
  exact pi_eq_sum_single z

/-! ### 1. Spatial Lift of Vector Fields -/

section SpatialHomogeneityAndBianchi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- Lift of a spatial vector field `X` on `S` to `(0, X x)` on the product spacetime `ℝ × S`. -/
def spatialLift (X : Π x : S, TangentSpace I x) :
    Π p : ℝ × S, TangentSpace (𝓘(ℝ).prod I) p :=
  TauCeti.Manifold.prodVectorField (0 : Π _ : ℝ, TangentSpace 𝓘(ℝ) _) X

omit [IsManifold I ∞ S] in
@[simp] theorem spatialLift_apply (X : Π x : S, TangentSpace I x) (t : ℝ) (x : S) :
    spatialLift X (t, x) = (0, X x) :=
  Prod.ext (TauCeti.Manifold.prodVectorField_fst _ _ _) (TauCeti.Manifold.prodVectorField_snd _ _ _)

omit [IsManifold I ∞ S] in
@[simp] theorem spatialLift_zero : spatialLift (0 : Π x : S, TangentSpace I x) = 0 :=
  funext fun p ↦ Prod.ext
    (TauCeti.Manifold.prodVectorField_fst _ _ p) (TauCeti.Manifold.prodVectorField_snd _ _ p)

omit [IsManifold I ∞ S] in
@[simp] theorem spatialLift_add (X Y : Π x : S, TangentSpace I x) :
    spatialLift (X + Y) = spatialLift X + spatialLift Y := by
  simpa only [spatialLift, zero_add] using
    TauCeti.Manifold.prodVectorField_add (0 : Π _ : ℝ, TangentSpace 𝓘(ℝ) _) 0 X Y

omit [IsManifold I ∞ S] in
@[simp] theorem spatialLift_neg (X : Π x : S, TangentSpace I x) :
    spatialLift (-X) = -spatialLift X := by
  simpa only [spatialLift, neg_zero] using
    TauCeti.Manifold.prodVectorField_neg (0 : Π _ : ℝ, TangentSpace 𝓘(ℝ) _) X

omit [IsManifold I ∞ S] in
@[simp] theorem spatialLift_sub (X Y : Π x : S, TangentSpace I x) :
    spatialLift (X - Y) = spatialLift X - spatialLift Y := by
  rw [sub_eq_add_neg, spatialLift_add, spatialLift_neg, ← sub_eq_add_neg]

omit [IsManifold I ∞ S] in
@[simp] theorem spatialLift_smul (c : ℝ) (X : Π x : S, TangentSpace I x) :
    spatialLift (c • X) = c • spatialLift X := by
  simpa only [spatialLift, smul_zero] using
    TauCeti.Manifold.prodVectorField_smul c (0 : Π _ : ℝ, TangentSpace 𝓘(ℝ) _) X

omit [IsManifold I ∞ S] in
theorem spatialLift_injective :
    Function.Injective (spatialLift : (Π x : S, TangentSpace I x) →
      Π p : ℝ × S, TangentSpace (𝓘(ℝ).prod I) p) := fun X Y h ↦ funext fun x ↦
  (TauCeti.Manifold.prodVectorField_snd (0 : Π _ : ℝ, TangentSpace 𝓘(ℝ) _) X (0, x)).symm.trans
    ((congrArg Prod.snd (congrFun h (0, x))).trans
      (TauCeti.Manifold.prodVectorField_snd (0 : Π _ : ℝ, TangentSpace 𝓘(ℝ) _) Y (0, x)))

/-- Smooth section lift of a smooth spatial vector field on `S` to `ℝ × S`. -/
def spatialLiftSection (X : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) :
    Cₛ^∞⟮𝓘(ℝ).prod I; ℝ × E, (TangentSpace (𝓘(ℝ).prod I) : ℝ × S → Type _)⟯ where
  toFun := spatialLift X
  contMDiff_toFun :=
    TauCeti.Manifold.contMDiff_prodVectorField
      ((contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ))).of_le le_top) X.contMDiff

@[simp] theorem coe_spatialLiftSection (X : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) :
    ⇑(spatialLiftSection X) = spatialLift X := by rfl
@[simp] theorem spatialLiftSection_zero :
    spatialLiftSection (0 : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) = 0 :=
  DFunLike.coe_injective spatialLift_zero
@[simp] theorem spatialLiftSection_add (X Y : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) :
    spatialLiftSection (X + Y) = spatialLiftSection X + spatialLiftSection Y :=
  DFunLike.coe_injective (spatialLift_add X Y)
@[simp] theorem spatialLiftSection_neg (X : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) :
    spatialLiftSection (-X) = -spatialLiftSection X :=
  DFunLike.coe_injective (spatialLift_neg X)
@[simp] theorem spatialLiftSection_sub (X Y : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) :
    spatialLiftSection (X - Y) = spatialLiftSection X - spatialLiftSection Y :=
  DFunLike.coe_injective (spatialLift_sub X Y)
@[simp] theorem spatialLiftSection_smul (c : ℝ) (X : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) :
    spatialLiftSection (c • X) = c • spatialLiftSection X :=
  DFunLike.coe_injective (spatialLift_smul c X)

/-- The Lie bracket of lifted spatial vector fields equals the spatial lift of their Lie
bracket. -/
theorem mlieBracket_spatialLift [CompleteSpace E]
    {X Y : Π x : S, TangentSpace I x} (hX : MDiff (T% X)) (hY : MDiff (T% Y)) :
    mlieBracket (𝓘(ℝ).prod I) (spatialLift X) (spatialLift Y) =
      spatialLift (mlieBracket I X Y) := by
  have h2 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out
  have : IsManifold I (minSmoothness ℝ 2) S := IsManifold.of_le (n := ∞) h2
  have h0 : MDiff (T% (0 : Π x : ℝ, TangentSpace 𝓘(ℝ) x)) :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ))).mdifferentiable one_ne_zero
  funext p; simp only [spatialLift]
  rw [TauCeti.Manifold.mlieBracket_prodVectorField (h0 p.1) (h0 p.1) (hX p.2) (hY p.2)]
  refine Prod.ext ?_ ?_
  · exact (TauCeti.Manifold.prodVectorField_fst _ _ p).trans
      ((mlieBracket_const_model_space (0 : ℝ) (0 : ℝ) p.1).trans
        (TauCeti.Manifold.prodVectorField_fst
          (0 : Π _ : ℝ, TangentSpace 𝓘(ℝ) _) (mlieBracket I X Y) p).symm)
  · exact (TauCeti.Manifold.prodVectorField_snd _ _ p).trans
      (TauCeti.Manifold.prodVectorField_snd
        (0 : Π _ : ℝ, TangentSpace 𝓘(ℝ) _) (mlieBracket I X Y) p).symm

private lemma coe_contMDiffSection_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (x : S) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-! ### 2. Spatial Killing Algebra, Spatial Homogeneity, and Bianchi Spacetimes -/

/-- A **spatial Killing algebra** on `(ℝ × S, g)` (Section 4.2, Definition 4.4): 3-dimensional
nonempty `S` with three smooth spatial vector fields `ξ 0, ξ 1, ξ 2` lifting to Killing vector
fields of `g`, spanning `T_x S` at every `x : S`, and closing under `mlieBracket`. -/
structure SpatialKillingAlgebra
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S))
    (cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
      (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)) where
  /-- The spatial manifold `S` is nonempty. -/
  nonempty : Nonempty S
  /-- Dimension of the spatial manifold `S` equals `3`. -/
  dim_spatial : Module.finrank ℝ E = 3
  /-- Generating smooth spatial vector fields on `S`. -/
  ξ : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯
  /-- Each generator lifts to a Killing vector field of `g`. -/
  isKilling : ∀ a : Fin 3, g.IsKillingField cov (spatialLiftSection (ξ a))
  /-- Pointwise transitivity: the three generators span `T_x S` at every point `x : S`. -/
  span_eq_top : ∀ x : S, Submodule.span ℝ (Set.range (fun a : Fin 3 ↦ ξ a x)) = ⊤
  /-- Constant Lie algebra structure constants `C_{ab}^c`. -/
  structureConstants : Fin 3 → Fin 3 → Fin 3 → ℝ
  /-- Lie bracket closure with constant structure coefficients. -/
  lie_bracket : ∀ a b : Fin 3,
    mlieBracket I (ξ a) (ξ b) =
      ∑ c : Fin 3, structureConstants a b c • (ξ c : Π x : S, TangentSpace I x)

/-- A 4-dimensional spacetime `(ℝ × S, g)` is **spatially homogeneous** (Section 4.2,
Definition 4.4) if it admits a 3-dimensional transitive spatial Killing algebra acting on nonempty
spatial slices `S`. -/
def IsSpatiallyHomogeneous
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S))
    (cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
      (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)) : Prop :=
  Nonempty (SpatialKillingAlgebra g cov)

@[simp, grind =] theorem isSpatiallyHomogeneous_iff
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S))
    (cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
      (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)) :
    IsSpatiallyHomogeneous g cov ↔ Nonempty (SpatialKillingAlgebra g cov) := Iff.rfl

namespace SpatialKillingAlgebra

variable {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S)}
  {cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
    (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)}

/-- Pointwise evaluation map `(Fin 3 → ℝ) →ₗ[ℝ] T_x S` sending `c ↦ ∑ a, c a • ξ a x`. -/
def evalLinearMap (A : SpatialKillingAlgebra g cov) (x : S) :
    (Fin 3 → ℝ) →ₗ[ℝ] TangentSpace I x :=
  Fintype.linearCombination ℝ (fun a : Fin 3 ↦ A.ξ a x)

@[simp] theorem evalLinearMap_apply (A : SpatialKillingAlgebra g cov) (x : S) (c : Fin 3 → ℝ) :
    A.evalLinearMap x c = ∑ a : Fin 3, c a • A.ξ a x :=
  Fintype.linearCombination_apply ℝ (fun a : Fin 3 ↦ A.ξ a x) c

/-- Pointwise surjectivity of evaluation from `span_eq_top`. -/
theorem surjective_evalLinearMap (A : SpatialKillingAlgebra g cov) (x : S) :
    Function.Surjective (A.evalLinearMap x) := by
  rw [← LinearMap.range_eq_top, evalLinearMap, Fintype.range_linearCombination]
  exact A.span_eq_top x

/-- **Triviality of infinitesimal spatial isotropy (`q = 0`).** -/
theorem ker_evalLinearMap_eq_bot [FiniteDimensional ℝ E] (A : SpatialKillingAlgebra g cov) (x : S) :
    LinearMap.ker (A.evalLinearMap x) = ⊥ := by
  have : FiniteDimensional ℝ (TangentSpace I x) :=
    (tangentSpaceCastModel I x).toLinearEquiv.finiteDimensional
  have hrk := LinearMap.finrank_range_add_finrank_ker (A.evalLinearMap x)
  rw [LinearMap.range_eq_top.2 (A.surjective_evalLinearMap x), finrank_top,
    finrank_tangentSpace (I := I) x, A.dim_spatial, finrank_fin_fun] at hrk
  exact Submodule.finrank_eq_zero.1 (by omega)

theorem finrank_ker_evalLinearMap_eq_zero [FiniteDimensional ℝ E]
    (A : SpatialKillingAlgebra g cov) (x : S) :
    Module.finrank ℝ (LinearMap.ker (A.evalLinearMap x)) = 0 := by
  rw [A.ker_evalLinearMap_eq_bot x, finrank_bot]

/-- Linear independence of `{ξ a x}` at every point `x : S`. -/
theorem linearIndependent_at [FiniteDimensional ℝ E] (A : SpatialKillingAlgebra g cov) (x : S) :
    LinearIndependent ℝ (fun a : Fin 3 ↦ A.ξ a x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hmem : c ∈ LinearMap.ker (A.evalLinearMap x) := by
    rw [LinearMap.mem_ker, A.evalLinearMap_apply]; exact hc
  rw [A.ker_evalLinearMap_eq_bot x, Submodule.mem_bot] at hmem; exact fun a ↦ congrFun hmem a

/-- **Global spatial frame**: pointwise basis of `T_x S` formed by `A.ξ`. -/
def spatialFrame [FiniteDimensional ℝ E] (A : SpatialKillingAlgebra g cov) (x : S) :
    Module.Basis (Fin 3) ℝ (TangentSpace I x) :=
  Module.Basis.mk (A.linearIndependent_at x) (by rw [A.span_eq_top x])

@[simp] theorem spatialFrame_apply [FiniteDimensional ℝ E]
    (A : SpatialKillingAlgebra g cov) (x : S) (a : Fin 3) :
    A.spatialFrame x a = A.ξ a x := by simp [spatialFrame]

/-- Global linear independence of the sections `A.ξ`. -/
theorem linearIndependent_sections [FiniteDimensional ℝ E]
    (A : SpatialKillingAlgebra g cov) : LinearIndependent ℝ A.ξ := by
  obtain ⟨x₀⟩ := A.nonempty; rw [Fintype.linearIndependent_iff]; intro c hc
  have h0 : ∑ a : Fin 3, c a • A.ξ a x₀ = 0 := by
    have := congrArg (fun s : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯ ↦ s x₀) hc
    rw [coe_contMDiffSection_sum_apply] at this
    simpa only [ContMDiffSection.coe_smul, Pi.smul_apply, ContMDiffSection.coe_zero,
      Pi.zero_apply] using this
  exact Fintype.linearIndependent_iff.1 (A.linearIndependent_at x₀) c h0

end SpatialKillingAlgebra

/-- A bundled purely spatial Killing vector field on `(ℝ × S, g)`. -/
structure SpatialKillingField
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S))
    (cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
      (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)) where
  /-- Underlying smooth spatial vector field on `S`. -/
  toContMDiffSection : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯
  /-- Its spatial lift to `ℝ × S` is a Killing vector field of `g`. -/
  isKilling : g.IsKillingField cov (spatialLiftSection toContMDiffSection)

namespace SpatialKillingField

variable {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S)}
  {cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
    (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)}

instance : DFunLike (SpatialKillingField g cov) S (TangentSpace I) where
  coe η := η.toContMDiffSection
  coe_injective η₁ η₂ h := by cases η₁; cases η₂; congr 1; exact DFunLike.coe_injective h

@[ext] theorem ext {η₁ η₂ : SpatialKillingField g cov}
    (h : η₁.toContMDiffSection = η₂.toContMDiffSection) : η₁ = η₂ := by cases η₁; cases η₂; congr 1
@[ext] theorem ext_apply {η₁ η₂ : SpatialKillingField g cov} (h : ∀ x, η₁ x = η₂ x) : η₁ = η₂ :=
  DFunLike.ext _ _ h
protected theorem contMDiff (η : SpatialKillingField g cov) : CMDiff ∞ (T% fun x ↦ η x) :=
  η.toContMDiffSection.contMDiff
protected theorem mdifferentiable (η : SpatialKillingField g cov) : MDiff (T% fun x ↦ η x) :=
  η.toContMDiffSection.mdifferentiable

instance : Zero (SpatialKillingField g cov) :=
  ⟨⟨0, by rw [spatialLiftSection_zero]; exact g.isKillingField_zero cov⟩⟩
instance : Add (SpatialKillingField g cov) :=
  ⟨fun η₁ η₂ ↦ ⟨η₁.toContMDiffSection + η₂.toContMDiffSection, by
    rw [spatialLiftSection_add]
    exact isKillingField_add (spatialLiftSection η₁.toContMDiffSection).mdifferentiable
      (spatialLiftSection η₂.toContMDiffSection).mdifferentiable η₁.isKilling η₂.isKilling⟩⟩
instance : Neg (SpatialKillingField g cov) :=
  ⟨fun η ↦ ⟨-η.toContMDiffSection, by
    rw [spatialLiftSection_neg]
    exact isKillingField_neg (spatialLiftSection η.toContMDiffSection).mdifferentiable
      η.isKilling⟩⟩
instance : Sub (SpatialKillingField g cov) :=
  ⟨fun η₁ η₂ ↦ ⟨η₁.toContMDiffSection - η₂.toContMDiffSection, by
    rw [spatialLiftSection_sub]
    exact isKillingField_sub (spatialLiftSection η₁.toContMDiffSection).mdifferentiable
      (spatialLiftSection η₂.toContMDiffSection).mdifferentiable η₁.isKilling η₂.isKilling⟩⟩
instance : SMul ℕ (SpatialKillingField g cov) := ⟨nsmulRec⟩
instance : SMul ℤ (SpatialKillingField g cov) := ⟨zsmulRec⟩
instance : SMul ℝ (SpatialKillingField g cov) :=
  ⟨fun c η ↦ ⟨c • η.toContMDiffSection, by
    rw [spatialLiftSection_smul]
    exact isKillingField_smul c (spatialLiftSection η.toContMDiffSection).mdifferentiable
      η.isKilling⟩⟩

@[simp] theorem coe_zero : ⇑(0 : SpatialKillingField g cov) = 0 := rfl
@[simp] theorem coe_add (η₁ η₂ : SpatialKillingField g cov) : ⇑(η₁ + η₂) = ⇑η₁ + ⇑η₂ := rfl
@[simp] theorem coe_neg (η : SpatialKillingField g cov) : ⇑(-η) = -⇑η := rfl
@[simp] theorem coe_sub (η₁ η₂ : SpatialKillingField g cov) : ⇑(η₁ - η₂) = ⇑η₁ - ⇑η₂ := rfl
@[simp] theorem coe_smul (c : ℝ) (η : SpatialKillingField g cov) : ⇑(c • η) = c • ⇑η := rfl

@[simp] theorem coe_nsmul (η : SpatialKillingField g cov) (k : ℕ) : ⇑(k • η) = k • ⇑η := by
  induction k with
  | zero => change ⇑(nsmulRec 0 η) = (0 : ℕ) • ⇑η; rw [nsmulRec, zero_smul]; rfl
  | succ k ih => change ⇑(k • η + η) = (k + 1) • ⇑η; rw [coe_add, ih, succ_nsmul]

@[simp] theorem coe_zsmul (η : SpatialKillingField g cov) (z : ℤ) : ⇑(z • η) = z • ⇑η := by
  rcases z with k | k
  · change ⇑(k • η) = (k : ℤ) • ⇑η; rw [coe_nsmul, natCast_zsmul]
  · change ⇑(-((k + 1) • η)) = Int.negSucc k • ⇑η; rw [coe_neg, coe_nsmul, negSucc_zsmul]

instance : AddCommGroup (SpatialKillingField g cov) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub coe_nsmul coe_zsmul

/-- Additive homomorphism viewing a spatial Killing field as a dependent tangent vector field. -/
@[expose] def coeAddHom : SpatialKillingField g cov →+ Π x : S, TangentSpace I x where
  toFun := (↑); map_zero' := coe_zero; map_add' := coe_add

instance : Module ℝ (SpatialKillingField g cov) :=
  DFunLike.coe_injective.module ℝ coeAddHom fun c η ↦ coe_smul c η

private lemma coe_sum_apply {ι : Type*} (s : Finset ι) (f : ι → SpatialKillingField g cov)
    (x : S) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma mlieBracket_add_right_local [CompleteSpace E]
    {U V W : Π x : S, TangentSpace I x} {x : S}
    (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x) :
    mlieBracket I U (V + W) x = mlieBracket I U V x + mlieBracket I U W x := by
  rw [mlieBracket_swap_apply, mlieBracket_add_left hV hW,
    mlieBracket_swap_apply (V := U) (W := V), mlieBracket_swap_apply (V := U) (W := W)]; abel

private lemma mlieBracket_const_smul_right_local [CompleteSpace E]
    (c : ℝ) {U V : Π x : S, TangentSpace I x} {x : S} (hV : MDiffAt (T% V) x) :
    mlieBracket I U (c • V) x = c • mlieBracket I U V x := by
  rw [mlieBracket_swap_apply, mlieBracket_const_smul_left (V := V) (W := U) (c := c) hV,
    mlieBracket_swap_apply (V := U) (W := V), smul_neg]

private lemma isKillingField_mlieBracket_spatial [FiniteDimensional ℝ E]
    (hcov : g.IsLeviCivitaConnection cov) (η₁ η₂ : SpatialKillingField g cov) :
    g.IsKillingField cov (spatialLiftSection
      ⟨mlieBracket I η₁ η₂, contMDiff_mlieBracket η₁.contMDiff η₂.contMDiff⟩) := by
  have hbr : (spatialLiftSection
      ⟨mlieBracket I η₁ η₂, contMDiff_mlieBracket η₁.contMDiff η₂.contMDiff⟩ :
      Π p : ℝ × S, TangentSpace (𝓘(ℝ).prod I) p) =
      mlieBracket (𝓘(ℝ).prod I) (spatialLiftSection η₁.toContMDiffSection)
        (spatialLiftSection η₂.toContMDiffSection) :=
    (mlieBracket_spatialLift η₁.mdifferentiable η₂.mdifferentiable).symm
  rw [hbr]
  exact isKillingField_mlieBracket hcov (spatialLiftSection η₁.toContMDiffSection).contMDiff
    (spatialLiftSection η₂.toContMDiffSection).contMDiff η₁.isKilling η₂.isKilling

/-- Real Lie ring structure on `SpatialKillingField g cov` for a Levi-Civita connection `cov`. -/
@[expose, instance_reducible]
def lieRingOfIsLeviCivita [FiniteDimensional ℝ E] (hcov : g.IsLeviCivitaConnection cov) :
    LieRing (SpatialKillingField g cov) where
  toAddCommGroup := inferInstance
  bracket η₁ η₂ :=
    ⟨⟨mlieBracket I η₁ η₂, contMDiff_mlieBracket η₁.contMDiff η₂.contMDiff⟩,
      by exact isKillingField_mlieBracket_spatial hcov η₁ η₂⟩
  add_lie η₁ η₂ η₃ := by
    ext x; exact mlieBracket_add_left (η₁.mdifferentiable x) (η₂.mdifferentiable x)
  lie_add η₁ η₂ η₃ := by
    ext x; exact mlieBracket_add_right_local (η₂.mdifferentiable x) (η₃.mdifferentiable x)
  lie_self η := by ext x; change mlieBracket I ⇑η ⇑η x = 0; simp [mlieBracket_self]
  leibniz_lie η₁ η₂ η₃ := by
    ext x
    have h2 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
      rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out
    have h3 : minSmoothness ℝ 3 ≤ (∞ : ℕ∞ω) := by
      rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out
    have : IsManifold I (minSmoothness ℝ 3) S := IsManifold.of_le (n := ∞) h3
    exact leibniz_identity_mlieBracket_apply
      ((η₁.contMDiff x).of_le h2) ((η₂.contMDiff x).of_le h2) ((η₃.contMDiff x).of_le h2)

/-- Real Lie algebra structure on `SpatialKillingField g cov` for a Levi-Civita connection `cov`. -/
@[expose, instance_reducible]
def lieAlgebraOfIsLeviCivita [FiniteDimensional ℝ E] (hcov : g.IsLeviCivitaConnection cov) :
    let _ : LieRing (SpatialKillingField g cov) := lieRingOfIsLeviCivita hcov
    LieAlgebra ℝ (SpatialKillingField g cov) :=
  let _ : LieRing (SpatialKillingField g cov) := lieRingOfIsLeviCivita hcov
  { toModule := inferInstance
    lie_smul := fun c η₁ η₂ ↦ by
      ext x; exact mlieBracket_const_smul_right_local c (η₂.mdifferentiable x) }

theorem coe_lie [FiniteDimensional ℝ E] (hcov : g.IsLeviCivitaConnection cov)
    (η₁ η₂ : SpatialKillingField g cov) :
    ⇑((lieRingOfIsLeviCivita hcov).bracket η₁ η₂) = mlieBracket I ⇑η₁ ⇑η₂ := rfl

/-- Embed a purely spatial Killing vector field on `S` into the spacetime Killing Lie algebra
`KillingField g cov` via `spatialLiftSection`. -/
def toKillingField : SpatialKillingField g cov →ₗ[ℝ] KillingField g cov where
  toFun η := ⟨spatialLiftSection η.toContMDiffSection, η.isKilling⟩
  map_add' _ _ := KillingField.ext (spatialLiftSection_add _ _)
  map_smul' _ _ := KillingField.ext (spatialLiftSection_smul _ _)

@[simp] theorem coe_toKillingField (η : SpatialKillingField g cov) :
    ⇑(toKillingField η) = spatialLift ⇑η := by rfl

theorem toKillingField_toContMDiffSection (η : SpatialKillingField g cov) :
    (toKillingField η).toContMDiffSection = spatialLiftSection η.toContMDiffSection := by rfl

theorem toKillingField_injective :
    Function.Injective (toKillingField : SpatialKillingField g cov →ₗ[ℝ] KillingField g cov) :=
  fun _ _ h ↦ DFunLike.coe_injective <| spatialLift_injective <|
    congrArg (fun ξ : KillingField g cov ↦ (ξ : Π p : ℝ × S, TangentSpace (𝓘(ℝ).prod I) p)) h

/-- Lie algebra homomorphism embedding `SpatialKillingField g cov` into `KillingField g cov` for a
Levi-Civita connection `cov`. -/
def toKillingFieldLieHom [FiniteDimensional ℝ E] (hcov : g.IsLeviCivitaConnection cov) :
    let _ := lieRingOfIsLeviCivita hcov
    let _ := lieAlgebraOfIsLeviCivita hcov
    let _ := KillingField.lieRingOfIsLeviCivita hcov
    let _ := KillingField.lieAlgebraOfIsLeviCivita hcov
    SpatialKillingField g cov →ₗ⁅ℝ⁆ KillingField g cov :=
  let _ := lieRingOfIsLeviCivita hcov
  let _ := lieAlgebraOfIsLeviCivita hcov
  let _ := KillingField.lieRingOfIsLeviCivita hcov
  let _ := KillingField.lieAlgebraOfIsLeviCivita hcov
  { toLinearMap := toKillingField
    map_lie' := fun {η₁ η₂} ↦ by
      ext p
      have h1 : ⇑((lieRingOfIsLeviCivita hcov).bracket η₁ η₂) = mlieBracket I ⇑η₁ ⇑η₂ :=
        coe_lie hcov η₁ η₂
      have h2 :
          ⇑((KillingField.lieRingOfIsLeviCivita hcov).bracket (toKillingField η₁)
            (toKillingField η₂)) =
          mlieBracket (𝓘(ℝ).prod I) (spatialLift ⇑η₁) (spatialLift ⇑η₂) :=
        KillingField.coe_lie hcov (toKillingField η₁) (toKillingField η₂)
      change spatialLift ⇑((lieRingOfIsLeviCivita hcov).bracket η₁ η₂) p =
        ⇑((KillingField.lieRingOfIsLeviCivita hcov).bracket (toKillingField η₁)
          (toKillingField η₂)) p
      rw [h1, h2, mlieBracket_spatialLift η₁.mdifferentiable η₂.mdifferentiable] }

@[simp] theorem toKillingFieldLieHom_apply [FiniteDimensional ℝ E]
    (hcov : g.IsLeviCivitaConnection cov) (η : SpatialKillingField g cov) :
    let _ := lieRingOfIsLeviCivita hcov
    let _ := lieAlgebraOfIsLeviCivita hcov
    let _ := KillingField.lieRingOfIsLeviCivita hcov
    let _ := KillingField.lieAlgebraOfIsLeviCivita hcov
    (toKillingFieldLieHom hcov η : KillingField g cov) = toKillingField η := by rfl

theorem toKillingFieldLieHom_injective [FiniteDimensional ℝ E]
    (hcov : g.IsLeviCivitaConnection cov) :
    let _ := lieRingOfIsLeviCivita hcov
    let _ := lieAlgebraOfIsLeviCivita hcov
    let _ := KillingField.lieRingOfIsLeviCivita hcov
    let _ := KillingField.lieAlgebraOfIsLeviCivita hcov
    Function.Injective (toKillingFieldLieHom hcov :
      SpatialKillingField g cov → KillingField g cov) :=
  toKillingField_injective

variable (g cov) in
/-- Evaluation at a basepoint `x₀ : S` as an `ℝ`-linear map
`SpatialKillingField g cov →ₗ[ℝ] T_{x₀} S`. -/
def evalAt (x₀ : S) : SpatialKillingField g cov →ₗ[ℝ] TangentSpace I x₀ where
  toFun η := η x₀; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] theorem evalAt_apply (x₀ : S) (η : SpatialKillingField g cov) :
    evalAt g cov x₀ η = η x₀ := by rfl

end SpatialKillingField

private def spatialKillingCombMap
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S)}
    {cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
      (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)}
    (A : SpatialKillingAlgebra g cov) :
    (Fin 3 → ℝ) →ₗ[ℝ] SpatialKillingField g cov where
  toFun c := ∑ a : Fin 3, c a • ⟨A.ξ a, A.isKilling a⟩
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

private lemma spatialKillingCombMap_injective [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S)}
    {cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
      (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)}
    (A : SpatialKillingAlgebra g cov) :
    Function.Injective (spatialKillingCombMap A) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc; rw [LinearMap.mem_ker] at hc
  have hsec : (∑ a : Fin 3, c a • A.ξ a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) = 0 := by
    ext x; have hx := congrArg (fun η : SpatialKillingField g cov ↦ η x) hc
    change (∑ a : Fin 3, c a • (⟨A.ξ a, A.isKilling a⟩ : SpatialKillingField g cov)) x =
      (0 : SpatialKillingField g cov) x at hx
    rw [SpatialKillingField.coe_sum_apply] at hx
    rw [coe_contMDiffSection_sum_apply]
    have hξx : ∀ a : Fin 3, (⟨A.ξ a, A.isKilling a⟩ : SpatialKillingField g cov) x = A.ξ a x :=
      fun _ ↦ rfl
    simpa only [SpatialKillingField.coe_smul, Pi.smul_apply, hξx, SpatialKillingField.coe_zero,
      ContMDiffSection.coe_smul, ContMDiffSection.coe_zero] using hx
  exact funext (Fintype.linearIndependent_iff.1 A.linearIndependent_sections c hsec)

/-- A spacetime `(ℝ × S, g)` is a **Bianchi spacetime** (or **Bianchi model**, Section 4.2,
Definition 4.5 `\label{def:bianchi-models}`) with respect to `cov` if it admits a
three-dimensional transitive spatial Killing algebra `A` and every purely spatial Killing vector
field of `g` is a constant `ℝ`-linear combination of `A.ξ`. -/
def IsBianchiSpacetime
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S))
    (cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
      (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)) : Prop :=
  ∃ A : SpatialKillingAlgebra g cov,
    ∀ η : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯,
      g.IsKillingField cov (spatialLiftSection η) →
        ∃ c : Fin 3 → ℝ, η = ∑ a : Fin 3, c a • A.ξ a

theorem isBianchiSpacetime_iff
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S))
    (cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
      (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)) :
    IsBianchiSpacetime g cov ↔
      ∃ A : SpatialKillingAlgebra g cov,
        ∀ η : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯,
          g.IsKillingField cov (spatialLiftSection η) →
            ∃ c : Fin 3 → ℝ, η = ∑ a : Fin 3, c a • A.ξ a := Iff.rfl

theorem IsBianchiSpacetime.isSpatiallyHomogeneous
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S)}
    {cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
      (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)}
    (hB : IsBianchiSpacetime g cov) : IsSpatiallyHomogeneous g cov :=
  let ⟨A, _⟩ := hB; ⟨A⟩

/-- **Bianchi model characterization via total Killing algebra dimension (Definition 4.5)**: if
`(ℝ × S, g)` admits a 3-dimensional transitive spatial Killing algebra `A` and its full Killing
Lie algebra `KillingField g cov` has dimension at most `3`, then
`Module.finrank ℝ (KillingField g cov) = 3` and `(ℝ × S, g)` is a Bianchi spacetime. -/
theorem isBianchiSpacetime_of_finrank_killingField_le_three [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S)}
    {cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
      (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)}
    (A : SpatialKillingAlgebra g cov) [Module.Finite ℝ (KillingField g cov)]
    (hdim : Module.finrank ℝ (KillingField g cov) ≤ 3) :
    IsBianchiSpacetime g cov ∧ Module.finrank ℝ (KillingField g cov) = 3 := by
  let f : (Fin 3 → ℝ) →ₗ[ℝ] KillingField g cov :=
    SpatialKillingField.toKillingField.comp (spatialKillingCombMap A)
  have hinj : Function.Injective f :=
    SpatialKillingField.toKillingField_injective.comp (spatialKillingCombMap_injective A)
  have h3 : Module.finrank ℝ (LinearMap.range f) = 3 := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_fin_fun]
  have hle : 3 ≤ Module.finrank ℝ (KillingField g cov) := by
    rw [← h3]; exact Submodule.finrank_le (LinearMap.range f)
  have heq3 : Module.finrank ℝ (KillingField g cov) = 3 := le_antisymm hdim hle
  have htop : LinearMap.range f = ⊤ := Submodule.eq_top_of_finrank_eq (h3.trans heq3.symm)
  refine ⟨⟨A, fun η hη ↦ ?_⟩, heq3⟩
  have hmem : (⟨spatialLiftSection η, hη⟩ : KillingField g cov) ∈ LinearMap.range f := by
    rw [htop]; trivial
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c, ?_⟩
  have hsec : (spatialKillingCombMap A c).toContMDiffSection = η := by
    apply DFunLike.coe_injective
    apply spatialLift_injective
    change ⇑(SpatialKillingField.toKillingField (spatialKillingCombMap A c)) =
      ⇑(⟨spatialLiftSection η, hη⟩ : KillingField g cov)
    exact congrArg
      (fun K : KillingField g cov ↦ (K : Π p : ℝ × S, TangentSpace (𝓘(ℝ).prod I) p)) hc
  ext x
  have hx := congrArg (fun s : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯ ↦ s x) hsec
  rw [coe_contMDiffSection_sum_apply]
  change (∑ a : Fin 3, c a • (⟨A.ξ a, A.isKilling a⟩ : SpatialKillingField g cov)) x = η x at hx
  rw [SpatialKillingField.coe_sum_apply] at hx
  have hξx : ∀ a : Fin 3, (⟨A.ξ a, A.isKilling a⟩ : SpatialKillingField g cov) x = A.ξ a x :=
    fun _ ↦ rfl
  simpa only [SpatialKillingField.coe_smul, Pi.smul_apply, hξx,
    ContMDiffSection.coe_smul] using hx.symm

namespace IsBianchiSpacetime

variable {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S)}
  {cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
    (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p)}

/-- **Complete anisotropy of Bianchi spacetimes.** -/
theorem eq_zero_of_apply_eq_zero [FiniteDimensional ℝ E] (hB : IsBianchiSpacetime g cov)
    (η : SpatialKillingField g cov) {x₀ : S} (hx₀ : η x₀ = 0) : η = 0 := by
  obtain ⟨A, hspan⟩ := hB
  obtain ⟨c, hc⟩ := hspan η.toContMDiffSection η.isKilling
  have hsum : ∑ a : Fin 3, c a • A.ξ a x₀ = 0 := by
    have hval := congrArg (fun s : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯ ↦ s x₀) hc
    rw [coe_contMDiffSection_sum_apply] at hval
    have hval' : (∑ a : Fin 3, c a • A.ξ a x₀) = η.toContMDiffSection x₀ := by
      simpa only [ContMDiffSection.coe_smul, Pi.smul_apply] using hval.symm
    exact hval'.trans hx₀
  have hc0 : c = 0 := funext (Fintype.linearIndependent_iff.1 (A.linearIndependent_at x₀) c hsum)
  refine SpatialKillingField.ext_apply fun x ↦ ?_
  have hval := congrArg (fun s : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯ ↦ s x) hc
  rw [coe_contMDiffSection_sum_apply] at hval
  change η.toContMDiffSection x = (0 : SpatialKillingField g cov) x
  rw [hval, hc0, SpatialKillingField.coe_zero, Pi.zero_apply]; simp

/-- **Trivial infinitesimal spatial isotropy (`q = 0`).** -/
theorem ker_evalAt_eq_bot [FiniteDimensional ℝ E] (hB : IsBianchiSpacetime g cov) (x₀ : S) :
    LinearMap.ker (SpatialKillingField.evalAt g cov x₀) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro η hη
  rw [LinearMap.mem_ker, SpatialKillingField.evalAt_apply] at hη
  exact hB.eq_zero_of_apply_eq_zero η hη

theorem finrank_ker_evalAt_eq_zero [FiniteDimensional ℝ E] (hB : IsBianchiSpacetime g cov)
    (x₀ : S) : Module.finrank ℝ (LinearMap.ker (SpatialKillingField.evalAt g cov x₀)) = 0 := by
  rw [hB.ker_evalAt_eq_bot x₀, finrank_bot]

/-- The real vector space of purely spatial Killing fields of a Bianchi spacetime has dimension
`3`. -/
theorem finrank_spatialKillingField_eq_three [FiniteDimensional ℝ E]
    (hB : IsBianchiSpacetime g cov) : Module.finrank ℝ (SpatialKillingField g cov) = 3 := by
  obtain ⟨A, hspan⟩ := hB
  let f := spatialKillingCombMap A
  have hinj : Function.Injective f := spatialKillingCombMap_injective A
  have hsurj : Function.Surjective f := by
    intro η; obtain ⟨c, hc⟩ := hspan η.toContMDiffSection η.isKilling
    refine ⟨c, SpatialKillingField.ext_apply fun x ↦ ?_⟩
    have hx := congrArg (fun s : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯ ↦ s x) hc
    rw [coe_contMDiffSection_sum_apply] at hx
    change (∑ a : Fin 3, c a • (⟨A.ξ a, A.isKilling a⟩ : SpatialKillingField g cov)) x =
      η.toContMDiffSection x
    rw [SpatialKillingField.coe_sum_apply]
    have hξx : ∀ a : Fin 3, (⟨A.ξ a, A.isKilling a⟩ : SpatialKillingField g cov) x = A.ξ a x :=
      fun _ ↦ rfl
    simpa only [SpatialKillingField.coe_smul, Pi.smul_apply, hξx,
      ContMDiffSection.coe_smul] using hx.symm
  rw [← (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq, finrank_fin_fun]

/-- **Orbit--stabilizer dimension relation for Bianchi spacetimes**
(`r = q + s` with `3 = 0 + 3`). -/
theorem orbit_stabilizer_dim_eq [FiniteDimensional ℝ E]
    (hB : IsBianchiSpacetime g cov) (x₀ : S) :
    Module.finrank ℝ (SpatialKillingField g cov) =
      Module.finrank ℝ (LinearMap.ker (SpatialKillingField.evalAt g cov x₀)) +
        Module.finrank ℝ (TangentSpace I x₀) := by
  rw [hB.finrank_spatialKillingField_eq_three, hB.finrank_ker_evalAt_eq_zero x₀,
    finrank_tangentSpace (I := I) x₀]
  obtain ⟨A, _⟩ := hB
  rw [A.dim_spatial, zero_add]

/-- **Global spatial frame of a Bianchi spacetime.** -/
theorem exists_spatialFrame [FiniteDimensional ℝ E] (hB : IsBianchiSpacetime g cov) :
    ∃ (ξ : Fin 3 → Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
      (F : Π x : S, Module.Basis (Fin 3) ℝ (TangentSpace I x)),
      (∀ a : Fin 3, g.IsKillingField cov (spatialLiftSection (ξ a))) ∧
      (∀ (x : S) (a : Fin 3), F x a = ξ a x) := by
  obtain ⟨A, _⟩ := hB; exact ⟨A.ξ, A.spatialFrame, A.isKilling, A.spatialFrame_apply⟩

end IsBianchiSpacetime

end SpatialHomogeneityAndBianchi

/-! ### 3. Bianchi--Behr Type Classification of Bianchi Spacetimes -/

section BianchiTypeSpacetimes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod I) (M := ℝ × S))
  (cov : CovariantDerivative (𝓘(ℝ).prod I) (ℝ × E)
    (fun p : ℝ × S ↦ TangentSpace (𝓘(ℝ).prod I) p))

/-- A spacetime `(ℝ × S, g)` is of **Bianchi type `T`** (Section 4.2, Table 2
`\label{tab:bianchis}`, Definition 4.8) if it is a Bianchi spacetime whose spatial Killing Lie
algebra `SpatialKillingField g cov` (with respect to the Levi-Civita connection `hcov`) is
isomorphic as a real Lie algebra to `BianchiAlgebra T`. -/
def IsBianchiTypeSpacetime (hcov : g.IsLeviCivitaConnection cov) (T : BianchiType) : Prop :=
  let _ := SpatialKillingField.lieRingOfIsLeviCivita hcov
  let _ := SpatialKillingField.lieAlgebraOfIsLeviCivita hcov
  IsBianchiSpacetime g cov ∧ Nonempty (SpatialKillingField g cov ≃ₗ⁅ℝ⁆ BianchiAlgebra T)

theorem isBianchiTypeSpacetime_iff (hcov : g.IsLeviCivitaConnection cov) (T : BianchiType) :
    IsBianchiTypeSpacetime g cov hcov T ↔
      (let _ := SpatialKillingField.lieRingOfIsLeviCivita hcov
       let _ := SpatialKillingField.lieAlgebraOfIsLeviCivita hcov
       IsBianchiSpacetime g cov ∧ Nonempty (SpatialKillingField g cov ≃ₗ⁅ℝ⁆ BianchiAlgebra T)) :=
  Iff.rfl

/-- **Bianchi--Behr classification theorem for Bianchi spacetimes**: every Bianchi spacetime
`(ℝ × S, g)` belongs to a unique Bianchi--Behr type `T : BianchiType` (Table 2
`\label{tab:bianchis}`). -/
theorem existsUnique_bianchiType_of_isBianchiSpacetime
    (hcov : g.IsLeviCivitaConnection cov) (hB : IsBianchiSpacetime g cov) :
    ∃! T : BianchiType, IsBianchiTypeSpacetime g cov hcov T := by
  let _ := SpatialKillingField.lieRingOfIsLeviCivita hcov
  let _ := SpatialKillingField.lieAlgebraOfIsLeviCivita hcov
  have : Module.Finite ℝ (SpatialKillingField g cov) :=
    Module.finite_of_finrank_pos (by rw [hB.finrank_spatialKillingField_eq_three]; norm_num)
  obtain ⟨T, hT, huniq⟩ := existsUnique_bianchiType_lieEquiv
    (SpatialKillingField g cov) hB.finrank_spatialKillingField_eq_three
  exact ⟨T, ⟨hB, hT⟩, fun T' ⟨_, hT'⟩ ↦ huniq T' hT'⟩

/-- Explicit equivalence witnessing that a `BianchiType` basis of `SpatialKillingAlgebra` satisfies
the Bianchi--Behr commutation relations (Section 4.2, Eq. `\label{eq:struc-constants}`). -/
theorem isBianchiTypeSpacetime_of_commutator
    (hcov : g.IsLeviCivitaConnection cov) (hB : IsBianchiSpacetime g cov) (T : BianchiType)
    (e : Fin 3 → SpatialKillingField g cov) (hli : LinearIndependent ℝ e)
    (h01 : (SpatialKillingField.lieRingOfIsLeviCivita hcov).bracket (e 0) (e 1) =
      T.params.n₃ • e 2 - T.params.a • e 1)
    (h12 : (SpatialKillingField.lieRingOfIsLeviCivita hcov).bracket (e 1) (e 2) =
      T.params.n₁ • e 0)
    (h20 : (SpatialKillingField.lieRingOfIsLeviCivita hcov).bracket (e 2) (e 0) =
      T.params.n₂ • e 1 + T.params.a • e 2) :
    IsBianchiTypeSpacetime g cov hcov T := by
  let _ := SpatialKillingField.lieRingOfIsLeviCivita hcov
  let _ := SpatialKillingField.lieAlgebraOfIsLeviCivita hcov
  have hdim := hB.finrank_spatialKillingField_eq_three
  have : Module.Finite ℝ (SpatialKillingField g cov) :=
    Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  let b := Module.Basis.mk hli (by
    apply (Submodule.eq_top_of_finrank_eq _).ge
    rw [finrank_span_eq_card hli, Fintype.card_fin, hdim])
  have hb0 : b 0 = e 0 := by simp [b]
  have hb1 : b 1 = e 1 := by simp [b]
  have hb2 : b 2 = e 2 := by simp [b]
  refine ⟨hB, ⟨{
    toFun := fun x ↦ ⟨b.repr x 0, b.repr x 1, b.repr x 2⟩
    invFun := fun y ↦ y.x₁ • e 0 + y.x₂ • e 1 + y.x₃ • e 2
    left_inv := fun x ↦ by
      have hs := b.sum_repr x; rw [Fin.sum_univ_three] at hs; simpa [b] using hs
    right_inv := fun y ↦ by rw [← hb0, ← hb1, ← hb2]; ext <;> simp
    map_add' := fun x y ↦ by ext <;> simp
    map_smul' := fun r x ↦ by ext <;> simp
    map_lie' := fun {x y} ↦ by
      have hx := b.sum_repr x; have hy := b.sum_repr y
      rw [Fin.sum_univ_three, hb0, hb1, hb2] at hx hy
      have h10 : ⁅e 1, e 0⁆ = -⁅e 0, e 1⁆ := (lie_skew (e 1) (e 0)).symm
      have h21 : ⁅e 2, e 1⁆ = -⁅e 1, e 2⁆ := (lie_skew (e 2) (e 1)).symm
      have h02 : ⁅e 0, e 2⁆ = -⁅e 2, e 0⁆ := (lie_skew (e 0) (e 2)).symm
      have hbr : ⁅x, y⁆ =
          (b.repr x 0 * b.repr y 1 - b.repr x 1 * b.repr y 0) • ⁅e 0, e 1⁆ +
          (b.repr x 1 * b.repr y 2 - b.repr x 2 * b.repr y 1) • ⁅e 1, e 2⁆ +
          (b.repr x 2 * b.repr y 0 - b.repr x 0 * b.repr y 2) • ⁅e 2, e 0⁆ := by
        conv_lhs => rw [← hx, ← hy]
        simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h10, h21, h02]
        module
      have h01' : ⁅e 0, e 1⁆ = T.params.n₃ • e 2 - T.params.a • e 1 := h01
      have h12' : ⁅e 1, e 2⁆ = T.params.n₁ • e 0 := h12
      have h20' : ⁅e 2, e 0⁆ = T.params.n₂ • e 1 + T.params.a • e 2 := h20
      rw [hbr, h01', h12', h20', ← hb0, ← hb1, ← hb2]
      ext <;> (simp [BianchiLie.lie_x₁, BianchiLie.lie_x₂, BianchiLie.lie_x₃]; ring) }⟩⟩

end BianchiTypeSpacetimes

/-! ### 4. Non-Degenerate Spacetime Witnesses -/

section Witnesses

/-- Bilinear form `-dt² + ∑ i, w_i(t) dx_i²` on `ℝ × (Fin 3 → ℝ)` as a continuous bilinear map. -/
def diagTimeBilinCLM (w : Fin 3 → ℝ → ℝ) (p : ℝ × (Fin 3 → ℝ)) :
    (ℝ × (Fin 3 → ℝ)) →L[ℝ] (ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  -((ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).smulRight
      (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ))) +
    ∑ i : Fin 3, w i p.1 •
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))).smulRight
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))))

@[simp] theorem diagTimeBilinCLM_apply (w : Fin 3 → ℝ → ℝ) (p u v : ℝ × (Fin 3 → ℝ)) :
    diagTimeBilinCLM w p u v = -u.1 * v.1 + ∑ i : Fin 3, w i p.1 * u.2 i * v.2 i := by
  unfold diagTimeBilinCLM
  simp only [add_apply, neg_apply, sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  dsimp; refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Tangent-bundle bilinear form `-dt² + ∑ i, w_i(t) dx_i²` on `ℝ × (Fin 3 → ℝ)`. -/
def diagTimeBilin (w : Fin 3 → ℝ → ℝ) (p : ℝ × (Fin 3 → ℝ)) :
    TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) p →L[ℝ]
      TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) p →L[ℝ] ℝ :=
  diagTimeBilinCLM w p

/-- Diagonal time-dependent Lorentzian metric `-dt² + ∑ i, w_i(t) dx_i²` on `ℝ × (Fin 3 → ℝ)`. -/
def diagTimeMetric (w : Fin 3 → ℝ → ℝ)
    (hw_smooth : ∀ i : Fin 3, ContDiff ℝ ∞ (w i)) (hw_ne : ∀ (i : Fin 3) (t : ℝ), w i t ≠ 0) :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) (M := ℝ × (Fin 3 → ℝ)) where
  toContMDiffSection :=
    ⟨diagTimeBilin w, fun p₀ ↦ by
      let _ : NormedAddCommGroup ((ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ) := inferInstance
      let _ : NormedSpace ℝ ((ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ) := inferInstance
      let _ : NormedAddCommGroup ((ℝ × (Fin 3 → ℝ)) →L[ℝ] (ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ) :=
        inferInstance
      let _ : NormedSpace ℝ ((ℝ × (Fin 3 → ℝ)) →L[ℝ] (ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ) := inferInstance
      rw [contMDiffAt_section_iff]
      have hcd : ContDiff ℝ ∞ (diagTimeBilinCLM w) := by
        have heq : diagTimeBilinCLM w = fun p : ℝ × (Fin 3 → ℝ) ↦
            -((ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).smulRight
                (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ))) +
              ∑ i : Fin 3, w i p.1 •
                (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
                    (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))).smulRight
                  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
                    (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)))) := rfl
        rw [heq]
        exact ContDiff.add contDiff_const (ContDiff.sum fun i _ ↦
          ((hw_smooth i).comp contDiff_fst).smul contDiff_const)
      have hcd_md : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ))
          𝓘(ℝ, (ℝ × (Fin 3 → ℝ)) →L[ℝ] (ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ) ∞
          (diagTimeBilinCLM w) := by
        rw [contMDiff_iff]
        exact ⟨hcd.continuous, fun x y ↦ hcd.contDiffOn.congr fun z _ ↦ by simp⟩
      refine (hcd_md.contMDiffAt (x := p₀)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ ?_)
      apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v
      let e := trivializationAt (ℝ × (Fin 3 → ℝ))
        (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ))) p₀
      let e' := trivializationAt ((ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ)
        (fun x ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) x →L[ℝ] ℝ) p₀
      simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
        ContinuousLinearMap.comp_apply]
      change ((e'.continuousLinearMapAt ℝ p) ((diagTimeBilin w p) (e.symmL ℝ p u))) v =
        diagTimeBilinCLM w p u v
      rw [Trivialization.continuousLinearMapAt_apply,
        Trivialization.coe_linearMapAt_of_mem _ (by simp [e'])]
      dsimp only; rw [hom_trivializationAt_apply]
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
        ContinuousLinearMap.id_apply]
      have hsymm_pt (z : ℝ × (Fin 3 → ℝ)) :
          (trivializationAt (ℝ × (Fin 3 → ℝ))
            (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ))) p₀).symmL ℝ p z =
            (z : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) p) := by
        have h1 := tangentSpaceProdEquiv_symmL_trivializationAt
          (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, Fin 3 → ℝ)) (p := p₀) (q := p) (by simp) z
        simp only [TangentBundle.symmL_model_space] at h1
        exact (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, Fin 3 → ℝ)) p).injective
          (h1.trans (tangentSpaceProdEquiv_apply _ _).symm)
      dsimp only [e]; rw [hsymm_pt u, hsymm_pt v]; rfl⟩
  symm p := ⟨fun u v ↦ by
    let u' : ℝ × (Fin 3 → ℝ) := u; let v' : ℝ × (Fin 3 → ℝ) := v
    change diagTimeBilinCLM w p u' v' = diagTimeBilinCLM w p v' u'
    simp only [diagTimeBilinCLM_apply]
    refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i _ ↦ by ring)⟩
  nondegenerate p := by
    have hleft : ∀ u : ℝ × (Fin 3 → ℝ),
        (∀ v : ℝ × (Fin 3 → ℝ), diagTimeBilinCLM w p u v = 0) → u = 0 := fun u hu ↦ by
      refine Prod.ext ?_ (funext fun i ↦ ?_)
      · have h0 := hu (1, 0); rw [diagTimeBilinCLM_apply] at h0
        dsimp at h0
        simp only [mul_zero, Finset.sum_const_zero, add_zero, mul_one, neg_eq_zero] at h0
        exact h0
      · have hi := hu (0, Pi.single i (1 : ℝ)); rw [diagTimeBilinCLM_apply] at hi
        simp only [mul_zero, zero_add, sum_mul_single (fun k ↦ w k p.1 * u.2 k) i] at hi
        exact (mul_eq_zero.mp hi).resolve_left (hw_ne i p.1)
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · let u' : ℝ × (Fin 3 → ℝ) := u; exact hleft u' fun v ↦ hu v
    · let v' : ℝ × (Fin 3 → ℝ) := v; refine hleft v' fun u ↦ ?_
      have h := hv u; let u' : ℝ × (Fin 3 → ℝ) := u
      change diagTimeBilinCLM w p u' v' = 0 at h; change diagTimeBilinCLM w p v' u' = 0
      simp only [diagTimeBilinCLM_apply] at h ⊢; convert h using 1
      refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i _ ↦ by ring)

private lemma diagTimeMetric_apply (w : Fin 3 → ℝ → ℝ)
    (hw_smooth : ∀ i : Fin 3, ContDiff ℝ ∞ (w i)) (hw_ne : ∀ (i : Fin 3) (t : ℝ), w i t ≠ 0)
    (p u v : ℝ × (Fin 3 → ℝ)) :
    diagTimeMetric w hw_smooth hw_ne p u v =
      -u.1 * v.1 + ∑ i : Fin 3, w i p.1 * u.2 i * v.2 i := by
  dsimp only [diagTimeMetric, diagTimeBilin]; exact diagTimeBilinCLM_apply w p u v

private lemma lieDerivMetric_diagTimeMetric (w : Fin 3 → ℝ → ℝ)
    (hw_smooth : ∀ i : Fin 3, ContDiff ℝ ∞ (w i)) (hw_ne : ∀ (i : Fin 3) (t : ℝ), w i t ≠ 0)
    (η : Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ)⟯)
    (p u v : ℝ × (Fin 3 → ℝ)) :
    (diagTimeMetric w hw_smooth hw_ne).lieDerivMetric
        (diagTimeMetric w hw_smooth hw_ne).leviCivitaConnection (spatialLiftSection η) p u v =
      ∑ i : Fin 3, w i p.1 *
        ((fderiv ℝ (fun y ↦ η y) p.2 u.2) i * v.2 i +
          u.2 i * (fderiv ℝ (fun y ↦ η y) p.2 v.2) i) := by
  have hcov := (diagTimeMetric w hw_smooth hw_ne).isLeviCivitaConnection_leviCivitaConnection
  let U : Π q : ℝ × (Fin 3 → ℝ), TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) q :=
    TauCeti.Manifold.prodVectorField (fun _ : ℝ ↦ u.1) (fun _ : Fin 3 → ℝ ↦ u.2)
  let V : Π q : ℝ × (Fin 3 → ℝ), TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) q :=
    TauCeti.Manifold.prodVectorField (fun _ : ℝ ↦ v.1) (fun _ : Fin 3 → ℝ ↦ v.2)
  have hU_cd : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ))
      (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)).tangent ∞
      (fun q ↦ TotalSpace.mk' (ℝ × (Fin 3 → ℝ)) q (U q)) p :=
    TauCeti.Manifold.contMDiff_prodVectorField
      ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const)
      ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const) p
  have hV_cd : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ))
      (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)).tangent ∞
      (fun q ↦ TotalSpace.mk' (ℝ × (Fin 3 → ℝ)) q (V q)) p :=
    TauCeti.Manifold.contMDiff_prodVectorField
      ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const)
      ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const) p
  have hU := hU_cd.mdifferentiableAt (by simp)
  have hV := hV_cd.mdifferentiableAt (by simp)
  have hUp : U p = u := Prod.ext
    (TauCeti.Manifold.prodVectorField_fst _ _ p) (TauCeti.Manifold.prodVectorField_snd _ _ p)
  have hVp : V p = v := Prod.ext
    (TauCeti.Manifold.prodVectorField_fst _ _ p) (TauCeti.Manifold.prodVectorField_snd _ _ p)
  rw [← hUp, ← hVp,
    hcov.lieDerivMetric_eq_mvfderiv ((spatialLiftSection η).mdifferentiable p) hU hV]
  have hconst_deriv : mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ))
      (fun q ↦ diagTimeMetric w hw_smooth hw_ne q (U q) (V q)) p (spatialLiftSection η p) = 0 := by
    have hmap : (fun q : ℝ × (Fin 3 → ℝ) ↦ diagTimeMetric w hw_smooth hw_ne q (U q) (V q)) =
        (fun t : ℝ ↦ -u.1 * v.1 + ∑ i : Fin 3, w i t * u.2 i * v.2 i) ∘ Prod.fst :=
      funext fun q ↦ by
        have hUq : U q = u := Prod.ext
          (TauCeti.Manifold.prodVectorField_fst _ _ q) (TauCeti.Manifold.prodVectorField_snd _ _ q)
        have hVq : V q = v := Prod.ext
          (TauCeti.Manifold.prodVectorField_fst _ _ q) (TauCeti.Manifold.prodVectorField_snd _ _ q)
        rw [hUq, hVq]; exact diagTimeMetric_apply w hw_smooth hw_ne q u v
    rw [hmap]
    have hg_diff : DifferentiableAt ℝ
        (fun t : ℝ ↦ -u.1 * v.1 + ∑ i : Fin 3, w i t * u.2 i * v.2 i) p.1 := by
      refine (differentiableAt_const _).add (DifferentiableAt.fun_sum fun i _ ↦ ?_)
      have hwi : ContDiffAt ℝ ∞ (w i) p.1 := (hw_smooth i).contDiffAt
      exact ((hwi.differentiableAt (by simp)).mul_const _).mul_const _
    have hcomp := mfderiv_comp_apply p hg_diff.mdifferentiableAt mdifferentiableAt_fst
      (spatialLiftSection η p)
    change (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) 𝓘(ℝ) _ p) (spatialLiftSection η p) = 0
    rw [hcomp, (hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, Fin 3 → ℝ)) p).mfderiv]
    exact (congrArg _
      (TauCeti.Manifold.prodVectorField_fst (0 : Π _ : ℝ, TangentSpace 𝓘(ℝ, ℝ) _) η p)).trans
      (map_zero _)
  have h0 : MDiff (T% (0 : Π x : ℝ, TangentSpace 𝓘(ℝ) x)) :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ))).mdifferentiable one_ne_zero
  have hconst_md : ∀ z : Fin 3 → ℝ,
      MDifferentiable 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent
        (fun x : Fin 3 → ℝ ↦ (⟨x, z⟩ : TangentBundle 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ))) := fun z ↦
    ((contMDiff_vectorSpace_iff_contDiff (E := Fin 3 → ℝ) (n := 1)
      (V := fun _ ↦ z)).2 contDiff_const).mdifferentiable one_ne_zero
  have hconst_t : ∀ r : ℝ,
      MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent
        (fun x : ℝ ↦ (⟨x, r⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := fun r ↦
    ((contMDiff_vectorSpace_iff_contDiff (E := ℝ) (n := 1)
      (V := fun _ ↦ r)).2 contDiff_const).mdifferentiable one_ne_zero
  have hbrU : mlieBracket (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) (⇑(spatialLiftSection η)) U p =
      ((0, -fderiv ℝ (fun y ↦ (η y : Fin 3 → ℝ)) p.2 u.2) : ℝ × (Fin 3 → ℝ)) := by
    rw [coe_spatialLiftSection, spatialLift, TauCeti.Manifold.mlieBracket_prodVectorField
      (h0 p.1) (hconst_t u.1 p.1) (η.mdifferentiable p.2) (hconst_md u.2 p.2)]
    refine Prod.ext ?_ ?_
    · rw [TauCeti.Manifold.prodVectorField_fst]
      change mlieBracket 𝓘(ℝ, ℝ) (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ u.1) p.1 = 0
      rw [mlieBracket_const_model_space]
    · rw [TauCeti.Manifold.prodVectorField_snd]
      change mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (fun y : Fin 3 → ℝ ↦ (η y : Fin 3 → ℝ))
          (fun _ ↦ u.2) p.2 = -fderiv ℝ (fun y ↦ (η y : Fin 3 → ℝ)) p.2 u.2
      rw [mlieBracket_const_right_model_space]
  have hbrV : mlieBracket (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) (⇑(spatialLiftSection η)) V p =
      ((0, -fderiv ℝ (fun y ↦ (η y : Fin 3 → ℝ)) p.2 v.2) : ℝ × (Fin 3 → ℝ)) := by
    rw [coe_spatialLiftSection, spatialLift, TauCeti.Manifold.mlieBracket_prodVectorField
      (h0 p.1) (hconst_t v.1 p.1) (η.mdifferentiable p.2) (hconst_md v.2 p.2)]
    refine Prod.ext ?_ ?_
    · rw [TauCeti.Manifold.prodVectorField_fst]
      change mlieBracket 𝓘(ℝ, ℝ) (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ v.1) p.1 = 0
      rw [mlieBracket_const_model_space]
    · rw [TauCeti.Manifold.prodVectorField_snd]
      change mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (fun y : Fin 3 → ℝ ↦ (η y : Fin 3 → ℝ))
          (fun _ ↦ v.2) p.2 = -fderiv ℝ (fun y ↦ (η y : Fin 3 → ℝ)) p.2 v.2
      rw [mlieBracket_const_right_model_space]
  rw [hconst_deriv, hbrU, hbrV, hUp, hVp, diagTimeMetric_apply, diagTimeMetric_apply]
  simp only [mul_zero, zero_mul, neg_zero, zero_add, Pi.neg_apply, mul_neg, neg_mul,
    sub_neg_eq_add, Finset.sum_neg_distrib]
  exact (Finset.sum_add_distrib.symm).trans (Finset.sum_congr rfl fun i _ ↦ by ring)

private lemma diagTimeMetric_isKilling_iff (w : Fin 3 → ℝ → ℝ)
    (hw_smooth : ∀ i : Fin 3, ContDiff ℝ ∞ (w i)) (hw_ne : ∀ (i : Fin 3) (t : ℝ), w i t ≠ 0)
    (η : Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ)⟯) :
    (diagTimeMetric w hw_smooth hw_ne).IsKillingField
        (diagTimeMetric w hw_smooth hw_ne).leviCivitaConnection (spatialLiftSection η) ↔
      ∀ (t : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3),
        w j t * (fderiv ℝ (fun y ↦ η y) x (Pi.single i 1)) j +
          w i t * (fderiv ℝ (fun y ↦ η y) x (Pi.single j 1)) i = 0 := by
  have hlie := lieDerivMetric_diagTimeMetric w hw_smooth hw_ne η
  rw [(diagTimeMetric w hw_smooth hw_ne).isKillingField_iff]
  refine ⟨fun hK t x i j ↦ ?_, fun hskew p ↦ ?_⟩
  · let u₀ : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) (t, x) := (0, Pi.single i 1)
    let v₀ : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) (t, x) := (0, Pi.single j 1)
    have h0 : (diagTimeMetric w hw_smooth hw_ne).lieDerivMetric
        (diagTimeMetric w hw_smooth hw_ne).leviCivitaConnection
        (spatialLiftSection η) (t, x) u₀ v₀ = 0 := by
      rw [hK (t, x), LinearMap.zero_apply, LinearMap.zero_apply]
    have hpt : (diagTimeMetric w hw_smooth hw_ne).lieDerivMetric
        (diagTimeMetric w hw_smooth hw_ne).leviCivitaConnection
        (spatialLiftSection η) (t, x) u₀ v₀ =
        (diagTimeMetric w hw_smooth hw_ne).lieDerivMetric
          (diagTimeMetric w hw_smooth hw_ne).leviCivitaConnection
          (spatialLiftSection η) (t, x) (0, Pi.single i 1) (0, Pi.single j 1) := rfl
    rw [hpt, hlie (t, x) (0, Pi.single i 1) (0, Pi.single j 1)] at h0
    simp only [mul_add, Finset.sum_add_distrib] at h0
    have h1' := sum_mul_single (fun k ↦ w k t * (fderiv ℝ (fun y ↦ η y) x (Pi.single i 1)) k) j
    have h2' := sum_mul_single (fun k ↦ w k t * (fderiv ℝ (fun y ↦ η y) x (Pi.single j 1)) k) i
    have h0' : (∑ k : Fin 3, w k t * (fderiv ℝ (fun y ↦ η y) x (Pi.single i 1)) k *
          (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k) +
        (∑ k : Fin 3, w k t * (fderiv ℝ (fun y ↦ η y) x (Pi.single j 1)) k *
          (Pi.single i (1 : ℝ) : Fin 3 → ℝ) k) = 0 := by
      convert h0 using 2 <;> exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1', h2'] at h0'; exact h0'
  · ext u v
    let u' : ℝ × (Fin 3 → ℝ) := u; let v' : ℝ × (Fin 3 → ℝ) := v
    have hpt : (diagTimeMetric w hw_smooth hw_ne).lieDerivMetric
        (diagTimeMetric w hw_smooth hw_ne).leviCivitaConnection
        (spatialLiftSection η) p u v =
        (diagTimeMetric w hw_smooth hw_ne).lieDerivMetric
          (diagTimeMetric w hw_smooth hw_ne).leviCivitaConnection
          (spatialLiftSection η) p u' v' := rfl
    rw [hpt, hlie p u' v', LinearMap.zero_apply, LinearMap.zero_apply]
    have hlin (z : Fin 3 → ℝ) (k : Fin 3) :
        (fderiv ℝ (fun y ↦ η y) p.2 z) k =
          ∑ i : Fin 3, z i * (fderiv ℝ (fun y ↦ η y) p.2 (Pi.single i 1)) k := by
      conv_lhs => rw [pi_eq_sum_single z, map_sum]
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦
        congrArg (fun w : Fin 3 → ℝ ↦ w k) (map_smul (fderiv ℝ (fun y ↦ η y) p.2) (z i) _)
    simp only [hlin u'.2, hlin v'.2, Fin.sum_univ_three]
    linear_combination (u'.2 0 * v'.2 0) * hskew p.1 p.2 0 0 +
      (u'.2 1 * v'.2 1) * hskew p.1 p.2 1 1 + (u'.2 2 * v'.2 2) * hskew p.1 p.2 2 2 +
      (u'.2 0 * v'.2 1 + u'.2 1 * v'.2 0) * hskew p.1 p.2 0 1 +
      (u'.2 0 * v'.2 2 + u'.2 2 * v'.2 0) * hskew p.1 p.2 0 2 +
      (u'.2 1 * v'.2 2 + u'.2 2 * v'.2 1) * hskew p.1 p.2 1 2

private def translationSpatialKillingAlgebra
    (g : ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) (M := ℝ × (Fin 3 → ℝ)))
    (hisK : ∀ a : Fin 3, g.IsKillingField g.leviCivitaConnection
      (spatialLiftSection ⟨coordVec a, contMDiff_coordVec a⟩)) :
    SpatialKillingAlgebra g g.leviCivitaConnection where
  nonempty := ⟨0⟩
  dim_spatial := finrank_fin_fun ℝ
  ξ := fun a ↦ ⟨coordVec a, contMDiff_coordVec a⟩
  isKilling := hisK
  span_eq_top := fun x ↦ by
    rw [Submodule.eq_top_iff']; intro v; let v' : Fin 3 → ℝ := v
    change v' ∈ Submodule.span ℝ (Set.range fun a : Fin 3 ↦ coordVec a x)
    have hmem : ∀ a : Fin 3, (Pi.single a (1 : ℝ) : Fin 3 → ℝ) ∈
        Submodule.span ℝ (Set.range fun a : Fin 3 ↦ coordVec a x) :=
      fun a ↦ Submodule.subset_span ⟨a, rfl⟩
    rw [pi_eq_sum_single v']
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ (v' a) (hmem a)
  structureConstants := 0
  lie_bracket := fun a b ↦ by
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]; exact mlieBracket_coordVec a b

/-- Smooth 4-dimensional Bianchi Type I Lorentzian metric
`ds² = -dt² + e^{2t} dx₀² + e^{4t} dx₁² + e^{6t} dx₂²` on `ℝ × (Fin 3 → ℝ)`. -/
def bianchiIMetric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) (M := ℝ × (Fin 3 → ℝ)) :=
  diagTimeMetric (fun i t ↦ Real.exp (2 * ((i : ℕ) + 1) * t))
    (fun _ ↦ Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    (fun _ _ ↦ (Real.exp_pos _).ne')

/-- **Non-vacuity witness for `IsBianchiSpacetime` (and `IsSpatiallyHomogeneous`).** -/
theorem bianchiISpacetime_witness :
    IsBianchiSpacetime bianchiIMetric bianchiIMetric.leviCivitaConnection := by
  have hisK : ∀ a : Fin 3,
      bianchiIMetric.IsKillingField bianchiIMetric.leviCivitaConnection
        (spatialLiftSection ⟨coordVec a, contMDiff_coordVec a⟩) := fun a ↦ by
    rw [bianchiIMetric, diagTimeMetric_isKilling_iff]; intro _ x _ _
    have hc : (fun y : Fin 3 → ℝ ↦ (⟨coordVec a, contMDiff_coordVec a⟩ :
        Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ)⟯) y) =
        fun _ ↦ Pi.single a (1 : ℝ) := rfl
    simp [hc]
  refine ⟨translationSpatialKillingAlgebra bianchiIMetric hisK, fun η hη ↦ ?_⟩
  rw [bianchiIMetric, diagTimeMetric_isKilling_iff] at hη
  have hderiv : ∀ x : Fin 3 → ℝ, fderiv ℝ (fun y ↦ η y) x = 0 := fun x ↦ by
    have hbasis : ∀ i j : Fin 3, (fderiv ℝ (fun y ↦ η y) x (Pi.single i 1)) j = 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij; have ht0 := hη 0 x i i
        simp only [mul_zero, Real.exp_zero, one_mul] at ht0; linarith
      · have ht0 := hη 0 x i j
        have ht1 := hη 1 x i j
        simp only [mul_zero, Real.exp_zero, one_mul, mul_one] at ht0 ht1
        have hba : (fderiv ℝ (fun y ↦ η y) x (Pi.single j 1)) i =
            -(fderiv ℝ (fun y ↦ η y) x (Pi.single i 1)) j := by linarith
        rw [hba] at ht1
        have hfactor : (Real.exp (2 * ((j : ℕ) + 1)) - Real.exp (2 * ((i : ℕ) + 1))) *
            (fderiv ℝ (fun y ↦ η y) x (Pi.single i 1)) j = 0 := by linarith
        have hexp_ne : Real.exp (2 * ((j : ℕ) + 1)) - Real.exp (2 * ((i : ℕ) + 1)) ≠ 0 := by
          intro hsub
          have harg : (2 : ℝ) * ((j : ℕ) + 1) = 2 * ((i : ℕ) + 1) :=
            Real.exp_injective (sub_eq_zero.mp hsub)
          exact hij (Fin.ext (by exact_mod_cast (by linarith : ((j : ℕ) : ℝ) = (i : ℕ)))).symm
        exact (mul_eq_zero.mp hfactor).resolve_left hexp_ne
    ext v j
    have hv := pi_eq_sum_single v; conv_lhs => rw [hv, map_sum]
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hm := congrArg (fun w : Fin 3 → ℝ ↦ w j)
      (map_smul (fderiv ℝ (fun y ↦ η y) x) (v i) (Pi.single i (1 : ℝ)))
    change (fderiv ℝ (fun y ↦ η y) x (v i • Pi.single i (1 : ℝ))) j = 0
    exact hm.trans (by simp [hbasis i j])
  have hconst : ∀ x : Fin 3 → ℝ, η x = η 0 := fun x ↦
    is_const_of_fderiv_eq_zero
      (fun y ↦ mdifferentiableAt_vectorSpace_iff_differentiableAt.1 (η.mdifferentiable y))
      hderiv x 0
  refine ⟨η 0, ?_⟩
  ext x; rw [hconst x, coe_contMDiffSection_sum_apply]
  have hrhs : (∑ a : Fin 3, η 0 a • (translationSpatialKillingAlgebra bianchiIMetric hisK).ξ a) x =
      η 0 := (pi_eq_sum_single (η 0)).symm
  exact hrhs.symm

/-- Verification that `bianchiIMetric` is specifically of Bianchi Type `I`
(Section 4.2, Definition 4.8). -/
theorem bianchiIMetric_isBianchiType_I :
    IsBianchiTypeSpacetime bianchiIMetric bianchiIMetric.leviCivitaConnection
      bianchiIMetric.isLeviCivitaConnection_leviCivitaConnection .I := by
  let hcov := bianchiIMetric.isLeviCivitaConnection_leviCivitaConnection
  let _ := SpatialKillingField.lieRingOfIsLeviCivita hcov
  let _ := SpatialKillingField.lieAlgebraOfIsLeviCivita hcov
  have hisK : ∀ a : Fin 3,
      bianchiIMetric.IsKillingField bianchiIMetric.leviCivitaConnection
        (spatialLiftSection ⟨coordVec a, contMDiff_coordVec a⟩) := fun a ↦ by
    rw [bianchiIMetric, diagTimeMetric_isKilling_iff]; intro _ x _ _
    have hc : (fun y : Fin 3 → ℝ ↦ (⟨coordVec a, contMDiff_coordVec a⟩ :
        Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ)⟯) y) =
        fun _ ↦ Pi.single a (1 : ℝ) := rfl
    simp [hc]
  let e : Fin 3 → SpatialKillingField bianchiIMetric bianchiIMetric.leviCivitaConnection :=
    fun a ↦ ⟨⟨coordVec a, contMDiff_coordVec a⟩, hisK a⟩
  have hli : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hv := congrArg (fun η : SpatialKillingField bianchiIMetric
        bianchiIMetric.leviCivitaConnection ↦ η 0 i) hc
    change (∑ a : Fin 3, c a • e a) 0 i = (0 : SpatialKillingField bianchiIMetric
      bianchiIMetric.leviCivitaConnection) 0 i at hv
    rw [SpatialKillingField.coe_sum_apply, Fin.sum_univ_three] at hv
    have hv' : (c 0 • (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) +
        c 1 • (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ) +
        c 2 • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) i = 0 := hv
    fin_cases i <;> simpa [Pi.single_apply] using hv'
  have hbr : ∀ a b : Fin 3, ⁅e a, e b⁆ = 0 := fun a b ↦ by
    ext x; change mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (coordVec a) (coordVec b) x = 0
    rw [mlieBracket_coordVec a b, Pi.zero_apply]
  exact isBianchiTypeSpacetime_of_commutator bianchiIMetric bianchiIMetric.leviCivitaConnection hcov
    bianchiISpacetime_witness .I e hli
    (by simp [hbr]) (by simp [hbr]) (by simp [hbr])

private lemma mfderiv_spatialTranslationDiffeomorph_apply' (v : Fin 3 → ℝ) (p : ℝ × (Fin 3 → ℝ))
    (u : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) p) :
    (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ))
      (spatialTranslationDiffeomorph v) p u : ℝ × (Fin 3 → ℝ)) = (u : ℝ × (Fin 3 → ℝ)) := by
  have hadd : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun y : Fin 3 → ℝ ↦ y + v) p.2
      (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) :=
    ((hasFDerivAt_id (𝕜 := ℝ) p.2).add_const v).hasMFDerivAt
  have hsnd := hadd.comp p (hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, Fin 3 → ℝ)) p)
  have hmk := ((hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, Fin 3 → ℝ)) p).prodMk hsnd).mfderiv
  exact congrFun (congrArg DFunLike.coe hmk) u

/-- Spatial translation `(t, x) ↦ (t, x + v)` as a self-isometry of `bianchiIMetric`. -/
def bianchiITranslationIsom (v : Fin 3 → ℝ) :
    PseudoRiemannianIsometry bianchiIMetric :=
  TauCeti.Manifold.PseudoRiemannianIsometry.mk (spatialTranslationDiffeomorph v) fun p u₁ u₂ ↦ by
    have hu₁ := mfderiv_spatialTranslationDiffeomorph_apply' v p u₁
    have hu₂ := mfderiv_spatialTranslationDiffeomorph_apply' v p u₂
    let a₁ : ℝ × (Fin 3 → ℝ) := mfderiv (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ))
      (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) (spatialTranslationDiffeomorph v) p u₁
    let a₂ : ℝ × (Fin 3 → ℝ) := mfderiv (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ))
      (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) (spatialTranslationDiffeomorph v) p u₂
    let b₁ : ℝ × (Fin 3 → ℝ) := u₁; let b₂ : ℝ × (Fin 3 → ℝ) := u₂
    change bianchiIMetric ((spatialTranslationDiffeomorph v) p) a₁ a₂ = bianchiIMetric p b₁ b₂
    rw [bianchiIMetric, diagTimeMetric_apply, diagTimeMetric_apply]
    dsimp only [a₁, a₂, b₁, b₂]; rw [hu₁, hu₂]; rfl

@[simp] theorem bianchiITranslationIsom_apply (v : Fin 3 → ℝ) (p : ℝ × (Fin 3 → ℝ)) :
    bianchiITranslationIsom v p = (p.1, p.2 + v) := by rfl

/-- Subgroup of spatial translations inside `PseudoRiemannianIsometry bianchiIMetric`. -/
def bianchiITranslationSubgroup : Subgroup (PseudoRiemannianIsometry bianchiIMetric) where
  carrier := Set.range bianchiITranslationIsom
  one_mem' := ⟨0, PseudoRiemannianIsometry.ext fun p ↦ by simp⟩
  mul_mem' := by
    rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    refine ⟨v + w, PseudoRiemannianIsometry.ext fun p ↦ ?_⟩
    rw [bianchiITranslationIsom_apply, PseudoRiemannianIsometry.mul_apply,
      bianchiITranslationIsom_apply, bianchiITranslationIsom_apply]
    exact Prod.ext rfl (funext fun i ↦ by dsimp; ring)
  inv_mem' := by
    rintro _ ⟨v, rfl⟩
    refine ⟨-v, PseudoRiemannianIsometry.ext fun p ↦ ?_⟩
    change (p.1, p.2 + -v) = (spatialTranslationDiffeomorph v).symm p
    exact Prod.ext rfl (sub_eq_add_neg p.2 v).symm

@[simp] theorem mem_bianchiITranslationSubgroup_iff
    {φ : PseudoRiemannianIsometry bianchiIMetric} :
    φ ∈ bianchiITranslationSubgroup ↔ ∃ v : Fin 3 → ℝ, bianchiITranslationIsom v = φ :=
  Iff.rfl

/-- `bianchiITranslationSubgroup` acts simply transitively on every spatial slice
`{t} ×ˢ Set.univ` of `bianchiIMetric` (global transitivity witness for Definition 4.4). -/
theorem actsSimplyTransitivelyOn_bianchiIMetric (t : ℝ) :
    ActsSimplyTransitivelyOn bianchiITranslationSubgroup ({t} ×ˢ Set.univ) := by
  rw [actsSimplyTransitivelyOn_iff]
  refine ⟨fun φ hφ s ⟨hs1, _⟩ ↦ ?_, fun ⟨t₁, x₁⟩ ⟨ht₁, _⟩ ⟨t₂, x₂⟩ ⟨ht₂, _⟩ ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := mem_bianchiITranslationSubgroup_iff.1 hφ; exact ⟨hs1, trivial⟩
  · rw [Set.mem_singleton_iff] at ht₁ ht₂
    refine ⟨⟨bianchiITranslationIsom (x₂ - x₁), ⟨x₂ - x₁, rfl⟩⟩,
      Prod.ext (ht₁.trans ht₂.symm) (add_sub_cancel x₁ x₂), fun ψ hψ ↦ ?_⟩
    obtain ⟨v, hv⟩ := mem_bianchiITranslationSubgroup_iff.1 ψ.2
    have hp : (bianchiITranslationIsom v) (t₁, x₁) = (t₂, x₂) := by simpa [hv] using hψ
    have hvx : v = x₂ - x₁ := eq_sub_of_add_eq' (by simpa using congrArg Prod.snd hp)
    ext1; exact hv.symm.trans (by rw [hvx])

/-- Smooth 4-dimensional Minkowski metric `ds² = -dt² + dx₀² + dx₁² + dx₂²` on `ℝ × (Fin 3 → ℝ)`. -/
def minkowski4Metric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) (M := ℝ × (Fin 3 → ℝ)) :=
  diagTimeMetric (fun _ _ ↦ 1) (fun _ ↦ contDiff_const) (fun _ _ ↦ one_ne_zero)

/-- **Strict separation of `IsSpatiallyHomogeneous` and `IsBianchiSpacetime`.** -/
theorem minkowski4_spatiallyHomogeneous_not_bianchi :
    IsSpatiallyHomogeneous minkowski4Metric minkowski4Metric.leviCivitaConnection ∧
      ¬ IsBianchiSpacetime minkowski4Metric minkowski4Metric.leviCivitaConnection := by
  have hisK : ∀ a : Fin 3,
      minkowski4Metric.IsKillingField minkowski4Metric.leviCivitaConnection
        (spatialLiftSection ⟨coordVec a, contMDiff_coordVec a⟩) := fun a ↦ by
    rw [minkowski4Metric, diagTimeMetric_isKilling_iff]; intro _ x _ _
    have hc : (fun y : Fin 3 → ℝ ↦ (⟨coordVec a, contMDiff_coordVec a⟩ :
        Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ)⟯) y) =
        fun _ ↦ Pi.single a (1 : ℝ) := rfl
    simp [hc]
  refine ⟨⟨translationSpatialKillingAlgebra minkowski4Metric hisK⟩, fun hB ↦ ?_⟩
  let rotCLM : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ fun k : Fin 3 ↦ if k = 0 then -x 1 else if k = 1 then x 0 else 0
        map_add' := fun x y ↦ by ext k; fin_cases k <;> simp [add_comm]
        map_smul' := fun c x ↦ by ext k; fin_cases k <;> simp }
  let rotSec : Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ)⟯ :=
    ⟨rotCLM, (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 rotCLM.contDiff⟩
  have hrotK : minkowski4Metric.IsKillingField minkowski4Metric.leviCivitaConnection
      (spatialLiftSection rotSec) := by
    rw [minkowski4Metric, diagTimeMetric_isKilling_iff]; intro _ x i j
    change 1 * (fderiv ℝ (fun y : Fin 3 → ℝ ↦ rotCLM y) x (Pi.single i 1)) j +
      1 * (fderiv ℝ (fun y : Fin 3 → ℝ ↦ rotCLM y) x (Pi.single j 1)) i = 0
    rw [rotCLM.fderiv]; fin_cases i <;> fin_cases j <;> simp [rotCLM]
  let rotK : SpatialKillingField minkowski4Metric minkowski4Metric.leviCivitaConnection :=
    ⟨rotSec, hrotK⟩
  have hrot0 : rotK 0 = 0 := by change (rotCLM 0 : Fin 3 → ℝ) = 0; simp
  have hzero : rotK = 0 := hB.eq_zero_of_apply_eq_zero rotK hrot0
  have hval := congrArg (fun η : SpatialKillingField minkowski4Metric
      minkowski4Metric.leviCivitaConnection ↦ η (Pi.single 0 1) 1) hzero
  change (rotCLM (Pi.single 0 1)) 1 = (0 : Fin 3 → ℝ) 1 at hval
  simp [rotCLM] at hval

end Witnesses

end Papers.arxiv_2408_04938

end
