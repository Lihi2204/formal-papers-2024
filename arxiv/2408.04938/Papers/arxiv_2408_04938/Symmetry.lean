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

public import PaperLib.Geometry.HomogeneousPseudoRiemannian.IsometryAction
public import PaperLib.Geometry.Lie.EquivariantTangent
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Lie.Subgroup.Stabilizer
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Group
public import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorField.LieBracket

import TauCeti.Geometry.Lie.FundamentalVectorField.OrbitMap
import TauCeti.Geometry.Manifold.GroupAction.Orbit
import TauCeti.Geometry.Manifold.Sard.Meagre
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.OpenPartialHomeomorph.Baire

/-!
# Symmetry, Killing Lie Algebras, and Orbit--Stabilizer Identities

Formalization of Section 4.1 (*Foundations of symmetries*) of Scholtens, Seri, Waalkens,
and van de Weygaert, *Fundamental Cosmic Anisotropy and its Ramifications I: Killing vector fields
and constructing their metric* (`arXiv:2408.04938v4`).

## Main declarations

* `PseudoRiemannianIsometry`, `riemannianIsometryEquiv`, `ofRiemannianBundleIsometryEquiv`: smooth
  self-isometries `g.PseudoIsom` of `(M, g)` and Riemannian bundle equivalences.
* `isKillingField_add`, `isKillingField_smul`, `isKillingField_neg`,
  `isKillingField_mlieBracket`, `KillingField`: real Lie algebra of smooth Killing vector fields.
* `ActsTransitivelyOn`, `ActsSimplyTransitivelyOn`, `ActsTransitivelyOn.orbit_eq`,
  `isotropySubgroup`, `isotropySubgroupEquivOfEq`, `spatialTranslationSubgroup`:
  `G`-invariant transitivity, simple transitivity, stabilizer conjugacy, and Minkowski slice
  witnesses.
* `kerOrbitInfinitesimalEquiv`, `finrank_ker_orbitInfinitesimal_eq`,
  `finrank_lieAlgebra_eq_finrank_isotropy_add_dim`,
  `isEmbeddedLieSubgroup_stabilizer_of_contMDiffSMul`,
  `finrank_lieSubalgebraOfSubgroup_stabilizer_eq`,
  `finrank_lieSubalgebraOfSubgroup_stabilizer_eq_of_actsTransitivelyOn`:
  infinitesimal and smooth Lie-group stabilizer constancy (Lemma 4.3) and the orbit--stabilizer
  dimension identity `r = q + s`.

## Implementation notes

Myers--Steenrod's theorem (`methodology.tex:10`, equipping `PseudoRiemannianIsometry g` itself with
a Lie group structure) is not axiomatized. Instead, Lemma 4.3 is formalized directly both at the
abstract isometry-group level (`isotropySubgroupEquivOfEq`) and for any Lie group `G` acting
smoothly by isometries (`ρ : G →* PseudoRiemannianIsometry g` with `ContMDiffSMul J I ∞ G M`),
bridging `MulAction.stabilizer G p` to `TauCeti.Lie.IsEmbeddedLieSubgroup` and
`TauCeti.Lie.lieSubalgebraOfSubgroup`.

## Source correspondence

* `methodology.tex` (Section 4.1, lines 5--55):
  * Definition 4.1 (*Isometry*) & Eq. `\label{eq:define-kvf}` (lines 5--14):
    `PseudoRiemannianIsometry`, `KillingField`.
  * Definition 4.2 (*Transitivity*) & simple transitivity: `ActsTransitivelyOn`,
    `ActsSimplyTransitivelyOn`, `ActsTransitivelyOn.orbit_eq`, `isotropySubgroup`.
  * Lemma 4.3 (`\dim \mathrm{Stab}(p) \equiv q` constant over surfaces of transitivity):
    `isotropySubgroupEquivOfEq`, `nonempty_isotropySubgroupEquiv_of_actsTransitivelyOn`,
    `kerOrbitInfinitesimalEquiv`, `finrank_ker_orbitInfinitesimal_eq`,
    `isEmbeddedLieSubgroup_stabilizer_of_contMDiffSMul`,
    `finrank_lieSubalgebraOfSubgroup_stabilizer_eq`,
    `finrank_lieSubalgebraOfSubgroup_stabilizer_eq_of_actsTransitivelyOn`.
  * Eq. `\label{eq:total-isom-dim}` (`r = q + s`): `finrank_lieAlgebra_eq_finrank_isotropy_add_dim`,
    `finrank_lieAlgebra_eq_finrank_lieSubalgebra_stabilizer_add_dim`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_04938

open Bundle CovariantDerivative Filter Function LinearMap Manifold Module Set TauCeti VectorField
open TauCeti.Manifold hiding PseudoRiemannianIsometry
open scoped ContDiff Manifold Topology

/-! ### 1. Pseudo-Riemannian Isometries and Group Structure -/

section Isometries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smooth self-isometries of `(M, g)`, abbreviating `ContMDiffNondegenerateMetric.PseudoIsom`. -/
abbrev PseudoRiemannianIsometry (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :=
  g.PseudoIsom

namespace PseudoRiemannianIsometry

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

theorem ext {φ ψ : PseudoRiemannianIsometry g} (h : ∀ x, φ x = ψ x) : φ = ψ :=
  TauCeti.Manifold.PseudoRiemannianIsometry.ext h

theorem ext_apply {φ ψ : PseudoRiemannianIsometry g} (h : ∀ x, φ x = ψ x) : φ = ψ :=
  TauCeti.Manifold.PseudoRiemannianIsometry.ext h

theorem ext_toDiffeomorph {φ ψ : PseudoRiemannianIsometry g}
    (h : φ.toDiffeomorph = ψ.toDiffeomorph) : φ = ψ :=
  TauCeti.Manifold.PseudoRiemannianIsometry.ext fun x ↦ DFunLike.congr_fun h x

theorem map_metric (φ : PseudoRiemannianIsometry g) (x : M) (u v : TangentSpace I x) :
    g (φ x) (mfderiv I I φ x u) (mfderiv I I φ x v) = g x u v :=
  φ.apply_mfderiv x u v

theorem one_apply (x : M) : (1 : PseudoRiemannianIsometry g) x = x := rfl

theorem mul_apply (φ ψ : PseudoRiemannianIsometry g) (x : M) : (φ * ψ) x = φ (ψ x) := rfl

theorem inv_apply (φ : PseudoRiemannianIsometry g) (x : M) : φ⁻¹ x = φ.symm x := rfl

theorem symm_apply (φ : PseudoRiemannianIsometry g) (x : M) : φ.symm x = φ.toDiffeomorph.symm x :=
  rfl

variable (g) in
/-- Group homomorphism embedding `PseudoRiemannianIsometry g` into the diffeomorphism group. -/
@[expose] def toDiffHom : PseudoRiemannianIsometry g →* (M ≃ₘ^∞⟮I, I⟯ M) where
  toFun φ := φ.toDiffeomorph
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem toDiffHom_apply (φ : PseudoRiemannianIsometry g) :
    toDiffHom g φ = φ.toDiffeomorph := rfl

variable (g) in
theorem toDiffHom_injective : Function.Injective (toDiffHom g) := fun _ _ h ↦ ext_toDiffeomorph h

end PseudoRiemannianIsometry

/-- Multiplicative isomorphism between `PseudoRiemannianIsometry` of a Riemannian metric and
`TauCeti.Isom`. -/
@[expose] def riemannianIsometryEquiv
    (gR : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gR.toRiemannianMetric⟩
    PseudoRiemannianIsometry gR.toNondegenerateMetric ≃* TauCeti.Isom I M :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gR.toRiemannianMetric⟩
  { toFun := fun φ ↦ ⟨φ.toDiffeomorph, fun x u v ↦ by
      have h := φ.apply_mfderiv x u v
      change gR.toNondegenerateMetric (φ.toDiffeomorph x) _ _ =
        gR.toNondegenerateMetric x u v at h
      rw [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
        Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply] at h
      exact h⟩
    invFun := fun Φ ↦ TauCeti.Manifold.PseudoRiemannianIsometry.mk Φ.toDiffeomorph fun x u v ↦ by
      have h := Φ.inner_mfderiv' x u v
      change gR.toNondegenerateMetric (Φ.toDiffeomorph x) _ _ =
        gR.toNondegenerateMetric x u v
      rw [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
        Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
      exact h
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun φ ψ ↦ TauCeti.RiemannianIsometry.ext fun x ↦ by
      rw [TauCeti.RiemannianIsometry.mul_apply]; rfl }

theorem riemannianIsometryEquiv_apply
    (gR : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (φ : PseudoRiemannianIsometry gR.toNondegenerateMetric) (x : M) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gR.toRiemannianMetric⟩
    (riemannianIsometryEquiv gR φ) x = φ x := rfl

theorem riemannianIsometryEquiv_symm_apply
    (gR : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (Φ : let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gR.toRiemannianMetric⟩
      TauCeti.Isom I M)
    (x : M) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gR.toRiemannianMetric⟩
    ((riemannianIsometryEquiv gR).symm Φ) x = Φ x := rfl

/-- Multiplicative isomorphism between `PseudoRiemannianIsometry` of an ambient smooth
`RiemannianBundle` metric and `TauCeti.Isom`. -/
@[expose] def ofRiemannianBundleIsometryEquiv
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    PseudoRiemannianIsometry (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) ≃*
      TauCeti.Isom I M where
  toFun φ := ⟨φ.toDiffeomorph, fun x u v ↦ by
    have h := φ.apply_mfderiv x u v
    change ContMDiffNondegenerateMetric.ofRiemannianBundle I M (φ.toDiffeomorph x) _ _ =
      ContMDiffNondegenerateMetric.ofRiemannianBundle I M x u v at h
    rw [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
      ContMDiffNondegenerateMetric.ofRiemannianBundle_apply] at h
    exact h⟩
  invFun Φ := TauCeti.Manifold.PseudoRiemannianIsometry.mk Φ.toDiffeomorph fun x u v ↦ by
    have h := Φ.inner_mfderiv' x u v
    change ContMDiffNondegenerateMetric.ofRiemannianBundle I M (Φ.toDiffeomorph x) _ _ =
      ContMDiffNondegenerateMetric.ofRiemannianBundle I M x u v
    rw [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
      ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]
    exact h
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' := fun φ ψ ↦ TauCeti.RiemannianIsometry.ext fun x ↦ by
    rw [TauCeti.RiemannianIsometry.mul_apply]; rfl

@[simp] theorem ofRiemannianBundleIsometryEquiv_apply
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (φ : PseudoRiemannianIsometry (ContMDiffNondegenerateMetric.ofRiemannianBundle I M))
    (x : M) :
    (ofRiemannianBundleIsometryEquiv φ) x = φ x := rfl

@[simp] theorem ofRiemannianBundleIsometryEquiv_symm_apply
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (Φ : TauCeti.Isom I M) (x : M) :
    (ofRiemannianBundleIsometryEquiv.symm Φ) x = Φ x := rfl

end Isometries

/-! ### 2. Killing Vector Fields and Killing Lie Algebra -/

section KillingFields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

theorem lieDerivMetric_add {V W : Π x : M, TangentSpace I x} {x : M}
    (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x) :
    g.lieDerivMetric cov (V + W) x = g.lieDerivMetric cov V x + g.lieDerivMetric cov W x := by
  ext u v
  simp only [ContMDiffNondegenerateMetric.lieDerivMetric_apply,
    cov.isCovariantDerivativeOnUniv.add hV hW, map_add, add_apply, LinearMap.add_apply]
  ring

theorem lieDerivMetric_smul (c : ℝ) {V : Π x : M, TangentSpace I x} {x : M}
    (hV : MDiffAt (T% V) x) : g.lieDerivMetric cov (c • V) x = c • g.lieDerivMetric cov V x := by
  ext u v
  simp only [ContMDiffNondegenerateMetric.lieDerivMetric_apply,
    cov.isCovariantDerivativeOnUniv.smul_const c hV, map_smul, smul_apply, LinearMap.smul_apply,
    smul_eq_mul]
  ring

theorem lieDerivMetric_neg {V : Π x : M, TangentSpace I x} {x : M} (hV : MDiffAt (T% V) x) :
    g.lieDerivMetric cov (-V) x = -g.lieDerivMetric cov V x := by
  have h1 : (-1 : ℝ) • V = -V := neg_one_smul ℝ V
  have h2 : (-1 : ℝ) • g.lieDerivMetric cov V x = -g.lieDerivMetric cov V x :=
    neg_one_smul ℝ (g.lieDerivMetric cov V x)
  rw [← h1, lieDerivMetric_smul (-1) hV, h2]

theorem isKillingField_add {V W : Π x : M, TangentSpace I x} (hV : MDiff (T% V))
    (hW : MDiff (T% W)) (hKV : g.IsKillingField cov V) (hKW : g.IsKillingField cov W) :
    g.IsKillingField cov (V + W) :=
  (g.isKillingField_iff cov _).2 fun x ↦ by
    rw [lieDerivMetric_add (hV x) (hW x), (g.isKillingField_iff cov V).1 hKV x,
      (g.isKillingField_iff cov W).1 hKW x, add_zero]

theorem isKillingField_smul (c : ℝ) {V : Π x : M, TangentSpace I x} (hV : MDiff (T% V))
    (hKV : g.IsKillingField cov V) : g.IsKillingField cov (c • V) :=
  (g.isKillingField_iff cov _).2 fun x ↦ by
    rw [lieDerivMetric_smul c (hV x), (g.isKillingField_iff cov V).1 hKV x, smul_zero]

theorem isKillingField_neg {V : Π x : M, TangentSpace I x} (hV : MDiff (T% V))
    (hKV : g.IsKillingField cov V) : g.IsKillingField cov (-V) :=
  (g.isKillingField_iff cov _).2 fun x ↦ by
    rw [lieDerivMetric_neg (hV x), (g.isKillingField_iff cov V).1 hKV x]; ext u v; simp

theorem isKillingField_sub {V W : Π x : M, TangentSpace I x} (hV : MDiff (T% V))
    (hW : MDiff (T% W)) (hKV : g.IsKillingField cov V) (hKW : g.IsKillingField cov W) :
    g.IsKillingField cov (V - W) := by
  rw [sub_eq_add_neg]
  exact isKillingField_add hV (mdifferentiable_neg_section hW) hKV (isKillingField_neg hW hKW)

theorem isKillingField_ofRiemannianBundle_iff [FiniteDimensional ℝ E] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).IsKillingField
        (CovariantDerivative.leviCivitaConnection I M) X ↔ TauCeti.Manifold.IsKillingField I X := by
  rw [ContMDiffNondegenerateMetric.isKillingField_iff_apply,
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection I).isKillingField_iff
      (torsion_leviCivitaConnection_eq_zero I)]
  refine ⟨fun h ↦ ⟨X.contMDiff, fun x u v ↦ ?_⟩, fun ⟨_, h⟩ x u v ↦ ?_⟩
  · have h0 := h x u v
    simp only [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply] at h0; linarith
  · simp only [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]
    have hxu := h x u v; linarith

theorem isKillingField_innerProductSpace_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (V : Cₛ^∞⟮modelWithCornersSelf ℝ F; F,
      (TangentSpace (modelWithCornersSelf ℝ F) : F → Type _)⟯) :
    TauCeti.Manifold.IsKillingField (modelWithCornersSelf ℝ F) V ↔
      ∀ (x : F) (u v : F),
        inner ℝ (fderiv ℝ (fun y ↦ V y) x u) v + inner ℝ u (fderiv ℝ (fun y ↦ V y) x v) = 0 := by
  rw [(CovariantDerivative.isMetricCompatible_leviCivitaConnection
    (modelWithCornersSelf ℝ F)).isKillingField_iff
    (torsion_leviCivitaConnection_eq_zero (modelWithCornersSelf ℝ F))]
  let V' : F → F := fun y ↦ V y
  have hlc (x u : F) :
      tangentSpaceCastModel (modelWithCornersSelf ℝ F) x
          ((CovariantDerivative.leviCivitaConnection (modelWithCornersSelf ℝ F) F V x)
            ((tangentSpaceCastModel (modelWithCornersSelf ℝ F) x).symm u)) =
        fderiv ℝ V' x u :=
    TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space (F := F)
      (mdifferentiableAt_vectorSpace_iff_differentiableAt.1 (V.mdifferentiable x)) u
  refine ⟨fun ⟨_, h⟩ x u v ↦ ?_, fun h ↦ ⟨V.contMDiff, fun x u v ↦ ?_⟩⟩
  · have h0 := h x ((tangentSpaceCastModel (modelWithCornersSelf ℝ F) x).symm u)
      ((tangentSpaceCastModel (modelWithCornersSelf ℝ F) x).symm v)
    change inner ℝ (tangentSpaceCastModel (modelWithCornersSelf ℝ F) x
        (CovariantDerivative.leviCivitaConnection (modelWithCornersSelf ℝ F) F V x
          ((tangentSpaceCastModel (modelWithCornersSelf ℝ F) x).symm u))) v =
      -inner ℝ u (tangentSpaceCastModel (modelWithCornersSelf ℝ F) x
        (CovariantDerivative.leviCivitaConnection (modelWithCornersSelf ℝ F) F V x
          ((tangentSpaceCastModel (modelWithCornersSelf ℝ F) x).symm v))) at h0
    rw [hlc x u, hlc x v] at h0
    change inner ℝ (fderiv ℝ V' x u) v + inner ℝ u (fderiv ℝ V' x v) = 0
    linarith
  · have h0 := h x (tangentSpaceCastModel (modelWithCornersSelf ℝ F) x u)
      (tangentSpaceCastModel (modelWithCornersSelf ℝ F) x v)
    rw [← hlc x (tangentSpaceCastModel (modelWithCornersSelf ℝ F) x u),
      ← hlc x (tangentSpaceCastModel (modelWithCornersSelf ℝ F) x v),
      ContinuousLinearEquiv.symm_apply_apply] at h0
    have h1 : inner ℝ ((CovariantDerivative.leviCivitaConnection (modelWithCornersSelf ℝ F) F V x)
          ((tangentSpaceCastModel (modelWithCornersSelf ℝ F) x).symm
            (tangentSpaceCastModel (modelWithCornersSelf ℝ F) x u))) v +
        inner ℝ u ((CovariantDerivative.leviCivitaConnection (modelWithCornersSelf ℝ F) F V x)
          ((tangentSpaceCastModel (modelWithCornersSelf ℝ F) x).symm
            (tangentSpaceCastModel (modelWithCornersSelf ℝ F) x v))) = 0 := h0
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply] at h1
    linarith

private lemma contMDiffOn_mlieBracket_of_isOpen [FiniteDimensional ℝ E]
    {U : Set M} (hU : IsOpen U) {V W : Π y : M, TangentSpace I y}
    (hV : CMDiff[U] ∞ (T% V)) (hW : CMDiff[U] ∞ (T% W)) :
    CMDiff[U] ∞ (T% (mlieBracket I V W)) := by
  have h2 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) h2
  have : IsManifold I ((⊤ : ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  exact (ContMDiffOn.mlieBracketWithin_vectorField (m := (⊤ : ℕ∞)) (n := (⊤ : ℕ∞))
    hV hW hU.uniqueMDiffOn (by simp)).congr fun y hy ↦ by rw [mlieBracketWithin_of_isOpen hU hy]

/-- **Lie bracket closure of Killing vector fields.** -/
theorem isKillingField_mlieBracket [FiniteDimensional ℝ E] (hcov : g.IsLeviCivitaConnection cov)
    {ξ η : Π x : M, TangentSpace I x} (hξ_diff : CMDiff ∞ (T% ξ)) (hη_diff : CMDiff ∞ (T% η))
    (hξ : g.IsKillingField cov ξ) (hη : g.IsKillingField cov η) :
    g.IsKillingField cov (mlieBracket I ξ η) := by
  have h2 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out
  have h3 : minSmoothness ℝ 3 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) h2
  have : IsManifold I (minSmoothness ℝ 3) M := IsManifold.of_le (n := ∞) h3
  have hbr_diff : CMDiff ∞ (T% (mlieBracket I ξ η)) := contMDiff_mlieBracket hξ_diff hη_diff
  rw [g.isKillingField_iff_apply]; intro x u v
  obtain ⟨U₁, hU₁, hX₁⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I E u
  obtain ⟨U₂, hU₂, hY₂⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I E v
  set U := interior (U₁ ∩ U₂); have hU : IsOpen U := isOpen_interior
  have hxU : x ∈ U := mem_interior_iff_mem_nhds.2 (inter_mem hU₁ hU₂)
  set X := FiberBundle.extend E u; set Y := FiberBundle.extend E v
  have hX_on : CMDiff[U] ∞ (T% X) := hX₁.mono (interior_subset.trans inter_subset_left)
  have hY_on : CMDiff[U] ∞ (T% Y) := hY₂.mono (interior_subset.trans inter_subset_right)
  have mdiffOn_at : ∀ {Z : Π y : M, TangentSpace I y},
      CMDiff[U] ∞ (T% Z) → ∀ y ∈ U, MDiffAt (T% Z) y := fun hZ y hy ↦
    (hZ y hy).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt (hU.mem_nhds hy)
  have hX_at := mdiffOn_at hX_on; have hY_at := mdiffOn_at hY_on
  have hξ_at : ∀ y, MDiffAt (T% ξ) y := fun y ↦ (hξ_diff y).mdifferentiableAt (by simp)
  have hη_at : ∀ y, MDiffAt (T% η) y := fun y ↦ (hη_diff y).mdifferentiableAt (by simp)
  have hξX_at := mdiffOn_at (contMDiffOn_mlieBracket_of_isOpen hU hξ_diff.contMDiffOn hX_on) x hxU
  have hξY_at := mdiffOn_at (contMDiffOn_mlieBracket_of_isOpen hU hξ_diff.contMDiffOn hY_on) x hxU
  have hηX_at := mdiffOn_at (contMDiffOn_mlieBracket_of_isOpen hU hη_diff.contMDiffOn hX_on) x hxU
  have hηY_at := mdiffOn_at (contMDiffOn_mlieBracket_of_isOpen hU hη_diff.contMDiffOn hY_on) x hxU
  let f : M → ℝ := fun y ↦ g y (X y) (Y y)
  have hf_at : CMDiffAt ∞ f x :=
    ((contMDiffWithinAt_totalSpace_iff (IB := I).mp
      (ContMDiffWithinAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : M ↦ ℝ)
        (g.contMDiff x).contMDiffWithinAt (hX_on x hxU)
        (hY_on x hxU))).2).contMDiffAt (hU.mem_nhds hxU)
  have hkill_eval : ∀ {V A B : Π y : M, TangentSpace I y} {y : M},
      g.IsKillingField cov V → MDiffAt (T% V) y → MDiffAt (T% A) y → MDiffAt (T% B) y →
      mvfderiv I (fun z ↦ g z (A z) (B z)) y (V y) =
        g y (mlieBracket I V A y) (B y) + g y (A y) (mlieBracket I V B y) :=
    fun {V A B} {y} hKV hVy hAy hBy ↦ by
      have h0 := (g.isKillingField_iff_apply cov _).1 hKV y (A y) (B y)
      rw [← g.lieDerivMetric_apply, hcov.lieDerivMetric_eq_mvfderiv hVy hAy hBy] at h0; linarith
  have hd_η : mvfderiv I (fun y ↦ mvfderiv I f y (η y)) x (ξ x) =
      mvfderiv I (fun y ↦ g y (mlieBracket I η X y) (Y y)) x (ξ x) +
        mvfderiv I (fun y ↦ g y (X y) (mlieBracket I η Y y)) x (ξ x) := by
    rw [mvfderiv, Filter.EventuallyEq.mfderiv_eq (by
      filter_upwards [hU.mem_nhds hxU] with y hy
      exact hkill_eval hη (hη_at y) (hX_at y hy) (hY_at y hy))]
    exact ContinuousLinearMap.ext_iff.mp
      (mfderiv_add (g.mdifferentiableAt_apply hηX_at (hY_at x hxU))
        (g.mdifferentiableAt_apply (hX_at x hxU) hηY_at)) (ξ x)
  have hd_ξ : mvfderiv I (fun y ↦ mvfderiv I f y (ξ y)) x (η x) =
      mvfderiv I (fun y ↦ g y (mlieBracket I ξ X y) (Y y)) x (η x) +
        mvfderiv I (fun y ↦ g y (X y) (mlieBracket I ξ Y y)) x (η x) := by
    rw [mvfderiv, Filter.EventuallyEq.mfderiv_eq (by
      filter_upwards [hU.mem_nhds hxU] with y hy
      exact hkill_eval hξ (hξ_at y) (hX_at y hy) (hY_at y hy))]
    exact ContinuousLinearMap.ext_iff.mp
      (mfderiv_add (g.mdifferentiableAt_apply hξX_at (hY_at x hxU))
        (g.mdifferentiableAt_apply (hX_at x hxU) hξY_at)) (η x)
  have hjac (Z : Π y : M, TangentSpace I y) (hZ : CMDiffAt (minSmoothness ℝ 2) (T% Z) x) :
      mlieBracket I ξ (mlieBracket I η Z) x - mlieBracket I η (mlieBracket I ξ Z) x =
        mlieBracket I (mlieBracket I ξ η) Z x := by
    have hj := jacobi_identity_mlieBracket_apply ((hξ_diff x).of_le h2) ((hη_diff x).of_le h2) hZ
    have h1 : mlieBracket I η (mlieBracket I Z ξ) x = - mlieBracket I η (mlieBracket I ξ Z) x := by
      rw [mlieBracket_swap (I := I) (V := Z) (W := ξ), mlieBracket_neg_right]
    have h2' : mlieBracket I Z (mlieBracket I ξ η) x = - mlieBracket I (mlieBracket I ξ η) Z x :=
      mlieBracket_swap_apply (I := I)
    rw [h1, h2'] at hj
    exact sub_eq_zero.mp (calc
      mlieBracket I ξ (mlieBracket I η Z) x - mlieBracket I η (mlieBracket I ξ Z) x -
          mlieBracket I (mlieBracket I ξ η) Z x
        = mlieBracket I ξ (mlieBracket I η Z) x + -mlieBracket I η (mlieBracket I ξ Z) x +
            -mlieBracket I (mlieBracket I ξ η) Z x := by abel
      _ = 0 := hj)
  rw [← FiberBundle.extend_apply_self E u, ← FiberBundle.extend_apply_self E v,
    ← g.lieDerivMetric_apply,
    hcov.lieDerivMetric_eq_mvfderiv ((hbr_diff x).mdifferentiableAt (by simp))
      (hX_at x hxU) (hY_at x hxU),
    mvfderiv_mlieBracket hf_at h2 (hξ_at x) (hη_at x), hd_η, hd_ξ,
    hkill_eval hξ (hξ_at x) hηX_at (hY_at x hxU), hkill_eval hξ (hξ_at x) (hX_at x hxU) hηY_at,
    hkill_eval hη (hη_at x) hξX_at (hY_at x hxU), hkill_eval hη (hη_at x) (hX_at x hxU) hξY_at,
    ← hjac X ((hX_on x hxU).contMDiffAt (hU.mem_nhds hxU) |>.of_le h2),
    ← hjac Y ((hY_on x hxU).contMDiffAt (hU.mem_nhds hxU) |>.of_le h2)]
  simp only [map_sub, sub_apply]; ring

/-- Bundled smooth Killing vector fields on `(M, g)` with respect to covariant derivative `cov`. -/
structure KillingField (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) where
  /-- Underlying smooth tangent vector field on `M`. -/
  toContMDiffSection : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
  /-- Proof that the vector field satisfies the Killing equation for `g` and `cov`. -/
  isKilling : g.IsKillingField cov toContMDiffSection

namespace KillingField

instance : DFunLike (KillingField g cov) M (TangentSpace I) where
  coe ξ := ξ.toContMDiffSection
  coe_injective ξ η h := by cases ξ; cases η; congr 1; exact DFunLike.coe_injective h

@[ext] theorem ext {ξ η : KillingField g cov}
    (h : ξ.toContMDiffSection = η.toContMDiffSection) : ξ = η := by cases ξ; cases η; congr 1
@[ext] theorem ext_apply {ξ η : KillingField g cov} (h : ∀ x, ξ x = η x) : ξ = η :=
  DFunLike.ext _ _ h
protected theorem contMDiff (ξ : KillingField g cov) : CMDiff ∞ (T% fun x ↦ ξ x) :=
  ξ.toContMDiffSection.contMDiff
protected theorem mdifferentiable (ξ : KillingField g cov) : MDiff (T% fun x ↦ ξ x) :=
  ξ.toContMDiffSection.mdifferentiable

instance : Zero (KillingField g cov) := ⟨⟨0, g.isKillingField_zero cov⟩⟩
instance : Add (KillingField g cov) :=
  ⟨fun ξ η ↦ ⟨ξ.toContMDiffSection + η.toContMDiffSection,
    isKillingField_add ξ.mdifferentiable η.mdifferentiable ξ.isKilling η.isKilling⟩⟩
instance : Neg (KillingField g cov) :=
  ⟨fun ξ ↦ ⟨-ξ.toContMDiffSection, isKillingField_neg ξ.mdifferentiable ξ.isKilling⟩⟩
instance : Sub (KillingField g cov) :=
  ⟨fun ξ η ↦ ⟨ξ.toContMDiffSection - η.toContMDiffSection,
    isKillingField_sub ξ.mdifferentiable η.mdifferentiable ξ.isKilling η.isKilling⟩⟩
instance : SMul ℕ (KillingField g cov) := ⟨nsmulRec⟩
instance : SMul ℤ (KillingField g cov) := ⟨zsmulRec⟩
instance : SMul ℝ (KillingField g cov) :=
  ⟨fun c ξ ↦ ⟨c • ξ.toContMDiffSection, isKillingField_smul c ξ.mdifferentiable ξ.isKilling⟩⟩

@[simp] theorem coe_zero : ⇑(0 : KillingField g cov) = 0 := rfl
@[simp] theorem coe_add (ξ η : KillingField g cov) : ⇑(ξ + η) = ⇑ξ + ⇑η := rfl
@[simp] theorem coe_neg (ξ : KillingField g cov) : ⇑(-ξ) = -⇑ξ := rfl
@[simp] theorem coe_sub (ξ η : KillingField g cov) : ⇑(ξ - η) = ⇑ξ - ⇑η := rfl
@[simp] theorem coe_smul (c : ℝ) (ξ : KillingField g cov) : ⇑(c • ξ) = c • ⇑ξ := rfl

@[simp] theorem coe_nsmul (ξ : KillingField g cov) (k : ℕ) : ⇑(k • ξ) = k • ⇑ξ := by
  induction k with
  | zero => change ⇑(nsmulRec 0 ξ) = (0 : ℕ) • ⇑ξ; rw [nsmulRec, zero_smul]; rfl
  | succ k ih => change ⇑(k • ξ + ξ) = (k + 1) • ⇑ξ; rw [coe_add, ih, succ_nsmul]

@[simp] theorem coe_zsmul (ξ : KillingField g cov) (z : ℤ) : ⇑(z • ξ) = z • ⇑ξ := by
  rcases z with k | k
  · change ⇑(k • ξ) = (k : ℤ) • ⇑ξ; rw [coe_nsmul, natCast_zsmul]
  · change ⇑(-((k + 1) • ξ)) = Int.negSucc k • ⇑ξ; rw [coe_neg, coe_nsmul, negSucc_zsmul]

instance : AddCommGroup (KillingField g cov) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub coe_nsmul coe_zsmul

/-- Additive homomorphism viewing a `KillingField` as a dependent tangent vector field. -/
@[expose] def coeAddHom : KillingField g cov →+ Π x : M, TangentSpace I x where
  toFun := (↑); map_zero' := coe_zero; map_add' := coe_add

instance : Module ℝ (KillingField g cov) :=
  DFunLike.coe_injective.module ℝ coeAddHom fun c ξ ↦ coe_smul c ξ

private lemma mlieBracket_add_right_local [CompleteSpace E]
    {U V W : Π x : M, TangentSpace I x} {x : M}
    (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x) :
    mlieBracket I U (V + W) x = mlieBracket I U V x + mlieBracket I U W x := by
  rw [mlieBracket_swap_apply, mlieBracket_add_left hV hW,
    mlieBracket_swap_apply (V := U) (W := V), mlieBracket_swap_apply (V := U) (W := W)]; abel

private lemma mlieBracket_const_smul_right_local [CompleteSpace E]
    (c : ℝ) {U V : Π x : M, TangentSpace I x} {x : M} (hV : MDiffAt (T% V) x) :
    mlieBracket I U (c • V) x = c • mlieBracket I U V x := by
  rw [mlieBracket_swap_apply, mlieBracket_const_smul_left (V := V) (W := U) (c := c) hV,
    mlieBracket_swap_apply (V := U) (W := V), smul_neg]

/-- Lie ring structure on `KillingField g cov` induced by the Levi-Civita connection `cov`. -/
@[expose, instance_reducible]
def lieRingOfIsLeviCivita [FiniteDimensional ℝ E] (hcov : g.IsLeviCivitaConnection cov) :
    LieRing (KillingField g cov) where
  bracket ξ η :=
    ⟨⟨mlieBracket I ξ η, contMDiff_mlieBracket ξ.contMDiff η.contMDiff⟩,
      isKillingField_mlieBracket hcov ξ.contMDiff η.contMDiff ξ.isKilling η.isKilling⟩
  add_lie ξ η ζ := by
    ext x; exact mlieBracket_add_left (ξ.mdifferentiable x) (η.mdifferentiable x)
  lie_add ξ η ζ := by
    ext x; exact mlieBracket_add_right_local (η.mdifferentiable x) (ζ.mdifferentiable x)
  lie_self ξ := by ext x; change mlieBracket I ⇑ξ ⇑ξ x = 0; simp [mlieBracket_self]
  leibniz_lie ξ η ζ := by
    ext x
    have h2 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
      rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out
    have h3 : minSmoothness ℝ 3 ≤ (∞ : ℕ∞ω) := by
      rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out
    have : IsManifold I (minSmoothness ℝ 3) M := IsManifold.of_le (n := ∞) h3
    exact leibniz_identity_mlieBracket_apply
      ((ξ.contMDiff x).of_le h2) ((η.contMDiff x).of_le h2) ((ζ.contMDiff x).of_le h2)

/-- Real Lie algebra structure on `KillingField g cov` induced by the Levi-Civita connection. -/
@[expose, instance_reducible]
def lieAlgebraOfIsLeviCivita [FiniteDimensional ℝ E] (hcov : g.IsLeviCivitaConnection cov) :
    let _ : LieRing (KillingField g cov) := lieRingOfIsLeviCivita hcov
    LieAlgebra ℝ (KillingField g cov) :=
  let _ : LieRing (KillingField g cov) := lieRingOfIsLeviCivita hcov
  { lie_smul := fun c ξ η ↦ by
      ext x
      exact mlieBracket_const_smul_right_local c (η.mdifferentiable x) }

theorem coe_lie [FiniteDimensional ℝ E] (hcov : g.IsLeviCivitaConnection cov)
    (ξ η : KillingField g cov) :
    ⇑((lieRingOfIsLeviCivita hcov).bracket ξ η) = mlieBracket I ⇑ξ ⇑η := rfl

end KillingField

/-- Explicit Levi-Civita proof for `g.leviCivitaConnection` (pass directly to
`KillingField.lieRingOfIsLeviCivita` and `KillingField.lieAlgebraOfIsLeviCivita`). -/
theorem isLeviCivitaConnection_leviCivitaConnection [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    g.IsLeviCivitaConnection g.leviCivitaConnection :=
  g.isLeviCivitaConnection_leviCivitaConnection

/-- Explicit Levi-Civita proof for the ambient Riemannian bundle connection (pass directly to
`KillingField.lieRingOfIsLeviCivita` and `KillingField.lieAlgebraOfIsLeviCivita`). -/
theorem isLeviCivitaConnection_ofRiemannianBundle [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).IsLeviCivitaConnection
      (CovariantDerivative.leviCivitaConnection I M) :=
  (ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner
    (ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I M)).mpr
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I)

/-! #### Coordinate Vector Fields -/

/-- Standard `i`-th coordinate vector field `∂_i` on `Fin n → ℝ`. -/
@[expose] def coordVec {n : ℕ} (i : Fin n) :
    Π x : Fin n → ℝ, TangentSpace 𝓘(ℝ, Fin n → ℝ) x := fun _ ↦ Pi.single i (1 : ℝ)

@[simp] theorem coordVec_apply {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    coordVec i x = Pi.single i (1 : ℝ) := rfl

theorem contMDiff_coordVec {n : ℕ} (i : Fin n) :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ).tangent ∞
      (fun x ↦ (⟨x, coordVec i x⟩ : TangentBundle 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ))) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const

theorem mlieBracket_coordVec {n : ℕ} (i j : Fin n) :
    mlieBracket 𝓘(ℝ, Fin n → ℝ) (coordVec i) (coordVec j) = 0 := by
  ext x; exact mlieBracket_const_model_space (𝕜 := ℝ) (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) x

end KillingFields

/-! ### 3. Transitivity, Stabilizer Conjugacy, and Orbit--Stabilizer Dimension -/

section TransitivityAndStabilizer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- A subgroup `G` of self-isometries acts **transitively** on a subset `S ⊆ M` if `S` is
`G`-invariant and every pair of points in `S` is connected by some isometry in `G` (equivalently
`G(s) = S` for all `s ∈ S`). -/
def ActsTransitivelyOn (G : Subgroup (PseudoRiemannianIsometry g)) (S : Set M) : Prop :=
  (∀ φ ∈ G, ∀ s ∈ S, (φ : PseudoRiemannianIsometry g) s ∈ S) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∃ φ ∈ G, (φ : PseudoRiemannianIsometry g) a = b

theorem actsTransitivelyOn_iff
    (G : Subgroup (PseudoRiemannianIsometry g)) (S : Set M) :
    ActsTransitivelyOn G S ↔
      (∀ φ ∈ G, ∀ s ∈ S, (φ : PseudoRiemannianIsometry g) s ∈ S) ∧
        ∀ a ∈ S, ∀ b ∈ S, ∃ φ ∈ G, (φ : PseudoRiemannianIsometry g) a = b :=
  Iff.rfl

/-- A subgroup `G` of self-isometries acts **simply transitively** on `S ⊆ M` if `S` is
`G`-invariant and every pair of points in `S` is connected by a unique isometry in `G`. -/
def ActsSimplyTransitivelyOn (G : Subgroup (PseudoRiemannianIsometry g)) (S : Set M) : Prop :=
  (∀ φ ∈ G, ∀ s ∈ S, (φ : PseudoRiemannianIsometry g) s ∈ S) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∃! φ : G, (φ : PseudoRiemannianIsometry g) a = b

theorem actsSimplyTransitivelyOn_iff
    (G : Subgroup (PseudoRiemannianIsometry g)) (S : Set M) :
    ActsSimplyTransitivelyOn G S ↔
      (∀ φ ∈ G, ∀ s ∈ S, (φ : PseudoRiemannianIsometry g) s ∈ S) ∧
        ∀ a ∈ S, ∀ b ∈ S, ∃! φ : G, (φ : PseudoRiemannianIsometry g) a = b :=
  Iff.rfl

theorem ActsSimplyTransitivelyOn.actsTransitivelyOn
    {G : Subgroup (PseudoRiemannianIsometry g)} {S : Set M}
    (hG : ActsSimplyTransitivelyOn G S) : ActsTransitivelyOn G S :=
  ⟨hG.1, fun a ha b hb ↦ by obtain ⟨⟨φ, hφG⟩, hφ, _⟩ := hG.2 a ha b hb; exact ⟨φ, hφG, hφ⟩⟩

/-- When `G` acts transitively on `S`, the `G`-orbit of every `s ∈ S` equals `S`. -/
theorem ActsTransitivelyOn.orbit_eq
    {G : Subgroup (PseudoRiemannianIsometry g)} {S : Set M}
    (hG : ActsTransitivelyOn G S) :
    ∀ s ∈ S, {y | ∃ φ ∈ G, (φ : PseudoRiemannianIsometry g) s = y} = S :=
  fun s hs ↦ Set.ext fun y ↦
    ⟨fun ⟨φ, hφG, hφ⟩ ↦ hφ ▸ hG.1 φ hφG s hs, fun hy ↦ hG.2 s hs y hy⟩

/-- The **isotropy subgroup** (stabilizer) `Stab_G(p) = {φ ∈ G | φ(p) = p}`. -/
def isotropySubgroup (G : Subgroup (PseudoRiemannianIsometry g)) (p : M) : Subgroup G where
  carrier := {φ : G | (φ : PseudoRiemannianIsometry g) p = p}
  one_mem' := rfl
  mul_mem' {φ ψ} hφ hψ := by
    have hφ' : (φ : PseudoRiemannianIsometry g) p = p := hφ
    have hψ' : (ψ : PseudoRiemannianIsometry g) p = p := hψ
    change ((φ * ψ : G) : PseudoRiemannianIsometry g) p = p
    exact (congrArg (fun k : PseudoRiemannianIsometry g ↦ k p)
      (Subgroup.coe_mul G φ ψ)).trans (by rw [PseudoRiemannianIsometry.mul_apply, hψ', hφ'])
  inv_mem' {φ} hφ := by
    have hφ' : (φ : PseudoRiemannianIsometry g) p = p := hφ
    change ((φ⁻¹ : G) : PseudoRiemannianIsometry g) p = p
    exact (congrArg (fun k : PseudoRiemannianIsometry g ↦ k p)
      (Subgroup.coe_inv G φ)).trans (by
      rw [PseudoRiemannianIsometry.inv_apply, PseudoRiemannianIsometry.symm_apply]
      conv_lhs => rhs; rw [← hφ']
      exact (φ : PseudoRiemannianIsometry g).toDiffeomorph.symm_apply_apply p)

@[simp] theorem mem_isotropySubgroup_iff (G : Subgroup (PseudoRiemannianIsometry g)) (p : M)
    (ψ : G) : ψ ∈ isotropySubgroup G p ↔ (ψ : PseudoRiemannianIsometry g) p = p := Iff.rfl

theorem actsSimplyTransitivelyOn_iff_actsTransitivelyOn_and_isotropySubgroup_eq_bot
    (G : Subgroup (PseudoRiemannianIsometry g)) (S : Set M) :
    ActsSimplyTransitivelyOn G S ↔
      ActsTransitivelyOn G S ∧ ∀ p ∈ S, isotropySubgroup G p = ⊥ := by
  refine ⟨fun h ↦ ⟨h.actsTransitivelyOn, fun p hp ↦ ?_⟩,
    fun ⟨⟨hinv, htrans⟩, hstab⟩ ↦ ⟨hinv, fun a ha b hb ↦ ?_⟩⟩
  · rw [Subgroup.eq_bot_iff_forall]; intro ψ hψ
    obtain ⟨_, _, huniq⟩ := h.2 p hp p hp
    exact (huniq ψ ((mem_isotropySubgroup_iff G p ψ).1 hψ)).trans
      (huniq 1 ((mem_isotropySubgroup_iff G p 1).1 (isotropySubgroup G p).one_mem)).symm
  · obtain ⟨φ, hφG, hφ⟩ := htrans a ha b hb; refine ⟨⟨φ, hφG⟩, hφ, fun ψ hψ ↦ ?_⟩
    have hmem : (⟨φ, hφG⟩ : G)⁻¹ * ψ ∈ isotropySubgroup G a := by
      change ((⟨φ, hφG⟩⁻¹ * ψ : G) : PseudoRiemannianIsometry g) a = a
      have hψ' : (ψ : PseudoRiemannianIsometry g) a = b := hψ
      rw [Subgroup.coe_mul, Subgroup.coe_inv, PseudoRiemannianIsometry.mul_apply,
        PseudoRiemannianIsometry.inv_apply, PseudoRiemannianIsometry.symm_apply, hψ']
      change φ.toDiffeomorph.symm b = a
      rw [← hφ]; exact φ.toDiffeomorph.symm_apply_apply a
    rw [hstab a ha, Subgroup.mem_bot] at hmem
    exact (inv_mul_eq_iff_eq_mul.1 hmem).trans (mul_one _)

/-- **Stabilizer conjugacy isomorphism** (Lemma 4.3, abstract isometry-group level). -/
@[expose] def isotropySubgroupEquivOfEq (G : Subgroup (PseudoRiemannianIsometry g)) {a b : M}
    (φ : G) (hφ : (φ : PseudoRiemannianIsometry g) a = b) :
    isotropySubgroup G b ≃* isotropySubgroup G a where
  toFun ψ :=
    ⟨φ⁻¹ * ψ * φ, by
      change (((φ⁻¹ * ψ * φ : G) : PseudoRiemannianIsometry g)) a = a
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
        PseudoRiemannianIsometry.mul_apply, PseudoRiemannianIsometry.mul_apply,
        PseudoRiemannianIsometry.inv_apply, PseudoRiemannianIsometry.symm_apply,
        hφ, (mem_isotropySubgroup_iff G b ψ).1 ψ.2, ← hφ]
      exact (φ : PseudoRiemannianIsometry g).toDiffeomorph.symm_apply_apply a⟩
  invFun η :=
    ⟨φ * η * φ⁻¹, by
      change (((φ * η * φ⁻¹ : G) : PseudoRiemannianIsometry g)) b = b
      have hinv : (φ : PseudoRiemannianIsometry g).toDiffeomorph.symm b = a := by
        conv_lhs => rhs; rw [← hφ]
        exact (φ : PseudoRiemannianIsometry g).toDiffeomorph.symm_apply_apply a
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
        PseudoRiemannianIsometry.mul_apply, PseudoRiemannianIsometry.mul_apply,
        PseudoRiemannianIsometry.inv_apply, PseudoRiemannianIsometry.symm_apply]
      change (φ : PseudoRiemannianIsometry g)
        ((η : PseudoRiemannianIsometry g)
          ((φ : PseudoRiemannianIsometry g).toDiffeomorph.symm b)) = b
      rw [hinv, (mem_isotropySubgroup_iff G a η).1 η.2, hφ]⟩
  left_inv ψ := by ext1; group
  right_inv η := by ext1; group
  map_mul' ψ₁ ψ₂ := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

@[simp] theorem isotropySubgroupEquivOfEq_apply (G : Subgroup (PseudoRiemannianIsometry g))
    {a b : M} (φ : G) (hφ : (φ : PseudoRiemannianIsometry g) a = b) (ψ : isotropySubgroup G b) :
    ((isotropySubgroupEquivOfEq G φ hφ ψ : isotropySubgroup G a) : G) = φ⁻¹ * (ψ : G) * φ := rfl

@[simp] theorem isotropySubgroupEquivOfEq_symm_apply (G : Subgroup (PseudoRiemannianIsometry g))
    {a b : M} (φ : G) (hφ : (φ : PseudoRiemannianIsometry g) a = b) (η : isotropySubgroup G a) :
    (((isotropySubgroupEquivOfEq G φ hφ).symm η : isotropySubgroup G b) : G) =
      φ * (η : G) * φ⁻¹ := rfl

theorem nonempty_isotropySubgroupEquiv_of_actsTransitivelyOn
    {G : Subgroup (PseudoRiemannianIsometry g)} {S : Set M}
    (hG : ActsTransitivelyOn G S) {a b : M} (ha : a ∈ S) (hb : b ∈ S) :
    Nonempty (isotropySubgroup G a ≃* isotropySubgroup G b) := by
  obtain ⟨φ, hφG, hφ⟩ := hG.2 b hb a ha; exact ⟨isotropySubgroupEquivOfEq G ⟨φ, hφG⟩ hφ⟩

end TransitivityAndStabilizer

/-! #### Concrete Transitivity and Simple Transitivity Producers on `ℝ × (Fin 3 → ℝ)` -/

section TransitivityWitnesses

/-- Constant flat Minkowski bilinear form `-dt² + dx₀² + dx₁² + dx₂²` on `ℝ × (Fin 3 → ℝ)`. -/
@[expose] def flatMinkowskiBilinCLM :
    (ℝ × (Fin 3 → ℝ)) →L[ℝ] (ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  -((ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).smulRight
      (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ))) +
    ∑ i : Fin 3,
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))).smulRight
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))))

private lemma flatMinkowskiBilinCLM_apply (u v : ℝ × (Fin 3 → ℝ)) :
    flatMinkowskiBilinCLM u v = -u.1 * v.1 + ∑ i : Fin 3, u.2 i * v.2 i := by
  unfold flatMinkowskiBilinCLM
  simp only [add_apply, neg_apply, sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  dsimp; refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Tangent-bundle bilinear form `-dt² + dx₀² + dx₁² + dx₂²` on `ℝ × (Fin 3 → ℝ)`. -/
@[expose] def flatMinkowskiBilin (p : ℝ × (Fin 3 → ℝ)) :
    TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) p →L[ℝ]
      TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) p →L[ℝ] ℝ :=
  flatMinkowskiBilinCLM

/-- Constant flat Minkowski metric `-dt² + dx₀² + dx₁² + dx₂²` on `ℝ × (Fin 3 → ℝ)`. -/
@[expose] def flatMinkowski4Metric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) (M := ℝ × (Fin 3 → ℝ)) where
  toContMDiffSection :=
    ⟨flatMinkowskiBilin, fun p₀ ↦ by
      let _ : NormedAddCommGroup ((ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ) := inferInstance
      let _ : NormedSpace ℝ ((ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ) := inferInstance
      let _ : NormedAddCommGroup ((ℝ × (Fin 3 → ℝ)) →L[ℝ] (ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ) :=
        inferInstance
      let _ : NormedSpace ℝ ((ℝ × (Fin 3 → ℝ)) →L[ℝ] (ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ) := inferInstance
      rw [contMDiffAt_section_iff]
      have hcd : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ))
          𝓘(ℝ, (ℝ × (Fin 3 → ℝ)) →L[ℝ] (ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ) ∞
          (fun _ : ℝ × (Fin 3 → ℝ) ↦ flatMinkowskiBilinCLM) := contMDiff_const
      refine (hcd.contMDiffAt (x :=
        p₀)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
      apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v
      let e := trivializationAt (ℝ × (Fin 3 → ℝ))
        (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ))) p₀
      let e' := trivializationAt ((ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ)
        (fun x ↦ TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) x →L[ℝ] ℝ) p₀
      simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
        ContinuousLinearMap.comp_apply]
      change ((e'.continuousLinearMapAt ℝ p) ((flatMinkowskiBilin p) (e.symmL ℝ p u))) v =
        flatMinkowskiBilinCLM u v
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
  symm _ := ⟨fun u v ↦ by
    let u' : ℝ × (Fin 3 → ℝ) := u; let v' : ℝ × (Fin 3 → ℝ) := v
    change flatMinkowskiBilinCLM u' v' = flatMinkowskiBilinCLM v' u'
    simp only [flatMinkowskiBilinCLM_apply]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)⟩
  nondegenerate _ := by
    have hleft : ∀ u : ℝ × (Fin 3 → ℝ),
        (∀ v : ℝ × (Fin 3 → ℝ), flatMinkowskiBilinCLM u v = 0) → u = 0 := fun u hu ↦ by
      refine Prod.ext ?_ (funext fun i ↦ ?_)
      · simpa [flatMinkowskiBilinCLM_apply] using hu (1, 0)
      · simpa [flatMinkowskiBilinCLM_apply, Pi.single_apply] using hu (0, Pi.single i (1 : ℝ))
    refine ⟨fun u hu ↦ by let u' : ℝ × (Fin 3 → ℝ) := u; exact hleft u' fun v ↦ hu v,
      fun v hv ↦ by
        let v' : ℝ × (Fin 3 → ℝ) := v; refine hleft v' fun u ↦ ?_
        have h := hv u; let u' : ℝ × (Fin 3 → ℝ) := u
        change flatMinkowskiBilinCLM u' v' = 0 at h; change flatMinkowskiBilinCLM v' u' = 0
        simp only [flatMinkowskiBilinCLM_apply] at h ⊢; convert h using 1
        refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)⟩

@[simp] theorem flatMinkowski4Metric_apply (p u v : ℝ × (Fin 3 → ℝ)) :
    flatMinkowski4Metric p u v = -u.1 * v.1 + ∑ i : Fin 3, u.2 i * v.2 i :=
  flatMinkowskiBilinCLM_apply u v

/-- Spatial translation diffeomorphism `(t, x) ↦ (t, x + v)` on `ℝ × (Fin 3 → ℝ)`. -/
@[expose] def spatialTranslationDiffeomorph (v : Fin 3 → ℝ) :
    (ℝ × (Fin 3 → ℝ)) ≃ₘ^∞⟮𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ), 𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)⟯
      (ℝ × (Fin 3 → ℝ)) where
  toFun p := (p.1, p.2 + v)
  invFun p := (p.1, p.2 - v)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const)
  contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.sub contMDiff_const)

private lemma mfderiv_spatialTranslationDiffeomorph_apply (v : Fin 3 → ℝ) (p : ℝ × (Fin 3 → ℝ))
    (u : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) p) :
    (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ))
      (spatialTranslationDiffeomorph v) p u : ℝ × (Fin 3 → ℝ)) = (u : ℝ × (Fin 3 → ℝ)) := by
  have hadd : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun y : Fin 3 → ℝ ↦ y + v) p.2
      (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) :=
    ((hasFDerivAt_id (𝕜 := ℝ) p.2).add_const v).hasMFDerivAt
  have hsnd := hadd.comp p (hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, Fin 3 → ℝ)) p)
  have hmk := ((hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, Fin 3 → ℝ)) p).prodMk hsnd).mfderiv
  exact congrFun (congrArg DFunLike.coe hmk) u

/-- Spatial translation `(t, x) ↦ (t, x + v)` as a self-isometry of `flatMinkowski4Metric`. -/
@[expose] def spatialTranslationIsom (v : Fin 3 → ℝ) :
    PseudoRiemannianIsometry flatMinkowski4Metric :=
  TauCeti.Manifold.PseudoRiemannianIsometry.mk (spatialTranslationDiffeomorph v) fun p u₁ u₂ ↦ by
    have hu₁ := mfderiv_spatialTranslationDiffeomorph_apply v p u₁
    have hu₂ := mfderiv_spatialTranslationDiffeomorph_apply v p u₂
    let a₁ : ℝ × (Fin 3 → ℝ) := mfderiv (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ))
      (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) (spatialTranslationDiffeomorph v) p u₁
    let a₂ : ℝ × (Fin 3 → ℝ) := mfderiv (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ))
      (𝓘(ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) (spatialTranslationDiffeomorph v) p u₂
    let b₁ : ℝ × (Fin 3 → ℝ) := u₁; let b₂ : ℝ × (Fin 3 → ℝ) := u₂
    change flatMinkowski4Metric ((spatialTranslationDiffeomorph v) p) a₁ a₂ =
      flatMinkowski4Metric p b₁ b₂
    rw [flatMinkowski4Metric_apply, flatMinkowski4Metric_apply]
    dsimp only [a₁, a₂, b₁, b₂]; rw [hu₁, hu₂]

@[simp] theorem spatialTranslationIsom_apply (v : Fin 3 → ℝ) (p : ℝ × (Fin 3 → ℝ)) :
    spatialTranslationIsom v p = (p.1, p.2 + v) := rfl

/-- Subgroup of spatial translations inside `PseudoRiemannianIsometry flatMinkowski4Metric`. -/
def spatialTranslationSubgroup : Subgroup (PseudoRiemannianIsometry flatMinkowski4Metric) where
  carrier := Set.range spatialTranslationIsom
  one_mem' := ⟨0, PseudoRiemannianIsometry.ext fun p ↦ by simp⟩
  mul_mem' := by
    rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    exact ⟨v + w, PseudoRiemannianIsometry.ext fun p ↦ by simp [add_assoc, add_comm v w]⟩
  inv_mem' := by
    rintro _ ⟨v, rfl⟩
    refine ⟨-v, PseudoRiemannianIsometry.ext fun p ↦ ?_⟩
    change (p.1, p.2 + -v) = (spatialTranslationDiffeomorph v).symm p
    exact Prod.ext rfl (sub_eq_add_neg p.2 v).symm

theorem mem_spatialTranslationSubgroup_iff
    {φ : PseudoRiemannianIsometry flatMinkowski4Metric} :
    φ ∈ spatialTranslationSubgroup ↔ ∃ v : Fin 3 → ℝ, spatialTranslationIsom v = φ :=
  Iff.rfl

/-- Concrete nontriviality witness for `spatialTranslationSubgroup`. -/
theorem nontrivial_spatialTranslationSubgroup : Nontrivial spatialTranslationSubgroup := by
  refine ⟨⟨1, spatialTranslationSubgroup.one_mem⟩,
    ⟨spatialTranslationIsom (Pi.single 0 1), ⟨Pi.single 0 1, rfl⟩⟩, fun h ↦ ?_⟩
  have hv := congrArg (fun φ : spatialTranslationSubgroup ↦
    ((φ : PseudoRiemannianIsometry flatMinkowski4Metric) (0, 0)).2 0) h
  simp at hv

/-- Concrete producer witness: `spatialTranslationSubgroup` acts transitively on every spatial
slice `{t} ×ˢ Set.univ` of `ℝ × (Fin 3 → ℝ)`. -/
theorem actsTransitivelyOn_spatialTranslationSubgroup (t : ℝ) :
    ActsTransitivelyOn spatialTranslationSubgroup ({t} ×ˢ Set.univ) := by
  refine ⟨fun φ hφ s ⟨hs1, _⟩ ↦ ?_, fun ⟨t₁, x₁⟩ ⟨ht₁, _⟩ ⟨t₂, x₂⟩ ⟨ht₂, _⟩ ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := mem_spatialTranslationSubgroup_iff.1 hφ; exact ⟨hs1, trivial⟩
  · rw [Set.mem_singleton_iff] at ht₁ ht₂; subst ht₁ ht₂
    exact ⟨spatialTranslationIsom (x₂ - x₁), ⟨x₂ - x₁, rfl⟩, by simp [add_sub_cancel]⟩

/-- Concrete producer witness: `spatialTranslationSubgroup` acts simply transitively on every
spatial slice `{t} ×ˢ Set.univ` of `ℝ × (Fin 3 → ℝ)`. -/
theorem actsSimplyTransitivelyOn_spatialTranslationSubgroup (t : ℝ) :
    ActsSimplyTransitivelyOn spatialTranslationSubgroup ({t} ×ˢ Set.univ) := by
  refine ⟨(actsTransitivelyOn_spatialTranslationSubgroup t).1,
    fun ⟨t₁, x₁⟩ ⟨ht₁, _⟩ ⟨t₂, x₂⟩ ⟨ht₂, _⟩ ↦ ?_⟩
  rw [Set.mem_singleton_iff] at ht₁ ht₂
  refine ⟨⟨spatialTranslationIsom (x₂ - x₁), ⟨x₂ - x₁, rfl⟩⟩,
    Prod.ext (ht₁.trans ht₂.symm) (add_sub_cancel x₁ x₂), fun ψ hψ ↦ ?_⟩
  obtain ⟨v, hv⟩ := mem_spatialTranslationSubgroup_iff.1 ψ.2
  have hp : (spatialTranslationIsom v) (t₁, x₁) = (t₂, x₂) := by simpa [hv] using hψ
  have hvx : v = x₂ - x₁ := eq_sub_of_add_eq' (by simpa using congrArg Prod.snd hp)
  ext1; exact hv.symm.trans (by rw [hvx])

end TransitivityWitnesses

/-! #### Infinitesimal Stabilizer and Orbit--Stabilizer Dimension Theorem -/

section InfinitesimalOrbitStabilizer

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S]
  [MulAction G S] [ContMDiffSMul I J ∞ G S]

theorem mem_ker_orbitInfinitesimal_smul_iff (g : G) (a : S) (ξ : GroupLieAlgebra I G) :
    Lie.adjointContinuousLinearMap (I := I) g ξ ∈
        LinearMap.ker (TauCeti.orbitInfinitesimalLinearMap I J (G := G) (g • a)) ↔
      ξ ∈ LinearMap.ker (TauCeti.orbitInfinitesimalLinearMap I J (G := G) a) := by
  have : LieGroup I 1 G := LieGroup.of_le (I := I) (G := G) (m := 1) (n := ∞) (by norm_num)
  have : ContMDiffSMul I J 1 G S :=
    ContMDiffSMul.of_le (𝕜 := ℝ) (I := I) (I' := J) (G := G) (M := S) (m := ∞) (n := 1)
      (by norm_num)
  simp only [LinearMap.mem_ker, TauCeti.orbitInfinitesimalLinearMap_apply]
  rw [← mfderiv_smul_fundamentalVectorField (I := I) (I' := J) g ξ a]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have hinv := (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) (n := 1)
    g⁻¹ (g • a)).mdifferentiableAt one_ne_zero
  have hg := (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) (n := 1)
    g a).mdifferentiableAt one_ne_zero
  have h1 := mfderiv_comp_apply a hinv hg (fundamentalVectorField J ξ a)
  rw [show ((fun y : S ↦ g⁻¹ • y) ∘ fun y : S ↦ g • y) = id from funext (inv_smul_smul g),
    mfderiv_id, ContinuousLinearMap.id_apply] at h1
  change fundamentalVectorField J ξ a =
    (mfderiv J J (fun x ↦ g⁻¹ • x) (g • a))
      ((mfderiv J J (fun y ↦ g • y) a) (fundamentalVectorField J ξ a)) at h1
  rw [h1, h]; exact map_zero _

/-- **Infinitesimal stabilizer isomorphism.** -/
@[expose] def kerOrbitInfinitesimalEquiv [FiniteDimensional ℝ E] (g : G) {a b : S}
    (hga : g • a = b) :
    LinearMap.ker (TauCeti.orbitInfinitesimalLinearMap I J (G := G) a) ≃ₗ[ℝ]
      LinearMap.ker (TauCeti.orbitInfinitesimalLinearMap I J (G := G) b) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  subst hga
  have hAd : ∀ (k : G) (ξ : GroupLieAlgebra I G),
      Lie.adjointContinuousLinearMap (I := I) k
        (Lie.adjointContinuousLinearMap (I := I) k⁻¹ ξ) = ξ := fun k ξ ↦ by
    rw [← ContinuousLinearMap.comp_apply, ← Lie.adjointContinuousLinearMap_mul,
      mul_inv_cancel, Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply]
  refine
    { toFun := fun ξ ↦
        ⟨Lie.adjointContinuousLinearMap (I := I) g ξ.1,
          (mem_ker_orbitInfinitesimal_smul_iff g a ξ.1).2 ξ.2⟩
      invFun := fun η ↦
        ⟨Lie.adjointContinuousLinearMap (I := I) g⁻¹ η.1,
          (mem_ker_orbitInfinitesimal_smul_iff g a _).1 ((hAd g η.1).symm ▸ η.2)⟩
      left_inv := fun ξ ↦ by ext1; simpa only [inv_inv] using hAd g⁻¹ ξ.1
      right_inv := fun η ↦ by ext1; exact hAd g η.1
      map_add' := fun _ _ ↦ by ext1; exact map_add _ _ _
      map_smul' := fun _ _ ↦ by ext1; exact map_smul _ _ _ }

@[simp] theorem kerOrbitInfinitesimalEquiv_apply [FiniteDimensional ℝ E]
    (g : G) {a b : S} (hga : g • a = b)
    (ξ : LinearMap.ker (TauCeti.orbitInfinitesimalLinearMap I J (G := G) a)) :
    (kerOrbitInfinitesimalEquiv (I := I) (J := J) g hga ξ : GroupLieAlgebra I G) =
      Lie.adjointContinuousLinearMap (I := I) g ξ.1 := by
  subst hga; rfl

@[simp] theorem kerOrbitInfinitesimalEquiv_symm_apply [FiniteDimensional ℝ E]
    (g : G) {a b : S} (hga : g • a = b)
    (η : LinearMap.ker (TauCeti.orbitInfinitesimalLinearMap I J (G := G) b)) :
    ((kerOrbitInfinitesimalEquiv (I := I) (J := J) g hga).symm η : GroupLieAlgebra I G) =
      Lie.adjointContinuousLinearMap (I := I) g⁻¹ η.1 := by
  subst hga; rfl

/-- **Constancy of infinitesimal stabilizer dimension along an orbit.** -/
theorem finrank_ker_orbitInfinitesimal_eq [FiniteDimensional ℝ E]
    (g : G) {a b : S} (hga : g • a = b) :
    Module.finrank ℝ (LinearMap.ker (TauCeti.orbitInfinitesimalLinearMap I J (G := G) a)) =
      Module.finrank ℝ (LinearMap.ker (TauCeti.orbitInfinitesimalLinearMap I J (G := G) b)) :=
  (kerOrbitInfinitesimalEquiv (I := I) (J := J) g hga).finrank_eq

private lemma finrank_range_orbitInfinitesimal_eq
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (g : G) (p : S) :
    Module.finrank ℝ (LinearMap.range (TauCeti.orbitInfinitesimalLinearMap I J (G := G) (g • p))) =
      Module.finrank ℝ (LinearMap.range (TauCeti.orbitInfinitesimalLinearMap I J (G := G) p)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) :=
    (tangentSpaceCastModel I (1 : G)).toLinearEquiv.finiteDimensional
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (TauCeti.orbitInfinitesimalLinearMap I J (G := G) (g • p))
  have h2 := LinearMap.finrank_range_add_finrank_ker
    (TauCeti.orbitInfinitesimalLinearMap I J (G := G) p)
  have hk := finrank_ker_orbitInfinitesimal_eq (I := I) (J := J) g (rfl : g • p = g • p)
  omega

theorem surjective_orbitInfinitesimalLinearMap_of_transitive [IsManifold J ∞ S]
    [FiniteDimensional ℝ E] [I.Boundaryless] [LindelofSpace G]
    [FiniteDimensional ℝ F] [J.Boundaryless]
    (hG : ∀ a b : S, ∃ g : G, g • a = b) (p : S) :
    Function.Surjective (TauCeti.orbitInfinitesimalLinearMap I J (G := G) p) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have : FiniteDimensional ℝ (TangentSpace J p) :=
    (tangentSpaceCastModel J p).toLinearEquiv.finiteDimensional
  rw [← LinearMap.range_eq_top, Submodule.eq_top_iff_finrank_eq, finrank_tangentSpace (I := J) p]
  by_contra hne
  have hlt := lt_of_le_of_ne (Submodule.finrank_le _) hne
  let f : G → S := fun g ↦ g • p
  have hrank : ∀ g : G, Module.finrank ℝ (mfderiv I J f g).range < Module.finrank ℝ F := fun g ↦ by
    have hrange : (mfderiv I J f g).range =
        LinearMap.range (TauCeti.orbitInfinitesimalLinearMap I J (G := G) (g • p)) := by
      ext v
      have hv := SetLike.ext_iff.mp (TauCeti.range_mfderiv_smul_const (I := I) (I' := J) p g) v
      rw [LinearMap.mem_range, InfinitesimalAction.mem_orbitTangent_iff] at hv
      simpa only [LinearMap.mem_range, ContinuousLinearMap.coe_coe,
        InfinitesimalAction.fundamental_apply, TauCeti.orbitInfinitesimalLinearMap_apply] using hv
    rw [hrange, finrank_range_orbitInfinitesimal_eq (I := I) (J := J) g p]; exact hlt
  have hmeagre : IsMeagre (Set.range f) :=
    (ContMDiffSMul.contMDiff_smul_const p).isMeagre_range_of_finrank_mfderiv_lt le_rfl hrank
  have huniv : Set.range f = Set.univ := Set.eq_univ_iff_forall.2 (hG p)
  rw [huniv] at hmeagre
  let e := (chartAt H' p).transHomeomorph J.toHomeomorph
  have hmeagre_target : IsMeagre e.target := by
    simpa only [OpenPartialHomeomorph.image_source_eq_target] using
      e.isMeagre_image (hmeagre.mono (Set.subset_univ _)) Subset.rfl
  obtain ⟨_, hy, hyc⟩ := (dense_of_mem_residual hmeagre_target).inter_open_nonempty
    e.target e.open_target ⟨e p, e.map_source (mem_chart_source H' p)⟩
  exact hyc hy

/-- **Orbit--Stabilizer Dimension Theorem (`r = q + s`).** -/
theorem finrank_lieAlgebra_eq_finrank_isotropy_add_dim [IsManifold J ∞ S]
    [FiniteDimensional ℝ E] [I.Boundaryless] [LindelofSpace G]
    [FiniteDimensional ℝ F] [J.Boundaryless]
    (hG : ∀ a b : S, ∃ g : G, g • a = b) (p : S) :
    Module.finrank ℝ (GroupLieAlgebra I G) =
      Module.finrank ℝ (LinearMap.ker (TauCeti.orbitInfinitesimalLinearMap I J (G := G) p)) +
        Module.finrank ℝ (TangentSpace J p) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) :=
    (tangentSpaceCastModel I (1 : G)).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ (TangentSpace J p) :=
    (tangentSpaceCastModel J p).toLinearEquiv.finiteDimensional
  have hrk := LinearMap.finrank_range_add_finrank_ker
    (TauCeti.orbitInfinitesimalLinearMap I J (G := G) p)
  rw [LinearMap.range_eq_top.2 (surjective_orbitInfinitesimalLinearMap_of_transitive hG p),
    finrank_top] at hrk
  omega

theorem finrank_lieAlgebra_eq_finrank_isotropy_add_dim_of_isPretransitive [IsManifold J ∞ S]
    [FiniteDimensional ℝ E] [I.Boundaryless] [LindelofSpace G]
    [FiniteDimensional ℝ F] [J.Boundaryless] [MulAction.IsPretransitive G S] (p : S) :
    Module.finrank ℝ (GroupLieAlgebra I G) =
      Module.finrank ℝ (LinearMap.ker (TauCeti.orbitInfinitesimalLinearMap I J (G := G) p)) +
        Module.finrank ℝ (TangentSpace J p) :=
  finrank_lieAlgebra_eq_finrank_isotropy_add_dim (fun a b ↦ MulAction.exists_smul_eq G a b) p

end InfinitesimalOrbitStabilizer

/-! #### Smooth Lie-Group Isometry Action Bridge (Lemma 4.3) -/

section LieIsometryActionBridge

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H' G] [Group G]
  [MulAction G M]

omit [TopologicalSpace G] in
/-- When a group `G` acts by isometries via `ρ : G →* PseudoRiemannianIsometry g`, membership in
`MulAction.stabilizer G p` corresponds to `ρ γ` lying in `isotropySubgroup ⊤ p`. -/
theorem mem_stabilizer_iff_mem_isotropySubgroup_top
    (ρ : G →* PseudoRiemannianIsometry g) (hρ : ∀ (γ : G) (x : M), (ρ γ) x = γ • x)
    (p : M) (γ : G) :
    γ ∈ MulAction.stabilizer G p ↔
      (⟨ρ γ, Subgroup.mem_top _⟩ : (⊤ : Subgroup (PseudoRiemannianIsometry g))) ∈
        isotropySubgroup (⊤ : Subgroup (PseudoRiemannianIsometry g)) p := by
  rw [MulAction.mem_stabilizer_iff, mem_isotropySubgroup_iff]
  exact iff_of_eq (congrArg (· = p) (hρ γ p)).symm

omit [TopologicalSpace G] in
/-- `MulAction.stabilizer G p` equals the preimage of `isotropySubgroup ⊤ p` under `ρ`. -/
theorem stabilizer_eq_comap_isotropySubgroup_top
    (ρ : G →* PseudoRiemannianIsometry g) (hρ : ∀ (γ : G) (x : M), (ρ γ) x = γ • x) (p : M) :
    MulAction.stabilizer G p =
      (isotropySubgroup (⊤ : Subgroup (PseudoRiemannianIsometry g)) p).comap
        (ρ.codRestrict ⊤ fun _ ↦ Subgroup.mem_top _) := by
  ext γ; exact mem_stabilizer_iff_mem_isotropySubgroup_top ρ hρ p γ

omit [TopologicalSpace G] in
/-- `MulAction.stabilizer G p` equals the preimage of `isotropySubgroup ρ.range p` under
`ρ.rangeRestrict`. -/
theorem stabilizer_eq_comap_isotropySubgroup_range
    (ρ : G →* PseudoRiemannianIsometry g) (hρ : ∀ (γ : G) (x : M), (ρ γ) x = γ • x) (p : M) :
    MulAction.stabilizer G p = (isotropySubgroup ρ.range p).comap ρ.rangeRestrict := by
  ext γ
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_comap, mem_isotropySubgroup_iff]
  exact iff_of_eq (congrArg (· = p) (hρ γ p)).symm

/-- When `ρ : G →* PseudoRiemannianIsometry g` is faithful (`Function.Injective ρ`),
`MulAction.stabilizer G p` is isomorphic as a group to `isotropySubgroup ρ.range p`. -/
def stabilizerMulEquivIsotropySubgroup
    (ρ : G →* PseudoRiemannianIsometry g) (hρ : ∀ (γ : G) (x : M), (ρ γ) x = γ • x)
    (hρ_inj : Function.Injective ρ) (p : M) :
    MulAction.stabilizer G p ≃* isotropySubgroup ρ.range p where
  toFun γ := ⟨⟨ρ γ, ⟨γ, rfl⟩⟩, by
    rw [mem_isotropySubgroup_iff, hρ]; exact MulAction.mem_stabilizer_iff.1 γ.2⟩
  invFun ψ := ⟨Classical.choose ψ.1.2, by
    rw [MulAction.mem_stabilizer_iff, ← hρ]
    rw [Classical.choose_spec ψ.1.2]; exact (mem_isotropySubgroup_iff ρ.range p ψ.1).1 ψ.2⟩
  left_inv γ := by
    ext1; apply hρ_inj; exact Classical.choose_spec (⟨γ.1, rfl⟩ : ∃ x, ρ x = ρ γ.1)
  right_inv ψ := by ext1; ext1; exact Classical.choose_spec ψ.1.2
  map_mul' γ₁ γ₂ := by ext1; ext1; exact ρ.map_mul γ₁.1 γ₂.1

/-- Conjugation isomorphism `MulAction.stabilizer G b ≃* MulAction.stabilizer G a` along a
group action equality `γ • a = b`. -/
@[expose] def stabilizerEquivOfEq (γ : G) {a b : M} (hγ : γ • a = b) :
    MulAction.stabilizer G b ≃* MulAction.stabilizer G a where
  toFun k := ⟨γ⁻¹ * k * γ, by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hγ,
      MulAction.mem_stabilizer_iff.1 k.2, ← hγ, inv_smul_smul]⟩
  invFun k := ⟨γ * k * γ⁻¹, by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, ← hγ, inv_smul_smul,
      MulAction.mem_stabilizer_iff.1 k.2]⟩
  left_inv k := by ext1; group
  right_inv k := by ext1; group
  map_mul' k₁ k₂ := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

omit [TopologicalSpace M] [TopologicalSpace G] in
@[simp] theorem stabilizerEquivOfEq_apply (γ : G) {a b : M} (hγ : γ • a = b)
    (k : MulAction.stabilizer G b) :
    ((stabilizerEquivOfEq γ hγ k : MulAction.stabilizer G a) : G) = γ⁻¹ * (k : G) * γ := rfl

omit [TopologicalSpace M] [TopologicalSpace G] in
@[simp] theorem stabilizerEquivOfEq_symm_apply (γ : G) {a b : M} (hγ : γ • a = b)
    (k : MulAction.stabilizer G a) :
    (((stabilizerEquivOfEq γ hγ).symm k : MulAction.stabilizer G b) : G) = γ * (k : G) * γ⁻¹ :=
  rfl

omit [IsManifold I ∞ M] in
/-- For a smooth action of a finite-dimensional real Lie group `G` on a `T₁` manifold `M`, every
point stabilizer `MulAction.stabilizer G p` is an embedded Lie subgroup of `G`. -/
theorem isEmbeddedLieSubgroup_stabilizer_of_contMDiffSMul
    [LieGroup J ∞ G] [FiniteDimensional ℝ E'] [ContMDiffSMul J I ∞ G M] [T1Space M] (p : M) :
    TauCeti.Lie.IsEmbeddedLieSubgroup (I := J) (MulAction.stabilizer G p) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := J) (I' := I) ∞
  exact TauCeti.Lie.isEmbeddedLieSubgroup_stabilizer (I := J) p

/-- Preimage of the isotropy subgroup `isotropySubgroup ⊤ p` under a smooth Lie-group isometry
representation `ρ : G →* PseudoRiemannianIsometry g` is an embedded Lie subgroup of `G`. -/
theorem isEmbeddedLieSubgroup_comap_isotropySubgroup_top
    [LieGroup J ∞ G] [FiniteDimensional ℝ E'] [ContMDiffSMul J I ∞ G M] [T1Space M]
    (ρ : G →* PseudoRiemannianIsometry g) (hρ : ∀ (γ : G) (x : M), (ρ γ) x = γ • x) (p : M) :
    TauCeti.Lie.IsEmbeddedLieSubgroup (I := J)
      ((isotropySubgroup (⊤ : Subgroup (PseudoRiemannianIsometry g)) p).comap
        (ρ.codRestrict ⊤ fun _ ↦ Subgroup.mem_top _)) := by
  rw [← stabilizer_eq_comap_isotropySubgroup_top ρ hρ p]
  exact isEmbeddedLieSubgroup_stabilizer_of_contMDiffSMul (I := I) (J := J) p

omit [TopologicalSpace G] in
/-- On a subset `S ⊆ M` where `ρ.range` acts transitively, all point stabilizers
`MulAction.stabilizer G p` for `p ∈ S` are isomorphic as groups. -/
theorem nonempty_stabilizer_mulEquiv_of_actsTransitivelyOn
    (ρ : G →* PseudoRiemannianIsometry g) (hρ : ∀ (γ : G) (x : M), (ρ γ) x = γ • x)
    {S : Set M} (hS : ActsTransitivelyOn ρ.range S) {a b : M} (ha : a ∈ S) (hb : b ∈ S) :
    Nonempty (MulAction.stabilizer G a ≃* MulAction.stabilizer G b) := by
  obtain ⟨φ, ⟨γ, hγ⟩, hφ⟩ := hS.2 b hb a ha
  refine ⟨stabilizerEquivOfEq γ ?_⟩
  rw [← hρ, hγ]; exact hφ

section StabilizerLieAlgebra

variable [LieGroup J ∞ G] [FiniteDimensional ℝ E'] [T2Space G]
  [CompleteSpace E] [T2Space M] [BoundarylessManifold I M] [ContMDiffSMul J I ∞ G M]

/-- Lie algebra isomorphism between `TauCeti.Lie.lieSubalgebraOfSubgroup (MulAction.stabilizer G p)`
and the infinitesimal isotropy Lie subalgebra `(InfinitesimalAction.fundamental J G I M).isotropy p`
of a smooth Lie-group action. -/
def lieSubalgebraOfSubgroupStabilizerLieEquivIsotropy (p : M) :
    TauCeti.Lie.lieSubalgebraOfSubgroup (I := J) (MulAction.stabilizer G p) ≃ₗ⁅ℝ⁆
      (InfinitesimalAction.fundamental J G I M).isotropy p :=
  let h₁ : J.IsInteriorPoint (1 : G) := ContMDiffMul.isInteriorPoint (I := J) (n := ∞) (by simp) 1
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := J) (G := G) h₁
  { toFun := fun X ↦ ⟨e X.1, by
      have hX := X.2
      rwa [SetLike.ext_iff.mp (TauCeti.Lie.lieSubalgebraOfSubgroup_stabilizer
        (I := J) (I' := I) h₁ p) X.1, LieSubalgebra.mem_comap, LieEquiv.coe_toLieHom] at hX⟩
    invFun := fun ξ ↦ ⟨e.symm ξ.1, by
      rw [SetLike.ext_iff.mp (TauCeti.Lie.lieSubalgebraOfSubgroup_stabilizer
          (I := J) (I' := I) h₁ p) (e.symm ξ.1),
        LieSubalgebra.mem_comap, LieEquiv.coe_toLieHom, e.apply_symm_apply]
      exact ξ.2⟩
    left_inv := fun X ↦ Subtype.ext (e.symm_apply_apply X.1)
    right_inv := fun ξ ↦ Subtype.ext (e.apply_symm_apply ξ.1)
    map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
    map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _)
    map_lie' := fun {x y} ↦ Subtype.ext (e.map_lie x.1 y.1) }

/-- Linear isomorphism identifying `TauCeti.Lie.lieSubalgebraOfSubgroup (MulAction.stabilizer G p)`
with `LinearMap.ker (TauCeti.orbitInfinitesimalLinearMap J I p)`. -/
def lieSubalgebraOfSubgroupStabilizerEquivKerOrbit (p : M) :
    TauCeti.Lie.lieSubalgebraOfSubgroup (I := J) (MulAction.stabilizer G p) ≃ₗ[ℝ]
      LinearMap.ker (TauCeti.orbitInfinitesimalLinearMap J I (G := G) p) :=
  have heq : ((InfinitesimalAction.fundamental J G I M).isotropy p).toSubmodule =
      LinearMap.ker (TauCeti.orbitInfinitesimalLinearMap J I (G := G) p) := by
    ext ξ
    simp only [LieSubalgebra.mem_toSubmodule, InfinitesimalAction.mem_isotropy_iff,
      InfinitesimalAction.fundamental_apply, LinearMap.mem_ker,
      TauCeti.orbitInfinitesimalLinearMap_apply]
  (lieSubalgebraOfSubgroupStabilizerLieEquivIsotropy (I := I) (J := J) p).toLinearEquiv.trans
    (LinearEquiv.ofEq _ _ heq)

/-- Dimension equality between the Lie algebra of the embedded stabilizer subgroup and the
infinitesimal isotropy kernel `ker (orbitInfinitesimalLinearMap J I p)`. -/
theorem finrank_lieSubalgebraOfSubgroup_stabilizer_eq (p : M) :
    Module.finrank ℝ
        (TauCeti.Lie.lieSubalgebraOfSubgroup (I := J) (MulAction.stabilizer G p)) =
      Module.finrank ℝ (LinearMap.ker (TauCeti.orbitInfinitesimalLinearMap J I (G := G) p)) :=
  (lieSubalgebraOfSubgroupStabilizerEquivKerOrbit (I := I) (J := J) p).finrank_eq

/-- Bridge equating the Lie-algebra dimension of the pullback of `isotropySubgroup ⊤ p` along
`ρ : G →* PseudoRiemannianIsometry g` to the infinitesimal isotropy kernel dimension. -/
theorem finrank_lieSubalgebraOfSubgroup_comap_isotropySubgroup_top_eq
    (ρ : G →* PseudoRiemannianIsometry g) (hρ : ∀ (γ : G) (x : M), (ρ γ) x = γ • x) (p : M) :
    Module.finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := J)
        ((isotropySubgroup (⊤ : Subgroup (PseudoRiemannianIsometry g)) p).comap
          (ρ.codRestrict ⊤ fun _ ↦ Subgroup.mem_top _))) =
      Module.finrank ℝ (LinearMap.ker (TauCeti.orbitInfinitesimalLinearMap J I (G := G) p)) := by
  rw [← stabilizer_eq_comap_isotropySubgroup_top ρ hρ p]
  exact finrank_lieSubalgebraOfSubgroup_stabilizer_eq (I := I) (J := J) p

/-- **Constancy of stabilizer Lie algebra along `G`-orbits** (Lemma 4.3, smooth Lie-group level). -/
def lieSubalgebraOfSubgroupStabilizerLieEquivOfEq (γ : G) {a b : M} (hγ : γ • a = b) :
    TauCeti.Lie.lieSubalgebraOfSubgroup (I := J) (MulAction.stabilizer G a) ≃ₗ⁅ℝ⁆
      TauCeti.Lie.lieSubalgebraOfSubgroup (I := J) (MulAction.stabilizer G b) := by
  subst hγ
  have had := LieSubalgebra.equivMapOfInjective
    (Lie.tangentAd (I := J) γ : GroupLieAlgebra J G →ₗ⁅ℝ⁆ GroupLieAlgebra J G)
    ((InfinitesimalAction.fundamental J G I M).isotropy a)
    (Lie.tangentAd (I := J) γ).injective
  have heq := LieEquiv.ofEq _ _
    (congrArg SetLike.coe (TauCeti.isotropy_fundamental_smul (I := J) (I' := I) γ a).symm)
  exact (lieSubalgebraOfSubgroupStabilizerLieEquivIsotropy (I := I) (J := J) a).trans
    ((had.trans heq).trans
      (lieSubalgebraOfSubgroupStabilizerLieEquivIsotropy (I := I) (J := J) (γ • a)).symm)

omit [TopologicalSpace M] [T2Space M] in
/-- **Constancy of stabilizer Lie-algebra dimension along `G`-orbits** (Lemma 4.3). -/
theorem finrank_lieSubalgebraOfSubgroup_stabilizer_eq_of_eq (γ : G) {a b : M} (hγ : γ • a = b) :
    Module.finrank ℝ
        (TauCeti.Lie.lieSubalgebraOfSubgroup (I := J) (MulAction.stabilizer G a)) =
      Module.finrank ℝ
        (TauCeti.Lie.lieSubalgebraOfSubgroup (I := J) (MulAction.stabilizer G b)) := by
  subst hγ
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj,
    TauCeti.Lie.lieSubalgebraOfSubgroup_map_conj (I := J) γ]
  exact (LieSubalgebra.equivMapOfInjective (TauCeti.Lie.Ad (I := J) γ).toLieHom
    (TauCeti.Lie.lieSubalgebraOfSubgroup (I := J) (MulAction.stabilizer G a))
    (TauCeti.Lie.Ad (I := J) γ).injective).toLinearEquiv.finrank_eq

/-- **Lemma 4.3 (stabilizer Lie-algebra isomorphism on surfaces of transitivity)**: when a
smooth Lie-group isometry representation `ρ : G →* PseudoRiemannianIsometry g` has `ρ.range`
acting transitively on `S ⊆ M`, all embedded stabilizer Lie algebras along `S` are isomorphic. -/
theorem nonempty_lieSubalgebraOfSubgroup_stabilizer_lieEquiv_of_actsTransitivelyOn
    (ρ : G →* PseudoRiemannianIsometry g) (hρ : ∀ (γ : G) (x : M), (ρ γ) x = γ • x)
    {S : Set M} (hS : ActsTransitivelyOn ρ.range S) {a b : M} (ha : a ∈ S) (hb : b ∈ S) :
    Nonempty (TauCeti.Lie.lieSubalgebraOfSubgroup (I := J) (MulAction.stabilizer G a) ≃ₗ⁅ℝ⁆
      TauCeti.Lie.lieSubalgebraOfSubgroup (I := J) (MulAction.stabilizer G b)) := by
  obtain ⟨φ, ⟨γ, hγ⟩, hφ⟩ := hS.2 a ha b hb
  refine ⟨lieSubalgebraOfSubgroupStabilizerLieEquivOfEq (I := I) (J := J) γ ?_⟩
  rw [← hρ, hγ]; exact hφ

/-- **Lemma 4.3 (constancy of `dim Stab(p)` on surfaces of transitivity)**: when `ρ.range` acts
transitively on `S ⊆ M`, `Module.finrank ℝ (lieSubalgebraOfSubgroup (MulAction.stabilizer G p))`
is constant for all `p ∈ S`. -/
theorem finrank_lieSubalgebraOfSubgroup_stabilizer_eq_of_actsTransitivelyOn
    (ρ : G →* PseudoRiemannianIsometry g) (hρ : ∀ (γ : G) (x : M), (ρ γ) x = γ • x)
    {S : Set M} (hS : ActsTransitivelyOn ρ.range S) {a b : M} (ha : a ∈ S) (hb : b ∈ S) :
    Module.finrank ℝ
        (TauCeti.Lie.lieSubalgebraOfSubgroup (I := J) (MulAction.stabilizer G a)) =
      Module.finrank ℝ
        (TauCeti.Lie.lieSubalgebraOfSubgroup (I := J) (MulAction.stabilizer G b)) := by
  obtain ⟨e⟩ := nonempty_lieSubalgebraOfSubgroup_stabilizer_lieEquiv_of_actsTransitivelyOn
    (I := I) (J := J) ρ hρ hS ha hb
  exact e.toLinearEquiv.finrank_eq

end StabilizerLieAlgebra

/-- **Orbit--Stabilizer Dimension Theorem (`r = q + s`)** expressed directly in terms of the
Lie algebra `TauCeti.Lie.lieSubalgebraOfSubgroup (MulAction.stabilizer G p)` of the embedded
stabilizer subgroup. -/
theorem finrank_lieAlgebra_eq_finrank_lieSubalgebra_stabilizer_add_dim
    [LieGroup J ∞ G] [FiniteDimensional ℝ E'] [T2Space G]
    [FiniteDimensional ℝ E] [I.Boundaryless] [J.Boundaryless]
    [T2Space M] [LindelofSpace G] [ContMDiffSMul J I ∞ G M]
    (hG : ∀ a b : M, ∃ γ : G, γ • a = b) (p : M) :
    Module.finrank ℝ (GroupLieAlgebra J G) =
      Module.finrank ℝ
          (TauCeti.Lie.lieSubalgebraOfSubgroup (I := J) (MulAction.stabilizer G p)) +
        Module.finrank ℝ (TangentSpace I p) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [finrank_lieSubalgebraOfSubgroup_stabilizer_eq (I := I) (J := J) p]
  exact finrank_lieAlgebra_eq_finrank_isotropy_add_dim (I := J) (J := I) hG p

end LieIsometryActionBridge

end Papers.arxiv_2408_04938

end
