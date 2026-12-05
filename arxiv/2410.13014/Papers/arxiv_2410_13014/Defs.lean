module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Velibor Bojković, Jovana Nikolić, Mladen
   Zekić, "A note on rational surgeries on a Hopf link", arXiv:2410.13014 (v1),
   https://arxiv.org/abs/2410.13014, DOI: https://doi.org/10.21136/CMJ.2023.0144-22. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13014/README.md.
-/

public import PaperLib.LowDimTopology.DehnSurgery.LinkFilling
public import PaperLib.LowDimTopology.ThreeManifold.SolidTorusNeighborhood.HopfShell
public import Papers.arxiv_2410_13014.ContinuedFraction
public import TauCeti.LowDimTopology.DehnSurgery.Existence
public import TauCeti.LowDimTopology.DehnSurgery.LensSpace
import PaperLib.LowDimTopology.DehnSurgery.UnknotCosmetic
import PaperLib.Topology.SurfaceMappingClass.TorusBaer

/-!
# Hopf Link Surgery Carriers, Preferred Framing, and Lens Space Models

This module establishes the topological carriers, Seifert framing identities, boundary-slope
parametrization, lens space models, and complete unknot Dehn surgery realization used to formalize
rational surgeries on a Hopf link in $\mathbb{S}^3$.

## Main declarations

* `framingNumber_hopfSolidTorus_eq_zero`, `preferredFramedBoundaryTorus_hopfSolidTorus_eq`,
  `preferredFramedBoundaryTorus_hopfSolidTorus_value_eq`: unconditional proofs that both components
  of `LowDimTopology.hopfSolidTorus` in $\mathbb{S}^3$ have Seifert framing number `0`, so surgery
  coefficients in the preferred Seifert framing coincide with standard boundary framing values.
* `hopfSlope`, `hopfSlopes`, `hopfSurgerySpace`, `hopfSurgeryFilling`,
  `nonempty_homeomorph_of_hopfLinkDehnFilling`: slope parametrization on the Hopf link boundary
  tori, canonical Hopf link surgery 3-manifold, and unconditional uniqueness of Hopf link Dehn
  fillings up to homeomorphism.
* `value_fillingSlope`, `value_fillingSlope_trans_torusHomeomorph`,
  `value_fillingSlope_trans_prodComm`: Möbius action formulas for Dehn filling slope values on an
  arbitrary solid torus neighborhood in a Hausdorff space.
* `rolfsenLensUnit`, `rolfsenLensWeights`, `lensSpaceNegSecondHomeomorph`,
  `LensSpaceManifold`, `lensSpaceManifoldHomeomorphLensSpace`,
  `lensSpaceManifoldZeroHomeomorph`, `lensSpaceManifoldHomeomorphSphere`,
  `lensSpaceManifoldCongrMod`, `lensSpaceManifoldNeg`: unified lens space carrier $L(a, b)$ for all
  coprime integer pairs $(a, b)$, including the special cases $L(1, 0) \cong \mathbb{S}^3$ and
  $L(0, 1) \cong \mathbb{S}^2 \times \mathbb{S}^1$, together with complex-conjugation, congruence,
  and sign-negation homeomorphisms.
* `IsLensSpaceManifold`, `IsLensSpaceSurgery`: predicates characterizing lens spaces (including
  $\mathbb{S}^3$ and $\mathbb{S}^2 \times \mathbb{S}^1$) and lens space link surgeries up to
  homeomorphism.
* `unknotLensSpaceManifoldDehnFilling`, `nonempty_dehnFilling_unknot_lensSpaceManifold`,
  `nonempty_homeomorph_lensSpaceManifold_of_unknot_slopeValue`: existence and homeomorphism
  uniqueness identifying every $(a, b)$-slope Dehn surgery on the standard unknot in $\mathbb{S}^3$
  with $L(a, b)$ for all coprime integers $(a, b)$.

## Source correspondence

* `arXiv:2410.13014v1`, Section 1, lines 55–60: definition of lens space surgery, including
  $L(1, 0) = \mathbb{S}^3$ and $L(0, 1) = \mathbb{S}^2 \times \mathbb{S}^1$, and framing of the
  Hopf link in $\mathbb{S}^3$.
* `arXiv:2410.13014v1`, Section 1, lines 84–87, line 174
  ($L(p, q) \cong L(p, q')$ for $q \equiv q' \pmod p$), and Section 3, line 406
  ($L(1, 0) \cong L(1, -1) \cong \mathbb{S}^3$).

## Formalization Notes

None.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_13014

open Metric Set Function Topology Matrix PaperLib.LowDimTopology TauCeti
open scoped OnePoint

/-! ### 1. Unconditional Seifert framing, filling-slope Möbius formula, and Hopf surgery space -/

private theorem isZero_s3_h1 :
    CategoryTheory.Limits.IsZero
      ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj
        (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
  TauCeti.isZero_reducedSingularHomologyFunctor_one_sphere_euclideanSpace_fin_four
    (ModuleCat.of ℤ ℤ)

private theorem isZero_s3_h2 :
    CategoryTheory.Limits.IsZero
      ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj
        (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
  TauCeti.isZero_reducedSingularHomologyFunctor_two_sphere_euclideanSpace_fin_four
    (ModuleCat.of ℤ ℤ)

/-- Unconditional vanishing of the Seifert framing number of component `i` of
`LowDimTopology.hopfSolidTorus` in the unit 3-sphere. -/
theorem framingNumber_hopfSolidTorus_eq_zero (i : Fin 2) :
    (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i).framingNumber
      (TauCeti.isZero_reducedSingularHomologyFunctor_one_sphere_euclideanSpace_fin_four
        (ModuleCat.of ℤ ℤ))
      (TauCeti.isZero_reducedSingularHomologyFunctor_two_sphere_euclideanSpace_fin_four
        (ModuleCat.of ℤ ℤ)) = 0 :=
  PaperLib.LowDimTopology.framingNumber_hopfSolidTorus isZero_s3_h1 isZero_s3_h2 i

/-- Unconditional equality between the preferred Seifert-framed boundary torus and the standard
framed boundary torus of component `i` of `LowDimTopology.hopfSolidTorus`. -/
theorem preferredFramedBoundaryTorus_hopfSolidTorus_eq (i : Fin 2) :
    (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i).preferredFramedBoundaryTorus
      (TauCeti.isZero_reducedSingularHomologyFunctor_one_sphere_euclideanSpace_fin_four
        (ModuleCat.of ℤ ℤ))
      (TauCeti.isZero_reducedSingularHomologyFunctor_two_sphere_euclideanSpace_fin_four
        (ModuleCat.of ℤ ℤ)) =
      (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i).framedBoundaryTorus :=
  PaperLib.LowDimTopology.preferredFramedBoundaryTorus_hopfSolidTorus isZero_s3_h1 isZero_s3_h2 i

/-- Unconditional equality between preferred Seifert-framing slope values and standard boundary
framing slope values on component `i` of `LowDimTopology.hopfSolidTorus`. -/
theorem preferredFramedBoundaryTorus_hopfSolidTorus_value_eq (i : Fin 2)
    (s : Slope
      (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i).framedBoundaryTorus.H) :
    ((isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i).preferredFramedBoundaryTorus
      (TauCeti.isZero_reducedSingularHomologyFunctor_one_sphere_euclideanSpace_fin_four
        (ModuleCat.of ℤ ℤ))
      (TauCeti.isZero_reducedSingularHomologyFunctor_two_sphere_euclideanSpace_fin_four
        (ModuleCat.of ℤ ℤ))).value s =
      (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i).framedBoundaryTorus.value s :=
  PaperLib.LowDimTopology.preferredFramedBoundaryTorus_hopfSolidTorus_value
    isZero_s3_h1 isZero_s3_h2 i s

/-- Boundary slope on component `i` of `LowDimTopology.hopfSolidTorus` corresponding to the
projective rational surgery coefficient `x : OnePoint ℚ`. -/
noncomputable def hopfSlope (i : Fin 2) (x : OnePoint ℚ) :
    Slope (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i).framedBoundaryTorus.H :=
  (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i).framedBoundaryTorus.slopeEquiv.symm x

/-- Definitional unfolding of `hopfSlope`. -/
theorem hopfSlope_def (i : Fin 2) (x : OnePoint ℚ) :
    hopfSlope i x =
      (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i
        ).framedBoundaryTorus.slopeEquiv.symm x := by
  unfold hopfSlope
  rfl

/-- Family of boundary slopes on the two components of `LowDimTopology.hopfSolidTorus` associated
with projective rational surgery coefficients `x₀, x₁ : OnePoint ℚ`. -/
noncomputable def hopfSlopes (x₀ x₁ : OnePoint ℚ) :
    ∀ i : Fin 2,
      Slope (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i).framedBoundaryTorus.H
  | 0 => hopfSlope 0 x₀
  | 1 => hopfSlope 1 x₁

/-- Definitional unfolding of `hopfSlopes`. -/
theorem hopfSlopes_def (x₀ x₁ : OnePoint ℚ) (i : Fin 2) :
    hopfSlopes x₀ x₁ i = match i with
      | 0 => hopfSlope 0 x₀
      | 1 => hopfSlope 1 x₁ := by
  fin_cases i <;> rfl

/-- Evaluation of `hopfSlopes` on component `0`. -/
@[simp] theorem hopfSlopes_zero (x₀ x₁ : OnePoint ℚ) :
    hopfSlopes x₀ x₁ 0 = hopfSlope 0 x₀ := by
  rw [hopfSlopes_def]

/-- Evaluation of `hopfSlopes` on component `1`. -/
@[simp] theorem hopfSlopes_one (x₀ x₁ : OnePoint ℚ) :
    hopfSlopes x₀ x₁ 1 = hopfSlope 1 x₁ := by
  rw [hopfSlopes_def]

/-- The boundary slope `hopfSlope i x` has standard framing value `x`. -/
@[simp] theorem value_hopfSlope (i : Fin 2) (x : OnePoint ℚ) :
    (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i).framedBoundaryTorus.value
      (hopfSlope i x) = x := by
  rw [hopfSlope_def, ← FramedBoundaryTorus.slopeEquiv_apply, Equiv.apply_symm_apply]

/-- Injectivity characterization of `hopfSlope i`. -/
@[simp] theorem hopfSlope_inj {i : Fin 2} {x y : OnePoint ℚ} :
    hopfSlope i x = hopfSlope i y ↔ x = y :=
  ⟨fun h ↦ by
      have hv := congrArg
        (fun s ↦ (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i
          ).framedBoundaryTorus.value s) h
      simpa [value_hopfSlope] using hv,
    fun h ↦ congrArg (hopfSlope i) h⟩

/-- Surgery coefficient `∞` corresponds to the meridian slope on component `i` of the Hopf link. -/
@[simp] theorem hopfSlope_infty_eq_meridian (i : Fin 2) :
    hopfSlope i ∞ =
      (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i
        ).framedBoundaryTorus.meridian := by
  apply (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i
    ).framedBoundaryTorus.slopeEquiv.injective
  rw [FramedBoundaryTorus.slopeEquiv_apply, FramedBoundaryTorus.slopeEquiv_apply,
    value_hopfSlope, FramedBoundaryTorus.value_meridian]

/-- Surgery coefficient `0` corresponds to the longitude slope on component `i` of the Hopf link. -/
@[simp] theorem hopfSlope_zero_eq_longitude (i : Fin 2) :
    hopfSlope i ((0 : ℚ) : OnePoint ℚ) =
      (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i
        ).framedBoundaryTorus.longitude := by
  apply (isSolidTorusLinkNeighborhood_hopfSolidTorus.neighborhood i
    ).framedBoundaryTorus.slopeEquiv.injective
  rw [FramedBoundaryTorus.slopeEquiv_apply, FramedBoundaryTorus.slopeEquiv_apply,
    value_hopfSlope, FramedBoundaryTorus.value_longitude]

/-- For any solid torus neighborhood `h` in a Hausdorff space and any boundary gluing
self-homeomorphism `g` of `Circle × Circle`, the value of `h.fillingSlope g` equals the Möbius
image of `∞` under the homology matrix `Homeomorph.torusMatrixHom g`. -/
theorem value_fillingSlope {X : Type} [TopologicalSpace X] [T2Space X]
    {f : Circle → X} {Φ : SolidTorus → X} (h : IsSolidTorusNeighborhood f Φ)
    (g : Circle × Circle ≃ₜ Circle × Circle) :
    h.framedBoundaryTorus.value (h.fillingSlope g) =
      glMobius (Homeomorph.torusMatrixHom g) ∞ := by
  have hiso := Homeomorph.torusDehnNielsenBaerProperty_proved.isotopic_torusMatrixHom g
  rw [h.fillingSlope_eq_of_homotopic hiso.homotopic,
    h.fillingSlope_torusHomeomorph (Homeomorph.torusMatrixHom g)]
  change (FramedBoundaryTorus.ofHomeomorph h.exteriorFrontierHomeomorph).value
      (Slope.mk (FramedBoundaryTorus.torusCurveClass h.exteriorFrontierHomeomorph
        (Homeomorph.torusMatrixHom g 0 0) (Homeomorph.torusMatrixHom g 1 0)) _) = _
  rw [FramedBoundaryTorus.value_mk_torusCurveClass h.exteriorFrontierHomeomorph
      ((Homeomorph.torusMatrixHom g).isCoprime_col 0),
    glMobius_infty]

/-- For any solid torus neighborhood `h` in a Hausdorff space and `B : GL (Fin 2) ℤ`, the value of
`h.fillingSlope B.torusHomeomorph` is `glMobius B ∞`. -/
@[simp] theorem value_fillingSlope_torusHomeomorph {X : Type} [TopologicalSpace X] [T2Space X]
    {f : Circle → X} {Φ : SolidTorus → X} (h : IsSolidTorusNeighborhood f Φ)
    (B : GL (Fin 2) ℤ) :
    h.framedBoundaryTorus.value (h.fillingSlope B.torusHomeomorph) = glMobius B ∞ := by
  rw [value_fillingSlope, Homeomorph.torusMatrixHom_torusHomeomorph]

/-- Post-composing a torus gluing `g` with `B.torusHomeomorph` transforms the filling-slope value
by the Möbius action `glMobius B`. -/
theorem value_fillingSlope_trans_torusHomeomorph {X : Type} [TopologicalSpace X] [T2Space X]
    {f : Circle → X} {Φ : SolidTorus → X} (h : IsSolidTorusNeighborhood f Φ)
    (g : Circle × Circle ≃ₜ Circle × Circle) (B : GL (Fin 2) ℤ) :
    h.framedBoundaryTorus.value (h.fillingSlope (g.trans B.torusHomeomorph)) =
      glMobius B (h.framedBoundaryTorus.value (h.fillingSlope g)) := by
  have hmul : g.trans B.torusHomeomorph = B.torusHomeomorph * g := rfl
  rw [value_fillingSlope, value_fillingSlope, hmul, map_mul,
    Homeomorph.torusMatrixHom_torusHomeomorph, glMobius_mul]

/-- Post-composing a torus gluing `g` with the factor swap `Homeomorph.prodComm Circle Circle`
inverts the filling-slope value via `projInv`. -/
theorem value_fillingSlope_trans_prodComm {X : Type} [TopologicalSpace X] [T2Space X]
    {f : Circle → X} {Φ : SolidTorus → X} (h : IsSolidTorusNeighborhood f Φ)
    (g : Circle × Circle ≃ₜ Circle × Circle) :
    h.framedBoundaryTorus.value (h.fillingSlope (g.trans (Homeomorph.prodComm Circle Circle))) =
      projInv (h.framedBoundaryTorus.value (h.fillingSlope g)) := by
  have hswap : (cfStepGL 0).torusHomeomorph = Homeomorph.prodComm Circle Circle := by
    rw [← Matrix.GeneralLinearGroup.torusHomeomorph_swap]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.swap]
  rw [← hswap, value_fillingSlope_trans_torusHomeomorph, glMobius_cfStepGL_zero]

/-- Canonical closed 3-manifold obtained by Dehn surgery on `LowDimTopology.hopfSolidTorus` with
projective rational surgery coefficients `x₀, x₁ : OnePoint ℚ`. -/
noncomputable def hopfSurgerySpace (x₀ x₁ : OnePoint ℚ) : Type :=
  isSolidTorusLinkNeighborhood_hopfSolidTorus.linkDehnFillingSpace fun i ↦
    (Classical.choose
      (isSolidTorusLinkNeighborhood_hopfSolidTorus.exists_linkDehnFilling
        (hopfSlopes x₀ x₁)) i).torusHomeomorph

/-- Definitional unfolding of `hopfSurgerySpace`. -/
theorem hopfSurgerySpace_def (x₀ x₁ : OnePoint ℚ) :
    hopfSurgerySpace x₀ x₁ =
      (isSolidTorusLinkNeighborhood_hopfSolidTorus.linkDehnFillingSpace fun i ↦
        (Classical.choose
          (isSolidTorusLinkNeighborhood_hopfSolidTorus.exists_linkDehnFilling
            (hopfSlopes x₀ x₁)) i).torusHomeomorph : Type) := by
  unfold hopfSurgerySpace
  rfl

/-- Topological space structure on `hopfSurgerySpace x₀ x₁`. -/
noncomputable instance instTopologicalSpaceHopfSurgerySpace (x₀ x₁ : OnePoint ℚ) :
    TopologicalSpace (hopfSurgerySpace x₀ x₁) :=
  TopologicalSpace.induced (Equiv.cast (hopfSurgerySpace_def x₀ x₁)) inferInstance

private noncomputable def hopfSurgerySpaceHomeomorph (x₀ x₁ : OnePoint ℚ) :
    hopfSurgerySpace x₀ x₁ ≃ₜ
      isSolidTorusLinkNeighborhood_hopfSolidTorus.linkDehnFillingSpace fun i ↦
        (Classical.choose
          (isSolidTorusLinkNeighborhood_hopfSolidTorus.exists_linkDehnFilling
            (hopfSlopes x₀ x₁)) i).torusHomeomorph :=
  (Equiv.cast (hopfSurgerySpace_def x₀ x₁)).toHomeomorphOfIsInducing ⟨rfl⟩

/-- `hopfSurgerySpace x₀ x₁` is Hausdorff. -/
instance instT2SpaceHopfSurgerySpace (x₀ x₁ : OnePoint ℚ) :
    T2Space (hopfSurgerySpace x₀ x₁) :=
  (hopfSurgerySpaceHomeomorph x₀ x₁).symm.t2Space

/-- `hopfSurgerySpace x₀ x₁` is compact. -/
instance instCompactSpaceHopfSurgerySpace (x₀ x₁ : OnePoint ℚ) :
    CompactSpace (hopfSurgerySpace x₀ x₁) :=
  (hopfSurgerySpaceHomeomorph x₀ x₁).symm.compactSpace

/-- Canonical `LinkDehnFilling` structure realizing `hopfSurgerySpace x₀ x₁` as `(x₀, x₁)`-surgery
on `LowDimTopology.hopfSolidTorus`. -/
noncomputable def hopfSurgeryFilling (x₀ x₁ : OnePoint ℚ) :
    LinkDehnFilling isSolidTorusLinkNeighborhood_hopfSolidTorus
      (hopfSlopes x₀ x₁) (hopfSurgerySpace x₀ x₁) :=
  (Classical.choice
    (Classical.choose_spec
      (isSolidTorusLinkNeighborhood_hopfSolidTorus.exists_linkDehnFilling
        (hopfSlopes x₀ x₁)))).transHomeomorph
    ((Equiv.cast (hopfSurgerySpace_def x₀ x₁)).toHomeomorphOfIsInducing ⟨rfl⟩).symm

/-- Definitional unfolding of `hopfSurgeryFilling`. -/
theorem hopfSurgeryFilling_def (x₀ x₁ : OnePoint ℚ) :
    hopfSurgeryFilling x₀ x₁ =
      (Classical.choice
        (Classical.choose_spec
          (isSolidTorusLinkNeighborhood_hopfSolidTorus.exists_linkDehnFilling
            (hopfSlopes x₀ x₁)))).transHomeomorph
        ((Equiv.cast (hopfSurgerySpace_def x₀ x₁)).toHomeomorphOfIsInducing ⟨rfl⟩).symm := by
  unfold hopfSurgeryFilling
  rfl

/-- Any two link Dehn fillings of `LowDimTopology.hopfSolidTorus` along `hopfSlopes x₀ x₁` are
homeomorphic by a homeomorphism commuting with the link exterior embeddings. -/
theorem exists_homeomorph_of_hopfLinkDehnFilling {x₀ x₁ : OnePoint ℚ}
    {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y']
    (F : LinkDehnFilling isSolidTorusLinkNeighborhood_hopfSolidTorus (hopfSlopes x₀ x₁) Y)
    (F' : LinkDehnFilling isSolidTorusLinkNeighborhood_hopfSolidTorus (hopfSlopes x₀ x₁) Y') :
    ∃ e : Y ≃ₜ Y', ∀ x, e (F.exteriorEmbedding x) = F'.exteriorEmbedding x :=
  LinkDehnFilling.exists_homeomorph_of_torusDehnNielsenBaer
    Homeomorph.torusDehnNielsenBaerProperty_proved F F'

/-- Unconditional uniqueness up to homeomorphism of Hopf link Dehn fillings with surgery
coefficients `(x₀, x₁)`. -/
theorem nonempty_homeomorph_of_hopfLinkDehnFilling {x₀ x₁ : OnePoint ℚ}
    {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y']
    (F : LinkDehnFilling isSolidTorusLinkNeighborhood_hopfSolidTorus (hopfSlopes x₀ x₁) Y)
    (F' : LinkDehnFilling isSolidTorusLinkNeighborhood_hopfSolidTorus (hopfSlopes x₀ x₁) Y') :
    Nonempty (Y ≃ₜ Y') := by
  obtain ⟨e, -⟩ := exists_homeomorph_of_hopfLinkDehnFilling F F'
  exact ⟨e⟩

/-- Every link Dehn filling of `LowDimTopology.hopfSolidTorus` along `hopfSlopes x₀ x₁` is
homeomorphic to `hopfSurgerySpace x₀ x₁`. -/
theorem nonempty_homeomorph_hopfSurgerySpace {x₀ x₁ : OnePoint ℚ}
    {Y : Type*} [TopologicalSpace Y]
    (F : LinkDehnFilling isSolidTorusLinkNeighborhood_hopfSolidTorus (hopfSlopes x₀ x₁) Y) :
    Nonempty (Y ≃ₜ hopfSurgerySpace x₀ x₁) :=
  nonempty_homeomorph_of_hopfLinkDehnFilling F (hopfSurgeryFilling x₀ x₁)

/-! ### 2. Lens space models $L(a, b)$, symmetries, and lens space predicates -/

/-- For any nonzero integer `a` coprime to `b`, `(a.natAbs : ℤ)` is coprime to `a.sign * b`
(including the case `b = 0` and `a = ±1`). -/
theorem isCoprime_natAbs_sign_mul {a b : ℤ} (ha : a ≠ 0) (hab : IsCoprime a b) :
    IsCoprime (a.natAbs : ℤ) (a.sign * b) := by
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · have hsign : a.sign = -1 := Int.sign_eq_neg_one_of_neg hlt
    have hnat : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos hlt.le
    rw [hnat, hsign, neg_one_mul]
    exact hab.neg_left.neg_right
  · have hsign : a.sign = 1 := Int.sign_eq_one_of_pos hgt
    have hnat : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg hgt.le
    rw [hnat, hsign, one_mul]
    exact hab

/-- Normalizing `(a, b)` with `a ≠ 0` to `((a.natAbs : ℤ), a.sign * b)` preserves `slopeValue`. -/
theorem slopeValue_natAbs_sign_mul {a b : ℤ} (ha : a ≠ 0) :
    slopeValue ((a.natAbs : ℤ), a.sign * b) = slopeValue (a, b) := by
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · have hsign : a.sign = -1 := Int.sign_eq_neg_one_of_neg hlt
    have hnat : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos hlt.le
    rw [hnat, hsign, neg_one_mul]
    exact slopeValue_neg (a, b)
  · have hsign : a.sign = 1 := Int.sign_eq_one_of_pos hgt
    have hnat : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg hgt.le
    rw [hnat, hsign, one_mul]

/-- The unit `(a.sign * b : ZMod a.natAbs)ˣ` representing the second lens weight of $L(a, b)$ when
`a ≠ 0` and `IsCoprime a b`. -/
noncomputable def rolfsenLensUnit (a b : ℤ) (ha : a ≠ 0) (hab : IsCoprime a b) : (ZMod a.natAbs)ˣ :=
  ((ZMod.isUnit_intCast_iff_isCoprime (a.sign * b) a.natAbs).mpr
    (isCoprime_natAbs_sign_mul ha hab)).unit

/-- Coercing `rolfsenLensUnit a b ha hab` to `ZMod a.natAbs` gives `((a.sign * b : ℤ) : ZMod _)`. -/
@[simp] theorem coe_rolfsenLensUnit (a b : ℤ) (ha : a ≠ 0) (hab : IsCoprime a b) :
    (rolfsenLensUnit a b ha hab : ZMod a.natAbs) = ((a.sign * b : ℤ) : ZMod a.natAbs) := by
  unfold rolfsenLensUnit
  exact IsUnit.unit_spec _

/-- Characterization of `rolfsenLensUnit` via its underlying value in `ZMod a.natAbs`. -/
theorem rolfsenLensUnit_def (a b : ℤ) (ha : a ≠ 0) (hab : IsCoprime a b) :
    (rolfsenLensUnit a b ha hab).val = ((a.sign * b : ℤ) : ZMod a.natAbs) :=
  coe_rolfsenLensUnit a b ha hab

/-- Weight tuple `![1, rolfsenLensUnit a b ha hab]` for the 3-dimensional lens space $L(a, b)$ when
`a ≠ 0` and `IsCoprime a b`. -/
noncomputable def rolfsenLensWeights (a b : ℤ) (ha : a ≠ 0) (hab : IsCoprime a b) :
    Fin 2 → (ZMod a.natAbs)ˣ :=
  ![1, rolfsenLensUnit a b ha hab]

/-- Definitional unfolding of `rolfsenLensWeights`. -/
theorem rolfsenLensWeights_def (a b : ℤ) (ha : a ≠ 0) (hab : IsCoprime a b) :
    rolfsenLensWeights a b ha hab = ![1, rolfsenLensUnit a b ha hab] := by
  unfold rolfsenLensWeights
  rfl

/-- First coordinate of `rolfsenLensWeights`. -/
@[simp] theorem rolfsenLensWeights_zero (a b : ℤ) (ha : a ≠ 0) (hab : IsCoprime a b) :
    rolfsenLensWeights a b ha hab 0 = 1 := by
  rw [rolfsenLensWeights_def]
  rfl

/-- Second coordinate of `rolfsenLensWeights`. -/
@[simp] theorem rolfsenLensWeights_one (a b : ℤ) (ha : a ≠ 0) (hab : IsCoprime a b) :
    rolfsenLensWeights a b ha hab 1 = rolfsenLensUnit a b ha hab := by
  rw [rolfsenLensWeights_def]
  rfl

/-- Congruence invariance of `rolfsenLensWeights`: if `b ≡ b' [ZMOD a]`, then
`rolfsenLensWeights a b` and `rolfsenLensWeights a b'` are equal. -/
theorem rolfsenLensWeights_congr_mod {a b b' : ℤ} (ha : a ≠ 0)
    (hab : IsCoprime a b) (hab' : IsCoprime a b') (hmod : b ≡ b' [ZMOD a]) :
    rolfsenLensWeights a b ha hab = rolfsenLensWeights a b' ha hab' := by
  ext i
  fin_cases i
  · simp
  · simp only [Fin.mk_one, rolfsenLensWeights_one, coe_rolfsenLensUnit]
    have hdvd : (a.natAbs : ℤ) ∣ a.sign * b' - a.sign * b := by
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right (Int.natAbs_dvd.mpr hmod.dvd) a.sign
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub (a.sign * b) (a.sign * b') a.natAbs).mpr hdvd

/-- Congruence invariance of `rolfsenLensWeights` for positive modulus `p : ℕ`. -/
theorem rolfsenLensWeights_natCast_congr {p : ℕ} (hp : (p : ℤ) ≠ 0) {q q' : ℤ}
    (hq : IsCoprime (p : ℤ) q) (hq' : IsCoprime (p : ℤ) q') (hmod : q ≡ q' [ZMOD (p : ℤ)]) :
    rolfsenLensWeights (p : ℤ) q hp hq = rolfsenLensWeights (p : ℤ) q' hp hq' :=
  rolfsenLensWeights_congr_mod hp hq hq' hmod

/-- Simultaneous negation of `(a, b)` leaves `rolfsenLensWeights` unchanged across
`Int.natAbs_neg a`. -/
theorem rolfsenLensWeights_neg {a b : ℤ} (ha : a ≠ 0) (hab : IsCoprime a b)
    (hab' : IsCoprime (-a) (-b)) :
    Int.natAbs_neg a ▸ rolfsenLensWeights (-a) (-b) (neg_ne_zero.mpr ha) hab' =
      rolfsenLensWeights a b ha hab := by
  have hcast : ∀ {m m' : ℕ} (hm : m = m') (w : Fin 2 → (ZMod m)ˣ) (w' : Fin 2 → (ZMod m')ˣ),
      (∀ i, ((hm ▸ w) i : ZMod m') = (w' i : ZMod m')) → hm ▸ w = w' := by
    intro m m' hm w w' hw
    subst hm
    ext i
    exact hw i
  refine hcast (Int.natAbs_neg a) _ _ fun i ↦ ?_
  have hrec : ∀ {m m' : ℕ} (hm : m = m') (w : Fin 2 → (ZMod m)ˣ) (j : Fin 2),
      (((hm ▸ w) j : (ZMod m')ˣ) : ZMod m') = hm ▸ (w j : ZMod m) := by
    intro m m' hm w j; subst hm; rfl
  rw [hrec (Int.natAbs_neg a)]
  fin_cases i
  · have h1 : ∀ {m m' : ℕ} (hm : m = m'), (hm ▸ (1 : ZMod m)) = (1 : ZMod m') := by
      intro m m' hm; subst hm; rfl
    simp [h1]
  · simp only [Fin.mk_one, rolfsenLensWeights_one, coe_rolfsenLensUnit, Int.sign_neg,
      neg_mul, mul_neg, neg_neg]
    have hZ : ∀ {m m' : ℕ} (hm : m = m') (z : ℤ), (hm ▸ (z : ZMod m)) = (z : ZMod m') := by
      intro m m' hm z; subst hm; rfl
    exact hZ (Int.natAbs_neg a) (a.sign * b)

private noncomputable def conjSecondLIE :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) :=
  { toLinearEquiv :=
      { toFun := fun x ↦ WithLp.toLp 2 ![x 0, starRingEnd ℂ (x 1)]
        invFun := fun x ↦ WithLp.toLp 2 ![x 0, starRingEnd ℂ (x 1)]
        left_inv := fun x ↦ by
          ext i; fin_cases i <;> simp
        right_inv := fun x ↦ by
          ext i; fin_cases i <;> simp
        map_add' := fun x y ↦ by
          ext i; fin_cases i <;> simp [map_add]
        map_smul' := fun r x ↦ by
          ext i; fin_cases i <;> simp [Complex.real_smul] }
    norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp }

private theorem conjSecondLIE_apply_zero (x : EuclideanSpace ℂ (Fin 2)) :
    conjSecondLIE x 0 = x 0 :=
  rfl

private theorem conjSecondLIE_apply_one (x : EuclideanSpace ℂ (Fin 2)) :
    conjSecondLIE x 1 = starRingEnd ℂ (x 1) :=
  rfl

private theorem conjSecondLIE_involutive (x : EuclideanSpace ℂ (Fin 2)) :
    conjSecondLIE (conjSecondLIE x) = x := by
  ext i
  fin_cases i
  · simp [conjSecondLIE_apply_zero]
  · simp [conjSecondLIE_apply_one]

private theorem conjSecondSphere_lensRotation (m : ℕ) [NeZero m] (ℓ₀ ℓ₁ : (ZMod m)ˣ)
    (a : Multiplicative (ZMod m)) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    conjSecondLIE.unitSphereIsometryEquiv (lensRotation m ![ℓ₀, -ℓ₁] a • x) =
      lensRotation m ![ℓ₀, ℓ₁] a • conjSecondLIE.unitSphereIsometryEquiv x := by
  ext i
  fin_cases i
  · simp [LinearIsometryEquiv.coe_smul_unitSphere, conjSecondLIE_apply_zero, lensRotation_apply]
  · simp only [Fin.mk_one, LinearIsometryEquiv.coe_smul_unitSphere,
      LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply, conjSecondLIE_apply_one,
      lensRotation_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Units.val_neg, neg_mul,
      map_mul]
    congr 1
    rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, RingHomCompTriple.comp_apply,
      RingHom.id_apply]

private noncomputable def lensSpaceConjMap (m : ℕ) [NeZero m] (ℓ₀ ℓ₁ : (ZMod m)ˣ) :
    TauCeti.LensSpace m ![ℓ₀, -ℓ₁] → TauCeti.LensSpace m ![ℓ₀, ℓ₁] :=
  LensSpace.lift m ![ℓ₀, -ℓ₁]
    (fun x ↦ LensSpace.mk m ![ℓ₀, ℓ₁] (conjSecondLIE.unitSphereIsometryEquiv x))
    fun a x ↦ by rw [conjSecondSphere_lensRotation, LensSpace.mk_lensRotation_smul]

private theorem lensSpaceConjMap_mk (m : ℕ) [NeZero m] (ℓ₀ ℓ₁ : (ZMod m)ˣ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    lensSpaceConjMap m ℓ₀ ℓ₁ (LensSpace.mk m ![ℓ₀, -ℓ₁] x) =
      LensSpace.mk m ![ℓ₀, ℓ₁] (conjSecondLIE.unitSphereIsometryEquiv x) :=
  LensSpace.lift_mk m ![ℓ₀, -ℓ₁] _ _ x

private theorem continuous_lensSpaceConjMap (m : ℕ) [NeZero m] (ℓ₀ ℓ₁ : (ZMod m)ˣ) :
    Continuous (lensSpaceConjMap m ℓ₀ ℓ₁) := by
  rw [(LensSpace.isOpenQuotientMap_mk m ![ℓ₀, -ℓ₁]).isQuotientMap.continuous_iff]
  have hcomp : lensSpaceConjMap m ℓ₀ ℓ₁ ∘ LensSpace.mk m ![ℓ₀, -ℓ₁] =
      fun x ↦ LensSpace.mk m ![ℓ₀, ℓ₁] (conjSecondLIE.unitSphereIsometryEquiv x) := by
    ext x; exact lensSpaceConjMap_mk m ℓ₀ ℓ₁ x
  rw [hcomp]
  exact (LensSpace.continuous_mk m ![ℓ₀, ℓ₁]).comp
    conjSecondLIE.unitSphereIsometryEquiv.continuous

private noncomputable def lensSpaceConjMapInv (m : ℕ) [NeZero m] (ℓ₀ ℓ₁ : (ZMod m)ˣ) :
    TauCeti.LensSpace m ![ℓ₀, ℓ₁] → TauCeti.LensSpace m ![ℓ₀, -ℓ₁] :=
  LensSpace.lift m ![ℓ₀, ℓ₁]
    (fun x ↦ LensSpace.mk m ![ℓ₀, -ℓ₁] (conjSecondLIE.unitSphereIsometryEquiv x))
    fun a x ↦ by
      have hrot : conjSecondLIE.unitSphereIsometryEquiv (lensRotation m ![ℓ₀, ℓ₁] a • x) =
          lensRotation m ![ℓ₀, -ℓ₁] a • conjSecondLIE.unitSphereIsometryEquiv x := by
        simpa [neg_neg] using conjSecondSphere_lensRotation m ℓ₀ (-ℓ₁) a x
      rw [hrot, LensSpace.mk_lensRotation_smul]

private theorem lensSpaceConjMapInv_mk (m : ℕ) [NeZero m] (ℓ₀ ℓ₁ : (ZMod m)ˣ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    lensSpaceConjMapInv m ℓ₀ ℓ₁ (LensSpace.mk m ![ℓ₀, ℓ₁] x) =
      LensSpace.mk m ![ℓ₀, -ℓ₁] (conjSecondLIE.unitSphereIsometryEquiv x) :=
  LensSpace.lift_mk m ![ℓ₀, ℓ₁] _ _ x

private theorem continuous_lensSpaceConjMapInv (m : ℕ) [NeZero m] (ℓ₀ ℓ₁ : (ZMod m)ˣ) :
    Continuous (lensSpaceConjMapInv m ℓ₀ ℓ₁) := by
  rw [(LensSpace.isOpenQuotientMap_mk m ![ℓ₀, ℓ₁]).isQuotientMap.continuous_iff]
  have hcomp : lensSpaceConjMapInv m ℓ₀ ℓ₁ ∘ LensSpace.mk m ![ℓ₀, ℓ₁] =
      fun x ↦ LensSpace.mk m ![ℓ₀, -ℓ₁] (conjSecondLIE.unitSphereIsometryEquiv x) := by
    ext x; exact lensSpaceConjMapInv_mk m ℓ₀ ℓ₁ x
  rw [hcomp]
  exact (LensSpace.continuous_mk m ![ℓ₀, -ℓ₁]).comp
    conjSecondLIE.unitSphereIsometryEquiv.continuous

/-- Homeomorphism `L(m; ℓ₀, -ℓ₁) ≃ₜ L(m; ℓ₀, ℓ₁)` induced on the unit sphere in `ℂ²` by complex
conjugation of the second complex coordinate. -/
noncomputable def lensSpaceNegSecondHomeomorph (m : ℕ) [NeZero m] (ℓ₀ ℓ₁ : (ZMod m)ˣ) :
    TauCeti.LensSpace m ![ℓ₀, -ℓ₁] ≃ₜ TauCeti.LensSpace m ![ℓ₀, ℓ₁] where
  toFun := lensSpaceConjMap m ℓ₀ ℓ₁
  invFun := lensSpaceConjMapInv m ℓ₀ ℓ₁
  left_inv y := LensSpace.inductionOn m ![ℓ₀, -ℓ₁] y fun x ↦ by
    have hx : conjSecondLIE.unitSphereIsometryEquiv (conjSecondLIE.unitSphereIsometryEquiv x) =
        x := by
      ext1
      simp only [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply]
      exact conjSecondLIE_involutive x.1
    rw [lensSpaceConjMap_mk, lensSpaceConjMapInv_mk, hx]
  right_inv y := LensSpace.inductionOn m ![ℓ₀, ℓ₁] y fun x ↦ by
    have hx : conjSecondLIE.unitSphereIsometryEquiv (conjSecondLIE.unitSphereIsometryEquiv x) =
        x := by
      ext1
      simp only [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply]
      exact conjSecondLIE_involutive x.1
    rw [lensSpaceConjMapInv_mk, lensSpaceConjMap_mk, hx]
  continuous_toFun := continuous_lensSpaceConjMap m ℓ₀ ℓ₁
  continuous_invFun := continuous_lensSpaceConjMapInv m ℓ₀ ℓ₁

private theorem lensSpaceNegSecondHomeomorph_mk (m : ℕ) [NeZero m] (ℓ₀ ℓ₁ : (ZMod m)ˣ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    lensSpaceNegSecondHomeomorph m ℓ₀ ℓ₁ (LensSpace.mk m ![ℓ₀, -ℓ₁] x) =
      LensSpace.mk m ![ℓ₀, ℓ₁] (conjSecondLIE.unitSphereIsometryEquiv x) :=
  lensSpaceConjMap_mk m ℓ₀ ℓ₁ x

/-- Coordinate formula for `lensSpaceNegSecondHomeomorph` on a quotient point `LensSpace.mk`. -/
@[simp] theorem lensSpaceNegSecondHomeomorph_mk_eq (m : ℕ) [NeZero m] (ℓ₀ ℓ₁ : (ZMod m)ˣ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    lensSpaceNegSecondHomeomorph m ℓ₀ ℓ₁ (LensSpace.mk m ![ℓ₀, -ℓ₁] x) =
      LensSpace.mk m ![ℓ₀, ℓ₁]
        ⟨WithLp.toLp 2 fun i ↦ if i = 0 then (x : EuclideanSpace ℂ (Fin 2)) 0
          else starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin 2)) 1),
          by
            have hmem := (conjSecondLIE.unitSphereIsometryEquiv x).2
            convert hmem using 1
            ext i; fin_cases i
            · simp [conjSecondLIE_apply_zero]
            · simp [conjSecondLIE_apply_one]⟩ := by
  rw [lensSpaceNegSecondHomeomorph_mk]
  congr 1
  ext1
  ext i
  fin_cases i
  · simp [conjSecondLIE_apply_zero]
  · simp [conjSecondLIE_apply_one]

/-- Unified lens space 3-manifold $L(a, b)$ for any coprime integer pair `(a, b)`, equal to
$\mathbb{S}^2 \times \mathbb{S}^1$ when `a = 0` and to `TauCeti.LensSpace a.natAbs` with weights
`rolfsenLensWeights a b` when `a ≠ 0` (including $L(\pm 1, b) \cong \mathbb{S}^3$). -/
def LensSpaceManifold (a b : ℤ) (hab : IsCoprime a b) : Type :=
  if ha : a = 0 then
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle
  else
    @TauCeti.LensSpace a.natAbs ⟨Int.natAbs_ne_zero.mpr ha⟩ 1 (rolfsenLensWeights a b ha hab)

/-- Definitional unfolding of `LensSpaceManifold`. -/
theorem lensSpaceManifold_def (a b : ℤ) (hab : IsCoprime a b) :
    LensSpaceManifold a b hab =
      if ha : a = 0 then
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle
      else
        @TauCeti.LensSpace a.natAbs ⟨Int.natAbs_ne_zero.mpr ha⟩ 1
          (rolfsenLensWeights a b ha hab) := by
  unfold LensSpaceManifold
  rfl

/-- Type equality identifying `LensSpaceManifold 0 b hab` with
$\mathbb{S}^2 \times \mathbb{S}^1$. -/
theorem lensSpaceManifold_eq_zero_type {a : ℤ} (b : ℤ) (ha : a = 0)
    (hab : IsCoprime a b) :
    LensSpaceManifold a b hab = (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  rw [lensSpaceManifold_def]
  simp [ha]

/-- Type equality identifying `LensSpaceManifold a b hab` with `TauCeti.LensSpace` when `a ≠ 0`. -/
theorem lensSpaceManifold_ne_zero_type {a b : ℤ} (ha : a ≠ 0) (hab : IsCoprime a b) :
    LensSpaceManifold a b hab =
      @TauCeti.LensSpace a.natAbs ⟨Int.natAbs_ne_zero.mpr ha⟩ 1
        (rolfsenLensWeights a b ha hab) := by
  rw [lensSpaceManifold_def]
  simp [ha]

/-- Topological space structure on `LensSpaceManifold a b hab`. -/
noncomputable instance instTopologicalSpaceLensSpaceManifold (a b : ℤ) (hab : IsCoprime a b) :
    TopologicalSpace (LensSpaceManifold a b hab) :=
  if ha : a = 0 then
    TopologicalSpace.induced (Equiv.cast (lensSpaceManifold_eq_zero_type b ha hab)) inferInstance
  else
    let _ : NeZero a.natAbs := ⟨Int.natAbs_ne_zero.mpr ha⟩
    TopologicalSpace.induced (Equiv.cast (lensSpaceManifold_ne_zero_type ha hab)) inferInstance

private theorem instTopologicalSpaceLensSpaceManifold_eq_of_eq_zero {a : ℤ} (b : ℤ)
    (ha : a = 0) (hab : IsCoprime a b) :
    instTopologicalSpaceLensSpaceManifold a b hab =
      TopologicalSpace.induced (Equiv.cast (lensSpaceManifold_eq_zero_type b ha hab))
        inferInstance := by
  unfold instTopologicalSpaceLensSpaceManifold
  simp [ha]

private theorem instTopologicalSpaceLensSpaceManifold_eq_of_ne_zero {a b : ℤ}
    (ha : a ≠ 0) (hab : IsCoprime a b) :
    instTopologicalSpaceLensSpaceManifold a b hab =
      let _ : NeZero a.natAbs := ⟨Int.natAbs_ne_zero.mpr ha⟩
      TopologicalSpace.induced (Equiv.cast (lensSpaceManifold_ne_zero_type ha hab))
        inferInstance := by
  unfold instTopologicalSpaceLensSpaceManifold
  simp [ha]

/-- Bridge homeomorphism identifying `LensSpaceManifold a b hab` with `TauCeti.LensSpace` when
`a ≠ 0`. -/
noncomputable def lensSpaceManifoldHomeomorphLensSpace {a b : ℤ} (ha : a ≠ 0)
    (hab : IsCoprime a b) :
    LensSpaceManifold a b hab ≃ₜ
      @TauCeti.LensSpace a.natAbs ⟨Int.natAbs_ne_zero.mpr ha⟩ 1
        (rolfsenLensWeights a b ha hab) :=
  let _ : NeZero a.natAbs := ⟨Int.natAbs_ne_zero.mpr ha⟩
  (Equiv.cast (lensSpaceManifold_ne_zero_type ha hab)).toHomeomorphOfIsInducing
    ⟨instTopologicalSpaceLensSpaceManifold_eq_of_ne_zero ha hab⟩

/-- Bridge homeomorphism identifying `LensSpaceManifold 0 b hab` with
$\mathbb{S}^2 \times \mathbb{S}^1$. -/
noncomputable def lensSpaceManifoldZeroHomeomorph (b : ℤ) (hab : IsCoprime 0 b) :
    LensSpaceManifold 0 b hab ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  (Equiv.cast (lensSpaceManifold_eq_zero_type b rfl hab)).toHomeomorphOfIsInducing
    ⟨instTopologicalSpaceLensSpaceManifold_eq_of_eq_zero b rfl hab⟩

private noncomputable def lensSpaceManifoldEqZeroHomeomorph {a : ℤ} (b : ℤ) (ha : a = 0)
    (hab : IsCoprime a b) :
    LensSpaceManifold a b hab ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle := by
  subst ha
  exact lensSpaceManifoldZeroHomeomorph b hab

/-- `LensSpaceManifold a b hab` is Hausdorff. -/
instance instT2SpaceLensSpaceManifold (a b : ℤ) (hab : IsCoprime a b) :
    T2Space (LensSpaceManifold a b hab) := by
  by_cases ha : a = 0
  · exact (lensSpaceManifoldEqZeroHomeomorph b ha hab).symm.t2Space
  · let _ : NeZero a.natAbs := ⟨Int.natAbs_ne_zero.mpr ha⟩
    exact (lensSpaceManifoldHomeomorphLensSpace ha hab).symm.t2Space

/-- `LensSpaceManifold a b hab` is compact. -/
instance instCompactSpaceLensSpaceManifold (a b : ℤ) (hab : IsCoprime a b) :
    CompactSpace (LensSpaceManifold a b hab) := by
  by_cases ha : a = 0
  · exact (lensSpaceManifoldEqZeroHomeomorph b ha hab).symm.compactSpace
  · let _ : NeZero a.natAbs := ⟨Int.natAbs_ne_zero.mpr ha⟩
    exact (lensSpaceManifoldHomeomorphLensSpace ha hab).symm.compactSpace

private noncomputable def complexFin2ToEuclidean4LIE :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  { toLinearEquiv :=
      (LinearEquiv.restrictScalars ℝ (EuclideanSpace.finTwoEquivProd ℂ).toLinearEquiv).trans
        complexProdToEuclideanFour.toLinearEquiv
    norm_map' := fun x ↦ by
      simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
        LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.norm_map] }

private noncomputable def complexSphereTwoHomeomorphSphereFour :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  complexFin2ToEuclidean4LIE.unitSphereIsometryEquiv.toHomeomorph

private noncomputable def lensSpaceCastHomeomorph {m m' : ℕ} [NeZero m] [NeZero m'] (hm : m = m')
    (ℓ : Fin 2 → (ZMod m)ˣ) (ℓ' : Fin 2 → (ZMod m')ˣ) (hℓ : hm ▸ ℓ = ℓ') :
    TauCeti.LensSpace m ℓ ≃ₜ TauCeti.LensSpace m' ℓ' := by
  subst hm
  subst hℓ
  exact Homeomorph.refl _

private noncomputable def lensSpaceEqOneHomeomorphSphere {m : ℕ} [NeZero m] (hm : m = 1)
    (ℓ : Fin 2 → (ZMod m)ˣ) :
    TauCeti.LensSpace m ℓ ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
  subst hm
  exact (LensSpace.homeomorphSphereOne ℓ).symm

/-- When `a.natAbs = 1` (e.g. $L(1, 0)$, $L(1, -1)$, $L(-1, b)$), `LensSpaceManifold a b hab` is
homeomorphic to the unit 3-sphere $\mathbb{S}^3 \subseteq \mathbb{R}^4$. -/
noncomputable def lensSpaceManifoldHomeomorphSphere (a b : ℤ) (hab : IsCoprime a b)
    (ha : a.natAbs = 1) :
    LensSpaceManifold a b hab ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have ha0 : a ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  let _ : NeZero a.natAbs := ⟨Int.natAbs_ne_zero.mpr ha0⟩
  exact (lensSpaceManifoldHomeomorphLensSpace ha0 hab).trans <|
    (lensSpaceEqOneHomeomorphSphere ha (rolfsenLensWeights a b ha0 hab)).trans
      complexSphereTwoHomeomorphSphereFour

/-- Congruence homeomorphism $L(a, b) \cong L(a, b')$ whenever $b \equiv b' \pmod{a}$. -/
noncomputable def lensSpaceManifoldCongrMod {a b b' : ℤ}
    (hab : IsCoprime a b) (hab' : IsCoprime a b') (hmod : b ≡ b' [ZMOD a]) :
    LensSpaceManifold a b hab ≃ₜ LensSpaceManifold a b' hab' := by
  by_cases ha : a = 0
  · exact (lensSpaceManifoldEqZeroHomeomorph b ha hab).trans
      (lensSpaceManifoldEqZeroHomeomorph b' ha hab').symm
  · let _ : NeZero a.natAbs := ⟨Int.natAbs_ne_zero.mpr ha⟩
    exact (lensSpaceManifoldHomeomorphLensSpace ha hab).trans <|
      (lensSpaceCastHomeomorph rfl _ _ (rolfsenLensWeights_congr_mod ha hab hab' hmod)).trans
        (lensSpaceManifoldHomeomorphLensSpace ha hab').symm

/-- Simultaneous sign-negation homeomorphism $L(-a, -b) \cong L(a, b)$. -/
noncomputable def lensSpaceManifoldNeg {a b : ℤ}
    (hab : IsCoprime a b) (hab' : IsCoprime (-a) (-b)) :
    LensSpaceManifold (-a) (-b) hab' ≃ₜ LensSpaceManifold a b hab := by
  by_cases ha : a = 0
  · exact (lensSpaceManifoldEqZeroHomeomorph (-b) (neg_eq_zero.mpr ha) hab').trans
      (lensSpaceManifoldEqZeroHomeomorph b ha hab).symm
  · have hna : -a ≠ 0 := neg_ne_zero.mpr ha
    let _ : NeZero a.natAbs := ⟨Int.natAbs_ne_zero.mpr ha⟩
    let _ : NeZero (-a).natAbs := ⟨Int.natAbs_ne_zero.mpr hna⟩
    exact (lensSpaceManifoldHomeomorphLensSpace hna hab').trans <|
      (lensSpaceCastHomeomorph (Int.natAbs_neg a) _ _ (rolfsenLensWeights_neg ha hab hab')).trans
        (lensSpaceManifoldHomeomorphLensSpace ha hab).symm

/-- Second-parameter sign-negation homeomorphism $L(a, -b) \cong L(a, b)$. -/
noncomputable def lensSpaceManifoldNegSecond {a b : ℤ}
    (hab : IsCoprime a b) (hab' : IsCoprime a (-b)) :
    LensSpaceManifold a (-b) hab' ≃ₜ LensSpaceManifold a b hab := by
  by_cases ha : a = 0
  · exact (lensSpaceManifoldEqZeroHomeomorph (-b) ha hab').trans
      (lensSpaceManifoldEqZeroHomeomorph b ha hab).symm
  · let _ : NeZero a.natAbs := ⟨Int.natAbs_ne_zero.mpr ha⟩
    have hw : rolfsenLensWeights a (-b) ha hab' = ![1, -rolfsenLensUnit a b ha hab] := by
      ext i
      fin_cases i
      · simp
      · simp
    exact (lensSpaceManifoldHomeomorphLensSpace ha hab').trans <|
      (lensSpaceCastHomeomorph rfl _ _ hw).trans <|
        (lensSpaceNegSecondHomeomorph a.natAbs 1 (rolfsenLensUnit a b ha hab)).trans
          (lensSpaceManifoldHomeomorphLensSpace ha hab).symm

private noncomputable def lensSpaceUnitScaleHomeomorph (m : ℕ) [NeZero m]
    (ℓ : Fin 2 → (ZMod m)ˣ) :
    TauCeti.LensSpace m ℓ ≃ₜ TauCeti.LensSpace m ![1, (ℓ 0)⁻¹ * ℓ 1] where
  toFun := LensSpace.lift m ℓ (LensSpace.mk m ![1, (ℓ 0)⁻¹ * ℓ 1]) fun a x ↦ by
    have hrot : lensRotation m ℓ a • x =
        lensRotation m ![1, (ℓ 0)⁻¹ * ℓ 1]
          (Multiplicative.ofAdd ((ℓ 0 : ZMod m) * Multiplicative.toAdd a)) • x := by
      ext i
      fin_cases i
      · simp [LinearIsometryEquiv.coe_smul_unitSphere, lensRotation_apply]
      · simp only [Fin.mk_one, LinearIsometryEquiv.coe_smul_unitSphere, lensRotation_apply,
          Matrix.cons_val_one, Matrix.cons_val_zero, toAdd_ofAdd]
        refine congrArg (fun z : ZMod m ↦
            (ZMod.toCircle z : ℂ) * (x : EuclideanSpace ℂ (Fin 2)) 1) ?_
        calc
          (ℓ 1 : ZMod m) * Multiplicative.toAdd a =
              ((ℓ 0 * (ℓ 0)⁻¹ : (ZMod m)ˣ) : ZMod m) *
                ((ℓ 1 : ZMod m) * Multiplicative.toAdd a) := by
            rw [mul_inv_cancel, Units.val_one, one_mul]
          _ = (((ℓ 0)⁻¹ * ℓ 1 : (ZMod m)ˣ) : ZMod m) *
              ((ℓ 0 : ZMod m) * Multiplicative.toAdd a) := by
            rw [Units.val_mul, Units.val_mul]
            ring
    rw [hrot, LensSpace.mk_lensRotation_smul]
  invFun := LensSpace.lift m ![1, (ℓ 0)⁻¹ * ℓ 1] (LensSpace.mk m ℓ) fun a x ↦ by
    have hrot : lensRotation m ![1, (ℓ 0)⁻¹ * ℓ 1] a • x =
        lensRotation m ℓ
          (Multiplicative.ofAdd (((ℓ 0)⁻¹ : (ZMod m)ˣ) * Multiplicative.toAdd a)) • x := by
      ext i
      fin_cases i
      · simp [LinearIsometryEquiv.coe_smul_unitSphere, lensRotation_apply, ← mul_assoc]
      · simp only [Fin.mk_one, LinearIsometryEquiv.coe_smul_unitSphere, lensRotation_apply,
          Matrix.cons_val_one, Matrix.cons_val_zero, toAdd_ofAdd]
        refine congrArg (fun z : ZMod m ↦
            (ZMod.toCircle z : ℂ) * (x : EuclideanSpace ℂ (Fin 2)) 1) ?_
        rw [Units.val_mul]
        ring
    rw [hrot, LensSpace.mk_lensRotation_smul]
  left_inv y := LensSpace.inductionOn m ℓ y fun _ ↦ by
    rw [LensSpace.lift_mk, LensSpace.lift_mk]
  right_inv y := LensSpace.inductionOn m ![1, (ℓ 0)⁻¹ * ℓ 1] y fun _ ↦ by
    rw [LensSpace.lift_mk, LensSpace.lift_mk]
  continuous_toFun := by
    rw [(LensSpace.isOpenQuotientMap_mk m ℓ).isQuotientMap.continuous_iff]
    convert LensSpace.continuous_mk m ![1, (ℓ 0)⁻¹ * ℓ 1] using 1
    ext x
    exact LensSpace.lift_mk m ℓ _ _ x
  continuous_invFun := by
    rw [(LensSpace.isOpenQuotientMap_mk m ![1, (ℓ 0)⁻¹ * ℓ 1]).isQuotientMap.continuous_iff]
    convert LensSpace.continuous_mk m ℓ using 1
    ext x
    exact LensSpace.lift_mk m ![1, (ℓ 0)⁻¹ * ℓ 1] _ _ x

/-- Predicate asserting that a topological space `Y` is homeomorphic to a 3-dimensional lens space
(either `TauCeti.LensSpace m ℓ` for some `m ≥ 1`, which includes $\mathbb{S}^3$ for `m = 1`, or
$\mathbb{S}^2 \times \mathbb{S}^1$). -/
def IsLensSpaceManifold (Y : Type*) [TopologicalSpace Y] : Prop :=
  (∃ (m : ℕ) (hm : NeZero m) (ℓ : Fin 2 → (ZMod m)ˣ),
    Nonempty (Y ≃ₜ @TauCeti.LensSpace m hm 1 ℓ)) ∨
    Nonempty (Y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)

/-- Definitional unfolding of `IsLensSpaceManifold`. -/
theorem isLensSpaceManifold_def (Y : Type*) [TopologicalSpace Y] :
    IsLensSpaceManifold Y =
      ((∃ (m : ℕ) (hm : NeZero m) (ℓ : Fin 2 → (ZMod m)ˣ),
        Nonempty (Y ≃ₜ @TauCeti.LensSpace m hm 1 ℓ)) ∨
        Nonempty (Y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)) := by
  unfold IsLensSpaceManifold
  rfl

/-- Logical characterization of `IsLensSpaceManifold`. -/
@[simp] theorem isLensSpaceManifold_iff {Y : Type*} [TopologicalSpace Y] :
    IsLensSpaceManifold Y ↔
      (∃ (m : ℕ) (hm : NeZero m) (ℓ : Fin 2 → (ZMod m)ˣ),
        Nonempty (Y ≃ₜ @TauCeti.LensSpace m hm 1 ℓ)) ∨
        Nonempty (Y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
  Iff.rfl

/-- Homeomorphism invariance of `IsLensSpaceManifold`. -/
theorem IsLensSpaceManifold.of_homeomorph {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y']
    (hY : IsLensSpaceManifold Y) (e : Y ≃ₜ Y') : IsLensSpaceManifold Y' := by
  rcases hY with ⟨m, hm, ℓ, ⟨e₀⟩⟩ | ⟨⟨e₀⟩⟩
  · exact Or.inl ⟨m, hm, ℓ, ⟨e.symm.trans e₀⟩⟩
  · exact Or.inr ⟨e.symm.trans e₀⟩

/-- Every `LensSpaceManifold a b hab` satisfies `IsLensSpaceManifold`. -/
theorem isLensSpaceManifold_lensSpaceManifold (a b : ℤ) (hab : IsCoprime a b) :
    IsLensSpaceManifold (LensSpaceManifold a b hab) := by
  by_cases ha : a = 0
  · exact Or.inr ⟨lensSpaceManifoldEqZeroHomeomorph b ha hab⟩
  · exact Or.inl ⟨a.natAbs, ⟨Int.natAbs_ne_zero.mpr ha⟩, rolfsenLensWeights a b ha hab,
      ⟨lensSpaceManifoldHomeomorphLensSpace ha hab⟩⟩

/-- The unit 3-sphere $\mathbb{S}^3 \subseteq \mathbb{R}^4$ satisfies `IsLensSpaceManifold`
(as $L(1, 0)$). -/
theorem isLensSpaceManifold_sphere :
    IsLensSpaceManifold (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (isLensSpaceManifold_lensSpaceManifold 1 0 isCoprime_one_left).of_homeomorph
    (lensSpaceManifoldHomeomorphSphere 1 0 isCoprime_one_left rfl)

/-- The product $\mathbb{S}^2 \times \mathbb{S}^1$ satisfies `IsLensSpaceManifold` (as
$L(0, 1)$). -/
theorem isLensSpaceManifold_sphere_prod_circle :
    IsLensSpaceManifold (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
  Or.inr ⟨Homeomorph.refl _⟩

/-- `IsLensSpaceManifold Y` holds if and only if `Y` is homeomorphic to `LensSpaceManifold a b hab`
for some coprime integers `a` and `b`. -/
theorem isLensSpaceManifold_iff_exists_lensSpaceManifold {Y : Type*} [TopologicalSpace Y] :
    IsLensSpaceManifold Y ↔
      ∃ (a b : ℤ) (hab : IsCoprime a b), Nonempty (Y ≃ₜ LensSpaceManifold a b hab) := by
  refine ⟨fun hY ↦ ?_, fun ⟨a, b, hab, ⟨e⟩⟩ ↦
    (isLensSpaceManifold_lensSpaceManifold a b hab).of_homeomorph e.symm⟩
  rcases hY with ⟨m, hm, ℓ, ⟨e₀⟩⟩ | ⟨⟨e₀⟩⟩
  · let u : (ZMod m)ˣ := (ℓ 0)⁻¹ * ℓ 1
    let b : ℤ := ((u : ZMod m).val : ℤ)
    have hbu : ((b : ℤ) : ZMod m) = (u : ZMod m) := by
      simp [b]
    have hab : IsCoprime (m : ℤ) b :=
      (ZMod.isUnit_intCast_iff_isCoprime b m).mp (hbu ▸ u.isUnit)
    have hm0 : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hm.out
    have hm_pos : 0 < (m : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm.out)
    have hcast : ∀ {n : ℕ} (hn : n = m) (w : Fin 2 → (ZMod n)ˣ),
        (∀ i, ((hn ▸ w) i : ZMod m) = ((![1, u] i : (ZMod m)ˣ) : ZMod m)) →
          hn ▸ w = ![1, u] := by
      intro n hn w hw'
      subst hn
      ext i
      exact hw' i
    have hw : Int.natAbs_natCast m ▸ rolfsenLensWeights (m : ℤ) b hm0 hab = ![1, u] := by
      refine hcast (Int.natAbs_natCast m) _ fun i ↦ ?_
      have hrec : ∀ {n : ℕ} (hn : n = m) (w : Fin 2 → (ZMod n)ˣ) (j : Fin 2),
          (((hn ▸ w) j : (ZMod m)ˣ) : ZMod m) = hn ▸ (w j : ZMod n) := by
        intro n hn w j; subst hn; rfl
      rw [hrec (Int.natAbs_natCast m)]
      fin_cases i
      · simp
      · simp only [Fin.mk_one, rolfsenLensWeights_one, coe_rolfsenLensUnit,
          Int.sign_eq_one_of_pos hm_pos, one_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact hbu
    let _ : NeZero (m : ℤ).natAbs := ⟨Int.natAbs_ne_zero.mpr hm0⟩
    refine ⟨(m : ℤ), b, hab, ⟨e₀.trans <| (lensSpaceUnitScaleHomeomorph m ℓ).trans <|
      (lensSpaceCastHomeomorph (Int.natAbs_natCast m).symm ![1, u]
        (rolfsenLensWeights (m : ℤ) b hm0 hab) ?_).trans
        (lensSpaceManifoldHomeomorphLensSpace hm0 hab).symm⟩⟩
    exact eq_of_heq ((heq_of_eq hw.symm).trans (by cases Int.natAbs_natCast m; rfl))
  · refine ⟨0, 1, isCoprime_zero_left.mpr isUnit_one,
      ⟨e₀.trans (lensSpaceManifoldZeroHomeomorph 1 (isCoprime_zero_left.mpr isUnit_one)).symm⟩⟩

/-- Predicate asserting that Dehn surgery on a link neighborhood `h` along slopes `s` produces a
lens space manifold. -/
def IsLensSpaceSurgery {ι : Type*} {X : Type} [TopologicalSpace X] [T2Space X]
    {f : ι → Circle → X} {Φ : ι → SolidTorus → X}
    (h : IsSolidTorusLinkNeighborhood f Φ)
    (s : ∀ i, Slope (h.neighborhood i).framedBoundaryTorus.H) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y), Nonempty (LinkDehnFilling h s Y) ∧ IsLensSpaceManifold Y

/-- Definitional unfolding of `IsLensSpaceSurgery`. -/
theorem isLensSpaceSurgery_def {ι : Type*} {X : Type} [TopologicalSpace X] [T2Space X]
    {f : ι → Circle → X} {Φ : ι → SolidTorus → X}
    (h : IsSolidTorusLinkNeighborhood f Φ)
    (s : ∀ i, Slope (h.neighborhood i).framedBoundaryTorus.H) :
    IsLensSpaceSurgery h s =
      (∃ (Y : Type) (_ : TopologicalSpace Y),
        Nonempty (LinkDehnFilling h s Y) ∧ IsLensSpaceManifold Y) := by
  unfold IsLensSpaceSurgery
  rfl

/-- Logical characterization of `IsLensSpaceSurgery`. -/
@[simp] theorem isLensSpaceSurgery_iff {ι : Type*} {X : Type} [TopologicalSpace X] [T2Space X]
    {f : ι → Circle → X} {Φ : ι → SolidTorus → X}
    (h : IsSolidTorusLinkNeighborhood f Φ)
    (s : ∀ i, Slope (h.neighborhood i).framedBoundaryTorus.H) :
    IsLensSpaceSurgery h s ↔
      ∃ (Y : Type) (_ : TopologicalSpace Y),
        Nonempty (LinkDehnFilling h s Y) ∧ IsLensSpaceManifold Y :=
  Iff.rfl

/-- Any link Dehn filling `F : LinkDehnFilling h s Y` (in any universe) realizing a lens space
surgery `hL : IsLensSpaceSurgery h s` yields a lens space manifold `Y`. -/
theorem IsLensSpaceSurgery.isLensSpaceManifold {ι : Type*} [Finite ι] {X : Type}
    [TopologicalSpace X] [T2Space X] {f : ι → Circle → X} {Φ : ι → SolidTorus → X}
    {h : IsSolidTorusLinkNeighborhood f Φ}
    {s : ∀ i, Slope (h.neighborhood i).framedBoundaryTorus.H}
    (hL : IsLensSpaceSurgery h s) {Y : Type*} [TopologicalSpace Y]
    (F : LinkDehnFilling h s Y) : IsLensSpaceManifold Y := by
  obtain ⟨Y₀, _, ⟨F₀⟩, hL₀⟩ := hL
  obtain ⟨e, -⟩ :=
    LinkDehnFilling.exists_homeomorph_of_torusDehnNielsenBaer
      Homeomorph.torusDehnNielsenBaerProperty_proved F F₀
  exact hL₀.of_homeomorph e.symm

/-- For a finite-component link in a Hausdorff space, `IsLensSpaceSurgery h s` holds if and only if
every link Dehn filling along `s` is a lens space manifold. -/
theorem isLensSpaceSurgery_iff_forall {ι : Type*} [Finite ι] {X : Type} [TopologicalSpace X]
    [T2Space X] {f : ι → Circle → X} {Φ : ι → SolidTorus → X}
    (h : IsSolidTorusLinkNeighborhood f Φ)
    (s : ∀ i, Slope (h.neighborhood i).framedBoundaryTorus.H) :
    IsLensSpaceSurgery h s ↔
      ∀ {Y : Type} [TopologicalSpace Y], LinkDehnFilling h s Y → IsLensSpaceManifold Y := by
  refine ⟨fun hL _ _ F ↦ hL.isLensSpaceManifold F, fun hall ↦ ?_⟩
  obtain ⟨A, ⟨F₀⟩⟩ := h.exists_linkDehnFilling s
  exact ⟨h.linkDehnFillingSpace fun i ↦ (A i).torusHomeomorph, inferInstance, ⟨F₀⟩, hall F₀⟩

/-- On the Hopf link neighborhood, `(x₀, x₁)`-surgery is a lens space surgery if and only if
`hopfSurgerySpace x₀ x₁` satisfies `IsLensSpaceManifold`. -/
theorem isLensSpaceSurgery_hopfSlopes_iff (x₀ x₁ : OnePoint ℚ) :
    IsLensSpaceSurgery isSolidTorusLinkNeighborhood_hopfSolidTorus (hopfSlopes x₀ x₁) ↔
      IsLensSpaceManifold (hopfSurgerySpace x₀ x₁) := by
  refine ⟨fun h ↦ (isLensSpaceSurgery_iff_forall _ _).mp h (hopfSurgeryFilling x₀ x₁),
    fun h ↦ ⟨hopfSurgerySpace x₀ x₁, inferInstance, ⟨hopfSurgeryFilling x₀ x₁⟩, h⟩⟩

/-! ### 3. Unknot Dehn surgery realizes `LensSpaceManifold a b hab` for all coprime `(a, b)` -/

/-- Explicit Dehn filling realizing `LensSpaceManifold a b hab` as `slopeValue (a, b)`-surgery on
the standard unknot neighborhood `TauCeti.isSolidTorusNeighborhood_unknotSolidTorus` for every
coprime integer pair `(a, b)`. -/
noncomputable def unknotLensSpaceManifoldDehnFilling (a b : ℤ) (hab : IsCoprime a b) :
    DehnFilling isSolidTorusNeighborhood_unknotSolidTorus
      (isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.symm
        (slopeValue (a, b)))
      (LensSpaceManifold a b hab) := by
  by_cases ha : a = 0
  · have hb_ne : b ≠ 0 := by
      rintro rfl
      exact not_isUnit_zero (isCoprime_zero_left.mp (ha ▸ hab))
    have hslope : isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.longitude =
        isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.symm
          (slopeValue (a, b)) := by
      apply isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.injective
      rw [FramedBoundaryTorus.slopeEquiv_apply, Equiv.apply_symm_apply,
        FramedBoundaryTorus.value_longitude, slopeValue_of_snd_ne_zero hb_ne, ha, Int.cast_zero,
        zero_div]
    exact (DehnFilling.changeSlope unknotZeroDehnFilling hslope).transHomeomorph <|
      (Homeomorph.prodComm Circle (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).trans
        (lensSpaceManifoldEqZeroHomeomorph b ha hab).symm
  · let p : ℕ := a.natAbs
    let _ : NeZero p := ⟨Int.natAbs_ne_zero.mpr ha⟩
    let q : ℤ := a.sign * b
    let s : ℤ := (isCoprime_natAbs_sign_mul ha hab).choose
    let t : ℤ := (isCoprime_natAbs_sign_mul ha hab).choose_spec.choose
    have hst : s * (p : ℤ) + t * q = 1 :=
      (isCoprime_natAbs_sign_mul ha hab).choose_spec.choose_spec
    let ℓ : Fin 2 → (ZMod p)ˣ := ![1, -rolfsenLensUnit a b ha hab]
    have hℓ : (ℓ 1 : ZMod p) = -q * ℓ 0 := by
      simp [ℓ, q]
    have hslope :
        isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.symm
          (slopeValue ((p : ℤ), q)) =
        isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.symm
          (slopeValue (a, b)) := by
      rw [slopeValue_natAbs_sign_mul ha]
    exact (DehnFilling.changeSlope
      (unknotLensSpaceDehnFilling p ℓ hst hℓ) hslope).transHomeomorph <|
      (lensSpaceNegSecondHomeomorph p 1 (rolfsenLensUnit a b ha hab)).trans
        (lensSpaceManifoldHomeomorphLensSpace ha hab).symm

/-- Existence of a Dehn filling of the unknot exterior realizing `LensSpaceManifold a b hab` along
`slopeValue (a, b)` for every coprime integer pair `(a, b)`. -/
theorem nonempty_dehnFilling_unknot_lensSpaceManifold (a b : ℤ) (hab : IsCoprime a b) :
    Nonempty
      (DehnFilling isSolidTorusNeighborhood_unknotSolidTorus
        (isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.symm
          (slopeValue (a, b)))
        (LensSpaceManifold a b hab)) :=
  ⟨unknotLensSpaceManifoldDehnFilling a b hab⟩

/-- Every Dehn filling `Y` of `TauCeti.isSolidTorusNeighborhood_unknotSolidTorus` along
`slopeValue (a, b)` for coprime integers `(a, b)` is homeomorphic to `LensSpaceManifold a b hab`
(including $L(\pm 1, b) \cong \mathbb{S}^3$ and $L(0, \pm 1) \cong
\mathbb{S}^2 \times \mathbb{S}^1$). -/
theorem nonempty_homeomorph_lensSpaceManifold_of_unknot_slopeValue {a b : ℤ}
    (hab : IsCoprime a b) {Y : Type*} [TopologicalSpace Y]
    (F : DehnFilling isSolidTorusNeighborhood_unknotSolidTorus
      (isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.symm
        (slopeValue (a, b)))
      Y) :
    Nonempty (Y ≃ₜ LensSpaceManifold a b hab) := by
  obtain ⟨e, -⟩ :=
    DehnFilling.exists_homeomorph_of_torusDehnNielsenBaer
      Homeomorph.torusDehnNielsenBaerProperty_proved F
      (unknotLensSpaceManifoldDehnFilling a b hab)
  exact ⟨e⟩

end Papers.arxiv_2410_13014
