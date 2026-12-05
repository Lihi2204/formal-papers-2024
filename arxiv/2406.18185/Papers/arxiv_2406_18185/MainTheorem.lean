module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schenzel, "A note on Deligne's
   formula", arXiv:2406.18185, https://arxiv.org/abs/2406.18185, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107754. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.LocalCohomology.IdealTransform
public import Papers.arxiv_2406_18185.GlobalCech
public import Papers.arxiv_2406_18185.Homomorphisms
public import Papers.arxiv_2406_18185.NagataExample
public import Papers.arxiv_2406_18185.WeaklySecant

import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Injective

/-!
# Proof of the Main Results and Nagata Counterexample Wiring

This module formalizes Section 4 (, , Proof of Theorem
 (1)–(3)) and the final Čech/weakly-secant wiring of Example  from
Peter Schenzel, *A note on Deligne's formula* (`arXiv:2406.18185`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_18185.localCohomologyOneToCechH1`,
  `Papers.arxiv_2406_18185.localCohomologyOneToCechH1_comp_toLocalCohomologyOne`,
  `Papers.arxiv_2406_18185.localCohomologyOneToCechH1_natural`,
  `Papers.arxiv_2406_18185.injective_localCohomologyOneToCechH1`,
  `Papers.arxiv_2406_18185.cokerCechRhoEquivCokerLocalCohomologyOne`: the commutative 4-term
  comparison diagram between local cohomology and Čech cohomology, injectivity of
  `H^1_J(M) → \check{H}^1_x(M)`, and the canonical cokernel isomorphism
  `\check{D}^0_x(M) / im(\rho_M) ≃ \check{H}^1_x(M) / im(H^1_J(M))`.
* `Papers.arxiv_2406_18185.globalCechZeroToCechH1IdealTransform`,
  `Papers.arxiv_2406_18185.exact_cechRho_globalCechZeroToCechH1IdealTransform`,
  `Papers.arxiv_2406_18185.surjective_globalCechZeroToCechH1IdealTransform`,
  `Papers.arxiv_2406_18185.cokerCechRhoEquivCechH1IdealTransform`,
  `Papers.arxiv_2406_18185.cokerLocalCohomologyOneEquivCechH1IdealTransform`,
  `Papers.arxiv_2406_18185.prop4_bijective_cechRho_iff`: the short exact sequence
  `0 → \mathcal{D}_J(M) → \check{D}^0_x(M) → \check{H}^1_x(\mathcal{D}_J(M)) → 0`, the quotient
  identification `\check{H}^1_x(M) / im(H^1_J(M)) ≃ \check{H}^1_x(\mathcal{D}_J(M))`, and the
  necessary and sufficient criterion for `\rho_M` to be an isomorphism.
* `Papers.arxiv_2406_18185.thmI_part1`, `Papers.arxiv_2406_18185.thmI_part2`,
  `Papers.arxiv_2406_18185.thmI_part3_cechRho`,
  `Papers.arxiv_2406_18185.thmI_part3_invLimTheta`, `Papers.arxiv_2406_18185.thmI_part3`,
  `Papers.arxiv_2406_18185.thmI`: parts (1)–(3) of the main theorem characterizing when
  `\theta_M` and `\rho_M` are isomorphisms, together with the weakly pro-regular and Noetherian
  consequences (`bijective_cechRho_of_isWeaklySecant`, `bijective_cechRho_of_isWeaklyProRegular`,
  `bijective_localCohomologyOneToCechH1_of_isWeaklyProRegular`,
  `bijective_cechRho_of_isNoetherianRing`, `bijective_invLimTheta_of_isNoetherianRing`).
* `Papers.arxiv_2406_18185.globalCechZeroSingletonEquiv`,
  `Papers.arxiv_2406_18185.nagata_not_surjective_cechRho`,
  `Papers.arxiv_2406_18185.nagata_not_bijective_cechRho`,
  `Papers.arxiv_2406_18185.nagata_not_bijective_invLimTheta`,
  `Papers.arxiv_2406_18185.nagata_not_isWeaklySecant`,
  `Papers.arxiv_2406_18185.nagata_not_isProZero_H1`: non-surjectivity of `\rho_S` for the
  self-injective Nagata idealization `S = K⟦X⟧ ⋉ E` and failure of weak secancy / pro-zero
  `H_1((X, 0)^n; S)`.

## Source correspondence

In `arx-del.tex` (`arXiv:2406.18185`):

* Introduction Theorem  (lines 204–223) and Section 4 Proof of Theorem
   (lines 498–520): `thmI_part1`, `thmI_part2`, `thmI_part3_cechRho`,
  `thmI_part3_invLimTheta`, `thmI_part3`, `thmI`, `bijective_cechRho_of_isWeaklySecant`,
  `bijective_invLimTheta_of_isWeaklySecant`, `bijective_cechRho_of_isNoetherianRing`,
  `bijective_invLimTheta_of_isNoetherianRing`.
* Section 4 Lemma  (lines 447–469): `subtype_comp_cechH0EquivPowerTorsion`,
  `localCohomologyOneToCechH1`, `localCohomologyOneToCechH1_toLocalCohomologyOne`,
  `localCohomologyOneToCechH1_comp_toLocalCohomologyOne`, `localCohomologyOneToCechH1_natural`,
  `injective_localCohomologyOneToCechH1`, `cokerCechRhoEquivCokerLocalCohomologyOne`,
  `bijective_cechRho_of_isWeaklyProRegular`,
  `bijective_localCohomologyOneToCechH1_of_isWeaklyProRegular`.
* Section 4 Proposition  (lines 475–495): `globalCechZeroToCechH1IdealTransform`,
  `ker_globalCechZeroToCechH1IdealTransform`, `exact_cechRho_globalCechZeroToCechH1IdealTransform`,
  `surjective_globalCechZeroToCechH1IdealTransform`, `cokerCechRhoEquivCechH1IdealTransform`,
  `cokerLocalCohomologyOneEquivCechH1IdealTransform`, `prop4_bijective_cechRho_iff`.
* Section 4 Example  (lines 523–544): `globalCechZeroSingletonEquiv`,
  `nagata_not_surjective_cechRho`, `nagata_not_bijective_cechRho`,
  `nagata_not_bijective_invLimTheta`, `nagata_not_isWeaklySecant`, `nagata_not_isProZero_H1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_18185

open CategoryTheory TauCeti

universe u v

/-! ### Comparison Diagram Between Local and Čech Cohomology -/

section ComparisonDiagram

variable {R : Type u} [CommRing R] {k : ℕ}

/-- Commutativity of the first square of the comparison diagram: the isomorphism
`\check{H}^0_x(M) ≃ₗ[R] \Gamma_J(M)` commutes with the canonical inclusions into `M`. -/
theorem subtype_comp_cechH0EquivPowerTorsion (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] :
    ((Ideal.span (Set.range x)).powerTorsion M).subtype ∘ₗ
        (cechH0EquivPowerTorsion x M).toLinearMap =
      cechH0ToModule x M := by
  ext z
  simp

/-- The image of `M → \mathcal{D}_J(M)` maps into the image of `M → \check{D}^0_x(M)` under
`\rho_M`. -/
theorem range_toIdealTransform_le_comap_cechRho (x : Fin k → R) (M : Type v)
    [AddCommGroup M] [Module R M] :
    LinearMap.range (Ideal.idealTransform.toIdealTransform (Ideal.span (Set.range x)) M) ≤
      (LinearMap.range (toGlobalCechZero x M)).comap (cechRho x M) := by
  rintro _ ⟨m, rfl⟩
  rw [Submodule.mem_comap, ← LinearMap.comp_apply, cechRho_comp_toIdealTransform]
  exact LinearMap.mem_range_self _ m

/-- The canonical natural `R`-linear comparison homomorphism
`H^1_J(M) →ₗ[R] \check{H}^1_x(M)` induced by `\rho_M : \mathcal{D}_J(M) → \check{D}^0_x(M)`. -/
def localCohomologyOneToCechH1 (x : Fin k → R) (M : ModuleCat.{u} R) :
    ((localCohomology (Ideal.span (Set.range x)) 1).obj M : Type u) →ₗ[R]
      cechCohomology x M 1 :=
  (cokerToGlobalCechZeroEquivCechH1 x M).toLinearMap.comp
    ((Submodule.mapQ _ _ (cechRho x M) (range_toIdealTransform_le_comap_cechRho x M)).comp
      (Ideal.idealTransform.cokerToIdealTransformEquivLocalCohomologyOne
        (Ideal.span (Set.range x)) M).symm.toLinearMap)

/-- Definitional expansion of `localCohomologyOneToCechH1`. -/
theorem localCohomologyOneToCechH1_def (x : Fin k → R) (M : ModuleCat.{u} R) :
    localCohomologyOneToCechH1 x M =
      (cokerToGlobalCechZeroEquivCechH1 x M).toLinearMap.comp
        ((Submodule.mapQ _ _ (cechRho x M) (range_toIdealTransform_le_comap_cechRho x M)).comp
          (Ideal.idealTransform.cokerToIdealTransformEquivLocalCohomologyOne
            (Ideal.span (Set.range x)) M).symm.toLinearMap) := by
  rfl

/-- Elementwise commutativity of the rightmost square of the comparison diagram:
`(H^1_J(M) → \check{H}^1_x(M)) ∘ (\mathcal{D}_J(M) → H^1_J(M))` equals
`(\check{D}^0_x(M) → \check{H}^1_x(M)) ∘ \rho_M`. -/
@[simp]
theorem localCohomologyOneToCechH1_toLocalCohomologyOne (x : Fin k → R) (M : ModuleCat.{u} R)
    (z : (Ideal.span (Set.range x)).idealTransform M) :
    localCohomologyOneToCechH1 x M
        (Ideal.idealTransform.toLocalCohomologyOne (Ideal.span (Set.range x)) M z) =
      globalCechZeroToCechH1 x M (cechRho x M z) := by
  let J : Ideal R := Ideal.span (Set.range x)
  have hmk : Ideal.idealTransform.toLocalCohomologyOne J M z =
      Ideal.idealTransform.cokerToIdealTransformEquivLocalCohomologyOne J M
        (Submodule.Quotient.mk z) :=
    (Ideal.idealTransform.cokerToIdealTransformEquivLocalCohomologyOne_apply J M z).symm
  rw [localCohomologyOneToCechH1_def, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, hmk,
    LinearEquiv.symm_apply_apply, Submodule.mapQ_apply, cokerToGlobalCechZeroEquivCechH1_apply]

/-- Commutativity of the rightmost square of the comparison diagram as linear maps. -/
theorem localCohomologyOneToCechH1_comp_toLocalCohomologyOne (x : Fin k → R) (M : ModuleCat.{u} R) :
    localCohomologyOneToCechH1 x M ∘ₗ
        (Ideal.idealTransform.toLocalCohomologyOne (Ideal.span (Set.range x)) M).hom =
      globalCechZeroToCechH1 x M ∘ₗ cechRho x M :=
  LinearMap.ext fun z ↦ localCohomologyOneToCechH1_toLocalCohomologyOne x M z

/-- Naturality of the comparison map `H^1_J(M) →ₗ[R] \check{H}^1_x(M)` in `M`. -/
theorem localCohomologyOneToCechH1_natural (x : Fin k → R) {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    cechCohomologyMap x f.hom 1 ∘ₗ localCohomologyOneToCechH1 x M =
      localCohomologyOneToCechH1 x N ∘ₗ
        ((localCohomology (Ideal.span (Set.range x)) 1).map f).hom := by
  let J : Ideal R := Ideal.span (Set.range x)
  ext u
  obtain ⟨z, rfl⟩ := Ideal.idealTransform.toLocalCohomologyOne_surjective J M u
  simp only [LinearMap.comp_apply]
  have h1 : ((localCohomology J 1).map f).hom (Ideal.idealTransform.toLocalCohomologyOne J M z) =
      Ideal.idealTransform.toLocalCohomologyOne J N (Ideal.idealTransform.map J f.hom z) :=
    (Ideal.idealTransform.toLocalCohomologyOne_map J f z).symm
  have h2 : cechCohomologyMap x f.hom 1 (globalCechZeroToCechH1 x M (cechRho x M z)) =
      globalCechZeroToCechH1 x N (globalCechZeroMap x f.hom (cechRho x M z)) :=
    LinearMap.congr_fun (globalCechZeroToCechH1_natural x f.hom) (cechRho x M z)
  have h3 : globalCechZeroMap x f.hom (cechRho x M z) =
      cechRho x N (Ideal.idealTransform.map J f.hom z) :=
    LinearMap.congr_fun (cechRho_natural x f.hom) z
  rw [localCohomologyOneToCechH1_toLocalCohomologyOne, h1,
    localCohomologyOneToCechH1_toLocalCohomologyOne, h2, h3]

/-- Injectivity of the natural comparison homomorphism `H^1_J(M) →ₗ[R] \check{H}^1_x(M)`. -/
theorem injective_localCohomologyOneToCechH1 (x : Fin k → R) (M : ModuleCat.{u} R) :
    Function.Injective (localCohomologyOneToCechH1 x M) := by
  let J : Ideal R := Ideal.span (Set.range x)
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨z, rfl⟩ := Ideal.idealTransform.toLocalCohomologyOne_surjective J M u
  rw [localCohomologyOneToCechH1_toLocalCohomologyOne] at hu
  have hmem : cechRho x M z ∈ LinearMap.range (toGlobalCechZero x M) := by
    rw [← ker_globalCechZeroToCechH1]
    exact hu
  obtain ⟨m, hm⟩ := hmem
  have hz : z = Ideal.idealTransform.toIdealTransform J M m := by
    apply injective_cechRho x M
    rw [← LinearMap.comp_apply, cechRho_comp_toIdealTransform]
    exact hm.symm
  rw [hz]
  exact Ideal.idealTransform.toLocalCohomologyOne_toIdealTransform J M m

private def globalCechZeroToCokerLocalCohomologyOne (x : Fin k → R) (M : ModuleCat.{u} R) :
    globalCechZero x M →ₗ[R]
      (cechCohomology x M 1 ⧸ LinearMap.range (localCohomologyOneToCechH1 x M)) :=
  (Submodule.mkQ (LinearMap.range (localCohomologyOneToCechH1 x M))).comp
    (globalCechZeroToCechH1 x M)

private theorem surjective_globalCechZeroToCokerLocalCohomologyOne (x : Fin k → R)
    (M : ModuleCat.{u} R) :
    Function.Surjective (globalCechZeroToCokerLocalCohomologyOne x M) :=
  (Submodule.mkQ_surjective _).comp (surjective_globalCechZeroToCechH1 x M)

private theorem ker_globalCechZeroToCokerLocalCohomologyOne (x : Fin k → R) (M : ModuleCat.{u} R) :
    LinearMap.ker (globalCechZeroToCokerLocalCohomologyOne x M) =
      LinearMap.range (cechRho x M) := by
  let J : Ideal R := Ideal.span (Set.range x)
  ext a
  simp only [globalCechZeroToCokerLocalCohomologyOne, LinearMap.mem_ker, LinearMap.comp_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨z, rfl⟩ := Ideal.idealTransform.toLocalCohomologyOne_surjective J M u
    rw [localCohomologyOneToCechH1_toLocalCohomologyOne] at hu
    have hdiff : globalCechZeroToCechH1 x M (a - cechRho x M z) = 0 := by
      rw [map_sub, hu, sub_self]
    have hmem : a - cechRho x M z ∈ LinearMap.range (toGlobalCechZero x M) := by
      rw [← ker_globalCechZeroToCechH1]
      exact hdiff
    obtain ⟨m, hm⟩ := hmem
    refine ⟨z + Ideal.idealTransform.toIdealTransform J M m, ?_⟩
    rw [map_add, ← LinearMap.comp_apply, cechRho_comp_toIdealTransform, hm]
    abel
  · rintro ⟨z, rfl⟩
    exact ⟨Ideal.idealTransform.toLocalCohomologyOne J M z,
      localCohomologyOneToCechH1_toLocalCohomologyOne x M z⟩

/-- Canonical `R`-linear isomorphism between cokernels:
`\check{D}^0_x(M) ⧸ im(\rho_M) ≃ₗ[R] \check{H}^1_x(M) ⧸ im(H^1_J(M) → \check{H}^1_x(M))`. -/
def cokerCechRhoEquivCokerLocalCohomologyOne (x : Fin k → R) (M : ModuleCat.{u} R) :
    (globalCechZero x M ⧸ LinearMap.range (cechRho x M)) ≃ₗ[R]
      (cechCohomology x M 1 ⧸ LinearMap.range (localCohomologyOneToCechH1 x M)) :=
  (Submodule.quotEquivOfEq _ _ (ker_globalCechZeroToCokerLocalCohomologyOne x M).symm).trans
    (LinearMap.quotKerEquivOfSurjective (globalCechZeroToCokerLocalCohomologyOne x M)
      (surjective_globalCechZeroToCokerLocalCohomologyOne x M))

/-- Definitional expansion of `cokerCechRhoEquivCokerLocalCohomologyOne` on its underlying
linear map. -/
theorem cokerCechRhoEquivCokerLocalCohomologyOne_def (x : Fin k → R) (M : ModuleCat.{u} R) :
    (cokerCechRhoEquivCokerLocalCohomologyOne x M).toLinearMap =
      Submodule.liftQ (LinearMap.range (cechRho x M))
        ((Submodule.mkQ (LinearMap.range (localCohomologyOneToCechH1 x M))).comp
          (globalCechZeroToCechH1 x M))
        (by
          rintro _ ⟨z, rfl⟩
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          exact ⟨Ideal.idealTransform.toLocalCohomologyOne (Ideal.span (Set.range x)) M z,
            localCohomologyOneToCechH1_toLocalCohomologyOne x M z⟩) := by
  apply Submodule.linearMap_qext
  ext a
  rfl

/-- Evaluation of `cokerCechRhoEquivCokerLocalCohomologyOne` on a coset representative. -/
@[simp]
theorem cokerCechRhoEquivCokerLocalCohomologyOne_apply (x : Fin k → R) (M : ModuleCat.{u} R)
    (a : globalCechZero x M) :
    cokerCechRhoEquivCokerLocalCohomologyOne x M (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (globalCechZeroToCechH1 x M a) := by
  rfl

end ComparisonDiagram

/-! ### Short Exact Sequence and Criterion for `\rho_M` -/

section PropFour

variable {R : Type u} [CommRing R] {k : ℕ}

/-- The canonical `R`-linear surjection `\check{D}^0_x(M) →ₗ[R] \check{H}^1_x(\mathcal{D}_J(M))`
obtained by composing `\check{D}^0_x(M) ≃ \check{D}^0_x(\mathcal{D}_J(M))` with the boundary
surjection `\check{D}^0_x(\mathcal{D}_J(M)) → \check{H}^1_x(\mathcal{D}_J(M))`. -/
def globalCechZeroToCechH1IdealTransform (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] :
    globalCechZero x M →ₗ[R]
      cechCohomology x ((Ideal.span (Set.range x)).idealTransform M) 1 :=
  (globalCechZeroToCechH1 x ((Ideal.span (Set.range x)).idealTransform M)).comp
    (globalCechZeroIdealTransformEquiv x M).toLinearMap

/-- Definitional expansion of `globalCechZeroToCechH1IdealTransform`. -/
theorem globalCechZeroToCechH1IdealTransform_def (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] :
    globalCechZeroToCechH1IdealTransform x M =
      (globalCechZeroToCechH1 x ((Ideal.span (Set.range x)).idealTransform M)).comp
        (globalCechZeroIdealTransformEquiv x M).toLinearMap := by
  rfl

/-- Evaluation of `globalCechZeroToCechH1IdealTransform`. -/
@[simp]
theorem globalCechZeroToCechH1IdealTransform_apply (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] (a : globalCechZero x M) :
    globalCechZeroToCechH1IdealTransform x M a =
      globalCechZeroToCechH1 x ((Ideal.span (Set.range x)).idealTransform M)
        (globalCechZeroIdealTransformEquiv x M a) := by
  rfl

/-- Surjectivity of `\check{D}^0_x(M) →ₗ[R] \check{H}^1_x(\mathcal{D}_J(M))`. -/
theorem surjective_globalCechZeroToCechH1IdealTransform (x : Fin k → R) (M : Type v)
    [AddCommGroup M] [Module R M] :
    Function.Surjective (globalCechZeroToCechH1IdealTransform x M) :=
  (surjective_globalCechZeroToCechH1 x _).comp (globalCechZeroIdealTransformEquiv x M).surjective

/-- The kernel of `\check{D}^0_x(M) → \check{H}^1_x(\mathcal{D}_J(M))` equals `im(\rho_M)`. -/
theorem ker_globalCechZeroToCechH1IdealTransform (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] :
    LinearMap.ker (globalCechZeroToCechH1IdealTransform x M) = LinearMap.range (cechRho x M) := by
  ext a
  rw [LinearMap.mem_ker, globalCechZeroToCechH1IdealTransform_apply, ← LinearMap.mem_ker,
    ker_globalCechZeroToCechH1, ← globalCechZeroIdealTransformEquiv_comp_cechRho,
    LinearMap.mem_range, LinearMap.mem_range]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, (globalCechZeroIdealTransformEquiv x M).injective hz⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, rfl⟩

/-- Exactness at `\check{D}^0_x(M)` of the short exact sequence
`0 → \mathcal{D}_J(M) →[\rho_M] \check{D}^0_x(M) → \check{H}^1_x(\mathcal{D}_J(M)) → 0`. -/
theorem exact_cechRho_globalCechZeroToCechH1IdealTransform (x : Fin k → R) (M : Type v)
    [AddCommGroup M] [Module R M] :
    Function.Exact (cechRho x M) (globalCechZeroToCechH1IdealTransform x M) := by
  rw [LinearMap.exact_iff, ker_globalCechZeroToCechH1IdealTransform]

/-- Canonical `R`-linear isomorphism
`\check{D}^0_x(M) ⧸ im(\rho_M) ≃ₗ[R] \check{H}^1_x(\mathcal{D}_J(M))`. -/
def cokerCechRhoEquivCechH1IdealTransform (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] :
    (globalCechZero x M ⧸ LinearMap.range (cechRho x M)) ≃ₗ[R]
      cechCohomology x ((Ideal.span (Set.range x)).idealTransform M) 1 :=
  (Submodule.quotEquivOfEq _ _ (ker_globalCechZeroToCechH1IdealTransform x M).symm).trans
    (LinearMap.quotKerEquivOfSurjective (globalCechZeroToCechH1IdealTransform x M)
      (surjective_globalCechZeroToCechH1IdealTransform x M))

/-- Definitional expansion of `cokerCechRhoEquivCechH1IdealTransform`. -/
theorem cokerCechRhoEquivCechH1IdealTransform_def (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] :
    cokerCechRhoEquivCechH1IdealTransform x M =
      (Submodule.quotEquivOfEq _ _ (ker_globalCechZeroToCechH1IdealTransform x M).symm).trans
        (LinearMap.quotKerEquivOfSurjective (globalCechZeroToCechH1IdealTransform x M)
          (surjective_globalCechZeroToCechH1IdealTransform x M)) := by
  rfl

/-- Evaluation of `cokerCechRhoEquivCechH1IdealTransform` on a coset representative. -/
@[simp]
theorem cokerCechRhoEquivCechH1IdealTransform_apply (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] (a : globalCechZero x M) :
    cokerCechRhoEquivCechH1IdealTransform x M (Submodule.Quotient.mk a) =
      globalCechZeroToCechH1IdealTransform x M a := by
  rfl

/-- Canonical `R`-linear isomorphism
`\check{H}^1_x(M) ⧸ im(H^1_J(M) → \check{H}^1_x(M)) ≃ₗ[R] \check{H}^1_x(\mathcal{D}_J(M))`. -/
def cokerLocalCohomologyOneEquivCechH1IdealTransform (x : Fin k → R) (M : ModuleCat.{u} R) :
    (cechCohomology x M 1 ⧸ LinearMap.range (localCohomologyOneToCechH1 x M)) ≃ₗ[R]
      cechCohomology x ((Ideal.span (Set.range x)).idealTransform M) 1 :=
  (cokerCechRhoEquivCokerLocalCohomologyOne x M).symm.trans
    (cokerCechRhoEquivCechH1IdealTransform x M)

/-- Definitional expansion of `cokerLocalCohomologyOneEquivCechH1IdealTransform`. -/
theorem cokerLocalCohomologyOneEquivCechH1IdealTransform_def (x : Fin k → R) (M : ModuleCat.{u} R) :
    cokerLocalCohomologyOneEquivCechH1IdealTransform x M =
      (cokerCechRhoEquivCokerLocalCohomologyOne x M).symm.trans
        (cokerCechRhoEquivCechH1IdealTransform x M) := by
  rfl

/-- Evaluation of `cokerLocalCohomologyOneEquivCechH1IdealTransform` on classes from
`\check{D}^0_x(M)`. -/
@[simp]
theorem cokerLocalCohomologyOneEquivCechH1IdealTransform_apply (x : Fin k → R)
    (M : ModuleCat.{u} R) (a : globalCechZero x M) :
    cokerLocalCohomologyOneEquivCechH1IdealTransform x M
        (Submodule.Quotient.mk (globalCechZeroToCechH1 x M a)) =
      globalCechZeroToCechH1IdealTransform x M a := by
  rw [cokerLocalCohomologyOneEquivCechH1IdealTransform_def, LinearEquiv.trans_apply,
    ← cokerCechRhoEquivCokerLocalCohomologyOne_apply, LinearEquiv.symm_apply_apply,
    cokerCechRhoEquivCechH1IdealTransform_apply]

/-- Necessary and sufficient criterion for `\rho_M : \mathcal{D}_J(M) → \check{D}^0_x(M)` to be an
isomorphism: `\rho_M` is bijective if and only if `\check{H}^1_x(\mathcal{D}_J(M)) = 0`. -/
theorem prop4_bijective_cechRho_iff (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    Function.Bijective (cechRho x M) ↔
      Subsingleton (cechCohomology x ((Ideal.span (Set.range x)).idealTransform M) 1) := by
  rw [show Function.Bijective (cechRho x M) ↔ Function.Surjective (cechRho x M) from
      ⟨fun h ↦ h.2, fun h ↦ ⟨injective_cechRho x M, h⟩⟩,
    ← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff]
  exact (cokerCechRhoEquivCechH1IdealTransform x M).toEquiv.subsingleton_congr

end PropFour

/-! ### Proof of the Main Theorem -/

section MainTheorem

variable {R : Type u} [CommRing R] {k : ℕ}

/-- First local cohomology vanishes on any injective `R`-module: `H^1_J(I) = 0`. -/
theorem subsingleton_localCohomology_one_of_injective (J : Ideal R) (I : Type u) [AddCommGroup I]
    [Module R I] [Module.Injective R I] :
    Subsingleton ((localCohomology J 1).obj (ModuleCat.of R I)) := by
  refine subsingleton_of_forall_eq 0 fun u ↦ ?_
  obtain ⟨z, rfl⟩ := Ideal.idealTransform.toLocalCohomologyOne_surjective J (ModuleCat.of R I) u
  obtain ⟨y, rfl⟩ := Ideal.idealTransform.surjective_toIdealTransform_of_injective J I z
  exact Ideal.idealTransform.toLocalCohomologyOne_toIdealTransform J (ModuleCat.of R I) y

/-- For any injective `R`-module `I`, `\rho_I : \mathcal{D}_J(I) → \check{D}^0_x(I)` is bijective
if and only if `\check{H}^1_x(I) = 0`. -/
theorem bijective_cechRho_iff_subsingleton_cechH1_of_injective (x : Fin k → R) (I : Type u)
    [AddCommGroup I] [Module R I] [Module.Injective R I] :
    Function.Bijective (cechRho x I) ↔ Subsingleton (cechCohomology x I 1) := by
  let Iobj : ModuleCat.{u} R := ModuleCat.of R I
  have hH1 : Subsingleton ((localCohomology (Ideal.span (Set.range x)) 1).obj Iobj) :=
    subsingleton_localCohomology_one_of_injective (Ideal.span (Set.range x)) I
  have hrange : LinearMap.range (localCohomologyOneToCechH1 x Iobj) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨u, rfl⟩
    rw [Subsingleton.elim u 0, map_zero]
  have heq : (globalCechZero x I ⧸ LinearMap.range (cechRho x I)) ≃ₗ[R]
      cechCohomology x I 1 :=
    (cokerCechRhoEquivCokerLocalCohomologyOne x Iobj).trans
      ((Submodule.quotEquivOfEq _ ⊥ hrange).trans (Submodule.quotEquivOfEqBot ⊥ rfl))
  rw [show Function.Bijective (cechRho x I) ↔ Function.Surjective (cechRho x I) from
      ⟨fun h ↦ h.2, fun h ↦ ⟨injective_cechRho x I, h⟩⟩,
    ← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff]
  exact heq.toEquiv.subsingleton_congr

/-- Equivalence between bijectivity of `\theta_M` and bijectivity of `\rho_M`. -/
theorem bijective_invLimTheta_iff_bijective_cechRho (x : Fin k → R) (M : Type v) [AddCommGroup M]
    [Module R M] :
    Function.Bijective (invLimTheta (Ideal.span (Set.range x)) M) ↔
      Function.Bijective (cechRho x M) := by
  have hcomp :
      (invLimSigma x M : _ → _) ∘ (invLimTheta (Ideal.span (Set.range x)) M : _ → _) =
        (cechRho x M : _ → _) :=
    congrArg DFunLike.coe (invLimSigma_comp_invLimTheta x M)
  rw [← hcomp]
  exact (Function.Bijective.of_comp_iff' (bijective_invLimSigma x M)
    (invLimTheta (Ideal.span (Set.range x)) M)).symm

/-- Part (1) of the main theorem: `\theta_M` and `\rho_M` are injective and `\sigma_M` is an
isomorphism. -/
theorem thmI_part1 (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    Function.Injective (invLimTheta (Ideal.span (Set.range x)) M) ∧
      Function.Injective (cechRho x M) ∧
      Function.Bijective (invLimSigma x M) :=
  ⟨injective_invLimTheta_span x M, injective_cechRho x M, bijective_invLimSigma x M⟩

/-- Part (2) of the main theorem: `\theta_M` (respectively `\rho_M`) is an isomorphism if and only
if `\check{H}^1_x(\mathcal{D}_J(M)) = 0`. -/
theorem thmI_part2 (x : Fin k → R) (M : Type v) [AddCommGroup M] [Module R M] :
    (Function.Bijective (invLimTheta (Ideal.span (Set.range x)) M) ↔
        Subsingleton (cechCohomology x ((Ideal.span (Set.range x)).idealTransform M) 1)) ∧
      (Function.Bijective (cechRho x M) ↔
        Subsingleton (cechCohomology x ((Ideal.span (Set.range x)).idealTransform M) 1)) :=
  ⟨(bijective_invLimTheta_iff_bijective_cechRho x M).trans (prop4_bijective_cechRho_iff x M),
    prop4_bijective_cechRho_iff x M⟩

/-- If `x : Fin k → R` is weakly secant, then
`\theta_M : \mathcal{D}_J(M) → \varprojlim_{y ∈ J} M_y` is bijective for every `R`-module
`M : Type u`. -/
theorem bijective_invLimTheta_of_isWeaklySecant {x : Fin k → R} (hx : IsWeaklySecant x)
    (M : Type u) [AddCommGroup M] [Module R M] :
    Function.Bijective (invLimTheta (Ideal.span (Set.range x)) M) := by
  let J : Ideal R := Ideal.span (Set.range x)
  refine ⟨injective_invLimTheta_span x M, ?_⟩
  let Mobj : ModuleCat.{u} R := ModuleCat.of R M
  let I0 : ModuleCat.{u} R := CategoryTheory.Injective.under Mobj
  let f0 : Mobj ⟶ I0 := CategoryTheory.Injective.ι Mobj
  have hf0_inj : Function.Injective f0.hom := (ModuleCat.mono_iff_injective f0).mp inferInstance
  have hI0_cat : CategoryTheory.Injective (ModuleCat.of R (I0 : Type u)) :=
    inferInstanceAs (CategoryTheory.Injective I0)
  have hI0_mod : Module.Injective R (I0 : Type u) :=
    Module.injective_module_of_injective_object R (I0 : Type u)
  let Q : Type u := (I0 : Type u) ⧸ LinearMap.range f0.hom
  let q : (I0 : Type u) →ₗ[R] Q := Submodule.mkQ (LinearMap.range f0.hom)
  let I1 : ModuleCat.{u} R := CategoryTheory.Injective.under (ModuleCat.of R Q)
  let ι1 : ModuleCat.of R Q ⟶ I1 := CategoryTheory.Injective.ι (ModuleCat.of R Q)
  have hι1_inj : Function.Injective ι1.hom := (ModuleCat.mono_iff_injective ι1).mp inferInstance
  let f1 : (I0 : Type u) →ₗ[R] (I1 : Type u) := ι1.hom.comp q
  have hexact : Function.Exact f0.hom f1 := by
    rw [LinearMap.exact_iff, LinearMap.ker_comp, LinearMap.ker_eq_bot.mpr hι1_inj,
      Submodule.comap_bot, Submodule.ker_mkQ]
  have hθ0_bij : Function.Bijective (invLimTheta J (I0 : Type u)) :=
    (bijective_invLimTheta_iff_bijective_cechRho x (I0 : Type u)).mpr
      ((bijective_cechRho_iff_subsingleton_cechH1_of_injective x (I0 : Type u)).mpr
        (hx.subsingleton_cechCohomology_one_of_injective (I0 : Type u)))
  intro b
  obtain ⟨z0, hz0⟩ := hθ0_bij.2 (locInvLimMap J f0.hom b)
  have hmap1 : Ideal.idealTransform.map J f1 z0 = 0 := by
    apply injective_invLimTheta_span x (I1 : Type u)
    rw [map_zero, ← LinearMap.comp_apply, ← invLimTheta_natural J f1, LinearMap.comp_apply, hz0]
    exact (exact_locInvLimMap J hf0_inj hexact _).mpr ⟨b, rfl⟩
  obtain ⟨z, hz⟩ := (Ideal.idealTransform.exact_map J hf0_inj hexact z0).mp hmap1
  refine ⟨z, ?_⟩
  apply injective_locInvLimMap J hf0_inj
  rw [← LinearMap.comp_apply, invLimTheta_natural J f0.hom, LinearMap.comp_apply, hz, hz0]

/-- If `x : Fin k → R` is weakly secant, then `\rho_M : \mathcal{D}_J(M) → \check{D}^0_x(M)` is
bijective for every `R`-module `M : Type u`. -/
theorem bijective_cechRho_of_isWeaklySecant {x : Fin k → R} (hx : IsWeaklySecant x)
    (M : Type u) [AddCommGroup M] [Module R M] :
    Function.Bijective (cechRho x M) :=
  (bijective_invLimTheta_iff_bijective_cechRho x M).mp
    (bijective_invLimTheta_of_isWeaklySecant hx M)

/-- Part (3) of the main theorem for `\rho_M`: `\rho_M` is an isomorphism for every `R`-module `M`
if and only if `x` is weakly secant. -/
theorem thmI_part3_cechRho (x : Fin k → R) :
    (∀ (M : Type u) [AddCommGroup M] [Module R M], Function.Bijective (cechRho x M)) ↔
      IsWeaklySecant x := by
  constructor
  · intro h
    rw [isWeaklySecant_iff_forall_injective_cechCohomology]
    intro I _ _ _
    exact (bijective_cechRho_iff_subsingleton_cechH1_of_injective x I).mp (h I)
  · intro hx M _ _
    exact bijective_cechRho_of_isWeaklySecant hx M

/-- Part (3) of the main theorem for `\theta_M`: `\theta_M` is an isomorphism for every `R`-module
`M` if and only if `x` is weakly secant. -/
theorem thmI_part3_invLimTheta (x : Fin k → R) :
    (∀ (M : Type u) [AddCommGroup M] [Module R M],
        Function.Bijective (invLimTheta (Ideal.span (Set.range x)) M)) ↔
      IsWeaklySecant x := by
  rw [← thmI_part3_cechRho x]
  exact forall_congr' fun M ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    bijective_invLimTheta_iff_bijective_cechRho x M

/-- Part (3) of the main theorem combining both `\theta_M` and `\rho_M`, stated directly in terms
of the pro-zero condition on `{H_1(x^(n); R)}_{n ≥ 1}`. -/
theorem thmI_part3 (x : Fin k → R) :
    ((∀ (M : Type u) [AddCommGroup M] [Module R M],
          Function.Bijective (invLimTheta (Ideal.span (Set.range x)) M)) ↔
        (koszulHomologyTower x R 1).IsProZero) ∧
      ((∀ (M : Type u) [AddCommGroup M] [Module R M], Function.Bijective (cechRho x M)) ↔
        (koszulHomologyTower x R 1).IsProZero) :=
  ⟨(thmI_part3_invLimTheta x).trans (isWeaklySecant_iff_module x),
    (thmI_part3_cechRho x).trans (isWeaklySecant_iff_module x)⟩

/-- Combined statement of the main theorem (commutative triangle plus parts (1)–(3)). -/
theorem thmI (x : Fin k → R) :
    (∀ (M : Type u) [AddCommGroup M] [Module R M],
      invLimSigma x M ∘ₗ invLimTheta (Ideal.span (Set.range x)) M = cechRho x M ∧
      (Function.Injective (invLimTheta (Ideal.span (Set.range x)) M) ∧
        Function.Injective (cechRho x M) ∧
        Function.Bijective (invLimSigma x M)) ∧
      ((Function.Bijective (invLimTheta (Ideal.span (Set.range x)) M) ↔
          Subsingleton (cechCohomology x ((Ideal.span (Set.range x)).idealTransform M) 1)) ∧
        (Function.Bijective (cechRho x M) ↔
          Subsingleton (cechCohomology x ((Ideal.span (Set.range x)).idealTransform M) 1)))) ∧
    ((∀ (M : Type u) [AddCommGroup M] [Module R M],
        Function.Bijective (invLimTheta (Ideal.span (Set.range x)) M)) ↔
      (koszulHomologyTower x R 1).IsProZero) ∧
    ((∀ (M : Type u) [AddCommGroup M] [Module R M], Function.Bijective (cechRho x M)) ↔
      (koszulHomologyTower x R 1).IsProZero) :=
  ⟨fun M _ _ ↦ ⟨invLimSigma_comp_invLimTheta x M, thmI_part1 x M, thmI_part2 x M⟩,
    (thmI_part3 x).1, (thmI_part3 x).2⟩

/-- When `x` is weakly secant, the comparison map `H^1_J(M) → \check{H}^1_x(M)` is bijective for
every `R`-module `M`. -/
theorem bijective_localCohomologyOneToCechH1_of_isWeaklySecant {x : Fin k → R}
    (hx : IsWeaklySecant x) (M : ModuleCat.{u} R) :
    Function.Bijective (localCohomologyOneToCechH1 x M) := by
  refine ⟨injective_localCohomologyOneToCechH1 x M, ?_⟩
  have hsub : Subsingleton (globalCechZero x M ⧸ LinearMap.range (cechRho x M)) :=
    Submodule.Quotient.subsingleton_iff.mpr
      (LinearMap.range_eq_top.mpr (bijective_cechRho_of_isWeaklySecant hx M).2)
  have hsub' :
      Subsingleton (cechCohomology x M 1 ⧸ LinearMap.range (localCohomologyOneToCechH1 x M)) :=
    (cokerCechRhoEquivCokerLocalCohomologyOne x M).toEquiv.subsingleton_congr.mp hsub
  exact LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp hsub')

/-- Weakly pro-regularity implies `\rho_M : \mathcal{D}_J(M) → \check{D}^0_x(M)` is bijective. -/
theorem bijective_cechRho_of_isWeaklyProRegular {x : Fin k → R} (hx : IsWeaklyProRegular x)
    (M : Type u) [AddCommGroup M] [Module R M] :
    Function.Bijective (cechRho x M) :=
  bijective_cechRho_of_isWeaklySecant hx.isWeaklySecant M

/-- Weakly pro-regularity implies `H^1_J(M) → \check{H}^1_x(M)` is bijective. -/
theorem bijective_localCohomologyOneToCechH1_of_isWeaklyProRegular {x : Fin k → R}
    (hx : IsWeaklyProRegular x) (M : ModuleCat.{u} R) :
    Function.Bijective (localCohomologyOneToCechH1 x M) :=
  bijective_localCohomologyOneToCechH1_of_isWeaklySecant hx.isWeaklySecant M

/-- Over a Noetherian ring `R`, `\rho_M : \mathcal{D}_J(M) → \check{D}^0_x(M)` is bijective for
every `R`-module `M`. -/
theorem bijective_cechRho_of_isNoetherianRing [IsNoetherianRing R] (x : Fin k → R) (M : Type u)
    [AddCommGroup M] [Module R M] :
    Function.Bijective (cechRho x M) :=
  bijective_cechRho_of_isWeaklySecant (isWeaklySecant_of_isNoetherianRing x) M

/-- Over a Noetherian ring `R`, `\theta_M : \mathcal{D}_J(M) → \varprojlim_{y ∈ J} M_y` is
bijective for every `R`-module `M`. -/
theorem bijective_invLimTheta_of_isNoetherianRing [IsNoetherianRing R] (x : Fin k → R) (M : Type u)
    [AddCommGroup M] [Module R M] :
    Function.Bijective (invLimTheta (Ideal.span (Set.range x)) M) :=
  bijective_invLimTheta_of_isWeaklySecant (isWeaklySecant_of_isNoetherianRing x) M

/-- Canonical `R`-linear isomorphism `\mathcal{D}_J(M) ≃ₗ[R] \check{D}^0_x(M)` whenever `x` is
weakly secant. -/
def idealTransformEquivGlobalCechZeroOfIsWeaklySecant {x : Fin k → R} (hx : IsWeaklySecant x)
    (M : Type u) [AddCommGroup M] [Module R M] :
    (Ideal.span (Set.range x)).idealTransform M ≃ₗ[R] globalCechZero x M :=
  LinearEquiv.ofBijective (cechRho x M) (bijective_cechRho_of_isWeaklySecant hx M)

/-- Definitional expansion of `idealTransformEquivGlobalCechZeroOfIsWeaklySecant`. -/
theorem idealTransformEquivGlobalCechZeroOfIsWeaklySecant_def {x : Fin k → R}
    (hx : IsWeaklySecant x) (M : Type u) [AddCommGroup M] [Module R M] :
    (idealTransformEquivGlobalCechZeroOfIsWeaklySecant hx M).toLinearMap = cechRho x M := by
  rfl

/-- Evaluation of `idealTransformEquivGlobalCechZeroOfIsWeaklySecant`. -/
@[simp]
theorem idealTransformEquivGlobalCechZeroOfIsWeaklySecant_apply {x : Fin k → R}
    (hx : IsWeaklySecant x) (M : Type u) [AddCommGroup M] [Module R M]
    (z : (Ideal.span (Set.range x)).idealTransform M) :
    idealTransformEquivGlobalCechZeroOfIsWeaklySecant hx M z = cechRho x M z := by
  rfl

/-- Canonical `R`-linear isomorphism `\mathcal{D}_J(M) ≃ₗ[R] \varprojlim_{y ∈ J} M_y` whenever `x`
is weakly secant. -/
def idealTransformEquivLocInvLimOfIsWeaklySecant {x : Fin k → R} (hx : IsWeaklySecant x)
    (M : Type u) [AddCommGroup M] [Module R M] :
    (Ideal.span (Set.range x)).idealTransform M ≃ₗ[R]
      locInvLim (Ideal.span (Set.range x)) M :=
  LinearEquiv.ofBijective (invLimTheta (Ideal.span (Set.range x)) M)
    (bijective_invLimTheta_of_isWeaklySecant hx M)

/-- Definitional expansion of `idealTransformEquivLocInvLimOfIsWeaklySecant`. -/
theorem idealTransformEquivLocInvLimOfIsWeaklySecant_def {x : Fin k → R} (hx : IsWeaklySecant x)
    (M : Type u) [AddCommGroup M] [Module R M] :
    (idealTransformEquivLocInvLimOfIsWeaklySecant hx M).toLinearMap =
      invLimTheta (Ideal.span (Set.range x)) M := by
  rfl

/-- Evaluation of `idealTransformEquivLocInvLimOfIsWeaklySecant`. -/
@[simp]
theorem idealTransformEquivLocInvLimOfIsWeaklySecant_apply {x : Fin k → R} (hx : IsWeaklySecant x)
    (M : Type u) [AddCommGroup M] [Module R M]
    (z : (Ideal.span (Set.range x)).idealTransform M) :
    idealTransformEquivLocInvLimOfIsWeaklySecant hx M z =
      invLimTheta (Ideal.span (Set.range x)) M z := by
  rfl

end MainTheorem

/-! ### Nagata Idealization Counterexample Wiring -/

section NagataWiring

private theorem locMulLeft_self_eq_locMulRight {R : Type u} [CommRing R] (a : R) (M : Type v)
    [AddCommGroup M] [Module R M] (q : LocalizedModule (.powers a) M) :
    locMulLeft a a M q = locMulRight a a M q := by
  induction q using LocalizedModule.induction_on with
  | h m s =>
    rcases s with ⟨_, n, rfl⟩
    rw [locMulLeft_mk_pow, locMulRight_mk_pow]

/-- For a one-element sequence `(a)`, the global Čech module `\check{D}^0_{(a)}(M)` is canonically
isomorphic to the localization `M_a`. -/
def globalCechZeroSingletonEquiv {R : Type u} [CommRing R] (a : R) (M : Type v) [AddCommGroup M]
    [Module R M] :
    globalCechZero (fun _ : Fin 1 ↦ a) M ≃ₗ[R] LocalizedModule (.powers a) M := by
  refine LinearEquiv.ofBijective (globalCechZeroCoord (fun _ : Fin 1 ↦ a) M 0) ⟨?_, ?_⟩
  · intro u v huv
    ext i
    rw [Fin.eq_zero i]
    exact huv
  · intro q
    refine ⟨globalCechZeroMk (fun _ : Fin 1 ↦ a) M (fun _ ↦ q) fun _ _ ↦
      locMulLeft_self_eq_locMulRight a M q, ?_⟩
    simp

/-- Definitional expansion of `globalCechZeroSingletonEquiv`. -/
theorem globalCechZeroSingletonEquiv_def {R : Type u} [CommRing R] (a : R) (M : Type v)
    [AddCommGroup M] [Module R M] :
    (globalCechZeroSingletonEquiv a M).toLinearMap =
      globalCechZeroCoord (fun _ : Fin 1 ↦ a) M 0 := by
  rfl

/-- Evaluation of `globalCechZeroSingletonEquiv`. -/
@[simp]
theorem globalCechZeroSingletonEquiv_apply {R : Type u} [CommRing R] (a : R) (M : Type v)
    [AddCommGroup M] [Module R M] (u : globalCechZero (fun _ : Fin 1 ↦ a) M) :
    globalCechZeroSingletonEquiv a M u = globalCechZeroCoord (fun _ : Fin 1 ↦ a) M 0 u := by
  rfl

variable (K : Type u) [Field K]

/-- For the self-injective Nagata idealization `S = K⟦X⟧ ⋉ E` and generator `(X, 0)`, the
canonical comparison map `\rho_S : \mathcal{D}_{(X, 0)S}(S) → \check{D}^0_{(X, 0)}(S)` is not
surjective. -/
theorem nagata_not_surjective_cechRho :
    ¬ Function.Surjective (cechRho (fun _ : Fin 1 ↦ nagataGen K) (nagataIdealization K)) := by
  intro hsurj
  apply not_surjective_idealTransformToLocalizedNagata K
  intro q
  obtain ⟨u, hu⟩ := (globalCechZeroSingletonEquiv (nagataGen K) (nagataIdealization K)).surjective q
  obtain ⟨z, hz⟩ := hsurj u
  obtain ⟨s, rfl⟩ := Ideal.idealTransform.surjective_toIdealTransform_of_injective
    (Ideal.span (Set.range (fun _ : Fin 1 ↦ nagataGen K))) (nagataIdealization K) z
  refine ⟨Ideal.idealTransform.toIdealTransform (nagataPrincipalIdeal K)
    (nagataIdealization K) s, ?_⟩
  rw [idealTransformToLocalizedNagata_toIdealTransform,
    ← globalCechZeroCoord_toGlobalCechZero (fun _ : Fin 1 ↦ nagataGen K) (nagataIdealization K) 0,
    ← cechRho_comp_toIdealTransform, LinearMap.comp_apply, hz]
  exact hu

/-- For the self-injective Nagata idealization `S = K⟦X⟧ ⋉ E` and generator `(X, 0)`, `\rho_S` is
not bijective. -/
theorem nagata_not_bijective_cechRho :
    ¬ Function.Bijective (cechRho (fun _ : Fin 1 ↦ nagataGen K) (nagataIdealization K)) :=
  fun h ↦ nagata_not_surjective_cechRho K h.2

/-- For the self-injective Nagata idealization `S = K⟦X⟧ ⋉ E` and generator `(X, 0)`, `\theta_S` is
not bijective. -/
theorem nagata_not_bijective_invLimTheta :
    ¬ Function.Bijective
        (invLimTheta (Ideal.span (Set.range (fun _ : Fin 1 ↦ nagataGen K)))
          (nagataIdealization K)) :=
  fun h ↦ nagata_not_bijective_cechRho K
    ((bijective_invLimTheta_iff_bijective_cechRho
      (fun _ : Fin 1 ↦ nagataGen K) (nagataIdealization K)).mp h)

/-- The one-element sequence `(X, 0)` in Nagata's idealization `S = K⟦X⟧ ⋉ E` is not weakly
secant. -/
theorem nagata_not_isWeaklySecant :
    ¬ IsWeaklySecant (fun _ : Fin 1 ↦ nagataGen K) :=
  fun hx ↦ nagata_not_bijective_cechRho K
    (bijective_cechRho_of_isWeaklySecant hx (nagataIdealization K))

/-- The Koszul homology inverse system `{H_1((X, 0)^n; S)}_{n ≥ 1}` over Nagata's idealization
`S = K⟦X⟧ ⋉ E` is not pro-zero. -/
theorem nagata_not_isProZero_H1 :
    ¬ (koszulHomologyTower (fun _ : Fin 1 ↦ nagataGen K) (nagataIdealization K) 1).IsProZero := by
  rw [← isWeaklySecant_iff_module]
  exact nagata_not_isWeaklySecant K

end NagataWiring

end Papers.arxiv_2406_18185
