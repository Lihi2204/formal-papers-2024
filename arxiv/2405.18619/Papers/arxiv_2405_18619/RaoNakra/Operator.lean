module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Vilmos Komornik, Mauricio
   Sepúlveda, Octavio Vera, "Stability of the Rao-Nakra sandwich beam with a dissipation of
   fractional derivative type: theoretical and numerical study", arXiv:2405.18619v1,
   https://arxiv.org/abs/2405.18619, DOI: https://doi.org/10.1002/mma.10707. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Papers.arxiv_2405_18619.RaoNakra.Spaces

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Coupled Rao–Nakra Stiffness Operator, Self-Adjointness, and Missing-`γ` Counterexample

Defines the coupled Rao–Nakra spatial stiffness operator `\eqref{304b}` on its classical domain
`D(A) = (H² ∩ H¹₀)² × (H⁴ ∩ H²₀)` of Ammari, Komornik, Sepúlveda, and Vera (`arXiv:2405.18619v1`):

- `raoNakraDomainEmbed`, `raoNakraDomain`, `dense_raoNakraDomain`: dense classical domain
  `D(A) ⊂ V`.
- `raoNakraOperator` (`_domain`, `_apply_mk`, `_symm`, `_surjective`): variational stiffness
  operator `V →ₗ.[ℂ] H` satisfying `⟪j Y, A X⟫_H = ⟪Y, X⟫_V` and surjectivity onto `H`.
- `raoNakraL2Operator` (`_isFormalAdjoint`, `_surjective`, `_pos_definite`, `_isSelfAdjoint`):
  unbounded self-adjoint strictly positive operator `A : H →ₗ.[ℂ] H`.
- `literal_raoNakra_missing_gamma_not_symmetric`: explicit counterexample demonstrating failure
  of symmetry (`1/210 ≠ 1/105`) when the outer factor `γ` in `-k γ (-u + v + γ w_x)_x` is omitted
  in `\eqref{102}_3`, `\eqref{103}_3`, `\eqref{304}`, `\eqref{304b}`, `\eqref{304bis}`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Sobolev TauCeti TopologicalSpace
open scoped NNReal Topology InnerProductSpace Sobolev

namespace Papers.arxiv_2405_18619

/-! ### Section 1: Coupled Rao–Nakra spatial operator and self-adjointness -/

section CoupledOperator

variable {ℓ ϑ χ ζ k γ : ℝ} {hℓ : 0 < ℓ} {hϑ : 0 < ϑ} {hχ : 0 < χ} {hζ : 0 < ζ} {hk : 0 ≤ k}

/-- Continuous `ℂ`-linear inclusion of the classical domain
`H²(0, ℓ) ∩ H¹₀(0, ℓ) × H²(0, ℓ) ∩ H¹₀(0, ℓ) × H⁴(0, ℓ) ∩ H²₀(0, ℓ)` into
`RaoNakraEnergySpace`. -/
def raoNakraDomainEmbed (ℓ ϑ χ ζ k γ : ℝ) (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (hχ : 0 < χ)
    (hζ : 0 < ζ) (hk : 0 ≤ k) :
    (H2H10Complex 0 ℓ × H2H10Complex 0 ℓ) × H4H20Complex 0 ℓ →L[ℂ]
      RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk :=
  let eInv := (RaoNakraEnergySpace.toSobolevEquiv (ℓ := ℓ) (ϑ := ϑ) (χ := χ) (ζ := ζ) (k := k)
    (γ := γ) (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk)).symm.toContinuousLinearMap
  let pIn : (H2H10Complex 0 ℓ × H2H10Complex 0 ℓ) × H4H20Complex 0 ℓ →L[ℂ]
      WithLp 2 (WithLp 2 (H10Complex 0 ℓ × H10Complex 0 ℓ) × H20Complex 0 ℓ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap.comp
      ((((WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap.comp
        ((H2H10Complex.toH10ComplexL 0 ℓ).prodMap (H2H10Complex.toH10ComplexL 0 ℓ))).prodMap
        (H4H20Complex.toH20ComplexL 0 ℓ)))
  eInv.comp pIn

@[simp, grind =]
theorem raoNakraDomainEmbed_apply
    (p : (H2H10Complex 0 ℓ × H2H10Complex 0 ℓ) × H4H20Complex 0 ℓ) :
    raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk p =
      ⟨H2H10Complex.toH10ComplexL 0 ℓ p.1.1, H2H10Complex.toH10ComplexL 0 ℓ p.1.2,
        H4H20Complex.toH20ComplexL 0 ℓ p.2⟩ := by
  unfold raoNakraDomainEmbed
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [RaoNakraEnergySpace.toSobolevEquiv_symm_apply]
  rfl

@[grind =]
theorem raoNakraDomainEmbed_u
    (p : (H2H10Complex 0 ℓ × H2H10Complex 0 ℓ) × H4H20Complex 0 ℓ) :
    (raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk p).u =
      H2H10Complex.toH10ComplexL 0 ℓ p.1.1 := by
  rw [raoNakraDomainEmbed_apply]

@[grind =]
theorem raoNakraDomainEmbed_v
    (p : (H2H10Complex 0 ℓ × H2H10Complex 0 ℓ) × H4H20Complex 0 ℓ) :
    (raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk p).v =
      H2H10Complex.toH10ComplexL 0 ℓ p.1.2 := by
  rw [raoNakraDomainEmbed_apply]

@[grind =]
theorem raoNakraDomainEmbed_w
    (p : (H2H10Complex 0 ℓ × H2H10Complex 0 ℓ) × H4H20Complex 0 ℓ) :
    (raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk p).w =
      H4H20Complex.toH20ComplexL 0 ℓ p.2 := by
  rw [raoNakraDomainEmbed_apply]

theorem raoNakraDomainEmbed_injective :
    Function.Injective (raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) := fun _ _ h ↦ by
  rw [raoNakraDomainEmbed_apply, raoNakraDomainEmbed_apply] at h
  exact Prod.ext
    (Prod.ext (H2H10Complex.toH10ComplexL_injective 0 ℓ (congrArg RaoNakraEnergySpace.u h))
      (H2H10Complex.toH10ComplexL_injective 0 ℓ (congrArg RaoNakraEnergySpace.v h)))
    (H4H20Complex.toH20ComplexL_injective 0 ℓ (congrArg RaoNakraEnergySpace.w h))

/-- The domain `D(A) = (H² ∩ H¹₀)² × (H⁴ ∩ H²₀)` embedded as a dense submodule of
`RaoNakraEnergySpace`. -/
def raoNakraDomain (ℓ ϑ χ ζ k γ : ℝ) (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (hχ : 0 < χ)
    (hζ : 0 < ζ) (hk : 0 ≤ k) :
    Submodule ℂ (RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :=
  LinearMap.range (raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).toLinearMap

/-- Density of `raoNakraDomain` in `RaoNakraEnergySpace`. -/
theorem dense_raoNakraDomain :
    Dense (raoNakraDomain ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk :
      Set (RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)) := by
  let eHomeo := (RaoNakraEnergySpace.toSobolevEquiv (ℓ := ℓ) (ϑ := ϑ) (χ := χ) (ζ := ζ)
    (k := k) (γ := γ) (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk)).toHomeomorph
  let eProd := (WithLp.prodContinuousLinearEquiv 2 ℂ
    (WithLp 2 (H10Complex 0 ℓ × H10Complex 0 ℓ)) (H20Complex 0 ℓ)).toHomeomorph
  let eSub := (WithLp.prodContinuousLinearEquiv 2 ℂ
    (H10Complex 0 ℓ) (H10Complex 0 ℓ)).toHomeomorph
  have hd_sub : Dense (Set.range (H2H10Complex.toH10ComplexL 0 ℓ) ×ˢ
      Set.range (H2H10Complex.toH10ComplexL 0 ℓ)) :=
    (H2H10Complex.denseRange_toH10ComplexL 0 ℓ).prod (H2H10Complex.denseRange_toH10ComplexL 0 ℓ)
  have hd_wlp1 : Dense (eSub ⁻¹' (Set.range (H2H10Complex.toH10ComplexL 0 ℓ) ×ˢ
      Set.range (H2H10Complex.toH10ComplexL 0 ℓ))) :=
    eSub.isOpenQuotientMap.dense_preimage_iff.mpr hd_sub
  have hd_prod : Dense ((eSub ⁻¹' (Set.range (H2H10Complex.toH10ComplexL 0 ℓ) ×ˢ
      Set.range (H2H10Complex.toH10ComplexL 0 ℓ))) ×ˢ
      Set.range (H4H20Complex.toH20ComplexL 0 ℓ)) :=
    hd_wlp1.prod (H4H20Complex.denseRange_toH20ComplexL 0 ℓ)
  have hd_wlp2 : Dense (eProd ⁻¹' ((eSub ⁻¹' (Set.range (H2H10Complex.toH10ComplexL 0 ℓ) ×ˢ
      Set.range (H2H10Complex.toH10ComplexL 0 ℓ))) ×ˢ
      Set.range (H4H20Complex.toH20ComplexL 0 ℓ))) :=
    eProd.isOpenQuotientMap.dense_preimage_iff.mpr hd_prod
  have hpre : eHomeo ⁻¹' (eProd ⁻¹' ((eSub ⁻¹' (Set.range (H2H10Complex.toH10ComplexL 0 ℓ) ×ˢ
      Set.range (H2H10Complex.toH10ComplexL 0 ℓ))) ×ˢ
      Set.range (H4H20Complex.toH20ComplexL 0 ℓ))) =
      (raoNakraDomain ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk :
        Set (RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)) := by
    ext X
    have he1 : (eSub (eProd (eHomeo X)).1).1 = X.u := by
      change (eSub (eProd (RaoNakraEnergySpace.toSobolevEquiv X)).1).1 = X.u
      rw [RaoNakraEnergySpace.toSobolevEquiv_apply]; rfl
    have he2 : (eSub (eProd (eHomeo X)).1).2 = X.v := by
      change (eSub (eProd (RaoNakraEnergySpace.toSobolevEquiv X)).1).2 = X.v
      rw [RaoNakraEnergySpace.toSobolevEquiv_apply]; rfl
    have he3 : (eProd (eHomeo X)).2 = X.w := by
      change (eProd (RaoNakraEnergySpace.toSobolevEquiv X)).2 = X.w
      rw [RaoNakraEnergySpace.toSobolevEquiv_apply]; rfl
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_range, SetLike.mem_coe, raoNakraDomain,
      LinearMap.mem_range, ContinuousLinearMap.coe_coe, Prod.exists, he1, he2, he3]
    constructor
    · rintro ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, ⟨w, hw⟩⟩
      exact ⟨u, v, w, by
        rw [raoNakraDomainEmbed_apply]; exact RaoNakraEnergySpace.ext hu hv hw⟩
    · rintro ⟨u, v, w, hX⟩
      rw [raoNakraDomainEmbed_apply] at hX
      exact ⟨⟨⟨u, congrArg RaoNakraEnergySpace.u hX⟩,
        ⟨v, congrArg RaoNakraEnergySpace.v hX⟩⟩, ⟨w, congrArg RaoNakraEnergySpace.w hX⟩⟩
  rw [← hpre]
  exact eHomeo.isOpenQuotientMap.dense_preimage_iff.mpr hd_wlp2

private def raoNakraAction (ℓ ϑ χ ζ k γ : ℝ) (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (hχ : 0 < χ)
    (hζ : 0 < ζ) (hk : 0 ≤ k) :
    (H2H10Complex 0 ℓ × H2H10Complex 0 ℓ) × H4H20Complex 0 ℓ →ₗ[ℂ]
      RaoNakraStateSpace ℓ where
  toFun p :=
    let s₀ : Lp ℂ 2 (volume.restrict (Ioo 0 ℓ)) :=
      (raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk p).shearStrain
    let s₁ : Lp ℂ 2 (volume.restrict (Ioo 0 ℓ)) :=
      H10Complex.derivL 0 ℓ (raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk p).shearStrainH10
    ⟨-((ϑ : ℂ) • H2H10Complex.deriv2L 0 ℓ p.1.1) - (k : ℂ) • s₀,
     -((χ : ℂ) • H2H10Complex.deriv2L 0 ℓ p.1.2) + (k : ℂ) • s₀,
     (ζ : ℂ) • H4H20Complex.deriv4L 0 ℓ p.2 - ((k * γ : ℝ) : ℂ) • s₁⟩
  map_add' p q := RaoNakraStateSpace.ext
    (by simp only [Prod.fst_add, map_add, RaoNakraEnergySpace.shearStrain_add,
          RaoNakraStateSpace.add_u, smul_add]; abel)
    (by simp only [Prod.fst_add, Prod.snd_add, map_add, RaoNakraEnergySpace.shearStrain_add,
          RaoNakraStateSpace.add_v, smul_add]; abel)
    (by simp only [Prod.snd_add, map_add, RaoNakraEnergySpace.shearStrainH10_add,
          RaoNakraStateSpace.add_w, smul_add]; abel)
  map_smul' c p := RaoNakraStateSpace.ext
    (by simp only [Prod.smul_fst, map_smul, RaoNakraEnergySpace.shearStrain_smul,
          RaoNakraStateSpace.smul_u, smul_sub, smul_neg, smul_comm _ c]; rfl)
    (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RaoNakraEnergySpace.shearStrain_smul,
          RaoNakraStateSpace.smul_v, smul_add, smul_neg, smul_comm _ c]; rfl)
    (by simp only [Prod.smul_snd, map_smul, RaoNakraEnergySpace.shearStrainH10_smul,
          RaoNakraStateSpace.smul_w, smul_sub, smul_comm _ c]; rfl)

/-- The coupled Rao–Nakra spatial stiffness operator `L : V →ₗ.[ℂ] H` on domain
`(H² ∩ H¹₀)² × (H⁴ ∩ H²₀)` mapping `(u, v, w)` to
`(-ϑ u'' - k (-u + v + γ w'), -χ v'' + k (-u + v + γ w'), ζ w'''' - k γ (-u + v + γ w')')`. -/
def raoNakraOperator (ℓ ϑ χ ζ k γ : ℝ) (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (hχ : 0 < χ)
    (hζ : 0 < ζ) (hk : 0 ≤ k) :
    RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk →ₗ.[ℂ] RaoNakraStateSpace ℓ where
  domain := raoNakraDomain ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk
  toFun := (raoNakraAction ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).comp
    (LinearEquiv.ofInjective (raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).toLinearMap
      raoNakraDomainEmbed_injective).symm.toLinearMap

@[simp]
theorem raoNakraOperator_domain :
    (raoNakraOperator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).domain =
      raoNakraDomain ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk := by
  unfold raoNakraOperator; rfl

theorem mem_raoNakraOperator_domain_of_mk (u v : H2H10Complex 0 ℓ) (w : H4H20Complex 0 ℓ) :
    raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk ((u, v), w) ∈
      (raoNakraOperator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).domain := by
  rw [raoNakraOperator_domain]
  exact LinearMap.mem_range.mpr ⟨((u, v), w), rfl⟩

theorem raoNakraOperator_apply_mk (u v : H2H10Complex 0 ℓ) (w : H4H20Complex 0 ℓ) :
    let X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk :=
      raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk ((u, v), w)
    let s₀ : Lp ℂ 2 (volume.restrict (Ioo 0 ℓ)) := X.shearStrain
    let s₁ : Lp ℂ 2 (volume.restrict (Ioo 0 ℓ)) := H10Complex.derivL 0 ℓ X.shearStrainH10
    raoNakraOperator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk
        ⟨X, mem_raoNakraOperator_domain_of_mk u v w⟩ =
      ⟨-((ϑ : ℂ) • H2H10Complex.deriv2L 0 ℓ u) - (k : ℂ) • s₀,
       -((χ : ℂ) • H2H10Complex.deriv2L 0 ℓ v) + (k : ℂ) • s₀,
       (ζ : ℂ) • H4H20Complex.deriv4L 0 ℓ w - ((k * γ : ℝ) : ℂ) • s₁⟩ := by
  intro X s₀ s₁
  unfold raoNakraOperator
  have hmem : (raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).toLinearMap ((u, v), w) ∈
      LinearMap.range (raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).toLinearMap :=
    LinearMap.mem_range.mpr ⟨((u, v), w), rfl⟩
  have hsymm :
      (LinearEquiv.ofInjective
        (raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).toLinearMap
        raoNakraDomainEmbed_injective).symm
        ⟨(raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).toLinearMap ((u, v), w), hmem⟩ =
      ((u, v), w) :=
    (LinearEquiv.ofInjective (raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).toLinearMap
      raoNakraDomainEmbed_injective).injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
  change (raoNakraAction ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)
      ((LinearEquiv.ofInjective
          (raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).toLinearMap
          raoNakraDomainEmbed_injective).symm
        ⟨(raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).toLinearMap ((u, v), w), hmem⟩) = _
  rw [hsymm]
  rfl

private lemma raoNakra_ibp_h10 {ℓ : ℝ} (u : H2H10Complex 0 ℓ) (y : H10Complex 0 ℓ) :
    ⟪H10Complex.valueL 0 ℓ y, H2H10Complex.deriv2L 0 ℓ u⟫_ℂ =
      -⟪H10Complex.derivL 0 ℓ y,
        H10Complex.derivL 0 ℓ (H2H10Complex.toH10ComplexL 0 ℓ u)⟫_ℂ := by
  have h := congrArg (starRingEnd ℂ) (H2H10Complex.inner_deriv2L_h10 0 ℓ u y)
  rw [inner_conj_symm, map_neg, inner_conj_symm, H2H10Complex.deriv1L_apply] at h
  exact h

private lemma raoNakra_ibp_h20 {ℓ : ℝ} (hℓ : 0 < ℓ) (w : H4H20Complex 0 ℓ)
    (y : H20Complex 0 ℓ) :
    ⟪H20Complex.valueL 0 ℓ y, H4H20Complex.deriv4L 0 ℓ w⟫_ℂ =
      ⟪H20Complex.deriv2L 0 ℓ y,
        H20Complex.deriv2L 0 ℓ (H4H20Complex.toH20ComplexL 0 ℓ w)⟫_ℂ := by
  have h := congrArg (starRingEnd ℂ) (H4H20Complex.inner_deriv4L_h20 hℓ w y)
  rw [inner_conj_symm, inner_conj_symm, ← H4H20Complex.deriv2L_toH20ComplexL] at h
  exact h

private lemma raoNakra_symm_comp_u {ℓ ϑ k : ℝ} (u : H2H10Complex 0 ℓ) (y : H10Complex 0 ℓ)
    (s₀ : Lp ℂ 2 (volume.restrict (Ioo 0 ℓ))) :
    ⟪H10Complex.valueL 0 ℓ y,
        -((ϑ : ℂ) • H2H10Complex.deriv2L 0 ℓ u) - (k : ℂ) • s₀⟫_ℂ =
      (ϑ : ℂ) * ⟪H10Complex.derivL 0 ℓ y,
          H10Complex.derivL 0 ℓ (H2H10Complex.toH10ComplexL 0 ℓ u)⟫_ℂ +
        (k : ℂ) * ⟪-H10Complex.valueL 0 ℓ y, s₀⟫_ℂ := by
  rw [inner_sub_right, inner_neg_right, inner_smul_right, inner_smul_right,
    raoNakra_ibp_h10 u y, inner_neg_left]
  ring

private lemma raoNakra_symm_comp_v {ℓ χ k : ℝ} (v : H2H10Complex 0 ℓ) (y : H10Complex 0 ℓ)
    (s₀ : Lp ℂ 2 (volume.restrict (Ioo 0 ℓ))) :
    ⟪H10Complex.valueL 0 ℓ y,
        -((χ : ℂ) • H2H10Complex.deriv2L 0 ℓ v) + (k : ℂ) • s₀⟫_ℂ =
      (χ : ℂ) * ⟪H10Complex.derivL 0 ℓ y,
          H10Complex.derivL 0 ℓ (H2H10Complex.toH10ComplexL 0 ℓ v)⟫_ℂ +
        (k : ℂ) * ⟪H10Complex.valueL 0 ℓ y, s₀⟫_ℂ := by
  rw [inner_add_right, inner_neg_right, inner_smul_right, inner_smul_right,
    raoNakra_ibp_h10 v y]
  ring

private lemma raoNakra_symm_comp_w {ℓ ζ k γ : ℝ} (hℓ : 0 < ℓ) (w : H4H20Complex 0 ℓ)
    (y : H20Complex 0 ℓ) (s₀ s₁ : Lp ℂ 2 (volume.restrict (Ioo 0 ℓ)))
    (hs_ibp : ⟪H20Complex.valueL 0 ℓ y, s₁⟫_ℂ = -⟪H20Complex.deriv1L 0 ℓ y, s₀⟫_ℂ) :
    ⟪H20Complex.valueL 0 ℓ y,
        (ζ : ℂ) • H4H20Complex.deriv4L 0 ℓ w - ((k * γ : ℝ) : ℂ) • s₁⟫_ℂ =
      (ζ : ℂ) * ⟪H20Complex.deriv2L 0 ℓ y,
          H20Complex.deriv2L 0 ℓ (H4H20Complex.toH20ComplexL 0 ℓ w)⟫_ℂ +
        (k : ℂ) * ⟪(γ : ℂ) • H20Complex.deriv1L 0 ℓ y, s₀⟫_ℂ := by
  simp only [inner_sub_right, inner_smul_right, raoNakra_ibp_h20 hℓ w y, hs_ibp,
    inner_smul_left, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

private lemma raoNakraOperator_symm_aux
    (u v : H2H10Complex 0 ℓ) (w : H4H20Complex 0 ℓ)
    (X₀ Y : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)
    (hX₀_u : X₀.u = H2H10Complex.toH10ComplexL 0 ℓ u)
    (hX₀_v : X₀.v = H2H10Complex.toH10ComplexL 0 ℓ v)
    (hX₀_w : X₀.w = H4H20Complex.toH20ComplexL 0 ℓ w) :
    ⟪(⟨H10Complex.valueL 0 ℓ Y.u, H10Complex.valueL 0 ℓ Y.v,
        H20Complex.valueL 0 ℓ Y.w⟩ : RaoNakraStateSpace ℓ),
      (⟨-((ϑ : ℂ) • H2H10Complex.deriv2L 0 ℓ u) - (k : ℂ) • X₀.shearStrain,
        -((χ : ℂ) • H2H10Complex.deriv2L 0 ℓ v) + (k : ℂ) • X₀.shearStrain,
        (ζ : ℂ) • H4H20Complex.deriv4L 0 ℓ w -
          ((k * γ : ℝ) : ℂ) • H10Complex.derivL 0 ℓ X₀.shearStrainH10⟩ :
        RaoNakraStateSpace ℓ)⟫_ℂ =
      ⟪Y, X₀⟫_ℂ := by
  have hs_ibp : ⟪H20Complex.valueL 0 ℓ Y.w, H10Complex.derivL 0 ℓ X₀.shearStrainH10⟫_ℂ =
      -⟪H20Complex.deriv1L 0 ℓ Y.w, X₀.shearStrain⟫_ℂ := by
    have h := H20Complex.inner_deriv1L_h10 0 ℓ Y.w X₀.shearStrainH10
    rw [← RaoNakraEnergySpace.shearStrain_def X₀] at h
    calc ⟪H20Complex.valueL 0 ℓ Y.w, H10Complex.derivL 0 ℓ X₀.shearStrainH10⟫_ℂ
        = -(-⟪H20Complex.valueL 0 ℓ Y.w, H10Complex.derivL 0 ℓ X₀.shearStrainH10⟫_ℂ) :=
          (neg_neg _).symm
      _ = -⟪H20Complex.deriv1L 0 ℓ Y.w, X₀.shearStrain⟫_ℂ := by rw [← h]
  have hL1 := raoNakra_symm_comp_u (ϑ := ϑ) (k := k) u Y.u X₀.shearStrain
  have hL2 := raoNakra_symm_comp_v (χ := χ) (k := k) v Y.v X₀.shearStrain
  have hL3 := raoNakra_symm_comp_w (ζ := ζ) (k := k) (γ := γ) hℓ w Y.w X₀.shearStrain
    (H10Complex.derivL 0 ℓ X₀.shearStrainH10) hs_ibp
  rw [← hX₀_u] at hL1
  rw [← hX₀_v] at hL2
  rw [← hX₀_w] at hL3
  have hR_shear : ⟪Y.shearStrain, X₀.shearStrain⟫_ℂ =
      ⟪-H10Complex.valueL 0 ℓ Y.u, X₀.shearStrain⟫_ℂ +
        ⟪H10Complex.valueL 0 ℓ Y.v, X₀.shearStrain⟫_ℂ +
        ⟪(γ : ℂ) • H20Complex.deriv1L 0 ℓ Y.w, X₀.shearStrain⟫_ℂ := by
    rw [Y.shearStrain_eq, inner_add_left, inner_add_left]
  have hlhs :
      ⟪H10Complex.valueL 0 ℓ Y.u,
          -((ϑ : ℂ) • H2H10Complex.deriv2L 0 ℓ u) - (k : ℂ) • X₀.shearStrain⟫_ℂ +
        ⟪H10Complex.valueL 0 ℓ Y.v,
          -((χ : ℂ) • H2H10Complex.deriv2L 0 ℓ v) + (k : ℂ) • X₀.shearStrain⟫_ℂ +
        ⟪H20Complex.valueL 0 ℓ Y.w,
          (ζ : ℂ) • H4H20Complex.deriv4L 0 ℓ w -
            ((k * γ : ℝ) : ℂ) • H10Complex.derivL 0 ℓ X₀.shearStrainH10⟫_ℂ =
      ((ϑ : ℂ) * ⟪H10Complex.derivL 0 ℓ Y.u, H10Complex.derivL 0 ℓ X₀.u⟫_ℂ +
          (k : ℂ) * ⟪-H10Complex.valueL 0 ℓ Y.u, X₀.shearStrain⟫_ℂ) +
        ((χ : ℂ) * ⟪H10Complex.derivL 0 ℓ Y.v, H10Complex.derivL 0 ℓ X₀.v⟫_ℂ +
          (k : ℂ) * ⟪H10Complex.valueL 0 ℓ Y.v, X₀.shearStrain⟫_ℂ) +
        ((ζ : ℂ) * ⟪H20Complex.deriv2L 0 ℓ Y.w, H20Complex.deriv2L 0 ℓ X₀.w⟫_ℂ +
          (k : ℂ) * ⟪(γ : ℂ) • H20Complex.deriv1L 0 ℓ Y.w, X₀.shearStrain⟫_ℂ) :=
    congrArg₂ (· + ·) (congrArg₂ (· + ·) hL1 hL2) hL3
  have hrhs :
      (ϑ : ℂ) * ⟪H10Complex.derivL 0 ℓ Y.u, H10Complex.derivL 0 ℓ X₀.u⟫_ℂ +
        (χ : ℂ) * ⟪H10Complex.derivL 0 ℓ Y.v, H10Complex.derivL 0 ℓ X₀.v⟫_ℂ +
        (ζ : ℂ) * ⟪H20Complex.deriv2L 0 ℓ Y.w, H20Complex.deriv2L 0 ℓ X₀.w⟫_ℂ +
        (k : ℂ) * ⟪Y.shearStrain, X₀.shearStrain⟫_ℂ =
      (ϑ : ℂ) * ⟪H10Complex.derivL 0 ℓ Y.u, H10Complex.derivL 0 ℓ X₀.u⟫_ℂ +
        (χ : ℂ) * ⟪H10Complex.derivL 0 ℓ Y.v, H10Complex.derivL 0 ℓ X₀.v⟫_ℂ +
        (ζ : ℂ) * ⟪H20Complex.deriv2L 0 ℓ Y.w, H20Complex.deriv2L 0 ℓ X₀.w⟫_ℂ +
        (k : ℂ) * (⟪-H10Complex.valueL 0 ℓ Y.u, X₀.shearStrain⟫_ℂ +
          ⟪H10Complex.valueL 0 ℓ Y.v, X₀.shearStrain⟫_ℂ +
          ⟪(γ : ℂ) • H20Complex.deriv1L 0 ℓ Y.w, X₀.shearStrain⟫_ℂ) :=
    congrArg (_ + (k : ℂ) * ·) hR_shear
  rw [RaoNakraStateSpace.inner_apply, RaoNakraEnergySpace.inner_apply]
  change ⟪H10Complex.valueL 0 ℓ Y.u,
        -((ϑ : ℂ) • H2H10Complex.deriv2L 0 ℓ u) - (k : ℂ) • X₀.shearStrain⟫_ℂ +
      ⟪H10Complex.valueL 0 ℓ Y.v,
        -((χ : ℂ) • H2H10Complex.deriv2L 0 ℓ v) + (k : ℂ) • X₀.shearStrain⟫_ℂ +
      ⟪H20Complex.valueL 0 ℓ Y.w,
        (ζ : ℂ) • H4H20Complex.deriv4L 0 ℓ w -
          ((k * γ : ℝ) : ℂ) • H10Complex.derivL 0 ℓ X₀.shearStrainH10⟫_ℂ =
    (ϑ : ℂ) * ⟪H10Complex.derivL 0 ℓ Y.u, H10Complex.derivL 0 ℓ X₀.u⟫_ℂ +
      (χ : ℂ) * ⟪H10Complex.derivL 0 ℓ Y.v, H10Complex.derivL 0 ℓ X₀.v⟫_ℂ +
      (ζ : ℂ) * ⟪H20Complex.deriv2L 0 ℓ Y.w, H20Complex.deriv2L 0 ℓ X₀.w⟫_ℂ +
      (k : ℂ) * ⟪Y.shearStrain, X₀.shearStrain⟫_ℂ
  exact hlhs.trans ((by ring : _ = _).trans hrhs.symm)

/-- Energy-space symmetry `⟪j Y, A X⟫_H = ⟪Y, X⟫_V` for `raoNakraOperator`. -/
theorem raoNakraOperator_symm
    (X : (raoNakraOperator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).domain)
    (Y : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) :
    ⟪raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk Y,
        raoNakraOperator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk X⟫_ℂ =
      ⟪Y, (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)⟫_ℂ := by
  have hmem : (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) ∈
      raoNakraDomain ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk := by
    rw [← raoNakraOperator_domain]; exact X.2
  rcases hmem with ⟨⟨⟨u, v⟩, w⟩, hX⟩
  have hsub : X = ⟨raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk ((u, v), w),
      mem_raoNakraOperator_domain_of_mk u v w⟩ := Subtype.ext hX.symm
  rw [hsub, raoNakraOperator_apply_mk, raoNakraInclusion_apply]
  exact raoNakraOperator_symm_aux u v w
    (raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk ((u, v), w)) Y
    (raoNakraDomainEmbed_u ((u, v), w))
    (raoNakraDomainEmbed_v ((u, v), w))
    (raoNakraDomainEmbed_w ((u, v), w))

private lemma inner_derivL_zero_left {ℓ : ℝ} (u : H10Complex 0 ℓ) :
    ⟪H10Complex.derivL 0 ℓ 0, H10Complex.derivL 0 ℓ u⟫_ℂ = 0 := by
  rw [map_zero (H10Complex.derivL 0 ℓ), inner_zero_left]

private lemma inner_deriv2L_zero_left {ℓ : ℝ} (w : H20Complex 0 ℓ) :
    ⟪H20Complex.deriv2L 0 ℓ 0, H20Complex.deriv2L 0 ℓ w⟫_ℂ = 0 := by
  rw [map_zero (H20Complex.deriv2L 0 ℓ), inner_zero_left]

private lemma raoNakraEnergy_inner_u00 (X₀ : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)
    (u' : H10Complex 0 ℓ) :
    ⟪(⟨u', 0, 0⟩ : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk), X₀⟫_ℂ =
      (ϑ : ℂ) * ⟪H10Complex.derivL 0 ℓ u', H10Complex.derivL 0 ℓ X₀.u⟫_ℂ -
        (k : ℂ) * ⟪H10Complex.valueL 0 ℓ u', X₀.shearStrain⟫_ℂ := by
  have hshear : (⟨u', 0, 0⟩ : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).shearStrain =
      -H10Complex.valueL 0 ℓ u' := by
    rw [RaoNakraEnergySpace.shearStrain_eq]
    change -H10Complex.valueL 0 ℓ u' + H10Complex.valueL 0 ℓ 0 +
      (γ : ℂ) • H20Complex.deriv1L 0 ℓ 0 = _
    rw [map_zero (H10Complex.valueL 0 ℓ), map_zero (H20Complex.deriv1L 0 ℓ),
      add_zero, smul_zero, add_zero]
  rw [RaoNakraEnergySpace.inner_apply, hshear]
  change (ϑ : ℂ) * ⟪H10Complex.derivL 0 ℓ u', H10Complex.derivL 0 ℓ X₀.u⟫_ℂ +
      (χ : ℂ) * ⟪H10Complex.derivL 0 ℓ 0, H10Complex.derivL 0 ℓ X₀.v⟫_ℂ +
      (ζ : ℂ) * ⟪H20Complex.deriv2L 0 ℓ 0, H20Complex.deriv2L 0 ℓ X₀.w⟫_ℂ +
      (k : ℂ) * ⟪-H10Complex.valueL 0 ℓ u', X₀.shearStrain⟫_ℂ = _
  rw [inner_derivL_zero_left, inner_deriv2L_zero_left, inner_neg_left]
  ring

private lemma raoNakraState_inner_u00 (u' : H10Complex 0 ℓ) (F : RaoNakraStateSpace ℓ) :
    ⟪raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk ⟨u', 0, 0⟩, F⟫_ℂ =
      ⟪H10Complex.valueL 0 ℓ u', F.u⟫_ℂ := by
  rw [raoNakraInclusion_apply, RaoNakraStateSpace.inner_apply]
  change ⟪H10Complex.valueL 0 ℓ u', F.u⟫_ℂ + ⟪H10Complex.valueL 0 ℓ 0, F.v⟫_ℂ +
    ⟪H20Complex.valueL 0 ℓ 0, F.w⟫_ℂ = _
  rw [map_zero (H10Complex.valueL 0 ℓ), map_zero (H20Complex.valueL 0 ℓ),
    inner_zero_left, inner_zero_left, add_zero, add_zero]

private lemma raoNakra_u_var (X₀ : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)
    (F : RaoNakraStateSpace ℓ)
    (hvar : ∀ Y : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk,
      ⟪Y, X₀⟫_ℂ = ⟪raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk Y, F⟫_ℂ)
    (u' : H10Complex 0 ℓ) :
    ⟪H10Complex.derivL 0 ℓ u', H10Complex.derivL 0 ℓ X₀.u⟫_ℂ =
      ⟪H10Complex.valueL 0 ℓ u',
        ((ϑ⁻¹ : ℝ) : ℂ) • (F.u + (k : ℂ) • X₀.shearStrain)⟫_ℂ := by
  have h := hvar ⟨u', 0, 0⟩
  rw [raoNakraEnergy_inner_u00, raoNakraState_inner_u00] at h
  have h2 : (ϑ : ℂ) * ⟪H10Complex.derivL 0 ℓ u', H10Complex.derivL 0 ℓ X₀.u⟫_ℂ =
      ⟪H10Complex.valueL 0 ℓ u', F.u + (k : ℂ) • X₀.shearStrain⟫_ℂ := by
    rw [inner_add_right, inner_smul_right]
    linear_combination h
  rw [inner_smul_right, ← h2, Complex.ofReal_inv, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hϑ.ne'), one_mul]

private lemma raoNakraEnergy_inner_0v0 (X₀ : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)
    (v' : H10Complex 0 ℓ) :
    ⟪(⟨0, v', 0⟩ : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk), X₀⟫_ℂ =
      (χ : ℂ) * ⟪H10Complex.derivL 0 ℓ v', H10Complex.derivL 0 ℓ X₀.v⟫_ℂ +
        (k : ℂ) * ⟪H10Complex.valueL 0 ℓ v', X₀.shearStrain⟫_ℂ := by
  have hshear : (⟨0, v', 0⟩ : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).shearStrain =
      H10Complex.valueL 0 ℓ v' := by
    rw [RaoNakraEnergySpace.shearStrain_eq]
    change -H10Complex.valueL 0 ℓ 0 + H10Complex.valueL 0 ℓ v' +
      (γ : ℂ) • H20Complex.deriv1L 0 ℓ 0 = _
    rw [map_zero (H10Complex.valueL 0 ℓ), map_zero (H20Complex.deriv1L 0 ℓ),
      neg_zero, zero_add, smul_zero, add_zero]
  rw [RaoNakraEnergySpace.inner_apply, hshear]
  change (ϑ : ℂ) * ⟪H10Complex.derivL 0 ℓ 0, H10Complex.derivL 0 ℓ X₀.u⟫_ℂ +
      (χ : ℂ) * ⟪H10Complex.derivL 0 ℓ v', H10Complex.derivL 0 ℓ X₀.v⟫_ℂ +
      (ζ : ℂ) * ⟪H20Complex.deriv2L 0 ℓ 0, H20Complex.deriv2L 0 ℓ X₀.w⟫_ℂ +
      (k : ℂ) * ⟪H10Complex.valueL 0 ℓ v', X₀.shearStrain⟫_ℂ = _
  rw [inner_derivL_zero_left, inner_deriv2L_zero_left]
  ring

private lemma raoNakraState_inner_0v0 (v' : H10Complex 0 ℓ) (F : RaoNakraStateSpace ℓ) :
    ⟪raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk ⟨0, v', 0⟩, F⟫_ℂ =
      ⟪H10Complex.valueL 0 ℓ v', F.v⟫_ℂ := by
  rw [raoNakraInclusion_apply, RaoNakraStateSpace.inner_apply]
  change ⟪H10Complex.valueL 0 ℓ 0, F.u⟫_ℂ + ⟪H10Complex.valueL 0 ℓ v', F.v⟫_ℂ +
    ⟪H20Complex.valueL 0 ℓ 0, F.w⟫_ℂ = _
  rw [map_zero (H10Complex.valueL 0 ℓ), map_zero (H20Complex.valueL 0 ℓ),
    inner_zero_left, inner_zero_left, zero_add, add_zero]

private lemma raoNakra_v_var (X₀ : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)
    (F : RaoNakraStateSpace ℓ)
    (hvar : ∀ Y : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk,
      ⟪Y, X₀⟫_ℂ = ⟪raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk Y, F⟫_ℂ)
    (v' : H10Complex 0 ℓ) :
    ⟪H10Complex.derivL 0 ℓ v', H10Complex.derivL 0 ℓ X₀.v⟫_ℂ =
      ⟪H10Complex.valueL 0 ℓ v',
        ((χ⁻¹ : ℝ) : ℂ) • (F.v - (k : ℂ) • X₀.shearStrain)⟫_ℂ := by
  have h := hvar ⟨0, v', 0⟩
  rw [raoNakraEnergy_inner_0v0, raoNakraState_inner_0v0] at h
  have h2 : (χ : ℂ) * ⟪H10Complex.derivL 0 ℓ v', H10Complex.derivL 0 ℓ X₀.v⟫_ℂ =
      ⟪H10Complex.valueL 0 ℓ v', F.v - (k : ℂ) • X₀.shearStrain⟫_ℂ := by
    rw [inner_sub_right, inner_smul_right]
    linear_combination h
  rw [inner_smul_right, ← h2, Complex.ofReal_inv, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hχ.ne'), one_mul]

private lemma raoNakraEnergy_inner_00w (X₀ : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)
    (w' : H20Complex 0 ℓ) :
    ⟪(⟨0, 0, w'⟩ : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk), X₀⟫_ℂ =
      (ζ : ℂ) * ⟪H20Complex.deriv2L 0 ℓ w', H20Complex.deriv2L 0 ℓ X₀.w⟫_ℂ -
        ((k * γ : ℝ) : ℂ) *
          ⟪H20Complex.valueL 0 ℓ w', H10Complex.derivL 0 ℓ X₀.shearStrainH10⟫_ℂ := by
  have hshear : (⟨0, 0, w'⟩ : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).shearStrain =
      (γ : ℂ) • H20Complex.deriv1L 0 ℓ w' := by
    rw [RaoNakraEnergySpace.shearStrain_eq]
    change -H10Complex.valueL 0 ℓ 0 + H10Complex.valueL 0 ℓ 0 +
      (γ : ℂ) • H20Complex.deriv1L 0 ℓ w' = _
    rw [map_zero (H10Complex.valueL 0 ℓ), neg_zero, add_zero, zero_add]
  have hibp : ⟪H20Complex.deriv1L 0 ℓ w', X₀.shearStrain⟫_ℂ =
      -⟪H20Complex.valueL 0 ℓ w', H10Complex.derivL 0 ℓ X₀.shearStrainH10⟫_ℂ := by
    rw [RaoNakraEnergySpace.shearStrain_def X₀]
    exact H20Complex.inner_deriv1L_h10 0 ℓ w' X₀.shearStrainH10
  rw [RaoNakraEnergySpace.inner_apply, hshear]
  change (ϑ : ℂ) * ⟪H10Complex.derivL 0 ℓ 0, H10Complex.derivL 0 ℓ X₀.u⟫_ℂ +
      (χ : ℂ) * ⟪H10Complex.derivL 0 ℓ 0, H10Complex.derivL 0 ℓ X₀.v⟫_ℂ +
      (ζ : ℂ) * ⟪H20Complex.deriv2L 0 ℓ w', H20Complex.deriv2L 0 ℓ X₀.w⟫_ℂ +
      (k : ℂ) * ⟪(γ : ℂ) • H20Complex.deriv1L 0 ℓ w', X₀.shearStrain⟫_ℂ = _
  rw [inner_derivL_zero_left, inner_derivL_zero_left, inner_smul_left,
    Complex.conj_ofReal, hibp, Complex.ofReal_mul]
  ring

private lemma raoNakraState_inner_00w (w' : H20Complex 0 ℓ) (F : RaoNakraStateSpace ℓ) :
    ⟪raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk ⟨0, 0, w'⟩, F⟫_ℂ =
      ⟪H20Complex.valueL 0 ℓ w', F.w⟫_ℂ := by
  rw [raoNakraInclusion_apply, RaoNakraStateSpace.inner_apply]
  change ⟪H10Complex.valueL 0 ℓ 0, F.u⟫_ℂ + ⟪H10Complex.valueL 0 ℓ 0, F.v⟫_ℂ +
    ⟪H20Complex.valueL 0 ℓ w', F.w⟫_ℂ = _
  rw [map_zero (H10Complex.valueL 0 ℓ), inner_zero_left, zero_add, inner_zero_left, zero_add]

private lemma raoNakra_w_var (X₀ : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)
    (F : RaoNakraStateSpace ℓ)
    (hvar : ∀ Y : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk,
      ⟪Y, X₀⟫_ℂ = ⟪raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk Y, F⟫_ℂ)
    (w' : H20Complex 0 ℓ) :
    ⟪H20Complex.deriv2L 0 ℓ w', H20Complex.deriv2L 0 ℓ X₀.w⟫_ℂ =
      ⟪H20Complex.valueL 0 ℓ w',
        ((ζ⁻¹ : ℝ) : ℂ) •
          (F.w + ((k * γ : ℝ) : ℂ) • H10Complex.derivL 0 ℓ X₀.shearStrainH10)⟫_ℂ := by
  have h := hvar ⟨0, 0, w'⟩
  rw [raoNakraEnergy_inner_00w, raoNakraState_inner_00w] at h
  have h2 : (ζ : ℂ) * ⟪H20Complex.deriv2L 0 ℓ w', H20Complex.deriv2L 0 ℓ X₀.w⟫_ℂ =
      ⟪H20Complex.valueL 0 ℓ w',
        F.w + ((k * γ : ℝ) : ℂ) • H10Complex.derivL 0 ℓ X₀.shearStrainH10⟫_ℂ := by
    rw [inner_add_right, inner_smul_right]
    linear_combination h
  rw [inner_smul_right, ← h2, Complex.ofReal_inv, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hζ.ne'), one_mul]

/-- Surjectivity of `raoNakraOperator : V →ₗ.[ℂ] H` via Riesz representation on `V` and
higher-order elliptic regularity on `(0, ℓ)`. -/
theorem raoNakraOperator_surjective :
    Function.Surjective (raoNakraOperator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) := by
  intro F
  let V := RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk
  let j := raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk
  let ψ : StrongDual ℂ V := (innerSL ℂ F).comp j
  let X₀ : V := (InnerProductSpace.toDual ℂ V).symm ψ
  have hvar : ∀ Y : V, ⟪Y, X₀⟫_ℂ = ⟪j Y, F⟫_ℂ := fun Y ↦ by
    have h1 : ⟪X₀, Y⟫_ℂ = ⟪F, j Y⟫_ℂ := by
      change ((InnerProductSpace.toDual ℂ V) X₀) Y = ψ Y
      rw [LinearIsometryEquiv.apply_symm_apply]
    rw [← inner_conj_symm Y X₀, h1, inner_conj_symm]
  let s₁ := H10Complex.derivL 0 ℓ X₀.shearStrainH10
  obtain ⟨u, hu_eq, hu_d2⟩ :=
    H2H10Complex.exists_of_inner_derivL_eq hℓ X₀.u _ (raoNakra_u_var X₀ F hvar)
  obtain ⟨v, hv_eq, hv_d2⟩ :=
    H2H10Complex.exists_of_inner_derivL_eq hℓ X₀.v _ (raoNakra_v_var X₀ F hvar)
  obtain ⟨w, hw_eq, hw_d4⟩ :=
    H4H20Complex.exists_of_inner_deriv2L_eq hℓ X₀.w _ (raoNakra_w_var X₀ F hvar)
  have hX₀_eq : raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk ((u, v), w) = X₀ := by
    rw [raoNakraDomainEmbed_apply]
    exact RaoNakraEnergySpace.ext hu_eq hv_eq hw_eq
  refine ⟨⟨raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk ((u, v), w),
      mem_raoNakraOperator_domain_of_mk u v w⟩, ?_⟩
  rw [raoNakraOperator_apply_mk, hX₀_eq]
  refine RaoNakraStateSpace.ext ?_ ?_ ?_
  · have h1 : -((ϑ : ℂ) • H2H10Complex.deriv2L 0 ℓ u) = F.u + (k : ℂ) • X₀.shearStrain := by
      rw [← smul_neg, hu_d2, Complex.ofReal_inv, smul_smul,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hϑ.ne'), one_smul]
    rw [h1]; exact add_sub_cancel_right _ _
  · have h1 : -((χ : ℂ) • H2H10Complex.deriv2L 0 ℓ v) = F.v - (k : ℂ) • X₀.shearStrain := by
      rw [← smul_neg, hv_d2, Complex.ofReal_inv, smul_smul,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hχ.ne'), one_smul]
    rw [h1]; exact sub_add_cancel _ _
  · have h1 : (ζ : ℂ) • H4H20Complex.deriv4L 0 ℓ w = F.w + ((k * γ : ℝ) : ℂ) • s₁ := by
      rw [hw_d4, Complex.ofReal_inv, smul_smul,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hζ.ne'), one_smul]
    rw [h1]; exact add_sub_cancel_right _ _

/-- The coupled Rao–Nakra operator `A : D(A) ⊂ H → H` viewed as an unbounded operator on
`RaoNakraStateSpace ℓ` (`\eqref{304b}`). -/
def raoNakraL2Operator (ℓ ϑ χ ζ k γ : ℝ) (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (hχ : 0 < χ)
    (hζ : 0 < ζ) (hk : 0 ≤ k) :
    RaoNakraStateSpace ℓ →ₗ.[ℂ] RaoNakraStateSpace ℓ :=
  let emb : (H2H10Complex 0 ℓ × H2H10Complex 0 ℓ) × H4H20Complex 0 ℓ →L[ℂ]
      RaoNakraStateSpace ℓ :=
    (raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).comp
      (raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)
  have hemb_inj : Function.Injective emb.toLinearMap :=
    raoNakraInclusion_injective.comp raoNakraDomainEmbed_injective
  { domain := LinearMap.range emb.toLinearMap
    toFun := (raoNakraAction ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).comp
      (LinearEquiv.ofInjective emb.toLinearMap hemb_inj).symm.toLinearMap }

theorem mem_raoNakraL2Operator_domain_iff (y : RaoNakraStateSpace ℓ) :
    y ∈ (raoNakraL2Operator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).domain ↔
      ∃ X : (raoNakraOperator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).domain,
        raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk (X : _) = y := by
  unfold raoNakraL2Operator
  change y ∈ LinearMap.range ((raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).comp
    (raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)).toLinearMap ↔ _
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨⟨raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk p, ?_⟩, hp⟩
    rw [raoNakraOperator_domain]; exact LinearMap.mem_range.mpr ⟨p, rfl⟩
  · rintro ⟨⟨X, hX⟩, hXy⟩
    rw [raoNakraOperator_domain] at hX
    rcases hX with ⟨p, hp⟩
    refine ⟨p, ?_⟩
    change raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk
      (raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk p) = y
    dsimp only [ContinuousLinearMap.coe_coe] at hp
    rw [hp, hXy]

theorem raoNakraL2Operator_apply_inclusion
    (X : (raoNakraOperator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).domain)
    (hmem : raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk (X : _) ∈
      (raoNakraL2Operator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).domain) :
    raoNakraL2Operator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk ⟨_, hmem⟩ =
      raoNakraOperator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk X := by
  have hXdom : (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) ∈
      raoNakraDomain ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk := by
    rw [← raoNakraOperator_domain]; exact X.2
  rcases hXdom with ⟨p, hp⟩
  let emb := (raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).comp
    (raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)
  have hemb_inj : Function.Injective emb.toLinearMap :=
    raoNakraInclusion_injective.comp raoNakraDomainEmbed_injective
  have h1 : (LinearEquiv.ofInjective emb.toLinearMap hemb_inj).symm
      ⟨raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk (X : _), hmem⟩ = p := by
    refine (LinearEquiv.ofInjective emb.toLinearMap hemb_inj).injective ?_
    rw [LinearEquiv.apply_symm_apply]
    exact Subtype.ext (by
      change raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk (X : _) = emb p
      rw [← hp]; rfl)
  let Xdom : LinearMap.range (raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).toLinearMap :=
    ⟨X.1, ⟨p, hp⟩⟩
  have h2 : (LinearEquiv.ofInjective
      (raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).toLinearMap
      raoNakraDomainEmbed_injective).symm Xdom = p := by
    refine (LinearEquiv.ofInjective
      (raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).toLinearMap
      raoNakraDomainEmbed_injective).injective ?_
    rw [LinearEquiv.apply_symm_apply]
    exact Subtype.ext hp.symm
  unfold raoNakraL2Operator raoNakraOperator
  change (raoNakraAction ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)
      ((LinearEquiv.ofInjective emb.toLinearMap hemb_inj).symm ⟨_, hmem⟩) =
    (raoNakraAction ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)
      ((LinearEquiv.ofInjective (raoNakraDomainEmbed ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).toLinearMap
        raoNakraDomainEmbed_injective).symm Xdom)
  rw [h1, h2]

/-- Density of `D(A)` in `RaoNakraStateSpace ℓ`. -/
theorem dense_raoNakraL2Operator_domain :
    Dense ((raoNakraL2Operator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).domain :
      Set (RaoNakraStateSpace ℓ)) := by
  have himg : (raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) ''
      (raoNakraDomain ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk : Set _) =
      ((raoNakraL2Operator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).domain : Set _) := by
    ext y
    simp only [Set.mem_image, SetLike.mem_coe, mem_raoNakraL2Operator_domain_iff]
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact ⟨⟨X, hX⟩, rfl⟩
    · rintro ⟨X, rfl⟩
      exact ⟨X.1, X.2, rfl⟩
  rw [← himg]
  exact denseRange_raoNakraInclusion.dense_image
    (raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).continuous dense_raoNakraDomain

/-- Formal symmetry of `raoNakraL2Operator` on `RaoNakraStateSpace ℓ`. -/
theorem raoNakraL2Operator_isFormalAdjoint :
    (raoNakraL2Operator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).IsFormalAdjoint
      (raoNakraL2Operator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) := by
  intro x y
  obtain ⟨X, hX⟩ := (mem_raoNakraL2Operator_domain_iff _).mp x.2
  obtain ⟨Y, hY⟩ := (mem_raoNakraL2Operator_domain_iff _).mp y.2
  have hx' : x = ⟨raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk (X : _),
      (mem_raoNakraL2Operator_domain_iff _).mpr ⟨X, rfl⟩⟩ := Subtype.ext hX.symm
  have hy' : y = ⟨raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk (Y : _),
      (mem_raoNakraL2Operator_domain_iff _).mpr ⟨Y, rfl⟩⟩ := Subtype.ext hY.symm
  rw [hx', hy', raoNakraL2Operator_apply_inclusion, raoNakraL2Operator_apply_inclusion]
  change ⟪raoNakraOperator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk X,
      raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk (Y : _)⟫_ℂ =
    ⟪raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk (X : _),
      raoNakraOperator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk Y⟫_ℂ
  rw [← inner_conj_symm, raoNakraOperator_symm X (Y : _), inner_conj_symm,
    raoNakraOperator_symm Y (X : _)]

/-- Surjectivity of `raoNakraL2Operator`. -/
theorem raoNakraL2Operator_surjective :
    Function.Surjective (raoNakraL2Operator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) := by
  intro F
  obtain ⟨X, hX⟩ := raoNakraOperator_surjective (ℓ := ℓ) (ϑ := ϑ) (χ := χ) (ζ := ζ)
    (k := k) (γ := γ) (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk) F
  have hmem : raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk (X : _) ∈
      (raoNakraL2Operator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).domain :=
    (mem_raoNakraL2Operator_domain_iff _).mpr ⟨X, rfl⟩
  exact ⟨⟨_, hmem⟩, (raoNakraL2Operator_apply_inclusion X hmem).trans hX⟩

private lemma raoNakraL2Operator_inner_self_re
    (x : (raoNakraL2Operator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).domain)
    (X : (raoNakraOperator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).domain)
    (hX : raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk (X : _) = x) :
    (⟪(x : RaoNakraStateSpace ℓ), raoNakraL2Operator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk x⟫_ℂ).re =
      ‖(X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)‖ ^ 2 := by
  have hx' : x = ⟨raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk (X : _),
      (mem_raoNakraL2Operator_domain_iff _).mpr ⟨X, rfl⟩⟩ := Subtype.ext hX.symm
  have hT : raoNakraL2Operator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk x =
      raoNakraOperator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk X := by
    rw [hx']
    exact raoNakraL2Operator_apply_inclusion X _
  have hip : ⟪(x : RaoNakraStateSpace ℓ), raoNakraL2Operator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk x⟫_ℂ =
      ⟪(X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk),
        (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)⟫_ℂ := by
    rw [← hX, hT]
    exact raoNakraOperator_symm X (X : _)
  rw [hip]
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) (X : RaoNakraEnergySpace ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk)
  rwa [RCLike.re_to_complex] at h

/-- **Strict positivity (`A ≥ c₀² I`)** of `raoNakraL2Operator` (`AKSO-RAO-NAKRA-2023.tex:450`). -/
theorem raoNakraL2Operator_pos_definite
    (x : (raoNakraL2Operator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk).domain) :
    (raoNakraCoercivityConst ℓ ϑ χ ζ) ^ 2 * ‖(x : RaoNakraStateSpace ℓ)‖ ^ 2 ≤
      (⟪(x : RaoNakraStateSpace ℓ), raoNakraL2Operator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk x⟫_ℂ).re ∧
    ((x : RaoNakraStateSpace ℓ) ≠ 0 →
      0 < (⟪(x : RaoNakraStateSpace ℓ),
        raoNakraL2Operator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk x⟫_ℂ).re) := by
  obtain ⟨X, hX⟩ := (mem_raoNakraL2Operator_domain_iff _).mp x.2
  have hre := raoNakraL2Operator_inner_self_re x X hX
  have hc₀ := raoNakraCoercivityConst_pos hℓ hϑ (χ := χ) (ζ := ζ)
  have h1 : raoNakraCoercivityConst ℓ ϑ χ ζ *
      ‖raoNakraInclusion ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk X.1‖ ≤ ‖X.1‖ :=
    raoNakraCoercivityConst_mul_norm_inclusion_le X.1
  have hle : (raoNakraCoercivityConst ℓ ϑ χ ζ * ‖(x : RaoNakraStateSpace ℓ)‖) ^ 2 ≤
      (⟪(x : RaoNakraStateSpace ℓ),
        raoNakraL2Operator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk x⟫_ℂ).re := by
    rw [hre, ← hX]
    exact pow_le_pow_left₀ (mul_nonneg hc₀.le (norm_nonneg _)) h1 2
  refine ⟨?_, fun hne ↦ ?_⟩
  · simpa only [mul_pow] using hle
  · have hpos : 0 < (raoNakraCoercivityConst ℓ ϑ χ ζ * ‖(x : RaoNakraStateSpace ℓ)‖) ^ 2 :=
      pow_pos (mul_pos hc₀ (norm_pos_iff.mpr hne)) 2
    exact hpos.trans_le hle

/-- **Self-adjointness of `A`** (`AKSO-RAO-NAKRA-2023.tex:450`):
`raoNakraL2Operator` is self-adjoint on `RaoNakraStateSpace ℓ`. -/
theorem raoNakraL2Operator_isSelfAdjoint :
    IsSelfAdjoint (raoNakraL2Operator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk) := by
  let T := raoNakraL2Operator ℓ ϑ χ ζ k γ hℓ hϑ hχ hζ hk
  have hdense := dense_raoNakraL2Operator_domain (ℓ := ℓ) (ϑ := ϑ) (χ := χ) (ζ := ζ)
    (k := k) (γ := γ) (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk)
  have hsymm := raoNakraL2Operator_isFormalAdjoint (ℓ := ℓ) (ϑ := ϑ) (χ := χ) (ζ := ζ)
    (k := k) (γ := γ) (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk)
  have hsurj := raoNakraL2Operator_surjective (ℓ := ℓ) (ϑ := ϑ) (χ := χ) (ζ := ζ)
    (k := k) (γ := γ) (hℓ := hℓ) (hϑ := hϑ) (hχ := hχ) (hζ := hζ) (hk := hk)
  rw [LinearPMap.isSelfAdjoint_def]
  open scoped LinearPMap in
  refine LinearPMap.ext
      (Submodule.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ (hsymm.le_adjoint hdense).1 hy⟩)
      fun y hy1 hy2 ↦ ?_
  · obtain ⟨y₀, hy₀⟩ := hsurj (T† ⟨y, hy⟩)
    have horth : ∀ x : T.domain, ⟪(y₀ : RaoNakraStateSpace ℓ) - y, T x⟫_ℂ = 0 := fun x ↦ by
      rw [inner_sub_left, ← hsymm y₀ x, hy₀, LinearPMap.adjoint_isFormalAdjoint hdense ⟨y, hy⟩ x,
        sub_self]
    have hdiff : (y₀ : RaoNakraStateSpace ℓ) - y = 0 :=
      ext_inner_right ℂ fun w ↦ by
        obtain ⟨x, rfl⟩ := hsurj w
        exact (horth x).trans (inner_zero_left _).symm
    have hy_eq : y = (y₀ : RaoNakraStateSpace ℓ) := (sub_eq_zero.mp hdiff).symm
    exact hy_eq ▸ y₀.2
  · have hle := hsymm.le_adjoint hdense
    exact (hle.2 (x := ⟨y, hy2⟩) (y := ⟨y, hy1⟩) rfl).symm

end CoupledOperator

/-! ### Section 2: Counterexample to literal `\eqref{304b}` missing `γ` -/

section MissingGammaCounterexample

private lemma raoNakra_poly_integral_eval :
    ∫ x in (0 : ℝ)..1, (x ^ 2 * (1 - x)) * (2 * x - 6 * x ^ 2 + 4 * x ^ 3) = (-1 / 210 : ℝ) := by
  have hid : (fun x : ℝ ↦ (x ^ 2 * (1 - x)) * (2 * x - 6 * x ^ 2 + 4 * x ^ 3)) =
      fun x : ℝ ↦ 2 * x ^ 3 - 8 * x ^ 4 + 10 * x ^ 5 - 4 * x ^ 6 := by
    ext x; ring
  rw [hid]
  have hi3 : IntervalIntegrable (fun x : ℝ ↦ 2 * x ^ 3) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 3)).intervalIntegrable _ _
  have hi4 : IntervalIntegrable (fun x : ℝ ↦ 8 * x ^ 4) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 4)).intervalIntegrable _ _
  have hi5 : IntervalIntegrable (fun x : ℝ ↦ 10 * x ^ 5) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 5)).intervalIntegrable _ _
  have hi6 : IntervalIntegrable (fun x : ℝ ↦ 4 * x ^ 6) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 6)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub ((hi3.sub hi4).add hi5) hi6,
    intervalIntegral.integral_add (hi3.sub hi4) hi5,
    intervalIntegral.integral_sub hi3 hi4,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, integral_pow, integral_pow]
  norm_num

private lemma memLp_continuousOn_Icc_zero_one {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  hf.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

/-- Explicit `u ∈ H²(0, 1) ∩ H¹₀(0, 1)` for `x ↦ x² (1 - x)`. -/
private lemma exists_poly_u_h2h10 :
    ∃ u : H2H10Complex 0 1,
      (H2H10Complex.valueL 0 1 u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ ((x ^ 2 * (1 - x) : ℝ) : ℂ) := by
  let Ω : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩
  let u₀ : ℝ → ℝ := fun x ↦ x ^ 2 * (1 - x)
  let u₁ : ℝ → ℝ := fun x ↦ 2 * x - 3 * x ^ 2
  let u₂ : ℝ → ℝ := fun x ↦ 2 - 6 * x
  have hd0 : HasWeakLineDerivOn volume Ω u₀ u₁ 1 :=
    Sobolev.hasWeakLineDerivOn_of_continuous_hasDerivAt (by fun_prop) (by fun_prop) fun x ↦ by
      have h : HasDerivAt (fun t : ℝ ↦ t ^ 2 - t ^ 3) (2 * x - 3 * x ^ 2) x := by
        convert (hasDerivAt_pow 2 x).sub (hasDerivAt_pow 3 x) using 1
        ring
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by dsimp [u₀]; ring)
  have hd1 : HasWeakLineDerivOn volume Ω u₁ u₂ 1 :=
    Sobolev.hasWeakLineDerivOn_of_continuous_hasDerivAt (by fun_prop) (by fun_prop) fun x ↦ by
      convert ((hasDerivAt_id' x).const_mul 2).sub ((hasDerivAt_pow 2 x).const_mul 3) using 1
      ring
  obtain ⟨uRe, huRe_val, _, _⟩ := TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn
    (memLp_continuousOn_Icc_zero_one (by fun_prop : Continuous u₀).continuousOn)
    (memLp_continuousOn_Icc_zero_one (by fun_prop : Continuous u₁).continuousOn)
    (memLp_continuousOn_Icc_zero_one (by fun_prop : Continuous u₂).continuousOn) hd0 hd1
  have huRe_mem : TauCeti.Wkp.firstOrder 1 uRe ∈
      TauCeti.w1p0Submodule (volume : Measure ℝ) Ω 2 := by
    refine TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (p := 2) ENNReal.ofNat_ne_top
      (by simpa [Ω] using Metric.isBounded_Ioo (0 : ℝ) 1) (g := u₀)
      (by simpa [Ω, closure_Ioo (zero_ne_one' ℝ)] using (by fun_prop : Continuous u₀).continuousOn)
      (fun t ht ↦ ?_) (by rwa [TauCeti.Wkp.value_firstOrder])
    simp only [Ω, Opens.coe_mk, frontier_Ioo (zero_lt_one' ℝ), mem_insert_iff,
      mem_singleton_iff] at ht
    rcases ht with rfl | rfl <;> simp [u₀]
  let uRaw : WkpComplex Ω 2 := WkpComplex.mk uRe 0
  have huMem : uRaw ∈ h2h10Submodule 0 1 := by
    rw [mem_h2h10Submodule_iff_re_im, WkpComplex.re_mk, WkpComplex.im_mk]
    refine ⟨huRe_mem, ?_⟩
    rw [TauCeti.Wkp.firstOrder_one, ← TauCeti.Wkp.lowerOrderL_apply, map_zero]
    exact Submodule.zero_mem _
  let u : H2H10Complex 0 1 := ⟨uRaw, huMem⟩
  refine ⟨u, ?_⟩
  filter_upwards [WkpComplex.valueL_apply_ae Ω 2 uRaw, huRe_val,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with x hx hre hz0
  rw [H2H10Complex.valueL_apply, hx, WkpComplex.re_mk, WkpComplex.im_mk, hre,
    show TauCeti.Wkp.value 2 (0 : Wkp volume Ω 2 2) = 0 by
      rw [← TauCeti.Wkp.valueL_apply]; exact map_zero _,
    hz0, Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero]

/-- Explicit `w ∈ H⁴(0, 1) ∩ H²₀(0, 1)` for `x ↦ x² (1 - x)²`. -/
private lemma exists_poly_w_h4h20 :
    ∃ w : H4H20Complex 0 1,
      (H4H20Complex.deriv1L 0 1 w : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ ((2 * x - 6 * x ^ 2 + 4 * x ^ 3 : ℝ) : ℂ) := by
  let Ω : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩
  let w₀ : ℝ → ℝ := fun x ↦ x ^ 2 * (1 - x) ^ 2
  let w₁ : ℝ → ℝ := fun x ↦ 2 * x - 6 * x ^ 2 + 4 * x ^ 3
  let w₂ : ℝ → ℝ := fun x ↦ 2 - 12 * x + 12 * x ^ 2
  let w₃ : ℝ → ℝ := fun x ↦ -12 + 24 * x
  let w₄ : ℝ → ℝ := fun _ ↦ 24
  have hd0 : HasWeakLineDerivOn volume Ω w₀ w₁ 1 :=
    Sobolev.hasWeakLineDerivOn_of_continuous_hasDerivAt (by fun_prop) (by fun_prop) fun x ↦ by
      have h : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 2 * t ^ 3 + t ^ 4) (w₁ x) x :=
        (((hasDerivAt_pow 2 x).sub ((hasDerivAt_pow 3 x).const_mul 2)).add
          (hasDerivAt_pow 4 x)).congr_deriv (by dsimp [w₁]; ring)
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by dsimp [w₀]; ring)
  have hd1 : HasWeakLineDerivOn volume Ω w₁ w₂ 1 :=
    Sobolev.hasWeakLineDerivOn_of_continuous_hasDerivAt (by fun_prop) (by fun_prop) fun x ↦
      ((((hasDerivAt_id' x).const_mul 2).sub ((hasDerivAt_pow 2 x).const_mul 6)).add
        ((hasDerivAt_pow 3 x).const_mul 4)).congr_deriv (by dsimp [w₂]; ring)
  have hd2 : HasWeakLineDerivOn volume Ω w₂ w₃ 1 :=
    Sobolev.hasWeakLineDerivOn_of_continuous_hasDerivAt (by fun_prop) (by fun_prop) fun x ↦
      (((hasDerivAt_const x 2).sub ((hasDerivAt_id' x).const_mul 12)).add
        ((hasDerivAt_pow 2 x).const_mul 12)).congr_deriv (by dsimp [w₃]; ring)
  have hd3 : HasWeakLineDerivOn volume Ω w₃ w₄ 1 :=
    Sobolev.hasWeakLineDerivOn_of_continuous_hasDerivAt (by fun_prop) continuous_const fun x ↦
      ((hasDerivAt_const x (-12)).add ((hasDerivAt_id' x).const_mul 24)).congr_deriv
        (by dsimp [w₄]; ring)
  obtain ⟨wRe, hwRe_val, hwRe_d1, _⟩ := Sobolev.exists_four_of_weakChain
    (memLp_continuousOn_Icc_zero_one (by fun_prop : Continuous w₀).continuousOn)
    (memLp_continuousOn_Icc_zero_one (by fun_prop : Continuous w₁).continuousOn)
    (memLp_continuousOn_Icc_zero_one (by fun_prop : Continuous w₂).continuousOn)
    (memLp_continuousOn_Icc_zero_one (by fun_prop : Continuous w₃).continuousOn)
    (memLp_continuousOn_Icc_zero_one continuousOn_const) hd0 hd1 hd2 hd3
  have hwRe_mem : TauCeti.Wkp.lowerOrder 2 (TauCeti.Wkp.lowerOrder 3 wRe) ∈
      TauCeti.wkp0Submodule (volume : Measure ℝ) Ω 2 2 := by
    rw [Sobolev.mem_wkp0Submodule_two_Ioo_iff (zero_lt_one' ℝ)]
    refine ⟨?_, ?_⟩
    · refine TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (p := 2) ENNReal.ofNat_ne_top
        (by simpa using Metric.isBounded_Ioo (0 : ℝ) 1) (g := w₀)
        (by simpa [closure_Ioo (zero_ne_one' ℝ)] using
          (by fun_prop : Continuous w₀).continuousOn) (fun t ht ↦ ?_) ?_
      · simp only [Opens.coe_mk, frontier_Ioo (zero_lt_one' ℝ), mem_insert_iff,
          mem_singleton_iff] at ht
        rcases ht with rfl | rfl <;> simp [w₀]
      · rwa [TauCeti.Wkp.value_firstOrder, ← TauCeti.Wkp.value_succ, ← TauCeti.Wkp.value_succ]
    · refine TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (p := 2) ENNReal.ofNat_ne_top
        (by simpa using Metric.isBounded_Ioo (0 : ℝ) 1) (g := w₁)
        (by simpa [closure_Ioo (zero_ne_one' ℝ)] using
          (by fun_prop : Continuous w₁).continuousOn) (fun t ht ↦ ?_) hwRe_d1
      simp only [Opens.coe_mk, frontier_Ioo (zero_lt_one' ℝ), mem_insert_iff,
        mem_singleton_iff] at ht
      rcases ht with rfl | rfl <;> (simp only [w₁]; norm_num)
  let wRaw : WkpComplex Ω 4 := WkpComplex.mk wRe 0
  have hwMem : wRaw ∈ h4h20Submodule 0 1 := by
    rw [mem_h4h20Submodule_iff_re_im, WkpComplex.re_mk, WkpComplex.im_mk]
    refine ⟨hwRe_mem, ?_⟩
    rw [← TauCeti.Wkp.lowerOrderL_apply 3, map_zero,
      ← TauCeti.Wkp.lowerOrderL_apply 2, map_zero]
    exact Submodule.zero_mem _
  let w : H4H20Complex 0 1 := ⟨wRaw, hwMem⟩
  refine ⟨w, ?_⟩
  have hwRe_d1' : (TauCeti.W12Complex.gradRe
      (H20Complex.toH10ComplexL 0 1 (H4H20Complex.toH20ComplexL 0 1 w)).val : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] w₁ := by
    rw [TauCeti.W12Complex.gradRe_def, H20Complex.toH10ComplexL_coe,
      H4H20Complex.toH20ComplexL_apply, WkpComplex.re_firstOrderTwoL,
      WkpComplex.re_lowerOrderL, WkpComplex.re_lowerOrderL, WkpComplex.re_mk,
      TauCeti.Wkp.firstOrder_one, ← Sobolev.scalarDerivL_zero,
      ← Sobolev.value_iteratedDerivToW1pL]
    exact hwRe_d1
  have hwIm_lp : TauCeti.W12Complex.gradIm
      (H20Complex.toH10ComplexL 0 1 (H4H20Complex.toH20ComplexL 0 1 w)).val = 0 := by
    rw [TauCeti.W12Complex.gradIm_def, H20Complex.toH10ComplexL_coe,
      H4H20Complex.toH20ComplexL_apply, WkpComplex.im_firstOrderTwoL,
      WkpComplex.im_lowerOrderL, WkpComplex.im_lowerOrderL, WkpComplex.im_mk,
      TauCeti.Wkp.firstOrder_one, ← Sobolev.scalarDerivL_zero,
      ← TauCeti.Wkp.lowerOrderL_apply 3, map_zero,
      ← TauCeti.Wkp.lowerOrderL_apply 2, map_zero,
      ← TauCeti.Wkp.lowerOrderL_apply 1, map_zero, map_zero]
  filter_upwards [W12Complex.derivL_apply_ae Ω
      (H20Complex.toH10ComplexL 0 1 (H4H20Complex.toH20ComplexL 0 1 w)).val, hwRe_d1',
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with x hx hre hz0
  rw [H4H20Complex.deriv1L_apply, H20Complex.deriv1L_apply, H10Complex.derivL_apply, hx, hre,
    hwIm_lp, hz0, Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero]

private lemma missing_gamma_eX_eq (u : H2H10Complex 0 1) :
    raoNakraDomainEmbed 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_le_one
        ((u, 0), 0) =
      ⟨H2H10Complex.toH10ComplexL 0 1 u, 0, 0⟩ := by
  rw [raoNakraDomainEmbed_apply]
  exact RaoNakraEnergySpace.ext rfl (map_zero (H2H10Complex.toH10ComplexL 0 1))
    (map_zero (H4H20Complex.toH20ComplexL 0 1))

private lemma missing_gamma_eY_eq (w : H4H20Complex 0 1) :
    raoNakraDomainEmbed 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_le_one
        ((0, 0), w) =
      ⟨0, 0, H4H20Complex.toH20ComplexL 0 1 w⟩ := by
  rw [raoNakraDomainEmbed_apply]
  exact RaoNakraEnergySpace.ext (map_zero (H2H10Complex.toH10ComplexL 0 1))
    (map_zero (H2H10Complex.toH10ComplexL 0 1)) rfl

private lemma missing_gamma_s0_u (u : H2H10Complex 0 1) :
    (raoNakraDomainEmbed 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_le_one
        ((u, 0), 0)).shearStrain =
      -H2H10Complex.valueL 0 1 u := by
  rw [missing_gamma_eX_eq, RaoNakraEnergySpace.shearStrain_eq]
  change -H10Complex.valueL 0 1 (H2H10Complex.toH10ComplexL 0 1 u) +
    H10Complex.valueL 0 1 0 + ((2 : ℝ) : ℂ) • H20Complex.deriv1L 0 1 0 = _
  rw [map_zero (H10Complex.valueL 0 1), map_zero (H20Complex.deriv1L 0 1),
    add_zero, smul_zero, add_zero, H2H10Complex.valueL_toH10ComplexL]

private lemma missing_gamma_s1_u (u : H2H10Complex 0 1) :
    H10Complex.derivL 0 1
        (raoNakraDomainEmbed 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
          zero_le_one ((u, 0), 0)).shearStrainH10 =
      -H2H10Complex.deriv1L 0 1 u := by
  rw [missing_gamma_eX_eq, RaoNakraEnergySpace.shearStrainH10_def]
  change H10Complex.derivL 0 1 (-(H2H10Complex.toH10ComplexL 0 1 u) + 0 +
    ((2 : ℝ) : ℂ) • H20Complex.derivToH10ComplexL zero_lt_one 0) = _
  rw [map_zero (H20Complex.derivToH10ComplexL zero_lt_one), smul_zero, add_zero, add_zero, map_neg,
    H2H10Complex.deriv1L_apply]

private lemma missing_gamma_s0_w (w : H4H20Complex 0 1) :
    (raoNakraDomainEmbed 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_le_one
        ((0, 0), w)).shearStrain =
      (2 : ℂ) • H4H20Complex.deriv1L 0 1 w := by
  rw [missing_gamma_eY_eq, RaoNakraEnergySpace.shearStrain_eq]
  change -H10Complex.valueL 0 1 0 + H10Complex.valueL 0 1 0 +
    ((2 : ℝ) : ℂ) • H20Complex.deriv1L 0 1 (H4H20Complex.toH20ComplexL 0 1 w) = _
  rw [map_zero (H10Complex.valueL 0 1), neg_zero, zero_add, zero_add,
    H4H20Complex.deriv1L_toH20ComplexL, Complex.ofReal_ofNat]

private lemma missing_gamma_jX (u : H2H10Complex 0 1) :
    raoNakraInclusion 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_le_one
        (raoNakraDomainEmbed 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
          zero_le_one ((u, 0), 0)) =
      ⟨H2H10Complex.valueL 0 1 u, 0, 0⟩ := by
  rw [missing_gamma_eX_eq, raoNakraInclusion_apply]
  exact RaoNakraStateSpace.ext (H2H10Complex.valueL_toH10ComplexL 0 1 u)
    (map_zero (H10Complex.valueL 0 1)) (map_zero (H20Complex.valueL 0 1))

private lemma missing_gamma_jY (w : H4H20Complex 0 1) :
    raoNakraInclusion 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_le_one
        (raoNakraDomainEmbed 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
          zero_le_one ((0, 0), w)) =
      ⟨0, 0, H4H20Complex.valueL 0 1 w⟩ := by
  rw [missing_gamma_eY_eq, raoNakraInclusion_apply]
  exact RaoNakraStateSpace.ext (map_zero (H10Complex.valueL 0 1))
    (map_zero (H10Complex.valueL 0 1)) (H4H20Complex.valueL_toH20ComplexL 0 1 w)

private lemma missing_gamma_poly_inner_uw (u : H2H10Complex 0 1) (w : H4H20Complex 0 1)
    (hu_ae : (H2H10Complex.valueL 0 1 u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ ((x ^ 2 * (1 - x) : ℝ) : ℂ))
    (hw_ae : (H4H20Complex.deriv1L 0 1 w : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ ((2 * x - 6 * x ^ 2 + 4 * x ^ 3 : ℝ) : ℂ)) :
    ⟪H2H10Complex.valueL 0 1 u, H4H20Complex.deriv1L 0 1 w⟫_ℂ = ((-1 / 210 : ℝ) : ℂ) := by
  rw [L2.inner_def]
  have hcongr : ∫ x in Ioo (0 : ℝ) 1,
      ⟪(H2H10Complex.valueL 0 1 u : ℝ → ℂ) x, (H4H20Complex.deriv1L 0 1 w : ℝ → ℂ) x⟫_ℂ =
      ((∫ x in (0 : ℝ)..1, (x ^ 2 * (1 - x)) * (2 * x - 6 * x ^ 2 + 4 * x ^ 3) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le (zero_le_one' ℝ), integral_Ioc_eq_integral_Ioo,
      ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hu_ae, hw_ae] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
  rw [hcongr, raoNakra_poly_integral_eval]

private lemma missing_gamma_inner_deriv_val (u : H2H10Complex 0 1) (w : H4H20Complex 0 1)
    (hinner : ⟪H2H10Complex.valueL 0 1 u, H4H20Complex.deriv1L 0 1 w⟫_ℂ = ((-1 / 210 : ℝ) : ℂ)) :
    ⟪H2H10Complex.deriv1L 0 1 u, H4H20Complex.valueL 0 1 w⟫_ℂ = ((1 / 210 : ℝ) : ℂ) := by
  have hibp := H20Complex.inner_deriv1L_h10 0 1 (H4H20Complex.toH20ComplexL 0 1 w)
    (H2H10Complex.toH10ComplexL 0 1 u)
  rw [H4H20Complex.valueL_toH20ComplexL, H2H10Complex.valueL_toH10ComplexL,
    H4H20Complex.deriv1L_toH20ComplexL, ← H2H10Complex.deriv1L_apply] at hibp
  have hconj := congrArg (starRingEnd ℂ) hibp
  rw [inner_conj_symm, map_neg, inner_conj_symm] at hconj
  calc ⟪H2H10Complex.deriv1L 0 1 u, H4H20Complex.valueL 0 1 w⟫_ℂ
      = -(-⟪H2H10Complex.deriv1L 0 1 u, H4H20Complex.valueL 0 1 w⟫_ℂ) := (neg_neg _).symm
    _ = -⟪H2H10Complex.valueL 0 1 u, H4H20Complex.deriv1L 0 1 w⟫_ℂ := by rw [← hconj]
    _ = ((1 / 210 : ℝ) : ℂ) := by rw [hinner]; norm_num

private lemma missing_gamma_lhs1_aux (u : H2H10Complex 0 1) (w : H4H20Complex 0 1)
    (z : RaoNakraStateSpace 1) (hzw : z.w = H2H10Complex.deriv1L 0 1 u)
    (hinner : ⟪H2H10Complex.valueL 0 1 u, H4H20Complex.deriv1L 0 1 w⟫_ℂ = ((-1 / 210 : ℝ) : ℂ)) :
    ⟪z, raoNakraInclusion 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_le_one
        (raoNakraDomainEmbed 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
          zero_le_one ((0, 0), w))⟫_ℂ = ((1 / 210 : ℝ) : ℂ) := by
  rw [missing_gamma_jY w, RaoNakraStateSpace.inner_apply, hzw]
  change ⟪z.u, 0⟫_ℂ + ⟪z.v, 0⟫_ℂ +
    ⟪H2H10Complex.deriv1L 0 1 u, H4H20Complex.valueL 0 1 w⟫_ℂ = _
  rw [inner_zero_right, inner_zero_right, zero_add, zero_add,
    missing_gamma_inner_deriv_val u w hinner]

private lemma missing_gamma_rhs1_aux (u : H2H10Complex 0 1) (w : H4H20Complex 0 1)
    (z : RaoNakraStateSpace 1) (hzu : z.u = -((2 : ℂ) • H4H20Complex.deriv1L 0 1 w))
    (hinner : ⟪H2H10Complex.valueL 0 1 u, H4H20Complex.deriv1L 0 1 w⟫_ℂ = ((-1 / 210 : ℝ) : ℂ)) :
    ⟪raoNakraInclusion 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_le_one
          (raoNakraDomainEmbed 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
            zero_le_one ((u, 0), 0)),
        z⟫_ℂ = ((1 / 105 : ℝ) : ℂ) := by
  rw [missing_gamma_jX u, RaoNakraStateSpace.inner_apply, hzu]
  change ⟪H2H10Complex.valueL 0 1 u, -((2 : ℂ) • H4H20Complex.deriv1L 0 1 w)⟫_ℂ +
    ⟪0, z.v⟫_ℂ + ⟪0, z.w⟫_ℂ = _
  rw [inner_zero_left, inner_zero_left, add_zero, add_zero,
    inner_neg_right, inner_smul_right, hinner]
  norm_num

private lemma missing_gamma_energy_inner (u : H2H10Complex 0 1) (w : H4H20Complex 0 1)
    (hinner : ⟪H2H10Complex.valueL 0 1 u, H4H20Complex.deriv1L 0 1 w⟫_ℂ = ((-1 / 210 : ℝ) : ℂ)) :
    ⟪raoNakraDomainEmbed 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_le_one
          ((0, 0), w),
        raoNakraDomainEmbed 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_le_one
          ((u, 0), 0)⟫_ℂ =
      ((1 / 105 : ℝ) : ℂ) := by
  have hsY := missing_gamma_s0_w w
  have hsX := missing_gamma_s0_u u
  rw [missing_gamma_eY_eq] at hsY
  rw [missing_gamma_eX_eq] at hsX
  rw [missing_gamma_eY_eq, missing_gamma_eX_eq, RaoNakraEnergySpace.inner_apply]
  change ((1 : ℝ) : ℂ) * ⟪H10Complex.derivL 0 1 0,
        H10Complex.derivL 0 1 (H2H10Complex.toH10ComplexL 0 1 u)⟫_ℂ +
      ((1 : ℝ) : ℂ) * ⟪H10Complex.derivL 0 1 0, H10Complex.derivL 0 1 0⟫_ℂ +
      ((1 : ℝ) : ℂ) * ⟪H20Complex.deriv2L 0 1 (H4H20Complex.toH20ComplexL 0 1 w),
        H20Complex.deriv2L 0 1 0⟫_ℂ +
      ((1 : ℝ) : ℂ) *
        ⟪(⟨0, 0, H4H20Complex.toH20ComplexL 0 1 w⟩ :
            RaoNakraEnergySpace 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
              zero_le_one).shearStrain,
          (⟨H2H10Complex.toH10ComplexL 0 1 u, 0, 0⟩ :
            RaoNakraEnergySpace 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
              zero_le_one).shearStrain⟫_ℂ = _
  have h0w : ⟪H20Complex.deriv2L 0 1 (H4H20Complex.toH20ComplexL 0 1 w),
      H20Complex.deriv2L 0 1 0⟫_ℂ = 0 := by
    rw [map_zero (H20Complex.deriv2L 0 1), inner_zero_right]
  rw [inner_derivL_zero_left, inner_derivL_zero_left, h0w, hsY, hsX, inner_neg_right,
    inner_smul_left, ← inner_conj_symm _ (H2H10Complex.valueL 0 1 u), hinner, Complex.conj_ofReal]
  norm_num [map_ofNat]

/-- **Counterexample to the literal missing-`γ` formula in `\eqref{304b}`**: if the coupling term
in the `w`-equation is written `-k (-u + v + γ w_x)_x` without the outer factor `γ`, then at
`ℓ = 1`, `ϑ = χ = ζ = k = 1`, `γ = 2`, symmetry fails both in `H = L²` (`1/210 ≠ 1/105`) and
with respect to `⟪Y, X⟫_V`. -/
theorem literal_raoNakra_missing_gamma_not_symmetric :
    let hℓ : (0 : ℝ) < 1 := zero_lt_one
    let hϑ : (0 : ℝ) < 1 := zero_lt_one
    let hχ : (0 : ℝ) < 1 := zero_lt_one
    let hζ : (0 : ℝ) < 1 := zero_lt_one
    let hk : (0 : ℝ) ≤ 1 := zero_le_one
    let litOp (u v : H2H10Complex 0 1) (w : H4H20Complex 0 1) : RaoNakraStateSpace 1 :=
      let X := raoNakraDomainEmbed 1 1 1 1 1 2 hℓ hϑ hχ hζ hk ((u, v), w)
      let s₀ := X.shearStrain
      let s₁ := H10Complex.derivL 0 1 X.shearStrainH10
      ⟨-H2H10Complex.deriv2L 0 1 u - s₀, -H2H10Complex.deriv2L 0 1 v + s₀,
       H4H20Complex.deriv4L 0 1 w - s₁⟩
    ∃ (X Y : (H2H10Complex 0 1 × H2H10Complex 0 1) × H4H20Complex 0 1),
      ⟪litOp X.1.1 X.1.2 X.2,
          raoNakraInclusion 1 1 1 1 1 2 hℓ hϑ hχ hζ hk
            (raoNakraDomainEmbed 1 1 1 1 1 2 hℓ hϑ hχ hζ hk Y)⟫_ℂ ≠
        ⟪raoNakraInclusion 1 1 1 1 1 2 hℓ hϑ hχ hζ hk
            (raoNakraDomainEmbed 1 1 1 1 1 2 hℓ hϑ hχ hζ hk X),
          litOp Y.1.1 Y.1.2 Y.2⟫_ℂ ∧
      ⟪raoNakraInclusion 1 1 1 1 1 2 hℓ hϑ hχ hζ hk
            (raoNakraDomainEmbed 1 1 1 1 1 2 hℓ hϑ hχ hζ hk Y),
          litOp X.1.1 X.1.2 X.2⟫_ℂ ≠
        ⟪raoNakraDomainEmbed 1 1 1 1 1 2 hℓ hϑ hχ hζ hk Y,
          raoNakraDomainEmbed 1 1 1 1 1 2 hℓ hϑ hχ hζ hk X⟫_ℂ := by
  intro hℓ hϑ hχ hζ hk litOp
  obtain ⟨u, hu_ae⟩ := exists_poly_u_h2h10
  obtain ⟨w, hw_ae⟩ := exists_poly_w_h4h20
  refine ⟨((u, 0), 0), ((0, 0), w), ?_⟩
  have hinner_uw := missing_gamma_poly_inner_uw u w hu_ae hw_ae
  have hlitX_w : (litOp u 0 0).w = H2H10Complex.deriv1L 0 1 u := by
    change H4H20Complex.deriv4L 0 1 0 -
      H10Complex.derivL 0 1 (raoNakraDomainEmbed 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one
        zero_lt_one zero_le_one ((u, 0), 0)).shearStrainH10 = _
    rw [map_zero (H4H20Complex.deriv4L 0 1), missing_gamma_s1_u u, zero_sub, neg_neg]
  have hlitY_u : (litOp 0 0 w).u = -((2 : ℂ) • H4H20Complex.deriv1L 0 1 w) := by
    change -H2H10Complex.deriv2L 0 1 0 -
      (raoNakraDomainEmbed 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_le_one
        ((0, 0), w)).shearStrain = _
    rw [map_zero (H2H10Complex.deriv2L 0 1), neg_zero, missing_gamma_s0_w w, zero_sub]
  have hLHS1 := missing_gamma_lhs1_aux u w (litOp u 0 0) hlitX_w hinner_uw
  have hRHS1 := missing_gamma_rhs1_aux u w (litOp 0 0 w) hlitY_u hinner_uw
  have hLHS2 : ⟪raoNakraInclusion 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
          zero_le_one (raoNakraDomainEmbed 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one
            zero_lt_one zero_le_one ((0, 0), w)),
        litOp u 0 0⟫_ℂ = ((1 / 210 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, hLHS1, Complex.conj_ofReal]
  have hRHS2 := missing_gamma_energy_inner u w hinner_uw
  dsimp only
  refine ⟨?_, ?_⟩
  · change ⟪litOp u 0 0, raoNakraInclusion 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one
        zero_lt_one zero_le_one (raoNakraDomainEmbed 1 1 1 1 1 2 zero_lt_one zero_lt_one
          zero_lt_one zero_lt_one zero_le_one ((0, 0), w))⟫_ℂ ≠
      ⟪raoNakraInclusion 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_le_one
        (raoNakraDomainEmbed 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_le_one
          ((u, 0), 0)), litOp 0 0 w⟫_ℂ
    rw [hLHS1, hRHS1]
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  · change ⟪raoNakraInclusion 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
          zero_le_one (raoNakraDomainEmbed 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one
            zero_lt_one zero_le_one ((0, 0), w)),
        litOp u 0 0⟫_ℂ ≠
      ⟪raoNakraDomainEmbed 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_le_one
          ((0, 0), w),
        raoNakraDomainEmbed 1 1 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_le_one
          ((u, 0), 0)⟫_ℂ
    rw [hLHS2, hRHS2]
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre

end MissingGammaCounterexample

end Papers.arxiv_2405_18619

end
