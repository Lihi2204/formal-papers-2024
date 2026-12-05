module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "On the role of
   parametrization in models with a misspecified nuisance component", arXiv:2402.05708,
   https://arxiv.org/abs/2402.05708. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2402_05708.Defs
public import Papers.arxiv_2402_05708.GeneralConsistency
public import Papers.arxiv_2402_05708.GroupSymmetry

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Consistency in Matched Pairs and Stratified Two-Group Models

This module formalizes marginal pair densities under arbitrary nuisance mixing, unit-Jacobian
standardized group transformations, conditional-to-marginal likelihood antisymmetry, matched-pairs
consistency under arbitrary random-effects misspecification, and the unbalanced two-group
rescaling extension from Battey and Reid (`arXiv:2402.05708`, §2.1, §2.2, Appendix A.4, and
Appendix A.5).

## Main declarations

- `marginalPairDensity`, `marginalPairDensity_def`, `marginalPairDensity_withDensity`,
  `marginalPairMeasureOf`, `marginalPairMeasure`: marginal joint pair density and induced pair
  measure under an arbitrary true random-effects measure `ν_true`.
- `pairDestandardizeEquiv`, `measurePreserving_pairDestandardize_of_jacobianMap`,
  `measurePreserving_pairDestandardize_real`, `measurePreserving_pairDestandardize_normedSpace`:
  unit-Jacobian preservation of product measure under `(u₁, u₀) ↦ (g • u₁, g⁻¹ • u₀)`.
- `assumedMarginalLik`, `assumedMarginalLogLik`, `marginalLik_symmetric_of_isPsiSymmetricParam`,
  `marginalLikDeriv_antisym_of_cond_antisym`, `logLikDeriv_antisym_of_marginalLikDeriv_antisym`,
  `assumedMarginalLogLik_antisym_of_cond_antisym`: symmetry of the marginal likelihood and
  propagation of score antisymmetry from conditional to marginal log-likelihoods.
- `condScoreIntegral_eq_standardized`, `condScoreIntegral_eq_zero`,
  `marginalScoreIntegral_pair_eq_zero_of_antisym`, `expectedScorePsi_pair_eq_zero_of_antisym`,
  `isLocalMOrthogonalPsi_pair_of_antisym`, `propConsistencyPairs`,
  `propConsistencyPairs_of_cond_antisym`, `propConsistencyPairs_real`: unbiasedness of the
  interest score, local `m`-orthogonality `ψStar ⊥_m Λ`, and consistency `ψ₀ = ψStar` for
  matched pairs.
- `rescaledPairLikDeriv_eq`, `rescaledMarginalLogLik_fderiv_eq`,
  `condScoreIntegral_unbalanced_eq_rescaled`, `marginalPairMeasureOf_map_rescaled`, `eqSuffLik2`,
  `eqSuffLik2_assumedLogLik`, `prophsymmetric`, `prophsymmetric_real`: group rescaling
  `T₁ = h₁ • S₁`, `T₀ = h₀ • S₀` and consistency in unbalanced two-group designs.

## Source correspondence

- `main.tex:433-435`, `788-790`: `marginalPairDensity`,
  `marginalPairDensity_withDensity`, `marginalPairMeasureOf`, `marginalPairMeasure`.
- `main.tex:441-448`, `777-823`: `condScoreIntegral_eq_standardized`,
  `condScoreIntegral_eq_zero`, `marginalScoreIntegral_pair_eq_zero_of_antisym`,
  `expectedScorePsi_pair_eq_zero_of_antisym`, `isLocalMOrthogonalPsi_pair_of_antisym`,
  `propConsistencyPairs`, `propConsistencyPairs_of_cond_antisym`, `propConsistencyPairs_real`.
- `main.tex:824-831`: `assumedMarginalLik`, `assumedMarginalLogLik`,
  `marginalLik_symmetric_of_isPsiSymmetricParam`, `marginalLikDeriv_antisym_of_cond_antisym`,
  `logLikDeriv_antisym_of_marginalLikDeriv_antisym`,
  `assumedMarginalLogLik_antisym_of_cond_antisym`.
- `main.tex:506-513`, `834-864`: `rescaledPairLikDeriv_eq`, `rescaledMarginalLogLik_fderiv_eq`,
  `condScoreIntegral_unbalanced_eq_rescaled`, `marginalPairMeasureOf_map_rescaled`, `eqSuffLik2`,
  `eqSuffLik2_assumedLogLik`, `prophsymmetric`, `prophsymmetric_real`.

## Source notes

None in this module; see `Papers/arxiv_2402_05708/README.md` (`## Formalization Notes`) for notes on
other sections.
-/

namespace Papers.arxiv_2402_05708

open MeasureTheory Set Filter
open scoped Topology ENNReal

public section

/-! ### Marginal pair density and induced pair measure -/

section MarginalPairDensity

/-- Marginal joint density `m(y₁, y₀) = ∫ f₁(y₁; ψ, γ) f₀(y₀; ψ, γ) dν_true(γ)` of a matched pair
under an arbitrary random-effects measure `ν_true` on `Γ`. -/
noncomputable def marginalPairDensity {Ψ Γ 𝒴 : Type*} [MeasurableSpace Γ]
    (ν_true : Measure Γ) (f₁ f₀ : Ψ → Γ → 𝒴 → ℝ) (ψ : Ψ) (y₁ y₀ : 𝒴) : ℝ :=
  ∫ γ, f₁ ψ γ y₁ * f₀ ψ γ y₀ ∂ν_true

/-- Definition lemma for `marginalPairDensity`. -/
theorem marginalPairDensity_def {Ψ Γ 𝒴 : Type*} [MeasurableSpace Γ]
    (ν_true : Measure Γ) (f₁ f₀ : Ψ → Γ → 𝒴 → ℝ) (ψ : Ψ) (y₁ y₀ : 𝒴) :
    marginalPairDensity ν_true f₁ f₀ ψ y₁ y₀ = ∫ γ, f₁ ψ γ y₁ * f₀ ψ γ y₀ ∂ν_true := by
  rfl

/-- Nonnegativity of `marginalPairDensity` when the conditional densities `f₁` and `f₀` are
nonnegative. -/
theorem marginalPairDensity_nonneg {Ψ Γ 𝒴 : Type*} [MeasurableSpace Γ]
    (ν_true : Measure Γ) {f₁ f₀ : Ψ → Γ → 𝒴 → ℝ} {ψ : Ψ} {y₁ y₀ : 𝒴}
    (hf₁ : ∀ γ, 0 ≤ f₁ ψ γ y₁) (hf₀ : ∀ γ, 0 ≤ f₀ ψ γ y₀) :
    0 ≤ marginalPairDensity ν_true f₁ f₀ ψ y₁ y₀ := by
  rw [marginalPairDensity_def]
  exact integral_nonneg fun γ ↦ mul_nonneg (hf₁ γ) (hf₀ γ)

/-- Specialization of `marginalPairDensity` when `ν_true` has a nonnegative density `f_Γ` with
respect to a reference measure `μ_Γ`, recovering `∫ f₁(y₁; ψ, γ) f₀(y₀; ψ, γ) f_Γ(γ) dμ_Γ(γ)`. -/
theorem marginalPairDensity_withDensity {Ψ Γ 𝒴 : Type*} [MeasurableSpace Γ]
    (μ_Γ : Measure Γ) {f_Γ : Γ → ℝ} (hf_meas : AEMeasurable f_Γ μ_Γ)
    (hf_nonneg : 0 ≤ᵐ[μ_Γ] f_Γ) (f₁ f₀ : Ψ → Γ → 𝒴 → ℝ) (ψ : Ψ) (y₁ y₀ : 𝒴) :
    marginalPairDensity (μ_Γ.withDensity fun γ ↦ ENNReal.ofReal (f_Γ γ)) f₁ f₀ ψ y₁ y₀ =
      ∫ γ, f₁ ψ γ y₁ * f₀ ψ γ y₀ * f_Γ γ ∂μ_Γ := by
  rw [marginalPairDensity_def, integral_withDensity_eq_integral_toReal_smul₀
    hf_meas.ennreal_ofReal (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hf_nonneg] with γ hγ
  rw [ENNReal.toReal_ofReal hγ, smul_eq_mul, mul_comm]

/-- Marginal joint measure on `𝒴 × 𝒴` with density `marginalPairDensity ν_true f₁ f₀ ψStar`
relative to `μ_𝒴.prod μ_𝒴`. -/
noncomputable def marginalPairMeasureOf {Ψ Γ 𝒴 : Type*} [MeasurableSpace Γ] [MeasurableSpace 𝒴]
    (μ_𝒴 : Measure 𝒴) (ν_true : Measure Γ) (f₁ f₀ : Ψ → Γ → 𝒴 → ℝ)
    (ψStar : Ψ) : Measure (𝒴 × 𝒴) :=
  (μ_𝒴.prod μ_𝒴).withDensity
    (fun p : 𝒴 × 𝒴 ↦ ENNReal.ofReal (marginalPairDensity ν_true f₁ f₀ ψStar p.1 p.2))

/-- Definition lemma for `marginalPairMeasureOf`. -/
theorem marginalPairMeasureOf_def {Ψ Γ 𝒴 : Type*} [MeasurableSpace Γ] [MeasurableSpace 𝒴]
    (μ_𝒴 : Measure 𝒴) (ν_true : Measure Γ) (f₁ f₀ : Ψ → Γ → 𝒴 → ℝ) (ψStar : Ψ) :
    marginalPairMeasureOf μ_𝒴 ν_true f₁ f₀ ψStar =
      (μ_𝒴.prod μ_𝒴).withDensity
        (fun p : 𝒴 × 𝒴 ↦ ENNReal.ofReal (marginalPairDensity ν_true f₁ f₀ ψStar p.1 p.2)) := by
  rfl

/-- Marginal joint measure on `𝒴 × 𝒴` with density `marginalPairDensity ν_true f₁ f₀ ψStar`
relative to `volume.prod volume` on a `MeasureSpace`. -/
noncomputable def marginalPairMeasure {Ψ Γ 𝒴 : Type*} [MeasurableSpace Γ] [MeasureSpace 𝒴]
    (ν_true : Measure Γ) (f₁ f₀ : Ψ → Γ → 𝒴 → ℝ) (ψStar : Ψ) : Measure (𝒴 × 𝒴) :=
  (volume.prod volume).withDensity
    (fun p : 𝒴 × 𝒴 ↦ ENNReal.ofReal (marginalPairDensity ν_true f₁ f₀ ψStar p.1 p.2))

/-- Definition lemma for `marginalPairMeasure`. -/
theorem marginalPairMeasure_def {Ψ Γ 𝒴 : Type*} [MeasurableSpace Γ] [MeasureSpace 𝒴]
    (ν_true : Measure Γ) (f₁ f₀ : Ψ → Γ → 𝒴 → ℝ) (ψStar : Ψ) :
    marginalPairMeasure ν_true f₁ f₀ ψStar =
      (volume.prod volume).withDensity
        (fun p : 𝒴 × 𝒴 ↦ ENNReal.ofReal (marginalPairDensity ν_true f₁ f₀ ψStar p.1 p.2)) := by
  rfl

@[simp]
theorem marginalPairMeasure_eq_marginalPairMeasureOf {Ψ Γ 𝒴 : Type*} [MeasurableSpace Γ]
    [MeasureSpace 𝒴] (ν_true : Measure Γ) (f₁ f₀ : Ψ → Γ → 𝒴 → ℝ) (ψStar : Ψ) :
    marginalPairMeasure ν_true f₁ f₀ ψStar =
      marginalPairMeasureOf volume ν_true f₁ f₀ ψStar := by
  rfl

/-- Bochner integral with respect to `marginalPairMeasureOf` expressed against `μ_𝒴.prod μ_𝒴`. -/
theorem integral_marginalPairMeasureOf {Ψ Γ 𝒴 V : Type*} [MeasurableSpace Γ] [MeasurableSpace 𝒴]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ_𝒴 : Measure 𝒴) (ν_true : Measure Γ) {f₁ f₀ : Ψ → Γ → 𝒴 → ℝ} {ψStar : Ψ}
    (hm_meas : AEMeasurable
      (fun p : 𝒴 × 𝒴 ↦ marginalPairDensity ν_true f₁ f₀ ψStar p.1 p.2) (μ_𝒴.prod μ_𝒴))
    (hm_nonneg : ∀ᵐ p ∂(μ_𝒴.prod μ_𝒴), 0 ≤ marginalPairDensity ν_true f₁ f₀ ψStar p.1 p.2)
    (Φ : 𝒴 × 𝒴 → V) :
    ∫ p, Φ p ∂(marginalPairMeasureOf μ_𝒴 ν_true f₁ f₀ ψStar) =
      ∫ p, marginalPairDensity ν_true f₁ f₀ ψStar p.1 p.2 • Φ p ∂(μ_𝒴.prod μ_𝒴) := by
  rw [marginalPairMeasureOf_def, integral_withDensity_eq_integral_toReal_smul₀
    hm_meas.ennreal_ofReal (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hm_nonneg] with p hp
  rw [ENNReal.toReal_ofReal hp]

end MarginalPairDensity

/-! ### Unit-Jacobian pair transformations and product-measure preservation -/

section PairMeasurePreserving

/-- Measurable equivalence `(u₁, u₀) ↦ (g • u₁, g⁻¹ • u₀)` mapping standardized pair coordinates
to observed pair coordinates. -/
def pairDestandardizeEquiv {G 𝒴 : Type*} [Group G] [MulAction G 𝒴] [MeasurableSpace 𝒴]
    [MeasurableConstSMul G 𝒴] (g : G) : (𝒴 × 𝒴) ≃ᵐ (𝒴 × 𝒴) :=
  (MeasurableEquiv.smul g).prodCongr (MeasurableEquiv.smul g⁻¹)

@[simp]
theorem pairDestandardizeEquiv_apply {G 𝒴 : Type*} [Group G] [MulAction G 𝒴] [MeasurableSpace 𝒴]
    [MeasurableConstSMul G 𝒴] (g : G) (u : 𝒴 × 𝒴) :
    pairDestandardizeEquiv g u = (g • u.1, g⁻¹ • u.2) := by
  rfl

@[simp]
theorem pairDestandardizeEquiv_symm_apply {G 𝒴 : Type*} [Group G] [MulAction G 𝒴]
    [MeasurableSpace 𝒴] [MeasurableConstSMul G 𝒴] (g : G) (y : 𝒴 × 𝒴) :
    (pairDestandardizeEquiv g).symm y = (g⁻¹ • y.1, g • y.2) := by
  ext
  · rfl
  · change (g⁻¹)⁻¹ • y.2 = g • y.2
    rw [inv_inv]

private lemma measurable_of_mul_eq_one_left {𝒴 : Type*} [MeasurableSpace 𝒴] {J₁ J₀ : 𝒴 → ℝ}
    (hprod : ∀ y₁ y₀, J₁ y₁ * J₀ y₀ = 1) :
    Measurable J₁ := by
  by_cases hne : Nonempty 𝒴
  · obtain ⟨y₀⟩ := hne
    have hconst : J₁ = fun _ ↦ (J₀ y₀)⁻¹ := by
      ext y₁
      exact eq_inv_of_mul_eq_one_left (hprod y₁ y₀)
    rw [hconst]
    exact measurable_const
  · rw [not_nonempty_iff] at hne
    intro s _
    convert MeasurableSet.empty
    exact Set.eq_empty_of_isEmpty _

/-- If `y₁ ↦ g⁻¹ • y₁` and `y₀ ↦ g • y₀` push forward `μ_𝒴` weighted by positive Jacobians
`J₁, J₀` satisfying `J₁ y₁ * J₀ y₀ = 1` onto `μ_𝒴`, then `(u₁, u₀) ↦ (g • u₁, g⁻¹ • u₀)`
preserves `μ_𝒴.prod μ_𝒴`. -/
theorem measurePreserving_pairDestandardize_of_jacobianMap {G 𝒴 : Type*} [Group G]
    [MulAction G 𝒴] [MeasurableSpace 𝒴] [MeasurableConstSMul G 𝒴]
    (μ_𝒴 : Measure 𝒴) [SFinite μ_𝒴] (g : G) {J₁ J₀ : 𝒴 → ℝ}
    (hJ₁_pos : ∀ y₁, 0 < J₁ y₁)
    (hJ_prod : ∀ y₁ y₀, J₁ y₁ * J₀ y₀ = 1)
    (hmap₁ : (μ_𝒴.withDensity fun y₁ ↦ ENNReal.ofReal (J₁ y₁)).map (g⁻¹ • ·) = μ_𝒴)
    (hmap₀ : (μ_𝒴.withDensity fun y₀ ↦ ENNReal.ofReal (J₀ y₀)).map (g • ·) = μ_𝒴) :
    MeasurePreserving (fun u : 𝒴 × 𝒴 ↦ (g • u.1, g⁻¹ • u.2))
      (μ_𝒴.prod μ_𝒴) (μ_𝒴.prod μ_𝒴) := by
  have hJ₁_meas : Measurable J₁ := measurable_of_mul_eq_one_left hJ_prod
  have hJ₀_meas : Measurable J₀ :=
    measurable_of_mul_eq_one_left fun y₀ y₁ ↦ by rw [mul_comm]; exact hJ_prod y₁ y₀
  have hsymm : MeasurePreserving (pairDestandardizeEquiv g).symm
      (μ_𝒴.prod μ_𝒴) (μ_𝒴.prod μ_𝒴) := by
    refine ⟨(pairDestandardizeEquiv g).symm.measurable, ?_⟩
    have hone : (μ_𝒴.prod μ_𝒴).withDensity
        (fun p : 𝒴 × 𝒴 ↦ ENNReal.ofReal (J₁ p.1) * ENNReal.ofReal (J₀ p.2)) = μ_𝒴.prod μ_𝒴 := by
      have hfun : (fun p : 𝒴 × 𝒴 ↦ ENNReal.ofReal (J₁ p.1) * ENNReal.ofReal (J₀ p.2)) = 1 := by
        ext p
        rw [← ENNReal.ofReal_mul (hJ₁_pos p.1).le, hJ_prod p.1 p.2, ENNReal.ofReal_one,
          Pi.one_apply]
      rw [hfun, withDensity_one]
    have hprod : (μ_𝒴.withDensity fun y₁ ↦ ENNReal.ofReal (J₁ y₁)).prod
        (μ_𝒴.withDensity fun y₀ ↦ ENNReal.ofReal (J₀ y₀)) = μ_𝒴.prod μ_𝒴 := by
      rw [prod_withDensity hJ₁_meas.ennreal_ofReal hJ₀_meas.ennreal_ofReal, hone]
    have heq_symm : (⇑(pairDestandardizeEquiv g).symm : 𝒴 × 𝒴 → 𝒴 × 𝒴) =
        Prod.map (g⁻¹ • ·) (g • ·) := by
      ext p <;> simp
    rw [heq_symm]
    nth_rw 1 [← hprod]
    rw [← Measure.map_prod_map _ _ (measurable_const_smul g⁻¹) (measurable_const_smul g),
      hmap₁, hmap₀]
  have h := hsymm.symm (pairDestandardizeEquiv g).symm
  rw [MeasurableEquiv.symm_symm] at h
  exact h

/-- One-dimensional specialization on `ℝ × ℝ`: if `y₁ ↦ g⁻¹ • y₁` and `y₀ ↦ g • y₀` have
derivatives whose absolute values `J₁, J₀` satisfy `J₁ y₁ * J₀ y₀ = 1`, then
`(u₁, u₀) ↦ (g • u₁, g⁻¹ • u₀)` preserves Lebesgue measure `volume.prod volume`. -/
theorem measurePreserving_pairDestandardize_real {G : Type*} [Group G] [MulAction G ℝ]
    [MeasurableConstSMul G ℝ] (g : G) {d₁ d₀ J₁ J₀ : ℝ → ℝ}
    (hJ₁_pos : ∀ y₁, 0 < J₁ y₁)
    (hJ_prod : ∀ y₁ y₀, J₁ y₁ * J₀ y₀ = 1)
    (hd₁ : ∀ y₁, HasDerivAt (fun y : ℝ ↦ g⁻¹ • y) (d₁ y₁) y₁)
    (hd₀ : ∀ y₀, HasDerivAt (fun y : ℝ ↦ g • y) (d₀ y₀) y₀)
    (habs₁ : ∀ y₁, |d₁ y₁| = J₁ y₁) (habs₀ : ∀ y₀, |d₀ y₀| = J₀ y₀) :
    MeasurePreserving (fun u : ℝ × ℝ ↦ (g • u.1, g⁻¹ • u.2))
      (volume.prod volume) (volume.prod volume) := by
  have hmap₁ : (volume.withDensity fun y₁ ↦ ENNReal.ofReal (J₁ y₁)).map (g⁻¹ • ·) = volume := by
    have h := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (f := 1) MeasurableSet.univ
      (fun x _ ↦ (hd₁ x).hasDerivWithinAt) (MulAction.bijective g⁻¹).injective.injOn
    have himg : (fun y : ℝ ↦ g⁻¹ • y) '' Set.univ = Set.univ :=
      Set.image_univ.trans (MulAction.bijective g⁻¹).surjective.range_eq
    simp only [Measure.restrict_univ, Pi.one_apply, mul_one, himg, withDensity_one, habs₁] at h
    exact h
  have hmap₀ : (volume.withDensity fun y₀ ↦ ENNReal.ofReal (J₀ y₀)).map (g • ·) = volume := by
    have h := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (f := 1) MeasurableSet.univ
      (fun x _ ↦ (hd₀ x).hasDerivWithinAt) (MulAction.bijective g).injective.injOn
    have himg : (fun y : ℝ ↦ g • y) '' Set.univ = Set.univ :=
      Set.image_univ.trans (MulAction.bijective g).surjective.range_eq
    simp only [Measure.restrict_univ, Pi.one_apply, mul_one, himg, withDensity_one, habs₀] at h
    exact h
  exact measurePreserving_pairDestandardize_of_jacobianMap volume g hJ₁_pos hJ_prod hmap₁ hmap₀

/-- Finite-dimensional specialization on `E × E` (including `EuclideanSpace ℝ d`): if
`y₁ ↦ g⁻¹ • y₁` and `y₀ ↦ g • y₀` have Fréchet derivatives whose absolute determinants `J₁, J₀`
satisfy `J₁ y₁ * J₀ y₀ = 1`, then `(u₁, u₀) ↦ (g • u₁, g⁻¹ • u₀)` preserves `μ.prod μ` for any
additive Haar measure `μ`. -/
theorem measurePreserving_pairDestandardize_normedSpace {G E : Type*} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MulAction G E] [MeasurableConstSMul G E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (g : G)
    {D₁ D₀ : E → E →L[ℝ] E} {J₁ J₀ : E → ℝ}
    (hJ₁_pos : ∀ y₁, 0 < J₁ y₁)
    (hJ_prod : ∀ y₁ y₀, J₁ y₁ * J₀ y₀ = 1)
    (hD₁ : ∀ y₁, HasFDerivAt (fun y : E ↦ g⁻¹ • y) (D₁ y₁) y₁)
    (hD₀ : ∀ y₀, HasFDerivAt (fun y : E ↦ g • y) (D₀ y₀) y₀)
    (hdet₁ : ∀ y₁, |(D₁ y₁).det| = J₁ y₁) (hdet₀ : ∀ y₀, |(D₀ y₀).det| = J₀ y₀) :
    MeasurePreserving (fun u : E × E ↦ (g • u.1, g⁻¹ • u.2)) (μ.prod μ) (μ.prod μ) := by
  have hmap₁ : (μ.withDensity fun y₁ ↦ ENNReal.ofReal (J₁ y₁)).map (g⁻¹ • ·) = μ := by
    have h := map_withDensity_abs_det_fderiv_eq_addHaar (μ := μ)
      MeasurableSet.univ.nullMeasurableSet
      (fun x _ ↦ (hD₁ x).hasFDerivWithinAt) (MulAction.bijective g⁻¹).injective.injOn
    have himg : (fun y : E ↦ g⁻¹ • y) '' Set.univ = Set.univ :=
      Set.image_univ.trans (MulAction.bijective g⁻¹).surjective.range_eq
    simp only [Measure.restrict_univ, himg, hdet₁] at h
    exact h
  have hmap₀ : (μ.withDensity fun y₀ ↦ ENNReal.ofReal (J₀ y₀)).map (g • ·) = μ := by
    have h := map_withDensity_abs_det_fderiv_eq_addHaar (μ := μ)
      MeasurableSet.univ.nullMeasurableSet
      (fun x _ ↦ (hD₀ x).hasFDerivWithinAt) (MulAction.bijective g).injective.injOn
    have himg : (fun y : E ↦ g • y) '' Set.univ = Set.univ :=
      Set.image_univ.trans (MulAction.bijective g).surjective.range_eq
    simp only [Measure.restrict_univ, himg, hdet₀] at h
    exact h
  exact measurePreserving_pairDestandardize_of_jacobianMap μ g hJ₁_pos hJ_prod hmap₁ hmap₀

end PairMeasurePreserving

/-! ### Conditional-to-marginal likelihood symmetry and score antisymmetry -/

section ConditionalToMarginalAntisymmetry

/-- Assumed marginal pair likelihood
`L(ψ, lam; y₁, y₀) = ∫ f₁(y₁; g_ψ • γ) f₀(y₀; g_ψ⁻¹ • γ) d(ν_assumed lam)(γ)` for a group
transformation model under an assumed random-effects family `ν_assumed`. -/
noncomputable def assumedMarginalLik {G Ψ F Γ 𝒴 : Type*} [Group G] [MulAction G Γ]
    [MeasurableSpace Γ] (g : Ψ → G) (ν_assumed : F → Measure Γ) (f₁ f₀ : Γ → 𝒴 → ℝ)
    (ψ : Ψ) (lam : F) (y₁ y₀ : 𝒴) : ℝ :=
  marginalPairDensity (ν_assumed lam)
    (fun ψ' γ y ↦ f₁ (g ψ' • γ) y) (fun ψ' γ y ↦ f₀ ((g ψ')⁻¹ • γ) y) ψ y₁ y₀

/-- Definition lemma for `assumedMarginalLik`. -/
theorem assumedMarginalLik_def {G Ψ F Γ 𝒴 : Type*} [Group G] [MulAction G Γ]
    [MeasurableSpace Γ] (g : Ψ → G) (ν_assumed : F → Measure Γ) (f₁ f₀ : Γ → 𝒴 → ℝ)
    (ψ : Ψ) (lam : F) (y₁ y₀ : 𝒴) :
    assumedMarginalLik g ν_assumed f₁ f₀ ψ lam y₁ y₀ =
      ∫ γ, f₁ (g ψ • γ) y₁ * f₀ ((g ψ)⁻¹ • γ) y₀ ∂(ν_assumed lam) := by
  rfl

/-- Assumed marginal pair log-likelihood `ℓ(ψ, lam; (y₁, y₀)) = log L(ψ, lam; y₁, y₀)`. -/
noncomputable def assumedMarginalLogLik {G Ψ F Γ 𝒴 : Type*} [Group G] [MulAction G Γ]
    [MeasurableSpace Γ] (g : Ψ → G) (ν_assumed : F → Measure Γ) (f₁ f₀ : Γ → 𝒴 → ℝ)
    (ψ : Ψ) (lam : F) (p : 𝒴 × 𝒴) : ℝ :=
  Real.log (assumedMarginalLik g ν_assumed f₁ f₀ ψ lam p.1 p.2)

/-- Definition lemma for `assumedMarginalLogLik`. -/
theorem assumedMarginalLogLik_def {G Ψ F Γ 𝒴 : Type*} [Group G] [MulAction G Γ]
    [MeasurableSpace Γ] (g : Ψ → G) (ν_assumed : F → Measure Γ) (f₁ f₀ : Γ → 𝒴 → ℝ) :
    assumedMarginalLogLik g ν_assumed f₁ f₀ =
      fun ψ lam p ↦ Real.log (assumedMarginalLik g ν_assumed f₁ f₀ ψ lam p.1 p.2) := by
  rfl

@[simp]
theorem assumedMarginalLogLik_apply {G Ψ F Γ 𝒴 : Type*} [Group G] [MulAction G Γ]
    [MeasurableSpace Γ] (g : Ψ → G) (ν_assumed : F → Measure Γ) (f₁ f₀ : Γ → 𝒴 → ℝ)
    (ψ : Ψ) (lam : F) (p : 𝒴 × 𝒴) :
    assumedMarginalLogLik g ν_assumed f₁ f₀ ψ lam p =
      Real.log (assumedMarginalLik g ν_assumed f₁ f₀ ψ lam p.1 p.2) := by
  rfl

/-- Under a `ψ`-symmetric parametrization, the conditional pair density product evaluated at
`y₁ = g ψ • u₁`, `y₀ = (g ψ)⁻¹ • u₀` equals `fU γ u₁ * fU γ u₀`. -/
theorem condPairLik_standardized_eq {G Ψ Γ 𝒴 : Type*} [Group G] [MulAction G 𝒴] [MulAction G Γ]
    {g : Ψ → G} {f₁ f₀ fU : Γ → 𝒴 → ℝ} {J₁ J₀ : Ψ → 𝒴 → ℝ}
    (hsym : IsPsiSymmetricParam g f₁ f₀ fU J₁ J₀) (ψ : Ψ) (γ : Γ) (u₁ u₀ : 𝒴) :
    f₁ (g ψ • γ) (g ψ • u₁) * f₀ ((g ψ)⁻¹ • γ) ((g ψ)⁻¹ • u₀) = fU γ u₁ * fU γ u₀ := by
  rw [isPsiSymmetricParam_iff] at hsym
  rcases hsym with ⟨_, _, hJ_prod, hf₁, hf₀⟩
  rw [hf₁ ψ γ (g ψ • u₁), hf₀ ψ γ ((g ψ)⁻¹ • u₀), inv_smul_smul, smul_inv_smul]
  calc
    (fU γ u₁ * J₁ ψ (g ψ • u₁)) * (fU γ u₀ * J₀ ψ ((g ψ)⁻¹ • u₀))
        = (fU γ u₁ * fU γ u₀) * (J₁ ψ (g ψ • u₁) * J₀ ψ ((g ψ)⁻¹ • u₀)) := by ring
    _ = fU γ u₁ * fU γ u₀ := by rw [hJ_prod, mul_one]

/-- When `(f₁, f₀)` is `ψ`-symmetric with respect to `g : Ψ → G`, the assumed marginal likelihood
`assumedMarginalLik` is symmetric in standardized coordinates `(u₁, u₀)`. -/
theorem marginalLik_symmetric_of_isPsiSymmetricParam {G Ψ F Γ 𝒴 : Type*} [Group G]
    [MulAction G 𝒴] [MulAction G Γ] [MeasurableSpace Γ]
    {g : Ψ → G} (ν_assumed : F → Measure Γ) {f₁ f₀ fU : Γ → 𝒴 → ℝ} {J₁ J₀ : Ψ → 𝒴 → ℝ}
    (hsym : IsPsiSymmetricParam g f₁ f₀ fU J₁ J₀)
    (ψ : Ψ) (lam : F) (u₁ u₀ : 𝒴) :
    assumedMarginalLik g ν_assumed f₁ f₀ ψ lam (g ψ • u₁) ((g ψ)⁻¹ • u₀) =
      assumedMarginalLik g ν_assumed f₁ f₀ ψ lam (g ψ • u₀) ((g ψ)⁻¹ • u₁) := by
  rw [assumedMarginalLik_def, assumedMarginalLik_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun γ ↦ ?_)
  dsimp only
  rw [condPairLik_standardized_eq hsym ψ γ u₁ u₀, condPairLik_standardized_eq hsym ψ γ u₀ u₁,
    mul_comm]

/-- If a marginal likelihood `L` is symmetric and nonvanishing in standardized coordinates,
differentiable in `ψ`, and has an antisymmetric `ψ`-derivative, then the marginal log-likelihood
score `ψ ↦ deriv (Real.log ∘ L) ψ` satisfies `IsAntisymmetricScore`. -/
theorem logLikDeriv_antisym_of_marginalLikDeriv_antisym {G F 𝒴 : Type*} [Group G] [MulAction G 𝒴]
    {g : ℝ → G} {L : ℝ → F → 𝒴 → 𝒴 → ℝ}
    (hL_sym : ∀ ψ lam u₁ u₀,
      L ψ lam (g ψ • u₁) ((g ψ)⁻¹ • u₀) = L ψ lam (g ψ • u₀) ((g ψ)⁻¹ • u₁))
    (hL_ne : ∀ ψ lam u₁ u₀, L ψ lam (g ψ • u₁) ((g ψ)⁻¹ • u₀) ≠ 0)
    (hL_diff : ∀ ψ lam u₁ u₀,
      DifferentiableAt ℝ (fun ψ' ↦ L ψ' lam (g ψ • u₁) ((g ψ)⁻¹ • u₀)) ψ)
    (hL_deriv_antisym :
      IsAntisymmetricScore g (fun ψ lam y₁ y₀ ↦ deriv (fun ψ' ↦ L ψ' lam y₁ y₀) ψ)) :
    IsAntisymmetricScore g (fun ψ lam y₁ y₀ ↦ deriv (fun ψ' ↦ Real.log (L ψ' lam y₁ y₀)) ψ) := by
  rw [isAntisymmetricScore_iff] at hL_deriv_antisym ⊢
  intro ψ lam u₁ u₀
  rw [deriv.log (hL_diff ψ lam u₁ u₀) (hL_ne ψ lam u₁ u₀),
    deriv.log (hL_diff ψ lam u₀ u₁) (hL_ne ψ lam u₀ u₁),
    hL_deriv_antisym ψ lam u₁ u₀, hL_sym ψ lam u₁ u₀, neg_div]

/-- Under a `ψ`-symmetric parametrization with positive baseline density `fU`, if differentiation
under the `ν_assumed lam` integral holds for the marginal likelihood and the conditional score
`logLikDeriv g f₁ f₀` is antisymmetric, then the marginal likelihood derivative `∇_ψ L` satisfies
`IsAntisymmetricScore`. -/
theorem marginalLikDeriv_antisym_of_cond_antisym {G F Γ 𝒴 : Type*} [Group G]
    [MulAction G 𝒴] [MulAction G Γ] [MeasurableSpace Γ]
    {g : ℝ → G} {ν_assumed : F → Measure Γ} {f₁ f₀ fU : Γ → 𝒴 → ℝ} {J₁ J₀ : ℝ → 𝒴 → ℝ}
    (hsym : IsPsiSymmetricParam g f₁ f₀ fU J₁ J₀)
    (hfU_pos : ∀ γ u, 0 < fU γ u)
    (hcond_diff : ∀ ψ γ u₁ u₀, DifferentiableAt ℝ
      (fun ψ' ↦ f₁ (g ψ' • γ) (g ψ • u₁) * f₀ ((g ψ')⁻¹ • γ) ((g ψ)⁻¹ • u₀)) ψ)
    (hmarg_deriv : ∀ ψ lam u₁ u₀,
      deriv (fun ψ' ↦ assumedMarginalLik g ν_assumed f₁ f₀ ψ' lam (g ψ • u₁) ((g ψ)⁻¹ • u₀)) ψ =
        ∫ γ, deriv (fun ψ' ↦
          f₁ (g ψ' • γ) (g ψ • u₁) * f₀ ((g ψ')⁻¹ • γ) ((g ψ)⁻¹ • u₀)) ψ ∂(ν_assumed lam))
    (hcond_antisym : IsAntisymmetricScore g (logLikDeriv g f₁ f₀)) :
    IsAntisymmetricScore g (fun ψ lam y₁ y₀ ↦
      deriv (fun ψ' ↦ assumedMarginalLik g ν_assumed f₁ f₀ ψ' lam y₁ y₀) ψ) := by
  rw [isAntisymmetricScore_iff] at hcond_antisym ⊢
  intro ψ lam u₁ u₀
  rw [hmarg_deriv ψ lam u₁ u₀, hmarg_deriv ψ lam u₀ u₁]
  have hpoint : ∀ γ : Γ,
      deriv (fun ψ' ↦ f₁ (g ψ' • γ) (g ψ • u₁) * f₀ ((g ψ')⁻¹ • γ) ((g ψ)⁻¹ • u₀)) ψ =
        -deriv (fun ψ' ↦ f₁ (g ψ' • γ) (g ψ • u₀) * f₀ ((g ψ')⁻¹ • γ) ((g ψ)⁻¹ • u₁)) ψ := by
    intro γ
    have hL₁₂ : f₁ (g ψ • γ) (g ψ • u₁) * f₀ ((g ψ)⁻¹ • γ) ((g ψ)⁻¹ • u₀) =
        fU γ u₁ * fU γ u₀ := condPairLik_standardized_eq hsym ψ γ u₁ u₀
    have hL₂₁ : f₁ (g ψ • γ) (g ψ • u₀) * f₀ ((g ψ)⁻¹ • γ) ((g ψ)⁻¹ • u₁) =
        fU γ u₀ * fU γ u₁ := condPairLik_standardized_eq hsym ψ γ u₀ u₁
    have hne₁₂ : f₁ (g ψ • γ) (g ψ • u₁) * f₀ ((g ψ)⁻¹ • γ) ((g ψ)⁻¹ • u₀) ≠ 0 := by
      rw [hL₁₂]; exact (mul_pos (hfU_pos γ u₁) (hfU_pos γ u₀)).ne'
    have hne₂₁ : f₁ (g ψ • γ) (g ψ • u₀) * f₀ ((g ψ)⁻¹ • γ) ((g ψ)⁻¹ • u₁) ≠ 0 := by
      rw [hL₂₁]; exact (mul_pos (hfU_pos γ u₀) (hfU_pos γ u₁)).ne'
    have hlog₁₂ : logLikDeriv g f₁ f₀ ψ γ (g ψ • u₁) ((g ψ)⁻¹ • u₀) =
        deriv (fun ψ' ↦ f₁ (g ψ' • γ) (g ψ • u₁) * f₀ ((g ψ')⁻¹ • γ) ((g ψ)⁻¹ • u₀)) ψ /
          (fU γ u₁ * fU γ u₀) := by
      rw [logLikDeriv_def]
      simp_rw [logLik_def]
      rw [deriv.log (hcond_diff ψ γ u₁ u₀) hne₁₂, hL₁₂]
    have hlog₂₁ : logLikDeriv g f₁ f₀ ψ γ (g ψ • u₀) ((g ψ)⁻¹ • u₁) =
        deriv (fun ψ' ↦ f₁ (g ψ' • γ) (g ψ • u₀) * f₀ ((g ψ')⁻¹ • γ) ((g ψ)⁻¹ • u₁)) ψ /
          (fU γ u₀ * fU γ u₁) := by
      rw [logLikDeriv_def]
      simp_rw [logLik_def]
      rw [deriv.log (hcond_diff ψ γ u₀ u₁) hne₂₁, hL₂₁]
    have hanti := hcond_antisym ψ γ u₁ u₀
    rw [hlog₁₂, hlog₂₁] at hanti
    have hpos_prod : (fU γ u₁ * fU γ u₀) ≠ 0 := (mul_pos (hfU_pos γ u₁) (hfU_pos γ u₀)).ne'
    have hpos_prod' : (fU γ u₀ * fU γ u₁) ≠ 0 := by rw [mul_comm]; exact hpos_prod
    have hmul := congrArg (· * (fU γ u₁ * fU γ u₀)) hanti
    rw [div_mul_cancel₀ _ hpos_prod, mul_comm (fU γ u₁) (fU γ u₀), neg_mul,
      div_mul_cancel₀ _ hpos_prod'] at hmul
    exact hmul
  simp_rw [hpoint, integral_neg]

/-- Combined conditional-to-marginal propagation: if `(f₁, f₀)` is `ψ`-symmetric with positive
baseline density `fU`, each `ν_assumed lam` is nonzero with integrable baseline product,
differentiation under the integral holds for `assumedMarginalLik`, and the conditional score
`logLikDeriv g f₁ f₀` is antisymmetric, then the marginal log-likelihood score is
antisymmetric. -/
theorem assumedMarginalLogLik_antisym_of_cond_antisym {G F Γ 𝒴 : Type*} [Group G]
    [MulAction G 𝒴] [MulAction G Γ] [MeasurableSpace Γ]
    {g : ℝ → G} {ν_assumed : F → Measure Γ} [∀ lam, NeZero (ν_assumed lam)]
    {f₁ f₀ fU : Γ → 𝒴 → ℝ} {J₁ J₀ : ℝ → 𝒴 → ℝ}
    (hsym : IsPsiSymmetricParam g f₁ f₀ fU J₁ J₀)
    (hfU_pos : ∀ γ u, 0 < fU γ u)
    (hfU_int : ∀ lam u₁ u₀, Integrable (fun γ ↦ fU γ u₁ * fU γ u₀) (ν_assumed lam))
    (hcond_diff : ∀ ψ γ u₁ u₀, DifferentiableAt ℝ
      (fun ψ' ↦ f₁ (g ψ' • γ) (g ψ • u₁) * f₀ ((g ψ')⁻¹ • γ) ((g ψ)⁻¹ • u₀)) ψ)
    (hmarg_hasDeriv : ∀ ψ lam u₁ u₀,
      HasDerivAt (fun ψ' ↦ assumedMarginalLik g ν_assumed f₁ f₀ ψ' lam (g ψ • u₁) ((g ψ)⁻¹ • u₀))
        (∫ γ, deriv (fun ψ' ↦
          f₁ (g ψ' • γ) (g ψ • u₁) * f₀ ((g ψ')⁻¹ • γ) ((g ψ)⁻¹ • u₀)) ψ ∂(ν_assumed lam)) ψ)
    (hcond_antisym : IsAntisymmetricScore g (logLikDeriv g f₁ f₀)) :
    IsAntisymmetricScore g (fun ψ lam y₁ y₀ ↦
      deriv (fun ψ' ↦ Real.log (assumedMarginalLik g ν_assumed f₁ f₀ ψ' lam y₁ y₀)) ψ) := by
  have hL_pos : ∀ ψ lam u₁ u₀,
      0 < assumedMarginalLik g ν_assumed f₁ f₀ ψ lam (g ψ • u₁) ((g ψ)⁻¹ • u₀) := by
    intro ψ lam u₁ u₀
    rw [assumedMarginalLik_def]
    have heq : (fun γ ↦ f₁ (g ψ • γ) (g ψ • u₁) * f₀ ((g ψ)⁻¹ • γ) ((g ψ)⁻¹ • u₀)) =
        fun γ ↦ fU γ u₁ * fU γ u₀ :=
      funext fun γ ↦ condPairLik_standardized_eq hsym ψ γ u₁ u₀
    rw [heq]
    have hsupp : Function.support (fun γ ↦ fU γ u₁ * fU γ u₀) = Set.univ :=
      Set.eq_univ_of_forall fun γ ↦ (mul_pos (hfU_pos γ u₁) (hfU_pos γ u₀)).ne'
    exact (integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun γ ↦ (mul_pos (hfU_pos γ u₁) (hfU_pos γ u₀)).le)
      (hfU_int lam u₁ u₀)).mpr (by rw [hsupp]; exact Measure.measure_univ_pos.mpr (NeZero.ne _))
  exact logLikDeriv_antisym_of_marginalLikDeriv_antisym
    (marginalLik_symmetric_of_isPsiSymmetricParam ν_assumed hsym)
    (fun ψ lam u₁ u₀ ↦ (hL_pos ψ lam u₁ u₀).ne')
    (fun ψ lam u₁ u₀ ↦ (hmarg_hasDeriv ψ lam u₁ u₀).differentiableAt)
    (marginalLikDeriv_antisym_of_cond_antisym hsym hfU_pos hcond_diff
      (fun ψ lam u₁ u₀ ↦ (hmarg_hasDeriv ψ lam u₁ u₀).deriv) hcond_antisym)

end ConditionalToMarginalAntisymmetry

/-! ### Matched-pairs score unbiasedness, orthogonality, and consistency -/

section MatchedPairsConsistency

/-- Change of variables `y₁ = g ψ • u₁`, `y₀ = (g ψ)⁻¹ • u₀` transforming the conditional score
integral against `f₁(y₁; g_ψ γ) f₀(y₀; g_ψ⁻¹ γ)` into the standardized coordinates `(u₁, u₀)`. -/
theorem condScoreIntegral_eq_standardized {G Ψ Γ 𝒴 : Type*} [Group G]
    [MulAction G 𝒴] [MulAction G Γ] [MeasurableSpace 𝒴] [MeasurableConstSMul G 𝒴]
    (μ_𝒴 : Measure 𝒴) {g : Ψ → G} {f₁ f₀ fU : Γ → 𝒴 → ℝ} {J₁ J₀ : Ψ → 𝒴 → ℝ}
    (hsym : IsPsiSymmetricParam g f₁ f₀ fU J₁ J₀) {ψ : Ψ}
    (hmp : MeasurePreserving (fun u : 𝒴 × 𝒴 ↦ (g ψ • u.1, (g ψ)⁻¹ • u.2))
      (μ_𝒴.prod μ_𝒴) (μ_𝒴.prod μ_𝒴))
    (s : 𝒴 → 𝒴 → ℝ) (γ : Γ) :
    ∫ p : 𝒴 × 𝒴, s p.1 p.2 * (f₁ (g ψ • γ) p.1 * f₀ ((g ψ)⁻¹ • γ) p.2) ∂(μ_𝒴.prod μ_𝒴) =
      ∫ u : 𝒴 × 𝒴, s (g ψ • u.1) ((g ψ)⁻¹ • u.2) * (fU γ u.1 * fU γ u.2) ∂(μ_𝒴.prod μ_𝒴) := by
  have hmp' : MeasurePreserving (pairDestandardizeEquiv (g ψ)) (μ_𝒴.prod μ_𝒴) (μ_𝒴.prod μ_𝒴) :=
    hmp
  rw [← hmp'.integral_comp' (fun p : 𝒴 × 𝒴 ↦
    s p.1 p.2 * (f₁ (g ψ • γ) p.1 * f₀ ((g ψ)⁻¹ • γ) p.2))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  simp only [pairDestandardizeEquiv_apply, condPairLik_standardized_eq hsym ψ γ u.1 u.2]

/-- Conditional expectation of an antisymmetric score under a `ψ`-symmetric pair distribution
vanishes identically in the nuisance parameter `γ`. -/
theorem condScoreIntegral_eq_zero {G Ψ Γ 𝒴 : Type*} [Group G]
    [MulAction G 𝒴] [MulAction G Γ] [MeasurableSpace 𝒴] [MeasurableConstSMul G 𝒴]
    (μ_𝒴 : Measure 𝒴) [SFinite μ_𝒴] {g : Ψ → G} {f₁ f₀ fU : Γ → 𝒴 → ℝ} {J₁ J₀ : Ψ → 𝒴 → ℝ}
    (hsym : IsPsiSymmetricParam g f₁ f₀ fU J₁ J₀) {ψ : Ψ}
    (hmp : MeasurePreserving (fun u : 𝒴 × 𝒴 ↦ (g ψ • u.1, (g ψ)⁻¹ • u.2))
      (μ_𝒴.prod μ_𝒴) (μ_𝒴.prod μ_𝒴))
    {s : 𝒴 → 𝒴 → ℝ}
    (hs_antisym : ∀ u₁ u₀, s (g ψ • u₁) ((g ψ)⁻¹ • u₀) = -s (g ψ • u₀) ((g ψ)⁻¹ • u₁))
    {γ : Γ}
    (hint : Integrable
      (fun p : 𝒴 × 𝒴 ↦ s p.1 p.2 * (f₁ (g ψ • γ) p.1 * f₀ ((g ψ)⁻¹ • γ) p.2))
      (μ_𝒴.prod μ_𝒴)) :
    ∫ p : 𝒴 × 𝒴, s p.1 p.2 * (f₁ (g ψ • γ) p.1 * f₀ ((g ψ)⁻¹ • γ) p.2) ∂(μ_𝒴.prod μ_𝒴) = 0 := by
  rw [condScoreIntegral_eq_standardized μ_𝒴 hsym hmp s γ]
  have hmp' : MeasurePreserving (pairDestandardizeEquiv (g ψ)) (μ_𝒴.prod μ_𝒴) (μ_𝒴.prod μ_𝒴) :=
    hmp
  have hint_u : Integrable
      (fun u : 𝒴 × 𝒴 ↦ s (g ψ • u.1) ((g ψ)⁻¹ • u.2) * (fU γ u.1 * fU γ u.2))
      (μ_𝒴.prod μ_𝒴) := by
    have hcomp := (hmp'.integrable_comp_emb (pairDestandardizeEquiv (g ψ)).measurableEmbedding
      (g := fun p : 𝒴 × 𝒴 ↦ s p.1 p.2 * (f₁ (g ψ • γ) p.1 * f₀ ((g ψ)⁻¹ • γ) p.2))).mpr hint
    refine hcomp.congr (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    simp only [Function.comp_apply, pairDestandardizeEquiv_apply,
      condPairLik_standardized_eq hsym ψ γ u.1 u.2]
  exact integral_prod_antisym_mul_sym_eq_zero μ_𝒴 hs_antisym
    (fun u₁ u₀ ↦ mul_comm (fU γ u₁) (fU γ u₀)) hint_u

/-- Vanishing of the marginal pair score integral
`∫∫ dℓ(ψStar, lam; y₁, y₀) m(y₁, y₀) dy₁ dy₀ = 0` under arbitrary random-effects mixing `ν_true`
via Fubini interchange, unit-Jacobian standardization, and antisymmetric-by-symmetric
cancellation. -/
theorem marginalScoreIntegral_pair_eq_zero_of_antisym {G Ψ F Γ 𝒴 : Type*} [Group G]
    [MulAction G 𝒴] [MulAction G Γ] [MeasurableSpace Γ] [MeasurableSpace 𝒴]
    [MeasurableConstSMul G 𝒴]
    (μ_𝒴 : Measure 𝒴) [SFinite μ_𝒴] (ν_true : Measure Γ) [SFinite ν_true]
    {g : Ψ → G} {f₁ f₀ fU : Γ → 𝒴 → ℝ} {J₁ J₀ : Ψ → 𝒴 → ℝ}
    (hsym : IsPsiSymmetricParam g f₁ f₀ fU J₁ J₀) {ψStar : Ψ} {lam : F}
    (hmp : MeasurePreserving (fun u : 𝒴 × 𝒴 ↦ (g ψStar • u.1, (g ψStar)⁻¹ • u.2))
      (μ_𝒴.prod μ_𝒴) (μ_𝒴.prod μ_𝒴))
    {dℓ : Ψ → F → 𝒴 → 𝒴 → ℝ} (hantisym : IsAntisymmetricScore g dℓ)
    (hint : Integrable (fun q : (𝒴 × 𝒴) × Γ ↦
      dℓ ψStar lam q.1.1 q.1.2 * (f₁ (g ψStar • q.2) q.1.1 * f₀ ((g ψStar)⁻¹ • q.2) q.1.2))
      ((μ_𝒴.prod μ_𝒴).prod ν_true)) :
    ∫ p : 𝒴 × 𝒴, dℓ ψStar lam p.1 p.2 *
      marginalPairDensity ν_true
        (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar p.1 p.2
      ∂(μ_𝒴.prod μ_𝒴) = 0 := by
  have hpull : ∀ p : 𝒴 × 𝒴,
      dℓ ψStar lam p.1 p.2 * marginalPairDensity ν_true
          (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar p.1 p.2 =
        ∫ γ, dℓ ψStar lam p.1 p.2 *
          (f₁ (g ψStar • γ) p.1 * f₀ ((g ψStar)⁻¹ • γ) p.2) ∂ν_true := by
    intro p
    rw [marginalPairDensity_def, ← integral_const_mul]
  simp_rw [hpull]
  rw [integral_integral_swap hint]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hint.prod_left_ae] with γ hγ_int
  exact condScoreIntegral_eq_zero μ_𝒴 hsym hmp
    ((isAntisymmetricScore_iff g dℓ).mp hantisym ψStar lam) hγ_int

/-- Expected interest-parameter Fréchet score `expectedScorePsi` under the true marginal pair
measure vanishes at `ψStar` whenever every directional score satisfies `IsAntisymmetricScore`. -/
theorem expectedScorePsi_pair_eq_zero_of_antisym_general {G E F Γ 𝒴 : Type*} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MulAction G 𝒴] [MulAction G Γ] [MeasurableSpace Γ] [MeasurableSpace 𝒴]
    [MeasurableConstSMul G 𝒴]
    (μ_𝒴 : Measure 𝒴) [SFinite μ_𝒴] (ν_true : Measure Γ) [SFinite ν_true]
    {g : E → G} {f₁ f₀ fU : Γ → 𝒴 → ℝ} {J₁ J₀ : E → 𝒴 → ℝ}
    (hsym : IsPsiSymmetricParam g f₁ f₀ fU J₁ J₀)
    (hfU_nonneg : ∀ γ u, 0 ≤ fU γ u)
    {ℓ : E → F → (𝒴 × 𝒴) → ℝ} {ψStar : E} {lam : F}
    (hmp : MeasurePreserving (fun u : 𝒴 × 𝒴 ↦ (g ψStar • u.1, (g ψStar)⁻¹ • u.2))
      (μ_𝒴.prod μ_𝒴) (μ_𝒴.prod μ_𝒴))
    (hantisym : ∀ v : E, IsAntisymmetricScore g
      (fun ψ lam' y₁ y₀ ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' (y₁, y₀)) ψ v))
    (hf_meas : AEStronglyMeasurable (fun q : (𝒴 × 𝒴) × Γ ↦
      f₁ (g ψStar • q.2) q.1.1 * f₀ ((g ψStar)⁻¹ • q.2) q.1.2)
      ((μ_𝒴.prod μ_𝒴).prod ν_true))
    (hint : Integrable (fun q : (𝒴 × 𝒴) × Γ ↦
      (f₁ (g ψStar • q.2) q.1.1 * f₀ ((g ψStar)⁻¹ • q.2) q.1.2) •
        fderiv ℝ (fun ψ' ↦ ℓ ψ' lam q.1) ψStar)
      ((μ_𝒴.prod μ_𝒴).prod ν_true)) :
    expectedScorePsi
      (marginalPairMeasureOf μ_𝒴 ν_true
        (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar)
      ℓ ψStar lam = 0 := by
  let f₁_p : E → Γ → 𝒴 → ℝ := fun ψ γ y ↦ f₁ (g ψ • γ) y
  let f₀_p : E → Γ → 𝒴 → ℝ := fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y
  have hm_meas : AEMeasurable
      (fun p : 𝒴 × 𝒴 ↦ marginalPairDensity ν_true f₁_p f₀_p ψStar p.1 p.2) (μ_𝒴.prod μ_𝒴) :=
    hf_meas.integral_prod_right'.aemeasurable
  have hm_nonneg : ∀ p : 𝒴 × 𝒴, 0 ≤ marginalPairDensity ν_true f₁_p f₀_p ψStar p.1 p.2 := by
    intro p
    have hsym' := (isPsiSymmetricParam_iff g f₁ f₀ fU J₁ J₀).mp hsym
    refine marginalPairDensity_nonneg ν_true (fun γ ↦ ?_) (fun γ ↦ ?_)
    · dsimp only [f₁_p]
      rw [hsym'.2.2.2.1 ψStar γ p.1]
      exact mul_nonneg (hfU_nonneg γ _) (hsym'.1 ψStar p.1).le
    · dsimp only [f₀_p]
      rw [hsym'.2.2.2.2 ψStar γ p.2]
      exact mul_nonneg (hfU_nonneg γ _) (hsym'.2.1 ψStar p.2).le
  rw [expectedScorePsi_def, integral_marginalPairMeasureOf μ_𝒴 ν_true hm_meas
    (Filter.Eventually.of_forall hm_nonneg)]
  have hpull : ∀ p : 𝒴 × 𝒴,
      marginalPairDensity ν_true f₁_p f₀_p ψStar p.1 p.2 •
          fderiv ℝ (fun ψ' ↦ ℓ ψ' lam p) ψStar =
        ∫ γ, (f₁ (g ψStar • γ) p.1 * f₀ ((g ψStar)⁻¹ • γ) p.2) •
          fderiv ℝ (fun ψ' ↦ ℓ ψ' lam p) ψStar ∂ν_true := by
    intro p
    rw [marginalPairDensity_def, integral_smul_const]
  simp_rw [hpull]
  rw [integral_integral_swap hint]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hint.prod_left_ae] with γ hγ_int
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.integral_apply hγ_int v]
  simp only [Pi.zero_apply, zero_apply]
  have hv_int : Integrable (fun p : 𝒴 × 𝒴 ↦
      fderiv ℝ (fun ψ' ↦ ℓ ψ' lam (p.1, p.2)) ψStar v *
        (f₁ (g ψStar • γ) p.1 * f₀ ((g ψStar)⁻¹ • γ) p.2)) (μ_𝒴.prod μ_𝒴) := by
    have h := (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hγ_int
    refine h.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    simp [mul_comm]
  have hzero := condScoreIntegral_eq_zero μ_𝒴 hsym hmp
    (s := fun y₁ y₀ ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam (y₁, y₀)) ψStar v)
    ((isAntisymmetricScore_iff g _).mp (hantisym v) ψStar lam) hv_int
  simpa [mul_comm] using hzero

private lemma fderiv_real_eq_deriv_smul_one (φ : ℝ → ℝ) (ψ : ℝ) :
    fderiv ℝ φ ψ = deriv φ ψ • (1 : ℝ →L[ℝ] ℝ) := by
  apply ContinuousLinearMap.ext
  intro v
  change fderiv ℝ φ ψ v = deriv φ ψ * v
  have hv : v = v • (1 : ℝ) := by simp
  nth_rw 1 [hv]
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

section ScalarMatchedPairs

variable {G F Γ 𝒴 : Type*} [Group G] [MulAction G 𝒴] [MulAction G Γ]
variable [MeasurableSpace Γ] [MeasurableSpace 𝒴] [MeasurableConstSMul G 𝒴]

/-- Scalar-`ψ` expected score unbiasedness: under a `ψ`-symmetric parametrization with
unit-Jacobian pair action and antisymmetric log-likelihood derivative, `expectedScorePsi` vanishes
at `(ψStar, lam)`. -/
theorem expectedScorePsi_pair_eq_zero_of_antisym
    (μ_𝒴 : Measure 𝒴) [SFinite μ_𝒴] (ν_true : Measure Γ) [SFinite ν_true]
    {g : ℝ → G} {f₁ f₀ fU : Γ → 𝒴 → ℝ} {J₁ J₀ : ℝ → 𝒴 → ℝ}
    (hsym : IsPsiSymmetricParam g f₁ f₀ fU J₁ J₀)
    (hfU_nonneg : ∀ γ u, 0 ≤ fU γ u)
    {ℓ : ℝ → F → (𝒴 × 𝒴) → ℝ} {ψStar : ℝ} {lam : F}
    (hmp : MeasurePreserving (fun u : 𝒴 × 𝒴 ↦ (g ψStar • u.1, (g ψStar)⁻¹ • u.2))
      (μ_𝒴.prod μ_𝒴) (μ_𝒴.prod μ_𝒴))
    (hantisym : IsAntisymmetricScore g
      (fun ψ lam' y₁ y₀ ↦ deriv (fun ψ' ↦ ℓ ψ' lam' (y₁, y₀)) ψ))
    (hf_meas : AEStronglyMeasurable (fun q : (𝒴 × 𝒴) × Γ ↦
      f₁ (g ψStar • q.2) q.1.1 * f₀ ((g ψStar)⁻¹ • q.2) q.1.2)
      ((μ_𝒴.prod μ_𝒴).prod ν_true))
    (hint : Integrable (fun q : (𝒴 × 𝒴) × Γ ↦
      deriv (fun ψ' ↦ ℓ ψ' lam q.1) ψStar *
        (f₁ (g ψStar • q.2) q.1.1 * f₀ ((g ψStar)⁻¹ • q.2) q.1.2))
      ((μ_𝒴.prod μ_𝒴).prod ν_true)) :
    expectedScorePsi
      (marginalPairMeasureOf μ_𝒴 ν_true
        (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar)
      ℓ ψStar lam = 0 := by
  refine expectedScorePsi_pair_eq_zero_of_antisym_general μ_𝒴 ν_true hsym hfU_nonneg hmp
    (fun v ↦ ?_) hf_meas ?_
  · rw [isAntisymmetricScore_iff] at hantisym ⊢
    intro ψ lam' u₁ u₀
    rw [fderiv_real_eq_deriv_smul_one, fderiv_real_eq_deriv_smul_one]
    simp only [smul_apply, one_apply_eq_self, smul_eq_mul, hantisym ψ lam' u₁ u₀, neg_mul]
  · have hsmul := hint.smul_const (1 : ℝ →L[ℝ] ℝ)
    refine hsmul.congr (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [fderiv_real_eq_deriv_smul_one, smul_smul, mul_comm]

/-- Differentiating the vanishing expected `ψ`-score `expectedScorePsi μ ℓ ψStar lam = 0` with
respect to `lam` on an open nuisance set `Λ` yields local parameter `m`-orthogonality
`ψStar ⊥_m Λ`. -/
theorem isLocalMOrthogonalPsi_pair_of_antisym [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ_𝒴 : Measure 𝒴) [SFinite μ_𝒴] (ν_true : Measure Γ) [SFinite ν_true]
    {g : ℝ → G} {f₁ f₀ fU : Γ → 𝒴 → ℝ} {J₁ J₀ : ℝ → 𝒴 → ℝ}
    (hsym : IsPsiSymmetricParam g f₁ f₀ fU J₁ J₀)
    (hfU_nonneg : ∀ γ u, 0 ≤ fU γ u)
    {ℓ : ℝ → F → (𝒴 × 𝒴) → ℝ} {ψStar : ℝ} {Λ : Set F}
    (hΛ_open : IsOpen Λ)
    (hmp : MeasurePreserving (fun u : 𝒴 × 𝒴 ↦ (g ψStar • u.1, (g ψStar)⁻¹ • u.2))
      (μ_𝒴.prod μ_𝒴) (μ_𝒴.prod μ_𝒴))
    (hantisym : IsAntisymmetricScore g
      (fun ψ lam' y₁ y₀ ↦ deriv (fun ψ' ↦ ℓ ψ' lam' (y₁, y₀)) ψ))
    (hf_meas : AEStronglyMeasurable (fun q : (𝒴 × 𝒴) × Γ ↦
      f₁ (g ψStar • q.2) q.1.1 * f₀ ((g ψStar)⁻¹ • q.2) q.1.2)
      ((μ_𝒴.prod μ_𝒴).prod ν_true))
    (hint : ∀ lam ∈ Λ, Integrable (fun q : (𝒴 × 𝒴) × Γ ↦
      deriv (fun ψ' ↦ ℓ ψ' lam q.1) ψStar *
        (f₁ (g ψStar • q.2) q.1.1 * f₀ ((g ψStar)⁻¹ • q.2) q.1.2))
      ((μ_𝒴.prod μ_𝒴).prod ν_true))
    (hderiv_lam : ∀ lam ∈ Λ,
      HasFDerivAt
        (fun lam' ↦ expectedScorePsi
          (marginalPairMeasureOf μ_𝒴 ν_true
            (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar)
          ℓ ψStar lam')
        (expectedCrossDeriv
          (marginalPairMeasureOf μ_𝒴 ν_true
            (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar)
          ℓ ψStar lam) lam) :
    IsLocalMOrthogonalPsi
      (marginalPairMeasureOf μ_𝒴 ν_true
        (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar)
      ℓ ψStar Λ := by
  rw [isLocalMOrthogonalPsi_iff]
  intro lam hlam
  rw [isMOrthogonalAt_iff]
  have hev : (fun lam' ↦ expectedScorePsi
      (marginalPairMeasureOf μ_𝒴 ν_true
        (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar)
      ℓ ψStar lam') =ᶠ[𝓝 lam] fun _ ↦ (0 : ℝ →L[ℝ] ℝ) := by
    filter_upwards [hΛ_open.mem_nhds hlam] with lam' hlam'
    exact expectedScorePsi_pair_eq_zero_of_antisym μ_𝒴 ν_true hsym hfU_nonneg hmp hantisym
      hf_meas (hint lam' hlam')
  exact ((hderiv_lam lam hlam).congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const 0 lam)

/-- Matched-pairs consistency under arbitrary random-effects misspecification: if the conditional
pair distribution is parametrized `ψ`-symmetrically with unit-Jacobian pair action, the marginal
log-likelihood score is antisymmetric in standardized coordinates, and the expected log-likelihood
is strictly concave on `Ψ ×ˢ Λ`, then `ψStar ⊥_m Λ`, the expected `ψ`-score vanishes across `Λ`,
and any score limit `(ψ₀, lam₀)` satisfies `ψ₀ = ψStar`. -/
theorem propConsistencyPairs [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ_𝒴 : Measure 𝒴) [SFinite μ_𝒴] (ν_true : Measure Γ) [SFinite ν_true]
    {g : ℝ → G} {f₁ f₀ fU : Γ → 𝒴 → ℝ} {J₁ J₀ : ℝ → 𝒴 → ℝ}
    (hsym : IsPsiSymmetricParam g f₁ f₀ fU J₁ J₀)
    (hfU_nonneg : ∀ γ u, 0 ≤ fU γ u)
    {ℓ : ℝ → F → (𝒴 × 𝒴) → ℝ} {Ψ : Set ℝ} {Λ : Set F} {ψ₀ ψStar : ℝ} {lam₀ : F}
    (hΛ_open : IsOpen Λ)
    (hmp : MeasurePreserving (fun u : 𝒴 × 𝒴 ↦ (g ψStar • u.1, (g ψStar)⁻¹ • u.2))
      (μ_𝒴.prod μ_𝒴) (μ_𝒴.prod μ_𝒴))
    (hantisym : IsAntisymmetricScore g
      (fun ψ lam' y₁ y₀ ↦ deriv (fun ψ' ↦ ℓ ψ' lam' (y₁, y₀)) ψ))
    (hf_meas : AEStronglyMeasurable (fun q : (𝒴 × 𝒴) × Γ ↦
      f₁ (g ψStar • q.2) q.1.1 * f₀ ((g ψStar)⁻¹ • q.2) q.1.2)
      ((μ_𝒴.prod μ_𝒴).prod ν_true))
    (hint : ∀ lam ∈ Λ, Integrable (fun q : (𝒴 × 𝒴) × Γ ↦
      deriv (fun ψ' ↦ ℓ ψ' lam q.1) ψStar *
        (f₁ (g ψStar • q.2) q.1.1 * f₀ ((g ψStar)⁻¹ • q.2) q.1.2))
      ((μ_𝒴.prod μ_𝒴).prod ν_true))
    (hderiv_lam : ∀ lam ∈ Λ,
      HasFDerivAt
        (fun lam' ↦ expectedScorePsi
          (marginalPairMeasureOf μ_𝒴 ν_true
            (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar)
          ℓ ψStar lam')
        (expectedCrossDeriv
          (marginalPairMeasureOf μ_𝒴 ν_true
            (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar)
          ℓ ψStar lam) lam)
    (hstrict : StrictConcaveOn ℝ (Ψ ×ˢ Λ) (fun p : ℝ × F ↦
      ∫ y, ℓ p.1 p.2 y ∂(marginalPairMeasureOf μ_𝒴 ν_true
        (fun ψ γ y' ↦ f₁ (g ψ • γ) y') (fun ψ γ y' ↦ f₀ ((g ψ)⁻¹ • γ) y') ψStar)))
    (hlim : IsScoreLimit
      (marginalPairMeasureOf μ_𝒴 ν_true
        (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar)
      ℓ Ψ Λ ψ₀ lam₀)
    (hψStar : ψStar ∈ Ψ)
    (hderiv₀ : HasFDerivAt
      (fun ψ' ↦ ∫ y, ℓ ψ' lam₀ y ∂(marginalPairMeasureOf μ_𝒴 ν_true
        (fun ψ γ y' ↦ f₁ (g ψ • γ) y') (fun ψ γ y' ↦ f₀ ((g ψ)⁻¹ • γ) y') ψStar))
      (expectedScorePsi
        (marginalPairMeasureOf μ_𝒴 ν_true
          (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar)
        ℓ ψ₀ lam₀) ψ₀)
    (hderivStar : HasFDerivAt
      (fun ψ' ↦ ∫ y, ℓ ψ' lam₀ y ∂(marginalPairMeasureOf μ_𝒴 ν_true
        (fun ψ γ y' ↦ f₁ (g ψ • γ) y') (fun ψ γ y' ↦ f₀ ((g ψ)⁻¹ • γ) y') ψStar))
      (expectedScorePsi
        (marginalPairMeasureOf μ_𝒴 ν_true
          (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar)
        ℓ ψStar lam₀) ψStar) :
    let μ_pair := marginalPairMeasureOf μ_𝒴 ν_true
      (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar
    IsLocalMOrthogonalPsi μ_pair ℓ ψStar Λ ∧
      (∀ lam ∈ Λ, expectedScorePsi μ_pair ℓ ψStar lam = 0) ∧
      ψ₀ = ψStar := by
  have horth := isLocalMOrthogonalPsi_pair_of_antisym μ_𝒴 ν_true hsym hfU_nonneg hΛ_open hmp
    hantisym hf_meas hint hderiv_lam
  have hzero : ∀ lam ∈ Λ, expectedScorePsi
      (marginalPairMeasureOf μ_𝒴 ν_true
        (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar)
      ℓ ψStar lam = 0 :=
    fun lam hlam ↦ expectedScorePsi_pair_eq_zero_of_antisym μ_𝒴 ν_true hsym hfU_nonneg hmp
      hantisym hf_meas (hint lam hlam)
  have hlam₀ : lam₀ ∈ Λ := ((isScoreLimit_iff _ _ _ _ _ _).mp hlim).2.1
  have hcons := (propConsistency_part1 hstrict hlim hψStar hderiv₀ hderivStar).mpr
    (hzero lam₀ hlam₀)
  exact ⟨horth, hzero, hcons⟩

end ScalarMatchedPairs

/-- Real-line specialization of `propConsistencyPairs` on `marginalPairMeasure` over `ℝ × ℝ`,
deriving product-measure preservation directly from the one-dimensional coordinate derivatives
`|∂(g⁻¹ • y₁)/∂y₁| = J₁` and `|∂(g • y₀)/∂y₀| = J₀`. -/
theorem propConsistencyPairs_real {G F Γ : Type*} [Group G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MulAction G ℝ] [MulAction G Γ] [MeasurableSpace Γ] [MeasurableConstSMul G ℝ]
    (ν_true : Measure Γ) [SFinite ν_true]
    {g : ℝ → G} {f₁ f₀ fU : Γ → ℝ → ℝ} {J₁ J₀ : ℝ → ℝ → ℝ} {d₁ d₀ : ℝ → ℝ}
    (hsym : IsPsiSymmetricParam g f₁ f₀ fU J₁ J₀)
    (hfU_nonneg : ∀ γ u, 0 ≤ fU γ u)
    {ℓ : ℝ → F → (ℝ × ℝ) → ℝ} {Ψ : Set ℝ} {Λ : Set F} {ψ₀ ψStar : ℝ} {lam₀ : F}
    (hΛ_open : IsOpen Λ)
    (hd₁ : ∀ y₁, HasDerivAt (fun y : ℝ ↦ (g ψStar)⁻¹ • y) (d₁ y₁) y₁)
    (hd₀ : ∀ y₀, HasDerivAt (fun y : ℝ ↦ g ψStar • y) (d₀ y₀) y₀)
    (habs₁ : ∀ y₁, |d₁ y₁| = J₁ ψStar y₁) (habs₀ : ∀ y₀, |d₀ y₀| = J₀ ψStar y₀)
    (hantisym : IsAntisymmetricScore g
      (fun ψ lam' y₁ y₀ ↦ deriv (fun ψ' ↦ ℓ ψ' lam' (y₁, y₀)) ψ))
    (hf_meas : AEStronglyMeasurable (fun q : (ℝ × ℝ) × Γ ↦
      f₁ (g ψStar • q.2) q.1.1 * f₀ ((g ψStar)⁻¹ • q.2) q.1.2)
      ((volume.prod volume).prod ν_true))
    (hint : ∀ lam ∈ Λ, Integrable (fun q : (ℝ × ℝ) × Γ ↦
      deriv (fun ψ' ↦ ℓ ψ' lam q.1) ψStar *
        (f₁ (g ψStar • q.2) q.1.1 * f₀ ((g ψStar)⁻¹ • q.2) q.1.2))
      ((volume.prod volume).prod ν_true))
    (hderiv_lam : ∀ lam ∈ Λ,
      HasFDerivAt
        (fun lam' ↦ expectedScorePsi
          (marginalPairMeasure ν_true
            (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar)
          ℓ ψStar lam')
        (expectedCrossDeriv
          (marginalPairMeasure ν_true
            (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar)
          ℓ ψStar lam) lam)
    (hstrict : StrictConcaveOn ℝ (Ψ ×ˢ Λ) (fun p : ℝ × F ↦
      ∫ y, ℓ p.1 p.2 y ∂(marginalPairMeasure ν_true
        (fun ψ γ y' ↦ f₁ (g ψ • γ) y') (fun ψ γ y' ↦ f₀ ((g ψ)⁻¹ • γ) y') ψStar)))
    (hlim : IsScoreLimit
      (marginalPairMeasure ν_true
        (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar)
      ℓ Ψ Λ ψ₀ lam₀)
    (hψStar : ψStar ∈ Ψ)
    (hderiv₀ : HasFDerivAt
      (fun ψ' ↦ ∫ y, ℓ ψ' lam₀ y ∂(marginalPairMeasure ν_true
        (fun ψ γ y' ↦ f₁ (g ψ • γ) y') (fun ψ γ y' ↦ f₀ ((g ψ)⁻¹ • γ) y') ψStar))
      (expectedScorePsi
        (marginalPairMeasure ν_true
          (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar)
        ℓ ψ₀ lam₀) ψ₀)
    (hderivStar : HasFDerivAt
      (fun ψ' ↦ ∫ y, ℓ ψ' lam₀ y ∂(marginalPairMeasure ν_true
        (fun ψ γ y' ↦ f₁ (g ψ • γ) y') (fun ψ γ y' ↦ f₀ ((g ψ)⁻¹ • γ) y') ψStar))
      (expectedScorePsi
        (marginalPairMeasure ν_true
          (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar)
        ℓ ψStar lam₀) ψStar) :
    let μ_pair := marginalPairMeasure ν_true
      (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar
    IsLocalMOrthogonalPsi μ_pair ℓ ψStar Λ ∧
      (∀ lam ∈ Λ, expectedScorePsi μ_pair ℓ ψStar lam = 0) ∧
      ψ₀ = ψStar := by
  have hsym' := (isPsiSymmetricParam_iff g f₁ f₀ fU J₁ J₀).mp hsym
  have hmp := measurePreserving_pairDestandardize_real (g ψStar) (hsym'.1 ψStar)
    (hsym'.2.2.1 ψStar) hd₁ hd₀ habs₁ habs₀
  exact propConsistencyPairs volume ν_true hsym hfU_nonneg hΛ_open hmp hantisym hf_meas hint
    hderiv_lam hstrict hlim hψStar hderiv₀ hderivStar

/-- End-to-end matched-pairs consistency from conditional score antisymmetry on
`assumedMarginalLogLik`: combines `assumedMarginalLogLik_antisym_of_cond_antisym` with
`propConsistencyPairs` so conditional antisymmetry `IsAntisymmetricScore g (logLikDeriv g f₁ f₀)`
directly yields `ψStar ⊥_m Λ`, uniform score unbiasedness, and `ψ₀ = ψStar`. -/
theorem propConsistencyPairs_of_cond_antisym {G F Γ 𝒴 : Type*} [Group G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MulAction G 𝒴] [MulAction G Γ] [MeasurableSpace Γ] [MeasurableSpace 𝒴]
    [MeasurableConstSMul G 𝒴]
    (μ_𝒴 : Measure 𝒴) [SFinite μ_𝒴] (ν_true : Measure Γ) [SFinite ν_true]
    {ν_assumed : F → Measure Γ} [∀ lam, NeZero (ν_assumed lam)]
    {g : ℝ → G} {f₁ f₀ fU : Γ → 𝒴 → ℝ} {J₁ J₀ : ℝ → 𝒴 → ℝ}
    (hsym : IsPsiSymmetricParam g f₁ f₀ fU J₁ J₀)
    (hfU_pos : ∀ γ u, 0 < fU γ u)
    (hfU_int : ∀ lam u₁ u₀, Integrable (fun γ ↦ fU γ u₁ * fU γ u₀) (ν_assumed lam))
    (hcond_diff : ∀ ψ γ u₁ u₀, DifferentiableAt ℝ
      (fun ψ' ↦ f₁ (g ψ' • γ) (g ψ • u₁) * f₀ ((g ψ')⁻¹ • γ) ((g ψ)⁻¹ • u₀)) ψ)
    (hmarg_hasDeriv : ∀ ψ lam u₁ u₀,
      HasDerivAt (fun ψ' ↦ assumedMarginalLik g ν_assumed f₁ f₀ ψ' lam (g ψ • u₁) ((g ψ)⁻¹ • u₀))
        (∫ γ, deriv (fun ψ' ↦
          f₁ (g ψ' • γ) (g ψ • u₁) * f₀ ((g ψ')⁻¹ • γ) ((g ψ)⁻¹ • u₀)) ψ ∂(ν_assumed lam)) ψ)
    (hcond_antisym : IsAntisymmetricScore g (logLikDeriv g f₁ f₀))
    {Ψ : Set ℝ} {Λ : Set F} {ψ₀ ψStar : ℝ} {lam₀ : F}
    (hΛ_open : IsOpen Λ)
    (hmp : MeasurePreserving (fun u : 𝒴 × 𝒴 ↦ (g ψStar • u.1, (g ψStar)⁻¹ • u.2))
      (μ_𝒴.prod μ_𝒴) (μ_𝒴.prod μ_𝒴))
    (hf_meas : AEStronglyMeasurable (fun q : (𝒴 × 𝒴) × Γ ↦
      f₁ (g ψStar • q.2) q.1.1 * f₀ ((g ψStar)⁻¹ • q.2) q.1.2)
      ((μ_𝒴.prod μ_𝒴).prod ν_true))
    (hint : ∀ lam ∈ Λ, Integrable (fun q : (𝒴 × 𝒴) × Γ ↦
      deriv (fun ψ' ↦ assumedMarginalLogLik g ν_assumed f₁ f₀ ψ' lam q.1) ψStar *
        (f₁ (g ψStar • q.2) q.1.1 * f₀ ((g ψStar)⁻¹ • q.2) q.1.2))
      ((μ_𝒴.prod μ_𝒴).prod ν_true))
    (hderiv_lam : ∀ lam ∈ Λ,
      HasFDerivAt
        (fun lam' ↦ expectedScorePsi
          (marginalPairMeasureOf μ_𝒴 ν_true
            (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar)
          (assumedMarginalLogLik g ν_assumed f₁ f₀) ψStar lam')
        (expectedCrossDeriv
          (marginalPairMeasureOf μ_𝒴 ν_true
            (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar)
          (assumedMarginalLogLik g ν_assumed f₁ f₀) ψStar lam) lam)
    (hstrict : StrictConcaveOn ℝ (Ψ ×ˢ Λ) (fun p : ℝ × F ↦
      ∫ y, assumedMarginalLogLik g ν_assumed f₁ f₀ p.1 p.2 y ∂(marginalPairMeasureOf μ_𝒴 ν_true
        (fun ψ γ y' ↦ f₁ (g ψ • γ) y') (fun ψ γ y' ↦ f₀ ((g ψ)⁻¹ • γ) y') ψStar)))
    (hlim : IsScoreLimit
      (marginalPairMeasureOf μ_𝒴 ν_true
        (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar)
      (assumedMarginalLogLik g ν_assumed f₁ f₀) Ψ Λ ψ₀ lam₀)
    (hψStar : ψStar ∈ Ψ)
    (hderiv₀ : HasFDerivAt
      (fun ψ' ↦ ∫ y, assumedMarginalLogLik g ν_assumed f₁ f₀ ψ' lam₀ y
        ∂(marginalPairMeasureOf μ_𝒴 ν_true
          (fun ψ γ y' ↦ f₁ (g ψ • γ) y') (fun ψ γ y' ↦ f₀ ((g ψ)⁻¹ • γ) y') ψStar))
      (expectedScorePsi
        (marginalPairMeasureOf μ_𝒴 ν_true
          (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar)
        (assumedMarginalLogLik g ν_assumed f₁ f₀) ψ₀ lam₀) ψ₀)
    (hderivStar : HasFDerivAt
      (fun ψ' ↦ ∫ y, assumedMarginalLogLik g ν_assumed f₁ f₀ ψ' lam₀ y
        ∂(marginalPairMeasureOf μ_𝒴 ν_true
          (fun ψ γ y' ↦ f₁ (g ψ • γ) y') (fun ψ γ y' ↦ f₀ ((g ψ)⁻¹ • γ) y') ψStar))
      (expectedScorePsi
        (marginalPairMeasureOf μ_𝒴 ν_true
          (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar)
        (assumedMarginalLogLik g ν_assumed f₁ f₀) ψStar lam₀) ψStar) :
    let μ_pair := marginalPairMeasureOf μ_𝒴 ν_true
      (fun ψ γ y ↦ f₁ (g ψ • γ) y) (fun ψ γ y ↦ f₀ ((g ψ)⁻¹ • γ) y) ψStar
    let ℓ := assumedMarginalLogLik g ν_assumed f₁ f₀
    IsLocalMOrthogonalPsi μ_pair ℓ ψStar Λ ∧
      (∀ lam ∈ Λ, expectedScorePsi μ_pair ℓ ψStar lam = 0) ∧
      ψ₀ = ψStar := by
  have hantisym : IsAntisymmetricScore g (fun ψ lam' y₁ y₀ ↦
      deriv (fun ψ' ↦ assumedMarginalLogLik g ν_assumed f₁ f₀ ψ' lam' (y₁, y₀)) ψ) :=
    assumedMarginalLogLik_antisym_of_cond_antisym hsym hfU_pos hfU_int hcond_diff hmarg_hasDeriv
      hcond_antisym
  exact propConsistencyPairs μ_𝒴 ν_true hsym (fun γ u ↦ (hfU_pos γ u).le) hΛ_open hmp hantisym
    hf_meas hint hderiv_lam hstrict hlim hψStar hderiv₀ hderivStar

end MatchedPairsConsistency

/-! ### Unbalanced two-group rescaling and consistency -/

section TwoGroupRescaling

/-- When `T₁ = h₁ • S₁` and `T₀ = h₀ • S₀` with `h₁, h₀ ∈ G` independent of `(ψ, γ)` and
Jacobian factors `Jh₁, Jh₀`, the conditional likelihood derivative scales by `Jh₁ s₁ * Jh₀ s₀`. -/
theorem rescaledPairLikDeriv_eq {G Γ 𝒴 : Type*} [Group G] [MulAction G 𝒴]
    {h₁ h₀ : G} {fS₁ fS₀ fT₁ fT₀ : ℝ → Γ → 𝒴 → ℝ} {Jh₁ Jh₀ : 𝒴 → ℝ}
    (hfS₁ : ∀ ψ γ s₁, fS₁ ψ γ s₁ = Jh₁ s₁ * fT₁ ψ γ (h₁ • s₁))
    (hfS₀ : ∀ ψ γ s₀, fS₀ ψ γ s₀ = Jh₀ s₀ * fT₀ ψ γ (h₀ • s₀))
    (ψ : ℝ) (γ : Γ) (s₁ s₀ : 𝒴) :
    deriv (fun ψ' ↦ fS₁ ψ' γ s₁ * fS₀ ψ' γ s₀) ψ =
      (Jh₁ s₁ * Jh₀ s₀) * deriv (fun ψ' ↦ fT₁ ψ' γ (h₁ • s₁) * fT₀ ψ' γ (h₀ • s₀)) ψ := by
  have hfun : (fun ψ' ↦ fS₁ ψ' γ s₁ * fS₀ ψ' γ s₀) =
      fun ψ' ↦ (Jh₁ s₁ * Jh₀ s₀) * (fT₁ ψ' γ (h₁ • s₁) * fT₀ ψ' γ (h₀ • s₀)) := by
    ext ψ'
    rw [hfS₁, hfS₀]
    ring
  rw [hfun, deriv_const_mul_field]

/-- Under group rescaling `t₁ = h₁ • s₁`, `t₀ = h₀ • s₀` with positive `(ψ, γ)`-independent
Jacobians `Jh₁, Jh₀`, the assumed marginal log-likelihoods of `(S₁, S₀)` and `(T₁, T₀)` differ
by `log (Jh₁ s₁ * Jh₀ s₀)` and therefore have identical `ψ`-Fréchet derivatives. -/
theorem rescaledMarginalLogLik_fderiv_eq {G E F Γ 𝒴 : Type*} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MulAction G 𝒴] [MeasurableSpace Γ]
    {h₁ h₀ : G} (ν_assumed : F → Measure Γ)
    {fS₁ fS₀ fT₁ fT₀ : E → Γ → 𝒴 → ℝ} {Jh₁ Jh₀ : 𝒴 → ℝ}
    (hJh₁_pos : ∀ s₁, 0 < Jh₁ s₁) (hJh₀_pos : ∀ s₀, 0 < Jh₀ s₀)
    (hfS₁ : ∀ ψ γ s₁, fS₁ ψ γ s₁ = Jh₁ s₁ * fT₁ ψ γ (h₁ • s₁))
    (hfS₀ : ∀ ψ γ s₀, fS₀ ψ γ s₀ = Jh₀ s₀ * fT₀ ψ γ (h₀ • s₀))
    {ψ : E} {lam : F} {s₁ s₀ : 𝒴}
    (hLT_ne : ∀ᶠ ψ' in 𝓝 ψ,
      marginalPairDensity (ν_assumed lam) fT₁ fT₀ ψ' (h₁ • s₁) (h₀ • s₀) ≠ 0) :
    fderiv ℝ (fun ψ' ↦
      Real.log (marginalPairDensity (ν_assumed lam) fS₁ fS₀ ψ' s₁ s₀)) ψ =
    fderiv ℝ (fun ψ' ↦
      Real.log (marginalPairDensity (ν_assumed lam) fT₁ fT₀ ψ' (h₁ • s₁) (h₀ • s₀))) ψ := by
  have hJ_ne : Jh₁ s₁ * Jh₀ s₀ ≠ 0 := (mul_pos (hJh₁_pos s₁) (hJh₀_pos s₀)).ne'
  have hev : (fun ψ' ↦ Real.log (marginalPairDensity (ν_assumed lam) fS₁ fS₀ ψ' s₁ s₀)) =ᶠ[𝓝 ψ]
      fun ψ' ↦ Real.log (marginalPairDensity (ν_assumed lam) fT₁ fT₀ ψ' (h₁ • s₁) (h₀ • s₀)) +
        Real.log (Jh₁ s₁ * Jh₀ s₀) := by
    filter_upwards [hLT_ne] with ψ' hne
    have hm : marginalPairDensity (ν_assumed lam) fS₁ fS₀ ψ' s₁ s₀ =
        (Jh₁ s₁ * Jh₀ s₀) *
          marginalPairDensity (ν_assumed lam) fT₁ fT₀ ψ' (h₁ • s₁) (h₀ • s₀) := by
      rw [marginalPairDensity_def, marginalPairDensity_def, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun γ ↦ ?_)
      dsimp only
      rw [hfS₁, hfS₀]
      ring
    rw [hm, Real.log_mul hJ_ne hne, add_comm]
  rw [hev.fderiv_eq, fderiv_add_const]

/-- Change of variables `t₁ = h₁ • s₁`, `t₀ = h₀ • s₀` reducing the unbalanced conditional score
integral over `(s₁, s₀)` to the rescaled conditional score integral over `(t₁, t₀)`. -/
theorem condScoreIntegral_unbalanced_eq_rescaled {G Ψ Γ 𝒴 : Type*} [Group G] [MulAction G 𝒴]
    [MeasurableSpace 𝒴] [MeasurableConstSMul G 𝒴]
    (μ_𝒴 : Measure 𝒴) [SFinite μ_𝒴] {h₁ h₀ : G}
    {fS₁ fS₀ fT₁ fT₀ : Ψ → Γ → 𝒴 → ℝ} {Jh₁ Jh₀ : 𝒴 → ℝ} {ψ : Ψ}
    (hJh₁_pos : ∀ s₁, 0 ≤ Jh₁ s₁) (hJh₀_pos : ∀ s₀, 0 ≤ Jh₀ s₀)
    (hJh₁_meas : Measurable Jh₁) (hJh₀_meas : Measurable Jh₀)
    (hmap₁ : (μ_𝒴.withDensity fun s₁ ↦ ENNReal.ofReal (Jh₁ s₁)).map (h₁ • ·) = μ_𝒴)
    (hmap₀ : (μ_𝒴.withDensity fun s₀ ↦ ENNReal.ofReal (Jh₀ s₀)).map (h₀ • ·) = μ_𝒴)
    (hfS₁ : ∀ γ s₁, fS₁ ψ γ s₁ = Jh₁ s₁ * fT₁ ψ γ (h₁ • s₁))
    (hfS₀ : ∀ γ s₀, fS₀ ψ γ s₀ = Jh₀ s₀ * fT₀ ψ γ (h₀ • s₀))
    {dℓS dℓT : 𝒴 → 𝒴 → ℝ} (hdℓ : ∀ s₁ s₀, dℓS s₁ s₀ = dℓT (h₁ • s₁) (h₀ • s₀))
    (γ : Γ) :
    ∫ s : 𝒴 × 𝒴, dℓS s.1 s.2 * (fS₁ ψ γ s.1 * fS₀ ψ γ s.2) ∂(μ_𝒴.prod μ_𝒴) =
      ∫ t : 𝒴 × 𝒴, dℓT t.1 t.2 * (fT₁ ψ γ t.1 * fT₀ ψ γ t.2) ∂(μ_𝒴.prod μ_𝒴) := by
  let e : (𝒴 × 𝒴) ≃ᵐ (𝒴 × 𝒴) := (MeasurableEquiv.smul h₁).prodCongr (MeasurableEquiv.smul h₀)
  have hjac_meas : Measurable (fun s : 𝒴 × 𝒴 ↦ Jh₁ s.1 * Jh₀ s.2) :=
    (hJh₁_meas.comp measurable_fst).mul (hJh₀_meas.comp measurable_snd)
  have he_coe : (⇑e : 𝒴 × 𝒴 → 𝒴 × 𝒴) = Prod.map (h₁ • ·) (h₀ • ·) := by ext p <;> rfl
  have hmap_prod :
      ((μ_𝒴.prod μ_𝒴).withDensity
        fun s : 𝒴 × 𝒴 ↦ ENNReal.ofReal (Jh₁ s.1 * Jh₀ s.2)).map e = μ_𝒴.prod μ_𝒴 := by
    have hofReal : (fun s : 𝒴 × 𝒴 ↦ ENNReal.ofReal (Jh₁ s.1 * Jh₀ s.2)) =
        fun s : 𝒴 × 𝒴 ↦ ENNReal.ofReal (Jh₁ s.1) * ENNReal.ofReal (Jh₀ s.2) :=
      funext fun s ↦ ENNReal.ofReal_mul (hJh₁_pos s.1)
    rw [hofReal, ← prod_withDensity hJh₁_meas.ennreal_ofReal hJh₀_meas.ennreal_ofReal, he_coe,
      ← Measure.map_prod_map _ _ (measurable_const_smul h₁) (measurable_const_smul h₀),
      hmap₁, hmap₀]
  nth_rw 2 [← hmap_prod]
  rw [integral_map_equiv e]
  rw [integral_withDensity_eq_integral_toReal_smul hjac_meas.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  have hJ_nonneg : 0 ≤ Jh₁ s.1 * Jh₀ s.2 := mul_nonneg (hJh₁_pos s.1) (hJh₀_pos s.2)
  dsimp only
  rw [ENNReal.toReal_ofReal hJ_nonneg, smul_eq_mul, he_coe, Prod.map_fst, Prod.map_snd,
    hdℓ, hfS₁, hfS₀]
  ring

/-- Pushing forward the true marginal pair measure of `(S₁, S₀)` along
`(s₁, s₀) ↦ (h₁ • s₁, h₀ • s₀)` yields the true marginal pair measure of `(T₁, T₀)`. -/
theorem marginalPairMeasureOf_map_rescaled {G Ψ Γ 𝒴 : Type*} [Group G] [MulAction G 𝒴]
    [MeasurableSpace Γ] [MeasurableSpace 𝒴] [MeasurableConstSMul G 𝒴]
    (μ_𝒴 : Measure 𝒴) [SFinite μ_𝒴] (ν_true : Measure Γ)
    {h₁ h₀ : G} {fS₁ fS₀ fT₁ fT₀ : Ψ → Γ → 𝒴 → ℝ} {Jh₁ Jh₀ : 𝒴 → ℝ} {ψStar : Ψ}
    (hJh₁_pos : ∀ s₁, 0 ≤ Jh₁ s₁) (hJh₀_pos : ∀ s₀, 0 ≤ Jh₀ s₀)
    (hJh₁_meas : Measurable Jh₁) (hJh₀_meas : Measurable Jh₀)
    (hmap₁ : (μ_𝒴.withDensity fun s₁ ↦ ENNReal.ofReal (Jh₁ s₁)).map (h₁ • ·) = μ_𝒴)
    (hmap₀ : (μ_𝒴.withDensity fun s₀ ↦ ENNReal.ofReal (Jh₀ s₀)).map (h₀ • ·) = μ_𝒴)
    (hfS₁ : ∀ γ s₁, fS₁ ψStar γ s₁ = Jh₁ s₁ * fT₁ ψStar γ (h₁ • s₁))
    (hfS₀ : ∀ γ s₀, fS₀ ψStar γ s₀ = Jh₀ s₀ * fT₀ ψStar γ (h₀ • s₀))
    (hmT_meas : Measurable
      (fun t : 𝒴 × 𝒴 ↦ marginalPairDensity ν_true fT₁ fT₀ ψStar t.1 t.2)) :
    (marginalPairMeasureOf μ_𝒴 ν_true fS₁ fS₀ ψStar).map (Prod.map (h₁ • ·) (h₀ • ·)) =
      marginalPairMeasureOf μ_𝒴 ν_true fT₁ fT₀ ψStar := by
  rw [marginalPairMeasureOf_def, marginalPairMeasureOf_def]
  have hjac_meas : Measurable (fun s : 𝒴 × 𝒴 ↦ ENNReal.ofReal (Jh₁ s.1 * Jh₀ s.2)) :=
    ((hJh₁_meas.comp measurable_fst).mul (hJh₀_meas.comp measurable_snd)).ennreal_ofReal
  have hmap_prod :
      ((μ_𝒴.prod μ_𝒴).withDensity
        fun s : 𝒴 × 𝒴 ↦ ENNReal.ofReal (Jh₁ s.1 * Jh₀ s.2)).map
        (Prod.map (h₁ • ·) (h₀ • ·)) = μ_𝒴.prod μ_𝒴 := by
    have hofReal : (fun s : 𝒴 × 𝒴 ↦ ENNReal.ofReal (Jh₁ s.1 * Jh₀ s.2)) =
        fun s : 𝒴 × 𝒴 ↦ ENNReal.ofReal (Jh₁ s.1) * ENNReal.ofReal (Jh₀ s.2) :=
      funext fun s ↦ ENNReal.ofReal_mul (hJh₁_pos s.1)
    rw [hofReal, ← prod_withDensity hJh₁_meas.ennreal_ofReal hJh₀_meas.ennreal_ofReal,
      ← Measure.map_prod_map _ _ (measurable_const_smul h₁) (measurable_const_smul h₀),
      hmap₁, hmap₀]
  refine Measure.map_withDensity_eq_withDensity
    ((measurable_const_smul h₁).prodMap (measurable_const_smul h₀))
    hjac_meas hmT_meas.ennreal_ofReal hmap_prod ?_
  refine Filter.Eventually.of_forall fun s ↦ ?_
  have hm_eq : marginalPairDensity ν_true fS₁ fS₀ ψStar s.1 s.2 =
      (Jh₁ s.1 * Jh₀ s.2) * marginalPairDensity ν_true fT₁ fT₀ ψStar (h₁ • s.1) (h₀ • s.2) := by
    rw [marginalPairDensity_def, marginalPairDensity_def, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun γ ↦ ?_)
    dsimp only
    rw [hfS₁, hfS₀]
    ring
  rw [hm_eq, ENNReal.ofReal_mul (mul_nonneg (hJh₁_pos s.1) (hJh₀_pos s.2))]
  rfl

/-- Unbalanced two-group score unbiasedness: if rescaling `T₁ = h₁ • S₁` and `T₀ = h₀ • S₀` by
`(ψ, γ)`-independent group elements `h₁, h₀ ∈ G` yields a `ψ`-symmetric joint density with
antisymmetric log-likelihood score, then `expectedScorePsi` for `(S₁, S₀)` vanishes at
`(ψStar, lam)`. -/
theorem eqSuffLik2 {G F Γ 𝒴 : Type*} [Group G]
    [MulAction G 𝒴] [MulAction G Γ] [MeasurableSpace Γ] [MeasurableSpace 𝒴]
    [MeasurableConstSMul G 𝒴]
    (μ_𝒴 : Measure 𝒴) [SFinite μ_𝒴] (ν_true : Measure Γ) [SFinite ν_true]
    {h₁ h₀ : G} {g : ℝ → G} {fS₁ fS₀ : ℝ → Γ → 𝒴 → ℝ} {fT₁ fT₀ fU : Γ → 𝒴 → ℝ}
    {Jh₁ Jh₀ : 𝒴 → ℝ} {J₁ J₀ : ℝ → 𝒴 → ℝ}
    (hJh₁_pos : ∀ s₁, 0 ≤ Jh₁ s₁) (hJh₀_pos : ∀ s₀, 0 ≤ Jh₀ s₀)
    (hJh₁_meas : Measurable Jh₁) (hJh₀_meas : Measurable Jh₀)
    (hmap₁ : (μ_𝒴.withDensity fun s₁ ↦ ENNReal.ofReal (Jh₁ s₁)).map (h₁ • ·) = μ_𝒴)
    (hmap₀ : (μ_𝒴.withDensity fun s₀ ↦ ENNReal.ofReal (Jh₀ s₀)).map (h₀ • ·) = μ_𝒴)
    {ψStar : ℝ} {lam : F}
    (hfS₁ : ∀ γ s₁, fS₁ ψStar γ s₁ = Jh₁ s₁ * fT₁ (g ψStar • γ) (h₁ • s₁))
    (hfS₀ : ∀ γ s₀, fS₀ ψStar γ s₀ = Jh₀ s₀ * fT₀ ((g ψStar)⁻¹ • γ) (h₀ • s₀))
    (hsymT : IsPsiSymmetricParam g fT₁ fT₀ fU J₁ J₀)
    (hfU_nonneg : ∀ γ u, 0 ≤ fU γ u)
    (hmpT : MeasurePreserving (fun u : 𝒴 × 𝒴 ↦ (g ψStar • u.1, (g ψStar)⁻¹ • u.2))
      (μ_𝒴.prod μ_𝒴) (μ_𝒴.prod μ_𝒴))
    {ℓS ℓT : ℝ → F → (𝒴 × 𝒴) → ℝ}
    (hscore_eq : ∀ s : 𝒴 × 𝒴,
      fderiv ℝ (fun ψ' ↦ ℓS ψ' lam s) ψStar =
        fderiv ℝ (fun ψ' ↦ ℓT ψ' lam (h₁ • s.1, h₀ • s.2)) ψStar)
    (hantisymT : IsAntisymmetricScore g
      (fun ψ lam' t₁ t₀ ↦ deriv (fun ψ' ↦ ℓT ψ' lam' (t₁, t₀)) ψ))
    (hfT_meas : StronglyMeasurable (fun q : (𝒴 × 𝒴) × Γ ↦
      fT₁ (g ψStar • q.2) q.1.1 * fT₀ ((g ψStar)⁻¹ • q.2) q.1.2))
    (hintT : Integrable (fun q : (𝒴 × 𝒴) × Γ ↦
      deriv (fun ψ' ↦ ℓT ψ' lam q.1) ψStar *
        (fT₁ (g ψStar • q.2) q.1.1 * fT₀ ((g ψStar)⁻¹ • q.2) q.1.2))
      ((μ_𝒴.prod μ_𝒴).prod ν_true)) :
    expectedScorePsi (marginalPairMeasureOf μ_𝒴 ν_true fS₁ fS₀ ψStar) ℓS ψStar lam = 0 := by
  let e_h : (𝒴 × 𝒴) ≃ᵐ (𝒴 × 𝒴) := (MeasurableEquiv.smul h₁).prodCongr (MeasurableEquiv.smul h₀)
  have he_coe : (⇑e_h : 𝒴 × 𝒴 → 𝒴 × 𝒴) = Prod.map (h₁ • ·) (h₀ • ·) := by ext p <;> rfl
  have hmT_meas : Measurable (fun t : 𝒴 × 𝒴 ↦
      marginalPairDensity ν_true
        (fun ψ γ y ↦ fT₁ (g ψ • γ) y) (fun ψ γ y ↦ fT₀ ((g ψ)⁻¹ • γ) y) ψStar t.1 t.2) :=
    hfT_meas.integral_prod_right'.measurable
  have hmap_μ : (marginalPairMeasureOf μ_𝒴 ν_true fS₁ fS₀ ψStar).map e_h =
      marginalPairMeasureOf μ_𝒴 ν_true
        (fun ψ γ y ↦ fT₁ (g ψ • γ) y) (fun ψ γ y ↦ fT₀ ((g ψ)⁻¹ • γ) y) ψStar := by
    rw [he_coe]
    exact marginalPairMeasureOf_map_rescaled μ_𝒴 ν_true hJh₁_pos hJh₀_pos hJh₁_meas hJh₀_meas
      hmap₁ hmap₀ hfS₁ hfS₀ hmT_meas
  have hzeroT := expectedScorePsi_pair_eq_zero_of_antisym μ_𝒴 ν_true hsymT hfU_nonneg hmpT
    hantisymT hfT_meas.aestronglyMeasurable hintT
  rw [expectedScorePsi_def] at hzeroT ⊢
  rw [← hmap_μ, integral_map_equiv e_h] at hzeroT
  refine Eq.trans ?_ hzeroT
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  exact hscore_eq s

/-- Concrete assumed-log-likelihood version of `eqSuffLik2`: derives the `ψ`-score invariance
under `t₁ = h₁ • s₁`, `t₀ = h₀ • s₀` automatically from `rescaledMarginalLogLik_fderiv_eq`. -/
theorem eqSuffLik2_assumedLogLik {G F Γ 𝒴 : Type*} [Group G]
    [MulAction G 𝒴] [MulAction G Γ] [MeasurableSpace Γ] [MeasurableSpace 𝒴]
    [MeasurableConstSMul G 𝒴]
    (μ_𝒴 : Measure 𝒴) [SFinite μ_𝒴] (ν_true : Measure Γ) [SFinite ν_true]
    (ν_assumed : F → Measure Γ)
    {h₁ h₀ : G} {g : ℝ → G} {fS₁ fS₀ : ℝ → Γ → 𝒴 → ℝ} {fT₁ fT₀ fU : Γ → 𝒴 → ℝ}
    {Jh₁ Jh₀ : 𝒴 → ℝ} {J₁ J₀ : ℝ → 𝒴 → ℝ}
    (hJh₁_pos : ∀ s₁, 0 < Jh₁ s₁) (hJh₀_pos : ∀ s₀, 0 < Jh₀ s₀)
    (hJh₁_meas : Measurable Jh₁) (hJh₀_meas : Measurable Jh₀)
    (hmap₁ : (μ_𝒴.withDensity fun s₁ ↦ ENNReal.ofReal (Jh₁ s₁)).map (h₁ • ·) = μ_𝒴)
    (hmap₀ : (μ_𝒴.withDensity fun s₀ ↦ ENNReal.ofReal (Jh₀ s₀)).map (h₀ • ·) = μ_𝒴)
    {ψStar : ℝ} {lam : F}
    (hfS₁ : ∀ ψ γ s₁, fS₁ ψ γ s₁ = Jh₁ s₁ * fT₁ (g ψ • γ) (h₁ • s₁))
    (hfS₀ : ∀ ψ γ s₀, fS₀ ψ γ s₀ = Jh₀ s₀ * fT₀ ((g ψ)⁻¹ • γ) (h₀ • s₀))
    (hsymT : IsPsiSymmetricParam g fT₁ fT₀ fU J₁ J₀)
    (hfU_nonneg : ∀ γ u, 0 ≤ fU γ u)
    (hmpT : MeasurePreserving (fun u : 𝒴 × 𝒴 ↦ (g ψStar • u.1, (g ψStar)⁻¹ • u.2))
      (μ_𝒴.prod μ_𝒴) (μ_𝒴.prod μ_𝒴))
    (hLT_ne : ∀ s : 𝒴 × 𝒴, ∀ᶠ ψ' in 𝓝 ψStar,
      assumedMarginalLik g ν_assumed fT₁ fT₀ ψ' lam (h₁ • s.1) (h₀ • s.2) ≠ 0)
    (hantisymT : IsAntisymmetricScore g
      (fun ψ lam' t₁ t₀ ↦ deriv (fun ψ' ↦ assumedMarginalLogLik g ν_assumed fT₁ fT₀ ψ' lam'
        (t₁, t₀)) ψ))
    (hfT_meas : StronglyMeasurable (fun q : (𝒴 × 𝒴) × Γ ↦
      fT₁ (g ψStar • q.2) q.1.1 * fT₀ ((g ψStar)⁻¹ • q.2) q.1.2))
    (hintT : Integrable (fun q : (𝒴 × 𝒴) × Γ ↦
      deriv (fun ψ' ↦ assumedMarginalLogLik g ν_assumed fT₁ fT₀ ψ' lam q.1) ψStar *
        (fT₁ (g ψStar • q.2) q.1.1 * fT₀ ((g ψStar)⁻¹ • q.2) q.1.2))
      ((μ_𝒴.prod μ_𝒴).prod ν_true)) :
    expectedScorePsi (marginalPairMeasureOf μ_𝒴 ν_true fS₁ fS₀ ψStar)
      (fun ψ lam' s ↦ Real.log (marginalPairDensity (ν_assumed lam') fS₁ fS₀ ψ s.1 s.2))
      ψStar lam = 0 := by
  refine eqSuffLik2 μ_𝒴 ν_true (fun s₁ ↦ (hJh₁_pos s₁).le) (fun s₀ ↦ (hJh₀_pos s₀).le)
    hJh₁_meas hJh₀_meas hmap₁ hmap₀ (hfS₁ ψStar) (hfS₀ ψStar) hsymT hfU_nonneg hmpT
    (fun s ↦ ?_) hantisymT hfT_meas hintT
  exact rescaledMarginalLogLik_fderiv_eq ν_assumed hJh₁_pos hJh₀_pos hfS₁ hfS₀ (hLT_ne s)

/-- Consistency in unbalanced two-group problems via group rescaling `T₁ = h₁ • S₁`,
`T₀ = h₀ • S₀`: establishes `ψStar ⊥_m Λ`, uniform vanishing of `expectedScorePsi` across `Λ`,
and `ψ₀ = ψStar`. -/
theorem prophsymmetric {G F Γ 𝒴 : Type*} [Group G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MulAction G 𝒴] [MulAction G Γ] [MeasurableSpace Γ] [MeasurableSpace 𝒴]
    [MeasurableConstSMul G 𝒴]
    (μ_𝒴 : Measure 𝒴) [SFinite μ_𝒴] (ν_true : Measure Γ) [SFinite ν_true]
    {h₁ h₀ : G} {g : ℝ → G} {fS₁ fS₀ : ℝ → Γ → 𝒴 → ℝ} {fT₁ fT₀ fU : Γ → 𝒴 → ℝ}
    {Jh₁ Jh₀ : 𝒴 → ℝ} {J₁ J₀ : ℝ → 𝒴 → ℝ}
    (hJh₁_pos : ∀ s₁, 0 ≤ Jh₁ s₁) (hJh₀_pos : ∀ s₀, 0 ≤ Jh₀ s₀)
    (hJh₁_meas : Measurable Jh₁) (hJh₀_meas : Measurable Jh₀)
    (hmap₁ : (μ_𝒴.withDensity fun s₁ ↦ ENNReal.ofReal (Jh₁ s₁)).map (h₁ • ·) = μ_𝒴)
    (hmap₀ : (μ_𝒴.withDensity fun s₀ ↦ ENNReal.ofReal (Jh₀ s₀)).map (h₀ • ·) = μ_𝒴)
    {ℓS ℓT : ℝ → F → (𝒴 × 𝒴) → ℝ} {Ψ : Set ℝ} {Λ : Set F} {ψ₀ ψStar : ℝ} {lam₀ : F}
    (hΛ_open : IsOpen Λ)
    (hfS₁ : ∀ γ s₁, fS₁ ψStar γ s₁ = Jh₁ s₁ * fT₁ (g ψStar • γ) (h₁ • s₁))
    (hfS₀ : ∀ γ s₀, fS₀ ψStar γ s₀ = Jh₀ s₀ * fT₀ ((g ψStar)⁻¹ • γ) (h₀ • s₀))
    (hsymT : IsPsiSymmetricParam g fT₁ fT₀ fU J₁ J₀)
    (hfU_nonneg : ∀ γ u, 0 ≤ fU γ u)
    (hmpT : MeasurePreserving (fun u : 𝒴 × 𝒴 ↦ (g ψStar • u.1, (g ψStar)⁻¹ • u.2))
      (μ_𝒴.prod μ_𝒴) (μ_𝒴.prod μ_𝒴))
    (hscore_eq : ∀ lam ∈ Λ, ∀ s : 𝒴 × 𝒴,
      fderiv ℝ (fun ψ' ↦ ℓS ψ' lam s) ψStar =
        fderiv ℝ (fun ψ' ↦ ℓT ψ' lam (h₁ • s.1, h₀ • s.2)) ψStar)
    (hantisymT : IsAntisymmetricScore g
      (fun ψ lam' t₁ t₀ ↦ deriv (fun ψ' ↦ ℓT ψ' lam' (t₁, t₀)) ψ))
    (hfT_meas : StronglyMeasurable (fun q : (𝒴 × 𝒴) × Γ ↦
      fT₁ (g ψStar • q.2) q.1.1 * fT₀ ((g ψStar)⁻¹ • q.2) q.1.2))
    (hintT : ∀ lam ∈ Λ, Integrable (fun q : (𝒴 × 𝒴) × Γ ↦
      deriv (fun ψ' ↦ ℓT ψ' lam q.1) ψStar *
        (fT₁ (g ψStar • q.2) q.1.1 * fT₀ ((g ψStar)⁻¹ • q.2) q.1.2))
      ((μ_𝒴.prod μ_𝒴).prod ν_true))
    (hderiv_lam : ∀ lam ∈ Λ,
      HasFDerivAt
        (fun lam' ↦ expectedScorePsi
          (marginalPairMeasureOf μ_𝒴 ν_true fS₁ fS₀ ψStar) ℓS ψStar lam')
        (expectedCrossDeriv
          (marginalPairMeasureOf μ_𝒴 ν_true fS₁ fS₀ ψStar) ℓS ψStar lam) lam)
    (hstrict : StrictConcaveOn ℝ (Ψ ×ˢ Λ) (fun p : ℝ × F ↦
      ∫ s, ℓS p.1 p.2 s ∂(marginalPairMeasureOf μ_𝒴 ν_true fS₁ fS₀ ψStar)))
    (hlim : IsScoreLimit (marginalPairMeasureOf μ_𝒴 ν_true fS₁ fS₀ ψStar) ℓS Ψ Λ ψ₀ lam₀)
    (hψStar : ψStar ∈ Ψ)
    (hderiv₀ : HasFDerivAt
      (fun ψ' ↦ ∫ s, ℓS ψ' lam₀ s ∂(marginalPairMeasureOf μ_𝒴 ν_true fS₁ fS₀ ψStar))
      (expectedScorePsi (marginalPairMeasureOf μ_𝒴 ν_true fS₁ fS₀ ψStar) ℓS ψ₀ lam₀) ψ₀)
    (hderivStar : HasFDerivAt
      (fun ψ' ↦ ∫ s, ℓS ψ' lam₀ s ∂(marginalPairMeasureOf μ_𝒴 ν_true fS₁ fS₀ ψStar))
      (expectedScorePsi (marginalPairMeasureOf μ_𝒴 ν_true fS₁ fS₀ ψStar) ℓS ψStar lam₀) ψStar) :
    let μ_S := marginalPairMeasureOf μ_𝒴 ν_true fS₁ fS₀ ψStar
    IsLocalMOrthogonalPsi μ_S ℓS ψStar Λ ∧
      (∀ lam ∈ Λ, expectedScorePsi μ_S ℓS ψStar lam = 0) ∧
      ψ₀ = ψStar := by
  let μ_S := marginalPairMeasureOf μ_𝒴 ν_true fS₁ fS₀ ψStar
  have hzero : ∀ lam ∈ Λ, expectedScorePsi μ_S ℓS ψStar lam = 0 := fun lam hlam ↦
    eqSuffLik2 μ_𝒴 ν_true hJh₁_pos hJh₀_pos hJh₁_meas hJh₀_meas hmap₁ hmap₀ hfS₁ hfS₀ hsymT
      hfU_nonneg hmpT (hscore_eq lam hlam) hantisymT hfT_meas (hintT lam hlam)
  have horth : IsLocalMOrthogonalPsi μ_S ℓS ψStar Λ := by
    rw [isLocalMOrthogonalPsi_iff]
    intro lam hlam
    rw [isMOrthogonalAt_iff]
    have hev : (fun lam' ↦ expectedScorePsi μ_S ℓS ψStar lam') =ᶠ[𝓝 lam]
        fun _ ↦ (0 : ℝ →L[ℝ] ℝ) := by
      filter_upwards [hΛ_open.mem_nhds hlam] with lam' hlam'
      exact hzero lam' hlam'
    exact ((hderiv_lam lam hlam).congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const 0 lam)
  have hlam₀ : lam₀ ∈ Λ := ((isScoreLimit_iff _ _ _ _ _ _).mp hlim).2.1
  have hcons := (propConsistency_part1 hstrict hlim hψStar hderiv₀ hderivStar).mpr
    (hzero lam₀ hlam₀)
  exact ⟨horth, hzero, hcons⟩

/-- Real-line specialization of `prophsymmetric` on `marginalPairMeasure` over `ℝ × ℝ`, deriving
both the rescaling pushforwards `t₁ = h₁ • s₁`, `t₀ = h₀ • s₀` and the standardized pair
measure preservation directly from one-dimensional coordinate derivatives. -/
theorem prophsymmetric_real {G F Γ : Type*} [Group G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MulAction G ℝ] [MulAction G Γ] [MeasurableSpace Γ] [MeasurableConstSMul G ℝ]
    (ν_true : Measure Γ) [SFinite ν_true]
    {h₁ h₀ : G} {g : ℝ → G} {fS₁ fS₀ : ℝ → Γ → ℝ → ℝ} {fT₁ fT₀ fU : Γ → ℝ → ℝ}
    {dh₁ dh₀ d₁ d₀ : ℝ → ℝ} {J₁ J₀ : ℝ → ℝ → ℝ}
    (hdh₁_meas : Measurable dh₁) (hdh₀_meas : Measurable dh₀)
    (hdh₁ : ∀ s₁, HasDerivAt (fun s : ℝ ↦ h₁ • s) (dh₁ s₁) s₁)
    (hdh₀ : ∀ s₀, HasDerivAt (fun s : ℝ ↦ h₀ • s) (dh₀ s₀) s₀)
    {ℓS ℓT : ℝ → F → (ℝ × ℝ) → ℝ} {Ψ : Set ℝ} {Λ : Set F} {ψ₀ ψStar : ℝ} {lam₀ : F}
    (hΛ_open : IsOpen Λ)
    (hfS₁ : ∀ γ s₁, fS₁ ψStar γ s₁ = |dh₁ s₁| * fT₁ (g ψStar • γ) (h₁ • s₁))
    (hfS₀ : ∀ γ s₀, fS₀ ψStar γ s₀ = |dh₀ s₀| * fT₀ ((g ψStar)⁻¹ • γ) (h₀ • s₀))
    (hsymT : IsPsiSymmetricParam g fT₁ fT₀ fU J₁ J₀)
    (hfU_nonneg : ∀ γ u, 0 ≤ fU γ u)
    (hd₁ : ∀ t₁, HasDerivAt (fun t : ℝ ↦ (g ψStar)⁻¹ • t) (d₁ t₁) t₁)
    (hd₀ : ∀ t₀, HasDerivAt (fun t : ℝ ↦ g ψStar • t) (d₀ t₀) t₀)
    (habs₁ : ∀ t₁, |d₁ t₁| = J₁ ψStar t₁) (habs₀ : ∀ t₀, |d₀ t₀| = J₀ ψStar t₀)
    (hscore_eq : ∀ lam ∈ Λ, ∀ s : ℝ × ℝ,
      fderiv ℝ (fun ψ' ↦ ℓS ψ' lam s) ψStar =
        fderiv ℝ (fun ψ' ↦ ℓT ψ' lam (h₁ • s.1, h₀ • s.2)) ψStar)
    (hantisymT : IsAntisymmetricScore g
      (fun ψ lam' t₁ t₀ ↦ deriv (fun ψ' ↦ ℓT ψ' lam' (t₁, t₀)) ψ))
    (hfT_meas : StronglyMeasurable (fun q : (ℝ × ℝ) × Γ ↦
      fT₁ (g ψStar • q.2) q.1.1 * fT₀ ((g ψStar)⁻¹ • q.2) q.1.2))
    (hintT : ∀ lam ∈ Λ, Integrable (fun q : (ℝ × ℝ) × Γ ↦
      deriv (fun ψ' ↦ ℓT ψ' lam q.1) ψStar *
        (fT₁ (g ψStar • q.2) q.1.1 * fT₀ ((g ψStar)⁻¹ • q.2) q.1.2))
      ((volume.prod volume).prod ν_true))
    (hderiv_lam : ∀ lam ∈ Λ,
      HasFDerivAt
        (fun lam' ↦ expectedScorePsi
          (marginalPairMeasure ν_true fS₁ fS₀ ψStar) ℓS ψStar lam')
        (expectedCrossDeriv
          (marginalPairMeasure ν_true fS₁ fS₀ ψStar) ℓS ψStar lam) lam)
    (hstrict : StrictConcaveOn ℝ (Ψ ×ˢ Λ) (fun p : ℝ × F ↦
      ∫ s, ℓS p.1 p.2 s ∂(marginalPairMeasure ν_true fS₁ fS₀ ψStar)))
    (hlim : IsScoreLimit (marginalPairMeasure ν_true fS₁ fS₀ ψStar) ℓS Ψ Λ ψ₀ lam₀)
    (hψStar : ψStar ∈ Ψ)
    (hderiv₀ : HasFDerivAt
      (fun ψ' ↦ ∫ s, ℓS ψ' lam₀ s ∂(marginalPairMeasure ν_true fS₁ fS₀ ψStar))
      (expectedScorePsi (marginalPairMeasure ν_true fS₁ fS₀ ψStar) ℓS ψ₀ lam₀) ψ₀)
    (hderivStar : HasFDerivAt
      (fun ψ' ↦ ∫ s, ℓS ψ' lam₀ s ∂(marginalPairMeasure ν_true fS₁ fS₀ ψStar))
      (expectedScorePsi (marginalPairMeasure ν_true fS₁ fS₀ ψStar) ℓS ψStar lam₀) ψStar) :
    let μ_S := marginalPairMeasure ν_true fS₁ fS₀ ψStar
    IsLocalMOrthogonalPsi μ_S ℓS ψStar Λ ∧
      (∀ lam ∈ Λ, expectedScorePsi μ_S ℓS ψStar lam = 0) ∧
      ψ₀ = ψStar := by
  have hmap₁ : (volume.withDensity fun s₁ ↦ ENNReal.ofReal |dh₁ s₁|).map (h₁ • ·) = volume := by
    have h := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (f := 1) MeasurableSet.univ
      (fun x _ ↦ (hdh₁ x).hasDerivWithinAt) (MulAction.bijective h₁).injective.injOn
    have himg : (fun s : ℝ ↦ h₁ • s) '' Set.univ = Set.univ :=
      Set.image_univ.trans (MulAction.bijective h₁).surjective.range_eq
    simp only [Measure.restrict_univ, Pi.one_apply, mul_one, himg, withDensity_one] at h
    exact h
  have hmap₀ : (volume.withDensity fun s₀ ↦ ENNReal.ofReal |dh₀ s₀|).map (h₀ • ·) = volume := by
    have h := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (f := 1) MeasurableSet.univ
      (fun x _ ↦ (hdh₀ x).hasDerivWithinAt) (MulAction.bijective h₀).injective.injOn
    have himg : (fun s : ℝ ↦ h₀ • s) '' Set.univ = Set.univ :=
      Set.image_univ.trans (MulAction.bijective h₀).surjective.range_eq
    simp only [Measure.restrict_univ, Pi.one_apply, mul_one, himg, withDensity_one] at h
    exact h
  have hmpT := measurePreserving_pairDestandardize_real (g ψStar)
    (((isPsiSymmetricParam_iff g fT₁ fT₀ fU J₁ J₀).mp hsymT).1 ψStar)
    (((isPsiSymmetricParam_iff g fT₁ fT₀ fU J₁ J₀).mp hsymT).2.2.1 ψStar)
    hd₁ hd₀ habs₁ habs₀
  exact prophsymmetric volume ν_true (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
    (continuous_abs.measurable.comp hdh₁_meas) (continuous_abs.measurable.comp hdh₀_meas)
    hmap₁ hmap₀ hΛ_open hfS₁ hfS₀ hsymT hfU_nonneg hmpT hscore_eq hantisymT hfT_meas hintT
    hderiv_lam hstrict hlim hψStar hderiv₀ hderivStar

end TwoGroupRescaling

end

end Papers.arxiv_2402_05708
